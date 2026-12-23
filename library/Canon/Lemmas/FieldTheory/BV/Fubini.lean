/-
Fubini's theorem for functionals on the fields with compact support.
-/
import Canon.Lemmas.FieldTheory.BV.Product
import Canon.Lemmas.Analysis.SmoothFamilyFunctional

/-!
# Fubini's theorem for functionals on the fields

Two functionals with compact support, applied to a smooth array in separate points, commute.
Cut-off functions with global coordinates reduce this to forms on the smooth functions on a
Euclidean space, for which it is `SmoothFamily.IsSmoothDual.fubini`.

## Main results

* `BVTheory.exists_pow_coordinates`: cut-off functions with global coordinates.
* `BVTheory.IsDistribution.apply_comm`: Fubini's theorem.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k l : ℕ}

variable (n) in
/-- Near every point of `M^k` there are a cut-off function and smooth maps to and from the model
space that are inverse to each other on its support. -/
theorem exists_pow_coordinates (x₀ : Fin k → M) :
    ∃ (e : (Fin k → M) → Fin k → EuclideanSpace ℝ (Fin n))
      (g : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → M) (χ : (Fin k → M) → ℝ),
      ContMDiff (powModel n k) 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) ∞ e ∧
        ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞ g ∧
        ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧
        ∀ x ∈ tsupport χ, g (e x) = x := by
  choose g hg hinv using fun i => exists_global_chart_symm (n := n) (x₀ i)
  obtain ⟨b⟩ : Nonempty (∀ i, SmoothBumpFunction (𝓡 n) (x₀ i)) :=
    Classical.nonempty_pi.2 fun _ => inferInstance
  let e : ∀ i, M → EuclideanSpace ℝ (Fin n) := fun i x => b i x • extChartAt (𝓡 n) (x₀ i) x
  have he : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (e i) := fun i =>
    (b i).contMDiff_smul contMDiffOn_extChartAt
  have hev : ∀ᶠ x in 𝓝 x₀, (fun i => g i (e i (x i))) = x := by
    filter_upwards [Filter.eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually
      ((hinv i).and (b i).eventuallyEq_one)] with x hx
    funext i
    have h : b i (x i) = 1 := (hx i).2
    simpa [e, h] using (hx i).1
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hev
  obtain ⟨χ, hχ, -, hsub, h1⟩ := exists_pow_bump (n := n) hOo hxO
  exact ⟨fun x i => e i (x i), fun a i => g i (a i), χ,
    contMDiff_pi_space.2 fun i => (he i).comp (contMDiff_pow_apply i),
    contMDiff_pow_iff.2 fun i => (hg i).comp
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => EuclideanSpace ℝ (Fin n)) i).contDiff.contMDiff),
    hχ, h1, fun x hx => hO (hsub hx)⟩

/-- The form that a functional gives on functions of coordinates, in one component. -/
def localDual (F : Functional E k) (χ : (Fin k → M) → ℝ) {A : Type*} (e : (Fin k → M) → A)
    (α : Fin k → Fin E.size) : (A → ℝ) → ℝ :=
  fun h => F fun x α' => if α' = α then χ x * h (e x) else 0

variable {F : Functional E k} {χ : (Fin k → M) → ℝ} {A : Type} [NormedAddCommGroup A]
  [NormedSpace ℝ A] {e : (Fin k → M) → A}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The array of a function of the coordinates in one component is smooth. -/
theorem isSmoothKernel_component (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ)
    (he : ContMDiff (powModel n k) 𝓘(ℝ, A) ∞ e) {h : A → ℝ} (hh : ContDiff ℝ ∞ h)
    (α : Fin k → Fin E.size) :
    IsSmoothKernel (fun x α' => if α' = α then χ x * h (e x) else 0 : Kernel E k) :=
  contMDiff_pi_space.2 fun α' => by
    split_ifs
    · exact hχ.mul (hh.contMDiff.comp he)
    · exact contMDiff_const

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The form on functions of coordinates takes smooth families to smooth functions. -/
theorem isSmoothDual_localDual (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (he : ContMDiff (powModel n k) 𝓘(ℝ, A) ∞ e)
    (α : Fin k → Fin E.size) : SmoothFamily.IsSmoothDual (localDual F χ e α) := by
  have hk := fun {h : A → ℝ} (hh : ContDiff ℝ ∞ h) =>
    (isAdmissible_iff hFc).2 (isSmoothKernel_component hχ he hh α)
  refine ⟨fun f g hf hg => ?_, fun c f hf => ?_, fun m g hg => ?_⟩
  · rw [localDual, localDual, localDual, ← hF.map_add _ _ (hk hf) (hk hg)]
    congr 1
    funext x α'
    by_cases h : α' = α <;> simp [h, mul_add]
  · rw [localDual, localDual, ← hF.map_smul c _ (hk hf)]
    congr 1
    funext x α'
    by_cases h : α' = α <;> simp [h, mul_left_comm]
  · refine hF.contDiff_family m (fun t x α' => if α' = α then χ x * g (t, e x) else 0)
      (contMDiff_pi_space.2 fun α' => ?_)
      fun t₀ => ⟨univ, Filter.univ_mem, _, hFc, fun _ _ => inter_subset_right⟩
    by_cases h : α' = α
    · simp only [h, if_true]
      exact (hχ.comp contMDiff_snd).mul (hg.contMDiff.comp
        (contMDiff_fst.prodMk_space (he.comp contMDiff_snd)))
    · simp only [h, if_false]
      exact contMDiff_const

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A functional on an array given by coordinates is the sum of its components. -/
theorem sum_localDual (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ χ) (he : ContMDiff (powModel n k) 𝓘(ℝ, A) ∞ e)
    {h : (Fin k → Fin E.size) → A → ℝ} (hh : ∀ α, ContDiff ℝ ∞ (h α)) :
    ∑ α, localDual F χ e α (h α) = F fun x α => χ x * h α (e x) := by
  refine (hF.map_sum hFc _ fun α _ => isSmoothKernel_component hχ he (hh α) α).symm.trans ?_
  congr 1
  funext x α'
  simp [Finset.sum_apply]

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
/-- **Fubini's theorem for functionals on the fields.**  Two functionals with compact support
applied to a smooth array in separate points commute. -/
theorem IsDistribution.apply_comm {G : Functional E l} (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    (F fun x α => G fun y β => s (Fin.append x y) (Fin.append α β)) =
      G fun y β => F fun x α => s (Fin.append x y) (Fin.append α β) := by
  classical
  have hsc : ∀ γ, ContMDiff (powModel n (k + l)) 𝓘(ℝ, ℝ) ∞ fun z => s z γ :=
    contMDiff_pi_space.1 hs
  have hSG : ∀ x α, IsSmoothKernel (fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E l) :=
    fun x α => contMDiff_pi_space.2 fun β => (hsc _).comp
      (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id))
  have hSF : ∀ y β, IsSmoothKernel (fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E k) :=
    fun y β => contMDiff_pi_space.2 fun α => (hsc _).comp
      (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))
  have hU : IsSmoothKernel
      (fun x α => G fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E k) := by
    refine contMDiff_pi_space.2 fun α => ?_
    exact (hG.contMDiff_apply_family hGc (m := 0)
      (fun _ x y β => s (Fin.append x y) (Fin.append α β)) (contMDiff_pi_space.2 fun β =>
        (hsc _).comp (contMDiff_append.comp
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have hV : IsSmoothKernel
      (fun y β => F fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E l) := by
    refine contMDiff_pi_space.2 fun β => ?_
    exact (hF.contMDiff_apply_family hFc (m := 0)
      (fun _ y x α => s (Fin.append x y) (Fin.append α β)) (contMDiff_pi_space.2 fun α =>
        (hsc _).comp (contMDiff_append.comp
          (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  choose ek gk χ hek hgk hχ hχ1 hkinv using fun x => exists_pow_coordinates n (M := M) (k := k) x
  choose el gl ψ hel hgl hψ hψ1 hlinv using fun y => exists_pow_coordinates n (M := M) (k := l) y
  obtain ⟨tk, χ', -, hχ', Ok, hOk, hFk, hk1⟩ :=
    exists_cutoffs hFc χ (fun p _ => hχ p) fun p _ => hχ1 p
  obtain ⟨tl, ψ', -, hψ', Ol, hOl, hGl, hl1⟩ :=
    exists_cutoffs hGc ψ (fun p _ => hψ p) fun p _ => hψ1 p
  have hpart : ∀ {j : ℕ} {T : Functional E j}, IsDistribution T → IsCompact (distSupport T) →
      ∀ (t : Finset (Fin j → M)) (φ : (Fin j → M) → (Fin j → M) → ℝ),
      (∀ p ∈ t, ContMDiff (powModel n j) 𝓘(ℝ, ℝ) ∞ (φ p)) →
      ∀ O : Set (Fin j → M), IsOpen O → distSupport T ⊆ O → (∀ z ∈ O, ∑ p ∈ t, φ p z = 1) →
      ∀ {w : Kernel E j}, IsSmoothKernel w → T w = ∑ p ∈ t, T (φ p • w) := by
    intro j T hT hTc t φ hφ O hO hsub h1 w hw
    rw [← hT.map_sum hTc t fun p hp => hw.mul_fun (hφ p hp)]
    refine (hT.apply_congr hTc (isSmoothKernel_sum t fun p hp => hw.mul_fun (hφ p hp)) hw
      fun z hz => Filter.eventually_of_mem (hO.mem_nhds (hsub hz)) fun z' hz' => ?_).symm
    funext α
    simp [Finset.sum_apply, ← Finset.sum_mul, h1 z' hz']
  have pieces : ∀ p ∈ tk, ∀ q ∈ tl,
      (F fun x α => χ' p x * G fun y β => ψ' q y * s (Fin.append x y) (Fin.append α β)) =
        G fun y β => ψ' q y * F fun x α => χ' p x * s (Fin.append x y) (Fin.append α β) := by
    intro p hp q hq
    obtain ⟨L⟩ : Nonempty ((Fin l → EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (Fin (Module.finrank ℝ (Fin l → EuclideanSpace ℝ (Fin n))) → ℝ)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
    let f : (Fin k → Fin E.size) → (Fin l → Fin E.size) →
        (Fin k → EuclideanSpace ℝ (Fin n)) ×
          (Fin (Module.finrank ℝ (Fin l → EuclideanSpace ℝ (Fin n))) → ℝ) → ℝ :=
      fun α β r => s (Fin.append (gk p r.1) (gl q (L.symm r.2))) (Fin.append α β)
    have hf : ∀ α β, ContDiff ℝ ∞ (f α β) := fun α β => contMDiff_iff_contDiff.1 <|
      (hsc _).comp (contMDiff_append.comp (((hgk p).comp contDiff_fst.contMDiff).prodMk
        ((hgl q).comp ((L.symm.contDiff.comp contDiff_snd).contMDiff))))
    have hel' : ContMDiff (powModel n l)
        𝓘(ℝ, Fin (Module.finrank ℝ (Fin l → EuclideanSpace ℝ (Fin n))) → ℝ) ∞
        fun y => L (el q y) := L.contDiff.contMDiff.comp (hel q)
    have hΛ := fun α => isSmoothDual_localDual hF hFc (hχ' p hp).1 (hek p) α
    have hΓ := fun β => isSmoothDual_localDual hG hGc (hψ' q hq).1 hel' β
    have hfx : ∀ α β, ContDiff ℝ ∞ fun a =>
        localDual G (ψ' q) (fun y => L (el q y)) β fun b => f α β (a, b) :=
      fun α β => (hΓ β).contDiff_param (hf α β)
    have hfy : ∀ α β, ContDiff ℝ ∞ fun b =>
        localDual F (χ' p) (ek p) α fun a => f α β (a, b) :=
      fun α β => (hΛ α).contDiff_param (g := fun r => f α β (r.2, r.1))
        ((hf α β).comp (contDiff_snd.prodMk contDiff_fst))
    have eL : (F fun x α => χ' p x * G fun y β => ψ' q y * s (Fin.append x y) (Fin.append α β)) =
        ∑ β, ∑ α, localDual F (χ' p) (ek p) α
          fun a => localDual G (ψ' q) (fun y => L (el q y)) β fun b => f α β (a, b) := by
      rw [Finset.sum_comm]
      have hsum : ∀ α, (∑ β, localDual F (χ' p) (ek p) α fun a =>
            localDual G (ψ' q) (fun y => L (el q y)) β fun b => f α β (a, b)) =
          localDual F (χ' p) (ek p) α fun a => ∑ β,
            localDual G (ψ' q) (fun y => L (el q y)) β fun b => f α β (a, b) := fun α => by
        refine (hF.map_sum hFc _ fun β _ =>
          isSmoothKernel_component (hχ' p hp).1 (hek p) (hfx α β) α).symm.trans (congrArg F ?_)
        funext x α'
        by_cases h : α' = α <;> simp [Finset.sum_apply, h, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun α _ => hsum α, sum_localDual hF hFc (hχ' p hp).1 (hek p)
        fun α => ContDiff.sum fun β _ => hfx α β]
      refine congrArg F (funext fun x => funext fun α => ?_)
      rw [sum_localDual hG hGc (hψ' q hq).1 hel' (h := fun β b => f α β (ek p x, b)) fun β =>
        (hf α β).comp (contDiff_const.prodMk contDiff_id)]
      by_cases h : χ' p x = 0
      · simp [h]
      refine congrArg (χ' p x * ·) (congrArg G (funext fun y => funext fun β => ?_))
      by_cases h' : ψ' q y = 0
      · simp [h']
      simp [f, hkinv p x ((hχ' p hp).2.1 (subset_tsupport _ h)),
        hlinv q y ((hψ' q hq).2.1 (subset_tsupport _ h'))]
    have eR : (G fun y β => ψ' q y * F fun x α => χ' p x * s (Fin.append x y) (Fin.append α β)) =
        ∑ β, ∑ α, localDual G (ψ' q) (fun y => L (el q y)) β
          fun b => localDual F (χ' p) (ek p) α fun a => f α β (a, b) := by
      have hsum : ∀ β, (∑ α, localDual G (ψ' q) (fun y => L (el q y)) β fun b =>
            localDual F (χ' p) (ek p) α fun a => f α β (a, b)) =
          localDual G (ψ' q) (fun y => L (el q y)) β fun b => ∑ α,
            localDual F (χ' p) (ek p) α fun a => f α β (a, b) := fun β => by
        refine (hG.map_sum hGc _ fun α _ =>
          isSmoothKernel_component (hψ' q hq).1 hel' (hfy α β) β).symm.trans (congrArg G ?_)
        funext y β'
        by_cases h : β' = β <;> simp [Finset.sum_apply, h, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun β _ => hsum β, sum_localDual hG hGc (hψ' q hq).1 hel'
        fun β => ContDiff.sum fun α _ => hfy α β]
      refine congrArg G (funext fun y => funext fun β => ?_)
      rw [sum_localDual hF hFc (hχ' p hp).1 (hek p) (h := fun α a => f α β (a, L (el q y))) fun α =>
        (hf α β).comp (contDiff_id.prodMk contDiff_const)]
      by_cases h : ψ' q y = 0
      · simp [h]
      refine congrArg (ψ' q y * ·) (congrArg F (funext fun x => funext fun α => ?_))
      by_cases h' : χ' p x = 0
      · simp [h']
      simp [f, hkinv p x ((hχ' p hp).2.1 (subset_tsupport _ h')),
        hlinv q y ((hψ' q hq).2.1 (subset_tsupport _ h))]
    rw [eL, eR]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
      (hΛ α).fubini (hΓ β) (hf α β)
  have hGψ : ∀ q ∈ tl, IsSmoothKernel (fun x α => G fun y β => ψ' q y *
      s (Fin.append x y) (Fin.append α β) : Kernel E k) := fun q hq => by
    refine contMDiff_pi_space.2 fun α => ?_
    exact (hG.contMDiff_apply_family hGc (m := 0)
      (fun _ x y β => ψ' q y * s (Fin.append x y) (Fin.append α β))
      (contMDiff_pi_space.2 fun β => ((hψ' q hq).1.comp contMDiff_snd).mul
        ((hsc _).comp (contMDiff_append.comp
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  have hFχ : ∀ p ∈ tk, IsSmoothKernel (fun y β => F fun x α => χ' p x *
      s (Fin.append x y) (Fin.append α β) : Kernel E l) := fun p hp => by
    refine contMDiff_pi_space.2 fun β => ?_
    exact (hF.contMDiff_apply_family hFc (m := 0)
      (fun _ y x α => χ' p x * s (Fin.append x y) (Fin.append α β))
      (contMDiff_pi_space.2 fun α => ((hχ' p hp).1.comp contMDiff_snd).mul
        ((hsc _).comp (contMDiff_append.comp
          (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)))))).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
  calc (F fun x α => G fun y β => s (Fin.append x y) (Fin.append α β))
      = ∑ p ∈ tk, ∑ q ∈ tl, F fun x α => χ' p x *
          G fun y β => ψ' q y * s (Fin.append x y) (Fin.append α β) := by
        rw [hpart hF hFc tk χ' (fun p hp => (hχ' p hp).1) Ok hOk hFk hk1 hU]
        refine Finset.sum_congr rfl fun p hp => ?_
        refine Eq.trans (congrArg F (funext fun x => funext fun α => ?_))
          (hF.map_sum hFc tl fun q hq => (hGψ q hq).mul_fun (hχ' p hp).1)
        have h := hpart hG hGc tl ψ' (fun q hq => (hψ' q hq).1) Ol hOl hGl hl1 (hSG x α)
        simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Finset.sum_apply, h, Finset.mul_sum]
        rfl
    _ = ∑ q ∈ tl, ∑ p ∈ tk, G fun y β => ψ' q y *
          F fun x α => χ' p x * s (Fin.append x y) (Fin.append α β) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p hp => pieces p hp q hq
    _ = G fun y β => F fun x α => s (Fin.append x y) (Fin.append α β) := by
        rw [hpart hG hGc tl ψ' (fun q hq => (hψ' q hq).1) Ol hOl hGl hl1 hV]
        refine Finset.sum_congr rfl fun q hq => Eq.symm ?_
        refine Eq.trans (congrArg G (funext fun y => funext fun β => ?_))
          (hG.map_sum hGc tk fun p hp => (hFχ p hp).mul_fun (hψ' q hq).1)
        have h := hpart hF hFc tk χ' (fun p hp => (hχ' p hp).1) Ok hOk hFk hk1 (hSF y β)
        simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Finset.sum_apply, h, Finset.mul_sum]
        rfl

end BVTheory
