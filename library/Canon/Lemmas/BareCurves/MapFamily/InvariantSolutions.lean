/-
Solutions of Cauchy-Riemann equations that a projection preserves.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Onto
import Canon.Lemmas.BareCurves.CurveFamily.Tangent

/-!
# Solutions that a projection preserves

If a linear projection preserves the equation, then the solutions near zero that it fixes are a
smooth family. The projection of the solutions moves their coordinates by a linear projection, so
the fixed solutions are those with coordinates in a subspace.

## Main definition

* `BareCurves.IsFamilySolution`: the solutions for a parameter.

## Main result

* `BareCurves.exists_invariant_solutions`: the smooth family of fixed solutions and its tangent
  spaces.

The definition is for lemmas only.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A projection that preserves a subspace moves suitable coordinates `κ` of it by a projection, and
this is the projection to a space `ℝ ^ d`. -/
private theorem exists_splitting {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D : ℕ}
    {π : V →L[ℝ] V} (hπ : ∀ x, π (π x) = π x) {ι : (Fin D → ℝ) →L[ℝ] V} {κ₀ : V →L[ℝ] (Fin D → ℝ)}
    (hκ₀ : ∀ c, κ₀ (ι c) = c) (hι : ∀ c, ∃ c', π (ι c) = ι c') :
    ∃ (κ : V →L[ℝ] (Fin D → ℝ)) (d : ℕ) (l : (Fin d → ℝ) →L[ℝ] (Fin D → ℝ))
      (l' : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ)), (∀ c, κ (ι c) = c) ∧ (∀ a, l' (l a) = a) ∧
        ∀ x, κ (π x) = l (l' (κ x)) := by
  let R : (Fin D → ℝ) →L[ℝ] (Fin D → ℝ) := κ₀ ∘L π ∘L ι
  have h1 (c : Fin D → ℝ) : π (ι c) = ι (R c) := by
    obtain ⟨c', hc⟩ := hι c
    exact hc.trans (congrArg ι ((hκ₀ c').symm.trans (congrArg κ₀ hc.symm)))
  have h2 (c : Fin D → ℝ) : R (R c) = R c :=
    congrArg κ₀ ((congrArg π (h1 c).symm).trans (hπ _))
  let e := (Module.finBasis ℝ R.range).equivFun
  refine ⟨R ∘L κ₀ ∘L π + (.id ℝ _ - R) ∘L κ₀ ∘L (.id ℝ V - π), _,
    (R.range.subtype ∘ₗ e.symm.toLinearMap).toContinuousLinearMap,
    (e.toLinearMap ∘ₗ R.toLinearMap.rangeRestrict).toContinuousLinearMap, fun c => ?_, fun a => ?_,
      fun x => ?_⟩
  · have h3 : κ₀ (π (ι c)) = R c := rfl
    simp [h3, hκ₀, h2]
  · have h3 : R.toLinearMap.rangeRestrict (e.symm a) = e.symm a := by
      obtain ⟨c, hc⟩ := (e.symm a).2
      refine Subtype.ext ?_
      change R (e.symm a) = _
      rw [← hc]
      exact h2 c
    exact (congrArg e h3).trans (e.apply_symm_apply a)
  · have h3 (c : Fin D → ℝ) : ((e.symm (e (R.toLinearMap.rangeRestrict c)) : R.range) :
        Fin D → ℝ) = R c := by
      rw [e.symm_apply_apply]
      rfl
    refine Eq.trans ?_ (h3 _).symm
    simp [hπ, h2]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  [BorderedRiemannSurface S] [CompactSpace S] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {m D : ℕ} {ρ : ℝ}
  {j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

/-- The map `x.2` is a solution for the parameter `(e, x.1)`. -/
def IsFamilySolution
    (j : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : P × (Fin m → ℝ) → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : P × (Fin m → ℝ) → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (e : P)
    (x : (Fin m → ℝ) × C(S, Fin n → ℂ)) : Prop :=
  ⇑x.2 ∈ realFunctions S n ∧
    ∀ p v, familyTerm (j (e, x.1)) (J (e, x.1)) (b (e, x.1)) x.2 p v = 0

/-- The kernel of the linearised equation has coordinates `κ` that the projection moves by the
projection to a space `ℝ ^ d`. -/
private theorem exists_invariant_coordinates (h : IsCurveFamily ρ j J b) {y₀ : Fin D → Fin m → ℝ}
    {z₀ : Fin D → realFunctions S n}
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃! c : Fin D → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    {π : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ)}
    (hπ : ∀ x, π (π x) = π x)
    (hπr : ∀ x : (Fin m → ℝ) × C(S, Fin n → ℂ), ⇑x.2 ∈ realFunctions S n →
      ⇑(π x).2 ∈ realFunctions S n)
    (hπl : ∀ x : (Fin m → ℝ) × C(S, Fin n → ℂ), ⇑x.2 ∈ realFunctions S n →
      (∀ p v, linearTerm b (0, x.1) x.2 p v = 0) →
        ∀ p v, linearTerm b (0, (π x).1) (π x).2 p v = 0) :
    (∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃ c : Fin D → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1) ∧
    ∃ (κ : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin D → ℝ)) (d : ℕ)
      (l : (Fin d → ℝ) →L[ℝ] (Fin D → ℝ)) (l' : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ)),
      (∀ i, κ (y₀ i, toMap (z₀ i)) = Pi.single i 1) ∧ (∀ a, l' (l a) = a) ∧
        ∀ x, κ (π x) = l (l' (κ x)) := by
  obtain ⟨κ₀, hκ₀⟩ := exists_coordinates h y₀ z₀ hker
  let ι : (Fin D → ℝ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ) :=
    (Fintype.linearCombination ℝ fun i => (y₀ i, toMap (z₀ i))).toContinuousLinearMap
  have hι (c : Fin D → ℝ) : ι c = (∑ i, c i • y₀ i, toMap (∑ i, c i • z₀ i)) := by
    refine (Fintype.linearCombination_apply ℝ _ c).trans ?_
    simp only [map_sum, map_smul, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, and_self]
  have hι' (c : Fin D → ℝ) (x : (Fin m → ℝ) × C(S, Fin n → ℂ)) :
      x = ι c ↔ x.1 = ∑ i, c i • y₀ i ∧ ⇑x.2 = ∑ i, c i • (z₀ i).1 := by
    have h1 : ⇑(toMap (∑ i, c i • z₀ i)) = ∑ i, c i • (z₀ i).1 :=
      Eq.trans (b := (∑ i, c i • z₀ i : realFunctions S n).1) rfl (by simp)
    rw [hι, Prod.ext_iff, ← h1]
    exact and_congr Iff.rfl DFunLike.coe_injective.eq_iff.symm
  have hκι (c : Fin D → ℝ) : κ₀ (ι c) = c := by rw [hι, coordinates_sum hκ₀]
  have hker' (y : Fin m → ℝ) (z : S → Fin n → ℂ) (hz : z ∈ realFunctions S n) :
      (∀ p v, linearTerm b (0, y) z p v = 0) ↔
        ∃ c : Fin D → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1 := by
    refine ⟨fun h1 => ((hker y z hz).1 h1).exists, fun ⟨c, hc⟩ => (hker y z hz).2 ⟨c, hc,
      fun c' hc' => ?_⟩⟩
    have h1 := (hι' c (y, toMap ⟨z, hz⟩)).2 hc
    have h2 := (hι' c' (y, toMap ⟨z, hz⟩)).2 hc'
    rw [← hκι c', ← h2, h1, hκι]
  obtain ⟨κ, d, l, l', hκ, hl, hκπ⟩ := exists_splitting hπ hκι fun c => by
    have h1 := (hι' c (ι c)).1 rfl
    have h2 : ⇑(ι c).2 ∈ realFunctions S n := by
      rw [h1.2]
      exact sum_mem fun i _ => (realFunctions S n).smul_mem _ (z₀ i).2
    obtain ⟨c', hc'⟩ := (hker' _ _ (hπr _ h2)).1 (hπl _ h2 ((hker' _ _ h2).2 ⟨c, h1⟩))
    exact ⟨c', (hι' c' _).2 hc'⟩
  refine ⟨hker', κ, d, l, l', fun i => ?_, hl, hκπ⟩
  have h1 : ι (Pi.single i 1) = (y₀ i, toMap (z₀ i)) :=
    (Fintype.linearCombination_apply_single ℝ _ i 1).trans (one_smul ℝ _)
  rw [← h1, hκ]

/-- The derivatives of a smooth family of solutions solve the linearised equation. -/
theorem hasVariation_fderiv_solution (h : IsCurveFamily ρ j J b) {d : ℕ} {r : ℝ}
    {φ : P × (Fin d → ℝ) → (Fin m → ℝ) × C(S, Fin n → ℂ)} (hφ : ContDiffOn ℝ ∞ φ (ball 0 r))
    (hφS : ContMDiffOn (𝓘(ℝ, P × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : (P × (Fin d → ℝ)) × S => (φ x.1).2 x.2) (ball 0 r ×ˢ univ))
    (hs : ∀ x ∈ ball (0 : P × (Fin d → ℝ)) r, IsFamilySolution j J b x.1 (φ x))
    {x : P × (Fin d → ℝ)} (hx : x ∈ ball 0 r) (hx1 : ‖x.1‖ < ρ) (hxρ : ‖φ x‖ < ρ)
    (c : P × (Fin d → ℝ)) : ⇑(fderiv ℝ φ x c).2 ∈ realFunctions S n ∧
      HasVariation j J b (x.1, (φ x).1) (φ x).2 (c.1, (fderiv ℝ φ x c).1) (fderiv ℝ φ x c).2
        fun _ _ => 0 := by
  have hr := isOpen_ball.mem_nhds hx
  have h1 := ((hφ.contDiffAt hr).differentiableAt (by simp)).hasFDerivAt
  have h2 (p : S) := hφS.contMDiffAt (x := (x, p)) ((isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨hx, mem_univ p⟩)
  have h3 : HasFDerivAt (fun x => (x.1, (φ x).1)) _ x :=
    (ContinuousLinearMap.fst ℝ P (Fin d → ℝ)).hasFDerivAt.prodMk h1.fst
  have h4 (p : S) : fderiv ℝ (fun x => (φ x).2 p) x c = (fderiv ℝ φ x c).2 p := by
    have h4 := ((ContinuousMap.evalCLM ℝ p).hasFDerivAt.comp x h1.snd).fderiv
    exact DFunLike.congr_fun h4 c
  have h5 := fderiv_mem_realFunctions h2 (mem_of_superset hr fun x hx => (hs x hx).1) c
  have h6 := hasVariation_fderiv h (y := fun x => (x.1, (φ x).1)) (z := fun x => (φ x).2) (c := c)
    h3.differentiableAt h2 (mem_ball_zero_iff.2 (max_lt hx1 ((norm_fst_le _).trans_lt hxρ)))
    (fun p => mem_ball_zero_iff.2 (((φ x).2.norm_coe_le_norm p).trans_lt
      ((norm_snd_le _).trans_lt hxρ))) (f := fun _ _ => 0) fun p v => ?_
  · rw [h3.fderiv] at h6
    simp only [h4] at h5 h6
    exact ⟨h5, h6⟩
  · refine (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq ?_
    have h7 : ContinuousAt (fun s : ℝ => x + s • c) 0 := by fun_prop
    filter_upwards [h7.preimage_mem_nhds (by simpa using hr)] with s hs' using (hs _ hs').2 p v

/-- **Solutions that a projection preserves.**  If the linearised equation is onto at zero and a
linear projection `π` preserves the equation, then the solutions near zero that `π` fixes are a
smooth family.  At each of them the linearised equation is onto, and its fixed solutions are the
derivatives of the family. -/
theorem exists_invariant_solutions [CompleteSpace P] (h : IsCurveFamily ρ j J b)
    (hs : ∀ f ∈ antilinearForms S n, ∃ (y : Fin m → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
      linearTerm b (0, y) z p v = f p v)
    (y₀ : Fin D → Fin m → ℝ) (z₀ : Fin D → realFunctions S n)
    (hker : ∀ (y : Fin m → ℝ), ∀ z ∈ realFunctions S n, (∀ p v, linearTerm b (0, y) z p v = 0) ↔
      ∃! c : Fin D → ℝ, y = ∑ i, c i • y₀ i ∧ z = ∑ i, c i • (z₀ i).1)
    (π : (Fin m → ℝ) × C(S, Fin n → ℂ) →L[ℝ] (Fin m → ℝ) × C(S, Fin n → ℂ))
    (hπ : ∀ x, π (π x) = π x)
    (hπr : ∀ x : (Fin m → ℝ) × C(S, Fin n → ℂ), ⇑x.2 ∈ realFunctions S n →
      ⇑(π x).2 ∈ realFunctions S n)
    (hπs : ∃ ε > 0, ∀ e x, ‖e‖ < ε → ‖x‖ < ε → IsFamilySolution j J b e x →
      IsFamilySolution j J b e (π x))
    (hπl : ∀ x : (Fin m → ℝ) × C(S, Fin n → ℂ), ⇑x.2 ∈ realFunctions S n →
      (∀ p v, linearTerm b (0, x.1) x.2 p v = 0) →
        ∀ p v, linearTerm b (0, (π x).1) (π x).2 p v = 0) :
    ∃ (d : ℕ) (r : ℝ) (φ : P × (Fin d → ℝ) → (Fin m → ℝ) × C(S, Fin n → ℂ)), 0 < r ∧
      ContDiffOn ℝ ∞ φ (ball 0 r) ∧
      ContMDiffOn (𝓘(ℝ, P × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
        (fun x : (P × (Fin d → ℝ)) × S => (φ x.1).2 x.2) (ball 0 r ×ˢ univ) ∧
      φ 0 = 0 ∧ InjOn (fun x => (x.1, φ x)) (ball 0 r) ∧
      ∀ x ∈ ball (0 : P × (Fin d → ℝ)) r, π (φ x) = φ x ∧ IsFamilySolution j J b x.1 (φ x) ∧
        (∀ f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ), ContMDiff (𝓡∂ 2).tangent
          𝓘(ℝ, Fin n → ℂ) ∞ (fun v : TangentBundle (𝓡∂ 2) S => f v.1 v.2) →
          (∀ p v, f p (j (x.1, (φ x).1) p v) = -J (x.1, (φ x).1) (p, (φ x).2 p) (f p v)) →
            ∃ η, ∃ ζ ∈ realFunctions S n,
              HasVariation j J b (x.1, (φ x).1) (φ x).2 (0, η) ζ fun p => f p) ∧
        (∀ e (y : (Fin m → ℝ) × C(S, Fin n → ℂ)), ⇑y.2 ∈ realFunctions S n → π y = y →
          HasVariation j J b (x.1, (φ x).1) (φ x).2 (e, y.1) y.2 (fun _ _ => 0) →
            ∃! a, fderiv ℝ φ x (e, a) = y) ∧
        ∀ O ∈ 𝓝 x, ∀ᶠ s in 𝓝 (x.1, φ x), π s.2 = s.2 → IsFamilySolution j J b s.1 s.2 →
          ∃ a, (s.1, a) ∈ O ∧ φ (s.1, a) = s.2 := by
  obtain ⟨hker', κ, d, l, l', hκ, hl, hκπ⟩ := exists_invariant_coordinates h hker hπ hπr hπl
  obtain ⟨r, hr, y, z, h1, h2, hy0, hz0, -, h3, ε, hε, h4⟩ :=
    exists_solutions_of_coordinates h hs y₀ z₀ hker' κ hκ
  obtain ⟨ε₁, hε₁, h5⟩ := hπs
  obtain ⟨ε₂, hε₂, h6⟩ :=
    exists_forall_hasVariation h hs y₀ (fun i => (z₀ i).1) (fun i => (z₀ i).2) hker
  obtain ⟨ε₃, hε₃, h7⟩ := exists_forall_eq_zero h hs y₀ z₀ hker' κ hκ
  let M : P × (Fin d → ℝ) →L[ℝ] P × (Fin D → ℝ) := (ContinuousLinearMap.id ℝ P).prodMap l
  let φ (x : P × (Fin d → ℝ)) : (Fin m → ℝ) × C(S, Fin n → ℂ) := (y (M x), z (M x))
  have hφ0 : φ 0 = 0 := by simp only [φ, map_zero, hy0, hz0, Prod.mk_zero_zero]
  have hM : ∀ᶠ x in 𝓝 0, M x ∈ ball 0 r :=
    M.continuous.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds 0 hr)
  have hφc : ContinuousAt φ 0 := ContinuousAt.comp_of_eq (g := fun x => (y x, z x))
    (h1.continuousOn.continuousAt (ball_mem_nhds 0 hr)) M.continuous.continuousAt (map_zero M)
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in 𝓝 0, ‖x.1‖ < ε ∧ ‖φ x‖ < ε :=
    (continuousAt_fst.norm.eventually_lt continuousAt_const (by simpa)).and
      (hφc.norm.eventually_lt continuousAt_const (by simpa [hφ0]))
  have hπφ : ∀ᶠ x in 𝓝 0, ‖π (φ x)‖ < ε :=
    (π.continuous.continuousAt.comp hφc).norm.eventually_lt continuousAt_const (by simpa [hφ0])
  obtain ⟨r', hr', h8⟩ := Metric.eventually_nhds_iff_ball.1 ((hM.and hπφ).and
    (((hsmall ε hε).and (hsmall ρ h.pos)).and ((hsmall ε₁ hε₁).and
      ((hsmall ε₂ hε₂).and (hsmall ε₃ hε₃)))))
  have hφ : ContDiffOn ℝ ∞ φ (ball 0 r') :=
    h1.comp M.contDiff.contDiffOn fun x hx => (h8 x hx).1.1
  have hφS : ContMDiffOn (𝓘(ℝ, P × (Fin d → ℝ)).prod (𝓡∂ 2)) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : (P × (Fin d → ℝ)) × S => (φ x.1).2 x.2) (ball 0 r' ×ˢ univ) :=
    h2.comp ((M.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      fun x hx => ⟨(h8 x.1 hx.1).1.1, hx.2⟩
  have hsol (x : P × (Fin d → ℝ)) (hx : x ∈ ball 0 r') : IsFamilySolution j J b x.1 (φ x) :=
    ⟨(h3 (M x) (h8 x hx).1.1).1, (h3 (M x) (h8 x hx).1.1).2.2⟩
  have hκφ (x : P × (Fin d → ℝ)) (hx : x ∈ ball 0 r') : κ (φ x) = l x.2 :=
    (h3 (M x) (h8 x hx).1.1).2.1
  have hu (e : P) (s : (Fin m → ℝ) × C(S, Fin n → ℂ)) (he : ‖e‖ < ε) (hs : ‖s‖ < ε)
      (h9 : IsFamilySolution j J b e s) (hπs : π s = s) : φ (e, l' (κ s)) = s := by
    obtain ⟨-, h10, h11⟩ := h4 e s.1 s.2 h9.1 he ((norm_fst_le s).trans_lt hs)
      ((norm_snd_le s).trans_lt hs) h9.2
    have h12 : M (e, l' (κ s)) = (e, κ s) := Prod.ext rfl ((hκπ s).symm.trans (congrArg κ hπs))
    exact Prod.ext ((congrArg y h12).trans h10) ((congrArg z h12).trans h11)
  have hinv (x : P × (Fin d → ℝ)) (hx : x ∈ ball 0 r') : π (φ x) = φ x := by
    obtain ⟨⟨-, h9⟩, ⟨h10, -⟩, h11, -⟩ := h8 x hx
    have h12 := hu x.1 (π (φ x)) h10.1 h9 (h5 _ _ h11.1 h11.2 (hsol x hx)) (hπ _)
    rwa [hκπ, hl, hκφ x hx, hl, eq_comm] at h12
  refine ⟨d, r', φ, hr', hφ, hφS, hφ0, fun x hx x' hx' hxx => ?_, fun x hx => ⟨hinv x hx,
    hsol x hx, ?_, fun e y' hy' hπy hv => ?_, fun O hO => ?_⟩⟩
  · obtain ⟨h9, h10⟩ := Prod.ext_iff.1 hxx
    refine Prod.ext h9 ?_
    rw [← hl x.2, ← hκφ x hx, ← hl x'.2, ← hκφ x' hx']
    exact congrArg (fun s => l' (κ s)) h10
  · obtain ⟨-, -, -, h9, -⟩ := h8 x hx
    exact h6 x.1 (φ x).1 (φ x).2 (hsol x hx).1 h9.1 ((norm_fst_le _).trans_lt h9.2)
      (fun p => ((φ x).2.norm_coe_le_norm p).trans_lt ((norm_snd_le _).trans_lt h9.2)) (hsol x hx).2
  · obtain ⟨-, ⟨-, h9⟩, -, -, h10⟩ := h8 x hx
    obtain ⟨hDr, hDv⟩ :=
      hasVariation_fderiv_solution h hφ hφS hsol hx h9.1 h9.2 (e, l' (κ y'))
    have hκD (a : Fin d → ℝ) : κ (fderiv ℝ φ x (e, a)) = l a := by
      have hr := isOpen_ball.mem_nhds hx
      have h11 := (κ.hasFDerivAt.comp x
        ((hφ.contDiffAt hr).differentiableAt (by simp)).hasFDerivAt).unique
          ((l ∘L .snd ℝ P _).hasFDerivAt.congr_of_eventuallyEq (mem_of_superset hr hκφ))
      exact DFunLike.congr_fun h11 (e, a)
    have h11 := hv.sub h (mem_ball_zero_iff.2 (max_lt h9.1 ((norm_fst_le _).trans_lt h9.2)))
      (fun p => mem_ball_zero_iff.2 (((φ x).2.norm_coe_le_norm p).trans_lt
        ((norm_snd_le _).trans_lt h9.2))) ((hsol x hx).1.1.mdifferentiable (by simp))
          (hy'.1.mdifferentiable (by simp)) (hDr.1.mdifferentiable (by simp)) hDv
    rw [Prod.mk_sub_mk, sub_self] at h11
    obtain ⟨h12, h13⟩ := h7 x.1 (φ x).1 (φ x).2 (hsol x hx).1 h10.1 ((norm_fst_le _).trans_lt h10.2)
      (fun p => ((φ x).2.norm_coe_le_norm p).trans_lt ((norm_snd_le _).trans_lt h10.2))
        (hsol x hx).2 _ (⟨y'.2, hy'⟩ - ⟨_, hDr⟩) (by simpa using! h11) (by
          refine (map_sub κ y' (fderiv ℝ φ x (e, l' (κ y')))).trans ?_
          rw [hκD, ← hκπ, hπy, sub_self])
    refine ⟨l' (κ y'), ?_, fun a ha => ?_⟩
    · exact (Prod.ext (sub_eq_zero.1 h12) (DFunLike.coe_injective
        (congrArg Subtype.val (sub_eq_zero.1 h13)))).symm
    · rw [← hl a, ← hκD, ha]
  · have h9 : ContinuousAt (fun s : P × (Fin m → ℝ) × C(S, Fin n → ℂ) => (s.1, l' (κ s.2)))
        (x.1, φ x) := by fun_prop
    have h10 : (x.1, l' (κ (φ x))) = x := by rw [hκφ x hx, hl]
    have h11 := (h8 x hx).2.1.1
    filter_upwards [h9.eventually (h10.symm ▸ hO),
      continuousAt_fst.norm.eventually_lt continuousAt_const h11.1,
      continuousAt_snd.norm.eventually_lt continuousAt_const h11.2] with s h12 h13 h14 hπs hss
    exact ⟨_, h12, hu s.1 s.2 h13 h14 hss hπs⟩

end BareCurves
