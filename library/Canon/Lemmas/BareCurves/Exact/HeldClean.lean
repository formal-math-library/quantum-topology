/-
Lemmas only: clean solutions stay clean when the labels change a little.
-/
import Canon.Lemmas.BareCurves.CleanSurfaces
import Canon.Lemmas.BareCurves.NearCurveMaps
import Canon.Lemmas.BareCurves.Exact.HeldSolutions
import Canon.Lemmas.BareCurves.Exact.Joined
import Canon.Lemmas.BareCurves.Exact.SheetFunctions
import Canon.Lemmas.BareCurves.PathLevel.MixedChange

/-!
# Clean curves for changed labels

Near a clean solution of an exact family of perturbations all curves for labels near those of the
family are clean, too.

## Main results

* `BareCurves.IsClean.eventually_exactApproach`: curves near a clean one are clean.
* `BareCurves.IsTamedFamily.exists_templates_of_isHeldCurve`: near an embedded curve, small changes
  of the labels are changes of the coefficients of finitely many templates.
* `BareCurves.Family.IsExact.exists_forall_isClean`: if the solutions of an exact family on which
  a function has its value in a compact interval are clean, so are the curves for nearby labels.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X}

/-- **Curves near a clean curve are clean**, for a smooth family of almost complex structures. -/
theorem IsClean.eventually_exactApproach {σ : SymplecticForm 𝓘(ℝ, E) X} {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}
    {u : BareMap (range i)} (hu : IsClean E u) (hJ : IsSmoothFamily J' e₀) (hσ : σ.IsTamed (J' e₀))
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hh : u.IsHolomorphic fun _ => J' e₀) (Q : Finset u.carrier) :
    ∀ᶠ x in 𝓝 e₀ ×ˢ u.exactApproach Q, x.2.1.IsHolomorphic (fun _ => J' x.1) → IsClean E x.2.1 := by
  have hJ1 : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  let l : Filter (P × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 e₀ ×ˢ u.exactApproach Q) ⊓ 𝓟 {x | x.2.1.IsHolomorphic fun _ => J' x.1}
  have hl : Tendsto Prod.fst l (𝓝 e₀) := tendsto_fst.mono_left inf_le_left
  have hl' : ∀ᶠ x in l, x.2.1.IsHolomorphic fun _ => J' x.1 :=
    mem_inf_of_right (mem_principal_self _)
  refine eventually_inf_principal.1 ?_
  filter_upwards [exists_diffeomorph_of_approach (l := l) (J' := fun x => J' x.1) (v := Prod.snd) hi
    hc hJ1.self_of_nhds hσ hh hu (hl.eventually hJ1) (hJ.tendsto_structureAt hl)
    (hJ.exists_lipschitzOnWith hl) (tendsto_snd.mono_left inf_le_left) hl'
    (hu.eventually_isClean hi hc hJ1.self_of_nhds hσ hh), hl'] with x ⟨e, he⟩ hx
  exact he x.2.1 e hx.1 rfl

variable [SigmaCompactSpace X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {O : Set X} {N n : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X}

/-- **Templates of the target** for the curves near an embedded one that solve the equation for
labels near the given ones. -/
theorem IsTamedFamily.exists_templates_of_isHeldCurve (h : IsTamedFamily w σ J J₀ i)
    (hR : IsTemplate (range i) R) {D : Labels σ J (range i) n (Fin N → ℝ)} {α : Fin N → X → ℝ}
    (hα : ∀ j, Continuous (α j)) (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1) {t : T}
    {u : BareMap (range i)} (hu : Injective u.toFun) {k : Fin n}
    (huD : ∀ j p, α j (u.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, D.label t u k p' j = D.label t u k p j)
    {b : ℝ} (hb : 0 ≤ b)
    (hD : ∀ p x, IsWithin (σ t) (J t) b x (∑ j, D.label t u k p j • R j x) 0)
    (P : Finset u.carrier) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X) (c : Fin N' → ℝ), IsTemplate (range i) R' ∧
      (∀ x, IsWithin (σ t) (J t) b x (∑ l, c l • R' l x) 0) ∧
      (∀ p, movedField R' (J₀ t) c (u.toFun p) =
        movedField R (J₀ t) (D.label t u k p) (u.toFun p)) ∧
      ∀ 𝒩 ∈ 𝓝 c, ∀ U : Set (u.carrier × X), IsOpen U → (∀ p, (p, u.toFun p) ∈ U) →
        ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ D.near t u k P,
          eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier → ∀ g,
          IsHeldCurve (J₀ x.2.1.1) R α x.1 x.2.1.2.1 (D.label x.2.1.1 x.2.1.2.1 x.2.2) g →
            ∃ c' ∈ 𝒩, ∀ q, (∃ p, (p, x.2.1.2.1.toFun q) ∈ U) ∧
              movedField R (J₀ x.2.1.1) (g q) (x.2.1.2.1.toFun q) =
                movedField R' (J₀ x.2.1.1) c' (x.2.1.2.1.toFun q) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have := u.neBot_punctured
  obtain ⟨K, hK, hKi, hRK⟩ := hR.exists_support
  let C (j : Fin N) : Set X := K ∩ {x | α j x ≤ -1}
  let W (j : Fin N) : Set X := {x | α j x < -1 / 2}
  have hRC {j x} (hx : R j x ≠ 0) : x ∈ C j := ⟨not_not.1 fun h => hx (hRK j x h), hαR j x hx⟩
  obtain ⟨r, p, χ, hpP, hχ, hχ0, hχ1, U₀, hU₀, huU₀, hf⟩ := exists_sheetFunctions
    (E := E) u.continuous_toFun (C := C) (W := W) (fun j => isOpen_lt (hα j) continuous_const)
    (fun j => ⟨hK.inter_right (isClosed_le (hα j) continuous_const), fun x hx =>
      hx.2.out.trans_lt (by norm_num : (-1 : ℝ) < -1 / 2)⟩) (fun _ _ _ _ h => hu h) P.finite_toSet
  let e : Fin (r * N) ≃ Fin r × Fin N := finProdFinEquiv.symm
  let R' (l : Fin (r * N)) : EndoField E X := fun x => χ (e l).1 x • R (e l).2 x
  have hsum (x : X) (g : Fin r → Fin N → ℝ) : ∑ l, g (e l).1 (e l).2 • structureAt (R' l) x =
      ∑ l, χ l x • ∑ j, g l j • structureAt (R j) x := by
    refine (Equiv.sum_comp e fun q => g q.1 q.2 • χ q.1 x • structureAt (R q.2) x).trans
      ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun l _ => ?_))
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hsum' {x : X} {q : u.carrier} (hx : (q, x) ∈ U₀) {f : u.carrier → Fin N → ℝ}
      (hf' : ∀ j q, u.toFun q ∈ W j → ∀ᶠ q' in 𝓝 q, f q' j = f q j) :
      ∑ l, χ l x • ∑ j, f (p l) j • structureAt (R j) x = ∑ j, f q j • structureAt (R j) x := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    by_cases hj : R j x = 0
    · rw [show structureAt (R j) x = 0 from hj, smul_zero, smul_zero]
    · rw [hf j (f · j) (hf' j) (q, x) hx (hRC hj)]
  refine ⟨r * N, R', fun l => D.label t u k (p (e l).1) (e l).2, ⟨fun l x => ?_, K, hK, hKi,
    fun l x hx => ?_⟩, fun x => ?_, fun q => ?_, fun 𝒩 h𝒩 U hU huU => ?_⟩
  · exact (hR.isSmoothEndoAt _ x).smul (hχ _ x)
  · show χ _ x • R _ x = 0
    rw [hRK _ x hx, smul_zero]
  · rw [show ∑ l, D.label t u k (p (e l).1) (e l).2 • R' l x = _ from
      hsum x fun l => D.label t u k (p l)]
    exact isWithin_sum_smul (h.isTamed t) (hχ0 · x) (hχ1 x) hb fun l => hD (p l) x
  · refine congrArg (conjugateStructure (E := E) _) ((hsum _ fun l => D.label t u k (p l)).trans
      (hsum' (huU₀ q) fun j q hq => huD j q (hq.out.trans (by norm_num))))
  obtain ⟨δ, hδ, hδ𝒩⟩ := Metric.mem_nhds_iff.1 h𝒩
  -- the domains of the curves
  let U₁ : Set (u.carrier × X) := (U ∩ U₀) ∩ ⋂ j, {x | |α j x.2 - α j (u.toFun x.1)| < 1 / 2}
  have hU₁ : IsOpen U₁ := (hU.inter hU₀).inter (isOpen_iInter_of_finite fun j => isOpen_lt
    (((hα j).comp continuous_snd).sub ((hα j).comp (u.continuous_toFun.comp continuous_fst))).abs
    continuous_const)
  have huU₁ (q) : (q, u.toFun q) ∈ U₁ := ⟨⟨huU q, huU₀ q⟩, mem_iInter.2 fun j => by simp⟩
  have hO₁ : IsOpen (range p)ᶜ := (finite_range p).isClosed.isOpen_compl
  have hPO₁ : ↑P ⊆ (range p)ᶜ := fun q hq => by
    rintro ⟨l, rfl⟩
    exact hpP l hq
  have h1 : ∀ᶠ x in D.near t u k P,
      (eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
        ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ x.1.2.1.carrier, EqOn θ x.1.2.2 (range p)ᶜᶜ ∧
          ∀ q, (q, x.1.2.1.toFun (θ q)) ∈ U₁) ∧
      ∀ l, ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 (p l)) - D.label t u k (p l)‖ ≤ δ / 3 := by
    refine Labels.mem_near.2 ⟨_, hO₁, hPO₁, δ / 3, by positivity, ?_⟩
    filter_upwards [(eventually_nearly_exists_diffeomorph h.isSmoothEmbedding
      (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) (h.isLagrangianEmbedding t)
      h.isClosed_range u P hO₁ hPO₁
      (eventually_forall_mem_of_isHomeomorph u P hU₁ huU₁)).prod_inr _] with x hx l hl
    exact ⟨fun hχ => (hx hχ).imp fun θ hθ => ⟨hθ.1, hθ.2 θ.toHomeomorph.isHomeomorph⟩,
      fun l => hl _ (not_not.2 ⟨l, rfl⟩)⟩
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ δ / 3 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
  filter_upwards [h1.prod_inr _, h2.prod_inl _] with x ⟨hx, hx'⟩ hs hχ g hg
  obtain ⟨θ, hθ, hθU⟩ := hx hχ
  refine ⟨fun l => g (θ (p (e l).1)) (e l).2, hδ𝒩 ?_, θ.surjective.forall.2 fun q =>
    ⟨⟨q, (hθU q).1.1⟩, ?_⟩⟩
  · refine Metric.mem_ball.2 ((dist_pi_lt_iff hδ).2 fun l => ?_)
    have h3 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
      (hg.norm_sub_le (θ (p (e l).1))) (hθ (not_not.2 ⟨(e l).1, rfl⟩) ▸ hx' (e l).1))
    have h4 : ‖g (θ (p (e l).1)) (e l).2 - D.label t u k (p (e l).1) (e l).2‖ ≤ x.1 + δ / 3 :=
      (norm_le_pi_norm (_ : Fin N → ℝ) (e l).2).trans h3
    rw [dist_eq_norm]
    linarith
  · refine congrArg (conjugateStructure (E := E) _) ((hsum _ fun l => g (θ (p l))).trans
      (hsum' (f := fun q => g (θ q)) (hθU q).1.2 fun j q hq => ?_)).symm
    refine (θ.continuous.tendsto q).eventually (hg.eventually_eq j (θ q) ?_)
    have h3 := (abs_lt.1 (mem_iInter.1 (hθU q).2 j).out).2
    have h4 := hq.out
    linarith

/-- **Curves near a clean solution are clean**, also for labels near those of the family. -/
theorem IsTamedFamily.eventually_isClean_of_isHeldCurve (h : IsTamedFamily w σ J J₀ i)
    (hR : IsTemplate (range i) R) {D : Labels σ J (range i) n (Fin N → ℝ)} {α : Fin N → X → ℝ}
    (hα : ∀ j, Continuous (α j)) (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1) {t : T}
    {u : BareMap (range i)} (hu : IsClean E u) {k : Fin n}
    (huk : u.IsHolomorphic fun p => movedField R (J₀ t) (D.label t u k p))
    (huD : ∀ j p, α j (u.toFun p) < 0 → ∀ᶠ p' in 𝓝 p, D.label t u k p' j = D.label t u k p j)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (hD : ∀ p x, IsWithin (σ t) (J t) b x (∑ j, D.label t u k p j • R j x) 0)
    (hj : ∀ p, IsJoined (σ t) (u.toFun p) (J t (u.toFun p))
      (movedField R (J₀ t) (D.label t u k p) (u.toFun p))) (P : Finset u.carrier) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ D.near t u k P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier → ∀ g,
        IsHeldCurve (J₀ x.2.1.1) R α x.1 x.2.1.2.1 (D.label x.2.1.1 x.2.1.2.1 x.2.2) g →
          IsClean E x.2.1.2.1 := by
  obtain ⟨N', R', c, hR', hc, huc, hnear⟩ :=
    h.exists_templates_of_isHeldCurve hR hα hαR hu.2.1 huD hb hD P
  have hJ' := hR'.isSmoothFamily_movedField (h.isSmoothFamily' t) fun x =>
    isUnit_one_add_of_isWithin (h.isTamed t) hb hb' (hc x)
  have hA : IsSmoothFamily (fun e : T × (Fin N' → ℝ) => J e.1) (t, c) :=
    IsSmoothFamily.comp (g := Prod.fst) (h.isSmoothFamily t) univ_mem (by fun_prop)
  have hj' (p) : IsJoined (σ t) (u.toFun p) (J t (u.toFun p))
      (movedField R' (J₀ t) c (u.toFun p)) := by
    rw [huc]
    exact hj p
  obtain ⟨J'', hJ'', hσ, hJu, -⟩ := exists_isSmoothFamily_eq_of_isJoined (e₀ := (t, c))
    (A := fun e : T × (Fin N' → ℝ) => J e.1) (S := u.carrier)
    (J' := fun e _ => movedField R' (J₀ e.1) e.2) hA (h.isTamed t) u.continuous_toFun
    ⟨fun _ => hJ', fun p => .of_forall fun _ => rfl⟩ (fun _ _ _ => .of_forall fun _ => rfl) hj'
  obtain ⟨𝒩, h𝒩, U, hU, hJU⟩ := mem_prod_iff.1 hJu
  obtain ⟨U', hU', huU', hUU'⟩ := mem_nhdsSet_iff_exists.1 hU
  have huU (p) : (p, u.toFun p) ∈ U' := huU' ⟨p, rfl⟩
  have hh : u.IsHolomorphic fun _ => J'' (t, c) := (isHolomorphic_congr fun p =>
    (huc p).symm.trans (hJU (mk_mem_prod (mem_of_mem_nhds h𝒩) (hUU' (huU p)))).symm).1 huk
  obtain ⟨𝒩₁, h𝒩₁, 𝓑, h𝓑, h1⟩ := mem_prod_iff.1 (hu.eventually_exactApproach hJ'' hσ
    (h.isLagrangianEmbedding t) h.isClosed_range hh P)
  obtain ⟨A₁, hA₁, 𝒩₂, h𝒩₂, h2⟩ := mem_nhds_prod_iff.1 (inter_mem h𝒩 h𝒩₁)
  have h3 : Tendsto Prod.fst (D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  have h4 : ∀ᶠ x in D.near t u k P, x.1.1 ∈ A₁ ∧ x.1.2 ∈ 𝓑 := h3.eventually
    ((Filter.Eventually.prod_inl hA₁ _).and (Filter.Eventually.prod_inr (mem_inf_of_left h𝓑) _))
  filter_upwards [hnear 𝒩₂ h𝒩₂ U' hU' huU, h4.prod_inr _] with x hx ⟨hxA, hx𝓑⟩ hχ g hg
  obtain ⟨c', hc', hq⟩ := hx hχ g hg
  have h5 := h2 (mk_mem_prod hxA hc')
  refine h1 (mk_mem_prod h5.2 hx𝓑) ((isHolomorphic_congr fun q => ?_).1 hg.isHolomorphic)
  obtain ⟨⟨p, hp⟩, h6⟩ := hq q
  exact h6.trans (hJU (mk_mem_prod h5.1 (hUU' hp))).symm

variable {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ}
  {A : Set T} {ε₁ : ℝ} {Λ : Family σ J J₀ (range i)} {ε : ℝ} {ρ : T → BareMap (range i) → ℝ}

/-- **Clean solutions stay clean** when the labels of an exact family change a little. -/
theorem Family.IsExact.exists_forall_isClean (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hA : IsCompact A) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁)
    (hε' : ε < 1)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    (hρ : IsMapContinuous σ J (range i) ρ) {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}
    (he : Λ.IsExact 𝒜 m A O ρ R W D)
    (hD : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0)
    {α : Fin N → X → ℝ} (hα : ∀ j, Continuous (α j)) (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1)
    (hαW : ∀ j x, α j x < 0 → x ∈ W j) {c c' : ℝ} (hc : 0 < c)
    (hclean : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, ρ t u ∈ Icc c c' → IsClean E u) :
    ∃ s > 0, ∀ t ∈ A, ∀ u : BareMap (range i), m ≤ eulerCharacteristic u.carrier →
      (∃ a ∈ 𝒜, HasClass (range i) u.toFun a) → ρ t u ∈ Icc c c' → ∀ k g,
        IsHeldCurve (J₀ t) R α s u (D.label t u k) g → IsClean E u := by
  have hR := he.isWindowed.isTemplate
  have hε1 : ε < ε₁ := by linarith
  obtain ⟨r, hr, hDr⟩ := he.exists_isUnit
  obtain ⟨s, hs, h2⟩ := he.exists_forall_isCurveWithin (𝒜 := 𝒜) (m := m) h hε₀ hε1 hΛ hA one_pos
  let 𝒢 (s' : ℝ) : Set (T × BareMap (range i)) := {q | q.1 ∈ A →
    m ≤ eulerCharacteristic q.2.carrier → (∃ a ∈ 𝒜, HasClass (range i) q.2.toFun a) →
    ρ q.1 q.2 ∈ Icc c c' → ∀ k g, IsHeldCurve (J₀ q.1) R α s' q.2 (D.label q.1 q.2 k) g →
      IsClean E q.2}
  have h𝒢 {t} (ht : t ∈ A) {u} (hu : u ∈ Λ.solutions 𝒜 m t) (P) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P),
        m ≤ eulerCharacteristic x.2.2.1.carrier →
          eulerCharacteristic x.2.2.1.carrier ≤ eulerCharacteristic u.carrier →
            (x.2.1, x.2.2.1) ∈ 𝒢 x.1 := by
    by_cases hρu : ρ t u ∈ Icc c c'
    swap
    · filter_upwards [((hρ t u P).eventually (isClosed_Icc.isOpen_compl.mem_nhds hρu)).prod_inr _]
        with x hx _ _ _ _ _ hx' using absurd hx' hx
    have hρ0 := hc.trans_le hρu.1
    have hχ := he.eulerCharacteristic_eq t ht u hu hρ0
    let p (x : ℝ × T × Σ v : BareMap (range i), u.carrier → v.carrier) : Prop :=
      x.2.1 ∈ A ∧ m ≤ eulerCharacteristic x.2.2.1.carrier ∧
        (∃ a ∈ 𝒜, HasClass (range i) x.2.2.1.toFun a) ∧ ρ x.2.1 x.2.2.1 ∈ Icc c c' ∧
          ∃ k g, IsHeldCurve (J₀ x.2.1) R α x.1 x.2.2.1 (D.label x.2.1 x.2.2.1 k) g ∧
            ¬ IsClean E x.2.2.1
    suffices hp : ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P), ¬ p x by
      filter_upwards [hp] with x hx hx1 _ hxA _ hcl hxρ k g hg
      by_contra h4
      exact hx ⟨hxA, hx1, hcl, hxρ, k, g, hg, h4⟩
    by_contra hn
    have := frequently_iff_neBot.1 (not_eventually.1 hn)
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ) ×ˢ (𝓝 t ×ˢ nearly (σ t) (J t) u P) ⊓
      𝓟 {x | ¬¬p x})
    have hlp : ∀ᶠ x in (l : Filter _), p x :=
      mem_of_superset (hl (mem_inf_of_right (mem_principal_self _))) fun x hx => not_not.1 hx
    have hl1 := hl.trans inf_le_left
    have hl2 : Tendsto Prod.snd (l : Filter (ℝ × T × Σ v : BareMap (range i), u.carrier →
      v.carrier)) (𝓝 t ×ˢ nearly (σ t) (J t) u P) := tendsto_snd.mono_left hl1
    have : Nonempty (Fin Λ.number) := ⟨⟨0, Λ.number_pos⟩⟩
    choose! k g hkg using fun x (hx : p x) => hx.2.2.2.2
    obtain ⟨k₀, hk₀⟩ := D.exists_tendsto_near l hl2 k
    have hsmall {η : ℝ} (hη : 0 < η) : ∀ᶠ x in (l : Filter (ℝ × T × Σ v : BareMap (range i),
        u.carrier → v.carrier)), x.1 ≤ η := by
      have h5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ η := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hη)
      exact hl1 (h5.prod_inl _)
    have hu₀ (p x) : IsUnit (1 + ∑ j, D.label t u k₀ p j • structureAt (R j) x : E →L[ℝ] E) :=
      (hDr t u k₀ p _ (by simpa using hr.le)).2 x
    have hJ₀ := (h.isSmoothFamily' t).isAlmostComplexStructure
    have huk : u.IsHolomorphic fun p => movedField R (J₀ t) (D.label t u k₀ p) := by
      refine hlim.isHolomorphic l (fun x => x.2.1) (fun x => x.2.2.1)
        (fun x p => movedField R (J₀ x.2.1) (g x p)) ?_ t ht u P (fun x => x.2.2.2) hl2 _
        (fun p x => conjugateStructure_mul_self (E := E) (hu₀ p x) (hJ₀.comp_self x))
        (hR.contMDiff_movedField hJ₀ (D.contMDiff t u k₀) hu₀) fun O hO hPO K hK δ hδ => ?_
      · filter_upwards [hlp, hsmall hs] with x hx hxs
        exact (h2 _ hx.1 _ hx.2.1 hx.2.2.1 (hc.trans_le hx.2.2.2.1.1) (k x) (g x)
          (fun p => ((hkg x hx).1.norm_sub_le p).trans hxs) (hkg x hx).1.isHolomorphic).1
      · have h5 := h.eventually_forall_isWithin_movedField hR
          (isCompact_range (D.contMDiff t u k₀).continuous) (by
            rintro _ ⟨p, rfl⟩ x
            exact hu₀ p x) t hK hδ
        rw [nhds_prod_eq] at h5
        obtain ⟨S, hS, S', hS', h5⟩ := eventually_prod_iff.1 h5
        obtain ⟨η, hη, h6⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hS'
        have h7 : ∀ᶠ x in D.near t u k₀ P,
            ∀ p ∉ O, ‖D.label x.1.1 x.1.2.1 x.2 (x.1.2.2 p) - D.label t u k₀ p‖ ≤ η / 2 :=
          Labels.mem_near.2 ⟨O, hO, hPO, η / 2, half_pos hη, .of_forall fun _ _ h => h⟩
        filter_upwards [hlp, (tendsto_fst.comp hl2).eventually hS, hsmall (half_pos hη),
          hk₀.eventually h7] with x hx h8 h9 h10 p hp y hy
        have h11 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
          ((hkg x hx).1.norm_sub_le (x.2.2.2 p)) (h10 p hp))
        have h12 := h5 h8 (h6 (x := g x (x.2.2.2 p) - D.label t u k₀ p) (by
          rw [mem_closedBall_zero_iff]
          linarith)) _ (mem_range_self p) y hy
        rwa [add_sub_cancel] at h12
    obtain ⟨G, -, huG, hGD⟩ := he.exists_isMapOpen t ht u hu hρ0
    have hcu : IsCurveWithin σ J 𝒜 m A ε t u fun p => movedField R (J₀ t) (D.label t u k₀ p) :=
      { mem := ht
        comp_self := fun p x => conjugateStructure_mul_self (E := E) (hu₀ p x) (hJ₀.comp_self x)
        isWithin := fun p => by
          rw [← he.branch_eq t u hρ0]
          exact hΛ t ht u k₀ p _
        isHolomorphic := huk
        le_eulerCharacteristic := hu.2.1
        exists_hasClass := hu.2.2 }
    have h5 := h.eventually_isClean_of_isHeldCurve hR hα hαR (hclean t ht u hu hρu) huk
      (fun j p hp => hGD (t, u) huG k₀ j p (hαW j _ hp)) hε₀ hε' (hD t ht u k₀)
      (hlim.isJoined hε₀ hε.le (h.isSmoothFamily t).isAlmostComplexStructure (h.isTamed t) hcu) P
    obtain ⟨x, hx, h6⟩ := (hlp.and (((tendsto_fst.mono_left hl1).prodMk hk₀).eventually h5)).exists
    exact (hkg x hx).2 (h6 (hχ.trans_le hx.2.1) (g x) (hkg x hx).1)
  obtain ⟨δ, hδ, h1⟩ := hlim.exists_forall_mem h (Λ := Λ) fun t ht u hu P => h𝒢 ht hu P
  obtain ⟨s', hs', h3⟩ := he.exists_forall_isCurveWithin (𝒜 := 𝒜) (m := m) h hε₀ hε1 hΛ hA hδ
  refine ⟨min s' δ, lt_min hs' hδ, fun t ht u hu1 hu2 hρu k g hg => ?_⟩
  obtain ⟨h4, h5⟩ := h3 t ht u hu1 hu2 (hc.trans_le hρu.1) k g
    (fun p => (hg.norm_sub_le p).trans (min_le_left _ _)) hg.isHolomorphic
  exact h1 t u _ k h4 h5 ht hu1 hu2 hρu k g ⟨fun p => (hg.norm_sub_le p).trans (min_le_right _ _),
    hg.eventually_eq, hg.isHolomorphic⟩

end BareCurves
