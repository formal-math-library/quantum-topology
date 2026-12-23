/-
The operator of the master equation and the canonical BV Laplacian of the residual fields.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ResidualLaplacian
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator

/-!
# The canonical BV Laplacian in the master equation

The residual fields of a BF-like theory with `|ι|` components form an odd symplectic space, of which
the residual coordinates are Darboux coordinates.  So the operator `ħ² Δ + Ω` of the modified
quantum master equation contains the canonical BV Laplacian `Δ` of this space, whatever the
coordinates.

## Main results

* `FieldTheoryResults.BVBFV.coordinateLaplacian_comap`: the Laplacian in coordinates is the canonical one.
* `FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_comap`: the operator of the master equation, for any
  residual fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.masterOperator_ofBases`: the same for the residual fields
  `H(M, ∂₁M)[1] ⊕ H(M, ∂₂M)[d - 2]` and all dual bases of them.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV FurtherNotions.OddSymplectic

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ}
  {E : ℤ → Type} [∀ g, AddCommGroup (E g)] [∀ g, Module ℝ (E g)] {d d' : ι × ρ → ℤ}

variable (P) in
/-- The linear map from residual coordinates to a graded space that sends the unit vectors to given
vectors and keeps the boundary fields. -/
def coordinateMap (x : ∀ a, E (d a)) (ξ : ∀ a, E (d' a)) (hd : ∀ a, d a = 1 - deg a.2)
    (hd' : ∀ a, d' a = deg a.2 - 2) : GradedMap (compositeSpace n P.N ι ρ P.aPart deg)
      ((GradedSpace.ofDegrees E).prod (compositeFields n P.N ι P.aPart)) 0 where
  components
    | Sum.inl (true, a) => [⟨Sum.inl ⟨d a⟩, LinearMap.toSpanSingleton ℝ (E (d a)) (x a)⟩]
    | Sum.inl (false, a) => [⟨Sum.inl ⟨d' a⟩, LinearMap.toSpanSingleton ℝ (E (d' a)) (ξ a)⟩]
    | Sum.inr c => [⟨Sum.inr c, LinearMap.id (R := ℝ)
        (M := sideForms n P.N (bif c.1 then P.aPart else P.aPartᶜ) c.2.2)⟩]
  degree_eq
    | Sum.inl (true, a), c, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (hd a).trans (add_zero _).symm
    | Sum.inl (false, a), c, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (hd' a).trans (add_zero _).symm
    | Sum.inr a, c, h => by
      obtain rfl := List.mem_singleton.1 h
      exact (add_zero _).symm

variable [Fintype ι] [DecidableEq ι] {b : ∀ g h, E g →ₗ[ℝ] E h →ₗ[ℝ] ℝ}

/-- **The Laplacian in coordinates is the canonical BV Laplacian.** -/
theorem coordinateLaplacian_comap [Fintype ρ] [DecidableEq ρ] {x : ∀ a, E (d a)}
    {ξ : ∀ a, E (d' a)} {hd : ∀ a, d a = 1 - deg a.2} {hd' : ∀ a, d' a = deg a.2 - 2}
    {R : Type} [CommRing R] [Algebra ℝ R] (hb : IsOddSymplectic b)
    (h : IsDarbouxBasis b x ξ fun a => koszulSign ℝ 1 (1 + n * (1 - deg a.2)))
    {F : List ((GradedSpace.ofDegrees E).prod (compositeFields n P.N ι P.aPart)).Point → R}
    (hF : F ∈ formalFunctions _ R) :
    coordinateLaplacian (comap (coordinateMap P x ξ hd hd') F) =
      comap (coordinateMap P x ξ hd hd') (laplacian b F) := by
  set L := coordinateMap P x ξ hd hd'
  rw [h.laplacian_eq hb hF]
  funext l
  let φ := AddMonoidHom.mk' (comap (R := R) L) (comap_add L)
  refine Eq.trans ?_ (congrFun (map_sum φ _ _).symm l)
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  refine Eq.trans ?_ (congrFun (comap_smul L _ _).symm l)
  have e : comap L F (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ :: l) =
      comap L (insertion (leftPoint _ (x (i, r))) (insertion (leftPoint _ (ξ (i, r))) F)) l := by
    have h₁ : L.apply ⟨Sum.inl (false, i, r), (1 : ℝ)⟩ = [leftPoint _ (ξ (i, r))] :=
      congrArg (fun v => [leftPoint _ v]) (one_smul ℝ _)
    have h₂ : L.apply ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ = [leftPoint _ (x (i, r))] :=
      congrArg (fun v => [leftPoint _ v]) (one_smul ℝ _)
    rw [comap_cons, h₁, List.map_singleton, List.sum_singleton, comap_cons, h₂, List.map_singleton,
      List.sum_singleton]
  exact congrArg₂ (· * ·) (map_intCast (algebraMap ℝ R) _).symm e

/-- **The operator of the master equation is `ħ² Δ + Ω` with the canonical BV Laplacian `Δ`** of the
odd symplectic space of residual fields, in which their coordinates are Darboux coordinates. -/
theorem ResidualSpace.masterOperator_comap (W : ResidualSpace P) [DecidableEq W.Res]
    (V : BFLikeTheory n P.M (1 : ι → ℤ)) {d d' : ι × W.Res → ℤ} {x : ∀ a, E (d a)}
    {ξ : ∀ a, E (d' a)} {hd : ∀ a, d a = 1 - W.deg a.2} {hd' : ∀ a, d' a = W.deg a.2 - 2}
    (hb : IsOddSymplectic b)
    (h : IsDarbouxBasis b x ξ fun a => koszulSign ℝ 1 (1 + n * (1 - W.deg a.2)))
    {F : List ((GradedSpace.ofDegrees E).prod (compositeFields n P.N ι P.aPart)).Point → StateRing}
    (hF : F ∈ formalFunctions _ StateRing) :
    W.masterOperator V (comap (coordinateMap P x ξ hd hd') F) =
      comap (coordinateMap P x ξ hd hd') (hbarPower 1 2 • laplacian b F) +
        W.boundaryOperator V (comap (coordinateMap P x ξ hd hd') F) := by
  rw [comap_smul, ← coordinateLaplacian_comap hb h hF]
  rfl

section Components

variable (ι b) in
/-- The sum over the components of a pairing. -/
def componentPairing (g h : ℤ) : (ι → E g) →ₗ[ℝ] (ι → E h) →ₗ[ℝ] ℝ :=
  ∑ i, (b g h).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

omit [DecidableEq ι] in
/-- The value of the pairing. -/
theorem componentPairing_apply (g h : ℤ) (v : ι → E g) (w : ι → E h) :
    componentPairing ι b g h v w = ∑ i, b g h (v i) (w i) := by
  simp [componentPairing, LinearMap.sum_apply]

/-- Vectors with one component. -/
theorem componentPairing_single {g h : ℤ} (i j : ι) (v : E g) (w : E h) :
    componentPairing ι b g h (Pi.single i v) (Pi.single j w) = if i = j then b g h v w else 0 := by
  rw [componentPairing_apply, Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Several copies of an odd symplectic space are an odd symplectic space. -/
theorem isOddSymplectic_componentPairing (hb : IsOddSymplectic b) :
    IsOddSymplectic (componentPairing ι b) := by
  refine ⟨fun g => have := hb.1 g; inferInstance, hb.2.1.subset fun g ⟨v, w, hvw⟩ => ?_,
    fun g h hgh => LinearMap.ext₂ fun v w => ?_, fun g h v w => ?_,
    fun g v hv => funext fun i => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hvw
    exact ⟨v i, w i, hi⟩
  · simp [componentPairing_apply, hb.2.2.1 g h hgh]
  · simp only [componentPairing_apply, hb.2.2.2.1 g h]
  · refine hb.2.2.2.2 g _ fun h w => ?_
    rw [← hv h (Pi.single i w), componentPairing_apply,
      Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same]

/-- Copies of a Darboux basis are a Darboux basis of the copies. -/
theorem isDarbouxBasis_componentPairing {κ : Type} [DecidableEq κ] {d d' : κ → ℤ}
    {x : ∀ r, E (d r)} {ξ : ∀ r, E (d' r)} {ε : κ → ℝ} (h : IsDarbouxBasis b x ξ ε) :
    IsDarbouxBasis (componentPairing ι b) (fun a : ι × κ => Pi.single a.1 (x a.2))
      (fun a : ι × κ => Pi.single a.1 (ξ a.2)) (fun a : ι × κ => ε a.2) where
  degree a := h.degree a.2
  sign a := h.sign a.2
  pairing a a' := by
    rw [componentPairing_single, h.pairing]
    split_ifs <;> simp_all [Prod.ext_iff]
  pairing_left a a' := by rw [componentPairing_single, h.pairing_left, ite_self]
  pairing_right a a' := by rw [componentPairing_single, h.pairing_right, ite_self]
  span g := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hv : v i ∈ Submodule.span ℝ _ := h.span g ▸ Submodule.mem_top
    refine Submodule.span_le
      (p := (Submodule.span ℝ _).comap (LinearMap.single ℝ (fun _ => E g) i)).2 ?_ hv
    rintro w ⟨r, hr | hr⟩ <;> refine Submodule.subset_span ⟨(i, r), ?_⟩
    · left
      obtain ⟨rfl, hr⟩ := Sigma.mk.inj_iff.1 hr
      rw [eq_of_heq hr]
      rfl
    · right
      obtain ⟨rfl, hr⟩ := Sigma.mk.inj_iff.1 hr
      rw [eq_of_heq hr]
      rfl

end Components

variable {gf : GaugeFixing P} (c : ResidualBases gf)

variable (ι) in
/-- The linear map from the coordinates of dual bases of classes to the residual fields with `|ι|`
components. -/
abbrev toResidualFields := coordinateMap (ι := ι) (E := fun g => ι → ResidualFields P g)
  (deg := (ResidualSpace.ofBases c).deg) P
  (fun a => Pi.single a.1 (residualA P a.2.1 (c.basisA a.2.1 a.2.2)))
  (fun a => Pi.single a.1 (residualB P (n + 1 - a.2.1) (c.basisB a.2.1 a.2.2)))
  (fun _ => rfl) fun a => by
    have := a.2.1.2
    show (n : ℤ) - 1 - (n + 1 - a.2.1 : ℕ) = (a.2.1 : ℕ) - 2
    omega

/-- **The operator of the master equation on the cohomological residual fields** is `ħ² Δ + Ω` with
the canonical BV Laplacian `Δ` of `H(M, ∂₁M)[1] ⊕ H(M, ∂₂M)[d - 2]` and its BV form `b`, for every
pair of dual bases. -/
theorem ResidualSpace.masterOperator_ofBases (V : BFLikeTheory n P.M (1 : ι → ℤ))
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    {F : List ((GradedSpace.ofDegrees fun g => ι → ResidualFields P g).prod
      (compositeFields n P.N ι P.aPart)).Point → StateRing} (hF : F ∈ formalFunctions _ StateRing) :
    (ofBases c).masterOperator V (comap (toResidualFields ι c) F) =
      comap (toResidualFields ι c) (hbarPower 1 2 • laplacian (componentPairing ι b) F) +
        (ofBases c).boundaryOperator V (comap (toResidualFields ι c) F) := by
  let : DecidableEq (ofBases c).Res := inferInstanceAs (DecidableEq (Σ p, Fin (c.rank p)))
  refine (ofBases c).masterOperator_comap V (isOddSymplectic_componentPairing hb.isOddSymplectic)
    ((congrArg (IsDarbouxBasis _ _ _) (funext fun a => ?_)).mp
      (isDarbouxBasis_componentPairing (ι := ι) (isDarbouxBasis_residualBases hb c))) hF
  show (-1 : ℝ) ^ (1 + n * (1 + (a.2.1 : ℕ))) = koszulSign ℝ 1 (1 + n * (1 - (a.2.1 : ℕ)))
  have e : (1 : ℤ) * (1 + n * (1 - (a.2.1 : ℕ))) =
      (1 + n * (1 + a.2.1) : ℕ) - 2 * (n * (a.2.1 : ℕ)) := by push_cast; ring
  rw [koszulSign, e, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, Int.cast_negOnePow_natCast]

end FieldTheoryResults.BVBFV
