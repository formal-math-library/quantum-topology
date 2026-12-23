import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.FurtherNotions.BorderedCurves.CoreOrientation
import Canon.Lemmas.FurtherNotions.SolidTorusInvariant
import Canon.Lemmas.FurtherNotions.SolidTorusStandard
import Canon.Lemmas.FurtherNotions.TypeDParity
import Canon.Models.FirstHomology

/-!
# Tests for manifolds with torus boundary

The punctured torus is the torus without a point, for the solid torus the product of two circles
without a point.  It is the first real homology of the boundary modulo the integral classes, without
`0`.  The solid torus in which `α` bounds has the type D structure with the arrow `ρ₂₃`,
the one in which the curve of slope one bounds that with the arrow `ρ₁ + ρ₃`.  The invariant is one
of a bordered manifold with the curves `α` and `β`, up to homotopy equivalence.  The two curves
determine the orientation of the manifold, and the Euler characteristic of the invariant is a
relation between them in its homology.
-/

namespace BorderedFloer.TorusBoundaryTest

open scoped Manifold ContDiff Real
open Set Topology BorderedFloer.PointedMatchedCircle CurveExistence CurveUniqueness MatchedAlgebra
  TorusPart
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open BorderedFloer.CurveInvariantModel (slopeOne)
open FloerTheory.BorderedUniqueness (torusCoord torusParametrisation torusParametrisation_mk
  range_torusParametrisation isEmbedding_torusParametrisation)
open FurtherNotions.BorderedCurves FirstHomology

/-! ### The punctured torus -/

section PuncturedTorus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {φ : ℝ × ℝ → M}

/-- It is the image of the plane without the lattice. -/
theorem puncturedTorus_eq_image (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    puncturedTorus (φ 0) = φ '' {x | ∀ i j : ℤ, x ≠ ((i : ℝ), (j : ℝ))} := by
  ext y
  rw [puncturedTorus, ← hφ.range_eq]
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, fun i j e => hx ((hφ.apply_eq_iff x 0).2 ⟨i, j, by rw [e, zero_add]⟩), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, fun e => ?_⟩
    obtain ⟨i, j, h⟩ := (hφ.apply_eq_iff x 0).1 e
    exact hx i j (by rw [h, zero_add])

/-- **The punctured torus of the source**: the torus without a point. -/
theorem nonempty_puncturedTorus_homeomorph [T2Space M]
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    Nonempty (puncturedTorus (φ 0) ≃ₜ {p : UnitAddCircle × UnitAddCircle // p ≠ 0}) := by
  obtain ⟨e, he⟩ := TorusSurface.exists_homeomorph_torus
  have hf : IsEmbedding (torusParametrisation φ ∘ e.symm) :=
    (isEmbedding_torusParametrisation hφ).comp e.symm.isEmbedding
  have h0 : (torusParametrisation φ ∘ e.symm) 0 = φ 0 := by
    have h1 : e.symm 0 = Surface.mk ⟨0, by simp⟩ := by
      rw [e.symm_apply_eq, he]
      simp [TorusSurface.torusMap, TorusSurface.squareCoord, TorusSurface.toSquare]
      rfl
    rw [Function.comp_apply, h1, torusParametrisation_mk hφ]
    simp [torusCoord, TorusSurface.squareCoord, TorusSurface.toSquare]
    rfl
  have hr : range (torusParametrisation φ ∘ e.symm ∘
      (Subtype.val : {p : UnitAddCircle × UnitAddCircle // p ≠ 0} → _)) = puncturedTorus (φ 0) := by
    rw [← Function.comp_assoc, range_comp, Subtype.range_coe_subtype, puncturedTorus, ← h0,
      ← range_torusParametrisation hφ]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨e.symm p, rfl⟩, fun h => hp (hf.injective h)⟩
    · rintro ⟨⟨s, rfl⟩, hs⟩
      refine ⟨e s, fun h => hs ?_, by simp⟩
      rw [← e.symm_apply_apply s, h]
      rfl
  exact ⟨((hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- The image of `H₁(X; ℤ)` in `H₁(X; ℝ)`: the subgroup that the classes of loops generate. -/
noncomputable def integralClasses (X : Type) [TopologicalSpace X] : AddSubgroup (H1 ℝ X) :=
  AddSubgroup.closure (range (clsMap ℝ))

/-- On a torus the integral classes are the integral combinations of the classes of the two
circles. -/
theorem mem_integralClasses_iff {X : Type} [TopologicalSpace X] (e : Torus ≃ₜ X) (x y : ℝ) :
    x • clsMap ℝ ((e : C(Torus, X)).comp in1) + y • clsMap ℝ ((e : C(Torus, X)).comp in2) ∈
      integralClasses X ↔ (∃ m : ℤ, x = m) ∧ ∃ n : ℤ, y = n := by
  let f : H1 ℝ X →ₗ[ℝ] H1 ℝ Torus := H1map ℝ (e.symm : C(X, Torus))
  have hf : ∀ γ : C(Circle, Torus), f (clsMap ℝ ((e : C(Torus, X)).comp γ)) = clsMap ℝ γ := by
    intro γ
    rw [H1map_clsMap]
    congr 1
    ext1 z
    simp
  have h1 : clsMap ℝ in1 = cls ℝ muLoop := H1map_in1_circPath ℝ
  have h2 : clsMap ℝ in2 = cls ℝ lamLoop := H1map_in2_circPath ℝ
  constructor
  · intro hv
    have key : ∀ v ∈ integralClasses X,
        (∃ m : ℤ, deg1 ℝ (f v) = m) ∧ ∃ n : ℤ, deg2 ℝ (f v) = n := by
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨γ, rfl⟩ := hv
        simp only [f, H1map_clsMap, deg1_apply, deg2_apply, circleEquiv_apply]
        simp only [clsMap_eq, circleDeg_cls]
        exact ⟨⟨_, rfl⟩, _, rfl⟩
      | zero => exact ⟨⟨0, by simp⟩, 0, by simp⟩
      | add v w _ _ hv hw =>
        obtain ⟨⟨m, hm⟩, n, hn⟩ := hv
        obtain ⟨⟨m', hm'⟩, n', hn'⟩ := hw
        exact ⟨⟨m + m', by simp [hm, hm']⟩, n + n', by simp [hn, hn']⟩
      | neg v _ hv =>
        obtain ⟨⟨m, hm⟩, n, hn⟩ := hv
        exact ⟨⟨-m, by simp [hm]⟩, -n, by simp [hn]⟩
    simpa [hf, h1, h2] using key _ hv
  · rintro ⟨⟨m, rfl⟩, n, rfl⟩
    simp only [Int.cast_smul_eq_zsmul]
    exact add_mem (zsmul_mem (AddSubgroup.subset_closure (mem_range_self _)) _)
      (zsmul_mem (AddSubgroup.subset_closure (mem_range_self _)) _)

omit [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- The boundary torus is the quotient of the plane by the lattice. -/
theorem exists_homeomorph_of_isQuotientMap [T2Space M] {bd : Set M} (hφ : IsBorderedStructure bd φ)
    {Q : Type*} [TopologicalSpace Q] {s : ℝ × ℝ → Q} (hs : IsQuotientMap s)
    (h : ∀ p q, s p = s q ↔ ∃ i j : ℤ, p = q + ((i : ℝ), (j : ℝ))) :
    ∃ F : Q ≃ₜ bd, ∀ p, (F (s p) : M) = φ p := by
  let g : C(ℝ × ℝ, bd) :=
    ⟨fun p => ⟨φ p, hφ.range_eq ▸ mem_range_self p⟩, hφ.continuous.subtype_mk _⟩
  have hg : Function.FactorsThrough g (⟨s, hs.continuous⟩ : C(ℝ × ℝ, Q)) := fun p q e =>
    Subtype.ext ((hφ.apply_eq_iff p q).2 ((h p q).1 e))
  let F : C(Q, bd) := hs.lift (f := ⟨s, hs.continuous⟩) g hg
  have hF : ∀ p, (F (s p) : M) = φ p := fun p =>
    congrArg Subtype.val (DFunLike.congr_fun (hs.lift_comp (f := ⟨s, hs.continuous⟩) g hg) p)
  have : CompactSpace Q := by
    refine ⟨?_⟩
    have h1 : s '' (Icc 0 1 ×ˢ Icc 0 1) = univ := by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨p, rfl⟩ := hs.surjective q
      refine ⟨(Int.fract p.1, Int.fract p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, (h _ _).2 ⟨-⌊p.1⌋, -⌊p.2⌋, ?_⟩⟩
      ext <;> simp [Int.fract, sub_eq_add_neg]
    exact h1 ▸ (isCompact_Icc.prod isCompact_Icc).image hs.continuous
  have hb : Function.Bijective F := by
    constructor
    · intro a b e
      obtain ⟨p, rfl⟩ := hs.surjective a
      obtain ⟨q, rfl⟩ := hs.surjective b
      exact (h p q).2 ((hφ.apply_eq_iff p q).1
        ((hF p).symm.trans ((congrArg Subtype.val e).trans (hF q))))
    · rintro ⟨y, hy⟩
      rw [← hφ.range_eq] at hy
      obtain ⟨p, rfl⟩ := hy
      exact ⟨s p, Subtype.ext (hF p)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb) F.continuous, hF⟩

/-- **The source's definition**: the punctured torus is the torus `H₁(∂M; ℝ) / H₁(∂M; ℤ)` without
`0`, where homology has its topology as a real vector space.  The class `x β + y α` goes to the
point `φ (x, y)`. -/
theorem exists_homeomorph_homology [T2Space M] (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    letI : TopologicalSpace (H1 ℝ ((𝓡∂ 3).boundary M)) := moduleTopology ℝ _
    ∃ (α β : C(Circle, (𝓡∂ 3).boundary M))
      (e : {p : H1 ℝ ((𝓡∂ 3).boundary M) ⧸ integralClasses ((𝓡∂ 3).boundary M) // p ≠ 0} ≃ₜ
        puncturedTorus (φ 0)),
      (∀ t : ℝ, (α (Circle.exp (2 * π * t)) : M) = φ (0, t) ∧
        (β (Circle.exp (2 * π * t)) : M) = φ (t, 0)) ∧
      ∀ p (x y : ℝ), p.1 = QuotientAddGroup.mk (x • clsMap ℝ β + y • clsMap ℝ α) →
        (e p : M) = φ (x, y) := by
  let : TopologicalSpace (H1 ℝ ((𝓡∂ 3).boundary M)) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (H1 ℝ ((𝓡∂ 3).boundary M)) := ⟨rfl⟩
  have := IsModuleTopology.topologicalAddGroup ℝ (H1 ℝ ((𝓡∂ 3).boundary M))
  -- the torus as a product of two circles
  have hexp : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * π * t) :=
    IsOpenQuotientMap.comp ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap⟩
      (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenQuotientMap
  have he : ∀ s t : ℝ, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ i : ℤ, s = t + i := by
    intro s t
    rw [Circle.exp_eq_exp]
    refine exists_congr fun i => ?_
    rw [show 2 * π * t + i * (2 * π) = 2 * π * (t + i) by ring]
    exact mul_right_inj' (by positivity)
  obtain ⟨T, hT⟩ := exists_homeomorph_of_isQuotientMap hφ (hexp.prodMap hexp).isQuotientMap
    fun p q => by
      simp only [Prod.map, he, Prod.ext_iff, Prod.fst_add, Prod.snd_add, exists_and_left,
        exists_and_right]
  -- the torus as a quotient of the homology
  let l : ℝ × ℝ →ₗ[ℝ] H1 ℝ ((𝓡∂ 3).boundary M) :=
    (LinearMap.toSpanSingleton ℝ _ (clsMap ℝ ((T : C(Torus, _)).comp in1))).coprod
      (LinearMap.toSpanSingleton ℝ _ (clsMap ℝ ((T : C(Torus, _)).comp in2)))
  have hl : Function.Surjective l := by
    intro v
    obtain ⟨w, rfl⟩ := (H1equiv ℝ T).surjective v
    refine ⟨(deg1 ℝ w, deg2 ℝ w), ?_⟩
    conv_rhs => rw [← deg_decomp ℝ w, map_add, map_smul, map_smul, ← H1map_in1_circPath,
      ← H1map_in2_circPath]
    simp only [l, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, ← H1map_clsMap]
    rfl
  have hs : IsOpenQuotientMap (QuotientAddGroup.mk ∘ l :
      ℝ × ℝ → H1 ℝ ((𝓡∂ 3).boundary M) ⧸ integralClasses ((𝓡∂ 3).boundary M)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.comp (IsModuleTopology.isOpenQuotientMap_of_surjective hl)
  obtain ⟨F, hF⟩ := exists_homeomorph_of_isQuotientMap hφ hs.isQuotientMap fun p q => by
    rw [Function.comp_apply, Function.comp_apply, QuotientAddGroup.eq_iff_sub_mem, ← map_sub]
    refine (mem_integralClasses_iff T (p - q).1 (p - q).2).trans ?_
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, exists_and_left, exists_and_right,
      Prod.fst_sub, Prod.snd_sub, sub_eq_iff_eq_add']
  let f : H1 ℝ ((𝓡∂ 3).boundary M) ⧸ integralClasses ((𝓡∂ 3).boundary M) → M := fun p => F p
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp F.isEmbedding
  have h0 : f 0 = φ 0 := Eq.trans (by simp [f]) (hF 0)
  have hr : range (f ∘ (Subtype.val : {p : H1 ℝ ((𝓡∂ 3).boundary M) ⧸
      integralClasses ((𝓡∂ 3).boundary M) // p ≠ 0} → _)) = puncturedTorus (φ 0) := by
    rw [range_comp, Subtype.range_coe_subtype, puncturedTorus, ← h0]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(F p).2, fun h => hp (hf.injective h)⟩
    · rintro ⟨hy, hne⟩
      obtain ⟨p, hp⟩ := F.surjective ⟨y, hy⟩
      have hp' : f p = y := congrArg Subtype.val hp
      exact ⟨p, fun h => hne (by rw [← hp', h]; rfl), hp'⟩
  refine ⟨(T : C(Torus, _)).comp in2, (T : C(Torus, _)).comp in1,
    (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr),
    fun t => ⟨?_, ?_⟩, fun p x y hp => ?_⟩
  · rw [← hT]
    simp [in2]
  · rw [← hT]
    simp [in1]
  · refine Eq.trans ?_ (hF (x, y))
    change f p.1 = _
    rw [hp]
    rfl

/-- The base point is missing in it. -/
theorem not_isCompact_puncturedTorus [T2Space M]
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) : ¬ IsCompact (puncturedTorus (φ 0)) := by
  intro h
  have hmem : φ 0 ∈ closure (puncturedTorus (φ 0)) := by
    rw [puncturedTorus_eq_image hφ]
    refine map_mem_closure hφ.continuous (s := {x | ∀ i j : ℤ, x ≠ ((i : ℝ), (j : ℝ))}) ?_
      fun x hx => ⟨x, hx, rfl⟩
    have hlim : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 2), 0) : ℝ × ℝ)) Filter.atTop
        (𝓝 0) := by
      refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      push_cast
      congr 1
      ring
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n i j e => ?_)
    have e1 : 1 / ((n : ℝ) + 2) = i := congrArg Prod.fst e
    have h0 : (0 : ℝ) < i := e1 ▸ by positivity
    have h1 : (i : ℝ) < 1 := by
      rw [← e1, div_lt_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h0' : 0 < i := by exact_mod_cast h0
    have h1' : i < 1 := by exact_mod_cast h1
    omega
  exact ((h.isClosed.closure_eq ▸ hmem : φ 0 ∈ puncturedTorus (φ 0))).2 rfl

end PuncturedTorus

/-- **The solid torus** `D² × S¹`: its punctured torus holds the points of `S¹ × S¹` other than the
base point, so neither the base point nor a point inside. -/
theorem mem_puncturedTorus_solidTorus (z y : SolidModel) :
    y ∈ puncturedTorus z ↔ ‖(SolidModel.coe y).1‖ = 1 ∧ y ≠ z := by
  rw [puncturedTorus, SolidModel.boundary_eq]
  rfl

/-- Wherever the base point is on the boundary of the solid torus, the punctured torus is the
product of two circles without a point. -/
theorem nonempty_puncturedTorus_solidTorus_homeomorph (z : SolidModel)
    (hz : ‖(SolidModel.coe z).1‖ = 1) :
    Nonempty (puncturedTorus z ≃ₜ {p : Circle × Circle // p ≠ 1}) := by
  have hc : ∀ w : ℂ, ‖w‖ = 1 → ∃ c : Circle, (c : ℂ) = w := fun w hw =>
    ⟨⟨w, by simpa [Submonoid.unitSphere] using hw⟩, rfl⟩
  obtain ⟨a, ha⟩ := hc _ hz
  obtain ⟨b, hb⟩ := hc _ (SolidModel.norm_snd z)
  let g : Circle × Circle → SolidModel := fun p =>
    ⟨(((p.1 * a : Circle) : ℂ), ((p.2 * b : Circle) : ℂ)), (Circle.norm_coe _).le,
      Circle.norm_coe _⟩
  have hg : IsEmbedding g := by
    refine (Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _)
      fun p q h => ?_).isEmbedding
    have h' : (((p.1 * a : Circle) : ℂ), ((p.2 * b : Circle) : ℂ)) =
      (((q.1 * a : Circle) : ℂ), ((q.2 * b : Circle) : ℂ)) := congrArg SolidModel.coe h
    rw [Prod.mk.injEq, Circle.coe_inj, Circle.coe_inj] at h'
    exact Prod.ext (mul_right_cancel h'.1) (mul_right_cancel h'.2)
  have h1 : g 1 = z := Subtype.ext (Prod.ext ((congrArg _ (one_mul a)).trans ha)
    ((congrArg _ (one_mul b)).trans hb))
  have hr : range (g ∘ (Subtype.val : {p : Circle × Circle // p ≠ 1} → _)) = puncturedTorus z := by
    ext y
    rw [mem_puncturedTorus_solidTorus, ← h1]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨Circle.norm_coe _, fun e => p.2 (hg.injective e)⟩
    · rintro ⟨hy, hne⟩
      obtain ⟨c, hc1⟩ := hc _ hy
      obtain ⟨d, hd⟩ := hc _ (SolidModel.norm_snd y)
      have e : g (c * a⁻¹, d * b⁻¹) = y :=
        Subtype.ext (Prod.ext ((congrArg _ (inv_mul_cancel_right c a)).trans hc1)
          ((congrArg _ (inv_mul_cancel_right d b)).trans hd))
      exact ⟨⟨_, fun h => hne (by rw [← e, h])⟩, e⟩
  exact ⟨((hg.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-! ### The invariant -/

section Laws

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ φ' : ℝ × ℝ → M} {G G' : Type} [Fintype G] [DecidableEq G]
  [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}

/-- Diagrams with one strand are the torus algebra: a type D structure over the algebra of the
reversed torus circle with all generators in the idempotents of one pair is exactly one structure
over the torus algebra. -/
theorem existsUnique_isTorusPart (N : TypeDStructure (borderedDGA torusCircle.reverse))
    (h : ∀ x, (N.idem x).card = 1) : ∃! X : TypeD N.Gen, IsTorusPart N X := by
  obtain ⟨X, hX, -⟩ := exists_isTorusPart N h
  refine ⟨X, hX, fun Y hY => ?_⟩
  obtain ⟨i, δ, h1, h2⟩ := X
  obtain ⟨i', δ', h1', h2'⟩ := Y
  obtain rfl : i' = i := funext fun x => by
    have key : ∀ a b : ZMod 2, (if a = 0 then {1} else {0} : Finset (Fin 2)) =
        (if b = 0 then {1} else {0}) → a = b := by decide
    exact key _ _ ((hY x).1.symm.trans (hX x).1)
  obtain rfl : δ' = δ := Matrix.ext fun x y => Subtype.ext (Matrix.ext fun i j =>
    ((hY x).2 y i j).trans ((hX x).2 y i j).symm)
  rfl

/-- The invariant is a homotopy type. -/
theorem isTorusCFD_congr (h : N.IsHomotopyEquivalent N') : IsTorusCFD φ N ↔ IsTorusCFD φ N' :=
  ⟨fun ⟨hφ, o, ψ, D, X, hψ, ha, hD, hX, e⟩ => ⟨hφ, o, ψ, D, X, hψ, ha, hD, hX,
      isHomotopyEquivalent_trans (isHomotopyEquivalent_symm h) e⟩,
    fun ⟨hφ, o, ψ, D, X, hψ, ha, hD, hX, e⟩ =>
      ⟨hφ, o, ψ, D, X, hψ, ha, hD, hX, isHomotopyEquivalent_trans h e⟩⟩

/-- It depends on the curves `α` and `β` alone. -/
theorem isTorusCFD_of_eq_on_axes (hN : IsTorusCFD φ N)
    (hφ' : IsBorderedStructure ((𝓡∂ 3).boundary M) φ')
    (h : ∀ t, φ' (0, t) = φ (0, t) ∧ φ' (t, 0) = φ (t, 0)) : IsTorusCFD φ' N := by
  obtain ⟨-, o, ψ, D, X, hψ, ha, hD, hX, e⟩ := hN
  refine ⟨hφ', o, ψ, D, X, hψ, fun r hr => ?_, hD, hX, e⟩
  rw [(h _).1, (h _).2, (h _).1, (h _).2]
  exact ha r hr

/-- Only parametrisations of the boundary torus have an invariant. -/
theorem not_isTorusCFD_const (x : M) : ¬ IsTorusCFD (fun _ => x) N := fun h => by
  obtain ⟨i, j, e⟩ := (h.1.apply_eq_iff (1 / 2, 0) 0).1 rfl
  have e1 : (1 / 2 : ℝ) = 0 + i := congrArg Prod.fst e
  have e2 : (1 : ℝ) = ((2 * i : ℤ) : ℝ) := by push_cast; linarith
  have e3 : (1 : ℤ) = 2 * i := by exact_mod_cast e2
  omega

/-- **The orientation.**  The curves `α` and `β` orient the manifold: just one orientation admits
a parametrisation of the boundary that preserves it and has them as the cores of its handles. -/
theorem existsUnique_orientation (hN : IsTorusCFD φ N) :
    ∃! o : Manifold.Orientation (𝓡∂ 3) M, ∃ ψ, IsBorderedManifold torusCircle o ψ ∧
      AgreeOnCores φ ψ := by
  obtain ⟨-, o, ψ, -, -, hψ, h, -⟩ := hN
  exact ⟨o, ⟨ψ, hψ, h⟩, fun o' ⟨ψ', hψ', h'⟩ => orientation_eq_of_agreeOnCores hψ' hψ h' h⟩

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The curves `α` and `β` as maps of the circle. -/
theorem exists_loops (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) : ∃ α β : C(Circle, M),
    (∀ t : ℝ, α (Circle.exp (2 * π * t)) = φ (0, t)) ∧
      ∀ t : ℝ, β (Circle.exp (2 * π * t)) = φ (t, 0) := by
  have hα : Function.Periodic (fun t : ℝ => φ (0, t / (2 * π))) (2 * π) := fun t =>
    (hφ.apply_eq_iff _ _).2 ⟨0, 1, by simp [add_div, Real.pi_ne_zero]⟩
  have hβ : Function.Periodic (fun t : ℝ => φ (t / (2 * π), 0)) (2 * π) := fun t =>
    (hφ.apply_eq_iff _ _).2 ⟨1, 0, by simp [add_div, Real.pi_ne_zero]⟩
  refine ⟨Knot.curveLoop _ (hφ.continuous.comp (by fun_prop)) hα,
    Knot.curveLoop _ (hφ.continuous.comp (by fun_prop)) hβ, fun t => ?_, fun t => ?_⟩ <;>
  rw [Knot.curveLoop_exp, Function.comp_apply, mul_div_cancel_left₀ _ (by positivity)]

/-- **The Euler characteristic.**  For a map of the manifold to the circle, the generators in `ι₀`
weigh its degree along `β`, those in `ι₁` its degree along `α`, and the total is even. -/
theorem sum_degree_eq_zero (hN : IsTorusCFD φ N) (f : C(M, Circle)) (α β : C(Circle, M))
    (hα : ∀ t : ℝ, α (Circle.exp (2 * π * t)) = φ (0, t))
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * π * t)) = φ (t, 0)) :
    ∑ x, (if N.idem x = 0 then (Circle.degree (f.comp β) : ZMod 2)
      else Circle.degree (f.comp α)) = 0 := by
  obtain ⟨-, o, ψ, D, X, -, ha, hD, hX, e⟩ := hN
  have hz : ∀ z : Circle, ∃ r ∈ Icc (0 : ℝ) 1,
      z = Circle.exp (π * r) ∨ z = Circle.exp (-(π * r)) := by
    intro z
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ioc (-π) π, Circle.exp x = z :=
      ⟨Complex.arg z, Complex.arg_mem_Ioc _, Circle.exp_arg z⟩
    rcases le_total 0 x with h | h
    · refine ⟨x / π, ⟨by positivity, (div_le_one Real.pi_pos).2 hx.2⟩, Or.inl ?_⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    · refine ⟨-x / π, ⟨div_nonneg (by linarith) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (by linarith [hx.1])⟩, Or.inr ?_⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg]
  have key := GeneratorCount.sum_idem_eq_zero_of_isTypeDRepresentative hD f
    ![- Circle.degree (f.comp α), Circle.degree (f.comp β)] fun s γ hγ => ?_
  · rw [GeneratorCount.sum_idem_eq_of_isHomotopyEquivalent e fun i =>
      if i = 0 then (Circle.degree (f.comp β) : ZMod 2) else Circle.degree (f.comp α)]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) key
    rw [(hX x).1]
    by_cases hx : X.idem x = 0
    · simp [hx]
    · simp [hx]
  · fin_cases s
    · have e : γ = α.comp ⟨fun z => z⁻¹, continuous_inv⟩ := by
        ext1 z
        obtain ⟨r, hr, rfl | rfl⟩ := hz z
        · refine (hγ r hr).1.trans (Eq.trans ?_ (congrArg α (Circle.exp_neg _)))
          rw [show -(π * r) = 2 * π * (-r / 2) by ring, hα, ← (ha r hr).1]
          norm_num
        · refine (hγ r hr).2.trans (Eq.trans ?_ (congrArg α (Circle.exp_neg _)))
          rw [show - -(π * r) = 2 * π * (r / 2) by ring, hα, ← (ha r hr).2.2.1]
          norm_num
      have h1 := Circle.degree_zpow (-1)
      simp only [zpow_neg, zpow_one] at h1
      change _ = - Circle.degree (f.comp α)
      rw [e, ← ContinuousMap.comp_assoc, Circle.degree_comp, h1, mul_neg_one]
    · have e : γ = β := by
        ext1 z
        obtain ⟨r, hr, rfl | rfl⟩ := hz z
        · refine (hγ r hr).1.trans ?_
          rw [show π * r = 2 * π * (r / 2) by ring, hβ, ← (ha r hr).2.1]
          norm_num
        · refine (hγ r hr).2.trans ?_
          rw [show -(π * r) = 2 * π * (-r / 2) by ring, hβ, ← (ha r hr).2.2.2]
          norm_num
      rw [e]
      rfl

end Laws

/-- **Both orientations of the solid torus.**  When the plane covers the boundary by the integer
matrix `A`, the curves `α` and `β` belong to the given orientation of the solid torus if `A` has
determinant `1`, and to the opposite one if it has determinant `-1`. -/
theorem exists_agreeOnCores_iff_det {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A.det) :
    ∃ φ : ℝ × ℝ → SolidModel, IsBorderedStructure ((𝓡∂ 3).boundary SolidModel) φ ∧
      (∀ x : Metric.closedBall (0 : ℂ) 1,
        φ (torusCoord x) = SolidModel.framed torusCircle A (Surface.mk x)) ∧
      ((∃ ψ, IsBorderedManifold torusCircle SolidModel.orientation ψ ∧ AgreeOnCores φ ψ) ↔
        A.det = 1) := by
  obtain ⟨φ, hφ, h⟩ := SolidModel.exists_isBorderedStructure hA
  have hA' := agreeOnCores_of_polygon h
  refine ⟨φ, hφ, h, fun ⟨ψ, hψ, hc⟩ => ?_, fun hd =>
    ⟨_, (SolidModel.isBorderedManifold_framed_iff torusCircle hA).2 hd, hA'⟩⟩
  have he := SolidModel.isEmbedding_framed torusCircle hA
  have hr := SolidModel.range_framed torusCircle hA
  exact (SolidModel.isBorderedManifold_framed_iff torusCircle hA).1
    ⟨hψ.compactSpace, hψ.connectedSpace, ⟨he, hr⟩, preservesBoundaryOrientation_of_agreeOnCores
      hψ.isEmbedding_boundary ⟨he, hr⟩ hc hA' hψ.orientation⟩

/-- **The solid torus in which the curve of slope one bounds.**  The image of the diagonal is the
circle over `1`, and the invariant has the arrow `ρ₁ + ρ₃` from a generator in `ι₀` to one in
`ι₁`. -/
theorem isTorusCFD_slopeOne : ∃ φ : ℝ × ℝ → SolidModel,
    (∀ t, (SolidModel.coe (φ (t, t))).2 = 1) ∧ IsTorusCFD φ slopeOne :=
  SolidModel.exists_isTorusCFD_slopeOne

/-- The points of the square over the line through the middles of opposite sides. -/
theorem squareCoord_turned (r : ℝ) : TorusSurface.squareCoord
    ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = (r / 2, 0) := by
  have hs : (0 : ℝ) < √2 / 2 := by positivity
  rcases eq_or_ne r 0 with rfl | hr
  · simp [TorusSurface.squareCoord, TorusSurface.toSquare]
  · have hr' := abs_ne_zero.2 hr
    simp only [TorusSurface.squareCoord, TorusSurface.toSquare, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_four, Real.sin_pi_div_four, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    ext
    · field_simp
    · simp

open SolidModel

/-- In the standard solid torus the line over the middle of a side runs along the circle over
`1`. -/
theorem coe_framed_one {r : ℝ} (hr : (r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) ∈
    Metric.closedBall (0 : ℂ) 1) : (coe (framed torusCircle 1 (Surface.mk ⟨_, hr⟩))).2 = 1 := by
  have hd : squareDir ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) = r := by
    rw [squareDir, map_mul, Complex.conj_ofReal, mul_assoc, Complex.conj_mul',
      Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow, mul_one]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, toAngles ((r : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)) =
      (c : ℂ) * r := by
    unfold toAngles
    rw [hd]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  change (coe (atAngles 1 (plane 1 (toAngles _)))).2 = 1
  rw [coe_atAngles (by norm_num), hc]
  simp [plane]

/-- The coordinate of the solid torus along its core. -/
def core : C(SolidModel, Circle) :=
  ⟨angle, Continuous.subtype_mk (continuous_snd.comp SolidModel.continuous_coe) _⟩

/-- The curve `β` of the solid torus in which `α` bounds runs once around the core. -/
theorem natAbs_degree_core {φ : ℝ × ℝ → SolidModel}
    (h : ∀ x : Metric.closedBall (0 : ℂ) 1, φ (torusCoord x) = framed torusCircle 1 (Surface.mk x))
    {β : C(Circle, SolidModel)} (hβ : ∀ t : ℝ, β (Circle.exp (2 * π * t)) = φ (t, 0)) :
    (Circle.degree (core.comp β)).natAbs = 1 := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (core.comp β)
  let z : ℝ → ℂ := fun s =>
    Complex.I * (((s / π : ℝ) : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I))
  have hz : ∀ s : ℝ, ‖z s‖ = |s| / π := fun s => by
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, mul_one]
  have hc : Continuous fun s : Icc (-π) π => (toAngles (z s)).im :=
    Complex.continuous_im.comp (SolidModel.continuous_toAngles.comp (by fun_prop))
  have : PreconnectedSpace (Icc (-π) π) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc (-π) π) := ⟨⟨0, by simp [Real.pi_pos.le]⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun s : Icc (-π) π => F s) (by fun_prop) hc
    fun s => by
      have hs : ‖z s‖ ≤ 1 := by
        rw [hz, div_le_one Real.pi_pos]
        exact abs_le.2 s.2
      rw [hF, ContinuousMap.comp_apply, show (s : ℝ) = 2 * π * (s / π / 2) by
        field_simp, hβ, ← (torusCoord_mul_exp _).2]
      refine Circle.ext ?_
      rw [show 2 * π * (s / π / 2) = (s : ℝ) by field_simp]
      change (coe (φ (torusCoord (z s)))).2 = _
      rw [h ⟨z s, mem_closedBall_zero_iff.2 hs⟩, SolidModel.framed_one]
      change (coe (SolidModel.atAngles 1 (toAngles (z s)))).2 = _
      rw [SolidModel.coe_atAngles (by norm_num), Circle.coe_exp]
  have hd := Circle.lift_add_two_pi F.continuous hF (-π)
  have h1 := hm ⟨π, by simp [Real.pi_pos.le]⟩
  have h2 := hm ⟨-π, by simp [Real.pi_pos.le]⟩
  have he : ∀ s : ℝ, |s| = π → (toAngles (z s)).im = -s := fun s hs => by
    rw [(SolidModel.toAngles_boundary (by rw [hz, hs, div_self Real.pi_ne_zero])).2,
      TorusSurface.squareCoord_mul_I, squareCoord_turned]
    field_simp
  rw [show -π + 2 * π = π by ring] at hd
  simp only [he π (abs_of_pos Real.pi_pos), he (-π) (by rw [abs_neg, abs_of_pos Real.pi_pos])]
    at h1 h2
  have h3 : ((Circle.degree (core.comp β) : ℤ) : ℝ) * (2 * π) = -1 * (2 * π) := by linarith
  have h4 : ((Circle.degree (core.comp β) : ℤ) : ℝ) = -1 := mul_right_cancel₀ (by positivity) h3
  have h5 : Circle.degree (core.comp β) = -1 := by exact_mod_cast h4
  rw [h5]
  rfl

/-- The type D structure with one generator, in `ι₁`, and the arrow `ρ₂₃`. -/
def longArrow : TypeD (Fin 1) where
  idem := ![1]
  δ := !![TorusAlgebra.ρ {2, 3}]
  idem_mul_δ_mul_idem x y := by fin_cases x; fin_cases y; decide +kernel
  δ_mul_δ := by decide +kernel

/-- The type D structure with one generator, in `ι₀`, and the arrow `ρ₁₂`. -/
def shortArrow : TypeD (Fin 1) where
  idem := ![0]
  δ := !![TorusAlgebra.ρ {1, 2}]
  idem_mul_δ_mul_idem x y := by fin_cases x; fin_cases y; decide +kernel
  δ_mul_δ := by decide +kernel

/-- **The solid torus in which `α` bounds.**  The curve `α` lies over `1`, the curve `β` runs once
around the core.  The invariant has one generator, in `ι₁`, and the arrow `ρ₂₃`; it is not the
structure with the arrow `ρ₁₂`, which belongs to the torus in which `β` bounds. -/
theorem isTorusCFD_longArrow : ∃ φ : ℝ × ℝ → SolidModel, (∀ t, (coe (φ (0, t))).2 = 1) ∧
    (∀ β : C(Circle, SolidModel), (∀ t : ℝ, β (Circle.exp (2 * π * t)) = φ (t, 0)) →
      (Circle.degree (core.comp β)).natAbs = 1) ∧
    IsTorusCFD φ longArrow ∧ ¬ IsTorusCFD φ shortArrow := by
  obtain ⟨φ, hφ, h⟩ := SolidModel.exists_isBorderedStructure (A := 1) (by simp)
  obtain ⟨N, hN, a, hc, ha, hδ⟩ := SolidModel.exists_isTypeDRepresentative_standard
  obtain ⟨X, hX, hXi, hXδ⟩ := exists_isTorusPart N fun x => by
    rw [hc x, ha]
    rfl
  have hψ : AgreeOnCores φ SolidModel.boundaryMap :=
    SolidModel.framed_one ▸ agreeOnCores_of_polygon h
  have hα : ∀ t, (coe (φ (0, t))).2 = 1 := fun t => by
    have ht : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have hr : ((-2 * (t - round t) : ℝ) : ℂ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) ∈
        Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_eq_abs, abs_mul]
      norm_num
      linarith
    rw [(hφ.apply_eq_iff (0, t) (torusCoord _)).2 ⟨0, round t, ?_⟩, h ⟨_, hr⟩, coe_framed_one hr]
    rw [(torusCoord_mul_exp _).1]
    ext <;> simp
    ring
  refine ⟨φ, hα, fun β hβ => natAbs_degree_core h hβ,
    ⟨hφ, SolidModel.orientation, _, N, X, hN.choose_spec.1.1, hψ, hN, hX, ?_⟩, fun hs => ?_⟩
  · let f : Fin 1 → N.Gen := fun _ => a
    have hf : Function.Bijective f :=
      ⟨fun i j _ => Subsingleton.elim i j, fun c => ⟨0, (hc c).symm⟩⟩
    refine isHomotopyEquivalent_of_renaming (Equiv.ofBijective f hf) (fun i => ?_) fun i j => ?_
    · fin_cases i
      exact (hXi a).trans (by rw [ha]; decide)
    · fin_cases i
      fin_cases j
      refine (hXδ a a).trans ?_
      rw [hδ, map_mul, map_mul, algebraPart_idempotent]
      refine Eq.trans (congrArg (fun a => _ * a * _)
        (algebraPart_chordElement (c := (0, 2)) (by decide))) ?_
      decide +kernel
  · obtain ⟨α, β, hα', hβ⟩ := exists_loops hφ
    have key := sum_degree_eq_zero hs core α β hα' hβ
    have hd := natAbs_degree_core h hβ
    rw [Fin.sum_univ_one, if_pos (by rfl), ZMod.intCast_zmod_eq_zero_iff_dvd] at key
    omega

end BorderedFloer.TorusBoundaryTest
