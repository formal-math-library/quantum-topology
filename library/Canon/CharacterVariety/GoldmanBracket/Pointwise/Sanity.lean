/-
Tests of Goldman's Poisson bracket at a representation.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.Algebra.Vertex.SlAffine
import Canon.CharacterVariety.GoldmanBracket.Pointwise
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.AbsolutelyIrreducible
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.BracketValue
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.DiagonalTorus
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.FirstVariation
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.HandleTwist
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Irreducible
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Canon.Lemmas.StatementNotions.PairingForm.TorusQuotient
import Canon.LinearAlgebra.BilinearForm.PoissonBracket.Sanity
import Canon.Manifold.FundamentalCycle.Sanity

/-!
# Goldman's Poisson bracket at a representation, tested

* First variation: a curve `ρ_t` of representations with `ρ_t(γ) = exp (t u(γ) + O(t²)) ρ(γ)` gives
  `u`, and conjugation with velocity `X` gives the coboundary `X - Ad ρ(γ) X`.  At an irreducible
  representation of a surface group tangent vectors and cocycles correspond.
* Differentials: that of a trace function is `[u] ↦ tr (u(γ) ρ(γ))`, that of a constant is zero, and
  the rule of Leibniz holds.  At an irreducible representation of a surface group every invariant
  function has exactly one.
* Goldman's form: on a closed oriented surface every orthogonal structure on the coefficients, over
  every ring, has exactly one; over a field of characteristic zero and for positive genus it is
  symplectic.  The opposite orientation has the opposite form, and a surface that is not compact has
  none.  On the flat torus with trivial coefficients it is the intersection form.
* It is the library's `CharacterVariety.goldmanCocycleForm`, and the pairing `Goldman.cupPairing` of
  the Lie group `GL₂(ℂ)`.
* The flat torus and the representation with the value `diag (2, 1/2)` at the meridian and the
  longitude: the Poisson bracket of the differentials of the two trace functions is `9 / 8c`.
* The bracket has at most one value.  It is a derivation, antisymmetric and inverse to a factor of
  the form on `sl₂(ℂ)`.  There is none for the form zero, on a surface that is not closed, or on a
  torus, whose group has no irreducible representation.
* At an irreducible representation of a closed oriented surface of positive genus the bracket has
  exactly one value.  For the trace functions of two curves it is a sum over the crossings, so that
  of disjoint curves is zero; in genus at least two the value `3 / 4c` occurs.
-/

noncomputable section

namespace ComparisonTheorems.GoldmanBracket.PointwiseSanity

open CharacterVariety Goldman LieAlgebra.SpecialLinear Matrix groupCohomology
open scoped Manifold ContDiff Topology

attribute [local instance 100] LieRing.ofAssociativeRing

section Variation

open scoped Matrix.Norms.Operator

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}

/-- **The source's first variation.**  A path `ρ_t` with `ρ_t(γ) = exp (t u(γ) + O(t²)) ρ(γ)` has a
tangent vector, the derivative along the path, and `u` is its first variation. -/
theorem exists_firstVariation_eq (u : π → sl (Fin 2) ℂ) (σ : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ)
    (h0 : σ 0 = ρ) (hσ : ∀ γ, HasDerivAt (fun t => (σ t γ).1) ((u γ).1 * (ρ γ).1) 0) :
    ∃ D : tangentSpace (coordinateRing π) Set.univ ρ,
      (∀ f, HasDerivAt (fun t => f.1 (σ t)) (D.1 f) 0) ∧ ∀ γ, firstVariation ρ D γ = u γ := by
  obtain ⟨D, hD⟩ := exists_tangent_of_curve h0 hσ
  refine ⟨D, hD, fun γ => Subtype.ext ?_⟩
  have h : velocity D γ = (u γ).1 * (ρ γ).1 := Matrix.ext fun i j => (hD (entry γ i j)).unique
    ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hσ γ))
  have h1 : (ρ γ).1 * (ρ γ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (ρ γ))
  rw [coe_firstVariation, h, mul_assoc, h1, mul_one]

/-- **The tangent space of the orbit.**  The first variation of the conjugations by a path through
`1` with velocity `X` is `γ ↦ X - Ad ρ(γ) X`, the source's coboundary. -/
theorem exists_firstVariation_conj (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) (X : sl (Fin 2) ℂ) :
    ∃ A : ℂ → SpecialLinearGroup (Fin 2) ℂ, A 0 = 1 ∧
      ∃ D : tangentSpace (coordinateRing π) Set.univ ρ,
        (∀ f, HasDerivAt (fun t => f.1 (conjRep (A t) ρ)) (D.1 f) 0) ∧
          ∀ γ, firstVariation ρ D γ = X - adjoint (ρ γ) X := by
  obtain ⟨A, hA, hd⟩ := exists_curve_coboundary ρ (X := X.1) X.2
  refine ⟨A, hA, exists_firstVariation_eq (fun γ => X - adjoint (ρ γ) X)
    (fun t => conjRep (A t) ρ) ?_ hd⟩
  rw [hA]
  exact MonoidHom.ext fun γ => by simp [conjRep]

/-- **The differential of a trace function** is `[u] ↦ tr (u(γ) ρ(γ))`. -/
theorem exists_isDifferential_traceElt (ρ : π →* SpecialLinearGroup (Fin 2) ℂ) (γ : π) :
    ∃ L, IsDifferential ρ (TorusCrossing.traceElt γ) L ∧
      ∀ u, L (H1π _ u) = Matrix.trace ((u γ).1 * (ρ γ).1) := by
  let A : Rep ℂ π := Rep.of (adjoint.comp ρ)
  let l : cocycles₁ A →ₗ[ℂ] ℂ := traceLinearMap (Fin 2) ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (ρ γ).1 ∘ₗ
    (sl (Fin 2) ℂ).toSubmodule.subtype ∘ₗ LinearMap.proj γ ∘ₗ (cocycles₁ A).subtype
  have hl : ∀ u, H1π A u = 0 → l u = 0 := fun u hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff u).1 hu
    have h : (u γ).1 = (ρ γ).1 * X.1 * (ρ γ)⁻¹.1 - X.1 := congrArg Subtype.val (congrFun hX γ).symm
    have h1 : (ρ γ)⁻¹.1 * (ρ γ).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ γ))
    show Matrix.trace ((u γ).1 * (ρ γ).1) = 0
    rw [h, sub_mul, mul_assoc _ (ρ γ)⁻¹.1, h1, mul_one, trace_sub, trace_mul_comm, sub_self]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (H1π A).hom
    (LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance))
  have hL : ∀ u, (l ∘ₗ s) (H1π A u) = l u := fun u => by
    refine sub_eq_zero.1 ((map_sub l _ u).symm.trans (hl _ ?_))
    rw [map_sub]
    exact sub_eq_zero.2 (LinearMap.congr_fun hs _)
  exact ⟨l ∘ₗ s, fun D => (hL _).trans (apply_trace D fun σ => rfl).symm, hL⟩

/-- **Tangent vectors are cocycles** at an irreducible representation of a surface group. -/
theorem bijective_firstVariation {g : ℕ} (e : π ≃* SurfaceGroup g)
    (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)) :
    Function.Bijective (firstVariation ρ) :=
  ⟨firstVariation_injective ρ, firstVariation_surjective e fun _ hX =>
    exists_smul_one_of_commute ((isAbsolutelyIrreducible_toGL_iff ρ).1 hρ) hX⟩

/-- An invariant function has exactly one differential at an irreducible representation of a surface
group. -/
theorem existsUnique_isDifferential {g : ℕ} (e : π ≃* SurfaceGroup g)
    (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)) (f : invariantRing π) :
    ∃! L, IsDifferential ρ f L := by
  obtain ⟨d, hd, -⟩ := exists_differentialMap (bijective_firstVariation e hρ)
  exact ⟨d f, (hd f _).2 rfl, fun L hL => (hd f L).1 hL⟩

end Variation

section Rules

section Differential

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ} {f h : invariantRing π}
  {df dh : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ}

/-- A constant function has differential `0`. -/
theorem isDifferential_const (r : ℂ) : IsDifferential ρ (algebraMap ℂ (invariantRing π) r) 0 := by
  intro D
  have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
  have h : (⟨(algebraMap ℂ (invariantRing π) r).1, (algebraMap ℂ (invariantRing π) r).2.1⟩ :
      coordinateRing π) = r • 1 := Subtype.ext (Algebra.algebraMap_eq_smul_one r)
  rw [LinearMap.zero_apply, h, map_smul, h1, smul_zero]

/-- The rule of Leibniz: the differential of `f h` at `ρ` is `f(ρ) dh + h(ρ) df`. -/
theorem isDifferential_mul (hf : IsDifferential ρ f df) (hh : IsDifferential ρ h dh) :
    IsDifferential ρ (f * h) (f.1 ρ • dh + h.1 ρ • df) := by
  intro D
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hf D, hh D]
  exact (D.2.1 ⟨f.1, f.2.1⟩ ⟨h.1, h.2.1⟩).symm

end Differential

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {x : S} {c : ℂ}
  {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
  {f g h : invariantRing (FundamentalGroup S x)} {b : ℂ}

/-- The negative of a fundamental cycle of the group is one for the opposite orientation. -/
theorem isFundamentalGroupCycle_neg
    {z : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hz : IsFundamentalGroupCycle o x z) : IsFundamentalGroupCycle (-o) x (-z) := by
  obtain ⟨y, q, hy, hb⟩ := hz
  refine ⟨-y, q, Manifold.isFundamentalCycle_neg_iff.2 (by rwa [neg_neg]), ?_⟩
  convert Submodule.neg_mem _ hb using 1
  refine (congrArg (-z - ·) (map_neg (Finsupp.mapDomain.addMonoidHom _) y)).trans ?_
  exact neg_sub_neg z _ |>.trans (neg_sub z _).symm

section Form

variable {k : Type} [CommRing k] {A : Rep k (FundamentalGroup S x)} {B : LinearMap.BilinForm k A}
  {Ω : LinearMap.BilinForm k (H1 A)}

/-- The opposite orientation has the opposite form. -/
theorem isGoldmanForm_neg (hΩ : IsGoldmanForm o x B Ω) : IsGoldmanForm (-o) x B (-Ω) := by
  obtain ⟨hB, hs, hn, z, hz, h⟩ := hΩ
  refine ⟨hB, hs, hn, -z, isFundamentalGroupCycle_neg hz, fun u v => ?_⟩
  rw [LinearMap.neg_apply, LinearMap.neg_apply, h]
  simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, neg_smul, Finset.sum_neg_distrib]

/-- A multiple of the orthogonal structure by a unit has the same multiple of Goldman's form. -/
theorem isGoldmanForm_smul (hΩ : IsGoldmanForm o x B Ω) {r : k} (hr : IsUnit r) :
    IsGoldmanForm o x (r • B) (r • Ω) := by
  obtain ⟨hB, hs, hn, z, hz, h⟩ := hΩ
  refine ⟨fun γ X Y => congrArg (r • ·) (hB γ X Y), ⟨fun X Y => congrArg (r • ·) (hs.eq X Y)⟩,
    ⟨fun X hX => hn.1 X fun Y => (hr.smul_eq_zero).1 (hX Y),
      fun X hX => hn.2 X fun Y => (hr.smul_eq_zero).1 (hX Y)⟩, z, hz, fun u v => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => smul_comm _ _ _

/-- A surface with a Goldman form is compact. -/
theorem compactSpace_of_isGoldmanForm [T2Space S] (hΩ : IsGoldmanForm o x B Ω) :
    CompactSpace S := by
  obtain ⟨-, -, -, z, ⟨y, -, hy, -⟩, -⟩ := hΩ
  exact Manifold.IsFundamentalCycle.compactSpace_of_exists ⟨y, hy⟩

end Form

/-- The plane, which is not closed, has no bracket, not even of constant functions. -/
theorem not_isBracketAt_plane (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (ρ : FundamentalGroup (EuclideanSpace ℝ (Fin 2)) x →* SpecialLinearGroup (Fin 2) ℂ)
    (f h : invariantRing (FundamentalGroup (EuclideanSpace ℝ (Fin 2)) x)) (b : ℂ) :
    ¬ IsBracketAt o x c ρ f h b := fun ⟨_, _, _, _, hΩ, _⟩ =>
  not_compactSpace_iff.2 inferInstance (compactSpace_of_isGoldmanForm hΩ)

/-- The opposite orientation has the opposite bracket. -/
theorem isBracketAt_neg (hb : IsBracketAt o x c ρ f h b) : IsBracketAt (-o) x c ρ f h (-b) := by
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, ha, hn, X, hX, rfl⟩ := hb
  refine ⟨hρ, -Ω, df, dh, isGoldmanForm_neg hΩ, hf, hh, fun Y => ?_,
    ⟨fun Y hY => hn.1 Y fun Z => ?_, fun Y hY => hn.2 Y fun Z => ?_⟩, -X, fun Y => ?_, map_neg df X⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, ha, neg_zero]
  · exact neg_eq_zero.1 (hY Z)
  · exact neg_eq_zero.1 (hY Z)
  · rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, neg_neg, hX]

/-- The bracket for `r` times the invariant form is `1 / r` times the bracket. -/
theorem isBracketAt_scale (hb : IsBracketAt o x c ρ f h b) {r : ℂ} (hr : r ≠ 0) :
    IsBracketAt o x (r * c) ρ f h (r⁻¹ * b) := by
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, ha, hn, X, hX, rfl⟩ := hb
  refine ⟨hρ, r • Ω, df, dh, by rw [mul_smul]; exact isGoldmanForm_smul hΩ hr.isUnit, hf, hh,
    fun Y => ?_, ⟨fun Y hY => hn.1 Y fun Z => ?_, fun Y hY => hn.2 Y fun Z => ?_⟩, r⁻¹ • X,
    fun Y => ?_, map_smul df _ X⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, ha, smul_zero]
  · exact (smul_eq_zero.1 (hY Z)).resolve_left hr
  · exact (smul_eq_zero.1 (hY Z)).resolve_left hr
  · rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hX,
      inv_smul_smul₀ hr]

/-- The bracket is antisymmetric. -/
theorem isBracketAt_swap [FiniteDimensional ℂ (H1 (Rep.of (adjoint.comp ρ)))]
    (hb : IsBracketAt o x c ρ f h b) : IsBracketAt o x c ρ h f (-b) := by
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, hb⟩ := hb
  obtain ⟨b', hb', -⟩ :=
    LinearMap.BilinForm.PoissonBracketSanity.existsUnique_bracket hb.1 hb.2.1 dh df
  exact ⟨hρ, Ω, dh, df, hΩ, hh, hf,
    LinearMap.BilinForm.PoissonBracketSanity.bracket_antisymm hb hb' ▸ hb'⟩

/-- The bracket with a constant is `0`. -/
theorem isBracketAt_const (hb : IsBracketAt o x c ρ f h b) (r : ℂ) :
    IsBracketAt o x c ρ (algebraMap ℂ _ r) h 0 := by
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, ha, hn, X, hX, rfl⟩ := hb
  exact ⟨hρ, Ω, 0, dh, hΩ, isDifferential_const r, hh, ha, hn, X, hX, rfl⟩

/-- The bracket with `h` is a derivation: `{f g, h} = f(ρ) {g, h} + g(ρ) {f, h}`. -/
theorem isBracketAt_mul (hb : IsBracketAt o x c ρ f h b)
    {dg : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ} (hg : IsDifferential ρ g dg) :
    ∃ b', IsBracketAt o x c ρ g h b' ∧ IsBracketAt o x c ρ (f * g) h (f.1 ρ * b' + g.1 ρ * b) := by
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, ha, hn, X, hX, rfl⟩ := hb
  exact ⟨dg X, ⟨hρ, Ω, dg, dh, hΩ, hg, hh, ha, hn, X, hX, rfl⟩,
    ⟨hρ, Ω, _, dh, hΩ, isDifferential_mul hf hg, hh, ha, hn, X, hX, rfl⟩⟩

end Rules

section Form

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}

/-- A linear map that vanishes on the kernel of a surjection comes from its target. -/
theorem exists_comp_eq {k U W M : Type*} [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M] {p : U →ₗ[k] W}
    (hp : Function.Surjective p) (l : U →ₗ[k] M) (h : ∀ u, p u = 0 → l u = 0) :
    ∃ L : W →ₗ[k] M, ∀ u, L (p u) = l u := by
  refine ⟨(LinearMap.ker p).liftQ l h ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap,
    fun u => ?_⟩
  have h1 : (p.quotKerEquivOfSurjective hp).symm (p u) = Submodule.Quotient.mk u :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  show (LinearMap.ker p).liftQ l h ((p.quotKerEquivOfSurjective hp).symm (p u)) = l u
  rw [h1]
  rfl

/-- On a closed surface Goldman's form is determined by the form on the coefficients. -/
theorem isGoldmanForm_unique {k : Type} [CommRing k] (hS : Surface.IsOfType S g 0 0)
    {A : Rep.{0} k (FundamentalGroup S x)} {B : LinearMap.BilinForm k A}
    {Ω Ω' : LinearMap.BilinForm k (H1 A)} (hΩ : IsGoldmanForm o x B Ω)
    (hΩ' : IsGoldmanForm o x B Ω') : Ω = Ω' := by
  have := hS.compactSpace
  have := hS.t2Space
  have hp : Function.Surjective (H1π A).hom :=
    (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance
  have hmul : ∀ (u : cocycles₁ A) a b, u (a * b) = A.ρ a (u b) + u a := fun u =>
    (mem_cocycles₁_iff _).1 u.2
  obtain ⟨hB, -, -, z, hz, h⟩ := hΩ
  obtain ⟨-, -, -, z', hz', h'⟩ := hΩ'
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨u, rfl⟩ := hp a
  obtain ⟨v, rfl⟩ := hp b
  refine (h u v).trans (Eq.trans ?_ (h' u v).symm)
  have h1 : u 1 = 0 := cocycles₁_map_one u
  refine hz.linearCombination_congr hz'
    (f := fun a b => B (u a.unop⁻¹) (A.ρ a.unop⁻¹ (v b.unop⁻¹))) (fun a b d => ?_) ?_
  · simp only [MulOpposite.unop_mul, _root_.mul_inv_rev, hmul, map_add, map_mul,
      Module.End.mul_apply, LinearMap.add_apply, hB]
    ring
  · rw [MulOpposite.unop_one, inv_one, h1, map_zero, LinearMap.zero_apply]

/-- **The cup product is a form on cohomology.**  On a closed oriented surface every orthogonal
structure on the coefficients, over every ring, has exactly one Goldman form. -/
theorem existsUnique_isGoldmanForm {k : Type} [CommRing k] (hS : Surface.IsOfType S g 0 0)
    {A : Rep.{0} k (FundamentalGroup S x)} {B : LinearMap.BilinForm k A}
    (hB : ∀ γ X Y, B (A.ρ γ X) (A.ρ γ Y) = B X Y) (hs : B.IsSymm) (hn : B.Nondegenerate) :
    ∃! Ω, IsGoldmanForm o x B Ω := by
  have := hS.compactSpace
  have := hS.t2Space
  have hp : Function.Surjective (H1π A).hom :=
    (ModuleCat.epi_iff_surjective (H1π A)).1 inferInstance
  have hmul : ∀ (u : cocycles₁ A) a b, u (a * b) = A.ρ a (u b) + u a := fun u =>
    (mem_cocycles₁_iff _).1 u.2
  have hcob : ∀ u : cocycles₁ A, (H1π A).hom u = 0 → ∃ X, ∀ γ, u γ = A.ρ γ X - X := fun u hu => by
    obtain ⟨X, hX⟩ := (H1π_eq_zero_iff u).1 hu
    exact ⟨X, fun γ => (congrFun hX γ).symm⟩
  obtain ⟨z, hz⟩ := exists_isFundamentalGroupCycle o (x := x) hS
  let P : LinearMap.BilinForm k (cocycles₁ A) := z.sum fun ab n => n • B.compl₁₂
    (LinearMap.proj ab.1.unop⁻¹ ∘ₗ (cocycles₁ A).subtype)
    (A.ρ ab.1.unop⁻¹ ∘ₗ LinearMap.proj ab.2.unop⁻¹ ∘ₗ (cocycles₁ A).subtype)
  have hP : ∀ u v, P u v =
      z.sum fun ab n => n • B (u ab.1.unop⁻¹) (A.ρ ab.1.unop⁻¹ (v ab.2.unop⁻¹)) := fun u v => by
    simp only [P, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hinv : ∀ a b : (FundamentalGroup S x)ᵐᵒᵖ, (a * b).unop⁻¹ = a.unop⁻¹ * b.unop⁻¹ :=
    fun a b => by rw [MulOpposite.unop_mul, _root_.mul_inv_rev]
  have hcyc := fun h : (FundamentalGroup S x)ᵐᵒᵖ → k => hz.linearCombination_coboundary o hS h
  simp only [Finsupp.linearCombination_apply] at hcyc
  have hleft : ∀ u v, (H1π A).hom u = 0 → P u v = 0 := fun u v hu => by
    obtain ⟨X, hX⟩ := hcob u hu
    rw [hP, ← hcyc fun γ => B X (v γ.unop⁻¹)]
    refine Finsupp.sum_congr fun ab _ => congrArg (z ab • ·) ?_
    rw [hinv, hmul v, hX]
    simp only [map_sub, map_add, LinearMap.sub_apply, hB]
    ring
  have hright : ∀ u v, (H1π A).hom v = 0 → P u v = 0 := fun u v hv => by
    obtain ⟨X, hX⟩ := hcob v hv
    rw [hP, ← neg_eq_zero, ← hcyc fun γ => B (u γ.unop⁻¹) (A.ρ γ.unop⁻¹ X), ← Finsupp.sum_neg]
    refine Finsupp.sum_congr fun ab _ => ?_
    rw [← smul_neg]
    refine congrArg (z ab • ·) ?_
    rw [hinv, hmul u, hX]
    simp only [map_sub, map_add, map_mul, Module.End.mul_apply, LinearMap.add_apply, hB]
    ring
  obtain ⟨L, hL⟩ := exists_comp_eq hp P fun u hu => LinearMap.ext fun v => hleft u v hu
  obtain ⟨Ω, hΩ⟩ := exists_comp_eq hp L.flip fun v hv => LinearMap.ext fun y => by
    obtain ⟨u, rfl⟩ := hp y
    exact (LinearMap.congr_fun (hL u) v).trans (hright u v hv)
  have key : ∀ u v, Ω.flip (H1π A u) (H1π A v) =
      z.sum fun ab n => n • B (u ab.1.unop⁻¹) (A.ρ ab.1.unop⁻¹ (v ab.2.unop⁻¹)) := fun u v =>
    (LinearMap.congr_fun (hΩ v) _).trans ((LinearMap.congr_fun (hL u) v).trans (hP u v))
  exact ⟨Ω.flip, ⟨hB, hs, hn, z, hz, key⟩, fun Ω' h => isGoldmanForm_unique o hS h
    ⟨hB, hs, hn, z, hz, key⟩⟩

/-- **The form is symplectic** over a field of characteristic zero, for positive genus. -/
theorem isAlt_nondegenerate_of_isGoldmanForm {k : Type} [Field k] [CharZero k]
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {A : Rep.{0} k (FundamentalGroup S x)}
    [FiniteDimensional k A] {B : LinearMap.BilinForm k A} {Ω : LinearMap.BilinForm k (H1 A)}
    (hΩ : IsGoldmanForm o x B Ω) : Ω.IsAlt ∧ Ω.Nondegenerate := by
  obtain ⟨-, Ω', h, ha, hn, -⟩ := exists_isGoldmanForm o (x := x) hS hg A.ρ hΩ.1 hΩ.2.1.eq hΩ.2.2.1
  rw [(h Ω).1 hΩ]
  exact ⟨ha, hn⟩

/-- **The intersection form of the flat torus** is Goldman's form for trivial coefficients: its
value is the determinant of the values at the meridian and the longitude, which cross with sign
`1`. -/
theorem isGoldmanForm_torus_trivial
    {Ω : LinearMap.BilinForm ℂ (H1 (Rep.trivial ℂ (FundamentalGroup (Manifold.FlatTorus 2) 0) ℂ))}
    (hΩ : IsGoldmanForm (Manifold.FlatTorus.orientation 2) 0
      (A := Rep.trivial ℂ (FundamentalGroup (Manifold.FlatTorus 2) 0) ℂ) (LinearMap.mul ℂ ℂ) Ω)
    (u v : cocycles₁ (Rep.trivial ℂ (FundamentalGroup (Manifold.FlatTorus 2) 0) ℂ)) :
    Ω (H1π _ u) (H1π _ v) = u TorusCrossing.meridianElt * v TorusCrossing.longitudeElt -
      u TorusCrossing.longitudeElt * v TorusCrossing.meridianElt := by
  obtain ⟨-, -, -, z, hz, h⟩ := hΩ
  exact (h u v).trans (DiagonalTorus.sum_mul hz
    (fun γ δ => ((mem_cocycles₁_iff _).1 u.2 γ δ).trans (add_comm _ _))
    fun γ δ => ((mem_cocycles₁_iff _).1 v.2 γ δ).trans (add_comm _ _))

end Form

section Links

open Matrix LieAlgebra.SpecialLinear groupCohomology
open scoped Manifold ContDiff

/-- The trace form of the definition is the library's normalised form of `sl₂(ℂ)`. -/
theorem traceForm_eq_slTraceForm :
    LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ) = CFT.slTraceForm 2 := by
  refine LinearMap.ext fun X => LinearMap.ext fun Y => ?_
  rw [LieModule.traceForm_apply_apply]
  have h : ∀ Z : sl (Fin 2) ℂ, LieModule.toEnd ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ) Z = toLin' Z.1 :=
    fun Z => rfl
  rw [h, h, ← toLin'_mul, trace_toLin'_eq]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (x : S)

/-- On cocycles Goldman's form is `CharacterVariety.goldmanCocycleForm`, for the fundamental cycle
carried over to the fundamental group by inversion. -/
theorem isGoldmanForm_iff_goldmanCocycleForm {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (Ad : Representation ℂ G V) {B : LinearMap.BilinForm ℂ V}
    (hB : ∀ a X Y, B (Ad a X) (Ad a Y) = B X Y) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (φ : FundamentalGroup S x →* G)
    (Ω : LinearMap.BilinForm ℂ (H1 (CharacterVariety.adRep Ad φ))) :
    IsGoldmanForm o x (A := CharacterVariety.adRep Ad φ) B Ω ↔
      ∃ z, Goldman.IsFundamentalGroupCycle o x z ∧ ∀ u v, Ω (H1π _ u) (H1π _ v) =
        CharacterVariety.goldmanCocycleForm Ad B φ
          ((z.mapDomain fun ab => (ab.1.unop⁻¹, ab.2.unop⁻¹)).mapRange ((↑) : ℤ → ℂ) Int.cast_zero)
          u v := by
  refine (and_iff_right fun γ => hB (φ γ)).trans ((and_iff_right hs).trans
    ((and_iff_right hn).trans ?_))
  refine exists_congr fun z => and_congr_right fun _ => forall₂_congr fun u v => ?_
  rw [CharacterVariety.goldmanCocycleForm, Finsupp.sum_mapRange_index (fun a => by simp),
    Finsupp.sum_mapDomain_index (fun a => by simp) (fun a m n => by simp [add_smul]), Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Eq.congr_right (Finset.sum_congr rfl fun ab _ => ?_)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, zsmul_eq_mul]
  rfl

open scoped Matrix.Norms.Operator

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- **The pairing of the Lie group `GL₂(ℂ)`.**  On trace-free cocycles Goldman's form is the pairing
`Goldman.cupPairing` of the group of invertible matrices, for the representation and the cocycles
carried over to the opposite group by inversion. -/
theorem isGoldmanForm_iff_cupPairing {c : ℂ} (hc : c ≠ 0)
    (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)
    (B : LinearMap.BilinForm ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (hB : ∀ X Y, B X Y = c * Matrix.trace (X * Y))
    (Ω : LinearMap.BilinForm ℂ (H1 (Rep.of (adjoint.comp ρ)))) :
    IsGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
        (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω ↔
      ∃ z, Goldman.IsFundamentalGroupCycle o x z ∧ ∀ u v : cocycles₁ (Rep.of (adjoint.comp ρ)),
        Ω (H1π _ u) (H1π _ v) =
          Goldman.cupPairing (G := (Matrix (Fin 2) (Fin 2) ℂ)ˣ) 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) B
            (SpecialLinearGroup.toGL.comp
              (ρ.comp (MulEquiv.inv' (FundamentalGroup S x)).symm.toMonoidHom)) z
            (fun a => (u a.unop⁻¹).1) fun a => (v a.unop⁻¹).1 := by
  have hs : (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)).IsSymm :=
    ⟨fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm]⟩
  refine (and_iff_right fun γ => smul_traceForm_adjoint c (ρ γ)).trans ((and_iff_right hs).trans
    ((and_iff_right (nondegenerate_smul_traceForm hc)).trans ?_))
  refine exists_congr fun z => and_congr_right fun _ => forall₂_congr fun u v =>
    Eq.congr_right (Finset.sum_congr rfl fun ab _ => congrArg (z ab • ·) ?_)
  have h := Goldman.adRepresentation_units_apply (𝕜 := ℂ) (R := Matrix (Fin 2) (Fin 2) ℂ)
    (SpecialLinearGroup.toGL (ρ ab.1.unop⁻¹)) (v ab.2.unop⁻¹).1
  refine Eq.trans ?_ ((hB _ _).trans
    (congrArg (fun Y => c * Matrix.trace ((u ab.1.unop⁻¹).1 * Y)) h)).symm
  rw [traceForm_eq_slTraceForm]
  rfl

end Links

section Torus

open DiagonalTorus Manifold TorusCrossing

variable {c : ℂ}

/-- Goldman's form on the first cohomology of the torus. -/
theorem goldmanForm_diagCocycle {Ω : LinearMap.BilinForm ℂ (H1 (Rep.of (adjoint.comp sumRep)))}
    (hΩ : IsGoldmanForm (FlatTorus.orientation 2) 0 (A := Rep.of (adjoint.comp sumRep))
      (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω) (a b a' b' : ℂ) :
    Ω (H1π _ (diagCocycle a b)) (H1π _ (diagCocycle a' b')) = 2 * c * (a * b' - b * a') := by
  obtain ⟨-, -, -, z, hz, h⟩ := hΩ
  exact (h _ _).trans (sum_diagCocycle hz c a b a' b')

/-- The derivative of the trace of a loop along a diagonal cocycle. -/
theorem isDifferential_diagCocycle {γ : FundamentalGroup (FlatTorus 2) 0}
    {L : H1 (Rep.of (adjoint.comp sumRep)) →ₗ[ℂ] ℂ} (hL : IsDifferential sumRep (traceElt γ) L)
    (a b : ℂ) : L (H1π _ (diagCocycle a b)) =
      (turns 0 γ * a + turns 1 γ * b) * (scale γ - (scale γ : ℂ)⁻¹) := by
  obtain ⟨D, hD⟩ := exists_tangent a b
  have hv : ∀ δ, velocity D δ = (diagCocycle a b δ).1 * (sumRep δ).1 := fun δ =>
    Matrix.ext fun i j => hD δ i j (entry δ i j) fun σ => rfl
  have h : firstVariation sumRep D = diagCocycle a b := Subtype.ext (funext fun δ => Subtype.ext (by
    have h1 : (sumRep δ).1 * (sumRep δ)⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel (sumRep δ))
    show velocity D δ * (sumRep δ)⁻¹.1 = _
    rw [hv, mul_assoc, h1, mul_one]
    rfl))
  rw [← h, hL D, apply_trace D (γ := γ) fun σ => rfl, firstVariation_mul, hv, coe_sumRep]
  show Matrix.trace (((turns 0 γ * a + turns 1 γ * b) • !![1, 0; 0, -1]) *
    !![(scale γ : ℂ), 0; 0, (scale γ : ℂ)⁻¹]) = _
  rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  simp [trace_fin_two, sub_eq_add_neg]

/-- **The flat torus** (not proved here): at the diagonal representation the Poisson bracket of the
differentials of the trace functions of two loops is a multiple of their intersection number. -/
theorem isPoissonBracket_torus (hc : c ≠ 0) {γ δ : FundamentalGroup (FlatTorus 2) 0}
    {Ω : LinearMap.BilinForm ℂ (H1 (Rep.of (adjoint.comp sumRep)))}
    {df dh : H1 (Rep.of (adjoint.comp sumRep)) →ₗ[ℂ] ℂ}
    (hΩ : IsGoldmanForm (FlatTorus.orientation 2) 0 (A := Rep.of (adjoint.comp sumRep))
      (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω)
    (hf : IsDifferential sumRep (traceElt γ) df) (hh : IsDifferential sumRep (traceElt δ) dh)
    (b : ℂ) : Ω.IsPoissonBracket df dh b ↔
      b = (2 * c)⁻¹ * ((scale γ - (scale γ : ℂ)⁻¹) * (scale δ - (scale δ : ℂ)⁻¹) *
        (turns 0 γ * turns 1 δ - turns 1 γ * turns 0 δ)) := by
  refine (isPoissonBracket_iff (mul_ne_zero two_ne_zero hc) (goldmanForm_diagCocycle hΩ)
    (p := turns 0 γ * (scale γ - (scale γ : ℂ)⁻¹)) (p' := turns 1 γ * (scale γ - (scale γ : ℂ)⁻¹))
    (q := turns 0 δ * (scale δ - (scale δ : ℂ)⁻¹)) (q' := turns 1 δ * (scale δ - (scale δ : ℂ)⁻¹))
    (fun a b => (isDifferential_diagCocycle hf a b).trans (by ring))
    (fun a b => (isDifferential_diagCocycle hh a b).trans (by ring)) b).trans ?_
  refine iff_of_eq (congrArg (b = ·) (congrArg ((2 * c)⁻¹ * ·) ?_))
  ring

/-- The meridian and the longitude, which cross once with sign `1`. -/
theorem isPoissonBracket_meridian_longitude (hc : c ≠ 0)
    {Ω : LinearMap.BilinForm ℂ (H1 (Rep.of (adjoint.comp sumRep)))}
    {df dh : H1 (Rep.of (adjoint.comp sumRep)) →ₗ[ℂ] ℂ}
    (hΩ : IsGoldmanForm (FlatTorus.orientation 2) 0 (A := Rep.of (adjoint.comp sumRep))
      (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) Ω)
    (hf : IsDifferential sumRep (traceElt meridianElt) df)
    (hh : IsDifferential sumRep (traceElt longitudeElt) dh) (b : ℂ) :
    Ω.IsPoissonBracket df dh b ↔ b = c⁻¹ * (9 / 8) := by
  rw [isPoissonBracket_torus hc hΩ hf hh]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := turns_meridian_longitude
  obtain ⟨h5, h6⟩ := scale_meridian_longitude
  rw [h1, h2, h3, h4, h5, h6, _root_.mul_inv]
  refine iff_of_eq (congrArg (b = ·) ?_)
  ring

end Torus

section Genus

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0)

/-- The form zero on `sl₂(ℂ)`, which is degenerate, gives no bracket. -/
theorem not_isBracketAt_zero (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)
    (f h : invariantRing (FundamentalGroup S x)) (b : ℂ) : ¬ IsBracketAt o x 0 ρ f h b := by
  rintro ⟨-, Ω, -, -, ⟨-, -, hn, -⟩, -⟩
  have h0 := hn.1 ⟨!![1, 0; 0, -1], by simp [sl, trace_fin_two]⟩ fun Y => by
    rw [smul_traceForm_apply, zero_mul]
  exact one_ne_zero (congrFun (congrFun (congrArg Subtype.val h0) 0) 0)

/-- **A torus has no bracket**: its group is commutative and has no irreducible representation in
`SL₂(ℂ)`. -/
theorem not_isBracketAt_torus (hS : Surface.IsOfType S 1 0 0) (c : ℂ)
    (ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ)
    (f h : invariantRing (FundamentalGroup S x)) (b : ℂ) : ¬ IsBracketAt o x c ρ f h b := by
  rintro ⟨hρ, -⟩
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨e'⟩ := StatementNotions.TorusQuotient.nonempty_mulEquiv_surfaceGroup
  let ε := ((MulEquiv.inv' _).trans e).trans e'.symm
  rw [isAbsolutelyIrreducible_toGL_iff] at hρ
  have hcomm : ∀ γ δ, ρ γ * ρ δ = ρ δ * ρ γ := fun γ δ => by
    rw [← map_mul, ← map_mul, ε.injective ((map_mul ε γ δ).trans ((mul_comm _ _).trans
      (map_mul ε δ γ).symm))]
  have hs : ∀ γ, ∃ t : ℂ, (ρ γ).1 = t • 1 := fun γ =>
    exists_smul_one_of_commute hρ fun δ => congrArg Subtype.val (hcomm δ γ)
  exact hρ ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), fun γ => (hs γ).imp fun t ht => by
    rw [ht, smul_mulVec, one_mulVec]⟩

include hS in
/-- **The bracket has at most one value** on a closed surface. -/
theorem isBracketAt_unique {c : ℂ} {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    {f h : invariantRing (FundamentalGroup S x)} {b b' : ℂ} (hb : IsBracketAt o x c ρ f h b)
    (hb' : IsBracketAt o x c ρ f h b') : b = b' := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨hρ, Ω, df, dh, hΩ, hf, hh, -, hn, X, hX, rfl⟩ := hb
  obtain ⟨-, Ω', df', dh', hΩ', hf', hh', -, -, X', hX', rfl⟩ := hb'
  have hd := existsUnique_isDifferential ((MulEquiv.inv' _).trans e) hρ
  obtain rfl := isGoldmanForm_unique o hS hΩ hΩ'
  obtain rfl := (hd f).unique hf hf'
  obtain rfl := (hd h).unique hh hh'
  exact congrArg df (sub_eq_zero.1 (hn.1 _ fun Y => by
    rw [map_sub, LinearMap.sub_apply, hX, hX', sub_self]))

include hS in
/-- **The bracket of a closed surface.**  At an irreducible representation of a closed oriented
surface of positive genus Goldman's bracket of two invariant functions has exactly one value. -/
theorem existsUnique_isBracketAt (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)
    {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ))
    (f h : invariantRing (FundamentalGroup S x)) : ∃! b, IsBracketAt o x c ρ f h b := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨D, hD, -⟩ := exists_bracketMap o hS hg hc hρ
    (bijective_firstVariation ((MulEquiv.inv' _).trans e) hρ)
  exact ⟨D f h, (hD f h _).2 rfl, fun b hb => (hD f h b).1 hb⟩

include hS in
/-- **The source's product formula**, for `SL₂(ℂ)`: at an irreducible representation the bracket of
the trace functions of two curves in general position is a sum over their crossings. -/
theorem isBracketAt_crossing (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)
    {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (h : MeetsInGeneralPosition α β) {γα γβ : FundamentalGroup S x}
    (hα : FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩)
    (hβ : FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩)
    {e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup S x}
    (he : ∀ st, FundamentalGroup.RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) :
    IsBracketAt o x c ρ (TorusCrossing.traceElt γα) (TorusCrossing.traceElt γβ)
      (c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) * (Matrix.trace (ρ (e st)).1 -
        1 / 2 * (Matrix.trace (ρ γα).1 * Matrix.trace (ρ γβ).1))) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨a⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨D, hD, -, -, hval⟩ := exists_bracketMap o hS hg hc hρ
    (bijective_firstVariation ((MulEquiv.inv' _).trans a) hρ)
  exact (hD _ _ _).2 (hval α β h γα γβ hα hβ e he _ _ (fun σ => rfl) fun σ => rfl).symm

include hS in
/-- **Disjoint curves Poisson-commute** at an irreducible representation. -/
theorem isBracketAt_disjoint (hg : 1 ≤ g) {c : ℂ} (hc : c ≠ 0)
    {ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ)) {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hα : ∀ s, circleVelocity α s ≠ 0) (hβ : ∀ t, circleVelocity β t ≠ 0) (h : ∀ s t, α s ≠ β t)
    {γα γβ : FundamentalGroup S x}
    (hγα : FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩)
    (hγβ : FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩) :
    IsBracketAt o x c ρ (TorusCrossing.traceElt γα) (TorusCrossing.traceElt γβ) 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h _ _ st.2⟩
  have h1 := isBracketAt_crossing o hS hg hc hρ (α := α) (β := β)
    ⟨hα, hβ, Set.finite_empty.subset fun st hst => (h _ _ hst).elim,
      fun s t hst => (h s t hst).elim⟩ hγα hγβ (e := isEmptyElim) isEmptyElim
  rwa [finsum_of_isEmpty, mul_zero] at h1

include hS in
/-- **The source's example**, a closed oriented surface of genus at least two: it has an irreducible
representation and two loops whose trace functions have the bracket `3 / 4c`. -/
theorem exists_isBracketAt_irreducible (hg : 2 ≤ g) {c : ℂ} (hc : c ≠ 0) :
    ∃ ρ : FundamentalGroup S x →* SpecialLinearGroup (Fin 2) ℂ,
      IsAbsolutelyIrreducible (SpecialLinearGroup.toGL.comp ρ) ∧ ∃ α β, IsBracketAt o x c ρ
        (TorusCrossing.traceElt α) (TorusCrossing.traceElt β) (c⁻¹ * (3 / 4)) := by
  obtain ⟨ρ, α, β, w, s, hρ, hs, hdual, hval⟩ := exists_irreducible_twist o (x := x) hS hg hc
  obtain ⟨hfin, Ω, hΩ, halt, hnd, hz⟩ := exists_isGoldmanForm o (x := x) hS (by omega)
    (adjoint.comp ρ) (B := c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
    (fun γ => smul_traceForm_adjoint c (ρ γ))
    (fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm])
    (nondegenerate_smul_traceForm hc)
  obtain ⟨df, hf, hf'⟩ := exists_isDifferential_traceElt ρ β
  obtain ⟨dh, hh, hh'⟩ := exists_isDifferential_traceElt ρ α
  obtain ⟨z, hz₀⟩ := exists_isFundamentalGroupCycle o (x := x) hS
  have hb : IsBracketAt o x c ρ (TorusCrossing.traceElt β) (TorusCrossing.traceElt α)
      (s * (c⁻¹ * (3 / 4))) :=
    ⟨(isAbsolutelyIrreducible_toGL_iff ρ).2 hρ, Ω, df, dh, (hΩ Ω).2 rfl, hf, hh, halt, hnd,
      H1π _ w, fun Y => H1_induction_on Y fun v => (hz z hz₀ w v).trans ((hdual z hz₀ v).trans
        (hh' v).symm), (hf' w).trans hval⟩
  refine ⟨ρ, (isAbsolutelyIrreducible_toGL_iff ρ).2 hρ, ?_⟩
  rcases hs with rfl | rfl
  · exact ⟨β, α, by rwa [one_mul] at hb⟩
  · refine ⟨α, β, ?_⟩
    have h := isBracketAt_swap hb
    rwa [neg_mul, one_mul, neg_neg] at h

end Genus

end ComparisonTheorems.GoldmanBracket.PointwiseSanity

end
