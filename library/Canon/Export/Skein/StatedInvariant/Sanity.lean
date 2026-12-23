/-
Tests for the rules of the stated skein algebra.
-/
import Canon.Export.Skein.StatedInvariant
import Canon.Lemmas.Export.Skein.StatedInvariantLift
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Skein.StatedAlgebra.Sanity

/-!
# Tests for `Export.IsStatedSkeinInvariant`

The class in the stated skein algebra obeys the rules on every surface, and so does every image of
it under a homomorphism; these images are all such functions, so that the rules say exactly that
a function comes from a homomorphism on the algebra.

* The rules force the values that the source derives from them: a full positive twist of a band
  is worth `-q³`, and a trivial arc with higher state `-` and lower state `+` is worth
  `-q^(-5/2)`.
* On the monogon, a punctured bordered surface, they force the values of the four trivial arcs
  and of their four mirror images, in which the order of the ends is reversed.
* On the bigon the functions with these rules are the quadruples that satisfy the relations of
  the quantum coordinate ring of `SL(2)`, by their values on the four arcs across the bigon.
* Constant functions fail: `0` at the empty tangle and `1` at a trivial arc.
* Outside the surfaces of the source: a closed boundary component makes values vanish unless
  `q² = 1`, and in another dimension than two the relations say nothing.
-/

namespace Export.StatedInvariantSanity

open scoped Manifold ContDiff
open Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (u : Rˣ)

/-- The class of a stated tangle obeys the rules. -/
theorem isStatedSkeinInvariant_mk :
    IsStatedSkeinInvariant o u (StatedSkein.mk o R u) := by
  refine ⟨fun _ _ h => StatedSkein.mk_eq_of_isotopic h, rfl,
    fun T₁ T₂ => (StatedSkein.mk_mul_mk o R u T₁ T₂).symm, ?_, ?_,
    fun _ _ h => StatedSkein.mk_trivialArc h, ?_, fun _ _ _ h => StatedSkein.mk_stateExchange h⟩
  · intro Tp TA TB h
    have h1 : StatedSkein.mk o R u Tp - ((u ^ 2 : Rˣ) : R) • StatedSkein.mk o R u TA -
        (((u ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R u TB = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨Tp, TA, TB, h, rfl⟩)))))
    rwa [sub_sub, sub_eq_zero] at h1
  · intro T T' h
    have h1 : StatedSkein.mk o R u T' +
        (((u ^ 2 : Rˣ) : R) * ((u ^ 2 : Rˣ) : R) +
          (((u ^ 2)⁻¹ : Rˣ) : R) * (((u ^ 2)⁻¹ : Rˣ) : R)) • StatedSkein.mk o R u T = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))))
    rw [← Units.val_mul, ← Units.val_mul, ← mul_inv, ← pow_add] at h1
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h1
  · intro ε T T' h
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact StatedSkein.mk_trivialArc_eq_zero (Or.inl h)
    · exact StatedSkein.mk_trivialArc_eq_zero (Or.inr h)

/-- The rules survive a homomorphism of algebras. -/
theorem isStatedSkeinInvariant_algHom {B : Type*} [Ring B] [Algebra R B]
    (f : StatedSkein o R u →ₐ[R] B) :
    IsStatedSkeinInvariant o u fun T => f (StatedSkein.mk o R u T) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := isStatedSkeinInvariant_mk o u (R := R)
  refine ⟨fun T T' h => congrArg f (h1 T T' h), (congrArg f h2).trans (map_one f),
    fun T₁ T₂ => (congrArg f (h3 T₁ T₂)).trans (map_mul f _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro Tp TA TB h; simp only [h4 Tp TA TB h, map_add, map_smul]
  · intro T T' h; simp only [h5 T T' h, map_smul]
  · intro T T' h; simp only [h6 T T' h, map_smul]
  · intro ε T T' h; simp only [h7 ε T T' h, map_zero]
  · intro T₁ T₂ T₃ h; simp only [h8 T₁ T₂ T₃ h, map_add, map_smul]

/-- The rules say exactly that a function on stated tangles is the restriction of a homomorphism
on the stated skein algebra. -/
theorem isStatedSkeinInvariant_iff_exists_algHom {B : Type*} [Ring B] [Algebra R B]
    (v : StatedSurfaceTangle I S → B) :
    IsStatedSkeinInvariant o u v ↔
      ∃ f : StatedSkein o R u →ₐ[R] B, ∀ T, f (StatedSkein.mk o R u T) = v T := by
  refine ⟨fun hv => hv.exists_algHom, fun ⟨f, hf⟩ => ?_⟩
  have h := isStatedSkeinInvariant_algHom o u f
  rwa [funext hf] at h

/-- A function that obeys the rules is a homomorphism on the monoid of isotopy classes. -/
theorem exists_monoidHom_class {B : Type*} [Ring B] [Algebra R B]
    {v : StatedSurfaceTangle I S → B} (h : IsStatedSkeinInvariant o u v) :
    ∃ g : StatedTangle.Class I (I.boundary S) ℤˣ →* B, ∀ T, g (Quot.mk _ T) = v T :=
  ⟨{ toFun := Quot.lift v h.isotopic
     map_one' := h.empty
     map_mul' := by
       rintro ⟨T₁⟩ ⟨T₂⟩
       exact h.stack T₁ T₂ }, fun _ => rfl⟩

/-- **The fourth trivial arc.**  A trivial arc with higher state `-` and lower state `+` multiplies
the value by `-q ^ (-5/2) = -u⁻⁵`.  This is not among the rules: it follows from the exchange of
states, the trivial loop and the trivial arc with the states `(+, -)`. -/
theorem trivialArc_neg_pos {B : Type*} [Ring B] [Algebra R B] {v : StatedSurfaceTangle I S → B}
    (h : IsStatedSkeinInvariant o u v) {T T' : StatedSurfaceTangle I S}
    (hT : StatedTangle.IsTrivialArcUnion o (-1) 1 T T') :
    v T' = -((((u ^ 5)⁻¹ : Rˣ) : R) • v T) := by
  obtain ⟨f, hf⟩ := h.exists_algHom
  rw [← hf, ← hf, StatedSanity.mk_trivialArc_neg_pos R u hT, map_neg, map_smul]

/-- The zero function does not obey the rules: the empty tangle must go to `1`. -/
theorem not_isStatedSkeinInvariant_zero {B : Type*} [Ring B] [Algebra R B] [Nontrivial B] :
    ¬ IsStatedSkeinInvariant o u (fun _ : StatedSurfaceTangle I S => (0 : B)) :=
  fun h => zero_ne_one h.empty

end General

section HalfPlane

variable {R : Type*} [CommRing R] (u : Rˣ) {B : Type*} [Ring B] [Algebra R B]

/-- On the half-plane the rules fix the values of the trivial arcs: `u⁻¹` for the states `+`
above `-` and `0` for two equal states. -/
theorem trivialArc_values {v : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) → B}
    (h : IsStatedSkeinInvariant halfPlaneOrientation u v) :
    v (returnTangle 1 (-1)) = ((u⁻¹ : Rˣ) : R) • (1 : B) ∧ v (returnTangle 1 1) = 0 ∧
      v (returnTangle (-1) (-1)) = 0 := by
  refine ⟨?_, h.trivialArc_same 1 _ _ (StatedSanity.isTrivialArcUnion_returnTangle 1 1),
    h.trivialArc_same (-1) _ _ (StatedSanity.isTrivialArcUnion_returnTangle (-1) (-1))⟩
  have e : emptyHalfPlaneTangle ℤˣ =
      StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ := rfl
  rw [h.trivialArc _ _ (StatedSanity.isTrivialArcUnion_returnTangle 1 (-1)), e, h.empty]

/-- The constant function `1` does not obey the rules on the half-plane. -/
theorem not_isStatedSkeinInvariant_one [Nontrivial B] :
    ¬ IsStatedSkeinInvariant halfPlaneOrientation u
      (fun _ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) => (1 : B)) :=
  fun h => one_ne_zero (trivialArc_values u h).2.1

/-- **The trivial arcs of the monogon and their mirror images.**  The half-plane is a punctured
bordered surface.  The arc `returnTangle μ ν` has the state `μ` on its higher end, which comes
first along the boundary, and `mirrorTangle μ ν` has it on its higher end, which comes last.  With
`u = q ^ (1 / 2)` the rules give the first the values `q ^ (-1/2)`, `-q ^ (-5/2)` and `0`, and the
second `-q³` times as much: `-q ^ (5/2)`, `q ^ (1/2)` and `0`. -/
theorem monogon_values {v : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2) → B}
    (h : IsStatedSkeinInvariant halfPlaneOrientation u v) :
    Surface.IsPuncturedBordered halfPlaneOrientation ∧
      (v (returnTangle 1 (-1)) = algebraMap R B ((u⁻¹ : Rˣ) : R) ∧
        v (returnTangle (-1) 1) = algebraMap R B (-(((u ^ 5)⁻¹ : Rˣ) : R)) ∧
        ∀ μ : ℤˣ, v (returnTangle μ μ) = 0) ∧
      v (mirrorTangle 1 (-1)) = algebraMap R B (-((u ^ 5 : Rˣ) : R)) ∧
        v (mirrorTangle (-1) 1) = algebraMap R B (u : R) ∧
        ∀ μ : ℤˣ, v (mirrorTangle μ μ) = 0 := by
  obtain ⟨f, hf⟩ := h.exists_algHom
  obtain ⟨hs, -, h1, h2, h3, h4⟩ :=
    StatedAlgebraSanity.statedSkeinAlgebra_monogon_trivialArc_values R u
  obtain ⟨-, m1, m2, m3, m4⟩ :=
    StatedAlgebraSanity.statedSkeinAlgebra_monogon_mirrorArc_values R u
  refine ⟨hs, ⟨?_, ?_, fun μ => ?_⟩, ?_, ?_, fun μ => ?_⟩
  · exact ((hf _).symm.trans (congrArg f h1)).trans (f.commutes _)
  · exact ((hf _).symm.trans (congrArg f h2)).trans (f.commutes _)
  · rcases Int.units_eq_one_or μ with rfl | rfl
    · exact ((hf _).symm.trans (congrArg f h3)).trans (map_zero f)
    · exact ((hf _).symm.trans (congrArg f h4)).trans (map_zero f)
  · exact ((hf _).symm.trans (congrArg f m1)).trans (f.commutes _)
  · exact ((hf _).symm.trans (congrArg f m2)).trans (f.commutes _)
  · rcases Int.units_eq_one_or μ with rfl | rfl
    · exact ((hf _).symm.trans (congrArg f m3)).trans (map_zero f)
    · exact ((hf _).symm.trans (congrArg f m4)).trans (map_zero f)

end HalfPlane

section Twist

/-- **The framing relation.**  In the thickened plane the narrow ribbon along a circle that makes
one full right-handed turn about it has `-q³ = -u⁶` times the value of the flat annulus, for every
function that obeys the rules. -/
theorem twistedRibbon_value :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K O : StatedSurfaceTangle (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
        K.1.1 = {p | ∃ θ a : ℝ, |a| ≤ w ∧
          p = (!₂[(2 - a * Real.cos θ) * Real.cos θ, (2 - a * Real.cos θ) * Real.sin θ],
            a * Real.sin θ)} ∧
        O.1.1 = {p | p.2 = 0 ∧ 1 ≤ p.1 0 * p.1 0 + p.1 1 * p.1 1 ∧
          p.1 0 * p.1 0 + p.1 1 * p.1 1 ≤ 4} ∧
        ∀ (R : Type) [CommRing R] (u : Rˣ) (B : Type) [Ring B] [Algebra R B]
          (v : StatedSurfaceTangle (𝓡 2) (EuclideanSpace ℝ (Fin 2)) → B),
          IsStatedSkeinInvariant (Manifold.Orientation.euclidean 2) u v →
            v K = -((u : R) ^ 6 • v O) := by
  obtain ⟨ε, hε, H⟩ := StatedSanity.mk_twistedRibbon
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨K, O, hK, hO, -, -, h⟩ := H w hw hwε
  refine ⟨K, O, hK, hO, fun R _ u B _ _ v hv => ?_⟩
  obtain ⟨f, hf⟩ := hv.exists_algHom
  rw [← hf, ← hf, h R u, map_neg, map_smul]

end Twist

section Bigon

variable {R : Type*} [CommRing R] (u : Rˣ) {B : Type*} [Ring B] [Algebra R B]

/-- **The functions with the rules on the bigon.**  Four elements of an algebra are the values, on
the single arcs across the bigon with the states `(+, +)`, `(+, -)`, `(-, +)` and `(-, -)`, of a
function that obeys the rules, and of one only, when they satisfy the relations of the quantum
coordinate ring of `SL(2)` at `q² = u⁴`. -/
theorem existsUnique_bigon (a b c d : B) (hca : c * a = u ^ 4 • (a * c))
    (hdb : d * b = u ^ 4 • (b * d)) (hba : b * a = u ^ 4 • (a * b))
    (hdc : d * c = u ^ 4 • (c * d)) (hbc : b * c = c * b)
    (had : a * d - (u ^ 4)⁻¹ • (b * c) = 1) (hda : d * a - u ^ 4 • (c * b) = 1) :
    ∃! v : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Set.Icc (0 : ℝ) 1 × ℝ) → B,
      IsStatedSkeinInvariant Bigon.orientation u v ∧
        v (Bigon.arcs.tangle 1 ![1] ![1]) = a ∧ v (Bigon.arcs.tangle 1 ![1] ![-1]) = b ∧
        v (Bigon.arcs.tangle 1 ![-1] ![1]) = c ∧ v (Bigon.arcs.tangle 1 ![-1] ![-1]) = d := by
  obtain ⟨φ, ha, hb, hc, hd⟩ :=
    StatedAlgebraSanity.statedSkeinAlgebra_bigon_algEquiv_oqSL2 R u
  let g := QuantumGroup.OqSL2.lift (u ^ 4) a b c d hca hdb hba hdc hbc had hda
  refine ⟨fun T => g (φ (StatedSkein.mk _ R u T)),
    ⟨isStatedSkeinInvariant_algHom _ u (g.comp φ.toAlgHom), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg g ha).trans (by simp [g])
  · exact (congrArg g hb).trans (by simp [g])
  · exact (congrArg g hc).trans (by simp [g])
  · exact (congrArg g hd).trans (by simp [g])
  · rintro v ⟨hv, va, vb, vc, vd⟩
    obtain ⟨f, hf⟩ := hv.exists_algHom
    have hs : ∀ {x y}, φ x = y → f (φ.symm y) = f x := fun e => by
      rw [← e, φ.symm_apply_apply]
    have hg : f.comp φ.symm.toAlgHom = g := QuantumGroup.OqSL2.algHom_ext
      ((hs ha).trans ((hf _).trans (va.trans (by simp [g]))))
      ((hs hb).trans ((hf _).trans (vb.trans (by simp [g]))))
      ((hs hc).trans ((hf _).trans (vc.trans (by simp [g]))))
      ((hs hd).trans ((hf _).trans (vd.trans (by simp [g]))))
    funext T
    rw [← hf, ← hg]
    exact congrArg f (φ.symm_apply_apply _).symm

end Bigon

section Outside

/-- **Another dimension than two.**  The pictures of the relations live in charts of a surface.  In
another dimension the rules only say that the function is invariant under isotopy and takes the
empty tangle to `1` and stacks to products. -/
theorem isStatedSkeinInvariant_iff_of_finrank_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] (o : Manifold.Orientation I S) {R : Type*} [CommRing R] (u : Rˣ)
    {B : Type*} [Ring B] [Algebra R B] (hE : Module.finrank ℝ E ≠ 2)
    (v : StatedSurfaceTangle I S → B) :
    IsStatedSkeinInvariant o u v ↔ (∀ T T', StatedTangle.IsotopicB T T' → v T = v T') ∧
      v (StatedTangle.empty I (I.boundary S) ℤˣ) = 1 ∧
      ∀ T₁ T₂, v (StatedTangle.stack T₁ T₂) = v T₁ * v T₂ := by
  have hball : ∀ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ,
      ¬ IsOrientedBall (thickenedOrientation o) φ := by
    rintro φ ⟨-, hφ, -⟩
    obtain ⟨A, -, -⟩ := hφ 0
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (E × ℝ) :=
      A.finrank_eq
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self] at h1
    omega
  have hdisc : ∀ ψ : EuclideanHalfSpace 2 → S, ¬ IsOrientedHalfDisc o ψ := by
    rintro ψ ⟨-, hψ, -⟩
    obtain ⟨A, -, -⟩ := hψ 0
    exact hE (A.finrank_eq.symm.trans finrank_euclideanSpace_fin)
  refine ⟨fun h => ⟨h.isotopic, h.empty, h.stack⟩, fun h => ⟨h.1, h.2.1, h.2.2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ _ ⟨φ, hφ, -⟩
    exact absurd hφ (hball φ)
  · rintro _ _ ⟨φ, hφ, -⟩
    exact absurd hφ (hball φ)
  · rintro _ _ ⟨ψ, _, hψ, -⟩
    exact absurd hψ (hdisc ψ)
  · rintro _ _ _ ⟨ψ, _, hψ, -⟩
    exact absurd hψ (hdisc ψ)
  · rintro _ _ _ ⟨ψ, _, hψ, -⟩
    exact absurd hψ (hdisc ψ)

/-- **A closed boundary component** (Remark 2.2 of the source).  On the closed annulus without two
points of its outer circle, a function that obeys the rules has a value killed by `q² - 1 = u⁴ - 1`
on two radial arcs with equal states on the inner circle. -/
theorem closedBoundary_value {R : Type*} [CommRing R] (u : Rˣ) {B : Type*} [Ring B] [Algebra R B]
    {v : StatedSurfaceTangle ((𝓡∂ 1).prod (𝓡 1)) PuncturedAnnulus.surface → B}
    (h : IsStatedSkeinInvariant PuncturedAnnulus.orientation u v) (s μ₀ μ₁ : ℤˣ) :
    ((u : R) ^ 4 - 1) • v (StatedSanity.radialArcs s μ₀ μ₁) = 0 := by
  obtain ⟨f, hf⟩ := h.exists_algHom
  rw [← hf, ← map_smul, (StatedSanity.mk_radialArcs R u s μ₀ μ₁).1, map_zero]

end Outside

end Export.StatedInvariantSanity
