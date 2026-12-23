import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Monoidal.Fusion.Instances
import Canon.CategoryTheory.Monoidal.Fusion.Examples.GradedVecComparison
import Canon.CategoryTheory.Monoidal.Fusion.Examples.GroupoidGraded
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.MonoidAlgebra.MapDomain

noncomputable section

universe v v' u u'

namespace CategoryTheory.GrothendieckEquivalenceCocycleTwist

open MonoidalCategory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

section Transfer

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
  (e : Skeleton C ≃* Skeleton D)

/-- The ring map `K₀(C) → K₀(D)` induced by a monoid map `e` of the classes of objects that
carries the relation `[X₂] = [X₁] + [X₃]` of each short exact sequence of `C` to a relation of
`K₀(D)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def k0Map (he : ∀ S : ShortComplex C, S.ShortExact →
      grothendieckRel D (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₂)))
        (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₁)) + MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₃)))) :
    GrothendieckRing C →+* GrothendieckRing D :=
  RingQuot.lift ⟨(RingQuot.mkRingHom _).comp (MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom), by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    have h := RingQuot.mkRingHom_rel (he S hS)
    simp only [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, map_add,
      MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MulEquiv.coe_toMonoidHom] at h ⊢
    exact h⟩

/-- `k0Map` sends the class of `x` to the class of `e x`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem k0Map_mk (he : ∀ S : ShortComplex C, S.ShortExact →
      grothendieckRel D (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₂)))
        (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₁)) + MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₃))))
    (x : Skeleton C) :
    k0Map e he (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ x)) =
      RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (e x)) := by
  rw [k0Map, RingQuot.lift_mkRingHom_apply]
  simp only [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomain_single, MulEquiv.coe_toMonoidHom]

/-- A monoid isomorphism `e` of the classes of objects of `C` and of `D` that carries short exact
sequences to relations of `K₀` both ways, and simple classes to simple classes both ways, makes
`C` and `D` Grothendieck equivalent.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_of_mulEquiv
    (he : ∀ S : ShortComplex C, S.ShortExact →
      grothendieckRel D (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₂)))
        (MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₁)) + MonoidAlgebra.of ℤ _ (e (toSkeleton S.X₃))))
    (he' : ∀ S : ShortComplex D, S.ShortExact →
      grothendieckRel C (MonoidAlgebra.of ℤ _ (e.symm (toSkeleton S.X₂)))
        (MonoidAlgebra.of ℤ _ (e.symm (toSkeleton S.X₁)) +
          MonoidAlgebra.of ℤ _ (e.symm (toSkeleton S.X₃))))
    (hs : ∀ i : SimpleClass C, ∃ j : SimpleClass D, e (toSkeleton i.1.out) = toSkeleton j.1.out)
    (hs' : ∀ j : SimpleClass D, ∃ i : SimpleClass C,
      e.symm (toSkeleton j.1.out) = toSkeleton i.1.out) :
    IsGrothendieckEquivalent C D := by
  have hgf : (k0Map e.symm he').comp (k0Map e he) = RingHom.id _ := by
    refine RingQuot.ringQuot_ext _ _ (MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) ?_)
    refine MonoidHom.ext fun x => ?_
    change k0Map e.symm he' (k0Map e he (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ x))) =
      RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ x)
    rw [k0Map_mk, k0Map_mk, MulEquiv.symm_apply_apply]
  have hfg : (k0Map e he).comp (k0Map e.symm he') = RingHom.id _ := by
    refine RingQuot.ringQuot_ext _ _ (MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) ?_)
    refine MonoidHom.ext fun x => ?_
    change k0Map e he (k0Map e.symm he' (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ x))) =
      RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ x)
    rw [k0Map_mk, k0Map_mk, MulEquiv.apply_symm_apply]
  refine ⟨RingEquiv.ofRingHom (k0Map e he) (k0Map e.symm he') hfg hgf, fun i => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := hs i
    refine ⟨j, ?_⟩
    change k0Map e he (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (toSkeleton i.1.out))) = _
    rw [k0Map_mk, hj]
    rfl
  · obtain ⟨i, hi⟩ := hs' j
    refine ⟨i, ?_⟩
    change k0Map e.symm he' (RingQuot.mkRingHom _ (MonoidAlgebra.of ℤ _ (toSkeleton j.1.out))) = _
    rw [k0Map_mk, hi]
    rfl

end Transfer

section Twist

variable {G : Type} [Group G] [DecidableEq G] (k : Type) [Field k] (ω ω' : G × G × G → kˣ)
  [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); groupCohomology.IsMulActionCocycle₃ ω)]
  [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); groupCohomology.IsMulActionCocycle₃ ω')]

/-- The isomorphism classes of `Vec_G^ω` and of `Vec_G^ω'` are the same set, and the products of
classes agree: `[X ⊗ Y]` does not depend on the associator. This is the identity on classes, as an
isomorphism of monoids.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def skeletonMulEquiv :
    Skeleton (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory ≃* Skeleton
        (TwistedMonoidGradedVect.finiteDimensional k ω').FullSubcategory where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    let y' : Skeleton (TwistedMonoidGradedVect.finiteDimensional k ω').FullSubcategory := y
    let x' : Skeleton (TwistedMonoidGradedVect.finiteDimensional k ω').FullSubcategory := x
    exact (Skeleton.mul_eq x y).trans (Skeleton.mul_eq x' y').symm

/-- `Vec_G^ω` and `Vec_G^ω'` are Grothendieck equivalent, for any two 3-cocycles `ω`, `ω'`: the
based isomorphism `[X] ↦ [X]` sends the class of each simple object to the class of the same
simple object. At `ω' = 1` this is the pair `Vec_G^ω`, `Vec_G`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_twist :
    IsGrothendieckEquivalent (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory
        (TwistedMonoidGradedVect.finiteDimensional k ω').FullSubcategory :=
  isGrothendieckEquivalent_of_mulEquiv (skeletonMulEquiv k ω ω')
    (fun S hS => ⟨S, hS, rfl, rfl⟩) (fun S hS => ⟨S, hS, rfl, rfl⟩)
    (fun i => ⟨i, rfl⟩) (fun j => ⟨j, rfl⟩)

omit [DecidableEq G] in
/-- The constant cochain `1` is a 3-cocycle (trivial action): `k-Vec_G^1` is `k-Vec_G`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Example 2.3.8.

Catalogue: qt-def-grothendieck-equivalence. -/
instance factIsMulCocycle₃One :
    Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
      groupCohomology.IsMulActionCocycle₃ (1 : G × G × G → kˣ)) :=
  letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ)
  ⟨⟨fun _ _ _ _ => by
    simp only [Pi.one_apply, one_mul]
    rfl⟩⟩

end Twist

section Sign

/-- The group `ℤ/2`, written multiplicatively, with generator `s`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The generator `s` of `ℤ/2`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def gen : Z2 := Multiplicative.ofAdd 1

/-- The sign cochain `ω(a, b, c) = (-1)^{abc}` of `ℤ/2` with values in `ℤˣ = {±1}`: it is `-1`
exactly at `(s, s, s)`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def signCocycleInt (p : Z2 × Z2 × Z2) : ℤˣ :=
  if p.1 = gen ∧ p.2.1 = gen ∧ p.2.2 = gen then -1 else 1

/-- The sign cochain satisfies the 3-cocycle identity
`ω(ab, c, d) ω(a, b, cd) = ω(a, b, c) ω(a, bc, d) ω(b, c, d)`, checked on all sixteen quadruples.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signCocycleInt_cocycle : ∀ a b c d : Z2,
    signCocycleInt (a * b, c, d) * signCocycleInt (a, b, c * d) =
      signCocycleInt (a, b, c) * signCocycleInt (a, b * c, d) * signCocycleInt (b, c, d) := by
  decide

/-- The sign cochain of `ℤ/2` with values in `ℚˣ`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def signCocycle (p : Z2 × Z2 × Z2) : ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom (signCocycleInt p)

/-- The sign cochain is a 3-cocycle of `ℤ/2` with values in `ℚˣ` (trivial action).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
instance factIsMulCocycle₃Sign :
    Fact (letI := MulAction.compHom ℚˣ (1 : Z2 →* MulAut ℚˣ);
      groupCohomology.IsMulActionCocycle₃ signCocycle) :=
  letI := MulAction.compHom ℚˣ (1 : Z2 →* MulAut ℚˣ)
  ⟨⟨fun a b c d => by
    have h := congrArg (Units.map (Int.castRingHom ℚ).toMonoidHom)
      (signCocycleInt_cocycle a b c d)
    simp only [map_mul] at h
    exact h⟩⟩

/-- The value of the sign cocycle at `(s, s, s)` is `-1`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signCocycle_gen : (signCocycle (gen, gen, gen) : ℚ) = -1 := by
  have h : signCocycleInt (gen, gen, gen) = -1 := by decide
  simp only [signCocycle, Units.coe_map, h, Units.val_neg, Units.val_one]
  norm_num

/-- The sign cocycle is `1` at `(1, 1, s)`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signCocycle_one_one_gen : (signCocycle (1, 1, gen) : ℚ) = 1 := by
  have h : signCocycleInt (1, 1, gen) = 1 := by decide
  simp only [signCocycle, h, Units.val_one, map_one]

/-- The sign cocycle is `1` at `(s, 1, 1)`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signCocycle_gen_one_one : (signCocycle (gen, 1, 1) : ℚ) = 1 := by
  have h : signCocycleInt (gen, 1, 1) = 1 := by decide
  simp only [signCocycle, h, Units.val_one, map_one]

/-- The sign cocycle is not a coboundary: there is no 2-cochain `μ : ℤ/2 × ℤ/2 → ℚˣ` with
`ω(a, b, c) = μ(b, c) μ(a, bc) μ(ab, c)⁻¹ μ(a, b)⁻¹`. (At `(1, 1, s)` and `(s, 1, 1)` such a `μ`
has `μ(1, s) = μ(1, 1) = μ(s, 1)`, and then `dμ(s, s, s) = μ(s, 1) μ(1, s)⁻¹ = 1 ≠ -1`.) So
`Vec_{ℤ/2}^ω` is not `Vec_{ℤ/2}` with the tensor product of homogeneous objects rescaled.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem signCocycle_not_coboundary : ¬ ∃ μ : Z2 × Z2 → ℚˣ, ∀ a b c : Z2,
    signCocycle (a, b, c) = μ (b, c) * μ (a, b * c) * (μ (a * b, c))⁻¹ * (μ (a, b))⁻¹ := by
  rintro ⟨μ, hμ⟩
  have hss : gen * gen = 1 := by decide
  have h1 := hμ 1 1 gen
  have h2 := hμ gen 1 1
  have h3 := hμ gen gen gen
  simp only [one_mul, mul_one, hss] at h1 h2 h3
  rw [mul_inv_cancel_right] at h1
  rw [mul_inv_cancel_right] at h2
  have e1 : signCocycle (1, 1, gen) = 1 := Units.ext signCocycle_one_one_gen
  have e2 : signCocycle (gen, 1, 1) = 1 := Units.ext signCocycle_gen_one_one
  rw [e1, eq_comm, mul_inv_eq_one] at h1
  rw [e2, eq_comm, mul_inv_eq_one] at h2
  rw [h1, ← h2, mul_inv_cancel_right, mul_inv_cancel] at h3
  have h4 := congrArg Units.val h3
  rw [signCocycle_gen, Units.val_one] at h4
  norm_num at h4

/-- `Vec_{ℤ/2}^ω` over `ℚ`, `ω` the sign cocycle, and `Vec_{ℤ/2}` over `ℚ` are Grothendieck
equivalent: the literature's pair, same simple objects `δ_1`, `δ_s` and same fusion rules, with
associators differing by `ω(s, s, s) = -1` on `δ_s ⊗ δ_s ⊗ δ_s`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem isGrothendieckEquivalent_vecZ2_sign :
    IsGrothendieckEquivalent (TwistedMonoidGradedVect.finiteDimensional ℚ
        signCocycle).FullSubcategory
      (TwistedMonoidGradedVect.finiteDimensional ℚ (1 : Z2 × Z2 × Z2 → ℚˣ)).FullSubcategory :=
  isGrothendieckEquivalent_twist ℚ _ _

/-- The `ℤ/2`-graded space `δ_1 ⊕ δ_s` with `ℚ` in both degrees.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def sumSimples : MonoidGradedVect ℚ Z2 := fun _ => 𝟙_ (ModuleCat.{0} ℚ)

open GradedObject.Monoidal in
/-- The twist by a cochain `ν` acts on the summand `(X_a ⊗ Y_b) ⊗ Z_c` as the scalar `ν(a, b, c)`.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Example 2.3.8.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem ιTensorObj₃'_twist (ν : Z2 × Z2 × Z2 → ℚˣ) (X Y Z : MonoidGradedVect ℚ Z2)
    (a b c j : Additive Z2) (h : a + b + c = j) :
    ιTensorObj₃' X Y Z a b c j h ≫ MonoidGradedVect.twist ν X Y Z j =
      (ν (a.toMul, b.toMul, c.toMul) : ℚ) • ιTensorObj₃' X Y Z a b c j h :=
  GradedObject.ι_mapBifunctor₁₂BifunctorDesc (ρ₁₂ := ρ₁₂ (I := Additive Z2)) _ _ _ _ h

open GradedObject.Monoidal in
/-- The inclusion of the summand `(ℚ ⊗ ℚ) ⊗ ℚ` of degree `(s, s, s)` into
`((δ_1 ⊕ δ_s)^{⊗ 3})_s` is not zero.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem ιTensorObj₃'_sumSimples_ne_zero (j : Additive Z2)
    (h : Additive.ofMul gen + Additive.ofMul gen + Additive.ofMul gen = j) :
    ιTensorObj₃' sumSimples sumSimples sumSimples (Additive.ofMul gen) (Additive.ofMul gen)
      (Additive.ofMul gen) j h ≠ 0 := by
  intro h0
  have t1 : GradedObject.HasTensor sumSimples sumSimples := inferInstance
  have t2 : GradedObject.HasTensor (GradedObject.Monoidal.tensorObj sumSimples sumSimples)
    sumSimples := inferInstance
  have c1 := t1 (Additive.ofMul gen + Additive.ofMul gen)
  have c2 := t2 j
  have s1 : IsSplitMono (ιTensorObj sumSimples sumSimples (Additive.ofMul gen)
      (Additive.ofMul gen) (Additive.ofMul gen + Additive.ofMul gen) rfl) := by
    unfold ιTensorObj GradedObject.ιMapBifunctorMapObj GradedObject.ιMapObj
    exact Limits.isSplitMono_sigma_ι (C := ModuleCat.{0} ℚ) _ _
  have m2 : IsSplitMono (ιTensorObj (GradedObject.Monoidal.tensorObj sumSimples sumSimples)
      sumSimples
      (Additive.ofMul gen + Additive.ofMul gen) (Additive.ofMul gen) j h) := by
    unfold ιTensorObj GradedObject.ιMapBifunctorMapObj GradedObject.ιMapObj
    exact Limits.isSplitMono_sigma_ι (C := ModuleCat.{0} ℚ) _ _
  have m3 : Mono (ιTensorObj sumSimples sumSimples (Additive.ofMul gen) (Additive.ofMul gen)
      (Additive.ofMul gen + Additive.ofMul gen) rfl ▷ sumSimples (Additive.ofMul gen)) := by
    change Mono ((tensorRight (sumSimples (Additive.ofMul gen))).map _)
    infer_instance
  have m : Mono (ιTensorObj₃' sumSimples sumSimples sumSimples (Additive.ofMul gen)
      (Additive.ofMul gen) (Additive.ofMul gen) j h) := by
    unfold ιTensorObj₃'
    infer_instance
  have hz : Limits.IsZero ((𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) :=
    @Limits.IsZero.of_mono_eq_zero _ _ _ _ _ _ m h0
  have hz1 : Limits.IsZero (𝟙_ (ModuleCat.{0} ℚ)) :=
    hz.of_iso ((λ_ _).symm ≪≫ whiskerRightIso (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm _)
  have hs := ModuleCat.isZero_iff_subsingleton.1 hz1
  exact zero_ne_one (@Subsingleton.elim ℚ hs 0 1)

/-- `δ_1 ⊕ δ_s` as an object of `Vec_{ℤ/2}^ω`, `ω` the sign cocycle.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def sumSimplesTwisted : TwistedGradedObject ℚ signCocycle := sumSimples

/-- `δ_1 ⊕ δ_s` as an object of `Vec_{ℤ/2}` (the twist by the cocycle `1`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def sumSimplesPlain : TwistedGradedObject ℚ (1 : Z2 × Z2 × Z2 → ℚˣ) := sumSimples

open GradedObject.Monoidal in
/-- The two categories of the pair are different as monoidal categories on the nose. Take
`X = δ_1 ⊕ δ_s`. The associator `(X ⊗ X) ⊗ X ≅ X ⊗ (X ⊗ X)` of `Vec_{ℤ/2}^ω` (`ω` the sign
cocycle) is not that of `Vec_{ℤ/2}`: on the summand `(X_s ⊗ X_s) ⊗ X_s` the first is `-1` times
the second.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem associator_sign_ne_associator_one :
    (α_ sumSimplesTwisted sumSimplesTwisted sumSimplesTwisted).hom ≠
      (α_ sumSimplesPlain sumSimplesPlain sumSimplesPlain).hom := by
  intro h
  have h' : MonoidGradedVect.twist signCocycle sumSimples sumSimples sumSimples =
      MonoidGradedVect.twist 1 sumSimples sumSimples sumSimples := by
    have h2 : (MonoidGradedVect.twistedAssociator signCocycle sumSimples sumSimples
        sumSimples).hom = (MonoidGradedVect.twistedAssociator 1 sumSimples sumSimples
          sumSimples).hom := h
    simp only [MonoidGradedVect.twistedAssociator, MonoidGradedVect.twistIso,
      Iso.trans_hom] at h2
    exact (cancel_mono _).1 h2
  have hs : Additive.ofMul gen + Additive.ofMul gen + Additive.ofMul gen = Additive.ofMul gen := by
    decide
  have h3 := congrArg (fun φ => ιTensorObj₃' sumSimples sumSimples sumSimples (Additive.ofMul gen)
    (Additive.ofMul gen) (Additive.ofMul gen) _ hs ≫ φ (Additive.ofMul gen)) h'
  simp only [ιTensorObj₃'_twist, toMul_ofMul, signCocycle_gen, Pi.one_apply, Units.val_one,
    one_smul, neg_smul] at h3
  apply ιTensorObj₃'_sumSimples_ne_zero _ hs
  have h4 : (2 : ℚ) • ιTensorObj₃' sumSimples sumSimples sumSimples (Additive.ofMul gen)
      (Additive.ofMul gen) (Additive.ofMul gen) _ hs = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h3]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- `δ_1 ⊕ δ_s` is finite-dimensional (finitely supported, each degree of dimension one).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finiteDimensional_sumSimples : MonoidGradedVect.finiteDimensional ℚ Z2 sumSimples :=
  ⟨Set.toFinite _, fun _ => inferInstanceAs (FiniteDimensional ℚ ℚ)⟩

/-- `δ_1 ⊕ δ_s` as an object of the finite-dimensional part of `Vec_{ℤ/2}^ω`, `ω` the sign
cocycle.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def sumSimplesTwistedFD : (TwistedMonoidGradedVect.finiteDimensional ℚ signCocycle).FullSubcategory :=
  ⟨sumSimples, finiteDimensional_sumSimples⟩

/-- `δ_1 ⊕ δ_s` as an object of the finite-dimensional part of `Vec_{ℤ/2}`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def sumSimplesPlainFD : (TwistedMonoidGradedVect.finiteDimensional ℚ
    (1 : Z2 × Z2 × Z2 → ℚˣ)).FullSubcategory :=
  ⟨sumSimples, finiteDimensional_sumSimples⟩

/-- The same on the two categories of `isGrothendieckEquivalent_vecZ2_sign` themselves: the
associators of `Vec_{ℤ/2}^ω` and of `Vec_{ℤ/2}` (finite-dimensional parts) at
`X = δ_1 ⊕ δ_s` differ.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem associator_sign_ne_associator_one_fd :
    (α_ sumSimplesTwistedFD sumSimplesTwistedFD sumSimplesTwistedFD).hom.hom ≠
      (α_ sumSimplesPlainFD sumSimplesPlainFD sumSimplesPlainFD).hom.hom :=
  associator_sign_ne_associator_one

end Sign

section Dimension

open Limits

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [Field k]
  {ω : G × G × G → kˣ}
  [hω : Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); groupCohomology.IsMulActionCocycle₃ ω)]

variable (k ω) in
/-- The standing equivalence of `Vec_G` (graded objects of `FGModuleCat`) with the
finite-dimensional graded spaces, read as the finite-dimensional part of `k-Vec_G^ω` (the same
category for every `ω`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def equivFD : GrFGModuleCat k G ≌ (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory :=
  (GrFGModuleCat.toMonoidGradedVect k G).asEquivalence

variable (k) in
/-- The component of degree `g`, from `Vec_G` (graded `FGModuleCat`) to `FGModuleCat`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def evalDegree (g : Additive G) : GrFGModuleCat k G ⥤ FGModuleCat.{0} k :=
  (piEquivalenceFunctorDiscrete _ _).functor ⋙ (evaluation _ _).obj ⟨g⟩

omit [Fintype G] [DecidableEq G] in
/-- Taking the component of degree `g` sends zero maps to zero maps.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (g : Additive G) : (evalDegree k g).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

omit [Fintype G] [DecidableEq G] in
/-- Taking the component of degree `g` preserves finite limits (computed degreewise).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (g : Additive G) : PreservesFiniteLimits (evalDegree (G := G) k g) := by
  unfold evalDegree; infer_instance

omit [Fintype G] [DecidableEq G] in
/-- Taking the component of degree `g` preserves finite colimits (computed degreewise).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
instance (g : Additive G) : PreservesFiniteColimits (evalDegree (G := G) k g) := by
  unfold evalDegree; infer_instance

omit [Fintype G] [DecidableEq G] in
/-- Dimension is additive on short exact sequences of finite-dimensional `k`-modules
(short complexes in `FGModuleCat k`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_add_of_shortExact {S : ShortComplex (FGModuleCat.{0} k)} (hS : S.ShortExact) :
    Module.finrank k S.X₂ = Module.finrank k S.X₁ + Module.finrank k S.X₃ := by
  have h := hS.map_of_exact (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))
  have : Module.Finite k (S.map (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))).X₁ :=
    inferInstanceAs (Module.Finite k S.X₁)
  have : Module.Finite k (S.map (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))).X₃ :=
    inferInstanceAs (Module.Finite k S.X₃)
  exact ModuleCat.free_shortExact_finrank_add h rfl rfl

omit [Group G] [DecidableEq G] hω in
/-- Passing through the equivalence with `Vec_G` does not change the dimension of a degree.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_equivFD_inverse (X : (TwistedMonoidGradedVect.finiteDimensional k
    ω).FullSubcategory) (g : Additive G) :
    Module.finrank k (((equivFD k ω).inverse.obj X) g) = Module.finrank k (X.obj g) := by
  let e := (equivFD k ω).counitIso.app X
  exact (LinearEquiv.finrank_eq
    ({ hom := e.hom.hom g, inv := e.inv.hom g,
       hom_inv_id := congr_fun (congrArg InducedCategory.Hom.hom e.hom_inv_id) g,
       inv_hom_id := congr_fun (congrArg InducedCategory.Hom.hom e.inv_hom_id) g } :
      ((equivFD k ω).functor.obj ((equivFD k ω).inverse.obj X)).obj g ≅ X.obj g).toLinearEquiv)

omit [Group G] [DecidableEq G] hω in
/-- Dimension is additive on short exact sequences of `Vec_G^ω`, degree by degree.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_fd_shortExact {S : ShortComplex (TwistedMonoidGradedVect.finiteDimensional k
    ω).FullSubcategory}
    (hS : S.ShortExact) (g : Additive G) :
    Module.finrank k (S.X₂.obj g) =
      Module.finrank k (S.X₁.obj g) + Module.finrank k (S.X₃.obj g) := by
  have h := hS.map_of_exact ((equivFD k ω).inverse ⋙ evalDegree k g)
  rw [← finrank_equivFD_inverse, ← finrank_equivFD_inverse, ← finrank_equivFD_inverse]
  exact finrank_add_of_shortExact h

open Classical in
/-- `dim (X ⊗ Y)_g = Σ_{ab = g} dim X_a · dim Y_b` in `Vec_G^ω`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_tensor_apply (X Y : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory)
    (g : Additive G) :
    Module.finrank k ((X ⊗ Y).obj g) =
      ∑ p : {p : Additive G × Additive G // p.1 + p.2 = g},
        Module.finrank k (X.obj p.1.1) * Module.finrank k (Y.obj p.1.2) := by
  let F := GradedObject.mapObjFun (((GradedObject.mapBifunctor (curriedTensor (ModuleCat.{0} k))
    (Additive G) (Additive G)).obj X.obj).obj Y.obj) (fun p => p.1 + p.2) g
  change Module.finrank k (∐ F : ModuleCat.{0} k) = _
  have hX := X.property.2
  have hY := Y.property.2
  have hF : ∀ i, Module.Finite k (F i) := fun i => by
    have := hX i.1.1
    have := hY i.1.2
    exact inferInstanceAs (Module.Finite k (TensorProduct k (X.obj i.1.1) (Y.obj i.1.2)))
  rw [(ModuleCat.coprodIsoDirectSum F).toLinearEquiv.finrank_eq, Module.finrank_directSum]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => by simp) _ _ fun p => ?_
  exact Module.finrank_tensorProduct

/-- The total dimension `Σ_g dim X_g` of an object of `Vec_G^ω`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def totalDim (X : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) : ℤ :=
  ∑ g : Additive G, (Module.finrank k (X.obj g) : ℤ)

/-- The total dimension is multiplicative: `dim (X ⊗ Y) = dim X · dim Y`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDim_tensor (X Y : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) :
    totalDim (X ⊗ Y) = totalDim X * totalDim Y := by
  classical
  simp only [totalDim, finrank_tensor_apply, Nat.cast_sum, Nat.cast_mul]
  rw [Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_fiberwise (fun p : Additive G × Additive G => p.1 + p.2)
    (fun p => (Module.finrank k (X.obj p.1) : ℤ) * Module.finrank k (Y.obj p.2))

omit [Group G] [DecidableEq G] hω in
/-- Isomorphic objects have the same total dimension.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDim_iso {X Y : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory}
    (e : X ≅ Y) :
    totalDim X = totalDim Y := by
  refine Finset.sum_congr rfl fun g _ => ?_
  have e' : X.obj g ≅ Y.obj g :=
    { hom := e.hom.hom g, inv := e.inv.hom g,
      hom_inv_id := congr_fun (congrArg InducedCategory.Hom.hom e.hom_inv_id) g,
      inv_hom_id := congr_fun (congrArg InducedCategory.Hom.hom e.inv_hom_id) g }
  rw [e'.toLinearEquiv.finrank_eq]

/-- The unit `𝟙 = δ_1` has total dimension `1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDim_tensorUnit : totalDim (𝟙_ (TwistedMonoidGradedVect.finiteDimensional k
    ω).FullSubcategory) = 1 := by
  rw [totalDim, Finset.sum_eq_single (0 : Additive G)]
  · change (Module.finrank k ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) 0) : ℤ) = 1
    rw [(GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
      (C := ModuleCat.{0} k)).toLinearEquiv.finrank_eq]
    exact_mod_cast Module.finrank_self k
  · intro g _ hg
    have h := (GradedObject.Monoidal.isInitialTensorUnitApply (I := Additive G)
      (C := ModuleCat.{0} k) g hg).isZero
    have : Subsingleton ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) g) := ModuleCat.isZero_iff_subsingleton.1 h
    change ((Module.finrank k ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) g)) : ℤ) = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Group G] [DecidableEq G] hω in
/-- The total dimension is additive on short exact sequences of `Vec_G^ω`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDim_shortExact {S : ShortComplex (TwistedMonoidGradedVect.finiteDimensional k
    ω).FullSubcategory}
    (hS : S.ShortExact) : totalDim S.X₂ = totalDim S.X₁ + totalDim S.X₃ := by
  simp only [totalDim, ← Finset.sum_add_distrib, finrank_fd_shortExact hS, Nat.cast_add]

variable (k ω) in
/-- The total dimension on isomorphism classes, as a monoid map to `(ℤ, ·)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def totalDimSkeleton : Skeleton (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory →* ℤ where
  toFun := _root_.Quotient.lift (fun X : (TwistedMonoidGradedVect.finiteDimensional k
      ω).FullSubcategory => totalDim X)
    fun _ _ ⟨e⟩ => totalDim_iso e
  map_one' := by
    rw [Skeleton.one_eq]
    exact totalDim_tensorUnit
  map_mul' x y := by
    induction x using _root_.Quotient.inductionOn
    induction y using _root_.Quotient.inductionOn
    rename_i X Y
    rw [← Skeleton.toSkeleton_tensorObj]
    exact totalDim_tensor X Y

variable (k ω) in
/-- The total dimension as a ring map `K₀(Vec_G^ω) → ℤ`, `[X] ↦ Σ_g dim X_g`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def totalDimK0 : GrothendieckRing (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory
    →+* ℤ :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ ℤ (Skeleton
      (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory)
    (totalDimSkeleton k ω)).toRingHom, by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of]
    exact totalDim_shortExact hS⟩

/-- `totalDimK0 [X] = Σ_g dim X_g`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDimK0_cls (X : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) :
    totalDimK0 k ω (GrothendieckRing.cls X) = totalDim X := by
  simp only [totalDimK0, GrothendieckRing.cls, RingQuot.lift_mkRingHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of]
  rfl

variable (k ω) in
/-- `K₀(Vec_G^ω)` is not the zero ring, for a finite group `G`: the total dimension sends `1` to
`1` and `0` to `0`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem nontrivial_grothendieckRing :
    Nontrivial (GrothendieckRing (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) :=
  ⟨⟨1, 0, fun h => by
    have h' := congrArg (totalDimK0 k ω) h
    rw [map_one, map_zero] at h'
    exact one_ne_zero h'⟩⟩

end Dimension

/-- In `K₀(Vec_{ℤ/2}^ω)`, `ω` the sign cocycle, the class of `δ_1 ⊕ δ_s` has total dimension `2`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem totalDimK0_sumSimples :
    totalDimK0 ℚ signCocycle (GrothendieckRing.cls sumSimplesTwistedFD) = 2 := by
  rw [totalDimK0_cls]
  change ∑ g : Additive Z2, (Module.finrank ℚ (𝟙_ (ModuleCat.{0} ℚ)) : ℤ) = 2
  rw [Finset.sum_const, Finset.card_univ]
  change (Fintype.card (Additive Z2) : ℤ) • ((Module.finrank ℚ ℚ : ℕ) : ℤ) = 2
  rw [Module.finrank_self]
  rfl

/-- Both rings of the closed pair are non-zero: `K₀(Vec_{ℤ/2}^ω ⊗ ℚ)` and `K₀(Vec_{ℤ/2} ⊗ ℚ)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem nontrivial_grothendieckRing_vecZ2 :
    Nontrivial (GrothendieckRing (TwistedMonoidGradedVect.finiteDimensional ℚ
        signCocycle).FullSubcategory) ∧
      Nontrivial (GrothendieckRing (TwistedMonoidGradedVect.finiteDimensional ℚ
          (1 : Z2 × Z2 × Z2 → ℚˣ)).FullSubcategory) :=
  ⟨nontrivial_grothendieckRing ℚ _, nontrivial_grothendieckRing ℚ _⟩

section SimpleDelta

open Limits

variable {k : Type} [Field k] {G : Type} [DecidableEq G]

/-- The map `(single a).obj Z ⟶ T` of `Vec_G` (graded `FGModuleCat`) given by `Z ⟶ T_a`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def singleDescDegree {a : Additive G} {Z : FGModuleCat.{0} k} {T : GrFGModuleCat k G}
    (φ : Z ⟶ T a) : (GradedObject.single a).obj Z ⟶ T := fun c =>
  if h : c = a then
    (GradedObject.singleObjApplyIsoOfEq a Z c h).hom ≫ φ ≫ eqToHom (congrArg T h.symm)
  else 0

/-- `singleDescDegree φ` in degree `a`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem singleDescDegree_self {a : Additive G} {Z : FGModuleCat.{0} k} {T : GrFGModuleCat k G}
    (φ : Z ⟶ T a) : singleDescDegree φ a = (GradedObject.singleObjApplyIso a Z).hom ≫ φ := by
  rw [singleDescDegree, dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- `singleDescDegree φ` vanishes outside degree `a`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem singleDescDegree_of_ne {a c : Additive G} {Z : FGModuleCat.{0} k}
    {T : GrFGModuleCat k G} (φ : Z ⟶ T a) (h : c ≠ a) : singleDescDegree φ c = 0 := dif_neg h

/-- A monomorphism of `Vec_G` is a monomorphism in each degree.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem mono_apply_degree {Y T : GrFGModuleCat k G} (f : Y ⟶ T) [Mono f] (c : Additive G) :
    Mono (f c) :=
  ⟨fun {Z} g₁ g₂ h => by
    have H : singleDescDegree (a := c) g₁ ≫ f = singleDescDegree g₂ ≫ f :=
      GradedObject.hom_ext _ _ fun d => by
        by_cases hd : d = c
        · subst hd
          simp only [GradedObject.categoryOfGradedObjects_comp, singleDescDegree_self,
            Category.assoc, h]
        · simp only [GradedObject.categoryOfGradedObjects_comp, singleDescDegree_of_ne _ hd,
            zero_comp]
    have := congrFun ((cancel_mono f).1 H) c
    rwa [singleDescDegree_self, singleDescDegree_self, cancel_epi] at this⟩

/-- `δ_a`, the line `k` in degree `a` and zero elsewhere, is a simple object of `Vec_G`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem simple_single (a : Additive G) :
    @Simple (GrFGModuleCat k G) _ _ ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k))) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have hzero : IsZero ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) :
          GrFGModuleCat k G) := (IsZero.iff_id_eq_zero _).2 (by
        rw [← IsIso.inv_hom_id (0 : Y ⟶ _), comp_zero])
      have h1 : IsZero (((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) :
          GrFGModuleCat k G) a) :=
        (IsZero.iff_id_eq_zero _).2 (congrFun ((IsZero.iff_id_eq_zero _).1 hzero) a)
      exact Groupoid.not_isZero_unit (k := k)
        (h1.of_iso (GradedObject.singleObjApplyIso a _).symm)
    · intro hf
      have hz : ∀ c, c ≠ a → IsZero (((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) :
          GrFGModuleCat k G) c) := fun c hc =>
        (GradedObject.isInitialSingleObjApply a _ c hc).isZero
      have hfa : f a ≠ 0 := fun h0 => hf (GradedObject.hom_ext _ _ fun c => by
        by_cases hc : c = a
        · subst hc; exact h0
        · exact (hz c hc).eq_of_tgt _ _)
      have : ∀ c, IsIso (f c) := fun c => by
        have := mono_apply_degree f c
        by_cases hc : c = a
        · subst hc
          have := mono_comp (f c)
            (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{0} k))).hom
          have : IsIso (f c ≫ (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{0} k))).hom) :=
            Groupoid.isIso_of_mono_unit _ fun h0 =>
              hfa ((cancel_mono _).1 (h0.trans zero_comp.symm))
          rw [← Category.comp_id (f c),
            ← Iso.hom_inv_id (GradedObject.singleObjApplyIso c (𝟙_ (FGModuleCat.{0} k))),
            ← Category.assoc]
          infer_instance
        · have hY : IsZero (Y c) := IsZero.of_mono (f c) (hz c hc)
          exact ⟨⟨0, hY.eq_of_src _ _, (hz c hc).eq_of_src _ _⟩⟩
      exact GradedObject.isIso_of_isIso_apply f

/-- The map `δ_a ⟶ X` of a nonzero vector `v ∈ X_a` is nonzero.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem singleDescDegree_vecHom_ne_zero {X : GrFGModuleCat k G} {a : Additive G} {v : X a}
    (hv : v ≠ 0) : singleDescDegree (Groupoid.vecHom v) ≠ 0 := fun h0 => hv (by
  have h1 : (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} k))).hom ≫
      Groupoid.vecHom v =
      (GradedObject.singleObjApplyIso a (𝟙_ (FGModuleCat.{0} k))).hom ≫ 0 := by
    rw [← singleDescDegree_self, comp_zero]
    exact congrFun h0 a
  have h2 : (1 : k) • v = 0 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_epi _).1 h1)
  rwa [one_smul] at h2)

/-- Every simple object of `Vec_G` is some `δ_a`: a nonzero degree `Y_a` gives a nonzero map
`δ_a ⟶ Y`, an isomorphism by Schur's lemma.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem exists_iso_single (Y : GrFGModuleCat k G) (hY : @Simple (GrFGModuleCat k G) _ _ Y) :
    ∃ a : Additive G, Nonempty
      (((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) : GrFGModuleCat k G) ≅ Y) := by
  by_contra H
  refine @Simple.not_isZero _ _ _ Y hY ((IsZero.iff_id_eq_zero _).2
    (GradedObject.hom_ext _ _ fun a => ?_))
  by_contra hne
  have hv : ∃ v : Y a, v ≠ 0 := by
    by_contra hv
    exact hne (by ext x; exact not_not.1 fun hx => hv ⟨x, hx⟩)
  obtain ⟨v, hv⟩ := hv
  have hs := simple_single (k := k) (G := G) a
  exact H ⟨a, ⟨@asIso _ _ _ _ _ (@isIso_of_hom_simple _ _ _ _ _ _ hs hY _
    (singleDescDegree_vecHom_ne_zero hv))⟩⟩

end SimpleDelta

section Simples

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [Field k]
  {ω : G × G × G → kˣ}
  [hω : Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); groupCohomology.IsMulActionCocycle₃ ω)]

omit [Group G] hω in
/-- `δ_a` is a simple object of `Vec_G^ω` (finite-dimensional part), through the standing
equivalence with `Vec_G`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem simple_deltaFD (a : Additive G) :
    Simple ((equivFD k ω).functor.obj ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)))) :=
  @simple_obj _ _ _ _ _ _ (equivFD k ω).functor _ _ (simple_single a)

omit hω in
variable (k ω) in
/-- `Vec_G^ω` has a simple object (`δ_1`), so the based clauses of a Grothendieck equivalence
from or to it are not vacuous.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem nonempty_simpleClass : Nonempty (SimpleClass
    (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) := by
  let X := (equivFD k ω).functor.obj ((GradedObject.single (0 : Additive G)).obj
    (𝟙_ (FGModuleCat.{0} k)))
  have := simple_deltaFD (k := k) (ω := ω) (0 : Additive G)
  exact ⟨⟨_root_.Quotient.mk _ X, Simple.of_iso
    (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) X))⟩⟩

omit [Group G] hω in
/-- Every simple object of `Vec_G^ω` (finite-dimensional part) is isomorphic to some `δ_a`: the
simple classes are those of the `δ_a`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem exists_iso_deltaFD (X : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory)
    [Simple X] :
    ∃ a : Additive G, Nonempty ((equivFD k ω).functor.obj
      ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k))) ≅ X) := by
  obtain ⟨a, ⟨e⟩⟩ := exists_iso_single ((equivFD k ω).inverse.obj X)
    (simple_obj (equivFD k ω).inverse X)
  exact ⟨a, ⟨(equivFD k ω).functor.mapIso e ≪≫ (equivFD k ω).counitIso.app X⟩⟩

variable (k ω) in
/-- `δ_a` as an object of `Vec_G^ω` (finite-dimensional part): the line `k` in degree `a`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev deltaFD (a : Additive G) : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory :=
  (equivFD k ω).functor.obj ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)))

omit [Group G] hω in
/-- `dim (δ_a)_c` is `1` if `c = a` and `0` otherwise.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem finrank_deltaFD (a c : Additive G) :
    Module.finrank k ((deltaFD k ω a).obj c) = if c = a then 1 else 0 := by
  change Module.finrank k (((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) :
    GrFGModuleCat k G) c) = _
  split_ifs with h
  · subst h
    rw [(FGModuleCat.isoToLinearEquiv (GradedObject.singleObjApplyIso c
      (𝟙_ (FGModuleCat.{0} k)))).finrank_eq]
    exact Module.finrank_self k
  · have hz := (GradedObject.isInitialSingleObjApply a (𝟙_ (FGModuleCat.{0} k)) c h).isZero
    let X : FGModuleCat.{0} k :=
      ((GradedObject.single a).obj (𝟙_ (FGModuleCat.{0} k)) : GrFGModuleCat k G) c
    have h0 : ∀ x : X, x = 0 := fun x =>
      congrArg (fun f : X ⟶ X => f.hom.hom x) ((Limits.IsZero.iff_id_eq_zero X).1 hz)
    have : Subsingleton X := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    exact Module.finrank_zero_of_subsingleton

omit [Group G] hω in
/-- `δ_a ≅ δ_b` only if `a = b`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem eq_of_iso_deltaFD {a b : Additive G} (e : deltaFD k ω a ≅ deltaFD k ω b) : a = b := by
  have e' : (deltaFD k ω a).obj a ≅ (deltaFD k ω b).obj a :=
    { hom := e.hom.hom a, inv := e.inv.hom a,
      hom_inv_id := congr_fun (congrArg InducedCategory.Hom.hom e.hom_inv_id) a,
      inv_hom_id := congr_fun (congrArg InducedCategory.Hom.hom e.inv_hom_id) a }
  have h := e'.toLinearEquiv.finrank_eq
  rw [finrank_deltaFD, finrank_deltaFD, if_pos rfl] at h
  by_contra hab
  rw [if_neg hab] at h
  exact one_ne_zero h

variable (k ω) in
/-- The simple class `[δ_a]` of `Vec_G^ω`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
def simpleClassOfDegree (a : Additive G) : SimpleClass
    (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory :=
  have := simple_deltaFD (k := k) (ω := ω) a
  ⟨_root_.Quotient.mk _ (deltaFD k ω a), Simple.of_iso
    (Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid _) (deltaFD k ω a)))⟩

omit [Group G] hω in
variable (k ω) in
/-- `a ↦ [δ_a]` is a bijection from `G` onto the simple classes of `Vec_G^ω`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem simpleClassOfDegree_bijective :
    Function.Bijective (simpleClassOfDegree (G := G) k ω) := by
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    obtain ⟨e⟩ := _root_.Quotient.exact h'
    exact eq_of_iso_deltaFD e
  · intro i
    have := i.2
    obtain ⟨a, ⟨e⟩⟩ := exists_iso_deltaFD (k := k) (ω := ω) i.1.out
    refine ⟨a, Subtype.ext ?_⟩
    change _root_.Quotient.mk _ (deltaFD k ω a) = i.1
    conv_rhs => rw [← _root_.Quotient.out_eq i.1]
    exact _root_.Quotient.sound ⟨e⟩

omit [Group G] hω in
variable (k ω) in
/-- The rank of `Vec_G^ω` (the number of simple classes) is `|G|`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.3.1, p. 38.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem rank_fd : SimpleClass.rank (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory =
    Fintype.card G := by
  rw [SimpleClass.rank, ← Nat.card_eq_of_bijective _ (simpleClassOfDegree_bijective k ω),
    Nat.card_eq_fintype_card]
  exact Fintype.card_congr Additive.toMul

end Simples

/-- Both categories of the closed pair have rank two: the simple classes are `[δ_1]`, `[δ_s]`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §6.3.1, p. 38.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem rank_vecZ2 :
    SimpleClass.rank (TwistedMonoidGradedVect.finiteDimensional ℚ signCocycle).FullSubcategory = 2 ∧
      SimpleClass.rank (TwistedMonoidGradedVect.finiteDimensional ℚ
          (1 : Z2 × Z2 × Z2 → ℚˣ)).FullSubcategory = 2 :=
  ⟨rank_fd ℚ _, rank_fd ℚ _⟩

section Weighted

open Limits

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [Field k]
  {ω : G × G × G → kˣ}
  [hω : Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ); groupCohomology.IsMulActionCocycle₃ ω)]
  {R : Type} [CommRing R] (c : Multiplicative (Additive G) →* R)

/-- The dimension weighted by a character `c` of `G`: `Σ_g dim X_g · c(g)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def weightedDim (X : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) : R :=
  ∑ g : Additive G, (Module.finrank k (X.obj g) : R) * c (Multiplicative.ofAdd g)

/-- The weighted dimension is multiplicative.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDim_tensor (X Y : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) :
    weightedDim c (X ⊗ Y) = weightedDim c X * weightedDim c Y := by
  classical
  simp only [weightedDim, finrank_tensor_apply, Nat.cast_sum, Nat.cast_mul]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_fiberwise (fun p : Additive G × Additive G => p.1 + p.2)
    (fun p => (Module.finrank k (X.obj p.1) : R) * c (Multiplicative.ofAdd p.1) *
      ((Module.finrank k (Y.obj p.2) : R) * c (Multiplicative.ofAdd p.2)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hc : c (Multiplicative.ofAdd g) =
      c (Multiplicative.ofAdd p.1.1) * c (Multiplicative.ofAdd p.1.2) := by
    rw [← map_mul, ← ofAdd_add, p.2]
  rw [hc]
  ring

omit [DecidableEq G] hω in
/-- Isomorphic objects have the same weighted dimension.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDim_iso {X Y : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory}
    (e : X ≅ Y) :
    weightedDim c X = weightedDim c Y := by
  refine Finset.sum_congr rfl fun g _ => ?_
  have e' : X.obj g ≅ Y.obj g :=
    { hom := e.hom.hom g, inv := e.inv.hom g,
      hom_inv_id := congr_fun (congrArg InducedCategory.Hom.hom e.hom_inv_id) g,
      inv_hom_id := congr_fun (congrArg InducedCategory.Hom.hom e.inv_hom_id) g }
  rw [e'.toLinearEquiv.finrank_eq]

/-- The unit has weighted dimension `1`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDim_tensorUnit : weightedDim c (𝟙_
    (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) = 1 := by
  rw [weightedDim, Finset.sum_eq_single (0 : Additive G)]
  · change (Module.finrank k ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) 0) : R) * c (Multiplicative.ofAdd 0) = 1
    rw [(GradedObject.Monoidal.tensorUnit₀ (I := Additive G)
      (C := ModuleCat.{0} k)).toLinearEquiv.finrank_eq, ofAdd_zero, map_one, mul_one]
    have h1 : Module.finrank k (𝟙_ (ModuleCat.{0} k)) = 1 := Module.finrank_self k
    rw [h1, Nat.cast_one]
  · intro g _ hg
    have h := (GradedObject.Monoidal.isInitialTensorUnitApply (I := Additive G)
      (C := ModuleCat.{0} k) g hg).isZero
    have : Subsingleton ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) g) := ModuleCat.isZero_iff_subsingleton.1 h
    change ((Module.finrank k ((GradedObject.Monoidal.tensorUnit :
      GradedObject (Additive G) (ModuleCat.{0} k)) g)) : R) * _ = 0
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq G] hω in
/-- The weighted dimension is additive on short exact sequences.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDim_shortExact {S : ShortComplex (TwistedMonoidGradedVect.finiteDimensional k
    ω).FullSubcategory}
    (hS : S.ShortExact) : weightedDim c S.X₂ = weightedDim c S.X₁ + weightedDim c S.X₃ := by
  simp only [weightedDim, ← Finset.sum_add_distrib, finrank_fd_shortExact hS, Nat.cast_add,
    add_mul]

variable (k ω) in
/-- The weighted dimension as a ring map `K₀(Vec_G^ω) → R`, `[X] ↦ Σ_g dim X_g · c(g)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def weightedDimK0 : GrothendieckRing (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory
    →+* R :=
  RingQuot.lift ⟨(MonoidAlgebra.lift ℤ R (Skeleton
      (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory)
    { toFun := _root_.Quotient.lift (fun X : (TwistedMonoidGradedVect.finiteDimensional k
        ω).FullSubcategory => weightedDim c X)
        fun _ _ ⟨e⟩ => weightedDim_iso c e
      map_one' := by
        rw [Skeleton.one_eq]
        exact weightedDim_tensorUnit c
      map_mul' := fun x y => by
        induction x using _root_.Quotient.inductionOn
        induction y using _root_.Quotient.inductionOn
        rename_i X Y
        rw [← Skeleton.toSkeleton_tensorObj]
        exact weightedDim_tensor c X Y }).toRingHom, by
    rintro _ _ ⟨S, hS, rfl, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, MonoidAlgebra.lift_of]
    exact weightedDim_shortExact c hS⟩

/-- `weightedDimK0 [X] = Σ_g dim X_g · c(g)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDimK0_cls (X : (TwistedMonoidGradedVect.finiteDimensional k ω).FullSubcategory) :
    weightedDimK0 k ω c (GrothendieckRing.cls X) = weightedDim c X := by
  simp only [weightedDimK0, GrothendieckRing.cls, RingQuot.lift_mkRingHom_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of]
  rfl

omit hω in
/-- The weighted dimension of `δ_a` is `c(a)`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem weightedDim_deltaFD (a : Additive G) :
    weightedDim c (deltaFD k ω a) = c (Multiplicative.ofAdd a) := by
  rw [weightedDim, Finset.sum_eq_single a]
  · rw [finrank_deltaFD, if_pos rfl, Nat.cast_one, one_mul]
  · intro g _ hg
    rw [finrank_deltaFD, if_neg hg, Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Weighted

/-- The group `ℤ/3`, written multiplicatively.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of fusion categories, item 1,
p. 3.

Catalogue: qt-def-grothendieck-equivalence. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- A faithful character of `ℤ/3` with values in `ZMod 7`: `a ↦ 2^a` (`2` has order `3` mod `7`).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
def chi3 : Multiplicative (Additive Z3) →* ZMod 7 where
  toFun x := (2 : ZMod 7) ^ (Multiplicative.toAdd (Additive.toMul (Multiplicative.toAdd x))).val
  map_one' := rfl
  map_mul' := by decide

/-- The character `chi3` separates the elements of `ℤ/3`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem chi3_injective :
    Function.Injective (fun a : Additive Z3 => chi3 (Multiplicative.ofAdd a)) := by
  decide

/-- The near miss, in the same family: `Vec_{ℤ/3} ⊗ ℚ` and `Vec_{ℤ/2}^ω ⊗ ℚ` (`ω` the sign
cocycle) are not Grothendieck equivalent. A based isomorphism would send the three simple classes
of the first injectively to the two of the second: the classes `[δ_a]`, `a ∈ ℤ/3`, are distinct in
`K₀`, as the weighted dimension by a faithful character of `ℤ/3` shows.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.
Catalogue: qt-def-grothendieck-equivalence. -/
theorem not_isGrothendieckEquivalent_vecZ3_vecZ2_sign :
    ¬ IsGrothendieckEquivalent (TwistedMonoidGradedVect.finiteDimensional ℚ
        (1 : Z3 × Z3 × Z3 → ℚˣ)).FullSubcategory
      (TwistedMonoidGradedVect.finiteDimensional ℚ signCocycle).FullSubcategory := by
  rintro ⟨e, he, -⟩
  choose f hf using he
  have hinj : Function.Injective f := by
    intro i i' h
    have h1 : GrothendieckRing.cls i.1.out = GrothendieckRing.cls i'.1.out :=
      e.injective ((hf i).trans ((congrArg (fun j => GrothendieckRing.cls j.1.out) h).trans
        (hf i').symm))
    obtain ⟨a, rfl⟩ := (simpleClassOfDegree_bijective ℚ (1 : Z3 × Z3 × Z3 → ℚˣ)).2 i
    obtain ⟨a', rfl⟩ := (simpleClassOfDegree_bijective ℚ (1 : Z3 × Z3 × Z3 → ℚˣ)).2 i'
    have h2 := congrArg (weightedDimK0 ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) chi3) h1
    have e1 : (simpleClassOfDegree ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a).1.out ≅
        deltaFD ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a :=
      Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid _)
        (deltaFD ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a))
    have e2 : (simpleClassOfDegree ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a').1.out ≅
        deltaFD ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a' :=
      Nonempty.some (_root_.Quotient.mk_out (s := isIsomorphicSetoid _)
        (deltaFD ℚ (1 : Z3 × Z3 × Z3 → ℚˣ) a'))
    rw [weightedDimK0_cls, weightedDimK0_cls, weightedDim_iso chi3 e1, weightedDim_iso chi3 e2,
      weightedDim_deltaFD, weightedDim_deltaFD] at h2
    rw [chi3_injective h2]
  have hfin : Finite (SimpleClass (TwistedMonoidGradedVect.finiteDimensional ℚ
      signCocycle).FullSubcategory) :=
    Finite.of_surjective _ (simpleClassOfDegree_bijective ℚ signCocycle).2
  have hle := Nat.card_le_card_of_injective f hinj
  rw [← SimpleClass.rank, ← SimpleClass.rank, rank_fd, rank_fd] at hle
  exact absurd hle (by decide)

/-- Both categories of the closed pair have simple objects: the two based clauses of
`isGrothendieckEquivalent_vecZ2_sign` range over non-empty sets.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.3, unnumbered, p. 13.

Catalogue: qt-def-grothendieck-equivalence. -/
theorem nonempty_simpleClass_vecZ2 :
    Nonempty (SimpleClass (TwistedMonoidGradedVect.finiteDimensional ℚ signCocycle).FullSubcategory)
        ∧
      Nonempty (SimpleClass (TwistedMonoidGradedVect.finiteDimensional ℚ
          (1 : Z2 × Z2 × Z2 → ℚˣ)).FullSubcategory) :=
  ⟨nonempty_simpleClass ℚ _, nonempty_simpleClass ℚ _⟩

end CategoryTheory.GrothendieckEquivalenceCocycleTwist
