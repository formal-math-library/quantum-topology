import Canon.AlgebraicGeometry.Variety.Specm
import Canon.Lemmas.RingTheory.InseparableGeometricallyReduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Tests for `Specm` and affine varieties

The sections over `D f` and the stalks, the affine line, the empty variety, and three ringed
spaces that are no affine varieties: the prime spectrum of `k[X]`, and two points with residue
rings that are not geometrically reduced or not reduced.
-/

namespace AlgebraicGeometry.SpecmSanity

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

open MaximalSpectrum

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
  [Algebra.IsAffineAlgebra k A]

/-- The trace `D f` of a basic open set on the maximal spectrum. -/
def D (f : A) : Opens (MaximalSpectrum A) where
  carrier := {m | f ∉ m.asIdeal}
  is_open' := (PrimeSpectrum.isOpen_basicOpen (a := f)).preimage toPrimeSpectrum_continuous

/-- The sets `D f` are a basis of the topology of `Specm A`. -/
theorem isTopologicalBasis_D :
    IsTopologicalBasis (Set.range fun f : A => ({m | f ∉ m.asIdeal} : Set (Specm k A))) := by
  have h := PrimeSpectrum.isTopologicalBasis_basic_opens.induced
    (MaximalSpectrum.toPrimeSpectrum (R := A))
  rw [← Set.range_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
/-- The sections of `Specm A` over `D f` are the `k`-algebra `A_f`. -/
theorem nonempty_sections_D_algEquiv (f : A) :
    Nonempty (Localization.Away f ≃ₐ[k] (Specm k A).presheaf.obj (op (D A f))) := by
  have := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hD : extendOpen (D A f) = PrimeSpectrum.basicOpen f := extendOpen_eq fun _ => Iff.rfl
  let F := (Spec.structureSheaf A).presheaf
  let i : (extendOpenFunctor A).obj (D A f) ≅ PrimeSpectrum.basicOpen f := eqToIso hD
  let e₁ := (F.mapIso i.op).commRingCatIsoToRingEquiv
  let e₀ : Localization.Away f ≃ₐ[A] (Spec.structureSheaf A).obj.obj
      (op <| PrimeSpectrum.basicOpen f) :=
    IsLocalization.algEquiv (Submonoid.powers f) _ _
  refine ⟨AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv.trans e₁) fun c => ?_⟩
  show e₁ (e₀ (algebraMap k (Localization.Away f) c)) = _
  rw [IsScalarTower.algebraMap_apply k A (Localization.Away f), e₀.commutes]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The global sections of `Specm A` are `A`, as a `k`-algebra. -/
theorem nonempty_globalSections_algEquiv :
    Nonempty (A ≃ₐ[k] (Specm k A).presheaf.obj (op ⊤)) := by
  have := isJacobsonRing_of_finiteType (A := k) (B := A)
  have hD : extendOpen (⊤ : Opens (MaximalSpectrum A)) = PrimeSpectrum.basicOpen 1 := by
    rw [extendOpen_top, PrimeSpectrum.basicOpen_one]
  let F := (Spec.structureSheaf A).presheaf
  let i : (extendOpenFunctor A).obj ⊤ ≅ PrimeSpectrum.basicOpen 1 := eqToIso hD
  let e₁ := (F.mapIso i.op).commRingCatIsoToRingEquiv
  let e₀ : A ≃ₐ[A] (Spec.structureSheaf A).obj.obj (op <| PrimeSpectrum.basicOpen (1 : A)) :=
    IsLocalization.atUnits A (Submonoid.powers (1 : A)) (by simp)
  refine ⟨AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv.trans e₁) fun c => ?_⟩
  show e₁ (e₀ (algebraMap A A (algebraMap k A c))) = _
  rw [e₀.commutes]
  rfl

/-- The global sections of an affine variety form an affine algebra over `k`. -/
theorem exists_isAffineAlgebra_globalSections {X : SheafedSpace (CommAlgCat.{u} k)}
    (h : IsAffineVarietyOver X) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.IsAffineAlgebra k B),
      Nonempty (B ≃ₐ[k] X.presheaf.obj (op ⊤)) := by
  obtain ⟨B, _, _, _, ⟨i⟩⟩ := h
  obtain ⟨e⟩ := nonempty_globalSections_algEquiv k B
  have : IsIso (i.hom.hom.c) := PresheafedSpace.c_isIso_of_iso
    ((SheafedSpace.forgetToPresheafedSpace.mapIso i).hom)
  let j := asIso (i.hom.hom.c.app (op ⊤))
  exact ⟨B, inferInstance, inferInstance, inferInstance, ⟨e.trans (CommAlgCat.algEquivOfIso j)⟩⟩

/-- `Specm A` is an affine variety. -/
theorem isAffineVarietyOver_specm : IsAffineVarietyOver (Specm k A) :=
  ⟨A, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- The points of an affine variety are closed. -/
theorem t1Space_of_isAffineVarietyOver {X : SheafedSpace (CommAlgCat.{u} k)}
    (h : IsAffineVarietyOver X) : T1Space X := by
  obtain ⟨B, _, _, _, ⟨i⟩⟩ := h
  have : T1Space ((SheafedSpace.forget (CommAlgCat k)).obj (Specm k B)) :=
    inferInstanceAs (T1Space (MaximalSpectrum B))
  exact (TopCat.homeoOfIso ((SheafedSpace.forget _).mapIso i)).symm.t1Space

/-- `k[X]` is an affine algebra. -/
theorem isAffineAlgebra_polynomial : Algebra.IsAffineAlgebra k (Polynomial k) :=
  have : Algebra.IsGeometricallyReduced k (Polynomial k) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (polyEquivTensor k (AlgebraicClosure k)).symm.toAlgHom
      (AlgEquiv.injective _)
  { }

/-- Example: the affine line. It is an affine variety and `X - c` cuts out a point for each `c`. -/
theorem exists_affineLine :
    ∃ (_ : Algebra.IsAffineAlgebra k (Polynomial k)),
      IsAffineVarietyOver (Specm k (Polynomial k)) ∧
      ∃ p : k → Specm k (Polynomial k), Function.Injective p := by
  have := isAffineAlgebra_polynomial k
  refine ⟨inferInstance, isAffineVarietyOver_specm k _,
    fun c => ⟨RingHom.ker (Polynomial.evalRingHom c),
      RingHom.ker_isMaximal_of_surjective _ fun y => ⟨Polynomial.C y, by simp⟩⟩, fun a b hab => ?_⟩
  have h : (Polynomial.X - Polynomial.C a) ∈ RingHom.ker (Polynomial.evalRingHom a) := by simp
  have hab' : RingHom.ker (Polynomial.evalRingHom a) = RingHom.ker (Polynomial.evalRingHom b) :=
    congrArg MaximalSpectrum.asIdeal hab
  rw [hab'] at h
  simpa [sub_eq_zero, eq_comm] using h

/-- Example: the empty space, the variety of the zero algebra. -/
theorem exists_empty : ∃ X : SheafedSpace (CommAlgCat.{u} k),
    IsAffineVarietyOver X ∧ IsEmpty X := by
  have : Subsingleton (TensorProduct k (AlgebraicClosure k) PUnit.{u + 1}) :=
    subsingleton_of_forall_eq 0 fun x => by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
  have : Algebra.IsGeometricallyReduced k PUnit.{u + 1} := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact ⟨fun x _ => Subsingleton.elim x 0⟩
  have : Algebra.IsAffineAlgebra k PUnit.{u + 1} := { }
  exact ⟨_, isAffineVarietyOver_specm k PUnit.{u + 1},
    ⟨fun m => (m : MaximalSpectrum PUnit.{u + 1}).isMaximal.ne_top (Subsingleton.elim _ _)⟩⟩

/-- The prime spectrum of `k[X]`, whatever its sheaf, is no affine variety: its generic point is
not closed. -/
theorem not_isAffineVarietyOver_primeSpectrum (X : SheafedSpace (CommAlgCat.{u} k))
    (e : X ≃ₜ PrimeSpectrum (Polynomial k)) : ¬ IsAffineVarietyOver X := by
  intro h
  have hT := t1Space_of_isAffineVarietyOver k h
  have := e.t1Space
  have hc : IsClosed ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum (Polynomial k))) :=
    T1Space.t1 _
  exact Polynomial.not_isField k (Ring.isField_iff_maximal_bot.2
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hc))

/-- Over the imperfect field `𝔽₂(t)` a point whose ring of functions is `𝔽₂(t)`, with the scalars
acting through the Frobenius, is no affine variety: `𝔽₂(t)` is inseparable over its squares. -/
theorem not_isAffineVarietyOver_frobenius [CharP (RatFunc (ZMod 2)) 2]
    (X : SheafedSpace (CommAlgCat.{0} (RatFunc (ZMod 2))))
    (j : X.presheaf.obj (op ⊤) ≃+* RatFunc (ZMod 2))
    (hj : ∀ c, j (algebraMap (RatFunc (ZMod 2)) _ c) = c ^ 2) : ¬ IsAffineVarietyOver X := by
  intro h
  let K := RatFunc (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨B, _, _, _, ⟨e⟩⟩ := exists_isAffineAlgebra_globalSections K h
  have hsq (c : K) : algebraMap K B c = (e.symm (j.symm c)) ^ 2 := by
    apply e.injective
    apply j.injective
    simpa using hj c
  let g := AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : K))
    (Algebra.ofId K B) (e.symm (j.symm RatFunc.X)) (by simp [hsq])
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (RatFunc.X : K))) :=
    ⟨RatFunc.irreducible_X_sq_sub_C_X _⟩
  have : Nontrivial B := (e.toEquiv.trans j.toEquiv).nontrivial
  exact AdjoinRoot.not_isGeometricallyReduced_X_pow_sub_C 2 (RatFunc.X : K)
    (Algebra.IsGeometricallyReduced.of_injective g g.toRingHom.injective)

/-- Such a point exists: there is a one-point ringed space over `𝔽₂(t)` that is no affine
variety, although its ring of functions is a field of finite dimension over the scalars. -/
theorem exists_point_not_isAffineVarietyOver :
    ∃ X : SheafedSpace (CommAlgCat.{0} (RatFunc (ZMod 2))),
      Nonempty (X ≃ₜ MaximalSpectrum (RatFunc (ZMod 2))) ∧ ¬ IsAffineVarietyOver X := by
  let K := RatFunc (ZMod 2)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have : Algebra.IsGeometricallyReduced K K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).toAlgHom
      (AlgEquiv.injective _)
  have : Algebra.IsAffineAlgebra K K := { }
  have := isJacobsonRing_of_finiteType (A := K) (B := K)
  let R := (commAlgCatEquivUnder (CommRingCat.of K)).functor ⋙
    Under.map (CommRingCat.ofHom (frobenius K 2)) ⋙ (commAlgCatEquivUnder _).inverse
  let X : SheafedSpace (CommAlgCat.{0} K) :=
    { carrier := (Specm K K).carrier
      presheaf := (Specm K K).presheaf ⋙ R
      IsSheaf := isSheaf_of_isSheaf_comp_forget K _ (MaximalSpectrum.isSheaf_structurePresheaf K) }
  obtain ⟨e⟩ := nonempty_globalSections_algEquiv K K
  refine ⟨X, ⟨Homeomorph.refl _⟩, not_isAffineVarietyOver_frobenius X e.symm.toRingEquiv fun c => ?_⟩
  change e.symm (algebraMap K _ (frobenius K 2 c)) = c ^ 2
  rw [e.symm.commutes]
  rfl

end

end AlgebraicGeometry.SpecmSanity
