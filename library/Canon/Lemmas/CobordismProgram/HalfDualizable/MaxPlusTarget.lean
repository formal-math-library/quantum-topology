import Canon.Lemmas.CobordismProgram.HalfDualizable.Duals
import Canon.Lemmas.CobordismProgram.HalfDualizable.OrderedHoCat
import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The max-plus target

The symmetric monoidal 2-category of max-plus bimodules over powers of the three-point space, in
terms of which the three-point space has a dual and every morphism to the unit a right adjoint in
the order.  The file does not use the definition of half dualizable objects, so that it applies
to variants of it.

## Main definitions and results

* `CobordismProgram.HalfDualizableTarget.maxPlusGamma`: the target.
* `CobordismProgram.HalfDualizableTarget.threePoints`: the object.
* `CobordismProgram.HalfDualizableTarget.exists_adjoint`: right adjoints in the order.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.HalfDualizableTarget

/-- The max-plus bimodules over powers of the three-point space, as a `Γ`-object. -/
def maxPlusGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 := colouringGamma ⋙ orderedNerve

/-- The target is symmetric monoidal. -/
theorem isSymmetricMonoidal_maxPlusGamma : IsSymmetricMonoidal maxPlusGamma :=
  isSymmetricMonoidal_orderedNerve colouringGamma fun m b =>
    isEquivalence_pi_chainMap _ (Colouring.isEquivalence_segalFunctor m)
      (fun _ _ f g h => (Colouring.le_iff_forall_segal_le f g).2 h) b

/-- The homotopy categories are read by the tuples of finite sets. -/
def maxPlusReading : Reading (maxPlusGamma ⋙ truncation 1 1) where
  obj m := orderedHoFunctor (Colouring.ordered m)
  comp_map f := orderedHoFunctor_comp_map (colouringGamma.map f)

instance : (maxPlusReading.obj 1).Full :=
  (fun C => (inferInstance : (orderedHoFunctor C).Full)) (Colouring.ordered 1)

instance : (maxPlusReading.obj 1).Faithful :=
  (fun C => (inferInstance : (orderedHoFunctor C).Faithful)) (Colouring.ordered 1)

/-- Relabelling the index of objects there and back changes nothing. -/
theorem relabel_objects (X : NUpleSimplicialSpace.{0} 2) (z : ((truncation 1 1).obj X).Obj) :
    (X.map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌)
      ((X.map (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
        zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))).app (op ⦋0⦌) z) = z := by
  have e : toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1)) ≫
      (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
        zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)) = 𝟙 _ :=
    funext <| Fin.forall_fin_two.2
      ⟨Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _,
        Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _⟩
  exact congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) z)
    ((X.map_comp (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
        zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))
      (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).symm.trans
      ((congrArg (fun t => X.map t) (congrArg Quiver.Hom.op e)).trans (X.map_id _)))

/-- The three-point space, the point of its singleton under the relabelling of the index of
objects. -/
def threePoints : (maxPlusGamma.obj (1 : ℕ)).Obj :=
  ((maxPlusGamma.obj (1 : ℕ)).map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))).app (op ⦋0⦌)
    (maxPlusReading.ofSet {0}).as

/-- In the homotopy category of the truncation the three-point space is the singleton. -/
theorem mk_threePoints :
    hoCat.mk (((maxPlusGamma.obj (1 : ℕ)).map
      (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) threePoints) =
      maxPlusReading.ofSet {0} :=
  congrArg hoCat.mk (relabel_objects (maxPlusGamma.obj (1 : ℕ)) (maxPlusReading.ofSet {0}).as)

/-- The inequalities of an adjunction are kept by a change of the objects. -/
theorem adjoint_conj {C : OrderedCat} {c d c' d' : C} (i : c ≅ c') (j : d ≅ d') {l : c' ⟶ d'}
    {r : d' ⟶ c'} (h₁ : 𝟙 c' ≤ l ≫ r) (h₂ : r ≫ l ≤ 𝟙 d') :
    𝟙 c ≤ (i.hom ≫ l ≫ j.inv) ≫ (j.hom ≫ r ≫ i.inv) ∧
      (j.hom ≫ r ≫ i.inv) ≫ (i.hom ≫ l ≫ j.inv) ≤ 𝟙 d := by
  have k₁ := C.comp_le (le_refl i.hom) (C.comp_le h₁ (le_refl i.inv))
  have k₂ := C.comp_le (le_refl j.hom) (C.comp_le h₂ (le_refl j.inv))
  rw [Category.id_comp, Iso.hom_inv_id] at k₁ k₂
  constructor
  · simpa using k₁
  · simpa using k₂

/-- The inequalities of an adjunction, brought back along a change of the objects. -/
theorem adjoint_conj' {C : OrderedCat} {c d c' d' : C} (i : c ≅ c') (j : d ≅ d') {l : c' ⟶ d'}
    {k : d ⟶ c} (h₁ : 𝟙 c ≤ (i.hom ≫ l ≫ j.inv) ≫ k) (h₂ : k ≫ i.hom ≫ l ≫ j.inv ≤ 𝟙 d) :
    𝟙 c' ≤ l ≫ (j.inv ≫ k ≫ i.hom) ∧ (j.inv ≫ k ≫ i.hom) ≫ l ≤ 𝟙 d' := by
  have h := adjoint_conj i.symm j.symm h₁ h₂
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at h ⊢
  exact h

/-- The category of single finite sets, with its order. -/
def setCat : OrderedCat := Colouring.ordered 1

/-- A finite set as an object of that category. -/
abbrev setObj (S : Finset ℕ) : setCat := Colouring.single S

/-- The category in the homotopy category. -/
abbrev setHoFunctor : setCat ⥤ hoCat ((maxPlusGamma ⋙ truncation 1 1).obj (1 : ℕ)) :=
  orderedHoFunctor setCat

/-- A morphism to an object read by the empty set has a right adjoint in the order. -/
theorem exists_adjoint {P Q : hoCat ((maxPlusGamma ⋙ truncation 1 1).obj (1 : ℕ))} (f : P ⟶ Q)
    {S : Finset ℕ} (a : maxPlusReading.ofSet S ≅ P) (b : maxPlusReading.ofSet ∅ ≅ Q) :
    ∃ (A B : setCat) (hP : setHoFunctor.obj A = P)
      (hQ : setHoFunctor.obj B = Q) (l : A ⟶ B) (r : B ⟶ A),
      f = eqToHom hP.symm ≫ setHoFunctor.map l ≫ eqToHom hQ ∧
        𝟙 A ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 B := by
  obtain ⟨c', rfl⟩ := (orderedHoFunctor_obj_bijective setCat).2 P
  obtain ⟨d', rfl⟩ := (orderedHoFunctor_obj_bijective setCat).2 Q
  let F := setHoFunctor
  have : F.Full := inferInstanceAs (maxPlusReading.obj 1).Full
  have : F.Faithful := inferInstanceAs (maxPlusReading.obj 1).Faithful
  obtain ⟨l, rfl⟩ := F.map_surjective f
  let i : setObj S ≅ c' := F.preimageIso a
  let j : setObj ∅ ≅ d' := F.preimageIso b
  obtain ⟨k, hu, hc⟩ := exists_kernel_adjoint (i.hom ≫ l ≫ j.inv)
  exact ⟨c', d', rfl, rfl, l, j.inv ≫ k ≫ i.hom, by simp [F]; rfl,
    adjoint_conj' (C := setCat) i j (Colouring.Hom.le_def.2 hu)
      (Colouring.Hom.le_def.2 hc)⟩

/-- The three-point space has a dual, and the evaluation a right adjoint in the order. -/
theorem exists_exactPairing_adjoint :
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne isSymmetricMonoidal_maxPlusGamma)).1
    letI := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne isSymmetricMonoidal_maxPlusGamma)).2
    let x' : hoCat ((maxPlusGamma ⋙ truncation 1 1).obj (1 : ℕ)) :=
      hoCat.mk (((maxPlusGamma.obj (1 : ℕ)).map
        (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) threePoints)
    ∃ (y : hoCat ((maxPlusGamma ⋙ truncation 1 1).obj (1 : ℕ))) (_ : ExactPairing x' y)
      (A B : setCat) (hP : setHoFunctor.obj A = x' ⊗ y)
      (hQ : setHoFunctor.obj B = 𝟙_ _) (l : A ⟶ B) (r : B ⟶ A),
      (β_ x' y).hom ≫ ε_ x' y =
          eqToHom hP.symm ≫ setHoFunctor.map l ≫ eqToHom hQ ∧
        𝟙 A ≤ l ≫ r ∧ r ≫ l ≤ 𝟙 B := by
  let hA := isSymmetricMonoidal_truncationOne isSymmetricMonoidal_maxPlusGamma
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hA
  intro x'
  have hx : x' = maxPlusReading.ofSet {0} := mk_threePoints
  obtain ⟨q⟩ := maxPlusReading.nonempty_exactPairing_ofSet h
  refine ⟨_, hx.symm ▸ q, ?_⟩
  exact exists_adjoint _ ((maxPlusReading.unionIso h
    (Finset.disjoint_singleton.2 (by decide : (0 : ℕ) ≠ 1))).symm ≪≫
      whiskerRightIso (eqToIso hx.symm) _) (maxPlusReading.emptyIso h).symm

section Bijective

variable {D : Type*} [Category D] [MonoidalCategory D] {x y : D}

/-- Endomorphisms of the first factor before an evaluation are all morphisms out of the tensor
product. -/
theorem bijective_whiskerRight_comp_evaluation (q : ExactPairing y x) :
    Function.Bijective fun v : x ⟶ x => v ▷ y ≫ q.evaluation' := by
  have e : (fun v : x ⟶ x => v ▷ y ≫ q.evaluation') =
      (tensorRightHomEquiv x y x (𝟙_ D)).symm ∘ fun v => v ≫ (λ_ x).inv := by
    funext v
    simp [tensorRightHomEquiv, ExactPairing.evaluation, ← unitors_equal]
  rw [e]
  exact (Equiv.bijective _).comp (Iso.homToEquiv (λ_ x).symm).bijective

/-- Endomorphisms of the first factor after a coevaluation followed by an automorphism are all
morphisms into the tensor product. -/
theorem bijective_coevaluation_comp (q : ExactPairing x y) (S : x ≅ x) :
    Function.Bijective fun v : x ⟶ x => (q.coevaluation' ≫ S.hom ▷ y) ≫ v ▷ y := by
  have e : (fun v : x ⟶ x => (q.coevaluation' ≫ S.hom ▷ y) ≫ v ▷ y) =
      tensorRightHomEquiv (𝟙_ D) x y x ∘ fun v => (λ_ x).hom ≫ S.hom ≫ v := by
    funext v
    simp [tensorRightHomEquiv, ExactPairing.coevaluation, unitors_equal]
  rw [e]
  exact (Equiv.bijective _).comp ((Iso.homFromEquiv (λ_ x).symm).bijective.comp
    (Iso.homFromEquiv S.symm).bijective)

/-- A change of the second factor keeps both bijections. -/
theorem bijective_whiskerRight_congr {y' : D} (i : y ≅ y') {e : x ⊗ y ⟶ 𝟙_ D}
    {g : 𝟙_ D ⟶ x ⊗ y} (he : Function.Bijective fun v : x ⟶ x => v ▷ y ≫ e)
    (hg : Function.Bijective fun v : x ⟶ x => g ≫ v ▷ y) :
    (Function.Bijective fun v : x ⟶ x => v ▷ y' ≫ x ◁ i.inv ≫ e) ∧
      Function.Bijective fun v : x ⟶ x => (g ≫ x ◁ i.hom) ≫ v ▷ y' := by
  constructor
  · have : (fun v : x ⟶ x => v ▷ y' ≫ x ◁ i.inv ≫ e) =
        (fun t => x ◁ i.inv ≫ t) ∘ fun v => v ▷ y ≫ e := by
      funext v
      simp [whisker_exchange_assoc]
    rw [this]
    exact ((whiskerLeftIso x i).homFromEquiv).bijective.comp he
  · have : (fun v : x ⟶ x => (g ≫ x ◁ i.hom) ≫ v ▷ y') =
        (fun t => t ≫ x ◁ i.hom) ∘ fun v => g ≫ v ▷ y := by
      funext v
      simp [whisker_exchange]
    rw [this]
    exact ((whiskerLeftIso x i).homToEquiv).bijective.comp hg

end Bijective

end CobordismProgram.HalfDualizableTarget
