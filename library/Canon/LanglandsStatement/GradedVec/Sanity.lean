import Canon.LanglandsStatement.GradedVec
import Canon.Lemmas.LanglandsSatake.GradedRepresentations
import Canon.Lemmas.LanglandsStatement.Torus.KoszulSymmetry
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Data.Finite.Sigma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for finite-dimensional graded vector spaces

Degrees add in a tensor product, the unit is the character of degree zero, every space is a finite
direct sum of characters, and the symmetry exchanges factors without a sign.  With it, the category
is that of the finite-dimensional representations of a diagonalisable group.
-/

section

universe u

open CategoryTheory MonoidalCategory Limits TensorProduct

namespace LanglandsStatement.GradedVecTests

/-! ### Tests -/

variable {k : Type u} [Field k] {Λ : Type u} [DecidableEq Λ]

/-- The part of degree `l` of the character `l` is the ground field. -/
theorem nonempty_character_self [AddMonoid Λ] (l : Λ) :
    Nonempty ((FinGradedVec.character (k := k) l).obj l ≅ 𝟙_ (ModuleCat.{u} k)) :=
  ⟨GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))⟩

/-- The other parts of a character are zero. -/
theorem isZero_character [AddMonoid Λ] {l z : Λ} (h : z ≠ l) :
    IsZero ((FinGradedVec.character (k := k) l).obj z) :=
  (GradedObject.isInitialSingleObjApply l (𝟙_ (ModuleCat.{u} k)) z h).isZero

/-- The underlying space of a character is the ground field. -/
theorem nonempty_forgetGrading_character [AddMonoid Λ] (l : Λ) :
    Nonempty ((FinGradedVec.forgetGrading (k := k) (Λ := Λ)).obj (FinGradedVec.character l) ≅
      𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨e⟩ := nonempty_character_self (k := k) l
  let F : Λ → ModuleCat.{u} k := (FinGradedVec.character (k := k) l).obj
  change Nonempty (∐ F ≅ 𝟙_ (ModuleCat.{u} k))
  refine ⟨{ hom := Sigma.desc fun z => if h : z = l then eqToHom (congrArg F h) ≫ e.hom else 0
            inv := e.inv ≫ Sigma.ι F l
            hom_inv_id := Sigma.hom_ext _ _ fun z => ?_
            inv_hom_id := ?_ }⟩
  · by_cases h : z = l
    · subst h
      simp [F]
    · exact (isZero_character h).eq_of_src _ _
  · simp [F]

/-- The tensor product of two characters is concentrated in the sum of their degrees. -/
theorem isZero_tensor_character [AddMonoid Λ] {l m z : Λ} (h : z ≠ l + m) :
    IsZero ((FinGradedVec.character (k := k) l ⊗ FinGradedVec.character m).obj z) := by
  refine (IsZero.iff_id_eq_zero _).2 (GradedObject.Monoidal.tensorObj_ext _ _ fun a b hab => ?_)
  have : a ≠ l ∨ b ≠ m := by
    by_contra h'
    rw [not_or, not_not, not_not] at h'
    exact h (by rw [← hab, h'.1, h'.2])
  refine IsZero.eq_of_src ?_ _ _
  rcases this with ha | hb
  · exact Functor.map_isZero (tensorRight _) (isZero_character ha)
  · exact Functor.map_isZero (tensorLeft _) (isZero_character hb)

/-- Characters of different degrees have no non-zero maps between them. -/
theorem hom_character_eq_zero [AddMonoid Λ] {l m : Λ} (h : l ≠ m)
    (f : FinGradedVec.character (k := k) l ⟶ FinGradedVec.character m) (z : Λ) : f.hom z = 0 := by
  by_cases hz : z = l
  · subst hz
    exact (isZero_character h).eq_of_tgt _ _
  · exact (isZero_character hz).eq_of_src _ _

/-- Characters of different degrees are not isomorphic. -/
theorem isEmpty_character_iso [AddMonoid Λ] {l m : Λ} (h : l ≠ m) :
    IsEmpty (FinGradedVec.character (k := k) l ≅ FinGradedVec.character m) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := nonempty_character_self (k := k) l
  let i : (FinGradedVec.character (k := k) l).obj l ≅ (FinGradedVec.character m).obj l :=
    (ObjectProperty.ι _ ⋙ GradedObject.eval l).mapIso e
  have h0 : IsZero (𝟙_ (ModuleCat.{u} k)) := (isZero_character h).of_iso (e'.symm ≪≫ i)
  exact one_ne_zero (α := k) ((ModuleCat.subsingleton_of_isZero h0).elim _ _)

/-- Different degrees give different characters. -/
theorem injective_character [AddMonoid Λ] :
    Function.Injective (FinGradedVec.character (k := k) (Λ := Λ)) := fun _ _ h =>
  by_contra fun hlm => (isEmpty_character_iso hlm).false (eqToIso h)

/-- The unit is the character `0`. -/
theorem nonempty_unit_iso_character [AddMonoid Λ] :
    Nonempty (𝟙_ (FinGradedVec k Λ) ≅ FinGradedVec.character (0 : Λ)) :=
  ⟨Iso.refl _⟩

/-- Degrees add: the product of the characters `l` and `m` is the character `l + m`. -/
theorem nonempty_tensor_character [AddMonoid Λ] (l m : Λ) :
    Nonempty (FinGradedVec.character (k := k) l ⊗ FinGradedVec.character m ≅
      FinGradedVec.character (l + m)) := by
  obtain ⟨e₁⟩ := nonempty_character_self (k := k) l
  obtain ⟨e₂⟩ := nonempty_character_self (k := k) m
  obtain ⟨e₃⟩ := nonempty_character_self (k := k) (l + m)
  let A := (FinGradedVec.character (k := k) l).obj
  let B := (FinGradedVec.character (k := k) m).obj
  let i : A l ⊗ B m ⟶ (GradedObject.Monoidal.tensorObj A B) (l + m) :=
    GradedObject.Monoidal.ιTensorObj A B l m (l + m) rfl
  let r : (GradedObject.Monoidal.tensorObj A B) (l + m) ⟶ A l ⊗ B m :=
    GradedObject.Monoidal.tensorObjDesc (A := A l ⊗ B m) fun a b _ =>
      if h : a = l ∧ b = m then eqToHom (by rw [h.1, h.2]) else 0
  have h1 : i ≫ r = 𝟙 _ := by simp [i, r]
  have h2 : r ≫ i = 𝟙 _ := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun a b hab => ?_
    by_cases h : a = l ∧ b = m
    · obtain ⟨rfl, rfl⟩ := h
      simp [i, r]
    · refine IsZero.eq_of_src ?_ _ _
      rcases not_and_or.1 h with ha | hb
      · exact Functor.map_isZero (tensorRight _) (isZero_character ha)
      · exact Functor.map_isZero (tensorLeft _) (isZero_character hb)
  let e : (GradedObject.Monoidal.tensorObj A B) (l + m) ≅ (FinGradedVec.character (k := k)
      (l + m)).obj (l + m) :=
    { hom := r, inv := i, hom_inv_id := h2, inv_hom_id := h1 } ≪≫ tensorIso e₁ e₂ ≪≫ λ_ _ ≪≫
      e₃.symm
  refine ⟨ObjectProperty.isoMk _ (GradedObject.isoMk _ _ fun z => ?_)⟩
  by_cases h : z = l + m
  · exact eqToIso (congrArg _ h) ≪≫ e ≪≫ eqToIso (congrArg _ h.symm)
  · exact (isZero_tensor_character h).iso (isZero_character h)

/-- Forgetting the grading of a product of two characters leaves the ground field. -/
theorem nonempty_forgetGrading_tensor [AddMonoid Λ] (l m : Λ) :
    Nonempty ((FinGradedVec.forgetGrading (k := k) (Λ := Λ)).obj
      (FinGradedVec.character l ⊗ FinGradedVec.character m) ≅ 𝟙_ (ModuleCat.{u} k)) := by
  obtain ⟨e⟩ := nonempty_tensor_character (k := k) l m
  obtain ⟨e'⟩ := nonempty_forgetGrading_character (k := k) (l + m)
  exact ⟨FinGradedVec.forgetGrading.mapIso e ≪≫ e'⟩

/-- The part of degree `l` of a tensor product is the sum of the products of parts whose degrees
add up to `l`. -/
theorem nonempty_tensor_part [AddMonoid Λ] (A B : FinGradedVec k Λ) (l : Λ) :
    Nonempty ((A ⊗ B).obj l ≅
      ∐ fun p : {p : Λ × Λ // p.1 + p.2 = l} => A.obj p.1.1 ⊗ B.obj p.1.2) :=
  ⟨Iso.refl _⟩

/-- The unit of the ground field in the character `l`. -/
noncomputable def generator [AddMonoid Λ] (l : Λ) : (FinGradedVec.character (k := k) l).obj l :=
  (GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))).inv (1 : k)

/-- The map from the character `l` that sends the unit of the ground field to a given element. -/
noncomputable def ofElement [AddMonoid Λ] {A : FinGradedVec k Λ} {l : Λ} (a : A.obj l) :
    FinGradedVec.character l ⟶ A :=
  ObjectProperty.homMk fun z => if h : l = z then
    (GradedObject.singleObjApplyIsoOfEq l (𝟙_ (ModuleCat.{u} k)) z h.symm).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (A.obj z) (h ▸ a)) else 0

/-- There is a map from the character `l` with any given value in degree `l`. -/
theorem ofElement_generator [AddMonoid Λ] {A : FinGradedVec k Λ} {l : Λ} (a : A.obj l) :
    (ofElement a).hom l (generator l) = a := by
  let e := GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))
  have h : (ofElement a).hom l = e.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ a) :=
    dif_pos rfl
  have h1 : e.hom (e.inv (1 : k)) = (1 : k) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.inv_hom_id) (1 : k)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) _).trans
    ((congrArg (LinearMap.toSpanSingleton k _ a) h1).trans (one_smul k a))

/-- A map from the character `l` is determined by its value in degree `l`. -/
theorem character_hom_ext [AddMonoid Λ] {A : FinGradedVec k Λ} {l : Λ}
    {f g : FinGradedVec.character l ⟶ A}
    (h : f.hom l (generator l) = g.hom l (generator l)) : f = g := by
  refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun z => ?_)
  by_cases hz : z = l
  · subst hz
    exact (cancel_epi (GradedObject.singleObjApplyIso z (𝟙_ (ModuleCat.{u} k))).inv).1
      (ModuleCat.hom_ext (LinearMap.ext_ring h))
  · exact (isZero_character hz).eq_of_src _ _

/-- Every object is a finite direct sum of characters. -/
theorem exists_isColimit_character [AddMonoid Λ] (A : FinGradedVec k Λ) :
    ∃ (ι : Type u) (_ : Finite ι) (d : ι → Λ) (f : ∀ i, FinGradedVec.character (d i) ⟶ A),
      Nonempty (IsColimit (Cofan.mk A f)) := by
  let b (l : Λ) := Module.Free.chooseBasis k (A.obj l)
  have hb (i : Σ l, Module.Free.ChooseBasisIndex k (A.obj l)) : Nontrivial (A.obj i.1) :=
    ⟨b i.1 i.2, 0, (b i.1).ne_zero i.2⟩
  have : ∀ l, Module.Finite k (A.obj l) := A.property.1
  have : ∀ l, Finite (Module.Free.ChooseBasisIndex k (A.obj l)) := fun l =>
    Module.Finite.finite_basis (b l)
  have : Finite {l // Nontrivial (A.obj l)} := A.property.2
  have : Finite (Σ l, Module.Free.ChooseBasisIndex k (A.obj l)) :=
    .of_injective (β := Σ l : {l // Nontrivial (A.obj l)}, Module.Free.ChooseBasisIndex k (A.obj l))
      (fun i => ⟨⟨i.1, hb i⟩, i.2⟩) fun i j h => by
        obtain ⟨l, i⟩ := i
        obtain ⟨m, j⟩ := j
        simp only [Sigma.mk.injEq, Subtype.mk.injEq] at h
        exact Sigma.ext h.1 h.2
  refine ⟨_, this, Sigma.fst, fun i => ofElement (b i.1 i.2), ⟨Cofan.IsColimit.mk _
    (fun s => ObjectProperty.homMk fun l => ModuleCat.ofHom
      ((b l).constr k fun i => (s.inj ⟨l, i⟩).hom l (generator l)))
    (fun s i => ?_) fun s m h => ?_⟩⟩
  · refine character_hom_ext ?_
    refine (congrArg ((b i.1).constr k fun j => (s.inj ⟨i.1, j⟩).hom i.1 (generator i.1))
      (ofElement_generator (b i.1 i.2))).trans ?_
    exact (b i.1).constr_basis k _ i.2
  · refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun l => ?_)
    refine ModuleCat.hom_ext ((b l).ext fun i => ?_)
    refine Eq.trans ?_ ((b l).constr_basis k _ i).symm
    rw [← h ⟨l, i⟩]
    exact (congrArg (m.hom l) (ofElement_generator (b l i))).symm

/-- The category underlies the full monoidal subcategory on the spaces of finite total dimension. -/
theorem eq_fullSubcategory_full [AddMonoid Λ] :
    FinGradedVec k Λ = (MonoidalSubcategory.full
      (IsFiniteFamily (k := k) (Λ := Λ))).obj.FullSubcategory := rfl

omit [DecidableEq Λ] in
/-- With degrees written multiplicatively, finite total dimension is the condition on graded vector
spaces in `MonoidGradedVect.finiteDimensional`. -/
theorem isFiniteFamily_eq_finiteDimensional (G : Type u) :
    IsFiniteFamily (k := k) (Λ := Additive G) = MonoidGradedVect.finiteDimensional k G := by
  funext A
  have h : {l | Nontrivial (A l)} = {l | ¬ IsZero (A l)} := Set.ext fun l =>
    (ModuleCat.isZero_iff_subsingleton.not.trans not_subsingleton_iff_nontrivial).symm
  exact propext ((and_congr Iff.rfl (iff_of_eq (congrArg Set.Finite h))).trans and_comm)

omit [DecidableEq Λ] in
/-- Finite total dimension means that the sum of the parts is finite-dimensional. -/
theorem isFiniteFamily_iff_finite_directSum (A : GradedObject Λ (ModuleCat.{u} k)) :
    IsFiniteFamily A ↔ Module.Finite k (DirectSum Λ fun l => A l) := by
  classical
  refine ⟨IsFiniteFamily.finite_directSum, fun _ => ⟨fun l => ?_, ?_⟩⟩
  · exact Module.Finite.of_surjective (DirectSum.component k Λ (fun l => A l) l) fun a =>
      ⟨DirectSum.lof k Λ _ l a, DirectSum.component.lof_self ..⟩
  · choose v hv using fun l : {l | Nontrivial (A l)} => @exists_ne _ l.2 (0 : A l)
    have : LinearIndependent k fun l => DirectSum.lof k Λ (fun l => A l) l.1 (v l) := by
      refine linearIndependent_iff'.2 fun s c hc l hl => ?_
      have h := congrArg (DirectSum.component k Λ (fun l => A l) l.1) hc
      simp only [map_sum, map_smul, map_zero] at h
      rw [Finset.sum_eq_single_of_mem l hl fun m _ hm => by
        rw [DirectSum.component.of, dif_neg fun h => hm (Subtype.ext h), smul_zero],
        DirectSum.component.lof_self] at h
      exact (smul_eq_zero.1 h).resolve_right (hv l)
    exact this.finite_of_isNoetherian

/-- The symmetry exchanges the two factors and puts no sign, whatever their degrees. -/
theorem plainSymmetry_tmul {Λ : Type u} [DecidableEq Λ] [AddCommMonoid Λ] (A B : FinGradedVec k Λ)
    {i j l : Λ} (h : i + j = l) (v : A.obj i) (w : B.obj j) :
    (FinGradedVec.plainSymmetry.braiding A B).hom.hom l
        (GradedObject.Monoidal.ιTensorObj A.obj B.obj i j l h (v ⊗ₜ[k] w)) =
      GradedObject.Monoidal.ιTensorObj B.obj A.obj j i l ((add_comm j i).trans h) (w ⊗ₜ[k] v) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (GradedObject.Monoidal.ι_tensorObjDesc
    (X₁ := A.obj) (X₂ := B.obj) (fun i j hij => (β_ (A.obj i) (B.obj j)).hom ≫
      GradedObject.Monoidal.ιTensorObj B.obj A.obj j i l ((add_comm j i).trans hij)) i j h))
    (v ⊗ₜ[k] w)

/-- Exchanging two factors twice is the identity. -/
theorem plainSymmetry_plainSymmetry {Λ : Type u} [DecidableEq Λ] [AddCommMonoid Λ]
    (A B : FinGradedVec k Λ) : (FinGradedVec.plainSymmetry.braiding A B).hom ≫
      (FinGradedVec.plainSymmetry.braiding B A).hom = 𝟙 (A ⊗ B) :=
  FinGradedVec.plainSymmetry.symmetry A B

/-- Exchanging two copies of one character introduces no sign. -/
theorem braiding_character_self {Λ : Type u} [DecidableEq Λ] [AddCommMonoid Λ] (l : Λ) :
    (β_ (FinGradedVec.character (k := k) l) (FinGradedVec.character l)).hom = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (GradedObject.hom_ext _ _ fun z => ?_)
  refine GradedObject.Monoidal.tensorObj_ext _ _ fun a b hab => ?_
  by_cases hab' : a = l ∧ b = l
  · obtain ⟨ha, hb⟩ := hab'
    subst a
    subst b
    let X : ModuleCat.{u} k := (FinGradedVec.character (k := k) l).obj l
    let e : X ≅ 𝟙_ (ModuleCat.{u} k) := GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))
    have h1 : (β_ (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, MonoidalCategory.unitors_equal, Iso.hom_inv_id]
    have h2 : (β_ X X).hom = 𝟙 _ := by
      rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality, h1,
        Category.comp_id, Category.id_comp]
    change GradedObject.Monoidal.ιTensorObj _ _ l l z hab ≫
      (GradedObject.Monoidal.braiding _ _).hom z = _
    simp only [GradedObject.Monoidal.braiding, GradedObject.Monoidal.ι_tensorObjDesc]
    erw [h2, Category.id_comp]
  · refine IsZero.eq_of_src ?_ _ _
    rcases not_and_or.1 hab' with ha | hb
    · exact Functor.map_isZero (tensorRight _) (isZero_character ha)
    · exact Functor.map_isZero (tensorLeft _) (isZero_character hb)

/-- The plain symmetry is not the Koszul symmetry of a degree that takes odd values. -/
theorem plainSymmetry_ne_koszulHom {Λ : Type u} [DecidableEq Λ] [AddCommMonoid Λ]
    (h2 : (2 : k) ≠ 0) (p : Λ →+ ℤ) {l : Λ} (hl : Odd (p l)) :
    (FinGradedVec.plainSymmetry.braiding (FinGradedVec.character (k := k) l)
        (FinGradedVec.character l)).hom.hom ≠
      koszulHom p (FinGradedVec.character l).obj (FinGradedVec.character l).obj := fun h =>
  koszulHom_single_ne_id h2 p hl <|
    h.symm.trans (congrArg (fun f => f.hom) (braiding_character_self (k := k) l))

/-- Maps with the same underlying linear map are equal. -/
theorem faithful_forgetGrading [AddMonoid Λ] :
    (FinGradedVec.forgetGrading (k := k) (Λ := Λ)).Faithful where
  map_injective {A B f g} h := ObjectProperty.hom_ext _ <| GradedObject.hom_ext _ _ fun l =>
    (cancel_mono (Sigma.ι (B.obj : Λ → ModuleCat.{u} k) l)).1 <| by
      rw [← Limits.Sigma.ι_map, ← Limits.Sigma.ι_map]
      exact congrArg (Sigma.ι (A.obj : Λ → ModuleCat.{u} k) l ≫ ·) h

/-- With the plain symmetry, graded spaces are the representations of finite dimension of the
diagonalisable group with character monoid `Λ`: characters are its characters, and the grading is
forgotten as the action is. -/
theorem exists_braided_representations {Λ : Type u} [DecidableEq Λ] [AddCommMonoid Λ] :
    ∃ F : FinGradedVec k Λ ⥤ FDComod k (AddMonoidAlgebra k Λ), F.IsEquivalence ∧
      Nonempty F.Braided ∧
      (∀ l, Nonempty (F.obj (FinGradedVec.character l) ≅ FDComod.character k l)) ∧
      Nonempty (FinGradedVec.forgetGrading ≅ F ⋙ FDComod.forgetModule) := by
  obtain rfl : ‹DecidableEq Λ› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  exact ⟨FDComod.ofFamily k Λ, FDComod.ofFamily.isEquivalence k Λ,
    ⟨LanglandsSatake.gradedRepBraided⟩, fun l => ⟨LanglandsSatake.gradedRepCharacterIso l⟩,
    ⟨LanglandsSatake.gradedRepForgetIso⟩⟩

/-- The sum of the parts of an object is finite-dimensional. -/
theorem finite_forgetGrading [AddMonoid Λ] (A : FinGradedVec k Λ) :
    Module.Finite k ((FinGradedVec.forgetGrading (k := k) (Λ := Λ)).obj A) :=
  have := A.property.finite_directSum
  Module.Finite.equiv (ModuleCat.coprodIsoDirectSum.{u, u, u} A.obj).symm.toLinearEquiv

omit [DecidableEq Λ] in
/-- A family that is non-zero in infinitely many degrees is no object of the category. -/
theorem not_isFiniteFamily_const [Infinite Λ] :
    ¬ IsFiniteFamily (k := k) (Λ := Λ) fun _ => ModuleCat.of k k := fun h =>
  Set.infinite_univ (h.2.subset fun _ _ => (inferInstance : Nontrivial k))

/-- A family with an infinite-dimensional part is no object of the category. -/
theorem not_isFiniteFamily_polynomial (l : Λ) :
    ¬ IsFiniteFamily (k := k)
      fun z : Λ => if z = l then ModuleCat.of k (Polynomial k) else ModuleCat.of k PUnit := by
  intro h
  have := h.1 l
  have e : (if l = l then ModuleCat.of k (Polynomial k) else ModuleCat.of k PUnit.{u + 1}) ≅
      ModuleCat.of k (Polynomial k) := eqToIso (if_pos rfl)
  exact Polynomial.not_finite (Module.Finite.equiv e.toLinearEquiv)

end LanglandsStatement.GradedVecTests

end
