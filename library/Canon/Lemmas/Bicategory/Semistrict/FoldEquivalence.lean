import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.Semistrict.Basic

/-!
# Bending a 1-morphism with a fold is an equivalence of categories

Let `D` be an object of a semistrict monoidal 2-category with 1-morphisms `e : X ⊠ D ⟶ I` and
`i : I ⟶ D ⊠ X` whose two snake composites are isomorphic to identity 1-morphisms.  Then
`f ↦ e ∘ (f ⊠ D)` is an equivalence from the category of 1-morphisms `A ⟶ X` to that of
1-morphisms `A ⊠ D ⟶ I`, with inverse `g ↦ (g ⊠ X) ∘ (A ⊠ i)`: the interchange 2-isomorphisms
carry either composite to a composition with a snake.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.isEquivalence_tensorRight_comp_postcomp`: the
  statement for any two such 1-morphisms.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.isEquivalence_bend`: for the folds of a
  pivotal structure.
-/

namespace CategoryTheory.Bicategory.SemistrictMonoidal

universe w v u

open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composition with a 1-morphism on either side, as a functor: `f ↦ b ≫ f ≫ a`. -/
private abbrev conjFunctor {x y x' y' : B} (a : y' ⟶ y) (b : x ⟶ x') :
    (x' ⟶ y') ⥤ (x ⟶ y) :=
  postcomp x' a ⋙ precomp y b

/-- Composing two such functors composes the 1-morphisms. -/
private def conjCompIso {x y x' y' x'' y'' : B} (a : y'' ⟶ y') (b : x' ⟶ x'') (a' : y' ⟶ y)
    (b' : x ⟶ x') :
    conjFunctor a b ⋙ conjFunctor a' b' ≅ conjFunctor (a ≫ a') (b' ≫ b) :=
  isoWhiskerLeft (postcomp x'' a)
      (isoWhiskerRight (associatorNatIsoMiddle b a') (precomp y b')) ≪≫
    isoWhiskerRight (associatorNatIsoLeft x'' a a') (precomp y b ⋙ precomp y b') ≪≫
    isoWhiskerLeft (postcomp x'' (a ≫ a')) (associatorNatIsoRight b' b y).symm

/-- A postcomposition followed by such a functor. -/
private def postConjIso {x y x' y' y'' : B} (h : y'' ⟶ y') (a : y' ⟶ y) (b : x ⟶ x') :
    postcomp x' h ⋙ conjFunctor a b ≅ conjFunctor (h ≫ a) b :=
  isoWhiskerRight (associatorNatIsoLeft x' h a) (precomp y b)

/-- Such a functor followed by a postcomposition. -/
private def conjPostIso {x y y' x' y'' : B} (a : y'' ⟶ y') (b : x ⟶ x') (h : y' ⟶ y) :
    conjFunctor a b ⋙ postcomp x h ≅ conjFunctor (a ≫ h) b :=
  isoWhiskerLeft (postcomp x' a) (associatorNatIsoMiddle b h) ≪≫
    isoWhiskerRight (associatorNatIsoLeft x' a h) (precomp y b)

/-- Isomorphic 1-morphisms give isomorphic functors. -/
private def conjCongr {x y x' y' : B} {a a' : y' ⟶ y} {b b' : x ⟶ x'} (α : a ≅ a')
    (β : b ≅ b') : conjFunctor a b ≅ conjFunctor a' b' :=
  isoWhiskerRight ((postcomposing x' y' y).mapIso α) (precomp y b) ≪≫
    isoWhiskerLeft (postcomp x' a') ((precomposing x x' y).mapIso β)

/-- Composition with identity 1-morphisms is the identity functor. -/
private def conjIdIso (x y : B) : conjFunctor (𝟙 y) (𝟙 x) ≅ 𝟭 (x ⟶ y) :=
  isoWhiskerLeft (postcomp x (𝟙 y)) (leftUnitorNatIso x y) ≪≫ rightUnitorNatIso x y

/-- Two heterogeneously equal functors into categories of 1-morphisms differ by composition
with the identity 1-morphisms of the equalities of the objects. -/
private theorem nonempty_iso_of_heq {X Y X' Y' : B} {C : Type*} [Category C]
    {F : C ⥤ (X ⟶ Y)} {F' : C ⥤ (X' ⟶ Y')} (hX : X = X') (hY : Y = Y') (h : HEq F F') :
    Nonempty (F ≅ F' ⋙ conjFunctor (eqToHom hY.symm) (eqToHom hX)) := by
  subst hX hY
  obtain rfl := eq_of_heq h
  exact ⟨(isoWhiskerLeft F (conjIdIso X Y)).symm⟩

variable [Bicategory.Strict B] (M : SemistrictMonoidal B)

/-- Tensoring commutes with postcomposition. -/
private def tensorPostIso (D a : B) {x y : B} (g : x ⟶ y) :
    postcomp a g ⋙ M.tensorRight D ≅
      M.tensorRight D ⋙ postcomp (M.tensorObj a D) ((M.tensorRight D).obj g) :=
  NatIso.ofComponents (fun f => eqToIso (M.tensorRight_comp D f g)) fun α => by
    simp [postcomp, M.tensorRight_whiskerRight]

/-- Tensoring commutes with precomposition. -/
private def tensorPreIso (D d : B) {x y : B} (g : x ⟶ y) :
    precomp d g ⋙ M.tensorRight D ≅
      M.tensorRight D ⋙ precomp (M.tensorObj d D) ((M.tensorRight D).obj g) :=
  NatIso.ofComponents (fun f => eqToIso (M.tensorRight_comp D g f)) fun α => by
    simp [precomp, M.tensorRight_whiskerLeft]

/-- Tensoring commutes with composition on either side. -/
private def tensorConjIso (D : B) {x y x' y' : B} (a : y' ⟶ y) (b : x ⟶ x') :
    conjFunctor a b ⋙ M.tensorRight D ≅
      M.tensorRight D ⋙ conjFunctor ((M.tensorRight D).obj a) ((M.tensorRight D).obj b) :=
  isoWhiskerLeft (postcomp x' a) (tensorPreIso M D y b) ≪≫
    isoWhiskerRight (tensorPostIso M D x' a) (precomp _ ((M.tensorRight D).obj b))

/-- The interchange 2-isomorphisms with a fixed right 1-morphism form a natural isomorphism. -/
private def interchangeIso {x y : B} (g : x ⟶ y) (a b : B) :
    M.tensorRight y ⋙ precomp (M.tensorObj b y) ((M.tensorLeft a).obj g) ≅
      (M.tensorRight x ⋙ postcomp (M.tensorObj a x) ((M.tensorLeft b).obj g) :
        (a ⟶ b) ⥤ (M.tensorObj a x ⟶ M.tensorObj b y)) :=
  NatIso.ofComponents (fun f => M.interchange f g) fun α =>
    M.interchange_naturality_left α g

/-- The interchange moves a 1-morphism from the source to the target of a tensor product. -/
private def interchangeConjIso {x y : B} (g : x ⟶ y) (a b : B) {s t : B}
    (p : M.tensorObj b y ⟶ t) (q : s ⟶ M.tensorObj a x) :
    M.tensorRight y ⋙ conjFunctor p (q ≫ (M.tensorLeft a).obj g) ≅
      (M.tensorRight x ⋙ conjFunctor ((M.tensorLeft b).obj g ≫ p) q : (a ⟶ b) ⥤ (s ⟶ t)) :=
  isoWhiskerLeft (M.tensorRight y ⋙ postcomp _ p) (associatorNatIsoRight q _ t) ≪≫
    isoWhiskerLeft (M.tensorRight y)
      (isoWhiskerRight (associatorNatIsoMiddle _ p).symm (precomp t q)) ≪≫
    isoWhiskerRight (interchangeIso M g a b) (conjFunctor p q) ≪≫
    isoWhiskerLeft (M.tensorRight x) (postConjIso _ p q)

variable {A X D : B} (e : M.tensorObj X D ⟶ M.tensorUnit) (i : M.tensorUnit ⟶ M.tensorObj D X)

/-- The bend `f ↦ e ∘ (f ⊠ D)` of 1-morphisms `A ⟶ X` to 1-morphisms `A ⊠ D ⟶ I`. -/
private def bend : (A ⟶ X) ⥤ (M.tensorObj A D ⟶ M.tensorUnit) :=
  M.tensorRight D ⋙ postcomp _ e

/-- The bend `g ↦ (g ⊠ X) ∘ (A ⊠ i)` back. -/
private def unbend : (M.tensorObj A D ⟶ M.tensorUnit) ⥤ (A ⟶ X) :=
  M.tensorRight X ⋙ conjFunctor (eqToHom (M.tensorObj_unit_left X))
    (eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj i ≫
      eqToHom (M.tensorObj_assoc A D X).symm)

/-- Bending and bending back is composition with the first snake. -/
private theorem bend_comp_unbend
    (c : eqToHom (M.tensorObj_unit_right X).symm ≫ (M.tensorLeft X).obj i ≫
      eqToHom (M.tensorObj_assoc X D X).symm ≫ (M.tensorRight X).obj e ≫
      eqToHom (M.tensorObj_unit_left X) ≅ 𝟙 X) :
    Nonempty ((bend M e : (A ⟶ X) ⥤ _) ⋙ unbend M i ≅ 𝟭 (A ⟶ X)) := by
  obtain ⟨t₁⟩ := nonempty_iso_of_heq (M.tensorObj_assoc A D X) (M.tensorObj_assoc X D X)
    (M.tensorRight_tensorRight D X A X)
  obtain ⟨t₂⟩ := nonempty_iso_of_heq (M.tensorObj_unit_right A) (M.tensorObj_unit_right X)
    (M.tensorRight_unit A X)
  let ε := eqToHom (M.tensorObj_unit_left X)
  let u := eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj i ≫
    eqToHom (M.tensorObj_assoc A D X).symm
  let η := eqToHom (M.tensorObj_unit_right A).symm
  let r := eqToHom (M.tensorObj_assoc X D X).symm ≫ (M.tensorRight X).obj e ≫ ε
  have hq : u ≫ eqToHom (M.tensorObj_assoc A D X) = η ≫ (M.tensorLeft A).obj i := by
    simp [u, η]
  exact ⟨(isoWhiskerLeft (M.tensorRight D)
      (isoWhiskerRight (tensorPostIso M X _ e) (conjFunctor ε u)) :) ≪≫
    (isoWhiskerRight t₁ (postcomp _ ((M.tensorRight X).obj e) ⋙ conjFunctor ε u) :) ≪≫
    isoWhiskerLeft (M.tensorRight (M.tensorObj D X))
      (isoWhiskerLeft (conjFunctor _ _) (postConjIso _ ε u) ≪≫ conjCompIso _ _ _ _ ≪≫
        conjCongr (Iso.refl r) (eqToIso hq)) ≪≫
    interchangeConjIso M i A X r η ≪≫
    isoWhiskerRight t₂ _ ≪≫ conjCompIso _ _ _ _ ≪≫
    conjCongr (eqToIso (by simp [r, ε]) ≪≫ c)
      (eqToIso (by simp [η])) ≪≫
    conjIdIso A X⟩

/-- Bending back and bending is composition with the tensor product of the second snake. -/
private theorem unbend_comp_bend
    (d : 𝟙 D ≅ eqToHom (M.tensorObj_unit_left D).symm ≫ (M.tensorRight D).obj i ≫
      eqToHom (M.tensorObj_assoc D X D) ≫ (M.tensorLeft D).obj e ≫
      eqToHom (M.tensorObj_unit_right D)) :
    Nonempty ((unbend M i : (M.tensorObj A D ⟶ M.tensorUnit) ⥤ (A ⟶ X)) ⋙ bend M e ≅
      𝟭 (M.tensorObj A D ⟶ M.tensorUnit)) := by
  obtain ⟨t₁⟩ := nonempty_iso_of_heq (M.tensorObj_assoc (M.tensorObj A D) X D)
    (M.tensorObj_assoc M.tensorUnit X D)
    (M.tensorRight_tensorRight X D (M.tensorObj A D) M.tensorUnit)
  obtain ⟨t₂⟩ := nonempty_iso_of_heq (M.tensorObj_unit_right (M.tensorObj A D))
    (M.tensorObj_unit_right M.tensorUnit) (M.tensorRight_unit (M.tensorObj A D) M.tensorUnit)
  let ε := eqToHom (M.tensorObj_unit_left X)
  let u := eqToHom (M.tensorObj_unit_right A).symm ≫ (M.tensorLeft A).obj i ≫
    eqToHom (M.tensorObj_assoc A D X).symm
  let γ := eqToHom (M.tensorObj_unit_left M.tensorUnit)
  let q := (M.tensorRight D).obj u ≫ eqToHom (M.tensorObj_assoc (M.tensorObj A D) X D)
  have hp : eqToHom (M.tensorObj_assoc M.tensorUnit X D).symm ≫
      (M.tensorRight D).obj ε ≫ e = (M.tensorLeft M.tensorUnit).obj e ≫ γ := by
    rw [(conj_eqToHom_iff_heq _ _ (M.tensorObj_unit_left (M.tensorObj X D))
      (M.tensorObj_unit_left M.tensorUnit)).mpr (M.tensorLeft_unit_obj e), M.tensorRight_eqToHom]
    simp [γ]
  exact ⟨(isoWhiskerLeft (M.tensorRight X)
      (isoWhiskerRight (tensorConjIso M D ε u) (postcomp _ e)) :) ≪≫
    (isoWhiskerRight t₁
      (conjFunctor ((M.tensorRight D).obj ε) ((M.tensorRight D).obj u) ⋙ postcomp _ e) :) ≪≫
    isoWhiskerLeft (M.tensorRight (M.tensorObj X D))
      (isoWhiskerLeft (conjFunctor _ _) (conjPostIso _ _ e) ≪≫ conjCompIso _ _ _ _ ≪≫
        conjCongr (eqToIso hp) (Iso.refl q)) ≪≫
    (interchangeConjIso M e (M.tensorObj A D) M.tensorUnit γ q).symm ≪≫
    isoWhiskerRight t₂ _ ≪≫ conjCompIso _ _ _ _ ≪≫
    conjCongr (eqToIso (by simp [γ]))
      (eqToIso (by
        simp only [q, u, M.tensorLeft_comp, M.tensorRight_comp, M.tensorLeft_eqToHom,
          M.tensorRight_eqToHom, M.tensorLeft_tensorLeft_obj_eq, M.tensorLeft_tensorRight_obj_eq,
          Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc]) ≪≫
        ((M.tensorLeft A).mapIso d).symm ≪≫ eqToIso (M.tensorLeft_id A D)) ≪≫
    conjIdIso _ _⟩

/-- Bending with 1-morphisms `e` and `i` whose snakes are isomorphic to identities is an
equivalence of categories. -/
theorem isEquivalence_tensorRight_comp_postcomp
    (c : eqToHom (M.tensorObj_unit_right X).symm ≫ (M.tensorLeft X).obj i ≫
      eqToHom (M.tensorObj_assoc X D X).symm ≫ (M.tensorRight X).obj e ≫
      eqToHom (M.tensorObj_unit_left X) ≅ 𝟙 X)
    (d : 𝟙 D ≅ eqToHom (M.tensorObj_unit_left D).symm ≫ (M.tensorRight D).obj i ≫
      eqToHom (M.tensorObj_assoc D X D) ≫ (M.tensorLeft D).obj e ≫
      eqToHom (M.tensorObj_unit_right D)) :
    (M.tensorRight D ⋙ postcomp _ e :
      (A ⟶ X) ⥤ (M.tensorObj A D ⟶ M.tensorUnit)).IsEquivalence := by
  obtain ⟨η⟩ := bend_comp_unbend (A := A) M e i c
  obtain ⟨ε⟩ := unbend_comp_bend (A := A) M e i d
  exact (CategoryTheory.Equivalence.mk (bend M e) (unbend M i) η.symm ε).isEquivalence_functor

/-- In a pivotal 2-category `f ↦ e_X ∘ (f ⊠ X#)` is an equivalence from the 1-morphisms
`A ⟶ X` to the 1-morphisms `A ⊠ X# ⟶ I`, so it is full and faithful. -/
theorem Pivotal.isEquivalence_bend {P : M.PlanarPivotal} (V : Pivotal P) (A X : B) :
    (M.tensorRight (V.dualObj X) ⋙ postcomp _ (V.ev X) :
      (A ⟶ X) ⥤ (M.tensorObj A (V.dualObj X) ⟶ M.tensorUnit)).IsEquivalence :=
  M.isEquivalence_tensorRight_comp_postcomp (V.ev X) (V.coev X) (V.cuspC X) (V.cuspD X)

end CategoryTheory.Bicategory.SemistrictMonoidal
