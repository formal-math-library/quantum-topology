/-
The monoidal bicategory of companions and natural families of squares.
-/
import Canon.Lemmas.Bicategory.Companions.Natural
import Canon.Lemmas.Bicategory.Companions.Tensor
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# Monoidal bicategories from companions

Let a bicategory with companions have a tensor product, and let the associator and the unitors be
inverse natural families of squares.  If the tight morphisms satisfy the pentagon and triangle
equations, and the cores satisfy them too, then the bicategory is monoidal: the pentagonator and
the 2-unitors are the comparisons of the markings, their laws are those of squares, and the
axioms hold as canonical 2-morphisms are unique.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalCompanions K`: the data.
* `CategoryTheory.Bicategory.MonoidalCompanions.toMonoidalBicategory`: the monoidal bicategory.
-/

universe t s w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] (K : TensorCompanions.{t, s} B)

namespace TensorCompanions

/-- The bracketing to the left of marked 1-morphisms is marked. -/
instance markedLeftAssoc {a b c a' b' c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    [mf : K.toCompanions.Marked f] [mg : K.toCompanions.Marked g]
    [mh : K.toCompanions.Marked h] :
    K.toCompanions.Marked ((tensorLeftAssoc K.tensor).map ((f ×ₘ g) ×ₘ h)) :=
  inferInstanceAs (K.toCompanions.Marked (K.tensor.map (K.tensor.map (f ×ₘ g) ×ₘ h)))

/-- The bracketing to the right of marked 1-morphisms is marked. -/
instance markedRightAssoc {a b c a' b' c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    [mf : K.toCompanions.Marked f] [mg : K.toCompanions.Marked g]
    [mh : K.toCompanions.Marked h] :
    K.toCompanions.Marked ((tensorRightAssoc K.tensor).map ((f ×ₘ g) ×ₘ h)) :=
  inferInstanceAs (K.toCompanions.Marked (K.tensor.map (f ×ₘ K.tensor.map (g ×ₘ h))))

end TensorCompanions

open TensorCompanions

/-- The data of a monoidal bicategory in a bicategory with companions and tensor product. -/
structure MonoidalCompanions where
  /-- The unit object. -/
  unit : B
  /-- The associator. -/
  assoc : K.toCompanions.NaturalEquiv (tensorLeftAssoc K.tensor) (tensorRightAssoc K.tensor)
  /-- The left unitor. -/
  left : K.toCompanions.NaturalEquiv
    ((Bicategory.Prod.sectR unit B).toPseudofunctor.comp K.tensor) (Pseudofunctor.id B)
  /-- The right unitor. -/
  right : K.toCompanions.NaturalEquiv
    ((Bicategory.Prod.sectL B unit).toPseudofunctor.comp K.tensor) (Pseudofunctor.id B)
  assoc_hom_canonical {a b c a' b' c' : B} (φ : K.Tight a a') (ψ : K.Tight b b')
    (χ : K.Tight c c') : K.toCompanions.IsCanonical
      (K.cell _ _ (assoc.hom.core ((K.companion φ ×ₘ K.companion ψ) ×ₘ K.companion χ))
        (assoc.hom.isOver _)).hom
  assoc_inv_canonical {a b c a' b' c' : B} (φ : K.Tight a a') (ψ : K.Tight b b')
    (χ : K.Tight c c') : K.toCompanions.IsCanonical
      (K.cell _ _ (assoc.inv.core ((K.companion φ ×ₘ K.companion ψ) ×ₘ K.companion χ))
        (assoc.inv.isOver _)).hom
  pentagon_app (A B₁ C D : B) :
    K.trans (K.sumTight (assoc.hom.app ((A, B₁), C)) (K.refl D))
        (K.trans (assoc.hom.app ((A, K.tensor.obj (B₁, C)), D))
          (K.sumTight (K.refl A) (assoc.hom.app ((B₁, C), D)))) =
      K.trans (assoc.hom.app ((K.tensor.obj (A, B₁), C), D))
        (assoc.hom.app ((A, B₁), K.tensor.obj (C, D)))
  left_triangle_app (A B₁ : B) :
    K.trans (assoc.hom.app ((unit, A), B₁)) (left.hom.app (K.tensor.obj (A, B₁))) =
      K.sumTight (left.hom.app A) (K.refl B₁)
  middle_triangle_app (A B₁ : B) :
    K.trans (assoc.hom.app ((A, unit), B₁)) (K.sumTight (K.refl A) (left.hom.app B₁)) =
      K.sumTight (right.hom.app A) (K.refl B₁)
  right_triangle_app (A B₁ : B) :
    K.trans (assoc.hom.app ((A, B₁), unit)) (K.sumTight (K.refl A) (right.hom.app B₁)) =
      right.hom.app (K.tensor.obj (A, B₁))
  pentagon_core {a b c d a' b' c' d' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    (k : d ⟶ d') :
    K.transCore (K.sumCore (assoc.hom.core ((f ×ₘ g) ×ₘ h)) (K.idCore k))
        (K.transCore (assoc.hom.core ((f ×ₘ K.tensor.map (g ×ₘ h)) ×ₘ k))
          (K.sumCore (K.idCore f) (assoc.hom.core ((g ×ₘ h) ×ₘ k)))) =
      K.transCore (assoc.hom.core ((K.tensor.map (f ×ₘ g) ×ₘ h) ×ₘ k))
        (assoc.hom.core ((f ×ₘ g) ×ₘ K.tensor.map (h ×ₘ k)))
  left_triangle_core {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    K.transCore (assoc.hom.core ((𝟙 unit ×ₘ f) ×ₘ g))
        (left.hom.core (K.tensor.map (f ×ₘ g))) =
      K.sumCore (left.hom.core f) (K.idCore g)
  middle_triangle_core {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    K.transCore (assoc.hom.core ((f ×ₘ 𝟙 unit) ×ₘ g))
        (K.sumCore (K.idCore f) (left.hom.core g)) =
      K.sumCore (right.hom.core f) (K.idCore g)
  right_triangle_core {a b a' b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    K.transCore (assoc.hom.core ((f ×ₘ g) ×ₘ 𝟙 unit))
        (K.sumCore (K.idCore f) (right.hom.core g)) =
      right.hom.core (K.tensor.map (f ×ₘ g))

namespace MonoidalCompanions

variable {K} (M : MonoidalCompanions K) {a b c d a' b' c' d' : B}

/-- The tensor product and the associator. -/
abbrev tensorAssociator : TensorAssociator B :=
  ⟨K.tensor, M.assoc.toEquivalence⟩

/-- The unit and the unitors. -/
abbrev tensorUnit : TensorUnit M.tensorAssociator :=
  ⟨M.unit, M.left.toEquivalence, M.right.toEquivalence⟩

/-- An associator component is marked. -/
instance markedAssocApp (X Y Z : B) : K.toCompanions.Marked ((M.tensorAssociator).assocApp X Y Z) :=
  ⟨M.assoc.hom.app ((X, Y), Z), Iso.refl _⟩

/-- An inverse associator component is marked. -/
instance markedAssocInvApp (X Y Z : B) : K.toCompanions.Marked
    ((M.tensorAssociator).assocInvApp X Y Z) :=
  ⟨M.assoc.inv.app ((X, Y), Z), Iso.refl _⟩

/-- A left unitor component is marked. -/
instance markedLApp (X : B) : K.toCompanions.Marked ((M.tensorUnit).lApp X) :=
  ⟨M.left.hom.app X, Iso.refl _⟩

/-- A right unitor component is marked. -/
instance markedRApp (X : B) : K.toCompanions.Marked ((M.tensorUnit).rApp X) :=
  ⟨M.right.hom.app X, Iso.refl _⟩

section Canonical

variable {f : a ⟶ a'} {g : b ⟶ b'}

/-- A tensor product of canonical isomorphisms is canonical. -/
instance isCanonical_tensorHomIso {f' : a ⟶ a'} {g' : b ⟶ b'} [K.toCompanions.Marked f]
    [K.toCompanions.Marked f'] [K.toCompanions.Marked g] [K.toCompanions.Marked g'] (e : f ≅ f')
    (e' : g ≅ g') [K.toCompanions.IsCanonical e.hom] [K.toCompanions.IsCanonical e'.hom] :
    K.toCompanions.IsCanonical ((M.tensorAssociator).tensorHomIso e e').hom :=
  isCanonical_map₂Iso K e e'

/-- The comparison of a tensor product of identities is canonical. -/
instance isCanonical_tensorIdIso (X Y : B) :
    K.toCompanions.IsCanonical ((M.tensorAssociator).tensorIdIso X Y).hom :=
  isCanonical_mapId K X Y

/-- The associator at marked 1-morphisms is canonical. -/
instance isCanonical_assocNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    [mf : K.toCompanions.Marked f] [mg : K.toCompanions.Marked g]
    [mh : K.toCompanions.Marked h] : K.toCompanions.IsCanonical
    ((M.tensorAssociator).assocNat f g h).hom := by
  let e : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ≅
      (K.companion mf.tight ×ₘ K.companion mg.tight) ×ₘ K.companion mh.tight :=
    Iso.prod (Iso.prod mf.iso mg.iso) mh.iso
  exact M.assoc.hom.isCanonical_of_iso e (mf := markedLeftAssoc K f g h)
    (mf' := markedLeftAssoc K _ _ _) (mg := markedRightAssoc K f g h)
    (mg' := markedRightAssoc K _ _ _) (hF := isCanonical_map₂ K (K.tensor.map₂ (f := f ×ₘ g) (g := K.companion mf.tight ×ₘ K.companion mg.tight) (mf.iso.hom ×ₘ mg.iso.hom)) mh.iso.hom)
    (hG := isCanonical_map₂ K mf.iso.inv (K.tensor.map₂ (g := g ×ₘ h) (f := K.companion mg.tight ×ₘ K.companion mh.tight) (mg.iso.inv ×ₘ mh.iso.inv)))
    (hcell := M.assoc_hom_canonical mf.tight mg.tight mh.tight)

/-- The inverse associator at marked 1-morphisms is canonical. -/
instance isCanonical_assocInvNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c')
    [mf : K.toCompanions.Marked f] [mg : K.toCompanions.Marked g]
    [mh : K.toCompanions.Marked h] :
    K.toCompanions.IsCanonical ((M.tensorAssociator).assocInvNat f g h).hom := by
  let e : ((f ×ₘ g) ×ₘ h : ((a, b), c) ⟶ ((a', b'), c')) ≅
      (K.companion mf.tight ×ₘ K.companion mg.tight) ×ₘ K.companion mh.tight :=
    Iso.prod (Iso.prod mf.iso mg.iso) mh.iso
  exact M.assoc.inv.isCanonical_of_iso e (mf := markedRightAssoc K f g h)
    (mf' := markedRightAssoc K _ _ _) (mg := markedLeftAssoc K f g h)
    (mg' := markedLeftAssoc K _ _ _) (hF := isCanonical_map₂ K mf.iso.hom (K.tensor.map₂ (f := g ×ₘ h) (g := K.companion mg.tight ×ₘ K.companion mh.tight) (mg.iso.hom ×ₘ mh.iso.hom)))
    (hG := isCanonical_map₂ K (K.tensor.map₂ (g := f ×ₘ g) (f := K.companion mf.tight ×ₘ K.companion mg.tight) (mf.iso.inv ×ₘ mg.iso.inv)) mh.iso.inv)
    (hcell := M.assoc_inv_canonical mf.tight mg.tight mh.tight)

/-- The unit of the associator is canonical. -/
instance isCanonical_assocUnitIso (X Y Z : B) :
    K.toCompanions.IsCanonical ((M.tensorAssociator).assocUnitIso X Y Z).hom :=
  Companions.isCanonical_inv K.toCompanions
    (K.toCompanions.cancelIso (M.assoc.hom_inv_app ((X, Y), Z)))

/-- The counit of the associator is canonical. -/
instance isCanonical_assocCounitIso (X Y Z : B) :
    K.toCompanions.IsCanonical ((M.tensorAssociator).assocCounitIso X Y Z).hom :=
  Companions.isCanonical_cancelIso (M.assoc.inv_hom_app ((X, Y), Z))

end Canonical

/-- The comparison of the two sides of a pentagon. -/
def pentagonIso (A B₁ C D : B) :
    (M.tensorAssociator).tensorHom ((M.tensorAssociator).assocApp A B₁ C) (𝟙 D) ≫
    (M.tensorAssociator).assocApp A ((M.tensorAssociator).tensorObj B₁ C) D ≫
        (M.tensorAssociator).tensorHom (𝟙 A) ((M.tensorAssociator).assocApp B₁ C D) ≅
      (M.tensorAssociator).assocApp ((M.tensorAssociator).tensorObj A B₁) C D ≫
      (M.tensorAssociator).assocApp A B₁ ((M.tensorAssociator).tensorObj C D) :=
  K.toCompanions.comparison _ _ (M.pentagon_app A B₁ C D)

/-- The comparison of the two sides of a pentagon is canonical. -/
instance isCanonical_pentagonIso (A B₁ C D : B) :
    K.toCompanions.IsCanonical (M.pentagonIso A B₁ C D).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.pentagon_app A B₁ C D)

/-- The comparison of the two sides of a left triangle. -/
def leftTriangleIso (A B₁ : B) :
    (M.tensorAssociator).assocApp M.unit A B₁ ≫ (M.tensorUnit).lApp
    ((M.tensorAssociator).tensorObj A B₁) ≅
      (M.tensorAssociator).tensorHom ((M.tensorUnit).lApp A) (𝟙 B₁) :=
  K.toCompanions.comparison _ _ (M.left_triangle_app A B₁)

/-- The comparison of the two sides of a left triangle is canonical. -/
instance isCanonical_leftTriangleIso (A B₁ : B) :
    K.toCompanions.IsCanonical (M.leftTriangleIso A B₁).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.left_triangle_app A B₁)

/-- The comparison of the two sides of a middle triangle. -/
def middleTriangleIso (A B₁ : B) :
    (M.tensorAssociator).assocApp A M.unit B₁ ≫ (M.tensorAssociator).tensorHom (𝟙 A)
    ((M.tensorUnit).lApp B₁) ≅
      (M.tensorAssociator).tensorHom ((M.tensorUnit).rApp A) (𝟙 B₁) :=
  K.toCompanions.comparison _ _ (M.middle_triangle_app A B₁)

/-- The comparison of the two sides of a middle triangle is canonical. -/
instance isCanonical_middleTriangleIso (A B₁ : B) :
    K.toCompanions.IsCanonical (M.middleTriangleIso A B₁).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.middle_triangle_app A B₁)

/-- The comparison of the two sides of a right triangle. -/
def rightTriangleIso (A B₁ : B) :
    (M.tensorAssociator).assocApp A B₁ M.unit ≫ (M.tensorAssociator).tensorHom (𝟙 A)
    ((M.tensorUnit).rApp B₁) ≅
      (M.tensorUnit).rApp ((M.tensorAssociator).tensorObj A B₁) :=
  K.toCompanions.comparison _ _ (M.right_triangle_app A B₁)

/-- The comparison of the two sides of a right triangle is canonical. -/
instance isCanonical_rightTriangleIso (A B₁ : B) :
    K.toCompanions.IsCanonical (M.rightTriangleIso A B₁).hom :=
  Companions.isCanonical_comparison K.toCompanions _ _ (M.right_triangle_app A B₁)

/-- The pentagonator: the comparison of the two markings. -/
def pentagonator : Pentagonator (M.tensorAssociator) where
  app := M.pentagonIso
  naturality {A B₁ C D A' B₁' C' D'} f g h k := by
    have hs :=
      (isSquare_tensor K (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((f ×ₘ g) ×ₘ h)))
          (K.toCompanions.isSquare_idNat k)).paste
        ((K.toCompanions.isSquare_cell
            (M.assoc.hom.isOver ((f ×ₘ K.tensor.map (g ×ₘ h)) ×ₘ k))).paste
          (isSquare_tensor K (K.toCompanions.isSquare_idNat f)
            (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((g ×ₘ h) ×ₘ k)))))
    have ht := (K.toCompanions.isSquare_cell
          (M.assoc.hom.isOver ((K.tensor.map (f ×ₘ g) ×ₘ h) ×ₘ k))).paste
        (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((f ×ₘ g) ×ₘ K.tensor.map (h ×ₘ k))))
    exact (hs.congr (M.pentagon_core f g h k)).modification ht _ _
      (hμ := M.isCanonical_pentagonIso A B₁ C D)
      (hμ' := M.isCanonical_pentagonIso A' B₁' C' D')

/-- A component of the pentagonator is canonical. -/
instance isCanonical_pentagonator (A B₁ C D : B) :
    K.toCompanions.IsCanonical ((M.pentagonator).app A B₁ C D).hom :=
  M.isCanonical_pentagonIso A B₁ C D

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The associahedron. -/
theorem associahedron : (M.pentagonator).Associahedron := by
  intro A B₁ C D E
  simp only [TensorAssociator.tensorIso3]
  exact Companions.IsCanonical.eq (K := K.toCompanions) _ _

/-- The 2-unitors: the comparisons of the markings. -/
def twoUnitors : TwoUnitors (M.tensorUnit) :=
  TwoUnitors.ofInverse
    (leftApp := M.leftTriangleIso)
    (left_naturality := fun {A B₁ A' B₁'} f g => by
      have hs := (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((𝟙 M.unit ×ₘ f) ×ₘ g))).paste
        (K.toCompanions.isSquare_cell (M.left.hom.isOver (K.tensor.map (f ×ₘ g))))
      exact (hs.congr (M.left_triangle_core f g)).modification (isSquare_tensor K
        (K.toCompanions.isSquare_cell (M.left.hom.isOver f)) (K.toCompanions.isSquare_idNat g)) _ _
        (hμ := M.isCanonical_leftTriangleIso A B₁)
        (hμ' := M.isCanonical_leftTriangleIso A' B₁'))
    (middleApp := M.middleTriangleIso)
    (middle_naturality := fun {A B₁ A' B₁'} f g => by
      have hs := (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((f ×ₘ 𝟙 M.unit) ×ₘ g))).paste
        (isSquare_tensor K (K.toCompanions.isSquare_idNat f)
          (K.toCompanions.isSquare_cell (M.left.hom.isOver g)))
      exact (hs.congr (M.middle_triangle_core f g)).modification (isSquare_tensor K
        (K.toCompanions.isSquare_cell (M.right.hom.isOver f)) (K.toCompanions.isSquare_idNat g)) _ _
        (hμ := M.isCanonical_middleTriangleIso A B₁)
        (hμ' := M.isCanonical_middleTriangleIso A' B₁'))
    (rightApp := M.rightTriangleIso)
    (right_naturality := fun {A B₁ A' B₁'} f g => by
      have hs := (K.toCompanions.isSquare_cell (M.assoc.hom.isOver ((f ×ₘ g) ×ₘ 𝟙 M.unit))).paste
        (isSquare_tensor K (K.toCompanions.isSquare_idNat f)
          (K.toCompanions.isSquare_cell (M.right.hom.isOver g)))
      exact (hs.congr (M.right_triangle_core f g)).modification
        (K.toCompanions.isSquare_cell (M.right.hom.isOver (K.tensor.map (f ×ₘ g)))) _ _
        (hμ := M.isCanonical_rightTriangleIso A B₁)
        (hμ' := M.isCanonical_rightTriangleIso A' B₁'))

/-- A component of the left 2-unitor is canonical. -/
instance isCanonical_leftApp (A B₁ : B) : K.toCompanions.IsCanonical
    ((M.twoUnitors).leftApp A B₁).hom :=
  M.isCanonical_leftTriangleIso A B₁

/-- A component of the middle 2-unitor is canonical. -/
instance isCanonical_middleApp (A B₁ : B) :
    K.toCompanions.IsCanonical ((M.twoUnitors).middleApp A B₁).hom :=
  M.isCanonical_middleTriangleIso A B₁

/-- A component of the right 2-unitor is canonical. -/
instance isCanonical_rightApp (A B₁ : B) : K.toCompanions.IsCanonical
    ((M.twoUnitors).rightApp A B₁).hom :=
  M.isCanonical_rightTriangleIso A B₁

set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- The monoidal bicategory of the data. -/
def toMonoidalBicategory : MonoidalBicategory B where
  toTensorAssociator := M.tensorAssociator
  pentagonator := M.pentagonator
  associahedron := M.associahedron
  tensorUnit := M.tensorUnit
  twoUnitors := M.twoUnitors
  unitPrism₂ _ _ _ := Companions.IsCanonical.eq (K := K.toCompanions) _ _
  unitPrism₃ _ _ _ := Companions.IsCanonical.eq (K := K.toCompanions) _ _

end MonoidalCompanions

end CategoryTheory.Bicategory
