/-
Inverse associators over inverse associators along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverPasting
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Adjoints over adjoints

If `l` lies over `l₁` and both have right adjoints, the mate of the square is a square under
which the right adjoints, the units and the counits correspond (`Pseudofunctor.mateOver`).  For
the associators this gives the squares `ωInvSquareAt` and, along a homomorphism that is an
equivalence on every category of 1-cells, shows that the naturality cells of the inverse
associators lie over one another (`overCell_assocInvNat`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : A ⥤ᵖ D) {p p' : D} {P P' : A} {e : p ⟶ F.obj P} {e' : p' ⟶ F.obj P'}
  {l₁ : p ⟶ p'} {r₁ : p' ⟶ p} {l : P ⟶ P'} {r : P' ⟶ P}

/-- The square of right adjoints that is the mate of a square of left adjoints. -/
def mateOver (η : 𝟙 P ≅ l ≫ r) (ε₁ : r₁ ≫ l₁ ≅ 𝟙 p') (n : l₁ ≫ e' ≅ e ≫ F.map l) :
    r₁ ≫ e ≅ e' ≫ F.map r :=
  Bicategory.mateSquare (F.mapUnitIso η) ε₁ n

variable {F}

/-- Under a square and its mate counits lie over counits. -/
theorem overCell_counit {η : 𝟙 P ≅ l ≫ r} {ε : r ≫ l ≅ 𝟙 P'} {ε₁ : r₁ ≫ l₁ ≅ 𝟙 p'}
    (adj : Bicategory.Adjunction l r) (hu : adj.unit = η.hom) (hc : adj.counit = ε.hom)
    (n : l₁ ≫ e' ≅ e ≫ F.map l) :
    F.OverCell (F.compOver (F.mateOver η ε₁ n) n) (F.idOver e') ε₁.hom ε.hom := by
  refine OverCell.of_legsComm_id (mateSquare_sqVPaste (F.mapUnitIso η) (F.mapCounitIso ε) ?_ ε₁ n)
    (by simp [Pseudofunctor.mapCounitIso])
  have h := (F.mapAdjunction adj).left_triangle
  simpa [Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso, Pseudofunctor.mapAdjunction,
    hu, hc] using h

/-- Under a square and its mate units lie over units. -/
theorem overCell_unit {η : 𝟙 P ≅ l ≫ r} {η₁ : 𝟙 p ≅ l₁ ≫ r₁} {ε₁ : r₁ ≫ l₁ ≅ 𝟙 p'}
    (adj : Bicategory.Adjunction l₁ r₁) (hu : adj.unit = η₁.hom) (hc : adj.counit = ε₁.hom)
    (n : l₁ ≫ e' ≅ e ≫ F.map l) :
    F.OverCell (F.idOver e) (F.compOver n (F.mateOver η ε₁ n)) η₁.hom η.hom := by
  refine OverCell.of_legsComm_id' (core_mate_unitSquare (F.mapUnitIso η) ε₁ η₁ ?_ n)
    (by simp [Pseudofunctor.mapUnitIso])
  have h := adj.left_triangle
  rw [hu, hc] at h
  exact h

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory

/-- A square is determined by its pasting with an invertible square that is followed by an
equivalence. -/
theorem pasteNat_left_cancel {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c a' b' c' : B}
    {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c}
    {y' : b' ⟶ c'} {r : c' ⟶ b'} (η : y' ≫ r ≅ 𝟙 b') {n n' : u ≫ x' ≅ x ≫ v}
    (m : v ≫ y' ≅ y ≫ w) (h : (pasteNat n m).hom = (pasteNat n' m).hom) : n = n' := by
  refine Iso.ext (eq_of_whiskerRight η ?_)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cancel_epi] at h
  exact (cancel_mono _).1 h

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {p q r p' q' r' : M'} {P Q R P' Q' R' : M}
  {i : p ⟶ H.obj P} {j : q ⟶ H.obj Q} {k : r ⟶ H.obj R}
  {i' : p' ⟶ H.obj P'} {j' : q' ⟶ H.obj Q'} {k' : r' ⟶ H.obj R'}
  {u : p ⟶ p'} {v : q ⟶ q'} {w : r ⟶ r'} {f : P ⟶ P'} {g : Q ⟶ Q'} {h : R ⟶ R'}

variable (i j k) in
/-- The square of inverse associators along three 1-cells, the mate of that of associators. -/
def ωInvSquareAt :
    S'.assocInvApp p q r ≫ H.tensorEnd (H.tensorEnd i j) k ≅
      H.tensorEnd i (H.tensorEnd j k) ≫ H.map (S.assocInvApp P Q R) :=
  H.toPseudofunctor.mateOver (S.assocUnitIso P Q R) (S'.assocCounitIso p q r)
    (H.ωSquareAt i j k)

/-- The counit of the associator lies over the counit of the associator. -/
theorem overCell_assocCounit :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt i j k) (H.ωSquareAt i j k))
      (H.toPseudofunctor.idOver (H.tensorEnd i (H.tensorEnd j k)))
      (S'.assocCounitIso p q r).hom (S.assocCounitIso P Q R).hom :=
  Pseudofunctor.overCell_counit (S.assocAdjunction P Q R) rfl rfl _

/-- The unit of the associator lies over the unit of the associator. -/
theorem overCell_assocUnit :
    H.toPseudofunctor.OverCell (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd i j) k))
      (H.toPseudofunctor.compOver (H.ωSquareAt i j k) (ωInvSquareAt i j k))
      (S'.assocUnitIso p q r).hom (S.assocUnitIso P Q R).hom :=
  Pseudofunctor.overCell_unit (S'.assocAdjunction p q r) rfl rfl _

variable [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- The naturality cells of the inverse associator lie over those of the inverse associator. -/
theorem overCell_assocInvNat
    (he : Bicategory.IsEquivalence (H.tensorEnd i (H.tensorEnd j k)))
    (nu : u ≫ i' ≅ i ≫ H.map f) (nv : v ≫ j' ≅ j ≫ H.map g) (nw : w ≫ k' ≅ k ≫ H.map h) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare nu (H.tensorSquare nv nw))
        (ωInvSquareAt i' j' k'))
      (H.toPseudofunctor.compOver (ωInvSquareAt i j k)
        (H.tensorSquare (H.tensorSquare nu nv) nw))
      (S'.assocInvNat u v w).hom (S.assocInvNat f g h).hom := by
  let s := H.toPseudofunctor.reflect₂Iso he
    (H.toPseudofunctor.compOver (H.tensorSquare nu (H.tensorSquare nv nw))
      (ωInvSquareAt i' j' k'))
    (H.toPseudofunctor.compOver (ωInvSquareAt i j k)
      (H.tensorSquare (H.tensorSquare nu nv) nw)) (S'.assocInvNat u v w)
  have hs := H.toPseudofunctor.overCell_reflect₂ he
    (H.toPseudofunctor.compOver (H.tensorSquare nu (H.tensorSquare nv nw))
      (ωInvSquareAt i' j' k'))
    (H.toPseudofunctor.compOver (ωInvSquareAt i j k)
      (H.tensorSquare (H.tensorSquare nu nv) nw)) (S'.assocInvNat u v w).hom
  have h₁ : SquareComm (pasteNat s (S.assocNat f g h))
      (idNat (S.tensorHom f (S.tensorHom g h)))
      (S.assocCounitIso P Q R).hom (S.assocCounitIso P' Q' R').hom :=
    Pseudofunctor.OverCell.squareComm he
      (Pseudofunctor.OverCell.pasteNat (N := s) hs (overCell_assocNat nu nv nw))
      (Pseudofunctor.OverCell.idNat (H.tensorSquare nu (H.tensorSquare nv nw)))
      overCell_assocCounit overCell_assocCounit
      (S'.associator.counit.hom.as.naturality ((u ×ₘ v) ×ₘ w))
  have h₂ : SquareComm (pasteNat (S.assocInvNat f g h) (S.assocNat f g h))
      (idNat (S.tensorHom f (S.tensorHom g h)))
      (S.assocCounitIso P Q R).hom (S.assocCounitIso P' Q' R').hom :=
    S.associator.counit.hom.as.naturality ((f ×ₘ g) ×ₘ h)
  have hp := (cancel_mono _).1 (Eq.trans (Eq.symm h₁) h₂)
  have e : s = S.assocInvNat f g h :=
    pasteNat_left_cancel (S.assocUnitIso P' Q' R').symm _ hp
  rw [← e]
  exact hs

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
