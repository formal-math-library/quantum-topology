/-
Composites of circle operations beside further circles.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Generated

/-!
# Composites of circle operations beside further circles

Lists of circles multiply by concatenation. A composite of operations of circles tensored with
further circles on either side is again such a composite.

## Main definitions

* `CobordismLow.FramedFrobenius.legsAppend`: the product of two lists of circles.

## Main results

* `CobordismLow.FramedFrobenius.Generated.append_left`, `Generated.append_right`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-- The product of two lists of circles is that of their concatenation. -/
def legsAppend : ∀ ps rs : List ℤ, F.legsObj ps ⊗ F.legsObj rs ≅ F.legsObj (ps ++ rs)
  | [], rs => λ_ (F.legsObj rs)
  | p :: ps, rs => α_ _ _ _ ≪≫ whiskerLeftIso (F.X p) (legsAppend ps rs)

variable {F}

omit [SymmetricCategory C] in
/-- An operation of the first legs with further circles behind is one on the longer list. -/
theorem legsAppend_conj_whiskerRight {A B : C} (op : A ⟶ B) {P R Q : C} (e : P ⊗ R ≅ Q) :
    (A ◁ e.inv) ≫ (α_ A P R).inv ≫ op ▷ P ▷ R ≫ (α_ B P R).hom ≫ B ◁ e.hom = op ▷ Q := by
  rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange,
    ← whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Exchanges with further circles behind are exchanges. -/
theorem Swaps.append_right {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) (rs : List ℤ) :
    F.Swaps (ps ++ rs) (qs ++ rs)
      ((F.legsAppend ps rs).inv ≫ g ▷ F.legsObj rs ≫ (F.legsAppend qs rs).hom) := by
  induction hg with
  | refl ps =>
    rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    exact .refl _
  | head p q ps =>
    have e : (F.legsAppend (p :: q :: ps) rs).inv ≫ tensorCrossing _ _ _ ▷ F.legsObj rs ≫
        (F.legsAppend (q :: p :: ps) rs).hom =
          tensorCrossing (F.X p) (F.X q) (F.legsObj (ps ++ rs)) := by
      conv_rhs => rw [tensorCrossing,
        ← legsAppend_conj_whiskerRight (β_ (F.X p) (F.X q)).hom (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append, tensorCrossing]
      monoidal
    exact e ▸ Swaps.head p q (ps ++ rs)
  | @lift p ps qs g _ ih =>
    have e : (F.legsAppend (p :: ps) rs).inv ≫ (F.X p ◁ g) ▷ F.legsObj rs ≫
        (F.legsAppend (p :: qs) rs).hom =
          F.X p ◁ ((F.legsAppend ps rs).inv ≫ g ▷ F.legsObj rs ≫
            (F.legsAppend qs rs).hom) := by
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ ih.lift p
  | @comp ps qs qs' g g' _ _ ih ih' =>
    have e : (F.legsAppend ps rs).inv ≫ (g ≫ g') ▷ F.legsObj rs ≫ (F.legsAppend qs' rs).hom =
        ((F.legsAppend ps rs).inv ≫ g ▷ F.legsObj rs ≫ (F.legsAppend qs rs).hom) ≫
          (F.legsAppend qs rs).inv ≫ g' ▷ F.legsObj rs ≫ (F.legsAppend qs' rs).hom := by
      simp
    exact e ▸ ih.comp ih'

/-- A composite of operations with further circles behind is one. -/
theorem Generated.append_right {ps qs : List ℤ} {g} (hg : F.Generated ps qs g) (rs : List ℤ) :
    F.Generated (ps ++ rs) (qs ++ rs)
      ((F.legsAppend ps rs).inv ≫ g ▷ F.legsObj rs ≫ (F.legsAppend qs rs).hom) := by
  induction hg with
  | swaps hg => exact .swaps (hg.append_right rs)
  | spin p n ps =>
    have e : (F.legsAppend (p :: ps) rs).inv ≫ F.spin p n ▷ F.legsObj ps ▷ F.legsObj rs ≫
        (F.legsAppend (p :: ps) rs).hom = F.spin p n ▷ F.legsObj (ps ++ rs) := by
      conv_rhs => rw [← legsAppend_conj_whiskerRight (F.spin p n) (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ Generated.spin p n (ps ++ rs)
  | @mul p q s h ps =>
    have e : (F.legsAppend (p :: q :: ps) rs).inv ≫
        ((α_ _ _ _).inv ≫ F.mul h ▷ F.legsObj ps) ▷ F.legsObj rs ≫
          (F.legsAppend (s :: ps) rs).hom = (α_ _ _ _).inv ≫ F.mul h ▷ F.legsObj (ps ++ rs) := by
      conv_rhs => rw [← legsAppend_conj_whiskerRight (F.mul h) (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ Generated.mul h (ps ++ rs)
  | @split s i j p h h' ps =>
    have e : (F.legsAppend (s :: ps) rs).inv ≫
        (F.splitting h h' ▷ F.legsObj ps ≫ (α_ _ _ _).hom) ▷ F.legsObj rs ≫
          (F.legsAppend (p :: j :: ps) rs).hom =
        F.splitting h h' ▷ F.legsObj (ps ++ rs) ≫ (α_ _ _ _).hom := by
      conv_rhs => rw [← legsAppend_conj_whiskerRight (F.splitting h h') (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ Generated.split h h' (ps ++ rs)
  | one ps =>
    have e : (F.legsAppend ps rs).inv ≫
        ((λ_ _).inv ≫ F.one ▷ F.legsObj ps) ▷ F.legsObj rs ≫ (F.legsAppend (0 :: ps) rs).hom =
        (λ_ _).inv ≫ F.one ▷ F.legsObj (ps ++ rs) := by
      conv_rhs => rw [← legsAppend_conj_whiskerRight F.one (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_hom, whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ Generated.one (ps ++ rs)
  | counit ps =>
    have e : (F.legsAppend (2 :: ps) rs).inv ≫
        (F.counit ▷ F.legsObj ps ≫ (λ_ _).hom) ▷ F.legsObj rs ≫ (F.legsAppend ps rs).hom =
        F.counit ▷ F.legsObj (ps ++ rs) ≫ (λ_ _).hom := by
      conv_rhs => rw [← legsAppend_conj_whiskerRight F.counit (F.legsAppend ps rs)]
      simp only [legsAppend, Iso.trans_inv, whiskerLeftIso_inv, List.cons_append]
      monoidal
    exact e ▸ Generated.counit (ps ++ rs)
  | @comp ps qs qs' g g' _ _ ih ih' =>
    have e : (F.legsAppend ps rs).inv ≫ (g ≫ g') ▷ F.legsObj rs ≫ (F.legsAppend qs' rs).hom =
        ((F.legsAppend ps rs).inv ≫ g ▷ F.legsObj rs ≫ (F.legsAppend qs rs).hom) ≫
          (F.legsAppend qs rs).inv ≫ g' ▷ F.legsObj rs ≫ (F.legsAppend qs' rs).hom := by
      simp
    exact e ▸ ih.comp ih'

/-- A composite of operations with further circles in front is one. -/
theorem Generated.append_left : ∀ (rs : List ℤ) {ps qs : List ℤ} {g} (_ : F.Generated ps qs g),
    F.Generated (rs ++ ps) (rs ++ qs)
      ((F.legsAppend rs ps).inv ≫ F.legsObj rs ◁ g ≫ (F.legsAppend rs qs).hom)
  | [], ps, qs, g, hg => by
    simpa [legsAppend] using hg
  | r :: rs, ps, qs, g, hg => by
    have e : (F.legsAppend (r :: rs) ps).inv ≫ (F.X r ⊗ F.legsObj rs) ◁ g ≫
        (F.legsAppend (r :: rs) qs).hom =
        F.X r ◁ ((F.legsAppend rs ps).inv ≫ F.legsObj rs ◁ g ≫ (F.legsAppend rs qs).hom) := by
      simp only [legsAppend, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv,
        whiskerLeftIso_hom, List.cons_append]
      monoidal
    exact e ▸ (Generated.append_left rs hg).lift r

end CobordismLow.FramedFrobenius
