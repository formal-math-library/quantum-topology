import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Dual
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.CoevEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# Completing a fully dualizable object

A fully dualizable object has a dual pair whose cusps satisfy the swallowtail equation on the
coevaluation and whose evaluation has a chosen left and a chosen right adjoint.

## Main results

* `CobordismLow.exists_cusp_swallowtail`: a cusp on an object determines one on its dual.
* `CobordismLow.exists_cusps_and_adjoints`: fully dualizable objects have such data.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData

universe w v u

/-- The composite on a coevaluation which creates a zigzag on the first object and then cancels
one on the second. -/
abbrev swallowtailCell {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryData B]
    {a b : B} (e : tensorObj a b ⟶ unit) (c : unit ⟶ tensorObj b a)
    (p : 𝟙 a ⟶ zigzagFst e c) (q : zigzagSnd e c ⟶ 𝟙 b) : c ⟶ c :=
  (ρ_ c).inv ≫ c ◁ ((tensorId b a).inv ≫ tensorHom₂ (𝟙 (𝟙 b)) p) ≫ (zigzagCoevIso e c).hom ≫
    c ◁ (tensorHom₂ q (𝟙 (𝟙 a)) ≫ (tensorId b a).hom) ≫ (ρ_ c).hom

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A coevaluation bends endomorphisms of the dual into 1-morphisms from the unit. -/
abbrev dualBend {X : B} (d : DualData X) :
    (d.dual ⟶ d.dual) ⥤ ((unit : B) ⟶ tensorObj d.dual X) where
  obj x := d.coev ≫ tensorHom x (𝟙 X)
  map η := d.coev ◁ tensorHom₂ η (𝟙 (𝟙 X))
  map_id x := by rw [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id]
  map_comp η θ := by
    rw [← Bicategory.whiskerLeft_comp, ← HomFunctor.tensorHom₂_comp, Category.id_comp]

/-- Bending endomorphisms of a dual with the coevaluation is an equivalence. -/
theorem isEquivalence_dualBend {X : B} (d : DualData X) : (dualBend d).IsEquivalence := by
  let β := braiding d.dual X
  let β' := braiding X d.dual
  let e : d.turn.coevTensor d.dual ⋙ postcomp (unit : B) β' ≅ dualBend d :=
    NatIso.ofComponents
      (fun x => α_ (d.coev ≫ β) (tensorHom (𝟙 X) x) β' ≪≫
        whiskerLeftIso (d.coev ≫ β) (braidingNat (𝟙 X) x) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (Bord2.coevBraidTwice d.coev).symm (tensorHom x (𝟙 X)))
      fun {x y} η => by
        have n := SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (𝟙 (𝟙 X)) η
        change ((d.coev ≫ β) ◁ tensorHom₂ (𝟙 (𝟙 X)) η) ▷ β' ≫
            ((α_ (d.coev ≫ β) (tensorHom (𝟙 X) y) _).hom ≫
              (d.coev ≫ β) ◁ (braidingNat (𝟙 X) y).hom ≫
                (α_ (d.coev ≫ β) _ (tensorHom y (𝟙 X))).inv ≫
                  (Bord2.coevBraidTwice d.coev).inv ▷ tensorHom y (𝟙 X)) =
          ((α_ (d.coev ≫ β) (tensorHom (𝟙 X) x) _).hom ≫
              (d.coev ≫ β) ◁ (braidingNat (𝟙 X) x).hom ≫
                (α_ (d.coev ≫ β) _ (tensorHom x (𝟙 X))).inv ≫
                  (Bord2.coevBraidTwice d.coev).inv ▷ tensorHom x (𝟙 X)) ≫
            d.coev ◁ tensorHom₂ η (𝟙 (𝟙 X))
        generalize Bord2.coevBraidTwice d.coev = i
        simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Bicategory.whiskerLeft_comp_assoc, n]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
        rw [← whisker_exchange]
        bicategory
  have := d.turn.isEquivalence_coevTensor d.dual
  have := HomFunctor.isEquivalence_postcomp (unit : B)
    (SymmetricMonoidalBicategoryData.braidingInverse X d.dual)
  exact Functor.isEquivalence_of_iso e

/-- The swallowtail composite on the coevaluation of a pair of cusps, beginning on the object. -/
abbrev coevSwallowtail {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj b a}
    (p : zigzagFst e c ≅ 𝟙 a) (q : zigzagSnd e c ≅ 𝟙 b) : c ⟶ c :=
  swallowtailCell e c p.inv q.hom

/-- The swallowtail composite on the coevaluation of a pair of cusps, beginning on the dual. -/
abbrev coevSwallowtailRev {a b : B} {e : tensorObj a b ⟶ unit} {c : unit ⟶ tensorObj b a}
    (p : zigzagFst e c ≅ 𝟙 a) (q : zigzagSnd e c ≅ 𝟙 b) : c ⟶ c :=
  (ρ_ c).inv ≫ c ◁ ((tensorId b a).inv ≫ tensorHom₂ q.inv (𝟙 (𝟙 a))) ≫
    (zigzagCoevIso e c).inv ≫ c ◁ (tensorHom₂ (𝟙 (𝟙 b)) p.hom ≫ (tensorId b a).hom) ≫ (ρ_ c).hom

/-- A cusp on an object determines one on its dual making both swallowtails trivial. -/
theorem exists_cusp_swallowtail {X : B} (d : DualData X) (p : zigzagFst d.ev d.coev ≅ 𝟙 X) :
    ∃ q : zigzagSnd d.ev d.coev ≅ 𝟙 d.dual,
      coevSwallowtail p q = 𝟙 d.coev ∧ coevSwallowtailRev p q = 𝟙 d.coev := by
  have := isEquivalence_dualBend d
  let w : (dualBend d).obj (zigzagSnd d.ev d.coev) ≅ (dualBend d).obj (𝟙 d.dual) :=
    (zigzagCoevIso d.ev d.coev).symm ≪≫ whiskerLeftIso d.coev (tensorIso (Iso.refl (𝟙 d.dual)) p)
  have h₁ : d.coev ◁ tensorHom₂ ((dualBend d).preimageIso w).hom (𝟙 (𝟙 X)) =
      (zigzagCoevIso d.ev d.coev).inv ≫ d.coev ◁ tensorHom₂ (𝟙 (𝟙 d.dual)) p.hom :=
    (dualBend d).map_preimage w.hom
  have h₂ : d.coev ◁ tensorHom₂ ((dualBend d).preimageIso w).inv (𝟙 (𝟙 X)) =
      d.coev ◁ tensorHom₂ (𝟙 (𝟙 d.dual)) p.inv ≫ (zigzagCoevIso d.ev d.coev).hom :=
    (dualBend d).map_preimage w.inv
  have h₃ : tensorHom₂ (𝟙 (𝟙 d.dual)) p.inv ≫ tensorHom₂ (𝟙 (𝟙 d.dual)) p.hom =
      𝟙 (tensorHom (𝟙 d.dual) (𝟙 X)) := by
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id, p.inv_hom_id, HomFunctor.tensorHom₂_id]
  refine ⟨(dualBend d).preimageIso w, ?_, ?_⟩ <;>
    dsimp only [coevSwallowtail, swallowtailCell, coevSwallowtailRev] <;>
    simp only [Bicategory.whiskerLeft_comp, Category.assoc, h₁, h₂, Iso.hom_inv_id_assoc] <;>
    rw [← Bicategory.whiskerLeft_comp_assoc _ (tensorHom₂ (𝟙 (𝟙 d.dual)) p.inv), h₃] <;> simp

/-- A fully dualizable object has cusps satisfying the swallowtails and adjoints on both sides of
the evaluation. -/
theorem exists_cusps_and_adjoints {X : B} (h : Canon.IsFullyDualizableObject X) :
    ∃ (d : DualData X) (p : zigzagFst d.ev d.coev ≅ 𝟙 X)
      (q : zigzagSnd d.ev d.coev ≅ 𝟙 d.dual) (l r : (unit : B) ⟶ tensorObj X d.dual),
      Nonempty (l ⊣ d.ev) ∧ Nonempty (d.ev ⊣ r) ∧
        coevSwallowtail p q = 𝟙 d.coev ∧ coevSwallowtailRev p q = 𝟙 d.coev := by
  obtain ⟨d, _, he, -, hW⟩ := h
  obtain ⟨⟨r, hr, -⟩, ⟨l, hl, -⟩⟩ := hW d.ev he
  obtain ⟨p⟩ := d.zigzag
  obtain ⟨q, hq, hq'⟩ := exists_cusp_swallowtail d p
  exact ⟨d, p, q, l, r, hl, hr, hq, hq'⟩

/-- With adjoints on both sides of the evaluation of a dual, the evaluation, the coevaluation and
both adjoints of the evaluation have right adjoints. -/
theorem isLeftAdjoint_of_dualData {X : B} (d : DualData X)
    {l r : (unit : B) ⟶ tensorObj X d.dual} (adjL : l ⊣ d.ev) (adjR : d.ev ⊣ r) :
    IsLeftAdjoint d.ev ∧ IsLeftAdjoint d.coev ∧ IsLeftAdjoint l ∧ IsLeftAdjoint r := by
  obtain ⟨W, he, hc, hW⟩ :=
    d.exists_adjointable_class (IsRightAdjoint.mk adjL) (IsLeftAdjoint.mk adjR)
  obtain ⟨⟨c', ⟨adjc⟩, -⟩, -⟩ := hW d.coev hc
  obtain ⟨⟨r', ⟨adjr⟩, hr'⟩, -⟩ := hW d.ev he
  obtain ⟨⟨r'', ⟨adjr'⟩, -⟩, -⟩ := hW r' hr'
  exact ⟨IsLeftAdjoint.mk adjR, IsLeftAdjoint.mk adjc, IsLeftAdjoint.mk adjL,
    IsLeftAdjoint.mk
      (BicatAdjunction.ofIsoLeft adjr' (conjugateIsoEquiv adjr adjR (Iso.refl d.ev)))⟩

end CobordismLow
