import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.SquareRestriction
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Chains of modifications of bundles on a scheme

The data that the sources give for a chain of modifications: bundles `E_0`, …, `E_m` on one scheme
and isomorphisms of successive ones on open parts of it.  On the disc around a tuple of points this
is a point of the convolution local Hecke stack, on the curve with `E_0` trivial one of the
convolution Grassmannian.

## Main definitions and results

* `LanglandsStatement.ChainPoint.Modifications`: the groupoid of these data.
* `LanglandsStatement.ChainPoint.Modifications.restrictFrom`: their inverse image for a given `E_0`.
* `LanglandsStatement.ChainPoint.Modifications.isEquivalence_restrictFrom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor

namespace LanglandsStatement.ChainPoint

variable {B : Scheme.{u}} {Y D : Over B} {m : ℕ} {U V : Fin m → Over B} {o : ∀ i, U i ⟶ Y}
  {w : ∀ i, V i ⟶ D} {G : Over B} [GrpObj G]

/-- **The data of a chain of modifications** on `Y`: torsors `E_0`, …, `E_m` on `Y` and, for every
step `i`, an isomorphism of the torsors before and after it on the part `U i` of `Y`. -/
structure Modifications (o : ∀ i, U i ⟶ Y) (G : Over B) [GrpObj G] where
  /-- The bundles. -/
  bundle (j : Fin (m + 1)) : SchemeTorsor G Y
  /-- The modifications. -/
  modification (i : Fin m) :
    (bundle i.castSucc).pullback (o i) ≅ (bundle i.succ).pullback (o i)

namespace Modifications

/-- Morphisms are isomorphisms of all bundles that commute with the modifications. -/
instance : Category (Modifications o G) where
  Hom E E' := {f : ∀ j, E.bundle j ≅ E'.bundle j // ∀ i,
    E.modification i ≪≫ pullbackMapIso _ (f i.succ) =
      pullbackMapIso _ (f i.castSucc) ≪≫ E'.modification i}
  id E := ⟨fun j => Iso.refl _, fun i => by
    rw [pullbackMapIso, pullbackMapIso, Functor.mapIso_refl, Functor.mapIso_refl]
    exact (Iso.trans_refl _).trans (Iso.refl_trans _).symm⟩
  comp f g := ⟨fun j => f.1 j ≪≫ g.1 j, fun i => by
    rw [pullbackMapIso, pullbackMapIso, Functor.mapIso_trans, Functor.mapIso_trans]
    exact (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) (f.2 i)).trans
      ((Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) (g.2 i)).trans
        (Iso.trans_assoc _ _ _).symm)))⟩
  id_comp f := Subtype.ext (funext fun j => Iso.refl_trans _)
  comp_id f := Subtype.ext (funext fun j => Iso.trans_refl _)
  assoc f g h := Subtype.ext (funext fun j => Iso.trans_assoc _ _ _)

/-- Isomorphisms of all bundles that commute with the modifications are an isomorphism. -/
def isoMk {E E' : Modifications o G} (f : ∀ j, E.bundle j ≅ E'.bundle j)
    (hf : ∀ i, E.modification i ≪≫ pullbackMapIso _ (f i.succ) =
      pullbackMapIso _ (f i.castSucc) ≪≫ E'.modification i) : E ≅ E' where
  hom := ⟨f, hf⟩
  inv := ⟨fun j => (f j).symm, fun i => by
    have h : E'.modification i = (pullbackMapIso _ (f i.castSucc)).symm ≪≫
        E.modification i ≪≫ pullbackMapIso _ (f i.succ) := by
      rw [hf i, Iso.symm_self_id_assoc]
    refine (congrArg (· ≪≫ (pullbackMapIso _ (f i.succ)).symm) h).trans ?_
    exact (Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) ((Iso.trans_assoc _ _ _).trans
      ((congrArg (_ ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl _))))⟩
  hom_inv_id := Subtype.ext (funext fun j => Iso.self_symm_id _)
  inv_hom_id := Subtype.ext (funext fun j => Iso.symm_self_id _)

variable (o G) in
/-- The first bundle `E_0`. -/
def start : Modifications o G ⥤ SchemeTorsor G Y where
  obj E := E.bundle 0
  map f := (f.1 0).hom

section Restrict

variable (g : D ⟶ Y) (h : ∀ i, V i ⟶ U i) (e : ∀ i, h i ≫ o i = w i ≫ g)

/-- The inverse image of chains of modifications along a map of schemes and of their parts. -/
def restrict : Modifications o G ⥤ Modifications w G where
  obj E :=
    { bundle j := (E.bundle j).pullback g
      modification i := restrictIsoAlong (e i) (E.modification i) }
  map f := ⟨fun j => pullbackMapIso g (f.1 j), fun i => restrictIsoAlong_comm (e i) _ _ _ _ (f.2 i)⟩
  map_id _ := Subtype.ext (funext fun _ => Functor.mapIso_refl _ _)
  map_comp _ _ := Subtype.ext (funext fun _ => Functor.mapIso_trans _ _ _)

/-- The inverse image of chains of modifications whose first bundle is identified with `P`. -/
def restrictFrom (P : SchemeTorsor G Y) :
    CostructuredArrow (start o G) P ⥤ CostructuredArrow (start w G) (P.pullback g) :=
  CostructuredArrow.map₂ (F := restrict g h e) (G := pullbackFunctor g) (𝟙 _) (𝟙 _)

end Restrict

variable {g : D ⟶ Y} {h : ∀ i, V i ⟶ U i} {e : ∀ i, h i ≫ o i = w i ≫ g}

/-- The identification of the first bundle of an inverse image is the inverse image. -/
theorem restrictFrom_obj_hom (P : SchemeTorsor G Y) (A : CostructuredArrow (start o G) P) :
    ((restrictFrom g h e P).obj A).hom = (pullbackFunctor g).map A.hom :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- Isomorphisms are determined by those of the first bundles. -/
theorem hom_ext_of_zero (H : ∀ i, ExtendsModifications (e i) G) {E E' : Modifications o G}
    {f f' : E ⟶ E'} (h₀ : f.1 0 = f'.1 0) : f = f' := by
  refine Subtype.ext (funext fun j => ?_)
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    refine (H i).iso_ext _ _ ?_
    have h₁ := f.2 i
    rw [ih, ← f'.2 i] at h₁
    exact Iso.ext ((cancel_epi (E.modification i).hom).1 (congrArg Iso.hom h₁))

/-- Dependent choice along a finite sequence. -/
theorem exists_sequence {A : Fin (m + 1) → Sort*} (a : A 0)
    {R : ∀ i : Fin m, A i.castSucc → A i.succ → Prop} (h : ∀ i b, ∃ c, R i b c) :
    ∃ f : ∀ j, A j, f 0 = a ∧ ∀ i, R i (f i.castSucc) (f i.succ) := by
  choose s hs using h
  refine ⟨Fin.induction a s, rfl, fun i => ?_⟩
  dsimp only
  rw [Fin.induction_succ]
  exact hs i _

/-- An isomorphism of inverse images comes from one when the part at the first bundle does. -/
theorem exists_hom (H : ∀ i, ExtendsModifications (e i) G) {E E' : Modifications o G}
    (a : E.bundle 0 ≅ E'.bundle 0) (f : (restrict g h e).obj E ⟶ (restrict g h e).obj E')
    (h₀ : pullbackMapIso g a = f.1 0) :
    ∃ f' : E ⟶ E', f'.1 0 = a ∧ (restrict g h e).map f' = f := by
  obtain ⟨b, hb₀, hb⟩ := exists_sequence
    (A := fun j => {b : E.bundle j ≅ E'.bundle j // pullbackMapIso g b = f.1 j}) ⟨a, h₀⟩
    (R := fun i b b' => E.modification i ≪≫ pullbackMapIso _ b'.1 =
      pullbackMapIso _ b.1 ≪≫ E'.modification i) fun i b => by
        obtain ⟨b', h₁, h₂⟩ := (H i).exists_iso (E.modification i) (E'.modification i) b.1
          (f.1 i.succ) (by rw [b.2]; exact f.2 i)
        exact ⟨⟨b', h₂⟩, h₁⟩
  exact ⟨⟨fun j => (b j).1, hb⟩, congrArg Subtype.val hb₀, Subtype.ext (funext fun j => (b j).2)⟩

/-- A chain of modifications whose first bundle is an inverse image is an inverse image. -/
theorem exists_restrict_iso (H : ∀ i, ExtendsModifications (e i) G) (P : SchemeTorsor G Y)
    (E : Modifications w G) (a : P.pullback g ≅ E.bundle 0) :
    ∃ (E' : Modifications o G) (p : E'.bundle 0 ≅ P) (f : (restrict g h e).obj E' ≅ E),
      f.hom.1 0 = pullbackMapIso g p ≪≫ a := by
  obtain ⟨b, hb₀, hb⟩ := exists_sequence
    (A := fun j => Σ Q : SchemeTorsor G Y, Q.pullback g ≅ E.bundle j) ⟨P, a⟩
    (R := fun i b b' => ∃ β : b.1.pullback (o i) ≅ b'.1.pullback (o i),
      restrictIsoAlong (e i) β ≪≫ pullbackMapIso _ b'.2 = pullbackMapIso _ b.2 ≪≫ E.modification i)
    fun i b => by
      obtain ⟨P', β, q, h'⟩ := (H i).exists_torsor b.1 (E.bundle i.succ)
        (pullbackMapIso _ b.2 ≪≫ E.modification i)
      exact ⟨⟨P', q⟩, β, h'⟩
  choose β hβ using hb
  obtain ⟨p, hp⟩ : ∃ p : (b 0).1 ≅ P, (b 0).2 = pullbackMapIso g p ≪≫ a := by
    rw [hb₀]
    exact ⟨Iso.refl _,
      ((congrArg (· ≪≫ a) (Functor.mapIso_refl _ _)).trans (Iso.refl_trans a)).symm⟩
  exact ⟨⟨fun j => (b j).1, β⟩, p, isoMk (fun j => (b j).2) hβ, hp⟩

/-- **Chains of modifications of a torsor are those of its inverse image** when this is so for
single modifications. -/
theorem isEquivalence_restrictFrom (H : ∀ i, ExtendsModifications (e i) G) (P : SchemeTorsor G Y) :
    (restrictFrom g h e P).IsEquivalence where
  faithful := ⟨fun {A A'} f f' _ => by
    have : IsIso A'.hom := inferInstanceAs (IsIso (show A'.left.bundle 0 ⟶ P from A'.hom))
    exact CostructuredArrow.hom_ext _ _ (hom_ext_of_zero H (Iso.ext ((cancel_mono A'.hom).1
      ((CostructuredArrow.w f).trans (CostructuredArrow.w f').symm))))⟩
  full := ⟨fun {A A'} f => by
    let a : A.left.bundle 0 ⟶ P := A.hom
    let a' : A'.left.bundle 0 ⟶ P := A'.hom
    have hf : (f.left.1 0).hom ≫ (pullbackFunctor g).map a' = (pullbackFunctor g).map a :=
      (congrArg ((f.left.1 0).hom ≫ ·) (restrictFrom_obj_hom P A').symm).trans
        ((CostructuredArrow.w f).trans (restrictFrom_obj_hom P A))
    obtain ⟨f', h₁, h₂⟩ := exists_hom H (E := A.left) (E' := A'.left)
      (asIso a ≪≫ (asIso a').symm) f.left (Iso.ext ((cancel_mono ((pullbackFunctor g).map a')).1
        (((pullbackFunctor g).map_comp _ _).symm.trans (Eq.trans (by simp) hf.symm))))
    refine ⟨CostructuredArrow.homMk f' ?_, CostructuredArrow.hom_ext _ _ h₂⟩
    change (f'.1 0).hom ≫ a' = a
    rw [h₁]
    simp⟩
  essSurj := ⟨fun A => by
    let a : A.left.bundle 0 ⟶ P.pullback g := A.hom
    obtain ⟨E, p, f, hf⟩ := exists_restrict_iso H P A.left (asIso a).symm
    refine ⟨CostructuredArrow.mk (Y := E) p.hom, ⟨CostructuredArrow.isoMk f ?_⟩⟩
    rw [restrictFrom_obj_hom]
    change (f.hom.1 0).hom ≫ a = (pullbackFunctor g).map p.hom
    rw [hf]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id a)).trans
      (Category.comp_id _))⟩

end Modifications

end LanglandsStatement.ChainPoint

end
