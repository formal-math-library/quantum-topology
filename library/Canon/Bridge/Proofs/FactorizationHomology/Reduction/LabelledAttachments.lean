/-
Attachments read in labels, with their coherence at a site.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachDiscNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachmentReindex
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LeftComparison

/-!
# Attachments read in labels

When labels identify a monoidal category with the discs of a pair of attachments, a product and a
unit of labels give those of the pair read at the labels.  At a site where discs attach, attaching
twice as attaching the tensor product is then coherent when the product of labels is associative
and unital by the associator and the right unitor.

* `FactorizationHomology.Bridge.labelMulIso`, `labelOneIso`: the product and the unit.
* `labelMulIso_braid`: the exchange is the braiding.
* `attachTensor_labelMulIso`, `labelOneIso_unitOut`: attaching them.
* `AttachSite.pentagon_labels`, `AttachSite.triangle_labels`: the coherence at a site.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

universe v uA uB uE uM

variable {A : Type uA} [Category.{v} A] [MonoidalCategory A] {B : Type uB} [Category.{v} B]
  {E : Type uE} [Category.{v} E] {M : Type uM} [Category.{v} M] (d : AttachmentPair B E M)
  (ℓ : A ⥤ B) [ℓ.Full] [ℓ.Faithful] (J : B ⥤ A) (e : J ⋙ ℓ ≅ 𝟭 B)
  (m : ∀ a b : A, (d.mul.obj (ℓ.obj a)).obj (ℓ.obj b) ≅ ℓ.obj (a ⊗ b))
  (u : d.one ≅ ℓ.obj (𝟙_ A))

/-- The tensor product as the product of the pair read at the labels. -/
def labelMulIso (a b : A) : a ⊗ b ≅ ((d.reindex ℓ J e).mul.obj a).obj b :=
  ℓ.preimageIso ((m a b).symm ≪≫ (e.app _).symm)

/-- The unit as the empty disc of the pair read at the labels. -/
def labelOneIso : 𝟙_ A ≅ (d.reindex ℓ J e).one :=
  ℓ.preimageIso (u.symm ≪≫ (e.app _).symm)

theorem map_labelMulIso (a b : A) :
    ℓ.map (labelMulIso d ℓ J e m a b).hom = (m a b).inv ≫ e.inv.app _ :=
  ℓ.map_preimage _

theorem map_labelMulIso_inv (a b : A) :
    ℓ.map (labelMulIso d ℓ J e m a b).inv = e.hom.app _ ≫ (m a b).hom :=
  ℓ.map_preimage _

theorem map_labelOneIso : ℓ.map (labelOneIso d ℓ J e u).hom = u.inv ≫ e.inv.app _ :=
  ℓ.map_preimage _

/-- Exchanged products of labels compare by the braiding. -/
theorem labelMulIso_braid [BraidedCategory A]
    (hβ : ∀ a b : A, (d.braid (ℓ.obj a) (ℓ.obj b)).hom ≫ (m b a).hom =
      (m a b).hom ≫ ℓ.map (β_ a b).hom) (a b : A) :
    (β_ a b).hom ≫ (labelMulIso d ℓ J e m b a).hom =
      (labelMulIso d ℓ J e m a b).hom ≫ ((d.reindex ℓ J e).braid a b).hom := by
  refine ℓ.map_injective ?_
  rw [ℓ.map_comp, ℓ.map_comp, map_labelMulIso, map_labelMulIso]
  change _ = _ ≫ ℓ.map (J.map (d.braid (ℓ.obj a) (ℓ.obj b)).hom)
  have h := e.inv.naturality (d.braid (ℓ.obj a) (ℓ.obj b)).hom
  simp only [Functor.id_map, Functor.comp_map] at h
  refine Eq.trans ?_ ((congrArg ((m a b).inv ≫ ·) h).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) ?_
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem out_map_app_comp {X : E} {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (w : f ≫ g = h) : (d.out.map f).app X ≫ (d.out.map g).app X = (d.out.map h).app X :=
  (NatTrans.comp_app _ _ _).symm.trans
    (congrArg (fun φ => φ.app X) ((d.out.map_comp f g).symm.trans (congrArg _ w)))

/-- Attaching twice as attaching the product of labels. -/
theorem attachTensor_labelMulIso (X : E) (a b : A) :
    (attachTensor (d := d.reindex ℓ J e) (labelMulIso d ℓ J e m) X a b).hom =
      (d.assocOut X (ℓ.obj a) (ℓ.obj b)).hom ≫ (d.out.map (m a b).hom).app X := by
  refine (Category.assoc _ _ _).trans (congrArg ((d.assocOut X _ _).hom ≫ ·) ?_)
  exact out_map_app_comp d ((congrArg (e.inv.app _ ≫ ·)
    (map_labelMulIso_inv d ℓ J e m a b)).trans (Iso.inv_hom_id_app_assoc e _ _))

/-- An equation followed by the associativity is one followed by attaching the product. -/
theorem eq_comp_attachTensor_iff {d : AttachmentPair A E M}
    {mulIso : ∀ a b : A, a ⊗ b ≅ (d.mul.obj a).obj b} {X : E} {a b : A}
    {Y Y' Z : E} {p : Z ⟶ Y'} {f : Y' ⟶ (d.out.obj (a ⊗ b)).obj X}
    {g : Z ⟶ Y} {g' : Y ⟶ (d.out.obj b).obj ((d.out.obj a).obj X)} :
    p ≫ f ≫ (d.out.map (mulIso a b).hom).app X = g ≫ g' ≫ (d.assocOut X a b).hom ↔
      p ≫ f = g ≫ g' ≫ (attachTensor mulIso X a b).hom := by
  simp only [attachTensor, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  constructor <;> intro h
  · rw [← reassoc_of% h]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  · rw [reassoc_of% h]
    simp [← NatTrans.comp_app, ← Functor.map_comp]

/-- Attaching the unit of labels. -/
theorem labelOneIso_unitOut (X : E) :
    ((d.reindex ℓ J e).out.map (labelOneIso d ℓ J e u).hom).app X ≫
        ((d.reindex ℓ J e).unitOut X).hom =
      (d.out.map u.inv).app X ≫ (d.unitOut X).hom := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (d.unitOut X).hom) ?_)
  refine out_map_app_comp d ((congrArg (· ≫ e.hom.app _) (map_labelOneIso d ℓ J e u)).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (u.inv ≫ ·) (Iso.inv_hom_id_app e _)).trans (Category.comp_id _))

namespace DiskFunctor.AttachSite

universe vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, uB} hC P} {D : F.DiscOperations}
  (O N : AttachSite D) (ℓ' : A ⥤ F.obj D.disc) [ℓ'.Full] [ℓ'.Faithful] (J' : F.obj D.disc ⥤ A)
  (e' : J' ⋙ ℓ' ≅ 𝟭 (F.obj D.disc))
  (m' : ∀ a b : A, (D.mul.obj (ℓ'.obj a)).obj (ℓ'.obj b) ≅ ℓ'.obj (a ⊗ b))
  (u' : D.one ≅ ℓ'.obj (𝟙_ A))

/-- The tensor product of labels attached, at a site. -/
theorem attachTensor_site (X : F.obj O.base) (a b : A) :
    (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
        (labelMulIso (attachmentPair O N) ℓ' J' e' m') X a b).hom =
      (O.assoc X (ℓ'.obj a) (ℓ'.obj b)).hom ≫ (O.act.map (m' a b).hom).app X :=
  attachTensor_labelMulIso (attachmentPair O N) ℓ' J' e' m' X a b

omit [ℓ'.Full] [ℓ'.Faithful] in
/-- Three labelled discs attached in turn, at a site. -/
theorem pentagon_site (T : O.ThriceData) (hh : T.leftPath.Homotopic T.rightPath)
    (hα : ∀ a b c : A, (T.assocDisc (ℓ'.obj a) (ℓ'.obj b) (ℓ'.obj c)).hom ≫
        (D.mul.obj (ℓ'.obj a)).map (m' b c).hom ≫ (m' a (b ⊗ c)).hom =
      (D.mul.map (m' a b).hom).app (ℓ'.obj c) ≫ (m' (a ⊗ b) c).hom ≫ ℓ'.map (α_ a b c).hom)
    (X : F.obj O.base) (c a b : A) :
    (O.act.obj (ℓ'.obj b)).map
          ((O.assoc X (ℓ'.obj c) (ℓ'.obj a)).hom ≫ (O.act.map (m' c a).hom).app X) ≫
        ((O.assoc X (ℓ'.obj (c ⊗ a)) (ℓ'.obj b)).hom ≫ (O.act.map (m' (c ⊗ a) b).hom).app X) ≫
          (O.act.map (ℓ'.map (α_ c a b).hom)).app X =
      ((O.assoc ((O.act.obj (ℓ'.obj c)).obj X) (ℓ'.obj a) (ℓ'.obj b)).hom ≫
          (O.act.map (m' a b).hom).app ((O.act.obj (ℓ'.obj c)).obj X)) ≫
        (O.assoc X (ℓ'.obj c) (ℓ'.obj (a ⊗ b))).hom ≫ (O.act.map (m' c (a ⊗ b)).hom).app X := by
  have h₁ := O.assoc_natural_disc X (m' c a).hom (𝟙 (ℓ'.obj b))
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at h₁
  have h₂ := O.assoc_natural_disc X (𝟙 (ℓ'.obj c)) (m' a b).hom
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  rw [← reassoc_of% (T.pentagon X (ℓ'.obj c) (ℓ'.obj a) (ℓ'.obj b) hh)]
  simp only [← NatTrans.comp_app, ← Functor.map_comp]
  rw [hα c a b]

omit [ℓ'.Full] [ℓ'.Faithful] in
/-- A labelled disc and then no disc attached, at a site. -/
theorem triangle_site (T : O.LastNoneData) (hh : T.leftPath.Homotopic T.rightPath)
    (hρ : ∀ a : A, (T.unitDisc (ℓ'.obj a)).hom =
      (D.mul.obj (ℓ'.obj a)).map u'.hom ≫ (m' a (𝟙_ A)).hom ≫ ℓ'.map (ρ_ a).hom)
    (X : F.obj O.base) (c : A) :
    ((O.assoc X (ℓ'.obj c) (ℓ'.obj (𝟙_ A))).hom ≫ (O.act.map (m' c (𝟙_ A)).hom).app X) ≫
        (O.act.map (ℓ'.map (ρ_ c).hom)).app X =
      (O.act.map u'.inv).app ((O.act.obj (ℓ'.obj c)).obj X) ≫
        (O.unit ((O.act.obj (ℓ'.obj c)).obj X)).hom := by
  rw [← T.triangle X (ℓ'.obj c) hh, hρ c]
  have h := O.assoc_natural_disc X (𝟙 (ℓ'.obj c)) u'.hom
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← reassoc_of% h, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

/-- **Attaching twice as attaching the tensor product is coherent**, when the product of labels is
associative by the associator. -/
theorem pentagon_labels (T : O.ThriceData) (hh : T.leftPath.Homotopic T.rightPath)
    (hα : ∀ a b c : A, (T.assocDisc (ℓ'.obj a) (ℓ'.obj b) (ℓ'.obj c)).hom ≫
        (D.mul.obj (ℓ'.obj a)).map (m' b c).hom ≫ (m' a (b ⊗ c)).hom =
      (D.mul.map (m' a b).hom).app (ℓ'.obj c) ≫ (m' (a ⊗ b) c).hom ≫ ℓ'.map (α_ a b c).hom)
    (X : F.obj O.base) (c a b : A) :
    (O.act.obj (ℓ'.obj b)).map (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
          (labelMulIso (attachmentPair O N) ℓ' J' e' m') X c a).hom ≫
        (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
          (labelMulIso (attachmentPair O N) ℓ' J' e' m') X (c ⊗ a) b).hom ≫
          (O.act.map (ℓ'.map (α_ c a b).hom)).app X =
      (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
          (labelMulIso (attachmentPair O N) ℓ' J' e' m') ((O.act.obj (ℓ'.obj c)).obj X) a b).hom ≫
        (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
          (labelMulIso (attachmentPair O N) ℓ' J' e' m') X c (a ⊗ b)).hom := by
  have h := attachTensor_site O N ℓ' J' e' m'
  exact ((congrArg₂ (fun p q => (O.act.obj (ℓ'.obj b)).map p ≫ q ≫ _) (h X c a)
    (h X (c ⊗ a) b)).trans (pentagon_site O ℓ' m' T hh hα X c a b)).trans
      (congrArg₂ (· ≫ ·) (h ((O.act.obj (ℓ'.obj c)).obj X) a b) (h X c (a ⊗ b))).symm

/-- **Attaching the unit last is the right unitor**, when the product of labels with the empty
disc is. -/
theorem triangle_labels (T : O.LastNoneData) (hh : T.leftPath.Homotopic T.rightPath)
    (hρ : ∀ a : A, (T.unitDisc (ℓ'.obj a)).hom =
      (D.mul.obj (ℓ'.obj a)).map u'.hom ≫ (m' a (𝟙_ A)).hom ≫ ℓ'.map (ρ_ a).hom)
    (X : F.obj O.base) (c : A) :
    (attachTensor (d := (attachmentPair O N).reindex ℓ' J' e')
          (labelMulIso (attachmentPair O N) ℓ' J' e' m') X c (𝟙_ A)).hom ≫
        (O.act.map (ℓ'.map (ρ_ c).hom)).app X =
      (((attachmentPair O N).reindex ℓ' J' e').out.map
          (labelOneIso (attachmentPair O N) ℓ' J' e' u').hom).app
            ((O.act.obj (ℓ'.obj c)).obj X) ≫
        (((attachmentPair O N).reindex ℓ' J' e').unitOut ((O.act.obj (ℓ'.obj c)).obj X)).hom := by
  exact ((congrArg (· ≫ _) (attachTensor_site O N ℓ' J' e' m' X c (𝟙_ A))).trans
    (triangle_site O ℓ' m' u' T hh hρ X c)).trans
      (labelOneIso_unitOut (attachmentPair O N) ℓ' J' e' u' _).symm

end DiskFunctor.AttachSite

end FactorizationHomology.Bridge

end
