/-
Classes of the values of paragraphs in the data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.Circle
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.GeneratorClasses
import Canon.Lemmas.BordismPresentation.Signature.Proofs.SplitForm
import Canon.Lemmas.BordismPresentation.Signature.Reached

/-!
# Classes of the values of paragraphs in the data of the circle

Data of a componentwise-signature bordism bicategory which are forwarded to an input of the circle
give each paragraph the class of its oriented value, read through comparisons of the surfaces.
Being reached and being connected pass through the comparisons.  Every class between the surfaces
of two sentences is the class of a paragraph.

## Main results

* `BordismB.TwoBordism.Class.IsVComp.exists_isReached_left`, `…_right`: factors of reached classes.
* `BordismPresentation.Signature.ForwardsData.bordismClass_eq_iff`: equal classes, equal values.
* `BordismPresentation.Signature.ForwardsData.exists_isReached`,
  `BordismPresentation.Signature.ForwardsData.isConnectedClass`: transfer from oriented values.
* `BordismPresentation.Signature.ForwardsData.exists_paragraph_bordismClass_eq`: fullness.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig BordismPresentation.Model
open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.TwoBordism.Class

open BordismPresentation.Signature (IsReached)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M N} {a : Class S T}
  {b : Class T U} {c : Class S U}

/-- The first factor of a reached class is reached. -/
theorem IsVComp.exists_isReached_left (h : IsVComp a b c)
    (hc : ∃ X, mk X = c ∧ IsReached X) : ∃ X, mk X = a ∧ IsReached X := by
  obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, -, h₃, hg⟩ := h
  obtain ⟨X, hX, hr⟩ := hc
  exact ⟨W₁, h₁, IsVerticalGluing.isReached_left hg
    ((mk_eq_mk_iff.1 (hX.trans h₃.symm)).isReached hr)⟩

/-- The second factor of a reached class is reached. -/
theorem IsVComp.exists_isReached_right (h : IsVComp a b c)
    (hc : ∃ X, mk X = c ∧ IsReached X) : ∃ X, mk X = b ∧ IsReached X := by
  obtain ⟨W₁, W₂, Z, j₁, j₂, -, h₂, h₃, hg⟩ := h
  obtain ⟨X, hX, hr⟩ := hc
  exact ⟨W₂, h₂, IsVerticalGluing.isReached_right hg
    ((mk_eq_mk_iff.1 (hX.trans h₃.symm)).isReached hr)⟩

end BordismB.TwoBordism.Class

namespace BordismB.MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a b : M.carrier} {X Y : (BordismBicat m).carrier}
  (hx : obj a = X) (hy : obj b = Y) {f g : a ⟶ b}

/-- Classes are read reached exactly when they are. -/
theorem exists_isReached_forget_iff (η : f ⟶ g) :
    (∃ W, TwoBordism.Class.mk W = K.forget hx hy η ∧ BordismPresentation.Signature.IsReached W) ↔
      ∃ W, TwoBordism.Class.mk W = hom₂ η ∧ BordismPresentation.Signature.IsReached W := by
  subst hx hy
  exact Iff.rfl

/-- Classes are read connected exactly when they are. -/
theorem isConnectedClass_forget_iff (η : f ⟶ g) :
    BordismPresentation.Signature.IsConnectedClass (K.forget hx hy η) ↔
      BordismPresentation.Signature.IsConnectedClass (hom₂ η) := by
  subst hx hy
  exact Iff.rfl

end BordismB.MonoidalCells

namespace BordismPresentation.Signature.ForwardsData

open TwoBordism (Class)

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}
  (h : ForwardsData B.cells D I hx em ec eu ee)
  {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}

include h

/-- Paragraphs have equal classes exactly when they have equal oriented values. -/
theorem bordismClass_eq_iff {p q : Paragraph RibbonGen₂.{0} f g} :
    (B.hom₂ (dataValue D p)).bordismClass = (B.hom₂ (dataValue D q)).bordismClass ↔
      dataValue I.data p = dataValue I.data q :=
  B.cells.hom₂_evalParagraph_eq_iff (fun _ => hx) (fun e => genCmp hx em ec eu ee e)
    h.forwards_dataHom₂ p q

/-- The class of a paragraph is its oriented value between the comparisons. -/
theorem forget_dataValue (p : Paragraph RibbonGen₂.{0} f g) :
    B.cells.forget (B.cells.obj_evalWord (fun _ => hx) a) (B.cells.obj_evalWord (fun _ => hx) b)
        (dataValue D p) ≫ (B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) g).hom =
      (B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) f).hom ≫ dataValue I.data p :=
  B.cells.forwards_evalParagraph (fun _ => hx) (fun e => genCmp hx em ec eu ee e)
    h.forwards_dataHom₂ p

/-- A paragraph with reached oriented value has a reached class. -/
theorem exists_isReached {p : Paragraph RibbonGen₂.{0} f g}
    (hp : ∃ W, Class.mk W = dataValue I.data p ∧ IsReached W) :
    ∃ X, Class.mk X = (B.hom₂ (dataValue D p)).bordismClass ∧ IsReached X := by
  refine (B.cells.exists_isReached_forget_iff (B.cells.obj_evalWord (fun _ => hx) a)
    (B.cells.obj_evalWord (fun _ => hx) b) _).1 ?_
  have key := (Iso.inv_comp_eq _).2 (h.forget_dataValue p)
  exact (Class.isVComp_vcomp _ _).exists_isReached_left
    ((Class.isVComp_vcomp _ _).exists_isReached_right
      (hp.imp fun _ hW => ⟨hW.1.trans key.symm, hW.2⟩))

/-- A paragraph with connected oriented value has a connected class. -/
theorem isConnectedClass {r : Paragraph RibbonGen₂.{0} f g}
    (hr : IsConnectedClass (dataValue I.data r)) :
    IsConnectedClass (B.hom₂ (dataValue D r)).bordismClass := by
  refine (B.cells.isConnectedClass_forget_iff (B.cells.obj_evalWord (fun _ => hx) a)
    (B.cells.obj_evalWord (fun _ => hx) b) _).1 ?_
  let i := B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) f
  let j := B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) g
  have key := (Iso.eq_comp_inv j).2 (h.forget_dataValue r)
  refine (congrArg IsConnectedClass key).mpr ?_
  exact IsConnectedClass.vcomp_right
    (IsConnectedClass.vcomp_left hr fun W hW w =>
      (exists_collars_mem_component i.hom_inv_id i.inv_hom_id hW w).2)
    fun W hW w => (exists_collars_mem_component j.inv_hom_id j.hom_inv_id hW w).1

/-- **Every class between the surfaces of two sentences is the class of a paragraph.** -/
theorem exists_paragraph_bordismClass_eq (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree)
    (c : Class (B.hom (B.toSymMonBicat.evalSentence (fun _ => D.obj) (dataHom D) f)).bordism
      (B.hom (B.toSymMonBicat.evalSentence (fun _ => D.obj) (dataHom D) g)).bordism) :
    ∃ p : Paragraph RibbonGen₂.{0} f g, (B.hom₂ (dataValue D p)).bordismClass = c := by
  obtain ⟨X, rfl⟩ := c.exists_rep
  obtain ⟨x, rfl⟩ := CSig.exists_twoHom X
  let γ := B.hom₂.symm (CSig.TwoClass.mk x)
  let i := B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) f
  let j := B.cells.sentenceCmp (fun _ => hx) (genCmp hx em ec eu ee) g
  obtain ⟨p, hp⟩ := Generation.exists_paragraph_eq_builtModel hI hA f g
    (i.inv ≫ B.cells.forget _ _ γ ≫ j.hom)
  refine ⟨p, ?_⟩
  have hγ : (B.hom₂ γ).bordismClass = CSig.TwoClass.bordismClass (CSig.TwoClass.mk x) :=
    congrArg _ (B.hom₂.apply_symm_apply _)
  refine Eq.trans ((B.cells.forget_eq_iff).1 ((cancel_mono j.hom).1 ?_)) hγ
  refine (h.forget_dataValue p).trans ?_
  exact (congrArg (i.hom ≫ ·) hp).trans (i.hom_inv_id_assoc _)

end BordismPresentation.Signature.ForwardsData

end
