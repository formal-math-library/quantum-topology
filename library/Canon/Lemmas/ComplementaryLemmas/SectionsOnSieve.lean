import Canon.Lemmas.InfinityCat.LocalObjects.UnderNerve
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.InfinityCat.RestrictionDescent
import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# CoCartesian sections on a sieve of a category fibred in groupoids

Let `p : C ⥤ A` be fibred in groupoids.  The arrows into `p.obj c` that lift to arrows into `c`
from the objects of a sieve `R` of `C` form a sieve on `p.obj c`.  If coCartesian sections over
`A` are determined on each of these, coCartesian sections over `C` are determined on `R`.

## Main results

* `ComplementaryLemmas.descends_ι_of_forall_over`, `ComplementaryLemmas.descends_ι_of_forall_hasLift`
* `ComplementaryLemmas.descends_iff_isEquivalence_coCartesianSectionsRestrict`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.MappingFamily (toFamily toFamily_comp)
open InfinityCat.MarkedPair (Descends descends_of_isIso)

namespace ComplementaryLemmas

section

variable {X S K L : SSet.{u}} {q : X ⟶ S}

/-- Descent to a full simplicial subset, read along an isomorphism. -/
theorem descends_fullSubcomplex_iff_of_isIso (hq : InnerFibration q) (e : K ⟶ L) [IsIso e]
    (P : Set (L _⦋0⦌)) (v : L ⟶ S) :
    Descends q v (fullSubcomplex L P).ι ↔
      Descends q (e ≫ v) (fullSubcomplex K {a | e.app _ a ∈ P}).ι := by
  obtain ⟨i, hi, hi'⟩ := MappingFamily.exists_iso_family_fullSubcomplex P e
  have : IsIso (toFamily (fullSubcomplex L P).ι e) :=
    (MappingFamily.isPullback_toFamily_toBase (fullSubcomplex L P).ι e).isIso_fst_of_isIso
  have h : (fullSubcomplex K {a | e.app _ a ∈ P}).ι ≫ e =
      (i ≫ toFamily (fullSubcomplex L P).ι e) ≫ (fullSubcomplex L P).ι := by
    rw [← hi', Category.assoc i, Category.assoc i, toFamily_comp]
  constructor
  · intro hd
    refine (descends_of_isIso hq e).of_comp_left ?_
    rw [h]
    exact hd.comp (descends_of_isIso hq _)
  · intro hd
    have hd' := (descends_of_isIso (v := v) hq e).comp hd
    rw [h] at hd'
    exact (descends_of_isIso hq _).of_comp_right hd'

end

section

variable {X S : SSet.{u + 1}} {q : X ⟶ S} {E : Type (u + 1)} [Category.{u} E]

/-- Descent to the opposite of a full subcategory is descent to the full simplicial subset on its
objects. -/
theorem descends_ι_op_iff (hq : InnerFibration q) (P : ObjectProperty E) (v : nerve Eᵒᵖ ⟶ S) :
    Descends q v (nerveMap P.ι.op) ↔
      Descends q v (fullSubcomplex (nerve Eᵒᵖ) (nerveVertices P.op)).ι := by
  let i : nerve P.FullSubcategoryᵒᵖ ⟶ fullSubcomplex (nerve Eᵒᵖ) (nerveVertices P.op) :=
    nerveMap P.opEquivalence.inverse ≫ nerveToFull P.op
  have : IsIso i := ⟨fullToNerve P.op ≫ nerveMap P.opEquivalence.functor, rfl, rfl⟩
  have h : nerveMap P.ι.op = i ≫ (fullSubcomplex (nerve Eᵒᵖ) (nerveVertices P.op)).ι := rfl
  rw [h]
  exact ⟨fun hd => (descends_of_isIso hq i).of_comp_right hd,
    fun hd => hd.comp (descends_of_isIso hq i)⟩

end

section

variable {A : Type (u + 1)} [Category.{u} A]

/-- The arrows into an object, as objects of the slice under it in the opposite category. -/
noncomputable def overOpToSlice (x : (nerve Aᵒᵖ) _⦋0⦌) :
    nerve (Over (nerveEquiv x).unop)ᵒᵖ ⟶ altSliceUnder x :=
  nerveMap (CostructuredArrow.toStructuredArrow (𝟭 A) (nerveEquiv x).unop) ≫
    (altSliceUnder.nerveIso.{u, u + 1} x).hom

instance isIso_overOpToSlice (x : (nerve Aᵒᵖ) _⦋0⦌) : IsIso (overOpToSlice x) := by
  have : IsIso (nerveMap (CostructuredArrow.toStructuredArrow (𝟭 A) (nerveEquiv x).unop)) :=
    ⟨nerveMap (StructuredArrow.toCostructuredArrow' (𝟭 A) (nerveEquiv x).unop).rightOp, rfl, rfl⟩
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this (Iso.isIso_hom _)

/-- The isomorphism lies over the nerve of the category. -/
theorem overOpToSlice_forget (x : (nerve Aᵒᵖ) _⦋0⦌) :
    overOpToSlice x ≫ altSlice.forget _ = nerveMap (Over.forget (nerveEquiv x).unop).op := by
  rw [overOpToSlice, Category.assoc, altSliceUnder.nerveIso_hom_forget.{u, u + 1}]
  rfl

/-- An object of the slice under an object of the opposite category, as an arrow into it. -/
noncomputable def sliceArrow (x : (nerve Aᵒᵖ) _⦋0⦌) (a : (altSliceUnder x) _⦋0⦌) :
    Over (nerveEquiv x).unop :=
  Over.mk (nerveEquiv ((altSliceUnder.nerveIso.{u, u + 1} x).inv.app _ a)).hom.unop

/-- An arrow into an object is recovered from the slice. -/
theorem sliceArrow_overOpToSlice (x : (nerve Aᵒᵖ) _⦋0⦌)
    (f : (nerve (Over (nerveEquiv x).unop)ᵒᵖ) _⦋0⦌) :
    sliceArrow x ((overOpToSlice x).app _ f) = (nerveEquiv f).unop := by
  have h : overOpToSlice x ≫ (altSliceUnder.nerveIso.{u, u + 1} x).inv =
      nerveMap (CostructuredArrow.toStructuredArrow (𝟭 A) (nerveEquiv x).unop) := by
    rw [overOpToSlice, Category.assoc, Iso.hom_inv_id]
    exact Category.comp_id _
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) f
  exact congrArg (fun s => Over.mk (nerveEquiv s).hom.unop) h'

end

section

variable {C A : Type (u + 1)} [Category.{u} C] [Category.{u} A] (p : C ⥤ A)

/-- Arrows with the same chain are the same. -/
theorem over_mk_unop_eq_of_mk₁_eq {d a b : Aᵒᵖ} {f : d ⟶ a} {g : d ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : Over.mk f.unop = Over.mk g.unop := by
  obtain rfl : a = b := congrArg (fun E : ComposableArrows Aᵒᵖ 1 => E.obj 1) h
  rw [mk₁_injective h]

/-- Maps of slices apply the functor to the arrows. -/
theorem sliceArrow_postcomp (x : (nerve Cᵒᵖ) _⦋0⦌)
    (hx : SSet.const x ≫ nerveMap p.op = SSet.const ((nerveMap p.op).app _ x))
    (a : (altSliceUnder x) _⦋0⦌) :
    sliceArrow ((nerveMap p.op).app _ x) ((altSlice.postcomp (nerveMap p.op) hx).app _ a) =
      Over.mk (p.map (sliceArrow x a).hom) := by
  refine over_mk_unop_eq_of_mk₁_eq (g := p.op.map
    (nerveEquiv ((altSliceUnder.nerveIso.{u, u + 1} x).inv.app _ a)).hom)
    ((altSliceUnder.hom_nerveIso_inv.{u, u + 1} _ _).trans ?_)
  have h : altSliceUnder.edge ((altSlice.postcomp (nerveMap p.op) hx).app _ a) =
      altSliceUnder.edge a ≫ nerveMap p.op := (Category.assoc _ _ _).symm
  rw [h, SSet.yonedaEquiv_comp, ← altSliceUnder.hom_nerveIso_inv.{u, u + 1}]
  exact nerveMap_app_mk₁ _ _

variable {p} {X : SSet.{u + 1}} {q : X ⟶ nerve Aᵒᵖ}

/-- **CoCartesian sections descend to a class of objects of a category fibred in groupoids** if,
for each object `c`, they descend to the arrows into `p.obj c` that lift to arrows into `c` from
objects of the class. -/
theorem descends_ι_of_forall_over (hq : IsCoCartesianFibration q)
    (hlift : ∀ (c : C) {a : A} (f : a ⟶ p.obj c), ∃ (b : C) (φ : b ⟶ c), p.IsHomLift f φ)
    (hfac : ∀ {b c : C} (φ : b ⟶ c) ⦃a : C⦄ (g : a ⟶ c) (w : p.obj a ⟶ p.obj b),
      w ≫ p.map φ = p.map g → ∃! χ : a ⟶ b, p.map χ = w ∧ χ ≫ φ = g)
    (R : ObjectProperty C) (P : ∀ c : C, ObjectProperty (Over (p.obj c)))
    (hP : ∀ {b c : C} (φ : b ⟶ c), P c (Over.mk (p.map φ)) ↔ R b)
    (h : ∀ c, Descends q (nerveMap (Over.forget (p.obj c)).op) (nerveMap (P c).ι.op)) :
    Descends q (nerveMap p.op) (nerveMap R.ι.op) := by
  have hπ : SSet.leftFibrations (nerveMap p.op) := by
    refine leftFibrations_nerveMap_of_existsUnique p.op (fun c a f => ?_) fun φ d g w hw => ?_
    · obtain ⟨a, rfl⟩ := Opposite.op_surjective a
      obtain ⟨f, rfl⟩ : ∃ g : a ⟶ p.obj c.unop, g.op = f := ⟨f.unop, rfl⟩
      obtain ⟨b, φ, hφ⟩ := hlift c.unop f
      obtain rfl := IsHomLift.domain_eq p f φ
      obtain rfl := IsHomLift.eq_of_isHomLift p f φ
      exact ⟨op b, φ.op, inferInstanceAs (p.op.IsHomLift (p.op.map φ.op) φ.op)⟩
    · obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hfac φ.unop g.unop w.unop (Quiver.Hom.op_inj hw)
      exact ⟨χ.op, ⟨Quiver.Hom.unop_inj h₁, Quiver.Hom.unop_inj h₂⟩, fun χ' hχ' =>
        Quiver.Hom.unop_inj (hu χ'.unop ⟨Quiver.Hom.op_inj hχ'.1, Quiver.Hom.op_inj hχ'.2⟩)⟩
  rw [descends_ι_op_iff hq.1, ← Category.comp_id (nerveMap p.op)]
  refine MarkedPair.descends_fullSubcomplex_of_forall_slice_base hq hπ (𝟙 _) _ fun x x' hx => ?_
  obtain rfl : (nerveMap p.op).app _ x = x' := by
    rw [SSet.const_comp] at hx
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv hx).trans (SSet.yonedaEquiv_const _))
  refine ⟨{a | P (nerveEquiv x).unop (sliceArrow _ a)}, fun a => ?_, ?_⟩
  · have h₁ : (nerveEquiv ((altSlice.forget _).app _ a)).unop = (sliceArrow x a).left :=
      congrArg (fun y => (nerveEquiv y).unop) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (altSliceUnder.nerveIso_inv_proj.{u, u + 1} x).symm (op ⦋0⦌)) a)
    have h₂ := sliceArrow_postcomp p x hx a
    exact (iff_of_eq (congrArg R h₁)).trans
      ((hP _).symm.trans (iff_of_eq (congrArg (P _) h₂.symm)))
  · rw [Category.comp_id, descends_fullSubcomplex_iff_of_isIso hq.1 (overOpToSlice _),
      overOpToSlice_forget]
    have h₁ : {f | (overOpToSlice ((nerveMap p.op).app _ x)).app _ f ∈
        {a | P (nerveEquiv x).unop (sliceArrow ((nerveMap p.op).app _ x) a)}} =
        nerveVertices (P (nerveEquiv x).unop).op :=
      Set.ext fun f => iff_of_eq (congrArg (P _) (sliceArrow_overOpToSlice _ f))
    rw [h₁]
    exact (descends_ι_op_iff hq.1 _ _).1 (h (nerveEquiv x).unop)

/-- **CoCartesian sections descend to a sieve of a category fibred in groupoids** if, for each
object `c`, they descend to the arrows into `p.obj c` with a lift to `c` from the sieve. -/
theorem descends_ι_of_forall_hasLift (hq : IsCoCartesianFibration q)
    (hlift : ∀ (c : C) {a : A} (f : a ⟶ p.obj c), ∃ (b : C) (φ : b ⟶ c), p.IsHomLift f φ)
    (hfac : ∀ {b c : C} (φ : b ⟶ c) ⦃a : C⦄ (g : a ⟶ c) (w : p.obj a ⟶ p.obj b),
      w ≫ p.map φ = p.map g → ∃! χ : a ⟶ b, p.map χ = w ∧ χ ≫ φ = g)
    (R : ObjectProperty C) (hR : ∀ {b c : C}, (b ⟶ c) → R c → R b)
    (h : ∀ c : C, Descends q (nerveMap (Over.forget (p.obj c)).op)
      (nerveMap (ObjectProperty.ι fun f : Over (p.obj c) =>
        ∃ (b : C) (φ : b ⟶ c), R b ∧ p.IsHomLift f.hom φ).op)) :
    Descends q (nerveMap p.op) (nerveMap R.ι.op) := by
  refine descends_ι_of_forall_over hq hlift hfac R _ (fun {b c} φ => ⟨?_, fun hb => ?_⟩) h
  · rintro ⟨b', φ', hb', hφ'⟩
    have hφ : p.IsHomLift (p.map φ) φ' := hφ'
    obtain ⟨χ, -, -⟩ := hfac φ' φ (eqToHom (IsHomLift.domain_eq p (p.map φ) φ').symm) (by
      rw [IsHomLift.fac' p (p.map φ) φ']
      simp)
    exact hR χ hb'
  · exact ⟨b, φ, hb, inferInstanceAs (p.IsHomLift (p.map φ) φ)⟩

end

section

variable {X : SSet.{u + 1}} {A J J₁ : Type (u + 1)} [Category.{u} A] [Category.{u} J]
  [Category.{u} J₁] {q : X ⟶ nerve Aᵒᵖ}

/-- Descent, in terms of the restriction of the sections without parameters. -/
theorem descends_iff_isEquivalence_coCartesianSectionsRestrict (hq : IsCoCartesianFibration q)
    (F : J ⥤ A) (G : J₁ ⥤ J) :
    Descends q (nerveMap F.op) (nerveMap G.op) ↔ IsEquivalence
      (coCartesianSectionsRestrict q (fst (nerve Jᵒᵖ) Δ[0] ≫ nerveMap F.op) (nerveMap G.op)) := by
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  refine ⟨fun h => isEquivalence_coCartesianSectionsRestrict_of_descends hq _ _ fun t => ?_,
    descends_of_isEquivalence_coCartesianSectionsRestrict hq.1 _ _⟩
  obtain rfl : stdSimplex.obj₀Equiv.symm 0 = t :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [MarkedPair.baseAt_fst]

end

end ComplementaryLemmas
