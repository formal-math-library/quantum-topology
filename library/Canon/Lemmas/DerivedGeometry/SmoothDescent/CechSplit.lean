import Canon.DerivedGeometry.CechPrestack.Strict
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveShift

/-!
# Descent along the Čech nerve of a split map

If `f : U ⟶ K` has a section, coCartesian sections over `K` descend along the augmentation of
its Čech nerve, and along the contravariant relative nerve of its fibre powers, indexed by any
category over the simplex category that admits the shift `[m] ↦ [0] ⋆ [m]`.

## Main results

* `DerivedGeometry.fibreTuples f e`: the fibre powers as a presheaf on an index category.
* `DerivedGeometry.descends_augmentation_of_section`.
* `DerivedGeometry.descends_fibreTuples_of_section`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry

variable {U K X S : SSet.{u}} (f : U ⟶ K)

/-- Putting a new least element, sent to the new least element. -/
def shiftSimplex : SimplexCategory ⥤ SimplexCategory where
  obj m := ⦋m.len + 1⦌
  map {m m'} φ := SimplexCategory.Hom.mk
    ⟨Fin.cases 0 fun i => (φ.toOrderHom i).succ, fun a b hab => by
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd (Fin.le_def.1 hab) (Nat.not_succ_le_zero _)
        | succ b => exact Fin.succ_le_succ_iff.2 (φ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab))⟩
  map_id _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
    induction a using Fin.cases <;> rfl))
  map_comp φ ψ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
    induction a using Fin.cases <;> rfl))

/-- The elements that the shift keeps. -/
def shiftSimplexSucc : 𝟭 SimplexCategory ⟶ shiftSimplex where
  app _ := SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩
  naturality _ _ _ := rfl

/-- The new least element. -/
def shiftSimplexZero : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ shiftSimplex where
  app m := SimplexCategory.const ⦋0⦌ ⦋m.len + 1⦌ 0
  naturality _ _ _ := rfl

/-- The common images, as a cocone under the fibre powers. -/
def fibrePowerImage : strictFibrePower f ⟶ (Functor.const _).obj K where
  app i := fibrePowerObj.image f (AsSmall.down.obj i).unop
  naturality _ _ _ := rfl

/-- The augmentation is the map of the relative nerve given by the common images. -/
theorem desc_fibrePowerImage :
    RelativeNerveShift.desc (fibrePowerImage f) = strictCechNerve.augmentation f :=
  rfl

variable {f} (σ : K ⟶ U) (hσ : σ ≫ f = 𝟙 K)

/-- Prepending the section to a tuple. -/
def prependSection (m : SimplexCategory) : fibrePowerObj f m ⟶ fibrePowerObj f ⦋m.len + 1⦌ where
  app n := ↾fun p ↦ ⟨(p.1.1, Fin.cons (σ.app n p.1.1) p.1.2), fun a ↦ by
    induction a using Fin.cases with
    | zero => exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) p.1.1
    | succ a => exact p.2 a⟩
  naturality {n l} φ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun a ↦ ?_)
    · rfl
    induction a using Fin.cases with
    | zero => exact NatTrans.naturality_apply σ φ p.1.1
    | succ a => rfl

/-- The value of the section, as a tuple with one member. -/
def sectionTuple : K ⟶ fibrePowerObj f ⦋0⦌ where
  app n := ↾fun z ↦ ⟨(z, fun _ ↦ σ.app n z),
    fun _ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) z⟩
  naturality {n l} φ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun a ↦ ?_)
    · rfl
    exact NatTrans.naturality_apply σ φ z

variable [Quasicategory S] {q : X ⟶ S} (hq : InnerFibration q) (v : K ⟶ S)

include hσ hq in
/-- **CoCartesian sections descend along the Čech nerve of a map with a section**, by the extra
degeneracy. -/
theorem descends_augmentation_of_section :
    MarkedPair.Descends q v (strictCechNerve.augmentation f) := by
  rw [← desc_fibrePowerImage]
  let D : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ :=
    AsSmall.down ⋙ shiftSimplex.op ⋙ AsSmall.up
  refine RelativeNerveShift.descends_of_shift (P := strictFibrePower f) hq v (fibrePowerImage f) D
    { app := fun i => AsSmall.up.map (shiftSimplexSucc.app (AsSmall.down.obj i).unop).op
      naturality := fun i j φ => ULift.ext _ _ (Quiver.Hom.unop_inj
        (shiftSimplexSucc.naturality (AsSmall.down.map φ).unop).symm) }
    (i₀ := AsSmall.up.obj (op ⦋0⦌))
    { app := fun i => AsSmall.up.map (shiftSimplexZero.app (AsSmall.down.obj i).unop).op
      naturality := fun i j φ => ULift.ext _ _ (Quiver.Hom.unop_inj
        (shiftSimplexZero.naturality (AsSmall.down.map φ).unop).symm) }
    { app := fun i => prependSection σ hσ (AsSmall.down.obj i).unop
      naturality := fun i j φ => ?_ } (sectionTuple σ hσ) ?_ ?_ ?_ ?_
  · ext n p
    apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    induction a using Fin.cases <;> rfl
  · ext n z
    rfl
  · intro i
    ext n p
    exact Subtype.ext (Prod.ext rfl (funext fun a => rfl))
  · intro i
    ext n p
    exact Subtype.ext (Prod.ext rfl (funext fun a => rfl))
  · intro i
    ext n p
    rfl

variable (f) {I : Type u} [SmallCategory I] (e : I ⥤ SimplexCategory)

/-- The fibre powers of `f`, as a presheaf on an index category over the simplex category. -/
def fibreTuples : Iᵒᵖ ⥤ SSet.{u} :=
  e.op ⋙ AsSmall.up ⋙ strictFibrePower f

/-- The common images, as a cone under the fibre tuples. -/
def fibreTuplesImage : fibreTuples f e ⟶ (Functor.const _).obj K where
  app i := fibrePowerObj.image f (e.obj i.unop)
  naturality _ _ _ := rfl

variable {f}

include hσ hq in
/-- **CoCartesian sections descend along the contravariant relative nerve of the fibre powers of
a map with a section**, over an index category with a shift. -/
theorem descends_fibreTuples_of_section (D : I ⥤ I) (η : 𝟭 I ⟶ D) {i₀ : I}
    (η₀ : (Functor.const I).obj i₀ ⟶ D) (τ : D ⋙ e ⟶ e ⋙ shiftSimplex)
    (hi₀ : e.obj i₀ = ⦋0⦌) (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0) :
    MarkedPair.Descends q v (relativeContravariantNerve.desc (fibreTuplesImage f e)) := by
  let σ₀ : K ⟶ fibrePowerObj f (e.obj i₀) :=
    sectionTuple σ hσ ≫ eqToHom (congrArg (fibrePowerObj f) hi₀.symm)
  have hσ₀ : ∀ n z, (σ₀.app n z).1.1 = z ∧ ∀ a, (σ₀.app n z).1.2 a = σ.app n z := by
    have h : ∀ {m : SimplexCategory} (h : ⦋0⦌ = m) n z,
        ((sectionTuple σ hσ ≫ eqToHom (congrArg (fibrePowerObj f) h)).app n z).1.1 = z ∧
          ∀ a, ((sectionTuple σ hσ ≫ eqToHom (congrArg (fibrePowerObj f) h)).app n z).1.2 a =
            σ.app n z := by
      rintro m rfl n z
      exact ⟨rfl, fun a => rfl⟩
    exact h hi₀.symm
  refine relativeContravariantNerve.descends_of_shift (P := fibreTuples f e) hq v (fibreTuplesImage f e)
    D η η₀
    { app := fun i => prependSection σ hσ (e.obj i.unop) ≫
        (strictFibrePower f).map (AsSmall.up.map (τ.app i.unop).op)
      naturality := fun i j φ => ?_ } σ₀ ?_ ?_ ?_ ?_
  · ext n p
    apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    let t : Fin ((e.obj i.unop).len + 2) → U.obj n := Fin.cons (σ.app n p.1.1) p.1.2
    have h := congrArg (fun g => t (g.toOrderHom a)) (τ.naturality φ.unop)
    refine Eq.trans ?_ h.symm
    change Fin.cons (α := fun _ => U.obj n) (σ.app n p.1.1)
        (fun x => p.1.2 ((e.map φ.unop).toOrderHom x)) ((τ.app j.unop).toOrderHom a) =
      t ((shiftSimplex.map (e.map φ.unop)).toOrderHom ((τ.app j.unop).toOrderHom a))
    generalize (τ.app j.unop).toOrderHom a = b
    induction b using Fin.cases <;> rfl
  · ext n z
    exact (hσ₀ n z).1
  · intro i
    ext n p
    apply Subtype.ext
    refine Prod.ext rfl (funext fun a => ?_)
    let t : Fin ((e.obj i.unop).len + 2) → U.obj n := Fin.cons (σ.app n p.1.1) p.1.2
    exact congrArg (fun g => t (g.toOrderHom a)) (hη i.unop)
  · intro i
    ext n p
    refine Subtype.ext (Prod.ext (hσ₀ n p.1.1).1.symm (funext fun a => ?_))
    let t : Fin ((e.obj i.unop).len + 2) → U.obj n := Fin.cons (σ.app n p.1.1) p.1.2
    exact (congrArg t (hη₀ i.unop a)).trans
      ((hσ₀ n p.1.1).2 a).symm
  · intro i
    ext n p
    rfl

end DerivedGeometry
