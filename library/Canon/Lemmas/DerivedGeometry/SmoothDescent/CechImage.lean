import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechSplit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.MarkedDescent.NervePullback
import Canon.Lemmas.InfinityCat.MarkedDescent.Slices
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# The Čech nerve descends to the image

For a left fibration `f : U ⟶ K` over a quasicategory, coCartesian sections over the image of `f`
descend along the Čech nerve of `f`: locally on the image `f` has a section.  The same holds for
the contravariant relative nerve of the fibre powers over any index category with a shift.

## Main results

* `DerivedGeometry.descends_toBase_augmentation`: Čech nerves pulled back along a map that lifts.
* `DerivedGeometry.descends_lift_augmentation`: descent to the image.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.MappingFamily (family toBase toFamily)

namespace DerivedGeometry

variable {U K K' X S : SSet.{u}} {q : X ⟶ S}

/-- The tuples of the pulled back map, as tuples of the map. -/
def fibrePowerBaseChange (f : U ⟶ K) (p : K' ⟶ K) (m : SimplexCategory) :
    fibrePowerObj (toBase f p) m ⟶ fibrePowerObj f m where
  app n := ↾fun t ↦ ⟨(p.app n t.1.1, fun a ↦ (t.1.2 a).1.1),
    fun a ↦ ((t.1.2 a).2 : _).trans (congrArg (p.app n) (t.2 a))⟩
  naturality {n l} φ := by
    refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun a ↦ ?_)
    · exact NatTrans.naturality_apply p φ t.1.1
    · rfl

theorem fibrePowerBaseChange_injective (f : U ⟶ K) (p : K' ⟶ K) (m : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (x y : (fibrePowerObj (toBase f p) m).obj n)
    (h : (fibrePowerBaseChange f p m).app n x = (fibrePowerBaseChange f p m).app n y)
    (hb : x.1.1 = y.1.1) : x = y := by
  refine Subtype.ext (Prod.ext hb (funext fun a => Subtype.ext (Prod.ext ?_ ?_)))
  · exact congrFun (congrArg (fun t => t.1.2) h) a
  · exact ((x.2 a).trans hb).trans (y.2 a).symm

theorem exists_fibrePowerBaseChange_eq (f : U ⟶ K) (p : K' ⟶ K) (m : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (x : (fibrePowerObj f m).obj n) (z : K'.obj n)
    (h : x.1.1 = p.app n z) :
    ∃ y, (fibrePowerBaseChange f p m).app n y = x ∧ y.1.1 = z :=
  ⟨⟨(z, fun a => ⟨(x.1.2 a, z), (x.2 a).trans h⟩), fun _ => rfl⟩,
    Subtype.ext (Prod.ext h.symm rfl), rfl⟩

/-- A lift of `p` along `f` is a section of the pullback of `f`. -/
theorem exists_section_toBase (f : U ⟶ K) (p : K' ⟶ K) (σ : K' ⟶ U) (hσ : σ ≫ f = p) :
    ∃ s : K' ⟶ (family f p : SSet.{u}), s ≫ toBase f p = 𝟙 K' :=
  ⟨Subcomplex.lift (lift σ (𝟙 K')) (by
    rintro n _ ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) z), rfl⟩

variable [Quasicategory S]

/-- **Sections descend along the pullback of a Čech nerve along a map that lifts.** -/
theorem descends_toBase_augmentation (hq : InnerFibration q) (v : K' ⟶ S) (f : U ⟶ K)
    (p : K' ⟶ K) (σ : K' ⟶ U) (hσ : σ ≫ f = p) :
    Descends q v (toBase (strictCechNerve.augmentation f) p) := by
  obtain ⟨s, hs⟩ := exists_section_toBase f p σ hσ
  have h := descends_augmentation_of_section s hs hq v
  rw [← desc_fibrePowerImage] at h ⊢
  exact RelativeNerveShift.descends_toBase p hq v (P := strictFibrePower f)
    (P' := strictFibrePower (toBase f p)) (ε' := fibrePowerImage (toBase f p))
    { app := fun i => fibrePowerBaseChange f p (AsSmall.down.obj i).unop
      naturality := fun _ _ _ => rfl }
    (fun i => rfl) (fun i n x y => fibrePowerBaseChange_injective f p _ n x y)
    (fun i n x z => exists_fibrePowerBaseChange_eq f p _ n x z) h

variable {I : Type u} [SmallCategory I] (e : I ⥤ SimplexCategory) (D : I ⥤ I) (η : 𝟭 I ⟶ D)
  {i₀ : I} (η₀ : (Functor.const I).obj i₀ ⟶ D) (τ : D ⋙ e ⟶ e ⋙ shiftSimplex)

/-- **Sections descend along the pullback of the nerve of fibre tuples along a map that lifts.** -/
theorem descends_toBase_fibreTuples (hq : InnerFibration q) (v : K' ⟶ S) (f : U ⟶ K)
    (p : K' ⟶ K) (σ : K' ⟶ U) (hσ : σ ≫ f = p) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0) :
    Descends q v (toBase (relativeContravariantNerve.desc (fibreTuplesImage f e)) p) := by
  obtain ⟨s, hs⟩ := exists_section_toBase f p σ hσ
  exact relativeContravariantNerve.descends_toBase p hq v (P := fibreTuples f e)
    (P' := fibreTuples (toBase f p) e) (ε' := fibreTuplesImage (toBase f p) e)
    { app := fun i => fibrePowerBaseChange f p (e.obj i.unop)
      naturality := fun _ _ _ => rfl }
    (fun i => rfl) (fun i n x y => fibrePowerBaseChange_injective f p _ n x y)
    (fun i n x z => exists_fibrePowerBaseChange_eq f p _ n x z)
    (descends_fibreTuples_of_section s hs hq v e D η η₀ τ hi₀ hη hη₀)

/-- A map out of a simplicial set with an initial vertex lifts along a left fibration. -/
theorem exists_lift_of_isStronglyInitial {f : U ⟶ K} (hf : leftFibrations f) (g : K' ⟶ K)
    {z : K' _⦋0⦌} (hz : IsStronglyInitial z) (u : U _⦋0⦌) (hu : f.app _ u = g.app _ z) :
    ∃ σ : K' ⟶ U, σ ≫ f = g := by
  have sq : CommSq (SSet.yonedaEquiv.symm u) (SSet.yonedaEquiv.symm z) f g :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hu]⟩
  have := hz.leftAnodyne f hf
  exact ⟨sq.lift, sq.fac_right⟩

/-- The vertices that lift along a map. -/
abbrev imageVertices (f : U ⟶ K) : Set (K _⦋0⦌) := Set.range (f.app (op ⦋0⦌))

/-- The image of a fibre power lies over vertices that lift. -/
theorem range_augmentation_le (f : U ⟶ K) :
    Subcomplex.range (strictCechNerve.augmentation f) ≤
      InfinityCat.fullSubcomplex K (imageVertices f) := by
  rintro n _ ⟨s, rfl⟩ v
  let t := (show Export.RelativeNerveSimplex (strictFibrePower f) n.unop from s).family n.unop (𝟙 _)
  exact ⟨U.map v.op (t.1.2 0), (NatTrans.naturality_apply f v.op _).trans
    (congrArg (K.map v.op) (t.2 0))⟩

omit [Quasicategory S] in
/-- Pullbacks to a simplicial subset are pullbacks to the whole. -/
theorem descends_toBase_lift {B A : SSet.{u}} (r : B ⟶ A) (W : A.Subcomplex)
    (h : Subcomplex.range r ≤ W) (g : K' ⟶ (W : SSet.{u})) (hq : InnerFibration q) (v : K' ⟶ S)
    (hd : Descends q v (toBase r (g ≫ W.ι))) :
    Descends q v (toBase (Subcomplex.lift r h) g) := by
  have hle : family (Subcomplex.lift r h) g ≤ family r (g ≫ W.ι) := fun n x hx => by
    exact congrArg Subtype.val hx
  obtain ⟨e, he⟩ : ∃ e : (family (Subcomplex.lift r h) g : SSet.{u}) ⟶ family r (g ≫ W.ι),
      e = Subcomplex.homOfLE hle := ⟨_, rfl⟩
  have : ∀ n, IsIso (e.app n) := fun n => (isIso_iff_bijective _).2 (by
    subst he
    exact ⟨fun x y hxy => Subtype.ext (congrArg (fun w => w.val) hxy),
      fun y => ⟨⟨y.1, Subtype.ext y.2⟩, rfl⟩⟩)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  have heq : e ≫ toBase r (g ≫ W.ι) = toBase (Subcomplex.lift r h) g := by
    subst he
    rfl
  rw [← heq]
  exact hd.comp (MarkedPair.descends_of_isIso hq e)

/-- **CoCartesian sections over the image descend along the Čech nerve.** -/
theorem descends_lift_augmentation [Quasicategory K] (hq : IsCoCartesianFibration q)
    {f : U ⟶ K} (hf : leftFibrations f) (v : (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u}) ⟶ S) :
    Descends q v (Subcomplex.lift (strictCechNerve.augmentation f) (range_augmentation_le f)) := by
  refine MarkedPair.descends_of_forall_slice hq _ fun z => descends_toBase_lift _ _ _ _ hq.1 _ ?_
  obtain ⟨u, hu⟩ : z.1 ∈ imageVertices f := by simpa using z.2 (𝟙 _)
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStronglyInitial hf
    (altSlice.forget (const z : Δ[0] ⟶ (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u})) ≫
      (InfinityCat.fullSubcomplex K (imageVertices f)).ι)
    (HomInitial.isStronglyInitial_identity z) u
    (hu.trans (congrArg Subtype.val (SSet.yonedaEquiv_const z)).symm)
  exact descends_toBase_augmentation hq.1 _ f _ σ hσ

/-- The image of fibre tuples lies over vertices that lift. -/
theorem range_desc_fibreTuples_le (f : U ⟶ K) :
    Subcomplex.range (relativeContravariantNerve.desc (fibreTuplesImage f e)) ≤
      InfinityCat.fullSubcomplex K (imageVertices f) := by
  rintro n _ ⟨s, rfl⟩ v
  let t := (show ContravariantNerveSimplex (fibreTuples f e) n.unop from s).family n.unop (𝟙 _)
  exact ⟨U.map v.op (t.1.2 0), (NatTrans.naturality_apply f v.op _).trans
    (congrArg (K.map v.op) (t.2 0))⟩

/-- **CoCartesian sections over the image descend along the nerve of fibre tuples.** -/
theorem descends_lift_fibreTuples [Quasicategory K] (hq : IsCoCartesianFibration q)
    {f : U ⟶ K} (hf : leftFibrations f)
    (v : (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u}) ⟶ S) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0) :
    Descends q v (Subcomplex.lift (relativeContravariantNerve.desc (fibreTuplesImage f e))
      (range_desc_fibreTuples_le e f)) := by
  refine MarkedPair.descends_of_forall_slice hq _ fun z => descends_toBase_lift _ _ _ _ hq.1 _ ?_
  obtain ⟨u, hu⟩ : z.1 ∈ imageVertices f := by simpa using z.2 (𝟙 _)
  obtain ⟨σ, hσ⟩ := exists_lift_of_isStronglyInitial hf
    (altSlice.forget
        (const z : Δ[0] ⟶ (InfinityCat.fullSubcomplex K (imageVertices f) : SSet.{u})) ≫
      (InfinityCat.fullSubcomplex K (imageVertices f)).ι)
    (HomInitial.isStronglyInitial_identity z) u
    (hu.trans (congrArg Subtype.val (SSet.yonedaEquiv_const z)).symm)
  exact descends_toBase_fibreTuples e D η η₀ τ hq.1 _ f _ σ hσ hi₀ hη hη₀

end DerivedGeometry
