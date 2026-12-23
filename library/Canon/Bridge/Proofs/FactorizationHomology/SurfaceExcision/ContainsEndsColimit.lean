import Canon.Bridge.Proofs.FactorizationHomology.Agree.SliceFinal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CollarExcision
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones

/-!
# The cocone of preimages on the subsets with both end points

For a map `F` on surfaces with descent along discs, the cocone of the inclusions of the preimages
is a colimit cocone on the disc-like open subsets of `[-1, 1]` that contain both end points: it is
the cylinder of the diagram of open subsets below the surface.

## Main results

* `FactorizationHomology.Bridge.isColimitCocone_containsEnds`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool}

/-- The subsets with both end points, as an object property and as an ordered set. -/
def endsFunctor : IntervalOp.Disc.containsEnds.{u}.FullSubcategory ⥤ IntervalOp.EndsSet.{u} where
  obj U := ⟨⟨U.obj.down.1, U.obj.down.2, U.property⟩⟩
  map a := homOfLE a.hom.down.down

/-- The inverse of `endsFunctor`. -/
def endsInverse : IntervalOp.EndsSet.{u} ⥤ IntervalOp.Disc.containsEnds.{u}.FullSubcategory where
  obj t := ⟨⟨t.down.1, t.down.2.1⟩, t.down.2.2⟩
  map {X Y} a := ObjectProperty.homMk ⟨⟨(leOfHom a : X ≤ Y)⟩⟩

/-- The chains of subsets with both end points, in either form. -/
def endsChains : nerve IntervalOp.Disc.containsEnds.{u}.FullSubcategory ⟶
    nerve IntervalOp.EndsSet.{u} where
  app _ := ↾fun U ↦ U ⋙ endsFunctor
  naturality _ _ _ := rfl

theorem isIso_endsChains : IsIso endsChains.{u} :=
  ⟨{ app := fun _ ↦ ↾fun U ↦ U ⋙ endsInverse, naturality := fun _ _ _ ↦ rfl },
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
        InducedCategory.hom_ext (ULift.ext _ _ (Subsingleton.elim _ _)),
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The open subsets of a surface given by the subsets with both end points. -/
abbrev endsOpens (M : Surface.{u} s) (f : C(M, ℝ)) (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalOp.EndsSet.{u} ⥤ M.OpensOver where
  obj t := ((ULift.up (M.preimageOpens f hf ⟨t.down.1, t.down.2.1⟩) :
    ULift.{u + 1} (Opens M)) : M.OpensOver)
  map a := homOfLE (WithTop.coe_le_coe.2 fun _ hx ↦ (leOfHom a) hx)

/-- The cylinder of the diagram of preimages below the surface is the nerve of the cocone of
inclusions. -/
theorem coneChain_endsOpens (M : Surface.{u} s) (f : C(M, ℝ))
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) :
    (endsChains.{u} ▷ Δ[1] ≫ coneChain (endsOpens M f hf) (⊤ : M.OpensOver)
        (fun _ ↦ le_top)) ≫ Mfld2Op.opensChains M =
      nerveMap IntervalOp.Disc.containsEnds.{u}.ι ▷ Δ[1] ≫
        InfinityCat.nerveCocone (Mfld2Op.preimage.cocone M f hf) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨U, t⟩ ↦ ?_
  let τ := fun i ↦ (stdSimplex.objEquiv t).toOrderHom i
  let a : IntervalOp.Disc.containsEnds.{u}.FullSubcategory → Fin 2 → M.OpensOver := fun V j ↦
    if j = 0 then (endsOpens M f hf).obj (endsFunctor.obj V) else ⊤
  let P := transformationFunctor (Mfld2Op.preimage.cocone M f hf).ι
  have hobj : ∀ V j, M.opensFunctor.obj (a V j) = P.obj (j, V.obj) := fun V j ↦ by
    fin_cases j <;> rfl
  have hmap : ∀ {V V' : IntervalOp.Disc.containsEnds.{u}.FullSubcategory} (g : V ⟶ V') {j j'}
      (hj : j ⟶ j') (h : a V j ⟶ a V' j'),
      M.opensFunctor.map h ≍ P.map ((hj, g.hom) : (j, V.obj) ⟶ (j', V'.obj)) := by
    intro V V' g j j' hj h
    fin_cases j <;> fin_cases j'
    · refine heq_of_eq (Subtype.ext (funext fun i ↦ ?_))
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      refine Eq.symm ((congrArg (fun k ↦ k.1 (0 : Fin 1)) (Category.id_comp
        ((Mfld2Op.preimage.functor M f hf).map ((IntervalOp.Disc.single _).map g.hom)))).trans ?_)
      exact M.preimageComponent_of_eq_some f hf ((IntervalOp.Disc.single _).map g.hom)
        (i := (0 : Fin 1)) (j := (0 : Fin 1)) rfl
    · exact heq_of_eq (Category.comp_id ((Mfld2Op.preimage.cocone M f hf).ι.app V.obj)).symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom hj) (by decide)
    · exact heq_of_eq (Eq.trans (M.opensFunctor.map_id (⊤ : M.OpensOver))
        (Category.id_comp (𝟙 (Mfld2Op.preimage.cocone M f hf).pt)).symm)
  exact CategoryTheory.Functor.hext (fun i ↦ hobj (U.obj i) (τ i)) fun i i' φ ↦
    hmap (U.map φ) (homOfLE ((stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ)))
      (homOfLE (ite_le_ite ((stdSimplex.objEquiv t).toOrderHom.monotone (leOfHom φ))
        ((endsOpens M f hf).map (endsFunctor.map (U.map φ))).le le_top))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {F : (Mfld2Op.{u} s).1 ⟶ V} (hF : F ≫ q = (Mfld2Op.{u} s).2)

include hF

/-- With descent along discs, the cocone of preimages is a colimit on the subsets with both end
points. -/
theorem isColimitCocone_containsEnds (M : Surface.{u} s) {P : Opens M → Prop} {pts : Set M}
    (hdesc : HasDiscDescent (underlyingMap F hF) M P pts) (f : C(M, ℝ))
    (hf : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    {h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
      (underlying q : SSet.{u + 1})} {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (hh : h ≫ (underlying q).ι = (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf).2.1 ≫ F)
    (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  have := isIso_endsChains.{u}
  let G := opensValues (underlyingMap F hF) M
  have he : endsChains.{u} ▷ Δ[1] ≫
      coneChain (endsOpens M f hf) (⊤ : M.OpensOver) (fun _ ↦ le_top) ≫ G =
        nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h := by
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [G, opensValues, Category.assoc, hh, underlyingMap_ι]
    rw [← Category.assoc (Mfld2Op.opensMap M), Mfld2Op.opensMap_ι]
    exact congrArg (· ≫ Mfld2Op.ofNerve s ≫ F) (coneChain_endsOpens M f hf)
  have hcyl : IsColimitCylinder (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
      (G.app _ (elementVertex (⊤ : M.OpensOver))) := he ▸
    Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _
      (hdesc.isColimitCylinder_containsEnds f hf)
  have hxG : G.app _ (elementVertex (⊤ : M.OpensOver)) = x := by
    refine Subtype.ext (Eq.trans (congrArg (fun v :
        (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) _⦋0⦌ ↦
      F.app (Opposite.op ⦋0⦌) v.1) (Mfld2Op.opensMap_top M)) ?_)
    have h1 : (SSet.const (F.app _ (Mfld2Op.pt M)) :
        nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⟶ V) = SSet.const x.1 := by
      refine Eq.trans ?_ ((congrArg (· ≫ (underlying q).ι) hx).trans (SSet.const_comp _ _))
      rw [Category.assoc, hh]
      exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Mfld2Op.ofNerve s)
          (InfinityCat.ι₁_nerveCocone (Mfld2Op.preimage.cocone M f hf)))))).trans
        ((congrArg (· ≫ F) (SSet.const_comp _ _)).trans (SSet.const_comp _ _))).symm
    have h2 := congrArg (fun k ↦ k.app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm (show (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1) : Type (u + 1)) from
        ⟨⟨_, IntervalOp.isDiscLike_Ico_union_Ioc (show (-1 : ℝ) < 0 by norm_num) le_rfl
          (show (0 : ℝ) < 1 by norm_num)⟩⟩))) h1
    rw [SSet.const_app, SSet.const_app] at h2
    simp only [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply] at h2
    exact h2
  exact isColimitCocone_iff_isColimitCylinder.2 (hxG ▸ hcyl)

end FactorizationHomology.Bridge

end
