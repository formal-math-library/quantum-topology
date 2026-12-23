import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Universality
import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration

/-!
# Base change of left Kan extensions along right fibrations

A square of maps gives a map of collages.  If the square is cartesian and its map of bases is a
right fibration, the slices of the upper map lie trivially over those of the lower one, so the
map of collages carries pointwise left Kan extensions to pointwise left Kan extensions.

See more: Lurie, *Higher topos theory*, Proposition 4.3.3.10 and Section 2.1.

## Main definitions

* `SSet.mapCollage.mapSquare`

## Main results

* `InfinityCat.KanExtensions.isExtendedAt_mapSquare`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

noncomputable section

namespace SSet.mapCollage

variable {C C' D D' : SSet.{u}} {f : C ⟶ D} {f' : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'}
  (w : f ≫ b = a ≫ f')

/-- The map of collages of a commutative square. -/
def mapSquare : mapCollage f ⟶ mapCollage f' where
  app m := ↾fun z ↦
    { base := b.app m z.base
      time := z.time
      source := fun k g h ↦ a.app k (z.source g h)
      f_source := fun k g h ↦ by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app w k) (z.source g h)).symm.trans ?_
        exact (congrArg (b.app k) (z.f_source g h)).trans (NatTrans.naturality_apply b g z.base)
      map_source := fun k k' g φ h h' ↦
        (NatTrans.naturality_apply a φ _).symm.trans (congrArg (a.app k') (z.map_source g φ h h')) }
  naturality _ _ φ := by
    ext z
    refine Simplex.eq_of ?_ rfl fun _ _ _ _ ↦ rfl
    exact NatTrans.naturality_apply b φ z.base

@[reassoc]
theorem inclSource_mapSquare : inclSource f ≫ mapSquare w = a ≫ inclSource f' :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun l ↦
    Simplex.eq_of (ConcreteCategory.congr_hom (NatTrans.congr_app w m) l) rfl
      fun _ g _ _ ↦ NatTrans.naturality_apply a g l

@[reassoc]
theorem inclBase_mapSquare : inclBase f ≫ mapSquare w = b ≫ inclBase f' :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Simplex.eq_of (z := (inclBase f ≫ mapSquare w).app m y)
      (z' := (b ≫ inclBase f').app m y) rfl rfl fun _ _ _ h ↦ (false_of_time_one h).elim

@[reassoc]
theorem toBase_mapSquare : toBase f ≫ mapSquare w = mapSquare w ▷ Δ[1] ≫ toBase f' :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Simplex.eq_of rfl rfl fun _ _ _ _ ↦ rfl

variable (x : D _⦋0⦌)

/-- The map of the slices over a vertex given by a commutative square. -/
def sliceMap : (baseChange.complex f (overVertex.forget x) : SSet.{u}) ⟶
    (baseChange.complex f' (overVertex.forget (b.app _ x)) : SSet.{u}) :=
  Subcomplex.lift ((baseChange.complex f (overVertex.forget x)).ι ≫
    (overVertex.mapTo b x ⊗ₘ a)) (by
      rintro m - ⟨z, rfl⟩
      refine (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overVertex.mapTo_forget b x) m) z.1.1).trans ?_
      exact (congrArg (b.app m) z.2).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app w m) z.1.2))

@[reassoc]
theorem sliceMap_ι : sliceMap w x ≫ (baseChange.complex f' (overVertex.forget (b.app _ x))).ι =
    (baseChange.complex f (overVertex.forget x)).ι ≫ (overVertex.mapTo b x ⊗ₘ a) :=
  rfl

/-- The map of collages on the simplices of a slice. -/
theorem mapSquare_sliceSimplex {m : SimplexCategoryᵒᵖ}
    (z : (baseChange.complex f (overVertex.forget x) : SSet.{u}).obj m) :
    (mapSquare w).app _ (sliceSimplex f x z) =
      sliceSimplex f' (b.app _ x) ((sliceMap w x).app m z) :=
  Simplex.eq_of rfl rfl fun _ _ _ _ ↦ NatTrans.naturality_apply a _ _

/-- A cartesian square over a right fibration gives trivial fibrations of slices. -/
theorem rlp_sliceMap (hb : IsRightFibration_o b) (hpb : IsPullback a f f' b) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sliceMap w x) := by
  intro A B j hj
  refine ⟨fun {s t} sq ↦ ?_⟩
  have := trivialFibrations_mapTo hb x j hj
  let P := baseChange.complex f (overVertex.forget x)
  let P' := baseChange.complex f' (overVertex.forget (b.app _ x))
  have ew : ∀ {Z : SSet.{u}} (g : (overVertex (b.app _ x) ⊗ C' : SSet.{u}) ⟶ Z),
      s ≫ P.ι ≫ (overVertex.mapTo b x ⊗ₘ a) ≫ g = j ≫ t ≫ P'.ι ≫ g := fun g ↦ by
    rw [← sliceMap_ι_assoc w x g]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P'.ι ≫ g) sq.w).trans (Category.assoc _ _ _))
  have sq₁ : CommSq (s ≫ P.ι ≫ fst _ _) j (overVertex.mapTo b x) (t ≫ P'.ι ≫ fst _ _) := ⟨by
    have e := ew (fst _ _)
    simp only [Category.assoc] at e ⊢
    rwa [CartesianMonoidalCategory.tensorHom_fst] at e⟩
  have hP : ∀ {C D : SSet.{u}} {f : C ⟶ D} {y : D _⦋0⦌},
      (baseChange.complex f (overVertex.forget y)).ι ≫ fst _ _ ≫ overVertex.forget y =
        (baseChange.complex f (overVertex.forget y)).ι ≫ snd _ _ ≫ f := fun {_ _ _ _} ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2
  have hl : (t ≫ P'.ι ≫ snd _ _) ≫ f' = (sq₁.lift ≫ overVertex.forget x) ≫ b := by
    rw [Category.assoc sq₁.lift, ← overVertex.mapTo_forget, reassoc_of% sq₁.fac_right]
    simp only [Category.assoc, P', hP]
  let u := hpb.lift (t ≫ P'.ι ≫ snd _ _) (sq₁.lift ≫ overVertex.forget x) hl
  have hu : sq₁.lift ≫ overVertex.forget x = u ≫ f := (hpb.lift_snd _ _ hl).symm
  refine ⟨⟨⟨Subcomplex.lift (lift sq₁.lift u) ?_, ?_, ?_⟩⟩⟩
  · rintro m - ⟨z, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hu m) z
  · refine (cancel_mono P.ι).1 ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (j ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [CartesianMonoidalCategory.comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [CartesianMonoidalCategory.lift_fst, sq₁.fac_left, Category.assoc]
    · rw [CartesianMonoidalCategory.lift_snd]
      refine hpb.hom_ext ?_ ?_
      · rw [Category.assoc, hpb.lift_fst]
        have e := ew (snd _ _)
        simp only [Category.assoc] at e ⊢
        rw [CartesianMonoidalCategory.tensorHom_snd] at e
        exact e.symm
      · rw [Category.assoc, hpb.lift_snd, reassoc_of% sq₁.fac_left]
        simp only [Category.assoc, P, hP]
  · refine (cancel_mono P'.ι).1 ?_
    rw [Category.assoc, sliceMap_ι]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (overVertex.mapTo b x ⊗ₘ a)) (Subcomplex.lift_ι _ _))).trans ?_
    rw [CartesianMonoidalCategory.lift_map]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [CartesianMonoidalCategory.lift_fst, sq₁.fac_right, Category.assoc]
    · rw [CartesianMonoidalCategory.lift_snd, hpb.lift_fst, Category.assoc]

end SSet.mapCollage

namespace InfinityCat.KanExtensions

open SSet.mapCollage (IsSource inclBase mapSquare sliceMap toSlice)

variable {C C' D D' E : SSet.{u}} [SSet.Quasicategory E] {f : C ⟶ D} {f' : C' ⟶ D'}
  {a : C ⟶ C'} {b : D ⟶ D'}

/-- Pointwise left Kan extensions are stable under cartesian base change along right
fibrations. -/
theorem isExtendedAt_mapSquare (hb : SSet.IsRightFibration_o b) (hpb : IsPullback a f f' b)
    (G : SSet.mapCollage f' ⟶ E) (x : D _⦋0⦌)
    (hG : IsExtendedAt (IsSource f') G ((inclBase f').app _ (b.app _ x))) :
    IsExtendedAt (IsSource f) (mapSquare hpb.w.symm ≫ G) ((inclBase f).app _ x) := by
  have h := Canon.RelativeExtension.isColimitCylinder_precomp_of_rlp
    (SSet.mapCollage.rlp_sliceMap hpb.w.symm x hb hpb)
    (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (toSlice f' (b.app _ x)) hG)
  have e : toSlice f x ▷ Δ[1] ≫ sliceCylinder (IsSource f) ((inclBase f).app _ x) ≫
        mapSquare hpb.w.symm ≫ G =
      sliceMap hpb.w.symm x ▷ Δ[1] ≫ toSlice f' (b.app _ x) ▷ Δ[1] ≫
        sliceCylinder (IsSource f') ((inclBase f').app _ (b.app _ x)) ≫ G := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ congrArg (G.app m) ?_
    refine (NatTrans.naturality_apply (mapSquare hpb.w.symm) _ _).trans ?_
    exact congrArg ((SSet.mapCollage f').map _)
      (SSet.mapCollage.mapSquare_sliceSimplex hpb.w.symm x z.1)
  rw [← e] at h
  have h' := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv (toSlice f x)) h
  rw [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'
  have hv : (mapSquare hpb.w.symm ≫ G).app _ ((inclBase f).app _ x) =
      G.app _ ((inclBase f').app _ (b.app _ x)) :=
    congrArg (G.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.mapCollage.inclBase_mapSquare hpb.w.symm) _) x)
  show SSet.IsColimitCylinder _ _
  rw [hv]
  exact h'

end InfinityCat.KanExtensions
