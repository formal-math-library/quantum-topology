/-
The laws of families of planes for the reading of a disk algebra of a category with trivial twist.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.ReadingProjections
import Canon.FactorizationHomology.Coefficient

/-!
# The laws of families of planes in the reading of a disk algebra

In the algebra of a braided category with trivial twist the loop of rotations of a plane goes to
the identity.  The projections of a family of planes are jointly faithful, so the reading kills
every whiskered turn.

## Main results

* `FactorizationHomology.Bridge.planesLaws_of_rotation`: the laws from the loop of rotations.
* `FactorizationHomology.Bridge.planesLaws_readFunctor`: the laws for the reading of the algebra.
-/

universe w u v u'

open CategoryTheory CategoryTheory.Limits Simplicial Opposite PrTensor PrTensor.PrOp.Fam
  InfinityCat InfinityCat.OperadicNerve Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

section Whisker

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} (F : DiskFunctor.{v, u'} hC P) {D D' D'' : {D : C // P D}}

/-- A loop acting trivially acts trivially after a morphism is composed on the right. -/
theorem DiskFunctor.map_pathPostcomp_eq_id {f : D.1 ⟶ D'.1} (α : Path f f)
    (hα : (F.map D D').map (pathClass α) = 𝟙 _) (g : D'.1 ⟶ D''.1) {h : D.1 ⟶ D''.1}
    (w : f ≫ g = h) :
    (F.map D D'').map (pathClass (pathPostcomp hC α g w w)) = 𝟙 _ := by
  ext x
  refine (cancel_mono ((F.mapComp f g h w).hom.app x)).1 ((F.mapComp_left α g w w x).trans ?_)
  rw [show ((F.map D D').map (X := ⟨f⟩) (Y := ⟨f⟩) (Path.Homotopic.Quotient.mk α)).app x =
    𝟙 _ from congrArg (fun η => NatTrans.app η x) hα, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A loop acting trivially acts trivially after a morphism is composed on the left. -/
theorem DiskFunctor.map_pathPrecomp_eq_id (f : D.1 ⟶ D'.1) {g : D'.1 ⟶ D''.1} (β : Path g g)
    (hβ : (F.map D' D'').map (pathClass β) = 𝟙 _) {h : D.1 ⟶ D''.1} (w : f ≫ g = h) :
    (F.map D D'').map (pathClass (pathPrecomp hC f β w w)) = 𝟙 _ := by
  ext x
  refine (cancel_mono ((F.mapComp f g h w).hom.app x)).1 ((F.mapComp_right f β w w x).trans ?_)
  rw [show ((F.map D' D'').map (X := ⟨g⟩) (Y := ⟨g⟩) (Path.Homotopic.Quotient.mk β)).app
      (((F.map D D').obj ⟨f⟩).obj x) = 𝟙 _ from congrArg (fun η => NatTrans.app η _) hβ]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Whisker

/-- The turn of one plane followed by a projection. -/
theorem toHom_turnPlane_comp_projectHom {l : ℕ} (i j : Fin l) (θ : ℝ) :
    (turnPlane i θ).toHom.{u} ≫ projectHom j =
      if j = i then projectHom i ≫ (turn 1 θ).toHom else projectHom j := by
  have hidx : ∀ q, Fam.Hom.index ((turnPlane i θ).toHom.{u} ≫ projectHom j) q =
      if q = j then some 0 else none := fun q => by
    rw [index_comp_projectHom, index_toHom, turnPlane_index]
    simp only [Option.some.injEq]
  have hright : ∀ q, Fam.Hom.index (projectHom.{u} i ≫ (turn 1 θ).toHom) q =
      if q = i then some 0 else none := fun q => by
    refine (Fam.Hom.index_comp _ _ q).trans ?_
    rw [index_projectHom]
    split_ifs
    · exact index_toHom.{u} (turn 1 θ) 0
    · rfl
  have hmap : planeMemberMap ((turnPlane i θ).toHom.{u} ≫ projectHom j) j =
      complexMap (turnPlane i θ) j := by
    rw [planeMemberMap_comp_projectHom _ (show Fam.Hom.index (turnPlane i θ).toHom.{u} j = some j by
      rw [index_toHom, turnPlane_index]), planeMemberMap_toHom]
  split_ifs with hj
  · subst hj
    refine planes_hom_ext (fun q => (hidx q).trans (hright q).symm) fun q => ?_
    by_cases hq : q = j
    · subst hq
      rw [hmap, planeMemberMap_comp_of_index _ _
        (show Fam.Hom.index (projectHom.{u} q) q = some 0 by rw [index_projectHom, if_pos rfl])
        (index_toHom.{u} (turn 1 θ) 0), planeMemberMap_projectHom, Function.comp_id,
        planeMemberMap_toHom]
      funext z
      simp [complexMap, turnPlane, turn]
    · rw [(component_of_index_none ((hidx q).trans (if_neg hq))).2,
        (component_of_index_none ((hright q).trans (if_neg hq))).2]
  · refine planes_hom_ext (fun q => (hidx q).trans (index_projectHom j q).symm) fun q => ?_
    by_cases hq : q = j
    · subst hq
      rw [hmap, planeMemberMap_projectHom, complexMap_turnPlane, if_neg hj]
      funext z
      simp
    · rw [(component_of_index_none ((hidx q).trans (if_neg hq))).2, planeMemberMap_projectHom]

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  (F : DiskFunctor.{v, u'} hC P) (hP : ∀ n, P (planes.{u} n))

/-- A functor whose projections are jointly equivalences and that kills the loop of rotations
satisfies the laws of families of planes. -/
theorem planesLaws_of_rotation
    (hproj : ∀ n, (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).IsEquivalence)
    (hrot : Kills (F.map (planesObj hP 1) (planesObj hP 1))
      fun t => (rotationIsotopy t).toHom.{u}) : PlanesLaws F hP := by
  refine ⟨fun m l f i g => ?_, hproj⟩
  let H : I → PlanesEmbedding l l := fun t => turnPlane i (2 * Real.pi * t)
  have hH : IsTameFamily fun t => (H t).toHom.{u} :=
    isTameFamily_toHom (isTame_turnPlane i (by fun_prop))
  have hH01 : H 0 = H 1 := by
    refine PlanesEmbedding.ext' rfl (funext fun j => ?_)
    simp [H, turnPlane, PlaneMap.rot_zero, PlaneMap.rot_two_pi]
  let R : Path (H 1).toHom.{u} (H 1).toHom :=
    ⟨⟨fun t => (H t).toHom, exists_path_of_maps (fun t j => hH.index_eq t 0 j) hH.continuous_map⟩,
      congrArg PlanesEmbedding.toHom hH01, rfl⟩
  have hR : (F.map (planesObj hP l) (planesObj hP l)).map (pathClass R) = 𝟙 _ := by
    have := hproj l
    ext x
    refine (Functor.pi' fun j : Fin l => planesMap F hP (projectHom j)).map_injective
      (funext fun j => ?_)
    have hj : (F.map (planesObj hP l) (planesObj hP 1)).map
        (pathClass (pathPostcomp hC R (projectHom j) rfl rfl)) = 𝟙 _ := by
      by_cases hji : j = i
      · subst hji
        let S : Path (rotationIsotopy 1).toHom.{u} (rotationIsotopy 1).toHom :=
          ⟨⟨fun t => (rotationIsotopy t).toHom,
            PlanesEmbedding.continuous_toHom rotationIsotopy _ (fun _ => rfl)
              continuous_rotationIsotopy⟩,
            congrArg PlanesEmbedding.toHom (PlanesEmbedding.ext' rfl (funext fun _ => by
              simp [rotationIsotopy, turn, PlaneMap.rot_zero, PlaneMap.rot_two_pi])), rfl⟩
        have hS : ∀ t, (pathPostcomp hC R (projectHom j) rfl rfl) t =
            projectHom j ≫ (rotationIsotopy t).toHom := fun t =>
          (toHom_turnPlane_comp_projectHom j j _).trans (if_pos rfl)
        have w : projectHom.{u} j ≫ (rotationIsotopy 1).toHom = (H 1).toHom ≫ projectHom j :=
          ((toHom_turnPlane_comp_projectHom j j _).trans (if_pos rfl)).symm
        rw [show pathPostcomp hC R (projectHom j) rfl rfl =
          pathPrecomp hC (projectHom j) S w w from Path.ext (funext hS)]
        exact F.map_pathPrecomp_eq_id (D := planesObj hP l) (D' := planesObj hP 1)
          (D'' := planesObj hP 1) _ S (hrot _ S fun _ => rfl) w
      · have hS : ∀ t, (pathPostcomp hC R (projectHom j) rfl rfl) t =
            (H 1).toHom ≫ projectHom j := fun t =>
          ((toHom_turnPlane_comp_projectHom i j _).trans (if_neg hji)).trans
            ((toHom_turnPlane_comp_projectHom i j _).trans (if_neg hji)).symm
        rw [show pathPostcomp hC R (projectHom j) rfl rfl =
          Path.refl ((H 1).toHom ≫ projectHom j) from Path.ext (funext hS), pathClass_refl]
        exact CategoryTheory.Functor.map_id _ _
    have h := F.mapComp_left (D := planesObj hP l) (D' := planesObj hP l)
      (D'' := planesObj hP 1) R (projectHom j) rfl rfl x
    have h' := congrArg (fun η => NatTrans.app η x) hj
    simp only at h'
    refine ((cancel_epi ((F.mapComp (D := planesObj hP l) (D' := planesObj hP l)
      (D'' := planesObj hP 1) (H 1).toHom (projectHom j) _ rfl).hom.app x)).1
        (h.symm.trans ((congrArg (· ≫ _) h').trans ?_))).trans
      ((planesMap F hP (projectHom j)).map_id _).symm
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  intro a p hp
  have hw : f.toHom.{u} ≫ ((H 1).toHom ≫ g.toHom) = a := (hp 1).symm.trans p.target
  rw [show p = pathPrecomp hC f.toHom (pathPostcomp hC R g.toHom rfl rfl) hw hw from
    Path.ext (funext fun t => hp t)]
  exact F.map_pathPrecomp_eq_id (D := planesObj hP m) (D' := planesObj hP l)
    (D'' := planesObj hP 1) _ _ (F.map_pathPostcomp_eq_id _ hR _ rfl) hw

section Reading

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hU : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : OperadicNerve.Fam U hU → Prop} {k : Type w} [CommRing k]
  (D : CellMap k (familyPart Q : SSet.{w + 2})) {X Y : {X : OperadicNerve.Fam U hU // Q X}}

/-- A loop whose triangle over an identity reads as a unit reads as the identity. -/
theorem readPath_eq_id_of_isUnit {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Y.1} (hg : g = 𝟙 _) (γ : Path f f)
    (γ' : Path f (f ≫ g)) (hγ : ∀ t, γ' t = γ t)
    (hu : (D.tri (partTriangle f g γ')).IsUnit) : readPath D γ = 𝟙 _ := by
  subst hg
  have he : readHom D f = readHom D f ≫ readHom D (𝟙 Y.1) := (readHom_comp_id D f).symm
  have h₁ : readCell D f (𝟙 Y.1) γ' = eqToHom he := (Tri.isUnit_mk_iff he).1 hu
  have h₂ := readCell_eq D (Category.comp_id f) γ' γ
    ((show γ' = γ.cast rfl (Category.comp_id f) from Path.ext (funext hγ)) ▸ Path.Homotopic.refl _)
  have h₃ : readComp D f (𝟙 Y.1) f (Category.comp_id f) = eqToHom he :=
    readCell_id_right D f _ (fun _ => (Category.comp_id f).symm) he
  rw [h₁, h₃] at h₂
  exact ((cancel_mono (eqToHom he)).1 (h₂.symm.trans (Category.id_comp _).symm))

end Reading

/-- The reading of the disk algebra of a braided category with trivial twist satisfies the laws
of families of planes. -/
theorem planesLaws_readFunctor {k : Type w} [CommRing k]
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (hA : IsDiskAlgebraOf 𝔸 A (Iso.refl _)) :
    PlanesLaws (readFunctor (diskData 𝔸)) (isDiskFamily_planes.{w}) := by
  refine planesLaws_of_rotation _ _ (isEquivalence_readProjections hA.1) fun a p hp => ?_
  obtain rfl : a = (rotationIsotopy 1).toHom := p.target.symm.trans (hp 1)
  have h₀ : (rotationIsotopy 1).toHom.{w + 1} = (rotationIsotopy 0).toHom :=
    p.source.symm.trans (hp 0)
  let γ := (isotopyPath.{w + 1} (rotationIsotopy 1) (PlanesEmbedding.refl 1) rotationIsotopy
    (fun _ => rfl) continuous_rotationIsotopy (PlanesEmbedding.ext' rfl rfl))
  have key : ∀ (h : planes.{w + 1} 1 ⟶ planes 1) (e : h = (rotationIsotopy 0).toHom),
      (partTriangle (P := fullPart IsDiskFamily.{w}) (X := planesObj isDiskFamily_planes 1)
        (Y := planesObj isDiskFamily_planes 1) (Z := planesObj isDiskFamily_planes 1)
        (rotationIsotopy 1).toHom (PlanesEmbedding.refl 1).toHom (γ.cast e rfl)).simplex =
      fullTurnCell := by
    rintro _ rfl
    rfl
  obtain ⟨-, htwist, -⟩ := hA.2
  have hid : twistCell A (Iso.refl (𝟭 A.carrier)) = 𝟙 (𝟙 (PrOp.Fam.single A)) :=
    Hom.multiIso_injective (by
      rw [twistCell, Hom.multiIso_homOfMultiIso]
      ext x
      rfl)
  have htri := CellMap.tri_eq_of_app_triangle 𝔸 (partTriangle (P := fullPart IsDiskFamily.{w})
      (X := planesObj isDiskFamily_planes 1) (Y := planesObj isDiskFamily_planes 1)
      (Z := planesObj isDiskFamily_planes 1) (rotationIsotopy 1).toHom
      (PlanesEmbedding.refl 1).toHom (γ.cast h₀ rfl))
    (𝟙 (PrOp.Fam.single A)) (𝟙 _) (h := 𝟙 _) (twistCell A (Iso.refl _))
    ((congrArg (𝔸.app (op ⦋2⦌)) (key _ h₀)).trans htwist)
  have hu : ((diskData 𝔸).tri (partTriangle (P := fullPart IsDiskFamily.{w})
      (X := planesObj isDiskFamily_planes 1) (Y := planesObj isDiskFamily_planes 1)
      (Z := planesObj isDiskFamily_planes 1) (rotationIsotopy 1).toHom
      (PlanesEmbedding.refl 1).toHom (γ.cast h₀ rfl))).IsUnit := by
    rw [show (diskData 𝔸).tri _ = _ from htri]
    exact ⟨(Category.comp_id _).symm, hid.trans (eqToHom_refl _ rfl).symm⟩
  ext x
  refine (readFunctor_map_mk (diskData 𝔸) (X := planesObj isDiskFamily_planes 1)
    (Y := planesObj isDiskFamily_planes 1) p x).trans ?_
  rw [readPath_eq_id_of_isUnit (diskData 𝔸) (X := planesObj isDiskFamily_planes 1)
    (Y := planesObj isDiskFamily_planes 1) (PlanesEmbedding.toHom_refl 1) p (γ.cast h₀ rfl)
    (fun t => (hp t).symm) hu]
  rfl

end FactorizationHomology.Bridge

end
