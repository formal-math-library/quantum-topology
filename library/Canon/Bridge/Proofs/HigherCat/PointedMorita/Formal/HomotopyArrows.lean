import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality

/-!
# Transformations of maps into a Segal space

A map into the space of arrows of a Segal space gives a natural transformation between the
functors of its maps of sources and of targets on the homotopy category of the constant
simplicial space, and a homotopy of maps into the space of points gives a natural isomorphism.
A homotopy of maps into the space of arrows makes these transformations commute and a map of
Segal spaces carries them to those of the images.

## Main definitions and results

* `HigherCat.HoPoint.edgeNat`, `HigherCat.HoPoint.homotopyNat`
* `HigherCat.HoPoint.edgeNat_comm`
* `HigherCat.HoPoint.arrow_map_edgeNat`, `HigherCat.HoPoint.arrow_map_homotopyNat`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat.HoPoint

variable {K : SSet.{u}} [SSet.KanComplex K] {hK : IsSegalSpace (constSimplicialSpace K)}
  {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- The functor of a map into the space of points. -/
noncomputable abbrev pointFunctor (f : K ⟶ Z _⦋0⦌) : HoPoint hK ⥤ HoPoint hZ :=
  map (constSpaceMap f ≫ constMap Z)

omit [SSet.KanComplex K] in
/-- Its value at a point. -/
theorem point_pointFunctor (f : K ⟶ Z _⦋0⦌) (x : HoPoint hK) :
    ((pointFunctor (hZ := hZ) f).obj x).point = f.app (op ⦋0⦌) x.point :=
  constMap_app_zero_apply Z _

omit [SSet.KanComplex K] in
/-- A map carries the functor of a map to that of the image. -/
theorem pointFunctor_comp_map {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'}
    {K' : SSet.{u}} {hK' : IsSegalSpace (constSimplicialSpace K')} (φ : Z ⟶ Z') (a : K ⟶ K')
    {f : K ⟶ Z _⦋0⦌} {f' : K' ⟶ Z' _⦋0⦌} (h : a ≫ f' = f ≫ φ.app (op ⦋0⦌)) :
    pointFunctor (hK := hK) (hZ := hZ) f ⋙ map (hZ' := hZ') φ =
      map (hZ' := hK') (constSpaceMap a) ⋙ pointFunctor f' := by
  rw [← map_comp, ← map_comp, ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc, Category.assoc, constMap_naturality]

/-- The transformation of a map into the space of arrows. -/
noncomputable def edgeNat (E : K ⟶ Z _⦋1⦌) (f g : K ⟶ Z _⦋0⦌)
    (hf : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f)
    (hg : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g) :
    pointFunctor (hK := hK) (hZ := hZ) f ⟶ pointFunctor g where
  app x := edgeHom (E.app (op ⦋0⦌) x.point)
    ((congrArg (fun k => k.app (op ⦋0⦌) x.point) hf).trans (point_pointFunctor f x).symm)
    ((congrArg (fun k => k.app (op ⦋0⦌) x.point) hg).trans (point_pointFunctor g x).symm)
  naturality _ _ t :=
    (comp_map_comm_of_edgeMap E f g hf hg t _ (arrow_edgeHom _ _ _) _ (arrow_edgeHom _ _ _)).symm

section Edges

variable {E : K ⟶ Z _⦋1⦌} {f g : K ⟶ Z _⦋0⦌}
  {hf : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f}
  {hg : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g}

/-- The arrow of the transformation at a point. -/
theorem arrow_edgeNat (x : HoPoint hK) :
    arrow ((edgeNat (hK := hK) (hZ := hZ) E f g hf hg).app x) =
      HoArrow.ofEdge (E.app (op ⦋0⦌) x.point) :=
  arrow_edgeHom _ _ _

/-- The transformation of degenerate arrows is invertible. -/
theorem isIso_edgeNat_of_degenerate (h : E = f ≫ Z.σ 0) (x : HoPoint hK) :
    IsIso ((edgeNat (hK := hK) (hZ := hZ) E f g hf hg).app x) := by
  refine (isIso_iff _).2 ?_
  have h' : arrow ((edgeNat (hK := hK) (hZ := hZ) E f g hf hg).app x) =
      arrow (𝟙 ((pointFunctor (hK := hK) (hZ := hZ) f).obj x)) := by
    rw [arrow_edgeNat, arrow_id, point_pointFunctor, HoArrow.id_eq_ofEdge]
    exact congrArg HoArrow.ofEdge (congrArg (fun k => k.app (op ⦋0⦌) x.point) h)
  rw [h']
  exact (isIso_iff _).1 inferInstance

variable {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'} {K' : SSet.{u}}
  [SSet.KanComplex K'] {hK' : IsSegalSpace (constSimplicialSpace K')}

/-- A map carries the transformation to that of the image. -/
theorem arrow_map_edgeNat (φ : Z ⟶ Z') (a : K ⟶ K') {E' : K' ⟶ Z' _⦋1⦌} {f' g' : K' ⟶ Z' _⦋0⦌}
    {hf' : E' ≫ Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f'}
    {hg' : E' ≫ Z'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = g'}
    (h : a ≫ E' = E ≫ φ.app (op ⦋1⦌)) (x : HoPoint hK) :
    arrow ((map (hZ' := hZ') φ).map ((edgeNat (hK := hK) (hZ := hZ) E f g hf hg).app x)) =
      arrow ((edgeNat (hK := hK') (hZ := hZ') E' f' g' hf' hg').app
        ((map (hZ' := hK') (constSpaceMap a)).obj x)) := by
  rw [arrow_map, arrow_edgeNat, arrow_edgeNat, HoArrow.map_ofEdge]
  exact congrArg HoArrow.ofEdge (congrArg (fun k => k.app (op ⦋0⦌) x.point) h).symm

end Edges

section Homotopy

variable {L : SSet.{u}} [SSet.KanComplex L] {hL : IsSegalSpace (constSimplicialSpace L)} {f g : K ⟶ L}

/-- The arrow of a homotopy at a point. -/
noncomputable def homotopyHom (H : SSet.Homotopy f g) (x : HoPoint hK) :
    (map (hZ' := hL) (constSpaceMap f)).obj x ⟶ (map (constSpaceMap g)).obj x :=
  (exists_arrow_eq (pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) x.point))
    ((src_pathSpaceArrow _).trans
      (congrArg (fun k => k.app (op ⦋0⦌) x.point) (homotopyPath_ev_zero H)))
    ((tgt_pathSpaceArrow _).trans
      (congrArg (fun k => k.app (op ⦋0⦌) x.point) (homotopyPath_ev_one H)))).choose

omit [SSet.KanComplex K] in
/-- Its arrow is that of the path of the point. -/
theorem arrow_homotopyHom (H : SSet.Homotopy f g) (x : HoPoint hK) :
    arrow (homotopyHom (hL := hL) H x) =
      pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) x.point) :=
  Exists.choose_spec (p := fun a => arrow a = _) _

omit [SSet.KanComplex K] in
/-- The arrows of a homotopy are natural. -/
theorem homotopyHom_natural (H : SSet.Homotopy f g) {x y : HoPoint hK} (t : x ⟶ y) :
    (map (hZ' := hL) (constSpaceMap f)).map t ≫ homotopyHom H y =
      homotopyHom H x ≫ (map (constSpaceMap g)).map t := by
  have := kanComplex_pathSpace L
  have key : ∀ (f' g' : K ⟶ L), homotopyPath H ≫ pathSpace.ev L 0 = f' →
      homotopyPath H ≫ pathSpace.ev L 1 = g' →
      ∀ (a : (map (hZ' := hL) (constSpaceMap f')).obj x ⟶ (map (constSpaceMap g')).obj x)
        (b : (map (hZ' := hL) (constSpaceMap f')).obj y ⟶ (map (constSpaceMap g')).obj y),
        arrow a = pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) x.point) →
        arrow b = pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) y.point) →
          (map (constSpaceMap f')).map t ≫ b = a ≫ (map (constSpaceMap g')).map t := by
    rintro f' g' rfl rfl a b ha hb
    let hP : IsSegalSpace (constSimplicialSpace (pathSpace L)) := isSegalSpace_const _
    let w := (map (hZ := hK) (hZ' := hP) (constSpaceMap (homotopyPath H))).map t
    have hw : ∀ i, (map (hZ' := hL) (constSpaceMap (homotopyPath H ≫ pathSpace.ev L i))).map t =
        (map (hZ' := hL) (constSpaceMap (pathSpace.ev L i))).map w := fun i => by
      refine arrow_injective ((arrow_map _ t).trans (Eq.trans ?_ (arrow_map _ w).symm))
      rw [show arrow w = HoArrow.map (constSpaceMap (homotopyPath H)) (arrow t) from
        arrow_map (hZ' := hP) _ t, HoArrow.map_map, ← Functor.map_comp]
    rw [hw, hw]
    exact (pathSpaceArrow_natural w a ha b hb).symm
  exact key f g (homotopyPath_ev_zero H) (homotopyPath_ev_one H) _ _ (arrow_homotopyHom H x)
    (arrow_homotopyHom H y)

end Homotopy

section Points

variable [SSet.KanComplex (Z _⦋0⦌)] {f g : K ⟶ Z _⦋0⦌}

/-- The transformation of a homotopy of maps into the space of points. -/
noncomputable def homotopyNat (H : SSet.Homotopy f g) :
    pointFunctor (hK := hK) (hZ := hZ) f ⟶ pointFunctor g where
  app x := (map (hZ := isSegalSpace_const (Z _⦋0⦌)) (constMap Z)).map (homotopyHom H x)
  naturality x y t := by
    have e : ∀ k : K ⟶ Z _⦋0⦌, (pointFunctor (hK := hK) (hZ := hZ) k).map t =
        (map (hZ := isSegalSpace_const (Z _⦋0⦌)) (hZ' := hZ) (constMap Z)).map
          ((map (constSpaceMap k)).map t) := fun k => by
      refine arrow_injective ((arrow_map _ t).trans (Eq.trans ?_ (arrow_map (constMap Z)
        ((map (hZ' := isSegalSpace_const (Z _⦋0⦌)) (constSpaceMap k)).map t)).symm))
      exact (HoArrow.map_map _ _ _).symm.trans (congrArg (HoArrow.map (constMap Z))
        (arrow_map (hZ' := isSegalSpace_const (Z _⦋0⦌)) _ t).symm)
    rw [e, e]
    exact ((Functor.map_comp _ _ _).symm.trans ((congrArg _ (homotopyHom_natural H t)).trans
      (Functor.map_comp _ _ _)))

omit [SSet.KanComplex K] in
/-- The arrow of the transformation at a point. -/
theorem arrow_homotopyNat (H : SSet.Homotopy f g) (x : HoPoint hK) :
    arrow ((homotopyNat (hK := hK) (hZ := hZ) H).app x) =
      (pathSpaceArrow ((homotopyPath H).app (op ⦋0⦌) x.point)).map (constMap Z) :=
  congrArg (fun a => HoArrow.map (constMap Z) a)
    (arrow_homotopyHom (hL := isSegalSpace_const (Z _⦋0⦌)) H x)

omit [SSet.KanComplex K] in
/-- It is invertible. -/
theorem isIso_homotopyNat (H : SSet.Homotopy f g) (x : HoPoint hK) :
    IsIso ((homotopyNat (hK := hK) (hZ := hZ) H).app x) :=
  have : IsIso (homotopyHom (hL := isSegalSpace_const (Z _⦋0⦌)) H x) := isIso_constSpace _
  inferInstanceAs (IsIso ((map (hZ := isSegalSpace_const (Z _⦋0⦌)) (hZ' := hZ) (constMap Z)).map
    (homotopyHom H x)))

omit [SSet.KanComplex K] in
/-- A map carries the transformation of a homotopy to that of the image. -/
theorem arrow_map_homotopyNat {Z' : SimplicialObject SSet.{u}} {hZ' : IsSegalSpace Z'}
    [SSet.KanComplex (Z' _⦋0⦌)] {K' : SSet.{u}}
    {hK' : IsSegalSpace (constSimplicialSpace K')} (φ : Z ⟶ Z') (a : K ⟶ K') {f' g' : K' ⟶ Z' _⦋0⦌}
    (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (h : a ▷ (Δ[1] : SSet.{u}) ≫ H'.h = H.h ≫ φ.app (op ⦋0⦌)) (x : HoPoint hK) :
    arrow ((map (hZ' := hZ') φ).map ((homotopyNat (hK := hK) (hZ := hZ) H).app x)) =
      arrow ((homotopyNat (hK := hK') (hZ := hZ') H').app
        ((map (hZ' := hK') (constSpaceMap a)).obj x)) := by
  rw [arrow_map, arrow_homotopyNat, arrow_homotopyNat, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathSpaceArrow_map]
  refine congrArg (fun Q => (pathSpaceArrow Q).map (constMap Z')) ?_
  have e : homotopyPath H ≫ (ihom Δ[1]).map (φ.app (op ⦋0⦌)) = a ≫ homotopyPath H' := by
    rw [homotopyPath, homotopyPath, ← MonoidalClosed.curry_natural_right,
      ← MonoidalClosed.curry_natural_left, Category.assoc, ← h]
    simp only [← Category.assoc]
    congr 2
  exact congrArg (fun k => k.app (op ⦋0⦌) x.point) e

/-- A homotopy of maps into the space of arrows makes the transformations commute with those of
the homotopies of the ends. -/
theorem edgeNat_comm [SSet.KanComplex (Z _⦋1⦌)] {E E' : K ⟶ Z _⦋1⦌}
    (H : SSet.Homotopy E E') {k k' : K ⟶ Z _⦋0⦌} (H₀ : SSet.Homotopy f g)
    (H₁ : SSet.Homotopy k k')
    (h₀ : H.h ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = H₀.h)
    (h₁ : H.h ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = H₁.h)
    (hf : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = f)
    (hk : E ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = k)
    (hg : E' ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = g)
    (hk' : E' ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = k') :
    edgeNat (hK := hK) (hZ := hZ) E f k hf hk ≫ homotopyNat H₁ =
      homotopyNat H₀ ≫ edgeNat E' g k' hg hk' := by
  refine NatTrans.ext (funext fun x => ?_)
  -- the arrow of the path of the point and its images at the ends
  let τ := homotopyHom (hK := hK) (hL := isSegalSpace_const (Z _⦋1⦌)) H x
  have hend : ∀ (d : Z _⦋1⦌ ⟶ Z _⦋0⦌) {u v : K ⟶ Z _⦋0⦌} (G : SSet.Homotopy u v),
      H.h ≫ d = G.h → arrow ((pointFunctor (hZ := hZ) d).map τ) =
        arrow ((homotopyNat (hK := hK) (hZ := hZ) G).app x) := fun d u v G hG => by
    rw [arrow_map, arrow_homotopyHom, ← HoArrow.map_map, pathSpaceArrow_map, arrow_homotopyNat]
    refine congrArg (fun Q => (pathSpaceArrow Q).map (constMap Z)) ?_
    exact congrArg (fun t => t.app (op ⦋0⦌) x.point) ((Category.id_comp _).symm.trans
      (homotopyPath_comp H G (𝟙 K) d (by rw [MonoidalCategory.id_whiskerRight, Category.id_comp,
        hG])))
  have hpt : ∀ (d : Z _⦋1⦌ ⟶ Z _⦋0⦌) {F : K ⟶ Z _⦋1⦌} {u : K ⟶ Z _⦋0⦌}, F ≫ d = u →
      (pointFunctor (hK := hK) (hZ := hZ) u).obj x =
        (pointFunctor (hZ := hZ) d).obj
          ((map (hZ' := isSegalSpace_const (Z _⦋1⦌)) (constSpaceMap F)).obj x) := by
    rintro d F u rfl
    rfl
  have key := comp_map_comm_of_edgeMap (hZ := hZ) (𝟙 (Z _⦋1⦌))
    (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (Category.id_comp _) (Category.id_comp _) τ
    (eqToHom (hpt _ hf).symm ≫ (edgeNat (hK := hK) (hZ := hZ) E f k hf hk).app x ≫
      eqToHom (hpt _ hk)) ((arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (arrow_edgeNat _))
    (eqToHom (hpt _ hg).symm ≫ (edgeNat (hK := hK) (hZ := hZ) E' g k' hg hk').app x ≫
      eqToHom (hpt _ hk')) ((arrow_eqToHom_comp_comp_eqToHom _ _ _).trans (arrow_edgeNat _))
  have e₁ : (pointFunctor (hZ := hZ) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).map τ =
      eqToHom (hpt _ hk).symm ≫ (homotopyNat (hZ := hZ) H₁).app x ≫ eqToHom (hpt _ hk') :=
    arrow_injective ((hend _ H₁ h₁).trans (arrow_eqToHom_comp_comp_eqToHom _ _ _).symm)
  have e₀ : (pointFunctor (hZ := hZ) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)).map τ =
      eqToHom (hpt _ hf).symm ≫ (homotopyNat (hZ := hZ) H₀).app x ≫ eqToHom (hpt _ hg) :=
    arrow_injective ((hend _ H₀ h₀).trans (arrow_eqToHom_comp_comp_eqToHom _ _ _).symm)
  rw [e₁, e₀] at key
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    cancel_epi] at key
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at key
  exact key

end Points

end HigherCat.HoPoint
