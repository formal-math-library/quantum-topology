/-
Two discs in the slit and the marked plane placed by maps of the real part and radial maps.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorEast
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductPaths

/-!
# Discs east of the marked point

Two discs are carried from the slit to the end of the marked plane in such a way that on every ray
greater real parts are nearer to the origin or all farther from it. So on the way two planes with
separated real parts, or in separated rings, stay apart, and the morphisms they give with the marked
plane are parametrised by a star-shaped space of maps; so are the ones at the end of the plane.

* `FactorizationHomology.Bridge.IsRayMonotone`: the condition; `isRayMonotone_slitEast`.
* `markedTwoDiscs`: the marked plane and two discs; `joinBefore_inHom`, `joinAfter_inHom`.
* `eastMapsSet`: the maps satisfying an order; `IsSlitOrder`, `IsTailOrder`: the two orders.
* `slitDiscs`, `tailDiscs`: the morphisms; `toTail`: from the first space to the second at the end.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### Rays -/

/-- On a ray a point of smaller real part goes nearer to the origin. -/
def IsRayMonotone (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) : Prop :=
  ∀ x y : Surface.plane.{w + 1} false, ∀ k : ℝ, 0 < k → discCoord g y = k • discCoord g x →
    (planeCoords.symm (ModelDisk.toPlane y)).re < (planeCoords.symm (ModelDisk.toPlane x)).re →
      k < 1

/-- The coordinate of a disc after moving the real part. -/
theorem exists_planeProd_point (a : IncreasingMap)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (x : Surface.plane.{w + 1} false) : ∃ x' : Surface.plane.{w + 1} false,
      discCoord (planeProd a IncreasingMap.id ≫ g) x = discCoord g x' ∧
        (planeCoords.symm (ModelDisk.toPlane x')).re =
          a (planeCoords.symm (ModelDisk.toPlane x)).re := by
  refine ⟨Hom.toContinuousMap (planeProd a IncreasingMap.id) x, ?_, ?_⟩
  · rw [discCoord, Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
  · rw [← planeComplexMap_apply_coord, planeComplexMap_planeProd]

theorem IsRayMonotone.rayBelow {g : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (hg : IsRayMonotone g) {a b : IncreasingMap} (h : ∀ x y, b x < a y) :
    RayBelow (discCoord (planeProd a IncreasingMap.id ≫ g))
      (discCoord (planeProd b IncreasingMap.id ≫ g)) := by
  intro x y k hk e
  obtain ⟨x', hx, hx'⟩ := exists_planeProd_point a g x
  obtain ⟨y', hy, hy'⟩ := exists_planeProd_point b g y
  exact hg x' y' k hk (hy ▸ hx ▸ e) (hx'.symm ▸ hy'.symm ▸ h _ _)

theorem isRayMonotone_sector (d : SectorData) : IsRayMonotone.{w} d.hom := by
  intro x y k hk e hre
  rw [discCoord, d.puncturedCoord_hom, discCoord, d.puncturedCoord_hom] at e
  have e' : Complex.exp (d.polar (planeCoords.symm (ModelDisk.toPlane y))) =
      Complex.exp ((Real.log k : ℝ) + d.polar (planeCoords.symm (ModelDisk.toPlane x))) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hk]
    exact e.trans (Complex.real_smul)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e'
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hn
  simp [SectorData.polar] at h1 h2
  have hn0 : (n : ℝ) = 0 := by
    have h3 := d.narrow (planeCoords.symm (ModelDisk.toPlane x)).im
      (planeCoords.symm (ModelDisk.toPlane y)).im
    have h4 := d.narrow (planeCoords.symm (ModelDisk.toPlane y)).im
      (planeCoords.symm (ModelDisk.toPlane x)).im
    have hpi := Real.pi_pos
    have : |(n : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn0] at h2
  have hi := d.angle.injective (a₁ := (planeCoords.symm (ModelDisk.toPlane y)).im)
    (a₂ := (planeCoords.symm (ModelDisk.toPlane x)).im) (by linarith)
  rw [hi] at h1
  have := d.radial.strictMono hre
  exact (Real.log_neg_iff hk).1 (by linarith)

theorem isRayMonotone_eastShear (s : I) : IsRayMonotone (eastShear.{w + 1} s) := by
  intro x y k hk e hre
  have hc : ∀ z : Surface.plane.{w + 1} false, discCoord (eastShear s) z =
      eastMap s (planeCoords.symm (ModelDisk.toPlane z)) := fun z => by
    rw [discCoord, puncturedCoord_comp,
      show eastShear.{w + 1} s ≫ puncturedIncl =
        complexPlaneHom (eastMap s) (isPlaneEmbedding_eastMap s) by
            dsimp [eastShear]
            exact liftPunctured_incl _ _,
      planeComplexMap_complexPlaneHom]
  rw [hc, hc] at e
  have h := congrArg Complex.re e
  simp [eastMap, -IncreasingMap.mix_apply] at h
  have hm := (IncreasingMap.mix s beyond IncreasingMap.exp).strictMono hre
  have hp := lt_mix_const (c := 0) (a := beyond) (b := IncreasingMap.exp) beyond_pos
    IncreasingMap.exp_pos s (planeCoords.symm (ModelDisk.toPlane x)).re
  by_contra hk1
  nlinarith [not_lt.1 hk1]

theorem isRayMonotone_slitEast (t : I) : IsRayMonotone (slitEast.{w + 1} t) :=
  forall_trans (p := SectorData.straight (sectorData 0 (0 + 2 * π) _ _) eastRound)
    (q := eastPath.symm) (fun _ => isRayMonotone_sector _) (fun s => forall_trans
      (p := eastShear) (q := SectorData.straight eastData eastRound) isRayMonotone_eastShear
      (fun _ => isRayMonotone_sector _) (σ s)) t
where
  /-- What holds along two paths holds along their composite. -/
  forall_trans {Y : Type _} [TopologicalSpace Y] {P : Y → Prop} {a b c : Y} {p : Path a b}
      {q : Path b c} (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) (t : I) : P (p.trans q t) := by
    rw [Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]

/-! ### The marked plane and two discs -/

/-- The marked plane and two separated discs of the punctured plane. -/
def markedTwoDiscs (f : Surface.plane.{w + 1} false ⟶ Surface.plane false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g g' : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h : InSeparated f g)
    (h' : InSeparated f g') (hd : DiscsApart g g') :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  tripleTo (markedEnd f hf0) (discIn g) (discIn g') (disjoint_markedEnd_discIn hf0 h)
    (disjoint_markedEnd_discIn hf0 h') (disjoint_range_comp_of_apart puncturedIncl hd)
    fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩

theorem markedTwoDiscs_congr {f f₁ : Surface.plane.{w + 1} false ⟶ Surface.plane false}
    {g g₁ g' g₁' : Surface.plane.{w + 1} false ⟶ puncturedPlane} (hf : f = f₁) (hg : g = g₁)
    (hg' : g' = g₁') (hf0 h h' hd hf0₁ h₁ h₁' hd₁) :
    markedTwoDiscs f hf0 g g' h h' hd = markedTwoDiscs f₁ hf0₁ g₁ g₁' h₁ h₁' hd₁ := by
  subst hf hg hg'
  rfl

theorem continuous_markedTwoDiscs {T : Type*} [TopologicalSpace T]
    (f : T → (Surface.plane.{w + 1} false ⟶ Surface.plane false)) (hf : Continuous f)
    (hf0 : ∀ t, Hom.toContinuousMap (f t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g g' : T → (Surface.plane.{w + 1} false ⟶ puncturedPlane)) (hg : Continuous g)
    (hg' : Continuous g') (h : ∀ t, InSeparated (f t) (g t)) (h' : ∀ t, InSeparated (f t) (g' t))
    (hd : ∀ t, DiscsApart (g t) (g' t)) :
    Continuous fun t => markedTwoDiscs (f t) (hf0 t) (g t) (g' t) (h t) (h' t) (hd t) :=
  continuous_tripleTo _ _ _ (hf.subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp (hg.prodMk continuous_const)).subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp (hg'.prodMk continuous_const)).subtype_mk _)
    _ _ _ _

/-- A disc attached, then a second one. -/
theorem joinBefore_inHom (f f' : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0 hf0')
    (g g' : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h h') (hc h₁ h₁' hd) :
    joinBefore MarkedPointSurface.plane (inHom f hf0 g h) ≫ inHom f' hf0' g' h' =
      markedTwoDiscs (f ≫ f') hc (discThrough g f' hf0') g' h₁ h₁' hd := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr rfl
  · exact tripleInr_congr (discThrough_incl g f' hf0').symm
  · exact tripleInr_congr (Category.id_comp _)

/-- Two discs of a plane, that plane attached. -/
theorem joinAfter_inHom (a b : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hab hc)
    (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h h₁ h₁' hd) :
    joinAfter markedPlane (pairTo (D := MarkedPointSurface.plane) (unmarkedFunctor.map a)
      (unmarkedFunctor.map b) hab hc) ≫ inHom f hf0 g h =
      markedTwoDiscs f hf0 (a ≫ g) (b ≫ g) h₁ h₁' hd := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (Category.id_comp _)
  · exact tripleInr_congr (Category.assoc _ _ _).symm
  · exact tripleInr_congr (Category.assoc _ _ _).symm

/-! ### Spaces of maps -/

/-- The values are those of increasing maps, the last extending to the origin. -/
def IsEastMaps (p : EastMaps) : Prop :=
  (IsIncreasing p.1.1 ∧ IsIncreasing p.1.2.1 ∧ IsIncreasing p.1.2.2) ∧
    (IsIncreasing p.2.1.1 ∧ IsIncreasing p.2.1.2) ∧
    IsIncreasing p.2.2.1 ∧ IsExtension p.2.2.1 p.2.2.2

theorem IsEastMaps.combo {p q : EastMaps} (hp : IsEastMaps p) (hq : IsEastMaps q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IsEastMaps (a • p + b • q) :=
  ⟨⟨hp.1.1.combo hq.1.1 ha hb hab, hp.1.2.1.combo hq.1.2.1 ha hb hab,
      hp.1.2.2.combo hq.1.2.2 ha hb hab⟩,
    ⟨hp.2.1.1.combo hq.2.1.1 ha hb hab, hp.2.1.2.combo hq.2.1.2 ha hb hab⟩,
    hp.2.2.1.combo hq.2.2.1 ha hb hab, hp.2.2.2.combo hq.2.2.2 hab⟩

/-- Maps satisfying an order. -/
def eastMapsSet (O : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop) :
    Set EastMaps :=
  {p | IsEastMaps p ∧ O p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1}

namespace eastMapsSet

variable {O : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop}
  (p : eastMapsSet O)

/-- The map of the marked plane. -/
abbrev be : IncreasingMap := p.2.1.1.1.map
/-- The map of the outer disc. -/
abbrev al : IncreasingMap := p.2.1.1.2.1.map
/-- The map of the inner disc. -/
abbrev al' : IncreasingMap := p.2.1.1.2.2.map
/-- The radial map of the outer disc. -/
abbrev ra : IncreasingMap := p.2.1.2.1.1.map
/-- The radial map of the inner disc. -/
abbrev rb : IncreasingMap := p.2.1.2.1.2.map
/-- The radial map of the marked plane. -/
abbrev rM : IncreasingMap := p.2.1.2.2.1.map

theorem extendsToOrigin : ExtendsToOrigin (rM p) :=
  p.2.1.2.2.2.extendsToOrigin p.2.1.2.2.1

/-- The point of given increasing maps. -/
def point (be al al' ra rb rM : IncreasingMap) (hM : ExtendsToOrigin rM)
    (h : O be al al' ra rb rM) : eastMapsSet O :=
  ⟨((⟨be, be.differentiable.continuous⟩, ⟨al, al.differentiable.continuous⟩,
      ⟨al', al'.differentiable.continuous⟩),
      (⟨ra, ra.differentiable.continuous⟩, ⟨rb, rb.differentiable.continuous⟩),
      ⟨rM, rM.differentiable.continuous⟩, (exists_isExtension hM).choose),
    ⟨⟨isIncreasing_continuousMap be, isIncreasing_continuousMap al,
      isIncreasing_continuousMap al'⟩,
    ⟨isIncreasing_continuousMap ra, isIncreasing_continuousMap rb⟩,
    isIncreasing_continuousMap rM, (exists_isExtension hM).choose_spec⟩, h⟩

theorem point_congr {be be' al al₁ al' al₁' ra ra' rb rb' rM rM' : IncreasingMap} (hM hM' h h')
    (e₁ : be = be') (e₂ : al = al₁) (e₃ : al' = al₁') (e₄ : ra = ra') (e₅ : rb = rb')
    (e₆ : rM = rM') :
    (point be al al' ra rb rM hM h : eastMapsSet O) =
      point be' al₁ al₁' ra' rb' rM' hM' h' := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  rfl

theorem continuous_point {T : Type*} [TopologicalSpace T] {be al al' ra rb rM : T → IncreasingMap}
    (hM : ∀ t, ExtendsToOrigin (rM t)) (h : ∀ t, O (be t) (al t) (al' t) (ra t) (rb t) (rM t))
    (h₁ : Continuous fun q : T × ℝ => be q.1 q.2) (h₂ : Continuous fun q : T × ℝ => al q.1 q.2)
    (h₃ : Continuous fun q : T × ℝ => al' q.1 q.2) (h₄ : Continuous fun q : T × ℝ => ra q.1 q.2)
    (h₅ : Continuous fun q : T × ℝ => rb q.1 q.2) (h₆ : Continuous fun q : T × ℝ => rM q.1 q.2)
    (hH : ∃ H : T → C(ℂ, ℝ), Continuous H ∧
      ∀ t, IsExtension ⟨rM t, (rM t).differentiable.continuous⟩ (H t)) :
    Continuous fun t =>
      (point (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t) : eastMapsSet O) := by
  obtain ⟨H, hH, he⟩ := hH
  have hc : Continuous fun t : T => (exists_isExtension (hM t)).choose :=
    (funext fun t => (exists_isExtension (hM t)).choose_spec.eq (he t) :
      (fun t => (exists_isExtension (hM t)).choose) = H) ▸ hH
  exact (((ContinuousMap.continuous_of_continuous_uncurry _ h₁).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ h₂).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h₃))).prodMk
    (((ContinuousMap.continuous_of_continuous_uncurry _ h₄).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h₅)).prodMk
      ((ContinuousMap.continuous_of_continuous_uncurry _ h₆).prodMk hc))).subtype_mk _

theorem continuous_coord {g : eastMapsSet O → C(ℝ, ℝ)} (hg : Continuous g) :
    Continuous fun q : eastMapsSet O × ℝ => g q.1 q.2 :=
  continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)

theorem continuous_be : Continuous fun q : eastMapsSet O × ℝ => be q.1 q.2 :=
  continuous_coord (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))

theorem continuous_al : Continuous fun q : eastMapsSet O × ℝ => al q.1 q.2 :=
  continuous_coord ((continuous_fst.comp continuous_snd).comp
    (continuous_fst.comp continuous_subtype_val))

theorem continuous_al' : Continuous fun q : eastMapsSet O × ℝ => al' q.1 q.2 :=
  continuous_coord ((continuous_snd.comp continuous_snd).comp
    (continuous_fst.comp continuous_subtype_val))

theorem continuous_ra : Continuous fun q : eastMapsSet O × ℝ => ra q.1 q.2 :=
  continuous_coord ((continuous_fst.comp continuous_fst).comp
    (continuous_snd.comp continuous_subtype_val))

theorem continuous_rb : Continuous fun q : eastMapsSet O × ℝ => rb q.1 q.2 :=
  continuous_coord ((continuous_snd.comp continuous_fst).comp
    (continuous_snd.comp continuous_subtype_val))

theorem continuous_rM : Continuous fun q : eastMapsSet O × ℝ => rM q.1 q.2 :=
  continuous_coord ((continuous_fst.comp continuous_snd).comp
    (continuous_snd.comp continuous_subtype_val))

theorem exists_extension : ∃ H : eastMapsSet O → C(ℂ, ℝ), Continuous H ∧
    ∀ p, IsExtension ⟨rM p, (rM p).differentiable.continuous⟩ (H p) :=
  ⟨fun p => p.1.2.2.2, (continuous_snd.comp continuous_snd).comp
    (continuous_snd.comp continuous_subtype_val), fun p => p.2.1.2.2.2⟩

theorem continuous_endPlane :
    Continuous fun p : eastMapsSet O => planeProd.{w + 1} (be p) IncreasingMap.id ≫
      planeRadial (rM p) (extendsToOrigin p) :=
  (Surface.continuous_comp false _ _ _).comp ((continuous_planeProd _ _ continuous_be
    continuous_snd).prodMk (continuous_planeRadial _ (fun p => extendsToOrigin p)
      (fun p z => p.1.2.2.2 z)
      (continuous_eval.comp ((((continuous_snd.comp continuous_snd).comp
        (continuous_snd.comp continuous_subtype_val)).comp continuous_fst).prodMk continuous_snd))
      fun p z hz => p.2.1.2.2.2.2 z hz))

end eastMapsSet

open eastMapsSet

/-- The discs are apart, inside the rings of the marked plane. -/
structure IsSlitOrder (be al al' ra rb rM : ℝ → ℝ) : Prop where
  zero : be 0 = 0
  discs : EastApart al al' ra rb
  disc : ∀ x y, ra y < rM x
  disc' : ∀ x y, rb y < rM x

/-- The discs and the marked plane are apart at the end of the plane. -/
structure IsTailOrder (be al al' ra rb rM : ℝ → ℝ) : Prop where
  zero : be 0 = 0
  pos : ∀ x, 0 < al x
  pos' : ∀ x, 0 < al' x
  discs : EastApart al al' ra rb
  disc : EastApart al be ra rM
  disc' : EastApart al' be rb rM

theorem starConvex_slitOrder {q : EastMaps} (hq : q ∈ eastMapsSet IsSlitOrder)
    (hr : ∀ x y, q.2.1.1 y < q.2.1.2 x) (ha : ∀ x y, q.1.2.2 x < q.1.2.1 y) :
    StarConvex ℝ q (eastMapsSet IsSlitOrder) := by
  intro p hp a b h₀ h₁ hab
  refine ⟨hq.1.combo hp.1 h₀ h₁ hab, ?_, EastApart.combo hr ha hp.2.discs h₀ h₁ hab,
    fun x y => combo_lt (hq.2.disc x y) (hp.2.disc x y) h₀ h₁ hab,
    fun x y => combo_lt (hq.2.disc' x y) (hp.2.disc' x y) h₀ h₁ hab⟩
  show a * q.1.1 0 + b * p.1.1 0 = 0
  rw [hq.2.zero, hp.2.zero, mul_zero, mul_zero, add_zero]

theorem starConvex_tailOrder {q : EastMaps} (hq : q ∈ eastMapsSet IsTailOrder)
    (hr₁ : ∀ x y, q.2.1.1 y < q.2.1.2 x) (hr₂ : ∀ x y, q.2.1.2 y < q.2.2.1 x)
    (ha₁ : ∀ x y, q.1.2.2 x < q.1.2.1 y) (ha₂ : ∀ x y, q.1.1 x < q.1.2.2 y) :
    StarConvex ℝ q (eastMapsSet IsTailOrder) := by
  intro p hp a b h₀ h₁ hab
  refine ⟨hq.1.combo hp.1 h₀ h₁ hab, ?_,
    fun x => combo_const_lt (hq.2.pos x) (hp.2.pos x) h₀ h₁ hab,
    fun x => combo_const_lt (hq.2.pos' x) (hp.2.pos' x) h₀ h₁ hab,
    EastApart.combo hr₁ ha₁ hp.2.discs h₀ h₁ hab,
    EastApart.combo (fun x y => (hr₁ 0 y).trans (hr₂ x 0))
      (fun x y => (ha₂ x 0).trans (ha₁ 0 y)) hp.2.disc h₀ h₁ hab,
    EastApart.combo hr₂ ha₂ hp.2.disc' h₀ h₁ hab⟩
  show a * q.1.1 0 + b * p.1.1 0 = 0
  rw [hq.2.zero, hp.2.zero, mul_zero, mul_zero, add_zero]

/-! ### The morphisms -/

theorem discsApart_slit {g : Surface.plane.{w + 1} false ⟶ puncturedPlane} (hg : IsRayMonotone g)
    {al al' ra rb : IncreasingMap} (h : EastApart al al' ra rb) :
    DiscsApart ((planeProd al' IncreasingMap.id ≫ g) ≫ radialPunctured rb)
      ((planeProd al IncreasingMap.id ≫ g) ≫ radialPunctured ra) := fun x y e => by
  rcases h with h | ⟨h, h'⟩
  exacts [discsApart_radial h y x e.symm,
    discsApart_radial_of_rayBelow (hg.rayBelow h) h' y x e.symm]

/-- Two discs on the way and the marked plane placed by the maps. -/
def slitDiscs (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (hg : IsRayMonotone g)
    (p : eastMapsSet IsSlitOrder) :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  markedTwoDiscs (planeProd (be p) IncreasingMap.id ≫ planeRadial (rM p) (extendsToOrigin p))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero p.2.2.zero rfl)
      (toContinuousMap_planeRadial_zero _))
    ((planeProd (al' p) IncreasingMap.id ≫ g) ≫ radialPunctured (rb p))
    ((planeProd (al p) IncreasingMap.id ≫ g) ≫ radialPunctured (ra p))
    (inSeparated_radial _ p.2.2.disc' _ _) (inSeparated_radial _ p.2.2.disc _ _)
    (discsApart_slit hg p.2.2.discs)

theorem continuous_slitDiscs {T : Type*} [TopologicalSpace T]
    {g : T → (Surface.plane.{w + 1} false ⟶ puncturedPlane)} (hgc : Continuous g)
    (hg : ∀ t, IsRayMonotone (g t)) :
    Continuous fun q : T × eastMapsSet IsSlitOrder => slitDiscs (g q.1) (hg q.1) q.2 := by
  have hd : ∀ {a r : eastMapsSet IsSlitOrder → IncreasingMap},
      (Continuous fun q : eastMapsSet IsSlitOrder × ℝ => a q.1 q.2) →
      (Continuous fun q : eastMapsSet IsSlitOrder × ℝ => r q.1 q.2) →
      Continuous fun q : T × eastMapsSet IsSlitOrder =>
        (planeProd.{w + 1} (a q.2) IncreasingMap.id ≫ g q.1) ≫ radialPunctured (r q.2) :=
    fun ha hr => (Surface.continuous_comp false _ _ _).comp
      (((Surface.continuous_comp false _ _ _).comp
        (((continuous_planeProd _ (fun _ => IncreasingMap.id) ha continuous_snd).comp
          continuous_snd).prodMk (hgc.comp continuous_fst))).prodMk
        ((continuous_radialPunctured _ hr).comp continuous_snd))
  exact continuous_markedTwoDiscs _ (continuous_endPlane.comp continuous_snd) _ _ _
    (hd continuous_al' continuous_rb) (hd continuous_al continuous_ra) _ _ _

/-- Two discs at the end of the plane and the marked plane placed by the maps. -/
def tailDiscs (p : eastMapsSet IsTailOrder) :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  markedTwoDiscs (planeProd (be p) IncreasingMap.id ≫ planeRadial (rM p) (extendsToOrigin p))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero p.2.2.zero rfl)
      (toContinuousMap_planeRadial_zero _))
    (eastStrip (al' p) (fun x => (p.2.2.pos' x).ne') ≫ radialPunctured (rb p))
    (eastStrip (al p) (fun x => (p.2.2.pos x).ne') ≫ radialPunctured (ra p))
    (inSeparated_eastApart p.2.2.pos' _ p.2.2.disc') (inSeparated_eastApart p.2.2.pos _ p.2.2.disc)
    (fun x y e => by
      rcases p.2.2.discs with h | ⟨h, h'⟩
      exacts [discsApart_radial h y x e.symm,
        discsApart_radial_of_rayBelow (rayBelow_eastStrip p.2.2.pos p.2.2.pos' h) h' y x e.symm])

theorem continuous_tailDiscs : Continuous tailDiscs.{w} := by
  have hd : ∀ {a r : eastMapsSet IsTailOrder → IncreasingMap} (ha : ∀ p x, 0 < a p x),
      (Continuous fun q : eastMapsSet IsTailOrder × ℝ => a q.1 q.2) →
      (Continuous fun q : eastMapsSet IsTailOrder × ℝ => r q.1 q.2) →
      Continuous fun p : eastMapsSet IsTailOrder =>
        eastStrip.{w} (a p) (fun x => (ha p x).ne') ≫ radialPunctured (r p) :=
    fun ha hac hr => (Surface.continuous_comp false _ _ _).comp
      ((continuous_liftPunctured _ (continuous_planeProd _ _ hac continuous_snd)
        fun p => planeProd_ne_zero fun x => (ha p x).ne').prodMk (continuous_radialPunctured _ hr))
  exact continuous_markedTwoDiscs _ continuous_endPlane _ _ _
    (hd (fun p => p.2.2.pos') continuous_al' continuous_rb)
    (hd (fun p => p.2.2.pos) continuous_al continuous_ra) _ _ _

/-- The maps on the way, as maps at the end of the plane. -/
def toTail (p : eastMapsSet IsSlitOrder) : eastMapsSet IsTailOrder :=
  point (be p) ((al p).comp beyond) ((al' p).comp beyond) (ra p) (rb p) (rM p) (extendsToOrigin p)
    ⟨p.2.2.zero, fun _ => beyond_pos _, fun _ => beyond_pos _,
      p.2.2.discs.imp id fun h => ⟨fun x y => beyond.strictMono (h.1 x y), h.2⟩,
      Or.inl p.2.2.disc, Or.inl p.2.2.disc'⟩

theorem continuous_toTail : Continuous toTail :=
  eastMapsSet.continuous_point _ _ continuous_be
    (beyond.differentiable.continuous.comp continuous_al)
    (beyond.differentiable.continuous.comp continuous_al') continuous_ra continuous_rb continuous_rM
    exists_extension

/-- At the end of the plane the discs on the way are those there. -/
theorem slitDiscs_attachSector (hg : IsRayMonotone attachSector.{w + 1})
    (p : eastMapsSet IsSlitOrder) : slitDiscs attachSector hg p = tailDiscs (toTail p) :=
  markedTwoDiscs_congr rfl
    (congrArg (· ≫ _) (attachSector_eq.{w} ▸ planeProd_eastStrip _ _ _))
    (congrArg (· ≫ _) (attachSector_eq.{w} ▸ planeProd_eastStrip _ _ _)) _ _ _ _ _ _ _ _

end FactorizationHomology.Bridge

end
