/-
The two ways of attaching two discs at the marked point are isotopic.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LayerParameters
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.StarPaths

/-!
# Two discs attached at the marked point

The isotopy which glues two discs one after the other and joins the layers and the isotopy
through their product consist of morphisms given by three maps of the real part and three radial
maps. These maps form a star-shaped space, so the two isotopies are homotopic.

* `FactorizationHomology.Bridge.eastLayers`: the space of maps; `eastQuad`: the morphisms.
* `IsImagePath`: images of paths between given points, which concatenate.
* `tensorEast_homotopic`: the two isotopies are homotopic.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### Images of paths -/

section Image

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z) {x y z : Z}

/-- The path is the image of a path between the given points. -/
def IsImagePath (a b : X) (P : Path x y) : Prop :=
  ∃ p : Path a b, ∀ t, P t = f (p t)

variable {f}

theorem isImagePath_of_continuous {P : Path x y} (γ : I → X) (hγ : Continuous γ)
    (h : ∀ t, P t = f (γ t)) : IsImagePath f (γ 0) (γ 1) P :=
  ⟨⟨⟨γ, hγ⟩, rfl, rfl⟩, h⟩

theorem IsImagePath.trans {a b b' c : X} {P : Path x y} {Q : Path y z} (hP : IsImagePath f a b P)
    (hQ : IsImagePath f b' c Q) (e : b = b') : IsImagePath f a c (P.trans Q) := by
  subst e
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  refine ⟨p.trans q, fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

theorem isImagePath_trans_of_continuous {Z' : Type*} [TopologicalSpace Z'] {g : Z' → Z}
    {x' y' z' : Z'} {P₁ : Path x' y'} {P₂ : Path y' z'} {P : Path x z}
    (hP : ∀ t, P t = g (P₁.trans P₂ t)) (γ₁ γ₂ : I → X) (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (h₁ : ∀ t, g (P₁ t) = f (γ₁ t)) (h₂ : ∀ t, g (P₂ t) = f (γ₂ t)) (e : γ₁ 1 = γ₂ 0) :
    IsImagePath f (γ₁ 0) (γ₂ 1) P := by
  refine ⟨(⟨⟨γ₁, hγ₁⟩, rfl, rfl⟩ : Path (γ₁ 0) (γ₁ 1)).trans
    ((⟨⟨γ₂, hγ₂⟩, rfl, rfl⟩ : Path (γ₂ 0) (γ₂ 1)).cast e rfl), fun t => ?_⟩
  rw [hP]
  simp only [Path.trans_apply]
  split_ifs
  exacts [h₁ _, h₂ _]

theorem IsImagePath.congr {a a' b b' : X} {P : Path x y} (hP : IsImagePath f a b P) (ha : a = a')
    (hb : b = b') : IsImagePath f a' b' P := by
  subst ha hb
  exact hP

theorem IsImagePath.cast {a b : X} {P : Path x y} (hP : IsImagePath f a b P) {x' y' : Z}
    (hx : x' = x) (hy : y' = y) : IsImagePath f a b (P.cast hx hy) :=
  hP

end Image

/-! ### The space of maps -/

/-- The values of three maps of the real part and of three radial maps, the last with its
extension to the origin. -/
abbrev EastMaps : Type :=
  (C(ℝ, ℝ) × C(ℝ, ℝ) × C(ℝ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ)) × C(ℝ, ℝ) × C(ℂ, ℝ)

/-- The second of two layers is strictly nearer to the origin, or no farther and with smaller
real parts. -/
def EastApart (a b r r' : ℝ → ℝ) : Prop :=
  (∀ x y, r y < r' x) ∨ ((∀ x y, b x < a y) ∧ ∀ x, r x ≤ r' x)

/-- Maps which place two discs and the marked plane apart, inside the punctured surface. -/
structure IsEastOrder (be al al' ra rb rM : ℝ → ℝ) : Prop where
  zero : be 0 = 0
  pos : ∀ x, 0 < al x
  pos' : ∀ x, 0 < al' x
  outer : ∀ x, 2 < ra x
  outer' : ∀ x, 2 < rb x
  outerEnd : ∀ x, 2 < rM x
  discs : EastApart al al' ra rb
  disc : EastApart al be ra rM
  disc' : EastApart al' be rb rM

/-- The maps of the morphisms between the two isotopies. -/
def eastLayers : Set EastMaps :=
  {p | (IsIncreasing p.1.1 ∧ IsIncreasing p.1.2.1 ∧ IsIncreasing p.1.2.2) ∧
    (IsIncreasing p.2.1.1 ∧ IsIncreasing p.2.1.2) ∧
    (IsIncreasing p.2.2.1 ∧ IsExtension p.2.2.1 p.2.2.2) ∧
    IsEastOrder p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1}

theorem combo_lt {u v u' v' a b : ℝ} (h : u < v) (h' : u' < v') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * u + b * u' < a * v + b * v' := by
  rcases ha.eq_or_lt with e | e
  · obtain rfl : b = 1 := by linarith
    subst e
    simpa using h'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h e)
      (mul_le_mul_of_nonneg_left h'.le hb)

theorem combo_const_lt {c v v' a b : ℝ} (h : c < v) (h' : c < v') (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : c < a * v + b * v' := by
  simpa [← add_mul, hab] using combo_lt h h' ha hb hab

/-- A configuration apart in both senses is a centre. -/
theorem EastApart.combo {a b r r' a₂ b₂ r₂ r₂' : C(ℝ, ℝ)} (h₁ : ∀ x y, r y < r' x)
    (h₁' : ∀ x y, b x < a y) (h : EastApart a₂ b₂ r₂ r₂') {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) :
    EastApart ⇑(s • a + t • a₂) ⇑(s • b + t • b₂) ⇑(s • r + t • r₂) ⇑(s • r' + t • r₂') := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl fun x y => combo_lt (h₁ x y) (h x y) hs ht hst
  · exact Or.inr ⟨fun x y => combo_lt (h₁' x y) (h x y) hs ht hst, fun x =>
      add_le_add (mul_le_mul_of_nonneg_left (h₁ x x).le hs) (mul_le_mul_of_nonneg_left (h' x) ht)⟩

/-- The layers are star-shaped about configurations apart in both senses. -/
theorem starConvex_eastLayers {q : EastMaps} (hq : q ∈ eastLayers)
    (hr₁ : ∀ x y, q.2.1.1 y < q.2.1.2 x) (hr₂ : ∀ x y, q.2.1.2 y < q.2.2.1 x)
    (ha₁ : ∀ x y, q.1.2.2 x < q.1.2.1 y) (ha₂ : ∀ x y, q.1.1 x < q.1.2.2 y) :
    StarConvex ℝ q eastLayers := by
  intro p hp a b ha hb hab
  obtain ⟨⟨i₁, i₂, i₃⟩, ⟨i₄, i₅⟩, ⟨i₆, i₇⟩, o⟩ := hq
  obtain ⟨⟨j₁, j₂, j₃⟩, ⟨j₄, j₅⟩, ⟨j₆, j₇⟩, o'⟩ := hp
  refine ⟨⟨i₁.combo j₁ ha hb hab, i₂.combo j₂ ha hb hab, i₃.combo j₃ ha hb hab⟩,
    ⟨i₄.combo j₄ ha hb hab, i₅.combo j₅ ha hb hab⟩,
    ⟨i₆.combo j₆ ha hb hab, i₇.combo j₇ hab⟩, ?_,
    fun x => combo_const_lt (o.pos x) (o'.pos x) ha hb hab,
    fun x => combo_const_lt (o.pos' x) (o'.pos' x) ha hb hab,
    fun x => combo_const_lt (o.outer x) (o'.outer x) ha hb hab,
    fun x => combo_const_lt (o.outer' x) (o'.outer' x) ha hb hab,
    fun x => combo_const_lt (o.outerEnd x) (o'.outerEnd x) ha hb hab,
    EastApart.combo hr₁ ha₁ o'.discs ha hb hab,
    EastApart.combo (fun x y => (hr₁ 0 y).trans (hr₂ x 0))
      (fun x y => (ha₂ x 0).trans (ha₁ 0 y)) o'.disc ha hb hab,
    EastApart.combo hr₂ ha₂ o'.disc' ha hb hab⟩
  show a * q.1.1 0 + b * p.1.1 0 = 0
  rw [o.zero, o'.zero, mul_zero, mul_zero, add_zero]

/-! ### The morphisms -/

theorem discCoord_eastStrip {a : IncreasingMap} (ha : ∀ x, a x ≠ 0)
    (x : Surface.plane.{w + 1} false) :
    discCoord (eastStrip.{w} a ha) x =
      ⟨a (planeCoords.symm (ModelDisk.toPlane x)).re,
        (planeCoords.symm (ModelDisk.toPlane x)).im⟩ := by
  rw [discCoord, puncturedCoord_comp, liftPunctured_incl, planeComplexMap_planeProd]
  rfl

theorem rayBelow_eastStrip {a b : IncreasingMap} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (h : ∀ x y, b x < a y) :
    RayBelow (discCoord (eastStrip.{w} a fun x => (ha x).ne'))
      (discCoord (eastStrip.{w} b fun x => (hb x).ne')) := by
  intro x y k hk e
  rw [discCoord_eastStrip, discCoord_eastStrip] at e
  have e' : b (planeCoords.symm (ModelDisk.toPlane y)).re =
      k * a (planeCoords.symm (ModelDisk.toPlane x)).re :=
    (congrArg Complex.re e).trans (by simp)
  nlinarith [h (planeCoords.symm (ModelDisk.toPlane y)).re
    (planeCoords.symm (ModelDisk.toPlane x)).re, ha (planeCoords.symm (ModelDisk.toPlane x)).re]

theorem rayBelow_planeProd {a β : IncreasingMap} (ha : ∀ x, 0 < a x) (h : ∀ x y, β x < a y) :
    RayBelow (discCoord (eastStrip.{w} a fun x => (ha x).ne'))
      (planeComplexMap (planeProd.{w + 1} β IncreasingMap.id)) := by
  intro x z k hk e
  rw [discCoord_eastStrip, planeComplexMap_planeProd] at e
  have e' : β z.re = k * a (planeCoords.symm (ModelDisk.toPlane x)).re :=
    (congrArg Complex.re e).trans (by simp)
  nlinarith [h z.re (planeCoords.symm (ModelDisk.toPlane x)).re,
    ha (planeCoords.symm (ModelDisk.toPlane x)).re]

theorem inSeparated_eastApart {be al r rM : IncreasingMap} (hal : ∀ x, 0 < al x)
    (hM : ExtendsToOrigin rM) (h : EastApart al be r rM) :
    InSeparated (planeProd.{w + 1} be IncreasingMap.id ≫ planeRadial rM hM)
      (eastStrip al (fun x => (hal x).ne') ≫ radialPunctured r) := by
  rcases h with h | ⟨h, h'⟩
  · exact inSeparated_radial hM h _ _
  intro z x e
  rw [planeComplexMap_comp, planeComplexMap_planeRadial, Function.comp_apply,
    Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured] at e
  rcases eq_or_ne (planeComplexMap (planeProd.{w + 1} be IncreasingMap.id) z) 0 with h0 | h0
  · exact radialScale_ne_zero r (puncturedCoord_ne_zero _)
      (e.symm.trans (h0 ▸ radialScale_zero rM))
  · exact (rayBelow_planeProd hal h).radialScale_ne h' (puncturedCoord_ne_zero _) h0 e.symm

theorem quadSeparated_east {be al al' ra rb rM : IncreasingMap} (hM : ExtendsToOrigin rM)
    (h : IsEastOrder be al al' ra rb rM) :
    QuadSeparated (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (eastStrip.{w} al (fun x => (h.pos x).ne') ≫ radialPunctured ra)
      (eastStrip al' (fun x => (h.pos' x).ne') ≫ radialPunctured rb)
      (planeProd be IncreasingMap.id ≫ planeRadial rM hM) where
  outer_left := outSeparated_radial _ (fun x y => (squeeze_lt y).trans (h.outer x)) _
  outer_right := outSeparated_radial _ (fun x y => (squeeze_lt y).trans (h.outer' x)) _
  apart := by
    rcases h.discs with h' | ⟨h', h''⟩
    exacts [discsApart_radial h',
      discsApart_radial_of_rayBelow (rayBelow_eastStrip h.pos h.pos' h') h'']
  left_inner := inSeparated_eastApart h.pos hM h.disc
  right_inner := inSeparated_eastApart h.pos' hM h.disc'
  outer_inner _ hz := outer_inner_radial _ hM (fun x y => (squeeze_lt y).trans (h.outerEnd x)) _ hz

variable {S' S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- Two discs and the marked plane placed by the maps. -/
def eastQuad (p : eastLayers) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (eastStrip p.2.1.2.1.map (fun x => (p.2.2.2.2.pos x).ne') ≫ radialPunctured p.2.2.1.1.map)
    (eastStrip p.2.1.2.2.map (fun x => (p.2.2.2.2.pos' x).ne') ≫ radialPunctured p.2.2.1.2.map)
    (planeProd p.2.1.1.map IncreasingMap.id ≫
      planeRadial p.2.2.2.1.1.map (p.2.2.2.1.2.extendsToOrigin p.2.2.2.1.1))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero p.2.2.2.2.zero rfl)
      (toContinuousMap_planeRadial_zero _))
    (quadSeparated_east _ p.2.2.2.2)

theorem continuous_eastQuad : Continuous (eastQuad hr) := by
  have hv : Continuous fun p : eastLayers => (p : EastMaps) := continuous_subtype_val
  have ev : ∀ {g : eastLayers → C(ℝ, ℝ)}, Continuous g →
      Continuous fun q : eastLayers × ℝ => g q.1 q.2 := fun hg =>
    continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  refine continuous_muQuad hr _ (continuousOn_depth_const _) _ _ ?_ ?_ _ ?_ _ _
  · exact (Surface.continuous_comp false _ _ _).comp
      ((continuous_liftPunctured _ (continuous_planeProd _ _
        (ev ((continuous_fst.comp continuous_snd).comp (continuous_fst.comp hv)))
          continuous_snd) fun q => planeProd_ne_zero fun x => (q.2.2.2.2.pos x).ne').prodMk
        (continuous_radialPunctured _
          (ev ((continuous_fst.comp continuous_fst).comp (continuous_snd.comp hv)))))
  · exact (Surface.continuous_comp false _ _ _).comp
      ((continuous_liftPunctured _ (continuous_planeProd _ _
        (ev ((continuous_snd.comp continuous_snd).comp (continuous_fst.comp hv)))
          continuous_snd) fun q => planeProd_ne_zero fun x => (q.2.2.2.2.pos' x).ne').prodMk
        (continuous_radialPunctured _
          (ev ((continuous_snd.comp continuous_fst).comp (continuous_snd.comp hv)))))
  · exact (Surface.continuous_comp false _ _ _).comp
      ((continuous_planeProd _ _ (ev (continuous_fst.comp (continuous_fst.comp hv)))
          continuous_snd).prodMk
        (continuous_planeRadial _ (fun p => p.2.2.2.1.2.extendsToOrigin p.2.2.2.1.1)
          (fun p z => p.1.2.2.2 z)
          (continuous_eval.comp ((((continuous_snd.comp continuous_snd).comp
            (continuous_snd.comp hv)).comp continuous_fst).prodMk continuous_snd))
          fun p z hz => p.2.2.2.1.2.2 z hz))

/-- The point of given increasing maps. -/
def eastPoint (be al al' ra rb rM : IncreasingMap) (hM : ExtendsToOrigin rM)
    (h : IsEastOrder be al al' ra rb rM) : eastLayers :=
  ⟨((⟨be, be.differentiable.continuous⟩, ⟨al, al.differentiable.continuous⟩,
      ⟨al', al'.differentiable.continuous⟩),
      (⟨ra, ra.differentiable.continuous⟩, ⟨rb, rb.differentiable.continuous⟩),
      ⟨rM, rM.differentiable.continuous⟩, (exists_isExtension hM).choose),
    ⟨isIncreasing_continuousMap be, isIncreasing_continuousMap al,
      isIncreasing_continuousMap al'⟩,
    ⟨isIncreasing_continuousMap ra, isIncreasing_continuousMap rb⟩,
    ⟨isIncreasing_continuousMap rM, (exists_isExtension hM).choose_spec⟩, h⟩

theorem eastPoint_congr {be be' al al₁ al' al₁' ra ra' rb rb' rM rM' : IncreasingMap} (hM hM' h h')
    (e₁ : be = be') (e₂ : al = al₁) (e₃ : al' = al₁') (e₄ : ra = ra') (e₅ : rb = rb')
    (e₆ : rM = rM') :
    eastPoint be al al' ra rb rM hM h = eastPoint be' al₁ al₁' ra' rb' rM' hM' h' := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  rfl

theorem eastQuad_eastPoint (be al al' ra rb rM : IncreasingMap) (hM : ExtendsToOrigin rM)
    (h : IsEastOrder be al al' ra rb rM) (hf0) :
    eastQuad hr (eastPoint be al al' ra rb rM hM h) =
      muQuad hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (eastStrip al (fun x => (h.pos x).ne') ≫ radialPunctured ra)
        (eastStrip al' (fun x => (h.pos' x).ne') ≫ radialPunctured rb)
        (planeProd be IncreasingMap.id ≫ planeRadial rM hM) hf0 (quadSeparated_east hM h) :=
  rfl

theorem continuous_eastPoint {be al al' ra rb rM : I → IncreasingMap}
    (hM : ∀ t, ExtendsToOrigin (rM t))
    (h : ∀ t, IsEastOrder (be t) (al t) (al' t) (ra t) (rb t) (rM t))
    (h₁ : Continuous fun q : I × ℝ => be q.1 q.2) (h₂ : Continuous fun q : I × ℝ => al q.1 q.2)
    (h₃ : Continuous fun q : I × ℝ => al' q.1 q.2) (h₄ : Continuous fun q : I × ℝ => ra q.1 q.2)
    (h₅ : Continuous fun q : I × ℝ => rb q.1 q.2) (h₆ : Continuous fun q : I × ℝ => rM q.1 q.2)
    (hH : ∃ H : I → C(ℂ, ℝ), Continuous H ∧
      ∀ t, IsExtension ⟨rM t, (rM t).differentiable.continuous⟩ (H t)) :
    Continuous fun t => eastPoint (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t) := by
  obtain ⟨H, hH, he⟩ := hH
  have hc : Continuous fun t : I => (exists_isExtension (hM t)).choose :=
    (funext fun t => (exists_isExtension (hM t)).choose_spec.eq (he t) :
      (fun t => (exists_isExtension (hM t)).choose) = H) ▸ hH
  exact (((ContinuousMap.continuous_of_continuous_uncurry _ h₁).prodMk
    ((ContinuousMap.continuous_of_continuous_uncurry _ h₂).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h₃))).prodMk
    (((ContinuousMap.continuous_of_continuous_uncurry _ h₄).prodMk
      (ContinuousMap.continuous_of_continuous_uncurry _ h₅)).prodMk
      ((ContinuousMap.continuous_of_continuous_uncurry _ h₆).prodMk hc))).subtype_mk _

theorem exists_extension_const {a : IncreasingMap} (ha : ExtendsToOrigin a) :
    ∃ H : I → C(ℂ, ℝ), Continuous H ∧
      ∀ t, IsExtension ⟨a, a.differentiable.continuous⟩ (H t) :=
  (exists_isExtension ha).elim fun h hh => ⟨fun _ => h, continuous_const, fun _ => hh⟩

theorem exists_extension_mix {a b : IncreasingMap} (ha : ExtendsToOrigin a)
    (hb : ExtendsToOrigin b) :
    ∃ H : I → C(ℂ, ℝ), Continuous H ∧ ∀ t, IsExtension
      ⟨IncreasingMap.mix t a b, (IncreasingMap.mix t a b).differentiable.continuous⟩ (H t) := by
  obtain ⟨h, hh⟩ := exists_isExtension ha
  obtain ⟨h', hh'⟩ := exists_isExtension hb
  refine ⟨fun t => (1 - (t : ℝ)) • h + (t : ℝ) • h', by fun_prop, fun t => ?_⟩
  convert hh.combo hh' (sub_add_cancel (1 : ℝ) t) using 1
  ext x
  simp

theorem exists_extension_mix_comp {a b c : IncreasingMap} (ha : ExtendsToOrigin a)
    (hb : ExtendsToOrigin b) (hc : ExtendsToOrigin c) :
    ∃ H : I → C(ℂ, ℝ), Continuous H ∧ ∀ t, IsExtension
      ⟨(IncreasingMap.mix t a b).comp c,
        ((IncreasingMap.mix t a b).comp c).differentiable.continuous⟩ (H t) := by
  obtain ⟨H, hH, he⟩ := exists_extension_mix ha hb
  obtain ⟨k, hk⟩ := exists_isExtension hc
  exact ⟨fun t => extensionComp (H t) k,
    continuous_extensionComp.comp (hH.prodMk continuous_const),
    fun t => (he t).comp (isIncreasing_continuousMap _) hk⟩

/-! ### Morphisms of the isotopies -/

theorem InSeparated.of_radial {D : Surface.{w + 1} false}
    {f : Surface.plane.{w + 1} false ⟶ Surface.plane false} {g : D ⟶ puncturedPlane}
    {a : IncreasingMap} (ha : ExtendsToOrigin a)
    (h : InSeparated (f ≫ planeRadial a ha) (g ≫ radialPunctured a)) : InSeparated f g :=
  fun z x e => h z x (by
    rw [planeComplexMap_comp, planeComplexMap_planeRadial, Function.comp_apply,
      Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured, e])

theorem DiscsApart.of_radial {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {a : IncreasingMap} (h : DiscsApart (ga ≫ radialPunctured a) (gb ≫ radialPunctured a)) :
    DiscsApart ga gb :=
  fun x y e => h x y (by
    rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, e])

section Glue

variable {be al al' ra rb rM : IncreasingMap} (hM : ExtendsToOrigin rM)
  (hp : IsEastOrder be al al' ra rb rM)

theorem quadLeftDiscs_glueMu_east (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0)
    (ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h h' hab)
    (ea : ga ≫ radialPunctured innerRadial =
      eastStrip al (fun x => (hp.pos x).ne') ≫ radialPunctured ra)
    (eb : gb ≫ radialPunctured innerRadial =
      eastStrip al' (fun x => (hp.pos' x).ne') ≫ radialPunctured rb)
    (ef : f ≫ planeRadial innerRadial extendsToOrigin_innerRadial =
      planeProd be IncreasingMap.id ≫ planeRadial rM hM) :
    quadLeftDiscs S' f hf0 ga gb h h' hab ≫ glueMu hr =
      eastQuad hr (eastPoint be al al' ra rb rM hM hp) := by
  have hs : QuadSeparated (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (ga ≫ radialPunctured innerRadial) (gb ≫ radialPunctured innerRadial)
      (f ≫ planeRadial innerRadial extendsToOrigin_innerRadial) := by
    rw [ea, eb, ef]
    exact quadSeparated_east hM hp
  exact (quadLeftDiscs_glueMu hr f hf0 ga gb h h' hab hs).trans
    ((muQuad_congr hr (fun _ _ => rfl) ea eb ef _ _ _ _).trans
      (eastQuad_eastPoint hr be al al' ra rb rM hM hp
        (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero hp.zero rfl)
          (toContinuousMap_planeRadial_zero _))).symm)

theorem quadFirstDisc_glueMu_east (f f' : Surface.plane.{w + 1} false ⟶ Surface.plane false)
    (hf0 hf0') (g g' : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h h')
    (ea : g' ≫ radialPunctured innerRadial =
      eastStrip al (fun x => (hp.pos x).ne') ≫ radialPunctured ra)
    (eb : discThrough g f' hf0' ≫ radialPunctured innerRadial =
      eastStrip al' (fun x => (hp.pos' x).ne') ≫ radialPunctured rb)
    (ef : (f ≫ f') ≫ planeRadial innerRadial extendsToOrigin_innerRadial =
      planeProd be IncreasingMap.id ≫ planeRadial rM hM) :
    quadFirstDisc S' f hf0 g h ≫ (inBeside (unmarked S') f' hf0' g' h' ≫ glueMu hr) =
      eastQuad hr (eastPoint be al al' ra rb rM hM hp) := by
  have hs := quadSeparated_east.{w} hM hp
  rw [← ea, ← eb, ← ef] at hs
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueMu hr)
    (quadFirstDisc_inBeside f f' hf0 hf0' g g' h h' (hs.left_inner.of_radial _)
      (hs.right_inner.of_radial _) hs.apart.of_radial)).trans
        (quadLeftDiscs_glueMu_east hr hM hp _ _ _ _ _ _ _ ea eb ef))

theorem quadHalfDiscs_glueMu_east (ha hb : Surface.plane.{w + 1} false ⟶ Surface.plane false)
    (hd) (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (hf0)
    (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) (h)
    (ea : (ha ≫ g) ≫ radialPunctured innerRadial =
      eastStrip al (fun x => (hp.pos x).ne') ≫ radialPunctured ra)
    (eb : (hb ≫ g) ≫ radialPunctured innerRadial =
      eastStrip al' (fun x => (hp.pos' x).ne') ≫ radialPunctured rb)
    (ef : f ≫ planeRadial innerRadial extendsToOrigin_innerRadial =
      planeProd be IncreasingMap.id ≫ planeRadial rM hM) :
    quadHalfDiscs S' ha hb hd ≫ (inBeside (unmarked S') f hf0 g h ≫ glueMu hr) =
      eastQuad hr (eastPoint be al al' ra rb rM hM hp) := by
  have hs := quadSeparated_east.{w} hM hp
  rw [← ea, ← eb, ← ef] at hs
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueMu hr)
    (quadHalfDiscs_inBeside ha hb hd f hf0 g h (hs.left_inner.of_radial _)
      (hs.right_inner.of_radial _) hs.apart.of_radial)).trans
        (quadLeftDiscs_glueMu_east hr hM hp _ _ _ _ _ _ _ ea eb ef))

end Glue

theorem isImagePath_east {be al al' ra rb rM : I → IncreasingMap}
    (hM : ∀ t, ExtendsToOrigin (rM t))
    (h : ∀ t, IsEastOrder (be t) (al t) (al' t) (ra t) (rb t) (rM t))
    (h₁ : Continuous fun q : I × ℝ => be q.1 q.2) (h₂ : Continuous fun q : I × ℝ => al q.1 q.2)
    (h₃ : Continuous fun q : I × ℝ => al' q.1 q.2) (h₄ : Continuous fun q : I × ℝ => ra q.1 q.2)
    (h₅ : Continuous fun q : I × ℝ => rb q.1 q.2) (h₆ : Continuous fun q : I × ℝ => rM q.1 q.2)
    (hH : ∃ H : I → C(ℂ, ℝ), Continuous H ∧
      ∀ t, IsExtension ⟨rM t, (rM t).differentiable.continuous⟩ (H t))
    {x y : markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e)} {P : Path x y}
    (hP : ∀ t, P t =
      eastQuad hr (eastPoint (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t))) :
    IsImagePath (eastQuad hr)
      (eastPoint (be 0) (al 0) (al' 0) (ra 0) (rb 0) (rM 0) (hM 0) (h 0))
      (eastPoint (be 1) (al 1) (al' 1) (ra 1) (rb 1) (rM 1) (hM 1) (h 1)) P :=
  isImagePath_of_continuous
    (fun t => eastPoint (be t) (al t) (al' t) (ra t) (rb t) (rM t) (hM t) (h t))
    (continuous_eastPoint hM h h₁ h₂ h₃ h₄ h₅ h₆ hH) hP

/-! ### Strips -/

theorem zero_lt_squeeze {x : ℝ} (hx : 0 < x) : 0 < IncreasingMap.squeeze x :=
  (squeeze_of_nonpos le_rfl).symm.trans_lt (IncreasingMap.squeeze.strictMono hx)

theorem two_lt_innerRadial (x : ℝ) : 2 < innerRadial x :=
  lt_trans (by norm_num) (three_lt_innerRadial x)

theorem lt_mix_const {c : ℝ} {a b : IncreasingMap} (ha : ∀ x, c < a x) (hb : ∀ x, c < b x) (t : I)
    (x : ℝ) : c < IncreasingMap.mix t a b x := by
  rw [IncreasingMap.mix_apply]
  exact combo_const_lt (ha x) (hb x) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)

theorem planeProd_eastStrip (c a : IncreasingMap) (ha : ∀ x, a x ≠ 0) :
    planeProd.{w + 1} c IncreasingMap.id ≫ eastStrip.{w} a ha =
      eastStrip (c.comp a) (fun x => ha (c x)) :=
  hom_eq_of_comp_eq puncturedIncl (by
    rw [Category.assoc, liftPunctured_incl, liftPunctured_incl, planeProd_comp,
      IncreasingMap.comp_id])

theorem planeProd_attachSector_radial (c r r' : IncreasingMap) (hc : ∀ x, c.comp beyond x ≠ 0) :
    (planeProd.{w + 1} c IncreasingMap.id ≫ attachSector ≫ radialPunctured r) ≫
        radialPunctured r' =
      eastStrip (c.comp beyond) hc ≫ radialPunctured (r.comp r') := by
  rw [attachSector_eq, ← Category.assoc, planeProd_eastStrip, Category.assoc,
    ← radialPunctured_comp]

theorem attachSector_radial (r r' : IncreasingMap) (h : ∀ x, beyond x ≠ 0) :
    (attachSector.{w + 1} ≫ radialPunctured r) ≫ radialPunctured r' =
      eastStrip beyond h ≫ radialPunctured (r.comp r') := by
  rw [attachSector_eq, Category.assoc, ← radialPunctured_comp]

theorem discThrough_attachSector_radial (c r r' : IncreasingMap) (hc0 : c 0 = 0)
    (hr₀ : ExtendsToOrigin r) (hf0) (hc : ∀ x, beyond.comp c x ≠ 0) :
    discThrough attachSector.{w + 1} (planeProd c IncreasingMap.id ≫ planeRadial r hr₀) hf0 ≫
        radialPunctured r' =
      eastStrip (beyond.comp c) hc ≫ radialPunctured (r.comp r') := by
  rw [discThrough_comp_radial attachSector (planeProd c IncreasingMap.id)
    (toContinuousMap_planeProd_zero hc0 rfl) hr₀ hf0, Category.assoc, ← radialPunctured_comp]
  refine congrArg (· ≫ radialPunctured (r.comp r')) (hom_eq_of_comp_eq puncturedIncl ?_)
  rw [discThrough_incl, attachSector_incl, planeProd_comp, liftPunctured_incl,
    IncreasingMap.comp_id]

theorem planeProd_planeRadial_radial (a c : IncreasingMap) {r r' : IncreasingMap}
    (h : ExtendsToOrigin r) (h' : ExtendsToOrigin r') :
    (planeProd.{w + 1} a IncreasingMap.id ≫ planeProd c IncreasingMap.id ≫ planeRadial r h) ≫
        planeRadial r' h' =
      planeProd (a.comp c) IncreasingMap.id ≫ planeRadial (r.comp r') (h.comp h') := by
  rw [planeRadial_comp h h', ← Category.assoc, planeProd_comp, IncreasingMap.comp_id,
    Category.assoc]

/-! ### Continuity -/

theorem continuous_mix_comp (a b c : IncreasingMap) :
    Continuous fun q : I × ℝ => (IncreasingMap.mix q.1 a b).comp c q.2 :=
  c.differentiable.continuous.comp (continuous_mix a b)

theorem continuous_comp_mix (c a b : IncreasingMap) :
    Continuous fun q : I × ℝ => c.comp (IncreasingMap.mix q.1 a b) q.2 :=
  (continuous_mix a b).comp
    (continuous_fst.prodMk (c.differentiable.continuous.comp continuous_snd))

theorem exists_extension_id_inner_comp {c : IncreasingMap} (hc : ExtendsToOrigin c) :
    ∃ H : I → C(ℂ, ℝ), Continuous H ∧ ∀ t, IsExtension
      ⟨(IncreasingMap.mix t IncreasingMap.id innerRadial).comp c,
        ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp c).differentiable.continuous⟩
      (H t) :=
  exists_extension_mix_comp extendsToOrigin_id extendsToOrigin_innerRadial hc

/-! ### The orders along the isotopies -/

theorem mix_id_squeeze_le (t : I) (x : ℝ) :
    IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze x ≤
      IncreasingMap.mix t IncreasingMap.id innerRadial x :=
  mix_le_mix (fun _ => le_rfl) (fun y => (squeeze_lt_innerRadial y y).le) t x

theorem beyond_pos (x : ℝ) : 0 < beyond x :=
  zero_lt_two.trans (two_lt_beyond x)

theorem halves_lt (x y : ℝ) : negExp.comp beyond x < IncreasingMap.exp.comp beyond y :=
  beyond.strictMono (negExp_lt_exp x y)

theorem dotPush_order (t : I) :
    IsEastOrder (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
      (beyond.comp IncreasingMap.squeeze)
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze).comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp innerRadial) where
  zero := by simp [squeeze_of_nonpos]
  pos := beyond_pos
  pos' x := zero_lt_squeeze (beyond_pos x)
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inr ⟨fun _ y => squeeze_lt_beyond _ y,
    fun x => innerRadial.strictMono.monotone (mix_id_squeeze_le t x)⟩
  disc := Or.inr ⟨fun _ y => squeeze_lt_beyond _ y,
    fun x => innerRadial.strictMono.monotone (mix_id_squeeze_le t x)⟩
  disc' := Or.inr ⟨fun x y => IncreasingMap.squeeze.strictMono (squeeze_lt_beyond x y),
    fun _ => le_rfl⟩

theorem dotSpread_order (t : I) :
    IsEastOrder (IncreasingMap.squeeze.comp
        (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)) beyond
      (beyond.comp (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id))
      (IncreasingMap.squeeze.comp innerRadial) (innerRadial.comp innerRadial)
      (innerRadial.comp innerRadial) where
  zero := by simp [squeeze_of_nonpos]
  pos := beyond_pos
  pos' x := by
    rw [IncreasingMap.comp_apply, IncreasingMap.mix_apply]
    exact combo_const_lt (zero_lt_squeeze (beyond_pos x)) (beyond_pos x) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _)
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inl fun x y => innerRadial.strictMono (squeeze_lt_innerRadial x y)
  disc := Or.inl fun x y => innerRadial.strictMono (squeeze_lt_innerRadial x y)
  disc' := Or.inr ⟨fun x y =>
    (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id).strictMono
      (squeeze_lt_beyond x y), fun _ => le_rfl⟩

theorem firstPush_order (t : I) :
    IsEastOrder IncreasingMap.squeeze beyond beyond (IncreasingMap.squeeze.comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze).comp
        (innerRadial.comp innerRadial))
      ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp
        (innerRadial.comp innerRadial)) where
  zero := squeeze_of_nonpos le_rfl
  pos := beyond_pos
  pos' := beyond_pos
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inl fun _ y => innerRadial.strictMono (squeeze_lt_innerRadial _ y)
  disc := Or.inl fun _ y => innerRadial.strictMono (squeeze_lt_innerRadial _ y)
  disc' := Or.inr ⟨squeeze_lt_beyond, fun x =>
    innerRadial.strictMono.monotone (innerRadial.strictMono.monotone (mix_id_squeeze_le t x))⟩

theorem firstSpread_order (t : I) :
    IsEastOrder (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) beyond beyond
      (IncreasingMap.squeeze.comp innerRadial)
      (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
      (innerRadial.comp (innerRadial.comp innerRadial)) where
  zero := mix_squeeze_id_zero t
  pos := beyond_pos
  pos' := beyond_pos
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inl fun x y => (three_layers_east x y).2.1
  disc := Or.inl fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1
  disc' := Or.inl fun x y => (three_layers_east x y).2.2.1

theorem eastHalves_order (t : I) :
    IsEastOrder IncreasingMap.id
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp).comp beyond)
      ((IncreasingMap.mix t IncreasingMap.id negExp).comp beyond)
      (IncreasingMap.squeeze.comp innerRadial)
      (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
      (innerRadial.comp (innerRadial.comp innerRadial)) :=
  ⟨rfl, fun _ => beyond_pos _, fun _ => beyond_pos _, fun _ => two_lt_innerRadial _,
    fun _ => two_lt_innerRadial _, fun _ => two_lt_innerRadial _,
    Or.inl fun x y => (three_layers_east x y).2.1,
    Or.inl fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1,
    Or.inl fun x y => (three_layers_east x y).2.2.1⟩

theorem eastRings_order (t : I) :
    IsEastOrder IncreasingMap.id (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
      (IncreasingMap.squeeze.comp innerRadial)
      (IncreasingMap.mix t (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
        (IncreasingMap.squeeze.comp innerRadial))
      (IncreasingMap.mix t (innerRadial.comp (innerRadial.comp innerRadial))
        (innerRadial.comp innerRadial)) where
  zero := rfl
  pos _ := beyond_pos _
  pos' _ := beyond_pos _
  outer _ := two_lt_innerRadial _
  outer' := lt_mix_const (a := IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
    (b := IncreasingMap.squeeze.comp innerRadial)
    (fun _ => two_lt_innerRadial _) (fun _ => two_lt_innerRadial _) t
  outerEnd := lt_mix_const (a := innerRadial.comp (innerRadial.comp innerRadial))
    (b := innerRadial.comp innerRadial)
    (fun _ => two_lt_innerRadial _) (fun _ => two_lt_innerRadial _) t
  discs := Or.inr ⟨halves_lt,
    le_mix_of_le (fun x => (three_layers_east x x).2.1.le) (fun _ => le_rfl) t⟩
  disc := Or.inl
    (lt_mix_of_lt (fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1)
      (fun x y => (three_layers_east x y).2.2.2) t)
  disc' := Or.inl (mix_lt_mix (fun x y => (three_layers_east x y).2.2.1)
    (fun x y => (three_layers_east x y).2.2.2) t)

theorem inStrips_order (t : I) :
    IsEastOrder (IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        IncreasingMap.squeeze)
      (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
      (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
      innerRadial innerRadial innerRadial where
  zero := by simp [squeeze_of_nonpos]
  pos := lt_mix_const (b := IncreasingMap.exp.comp beyond) beyond_pos (fun _ => beyond_pos _) t
  pos' := lt_mix_const (a := beyond.comp IncreasingMap.squeeze) (b := negExp.comp beyond)
    (fun x => zero_lt_squeeze (beyond_pos x)) (fun _ => beyond_pos _) t
  outer := two_lt_innerRadial
  outer' := two_lt_innerRadial
  outerEnd := two_lt_innerRadial
  discs := Or.inr ⟨fun x y => (assocOrder_lt t x y).2, fun _ => le_rfl⟩
  disc := Or.inr ⟨fun x y => (assocOrder_lt t x 0).1.trans (assocOrder_lt t 0 y).2,
    fun _ => le_rfl⟩
  disc' := Or.inr ⟨fun x y => (assocOrder_lt t x y).1, fun _ => le_rfl⟩

theorem productPush_order (t : I) :
    IsEastOrder IncreasingMap.squeeze (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze).comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze).comp innerRadial)
      ((IncreasingMap.mix t IncreasingMap.id innerRadial).comp innerRadial) where
  zero := squeeze_of_nonpos le_rfl
  pos _ := beyond_pos _
  pos' _ := beyond_pos _
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inr ⟨halves_lt, fun _ => le_rfl⟩
  disc := Or.inr ⟨fun x _ => squeeze_lt_beyond x _,
    fun x => innerRadial.strictMono.monotone (mix_id_squeeze_le t x)⟩
  disc' := Or.inr ⟨fun x _ => squeeze_lt_beyond x _,
    fun x => innerRadial.strictMono.monotone (mix_id_squeeze_le t x)⟩

theorem productSpread_order (t : I) :
    IsEastOrder (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
      (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
      (IncreasingMap.squeeze.comp innerRadial) (IncreasingMap.squeeze.comp innerRadial)
      (innerRadial.comp innerRadial) where
  zero := mix_squeeze_id_zero t
  pos _ := beyond_pos _
  pos' _ := beyond_pos _
  outer _ := two_lt_innerRadial _
  outer' _ := two_lt_innerRadial _
  outerEnd _ := two_lt_innerRadial _
  discs := Or.inr ⟨halves_lt, fun _ => le_rfl⟩
  disc := Or.inl fun x y => (three_layers_east x y).2.2.2
  disc' := Or.inl fun x y => (three_layers_east x y).2.2.2

/-! ### The two isotopies -/

theorem dotBesidePath_symm_apply (S' : Surface.{w + 1} false) (t : I) :
    (dotBesidePath S').symm t = ((dotPushBeside _).trans (dotSpreadBeside _)) t := by
  simp [dotBesidePath, Path.symm]

theorem inDiscGlue_glueMu :
    muGlue hr (inDiscGlue attachSector) =
      inBeside (unmarked S') (planeRadial innerRadial extendsToOrigin_innerRadial)
          (toContinuousMap_planeRadial_zero _)
          (attachSector ≫ radialPunctured IncreasingMap.squeeze)
          (inSeparated_glueDiscIn attachSector) ≫ glueMu hr :=
  congrArg (· ≫ glueMu hr) (discBeside_glueInBesideSurface S' attachSector)

theorem isImagePath_tensorEastTurns (hM₀ h₀ hM₁ h₁) :
    IsImagePath (eastQuad hr)
      (eastPoint (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
        (beyond.comp IncreasingMap.squeeze) innerRadial innerRadial innerRadial hM₀ h₀)
      (eastPoint IncreasingMap.id beyond beyond (IncreasingMap.squeeze.comp innerRadial)
        (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
        (innerRadial.comp (innerRadial.comp innerRadial)) hM₁ h₁)
      (tensorEastTurns hr) := by
  refine ((isImagePath_trans_of_continuous
      (g := fun F => quadFirstAttached S' ≫ muGlue hr F)
      (P₁ := dotPushBeside (unmarked S')) (P₂ := dotSpreadBeside (unmarked S')) (fun t => ?_)
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_id.mix extendsToOrigin_innerRadial t |>.comp
        extendsToOrigin_innerRadial) (dotPush_order t))
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        (dotSpread_order t))
      (continuous_eastPoint _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_mix_comp _ _ _) (continuous_mix_comp _ _ _)
        (continuous_mix_comp _ _ _) (exists_extension_id_inner_comp extendsToOrigin_innerRadial))
      (continuous_eastPoint _ _ (continuous_comp_mix _ _ _) (continuous_const_map _)
        (continuous_comp_mix _ _ _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _)
        (exists_extension_const (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)))
      (fun t => ?_) (fun t => ?_) ?_).trans (isImagePath_trans_of_continuous
      (g := fun F => F ≫ muGlue hr (inDiscGlue attachSector))
      (P₁ := quadFirstPush S') (P₂ := quadFirstSpread S') (fun t => rfl)
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_id.mix extendsToOrigin_innerRadial t |>.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)) (firstPush_order t))
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)) (firstSpread_order t))
      (continuous_eastPoint _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_mix_comp _ _ _)
        (continuous_mix_comp _ _ _)
        (exists_extension_id_inner_comp (extendsToOrigin_innerRadial.comp
          extendsToOrigin_innerRadial)))
      (continuous_eastPoint _ _ (continuous_mix _ _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (exists_extension_const (extendsToOrigin_innerRadial.comp
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))))
      (fun t => ?_) (fun t => ?_) ?_) ?_).congr ?_ ?_
  · exact congrArg (fun F => quadFirstAttached S' ≫ muGlue hr F) (dotBesidePath_symm_apply S' t)
  · exact quadFirstDisc_glueMu_east hr _ _ _ _ _ _ _ _ inSeparated_attachSector
      (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
        fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h) (attachSector_radial _ _ _)
      (discThrough_attachSector_radial _ _ _ (squeeze_of_nonpos le_rfl) _ _ _)
      (planeProd_planeRadial_radial _ _ _ _)
  · exact quadFirstDisc_glueMu_east hr _ _ _ _ _ _ _ _ inSeparated_attachSector
      (inSeparated_radial _ squeeze_lt_innerRadial _ _) (attachSector_radial _ _ _)
      (discThrough_attachSector_radial _ _ _ (mix_squeeze_id_zero t) _ _ _)
      (planeProd_planeRadial_radial _ _ _ _)
  · exact eastPoint_congr _ _ _ _ (by simp [mix_zero]) rfl (by simp [mix_zero])
      (by simp [mix_one]) (by simp [mix_one]) (by simp [mix_one])
  · rw [inDiscGlue_glueMu]
    refine quadFirstDisc_glueMu_east hr _ _ _ _ _ _ _ _
      (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
        fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)
      (inSeparated_glueDiscIn attachSector) (attachSector_radial _ _ _) ?_ ?_
    · rw [discThrough_planeRadial, Category.assoc, Category.assoc, attachSector_eq,
        ← radialPunctured_comp, ← radialPunctured_comp]
    · rw [Category.assoc, Category.assoc, ← planeRadial_comp, ← planeRadial_comp]
  · rw [inDiscGlue_glueMu]
    refine quadFirstDisc_glueMu_east hr _ _ _ _ _ _ _ _
      (inSeparated_radial _ squeeze_lt_innerRadial _ _)
      (inSeparated_glueDiscIn attachSector) (attachSector_radial _ _ _) ?_ ?_
    · rw [discThrough_planeRadial, Category.assoc, Category.assoc, attachSector_eq,
        ← radialPunctured_comp, ← radialPunctured_comp]
    · rw [Category.assoc, Category.assoc, ← planeRadial_comp, ← planeRadial_comp]
  · exact eastPoint_congr _ _ _ _ (by simp [mix_zero]) rfl rfl rfl (by simp [mix_one])
      (by simp [mix_one])
  · exact eastPoint_congr _ _ _ _ (by simp [mix_one, IncreasingMap.comp_id]) rfl
      (by simp [mix_one, IncreasingMap.comp_id]) rfl (by simp [mix_zero, IncreasingMap.id_comp])
      (by simp [mix_zero, IncreasingMap.id_comp])
  · exact eastPoint_congr _ _ _ _ rfl rfl rfl (by simp [mix_zero, IncreasingMap.id_comp])
      (by simp [mix_zero, IncreasingMap.id_comp]) (by simp [mix_zero, IncreasingMap.id_comp])
  · exact eastPoint_congr _ _ _ _ (by simp [mix_one]) rfl rfl rfl rfl rfl

theorem isImagePath_eastJoin (hM₀ h₀ hM₁ h₁) :
    IsImagePath (eastQuad hr)
      (eastPoint IncreasingMap.id beyond beyond (IncreasingMap.squeeze.comp innerRadial)
        (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
        (innerRadial.comp (innerRadial.comp innerRadial)) hM₀ h₀)
      (eastPoint IncreasingMap.id (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
        (IncreasingMap.squeeze.comp innerRadial) (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp innerRadial) hM₁ h₁)
      (eastJoin hr) := by
  refine (((isImagePath_east hr
      (fun _ => extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)) eastHalves_order
      (continuous_const_map _) (continuous_mix_comp _ _ _) (continuous_mix_comp _ _ _)
      (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
      (exists_extension_const (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)))
      (fun t => ?_)).trans ((isImagePath_east hr
      (fun t => ((extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)).mix
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) t)) eastRings_order
      (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
      (continuous_const_map _) (continuous_mix _ _) (continuous_mix _ _)
      (exists_extension_mix (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial))
      (fun t => ?_)).cast (eastRings_zero hr) rfl) ?_).cast _ _).congr ?_ ?_
  · refine (muQuad_congr hr (fun _ _ => rfl) ?_ ?_ ?_ (toContinuousMap_planeRadial_zero _) ?_
      (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero rfl rfl)
        (toContinuousMap_planeRadial_zero _)) (quadSeparated_east _ (eastHalves_order t)))
    · rw [attachSector_eq, planeProd_eastStrip]
    · rw [attachSector_eq, planeProd_eastStrip]
    · rw [planeProd_id, Category.id_comp]
    · have hs := quadSeparated_east.{w} (extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)) (eastHalves_order t)
      simpa [attachSector_eq, planeProd_eastStrip, planeProd_id] using hs
  · refine (muQuad_congr hr (fun _ _ => rfl) ?_ ?_ ?_ (toContinuousMap_planeRadial_zero _) ?_
      (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero rfl rfl)
        (toContinuousMap_planeRadial_zero _)) (quadSeparated_east _ (eastRings_order t)))
    · rw [attachSector_eq, planeProd_eastStrip]
    · rw [attachSector_eq, planeProd_eastStrip]
    · rw [planeProd_id, Category.id_comp]
    · have hs := quadSeparated_east.{w} ((extendsToOrigin_innerRadial.comp
        (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)).mix
          (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial) t) (eastRings_order t)
      simpa [attachSector_eq, planeProd_eastStrip, planeProd_id] using hs
  · exact eastPoint_congr _ _ _ _ rfl (by rw [mix_one]) (by rw [mix_one]) rfl (by rw [mix_zero])
      (by rw [mix_zero])
  · exact eastPoint_congr _ _ _ _ rfl (by rw [mix_zero, IncreasingMap.id_comp])
      (by rw [mix_zero, IncreasingMap.id_comp]) rfl rfl rfl
  · exact eastPoint_congr _ _ _ _ rfl rfl rfl rfl (by rw [mix_one]) (by rw [mix_one])

theorem isImagePath_tensorEastProduct (hM₀ h₀ hM₁ h₁) :
    IsImagePath (eastQuad hr)
      (eastPoint (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
        (beyond.comp IncreasingMap.squeeze) innerRadial innerRadial innerRadial hM₀ h₀)
      (eastPoint IncreasingMap.id (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
        (IncreasingMap.squeeze.comp innerRadial) (IncreasingMap.squeeze.comp innerRadial)
        (innerRadial.comp innerRadial) hM₁ h₁)
      (tensorEastProduct hr) := by
  refine ((isImagePath_east hr (fun _ => extendsToOrigin_innerRadial) inStrips_order
      (continuous_mix _ _) (continuous_mix _ _) (continuous_mix _ _) (continuous_const_map _)
      (continuous_const_map _) (continuous_const_map _)
      (exists_extension_const extendsToOrigin_innerRadial) (fun t => ?_)).trans
    (isImagePath_trans_of_continuous
      (g := fun F => quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
        (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫ muGlue hr F)
      (P₁ := dotPushBeside (unmarked S')) (P₂ := dotSpreadBeside (unmarked S')) (fun t => ?_)
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_id.mix extendsToOrigin_innerRadial t |>.comp
        extendsToOrigin_innerRadial) (productPush_order t))
      (fun t => eastPoint _ _ _ _ _ _ (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)
        (productSpread_order t))
      (continuous_eastPoint _ _ (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _) (continuous_mix_comp _ _ _) (continuous_mix_comp _ _ _)
        (continuous_mix_comp _ _ _) (exists_extension_id_inner_comp extendsToOrigin_innerRadial))
      (continuous_eastPoint _ _ (continuous_mix _ _) (continuous_const_map _)
        (continuous_const_map _) (continuous_const_map _) (continuous_const_map _)
        (continuous_const_map _)
        (exists_extension_const (extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial)))
      (fun t => ?_) (fun t => ?_) ?_) ?_).congr ?_ ?_
  · have hs := quadSeparated_east.{w} extendsToOrigin_innerRadial (inStrips_order t)
    exact quadLeftDiscs_glueMu_east hr _ _ _ _ _ _ (hs.left_inner.of_radial _)
      (hs.right_inner.of_radial _) hs.apart.of_radial rfl rfl rfl
  · exact congrArg (fun F => quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
      (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫ muGlue hr F)
      (dotBesidePath_symm_apply S' t)
  · refine quadHalfDiscs_glueMu_east hr _ _ _ _ disjoint_halves.symm _ _ _
      (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
        fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h) (planeProd_attachSector_radial _ _ _ _)
      (planeProd_attachSector_radial _ _ _ _) ?_
    rw [Category.assoc, ← planeRadial_comp]
  · refine quadHalfDiscs_glueMu_east hr _ _ _ _ disjoint_halves.symm _ _ _
      (inSeparated_radial _ squeeze_lt_innerRadial _ _) (planeProd_attachSector_radial _ _ _ _)
      (planeProd_attachSector_radial _ _ _ _) ?_
    rw [Category.assoc, ← planeRadial_comp]
  · exact eastPoint_congr _ _ _ _ (by rw [mix_zero]) rfl rfl (by rw [mix_one]) (by rw [mix_one])
      (by rw [mix_one])
  · exact eastPoint_congr _ _ _ _ (by rw [mix_one]) (by rw [mix_one]) (by rw [mix_one])
      (by rw [mix_zero, IncreasingMap.id_comp]) (by rw [mix_zero, IncreasingMap.id_comp])
      (by rw [mix_zero, IncreasingMap.id_comp])
  · exact eastPoint_congr _ _ _ _ (by rw [mix_zero]) (by rw [mix_zero]) (by rw [mix_zero])
      rfl rfl rfl
  · exact eastPoint_congr _ _ _ _ (by rw [mix_one]) rfl rfl rfl rfl rfl

/-- A configuration apart in both senses. -/
theorem eastCentre_order :
    IsEastOrder IncreasingMap.squeeze (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
      (IncreasingMap.squeeze.comp innerRadial)
      (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
      (innerRadial.comp (innerRadial.comp innerRadial)) :=
  ⟨squeeze_of_nonpos le_rfl, fun _ => beyond_pos _, fun _ => beyond_pos _,
    fun _ => two_lt_innerRadial _, fun _ => two_lt_innerRadial _, fun _ => two_lt_innerRadial _,
    Or.inl fun x y => (three_layers_east x y).2.1,
    Or.inl fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1,
    Or.inl fun x y => (three_layers_east x y).2.2.1⟩

/-- **Two discs attached at the marked point: one after the other, then joined, is isotopic to
their product.** -/
theorem tensorEast_homotopic :
    ((tensorEastTurns hr).trans (eastJoin hr)).Homotopic (tensorEastProduct hr) := by
  have h₀ : IsEastOrder (IncreasingMap.squeeze.comp IncreasingMap.squeeze) beyond
      (beyond.comp IncreasingMap.squeeze) innerRadial innerRadial innerRadial := by
    simpa [mix_zero, IncreasingMap.id_comp] using dotPush_order 0
  have h₄ : IsEastOrder IncreasingMap.id beyond beyond (IncreasingMap.squeeze.comp innerRadial)
      (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
      (innerRadial.comp (innerRadial.comp innerRadial)) := by
    simpa [mix_one] using firstSpread_order 1
  have h₆ : IsEastOrder IncreasingMap.id (IncreasingMap.exp.comp beyond) (negExp.comp beyond)
      (IncreasingMap.squeeze.comp innerRadial) (IncreasingMap.squeeze.comp innerRadial)
      (innerRadial.comp innerRadial) := by
    simpa [mix_one] using productSpread_order 1
  have e₂ := extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial
  have e₃ := extendsToOrigin_innerRadial.comp e₂
  obtain ⟨p, hp⟩ := ((isImagePath_tensorEastTurns hr extendsToOrigin_innerRadial h₀ e₃ h₄).trans
    (isImagePath_eastJoin hr e₃ h₄ e₂ h₆) rfl)
  obtain ⟨q, hq⟩ := isImagePath_tensorEastProduct hr extendsToOrigin_innerRadial h₀ e₂ h₆
  exact homotopic_image_of_starConvex
    (starConvex_eastLayers (eastPoint _ _ _ _ _ _ e₃ eastCentre_order).2
      (fun x y => (three_layers_east x y).2.1) (fun x y => (three_layers_east x y).2.2.1)
      halves_lt (fun x _ => squeeze_lt_beyond x _))
    (continuous_eastQuad hr) p q hp hq

end FactorizationHomology.Bridge

end
