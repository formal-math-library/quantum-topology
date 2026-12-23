/-
The punctured plane glued to a punctured surface and to the marked plane, and the attachments.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMu
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPairs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialLayers

/-!
# Gluing the punctured plane at a puncture and at a marked point

The punctured plane is glued to a punctured surface inside the pushed surface, to the marked plane
outside the shrunk one, and to itself in two layers. A disc in the punctured plane so glued is
joined by an isotopy of radial layers to the disc attached along the collar of the puncture, and to
the one attached at the end of the marked plane.

* `FactorizationHomology.Bridge.outHom`, `inHom`, `ringHom`: pairs of layers.
* `glueOut`, `glueIn`, `glueR`, `glueMu`: the gluings.
* `insHom`, `dotHom`: the attachments; `insHom_eq`, `dotHom_eq`: their components.
* `insPath`, `dotPath`: the isotopies to them from the glued discs.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap Mfld2Op

theorem RadialDepth.ext {d d' : RadialDepth} (h : d.depth = d'.depth) : d = d' := by
  obtain ⟨_, _, _, _⟩ := d
  obtain ⟨_, _, _, _⟩ := d'
  congr

theorem RadialDepth.mix_zero (d d' : RadialDepth) : RadialDepth.mix 0 d d' = d :=
  RadialDepth.ext (funext fun z => by simp)

theorem RadialDepth.mix_one (d d' : RadialDepth) : RadialDepth.mix 1 d d' = d' :=
  RadialDepth.ext (funext fun z => by simp)

theorem RadialDepth.continuousOn_mix (d d' : RadialDepth) :
    ContinuousOn (fun q : I × ℂ => (RadialDepth.mix q.1 d d').depth q.2)
      (univ ×ˢ ({0} : Set ℂ)ᶜ) := by
  simp only [RadialDepth.mix_depth]
  have hc : ∀ e : RadialDepth, ContinuousOn (fun q : I × ℂ => e.depth q.2)
      (univ ×ˢ ({0} : Set ℂ)ᶜ) := fun e =>
    ContinuousOn.comp (g := e.depth)
      (fun z hz => (e.contDiffAt z hz).continuousAt.continuousWithinAt)
      continuousOn_snd fun q hq => hq.2
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousOn.mul
    (hc d)).add ((continuous_subtype_val.comp continuous_fst).continuousOn.mul (hc d'))

theorem planeComplexMap_apply_coord (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (p : Surface.plane.{u} false) :
    planeComplexMap f (planeCoords.symm (ModelDisk.toPlane p)) =
      planeCoords.symm (ModelDisk.toPlane (Hom.toContinuousMap f p)) := by
  rw [planeComplexMap, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun q : Surface.plane.{u} false => planeCoords.symm (ModelDisk.toPlane
    (Hom.toContinuousMap f q))) (ModelDisk.ofPlane_toPlane _)

variable {D D' : Surface.{u} false}

/-! ### Beside the marked point -/

/-- An embedded plane and an embedded surface of the punctured plane have no common value. -/
def InSeparated (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) (g : D ⟶ puncturedPlane) :
    Prop :=
  ∀ z x, planeComplexMap f z ≠ puncturedCoord (Hom.toContinuousMap g x)

/-- An embedded plane fixing the origin, as an embedding of the marked plane. -/
def markedEnd (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    markedPlane.{u} ⟶ markedPlane :=
  ⟨f, fun p => by
    refine Finset.mem_singleton.trans
      (Iff.trans ⟨fun h => Hom.injective f (h.trans hf0.symm), fun h => ?_⟩
        (Finset.mem_singleton (a := ModelDisk.ofPlane.{u} 0) (b := p)).symm)
    exact (congrArg ((Surface.forget false).map f) h).trans hf0⟩

/-- An embedded surface of the punctured plane, in the marked plane. -/
def discIn (g : D ⟶ puncturedPlane.{u}) : unmarked D ⟶ markedPlane :=
  ⟨g ≫ puncturedIncl, fun x => iff_of_false (fun h =>
    range_puncturedIncl.subset ⟨Hom.toContinuousMap g x, rfl⟩
      ((forget_map_comp_apply g puncturedIncl x).symm.trans (Finset.mem_singleton.1 h)))
    (Finset.notMem_empty _)⟩

theorem disjoint_markedEnd_discIn {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    {g : D ⟶ puncturedPlane} (hf0) (h : InSeparated f g) :
    Disjoint (range (MarkedPointSurface.forget.map (markedEnd f hf0)))
      (range (MarkedPointSurface.forget.map (discIn g))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
  exact h _ x ((planeComplexMap_apply_coord f p).trans (congrArg
    (fun q : Surface.plane.{u} false => planeCoords.symm (ModelDisk.toPlane q))
    ((forget_map_comp_apply g puncturedIncl x).symm.trans hx)).symm)

/-- The marked plane and a separated surface of the punctured plane in the marked plane. -/
def inHom (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (hf0 : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : D ⟶ puncturedPlane) (h : InSeparated f g) :
    markedPair markedPlane (unmarked D) ⟶ markedOne markedPlane :=
  pairTo (markedEnd f hf0) (discIn g) (disjoint_markedEnd_discIn hf0 h)
    fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩

theorem inHom_congr {f f' : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    {g g' : D ⟶ puncturedPlane} (hf : f = f') (hg : g = g') (hf0 h hf0' h') :
    inHom f hf0 g h = inHom f' hf0' g' h' := by
  subst hf hg
  rfl

theorem continuous_inHom {T : Type*} [TopologicalSpace T]
    (f : T → (Surface.plane.{u} false ⟶ Surface.plane.{u} false)) (hfc : Continuous f)
    (hf0 : ∀ t, Hom.toContinuousMap (f t) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (g : T → (D ⟶ puncturedPlane)) (hgc : Continuous g) (h : ∀ t, InSeparated (f t) (g t)) :
    Continuous fun t => inHom (f t) (hf0 t) (g t) (h t) :=
  continuous_pairTo _ _ (hfc.subtype_mk _)
    (((Surface.continuous_comp false _ _ _).comp (hgc.prodMk continuous_const)).subtype_mk _) _ _

theorem pairMap_inHom (u' : D' ⟶ D) (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) (hf0)
    (g : D ⟶ puncturedPlane) (h : InSeparated f g) :
    pairMap (𝟙 markedPlane) (unmarkedFunctor.map u')
        (hits_id _) (hits_unmarked _) ≫ inHom f hf0 g h =
      inHom f hf0 (u' ≫ g) fun z x => by
        rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
        exact h z _ := by
  unfold inHom
  exact (pairMap_pairTo _ _ _ _ _ _ _ _ (disjoint_comp _ _ (disjoint_markedEnd_discIn hf0 h))
    (hits_comp (hits_id _) (hits_unmarked _) fun _ hq =>
      Or.inl ⟨ModelDisk.ofPlane 0, hf0.trans (Finset.mem_singleton.1 hq).symm⟩)).trans
    (pairTo_congr (Category.id_comp _) (Subtype.ext (Category.assoc _ _ _).symm) _ _ _ _)

/-- Radial moves with separated values separate. -/
theorem inSeparated_radial {a b : IncreasingMap} (ha : ExtendsToOrigin a)
    (h : ∀ x y, b y < a x) (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false)
    (g : D ⟶ puncturedPlane) : InSeparated (f ≫ planeRadial a ha) (g ≫ radialPunctured b) := by
  intro z x e
  rw [planeComplexMap_comp, planeComplexMap_planeRadial, Function.comp_apply,
    Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured] at e
  have hw := puncturedCoord_ne_zero (Hom.toContinuousMap g x)
  rcases eq_or_ne (planeComplexMap f z) 0 with h0 | h0
  · exact radialScale_ne_zero b hw (e.symm.trans (h0 ▸ radialScale_zero a))
  · exact (h _ _).ne ((depth_radialScale b hw).symm.trans
      ((congrArg (fun v : ℂ => -Real.log ‖v‖) e.symm).trans (depth_radialScale a h0)))

/-- Radial moves which keep greater depths greater keep an inward plane separated. -/
theorem InSeparated.radial {f : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    {g : D ⟶ puncturedPlane} (hs : InSeparated f g) (hP : IsInward (range (planeComplexMap f)))
    {a b : IncreasingMap} (ha : ExtendsToOrigin a) (h : ∀ x y, y < x → b y < a x) :
    InSeparated (f ≫ planeRadial a ha) (g ≫ radialPunctured b) := by
  intro z x
  rw [planeComplexMap_comp, planeComplexMap_planeRadial, Function.comp_apply,
    Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured]
  exact hP.radialScale_ne ⟨z, rfl⟩ (fun ⟨z', hz'⟩ => hs z' x hz') (puncturedCoord_ne_zero _) h

/-- A product of two maps fixing `0` has inward image. -/
theorem isInward_range_planeProd {a b : IncreasingMap} (ha : a 0 = 0) (hb : b 0 = 0) :
    IsInward (range (planeComplexMap (planeProd.{u} a b))) := by
  have key : ∀ (c : IncreasingMap), c 0 = 0 → ∀ x s : ℝ, 0 < s → s ≤ 1 → ∃ x', c x' = s * c x :=
    fun c hc x s hs hs1 => by
    refine (isPreconnected_range c.differentiable.continuous).ordConnected.uIcc_subset ⟨0, hc⟩
      ⟨x, rfl⟩ (mem_uIcc.2 ?_)
    rcases le_total 0 (c x) with h | h
    · exact Or.inl ⟨mul_nonneg hs.le h, mul_le_of_le_one_left h hs1⟩
    · exact Or.inr ⟨le_mul_of_le_one_left h hs1, mul_nonpos_of_nonneg_of_nonpos hs.le h⟩
  rintro _ ⟨z, rfl⟩ s hs hs1
  obtain ⟨x, hx⟩ := key a ha z.re s hs hs1
  obtain ⟨y, hy⟩ := key b hb z.im s hs hs1
  refine ⟨⟨x, y⟩, ?_⟩
  rw [planeComplexMap_planeProd, planeComplexMap_planeProd]
  exact Complex.ext (by simpa using hx) (by simpa using hy)

theorem toContinuousMap_planeProd_zero {a b : IncreasingMap} (ha : a 0 = 0) (hb : b 0 = 0) :
    Hom.toContinuousMap (planeProd.{u} a b) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
  refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane
    ((toPlane_forget_map_planeProd a b _).trans ?_))
  rw [ModelDisk.toPlane_ofPlane]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [PlaneMap.prod, ha, hb]

theorem toContinuousMap_comp_zero {f g : Surface.plane.{u} false ⟶ Surface.plane.{u} false}
    (hf : Hom.toContinuousMap f (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0)
    (hg : Hom.toContinuousMap g (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0) :
    Hom.toContinuousMap (f ≫ g) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 :=
  (forget_map_comp_apply f g _).trans ((congrArg _ hf).trans hg)

theorem inSeparated_glueIn :
    InSeparated (planeRadial.{u} innerRadial extendsToOrigin_innerRadial)
      (radialPunctured IncreasingMap.squeeze) := by
  have h := inSeparated_radial.{u} extendsToOrigin_innerRadial squeeze_lt_innerRadial
    (𝟙 (Surface.plane.{u} false)) (𝟙 puncturedPlane.{u})
  rwa [Category.id_comp, Category.id_comp] at h

/-- The punctured plane glued outside the shrunk marked plane. -/
def glueIn : markedPair markedPlane.{u} (unmarked puncturedPlane) ⟶ markedOne markedPlane :=
  inHom (planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_planeRadial_zero _) (radialPunctured IncreasingMap.squeeze) inSeparated_glueIn

theorem inSeparated_attachSector :
    InSeparated (planeProd.{u} IncreasingMap.squeeze IncreasingMap.id) attachSector := by
  intro z x e
  rw [puncturedCoord_comp, attachSector_incl, planeComplexMap_planeProd,
    planeComplexMap_planeProd] at e
  exact (squeeze_lt_beyond _ _).ne (congrArg Complex.re e)

/-- The disc attached at the end of the marked plane. -/
def dotHom : markedPair markedPlane.{u} (unmarked (Surface.plane false)) ⟶ markedOne markedPlane :=
  inHom (planeProd IncreasingMap.squeeze IncreasingMap.id)
    (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl) attachSector
    inSeparated_attachSector

/-- The components are those of the attachment at the end of the plane. -/
theorem dotHom_eq :
    planeProd.{u} IncreasingMap.squeeze IncreasingMap.id =
        Surface.push (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id IncreasingMap.squeeze
          fixesNonpos_squeeze ∧
      attachSector.{u} ≫ puncturedIncl = planeProd beyond IncreasingMap.id ≫ 𝟙 _ :=
  ⟨(((Category.id_comp _).symm.trans (comp_push (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id
      IncreasingMap.squeeze fixesNonpos_squeeze)).trans (Category.comp_id _)).symm,
    attachSector_incl.trans (Category.comp_id _).symm⟩

/-! ### Beside the puncture -/

/-- An embedded surface of the punctured plane misses the plane without its origin pushed to a
depth. -/
def OutSeparated (d : RadialDepth) (g : D ⟶ puncturedPlane.{u}) : Prop :=
  ∀ z, z ≠ 0 → ∀ x, d.map z ≠ puncturedCoord (Hom.toContinuousMap g x)

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem disjoint_radialPush_chart {d : RadialDepth} {g : D ⟶ puncturedPlane.{u}}
    (h : OutSeparated d g) :
    Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (radialPush hr d))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (g ≫ punctureChart hr)))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨x, hx⟩
  replace hx : Hom.toContinuousMap (punctureChart hr) (Hom.toContinuousMap g x) =
      Hom.toContinuousMap (radialPush hr d) q :=
    (forget_map_comp_apply g (punctureChart hr) x).symm.trans hx
  by_cases hq : q ∈ range (Hom.toContinuousMap (punctureChart hr))
  · obtain ⟨y, rfl⟩ := hq
    rw [radialPush, extend_apply] at hx
    exact h _ (puncturedCoord_ne_zero y) x ((d.puncturedCoord_hom y).symm.trans
      (congrArg puncturedCoord (Hom.injective _ hx).symm))
  · rw [radialPush, extend_of_notMem _ _ _ _ _ (fun h' => hq (image_subset_range _ _ h'))] at hx
    exact hq ⟨_, hx⟩

/-- The pushed punctured surface and a separated surface of the punctured plane in it. -/
def outHom (d : RadialDepth) (g : D ⟶ puncturedPlane.{u}) (h : OutSeparated d g) :
    markedPair (unmarked S') (unmarked D) ⟶ markedOne (unmarked S') :=
  pairTo (unmarkedFunctor.map (radialPush hr d)) (unmarkedFunctor.map (g ≫ punctureChart hr))
    (disjoint_radialPush_chart hr h) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem outHom_congr {d d' : RadialDepth} {g g' : D ⟶ puncturedPlane.{u}} (hd : d = d')
    (hg : g = g') (h h') : outHom hr d g h = outHom hr d' g' h' := by
  subst hd hg
  rfl

theorem continuous_outHom {T : Type*} [TopologicalSpace T] (d : T → RadialDepth)
    (hd : ContinuousOn (fun q : T × ℂ => (d q.1).depth q.2) (univ ×ˢ {0}ᶜ))
    (g : T → (D ⟶ puncturedPlane.{u})) (hg : Continuous g) (h : ∀ t, OutSeparated (d t) (g t)) :
    Continuous fun t => outHom hr (d t) (g t) (h t) :=
  continuous_pairTo _ _
    ((continuous_unmarkedFunctor_map _ _).comp (continuous_radialPush hr d hd))
    ((continuous_unmarkedFunctor_map _ _).comp
      ((Surface.continuous_comp false _ _ _).comp (hg.prodMk continuous_const))) _ _

theorem pairMap_outHom (u' : D' ⟶ D) (d : RadialDepth) (g : D ⟶ puncturedPlane.{u})
    (h : OutSeparated d g) :
    pairMap (𝟙 (unmarked S')) (unmarkedFunctor.map u')
        (hits_unmarked _) (hits_unmarked _) ≫ outHom hr d g h =
      outHom hr d (u' ≫ g) fun z hz x => by
        rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
        exact h z hz _ := by
  unfold outHom
  exact (pairMap_pairTo _ _ _ _ _ _ _ _ (disjoint_comp _ _ (disjoint_radialPush_chart hr h))
    (hits_comp (hits_unmarked _) (hits_unmarked _) fun _ hq =>
      absurd hq (Finset.notMem_empty _))).trans
    (pairTo_congr (Category.id_comp _) (Subtype.ext (Category.assoc _ _ _).symm) _ _ _ _)

/-- Radial layers with separated values separate. -/
theorem outSeparated_radial {a β : IncreasingMap} (hβ : β.FixesNonpos) (h : ∀ x y, β y < a x)
    (g : D ⟶ puncturedPlane.{u}) :
    OutSeparated (RadialDepth.ofRadial β hβ) (g ≫ radialPunctured a) := by
  intro z hz x e
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured] at e
  exact (h _ _).ne (show β (-Real.log ‖z‖) =
    a (-Real.log ‖puncturedCoord (Hom.toContinuousMap g x)‖) from neg_inj.1 (Real.exp_injective
      (((RadialDepth.norm_map _ hz).symm.trans (congrArg norm e)).trans
        (norm_radialScale _ (puncturedCoord_ne_zero _)))))

theorem outSeparated_glueOut :
    OutSeparated (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
      (radialPunctured.{u} innerRadial) := by
  have h := outSeparated_radial.{u} fixesNonpos_squeeze squeeze_lt_innerRadial
    (𝟙 puncturedPlane.{u})
  rwa [Category.id_comp] at h

/-- The punctured plane glued inside the pushed punctured surface. -/
def glueOut : markedPair (unmarked S') (unmarked puncturedPlane) ⟶ markedOne (unmarked S') :=
  outHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (radialPunctured innerRadial) outSeparated_glueOut

theorem puncturedCoord_westAttach (p : Surface.plane.{u} false) :
    puncturedCoord (Hom.toContinuousMap westAttach p) =
      Real.exp (-(beyond (ModelDisk.toPlane p 0) + ModelDisk.toPlane p 1 ^ 2)) •
        ⟨-1, Real.arctan (ModelDisk.toPlane p 1)⟩ := by
  rw [westAttach, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
    puncturedCoord_punctureCollar]
  have h := toPlane_forget_map_planeProd.{u} beyond IncreasingMap.id p
  have h0 := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h).trans
    (PlaneMap.prod_apply_zero _ _ _)
  have h1 := (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h).trans
    (PlaneMap.prod_apply_one _ _ _)
  exact congrArg₂ (fun a b : ℝ => Real.exp (-(a + b ^ 2)) • (⟨-1, Real.arctan b⟩ : ℂ)) h0 h1

/-- The disc attached along the collar of the origin has inward image. -/
theorem isInward_range_westAttach :
    IsInward (range fun p => puncturedCoord (Hom.toContinuousMap westAttach.{u} p)) := by
  rintro _ ⟨p, rfl⟩ s hs hs1
  set x := ModelDisk.toPlane p 0
  set y := ModelDisk.toPlane p 1
  refine ⟨ModelDisk.ofPlane (planeCoords ⟨Real.log (beyond x - Real.log s - 2), y⟩), ?_⟩
  show puncturedCoord _ = s • puncturedCoord _
  refine (puncturedCoord_westAttach _).trans ?_
  rw [puncturedCoord_westAttach p, ModelDisk.toPlane_ofPlane, smul_smul]
  have hpos : 0 < beyond x - Real.log s - 2 := by
    linarith [two_lt_beyond x, Real.log_nonpos hs.le hs1]
  have hb : beyond (Real.log (beyond x - Real.log s - 2)) = beyond x - Real.log s := by
    change Real.exp (Real.log (beyond x - Real.log s - 2)) + 2 = _
    rw [Real.exp_log hpos]
    ring
  have e0 : planeCoords (⟨Real.log (beyond x - Real.log s - 2), y⟩ : ℂ) 0 =
      Real.log (beyond x - Real.log s - 2) := by simp [planeCoords]
  have e1 : planeCoords (⟨Real.log (beyond x - Real.log s - 2), y⟩ : ℂ) 1 = y := by
    simp [planeCoords]
  rw [e0, e1, hb]
  congr 1
  rw [show -(beyond x - Real.log s + y ^ 2) = Real.log s + -(beyond x + y ^ 2) by ring,
    Real.exp_add, Real.exp_log hs]

theorem collarPush_ne_westAttach (y : puncturedPlane.{u}) (p : Surface.plane.{u} false) :
    Hom.toContinuousMap (collarPush IncreasingMap.squeeze fixesNonpos_squeeze) y ≠
      Hom.toContinuousMap westAttach p :=
  forget_map_push_ne punctureCollar isProperAtEnd_punctureCollar fixesNonpos_squeeze
    (b := IncreasingMap.id) (fun x y => (squeeze_lt_beyond x y).ne) y p

/-- A depth mixed with the glued one, and a radial move mixed with the inner one, keep two points
apart if on a common ray the depth of the first is less than that of the second. -/
theorem mix_map_ne_radialScale (t : I) (c : RadialDepth) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ∀ r : ℝ, 0 < r → c.map z = r • w → 1 < r) :
    (RadialDepth.mix t (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze) c).map z ≠
      radialScale (IncreasingMap.mix t innerRadial IncreasingMap.id) w := by
  intro e
  set q := RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze with hq
  set d := RadialDepth.mix t q c with hd
  set a := IncreasingMap.mix t innerRadial IncreasingMap.id with ha
  obtain ⟨r, hr0, hcw⟩ : ∃ r : ℝ, 0 < r ∧ c.map z = r • w :=
    ⟨c.factor z * (d.factor z)⁻¹ * Real.exp (-(a (-Real.log ‖w‖) + Real.log ‖w‖)),
      mul_pos (mul_pos (c.factor_pos z) (inv_pos.2 (d.factor_pos z))) (Real.exp_pos _), by
      rw [mul_smul, show Real.exp (-(a (-Real.log ‖w‖) + Real.log ‖w‖)) • w = radialScale a w
        from rfl, ← e, RadialDepth.map, RadialDepth.map, smul_smul,
        inv_mul_cancel_right₀ (d.factor_pos z).ne']⟩
  have hcd : c.depth z < -Real.log ‖w‖ := by
    have hn := congrArg norm hcw
    rw [c.norm_map hz, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hn
    rw [lt_neg]
    refine (Real.log_lt_log (norm_pos_iff.2 hw) ?_).trans_eq (Real.log_exp _)
    rw [hn]
    exact lt_mul_of_one_lt_left (norm_pos_iff.2 hw) (h r hr0 hcw)
  have hn := neg_inj.1 (Real.exp_injective
    (((d.norm_map hz).symm.trans (congrArg norm e)).trans (norm_radialScale a hw)))
  rw [hd, RadialDepth.mix_depth, ha, IncreasingMap.mix_apply, IncreasingMap.id_apply] at hn
  have hqd : q.depth z < innerRadial (-Real.log ‖w‖) := squeeze_lt_innerRadial _ _
  rcases t.2.2.eq_or_lt with h | h
  · rw [h] at hn
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hqd (sub_pos.2 h),
      mul_le_mul_of_nonneg_left hcd.le t.2.1]

/-- The collar push and the glued depth, mixed, miss the disc attached along the collar moved
inwards accordingly. -/
theorem outSeparated_insPath (t : I) :
    OutSeparated (RadialDepth.mix t
        (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
        (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze))
      (westAttach.{u} ≫ radialPunctured (IncreasingMap.mix t innerRadial IncreasingMap.id)) := by
  intro z hz x
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured]
  refine mix_map_ne_radialScale t _ hz (puncturedCoord_ne_zero _) fun r hr0 hcw =>
    not_le.1 fun hr1 => ?_
  obtain ⟨p, hp⟩ := isInward_range_westAttach.{u} _ ⟨x, rfl⟩ r hr0 hr1
  refine collarPush_ne_westAttach (puncturedPoint z hz) p (puncturedCoord_injective ?_)
  rw [← hom_collarDepth, RadialDepth.puncturedCoord_hom, puncturedCoord_puncturedPoint]
  exact hcw.trans hp.symm

/-- The disc attached along the collar of the puncture. -/
def insHom : markedPair (unmarked S') (unmarked (Surface.plane false)) ⟶ markedOne (unmarked S') :=
  outHom hr (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze) westAttach (by
    have h := outSeparated_insPath.{u} 1
    simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
      Category.comp_id] at h
    exact h)

/-- The components are those of the attachment along the collar. -/
theorem insHom_eq {c : Surface.plane.{u} false ⟶ S'} (hc : c ≫ j = punctureMap ≫ e)
    (hp : IsProperAtEnd c) :
    radialPush hr (collarDepth.{u} IncreasingMap.squeeze fixesNonpos_squeeze) =
        Surface.push c hp IncreasingMap.squeeze fixesNonpos_squeeze ∧
      westAttach ≫ punctureChart hr = planeProd beyond IncreasingMap.id ≫ c :=
  ⟨radialPush_collarDepth hr hc hp IncreasingMap.squeeze fixesNonpos_squeeze, by
    rw [westAttach, Category.assoc, punctureCollar_comp_chart hr hc]⟩

/-- A surface of the punctured plane, glued to the pushed punctured surface. -/
abbrev glueDiscOut (g : D ⟶ puncturedPlane.{u}) :
    markedPair (unmarked S') (unmarked D) ⟶ markedOne (unmarked S') :=
  pairMap (𝟙 (unmarked S')) (unmarkedFunctor.map g)
    (hits_unmarked _) (hits_unmarked _) ≫ glueOut hr

/-- A surface of the punctured plane, glued to the shrunk marked plane. -/
abbrev glueDiscIn (g : D ⟶ puncturedPlane.{u}) :
    markedPair markedPlane (unmarked D) ⟶ markedOne markedPlane :=
  pairMap (𝟙 markedPlane) (unmarkedFunctor.map g)
    (hits_id _) (hits_unmarked _) ≫ glueIn

/-- The isotopy from the glued disc of the collar to the attached one. -/
def insPath : Path (glueDiscOut hr westAttach) (insHom hr) where
  toFun t := outHom hr _ _ (outSeparated_insPath t)
  continuous_toFun := continuous_outHom hr _ (RadialDepth.continuousOn_mix _ _) _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := by
    exact (outHom_congr hr (RadialDepth.mix_zero _ _) (by rw [IncreasingMap.mix_zero]) _ _).trans
      (pairMap_outHom hr westAttach _ _ outSeparated_glueOut).symm
  target' := outHom_congr hr (RadialDepth.mix_one _ _)
    (by rw [IncreasingMap.mix_one, radialPunctured_id, Category.comp_id]) _ _

theorem mix_squeeze_id_zero (t : I) :
    IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id 0 = 0 := by
  simp [squeeze_of_nonpos]

/-- The first stage of the isotopy at the marked point: the radial moves. -/
def dotPushPath : Path dotHom.{u} (inHom
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)) where
  toFun t := inHom (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial (IncreasingMap.mix t IncreasingMap.id innerRadial)
        (extendsToOrigin_id.mix extendsToOrigin_innerRadial t))
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured (IncreasingMap.mix t IncreasingMap.id IncreasingMap.squeeze))
    (inSeparated_attachSector.radial (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
      fun _ _ h => mix_id_lt t squeeze_lt_innerRadial h)
  continuous_toFun := continuous_inHom _ ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_planeRadial_mix _ continuous_id _ _ extendsToOrigin_id
        extendsToOrigin_innerRadial))) _ _
    ((Surface.continuous_comp false _ _ _).comp
      (continuous_const.prodMk (continuous_radialPunctured _ (continuous_mix _ _)))) _
  source' := inHom_congr (by simp [IncreasingMap.mix_zero, planeRadial_id])
    (by simp [IncreasingMap.mix_zero, radialPunctured_id]) _ _ _ _
  target' := inHom_congr (by simp [IncreasingMap.mix_one]) (by simp [IncreasingMap.mix_one]) _ _ _ _

/-- The second stage of the isotopy at the marked point: the shrunk half plane spreads. -/
def dotSpreadPath : Path (inHom
    (planeProd IncreasingMap.squeeze IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)) (glueDiscIn attachSector.{u}) where
  toFun t := inHom
    (planeProd (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id) IncreasingMap.id ≫
      planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_comp_zero (toContinuousMap_planeProd_zero (mix_squeeze_id_zero t) rfl)
      (toContinuousMap_planeRadial_zero _))
    (attachSector ≫ radialPunctured IncreasingMap.squeeze)
    (inSeparated_radial _ squeeze_lt_innerRadial _ _)
  continuous_toFun := continuous_inHom _ ((Surface.continuous_comp false _ _ _).comp
    ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).prodMk
      continuous_const)) _ _ continuous_const _
  source' := inHom_congr (by simp [IncreasingMap.mix_zero]) rfl _ _ _ _
  target' := (inHom_congr (by simp [IncreasingMap.mix_one, planeProd_id]) rfl _ _ _ _).trans
    (pairMap_inHom attachSector _ _ _ inSeparated_glueIn).symm

/-- The isotopy from the glued disc east of the marked point to the attached one. -/
def dotPath : Path (glueDiscIn attachSector.{u}) dotHom :=
  (dotPushPath.trans dotSpreadPath).symm

/-! ### Two layers and the marked surface -/

/-- Two surfaces of the punctured plane with separated images, as a pair. -/
def ringHom (g₁ : D ⟶ puncturedPlane.{u}) (g₂ : D' ⟶ puncturedPlane.{u})
    (h : ∀ x y, Hom.toContinuousMap g₁ x ≠ Hom.toContinuousMap g₂ y) :
    markedPair (unmarked D) (unmarked D') ⟶ markedOne (unmarked puncturedPlane) :=
  pairTo (unmarkedFunctor.map g₁) (unmarkedFunctor.map g₂)
    (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ => h x y (hx.trans hy.symm))
    fun _ hq => absurd hq (Finset.notMem_empty _)

theorem radialPunctured_ne {a b : IncreasingMap} (h : ∀ x y, b y < a x)
    (x y : puncturedPlane.{u}) :
    Hom.toContinuousMap (radialPunctured b) x ≠ Hom.toContinuousMap (radialPunctured a) y :=
  fun e => (h _ _).ne ((depth_radialScale b (puncturedCoord_ne_zero x)).symm.trans
    ((congrArg (fun v : ℂ => -Real.log ‖v‖) ((puncturedCoord_radialPunctured b x).symm.trans
      ((congrArg puncturedCoord e).trans (puncturedCoord_radialPunctured a y)))).trans
        (depth_radialScale a (puncturedCoord_ne_zero y))))

/-- The second punctured plane glued inside the first. -/
def glueR : markedPair (unmarked puncturedPlane.{u}) (unmarked puncturedPlane) ⟶
    markedOne (unmarked puncturedPlane) :=
  ringHom (radialPunctured IncreasingMap.squeeze) (radialPunctured innerRadial)
    (radialPunctured_ne squeeze_lt_innerRadial)

theorem norm_planeRadial_innerRadial_lt (p : Surface.plane.{u} false) :
    ‖ModelDisk.toPlane (Hom.toContinuousMap
      (planeRadial innerRadial extendsToOrigin_innerRadial) p)‖ < Real.exp (-2) := by
  rw [← planeCoords.symm.norm_map, ← planeComplexMap_apply_coord, planeComplexMap_planeRadial]
  rcases eq_or_ne (planeCoords.symm (ModelDisk.toPlane p)) 0 with h | h
  · rw [h, radialScale_zero, norm_zero]
    exact Real.exp_pos _
  · rw [norm_radialScale _ h]
    have h3 := three_lt_innerRadial (-Real.log ‖planeCoords.symm (ModelDisk.toPlane p)‖)
    exact Real.exp_lt_exp.2 (by linarith)

/-- The punctured surface and the shrunk marked plane in the marked surface. -/
def glueMu : markedPair (unmarked S') markedPlane ⟶ markedOne (ofChart e) :=
  muHom hr (RadialDepth.ofRadial IncreasingMap.squeeze fixesNonpos_squeeze)
    (fun _ _ => (squeeze_lt _).le) (planeRadial innerRadial extendsToOrigin_innerRadial)
    (toContinuousMap_planeRadial_zero _) norm_planeRadial_innerRadial_lt

end FactorizationHomology.Bridge

end
