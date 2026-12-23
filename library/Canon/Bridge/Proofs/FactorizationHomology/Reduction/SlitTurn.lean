/-
The half turn of an isomorphism at a slit, from one turning of a disc beside a nested one.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PlanesUnion
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitIso
import Mathlib.Analysis.Convex.Contractible

/-!
# From one turn to the half planes

Two discs at different depths may both lie in the slit at zero.  An isomorphism at that slit agrees
with its half turn on the two half planes as soon as, pushed to those two discs, it commutes with
carrying the first of them once round the origin.

* `FactorizationHomology.Bridge.nestedHom`: two embedded planes moved to two depths.
* `FactorizationHomology.Bridge.nestedTurn`: the first carried once round.
* `FactorizationHomology.Bridge.crossPush_eq_of_turn`: the agreement on the half planes.
-/

universe uE vE w

open CategoryTheory Set TopologicalSpace
open scoped Real unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface DiskFunctor DiskFunctor.SliceCocone

/-! ### Two planes at two depths -/

theorem direction_radialPunctured (a : IncreasingMap) (x : puncturedPlane.{w}) :
    direction (Hom.toContinuousMap (radialPunctured a) x) = direction x := by
  show ((puncturedCoord _).arg : Real.Angle) = ((puncturedCoord x).arg : Real.Angle)
  rw [puncturedCoord_radialPunctured, radialScale, Complex.real_smul,
    Complex.arg_real_mul _ (Real.exp_pos _)]

theorem disjoint_range_radialPunctured {a b : IncreasingMap} (hab : ∀ x y, a x ≠ b y) :
    Disjoint (range (Hom.toContinuousMap (radialPunctured.{w} a)))
      (range (Hom.toContinuousMap (radialPunctured b))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h := congrArg puncturedCoord hy
  rw [puncturedCoord_radialPunctured, puncturedCoord_radialPunctured] at h
  refine hab (-Real.log ‖puncturedCoord x‖) (-Real.log ‖puncturedCoord y‖)
    ((depth_radialScale a (puncturedCoord_ne_zero x)).symm.trans ?_)
  rw [← h]
  exact depth_radialScale b (puncturedCoord_ne_zero y)

/-- Two planes in the plane without its origin, given with disjoint images, as a map of two. -/
private def pairHom (f g : Surface.plane.{w} false ⟶ puncturedPlane)
    (h : Disjoint (range (Hom.toContinuousMap f)) (range (Hom.toContinuousMap g))) :
    planesUnion.{w} 2 ⟶ puncturedPlane :=
  unionGlue ⟨![f, g], fun i j hij => by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h, h.symm, absurd rfl hij]⟩

private theorem continuous_pairHom {T : Type*} [TopologicalSpace T]
    (f g : T → (Surface.plane.{w} false ⟶ puncturedPlane)) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Disjoint (range (Hom.toContinuousMap (f t))) (range (Hom.toContinuousMap (g t)))) :
    Continuous fun t => pairHom (f t) (g t) (h t) := by
  refine unionPlanesHomeomorph.symm.continuous.comp (continuous_induced_rng.2
    (continuous_pi fun i => ?_))
  fin_cases i
  exacts [hf, hg]

private theorem range_pairHom (f g : Surface.plane.{w} false ⟶ puncturedPlane)
    (h : Disjoint (range (Hom.toContinuousMap f)) (range (Hom.toContinuousMap g))) :
    range (Hom.toContinuousMap (pairHom f g h)) =
      range (Hom.toContinuousMap f) ∪ range (Hom.toContinuousMap g) := by
  have e : ∀ i x, Hom.toContinuousMap (pairHom f g h) (Hom.toContinuousMap (unionIncl 2 i) x) =
      Hom.toContinuousMap (![f, g] i) x := fun i x => by
    refine Eq.trans ?_ (congrArg (fun φ => Hom.toContinuousMap φ x)
      (unionIncl_comp_unionGlue (r := 2) ⟨![f, g], fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, h, h.symm, absurd rfl hij]⟩ i))
    rw [Hom.toContinuousMap_comp]
    rfl
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨i, x, rfl⟩ := (isCover_unionIncl 2).exists_eq z
    rw [e]
    fin_cases i
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
    exacts [⟨_, e 0 x⟩, ⟨_, e 1 x⟩]

variable {a b : IncreasingMap} (hab : ∀ x y, a x ≠ b y)

private theorem disjoint_nested (hab : ∀ x y, a x ≠ b y)
    (f g : Surface.plane.{w} false ⟶ puncturedPlane) :
    Disjoint (range (Hom.toContinuousMap (f ≫ radialPunctured a)))
      (range (Hom.toContinuousMap (g ≫ radialPunctured b))) := by
  rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
    ContinuousMap.coe_comp]
  exact (disjoint_range_radialPunctured hab).mono (range_comp_subset_range _ _)
    (range_comp_subset_range _ _)

/-- Two embedded planes moved to the depths of two maps. -/
def nestedHom (f g : Surface.plane.{w} false ⟶ puncturedPlane) :
    planesUnion.{w} 2 ⟶ puncturedPlane :=
  pairHom (f ≫ radialPunctured a) (g ≫ radialPunctured b) (disjoint_nested hab f g)

theorem unionIncl_nestedHom_fst (f g : Surface.plane.{w} false ⟶ puncturedPlane) :
    unionIncl 2 0 ≫ nestedHom hab f g = f ≫ radialPunctured a :=
  unionIncl_comp_unionGlue _ 0

theorem unionIncl_nestedHom_snd (f g : Surface.plane.{w} false ⟶ puncturedPlane) :
    unionIncl 2 1 ≫ nestedHom hab f g = g ≫ radialPunctured b :=
  unionIncl_comp_unionGlue _ 1

theorem continuous_nestedHom {T : Type*} [TopologicalSpace T]
    {f g : T → (Surface.plane.{w} false ⟶ puncturedPlane)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun t => nestedHom hab (f t) (g t) :=
  continuous_pairHom _ _ ((Surface.continuous_comp false _ _ _).comp (hf.prodMk continuous_const))
    ((Surface.continuous_comp false _ _ _).comp (hg.prodMk continuous_const)) _

theorem slitHom_add_two_pi (c : ℝ) : slitHom.{w} (c + 2 * π) = slitHom c := by
  rw [← slitHom_rotatePunctured, rotatePunctured_two_pi, Category.comp_id]

/-- The first of two planes at the slit at zero carried once round. -/
def nestedTurn : Path (nestedHom hab (slitHom.{w} 0) (slitHom 0))
    (nestedHom hab (slitHom 0) (slitHom 0)) :=
  ((slitPath 0 (0 + 2 * π)).map (f := fun f => nestedHom hab f (slitHom 0))
    (continuous_nestedHom hab continuous_id continuous_const)).cast rfl
      (by rw [slitHom_add_two_pi])

/-! ### Pairs of sectors -/

/-- The ends of two sectors. -/
private def sectorEnds : Set ((ℝ × ℝ) × ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + 2 * π} ×ˢ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + 2 * π}

private theorem convex_sectorEnds : Convex ℝ sectorEnds := by
  have h : Convex ℝ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + 2 * π} := by
    rintro x ⟨h₁, h₂⟩ y ⟨h₃, h₄⟩ s t hs ht hst
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor
    · rcases hs.eq_or_lt with rfl | hs'
      · rw [show t = 1 by linarith]
        linarith
      · nlinarith
    · nlinarith
  exact h.prod h

private theorem mem_pt (c d : ℝ) :
    (((c, c + 2 * π), (d, d + 2 * π)) : (ℝ × ℝ) × ℝ × ℝ) ∈ sectorEnds :=
  ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ⟨by linarith [Real.pi_pos], le_rfl⟩⟩

private theorem mem_halves :
    (((2 * π, 3 * π), (π, 2 * π)) : (ℝ × ℝ) × ℝ × ℝ) ∈ sectorEnds :=
  ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- The first sector. -/
private def fstSector (p : sectorEnds) : Surface.plane.{w} false ⟶ puncturedPlane :=
  sectorHom p.1.1.1 p.1.1.2 p.2.1.1 (by linarith [p.2.1.2])

/-- The second sector. -/
private def sndSector (p : sectorEnds) : Surface.plane.{w} false ⟶ puncturedPlane :=
  sectorHom p.1.2.1 p.1.2.2 p.2.2.1 (by linarith [p.2.2.2])

private theorem continuous_fstSector : Continuous fstSector.{w} :=
  continuous_sectorHom _ _ (by fun_prop) (by fun_prop) _ _

private theorem continuous_sndSector : Continuous sndSector.{w} :=
  continuous_sectorHom _ _ (by fun_prop) (by fun_prop) _ _

/-- The two sectors at the two depths. -/
private def sectorsAt (p : sectorEnds) : planesUnion.{w} 2 ⟶ puncturedPlane :=
  nestedHom hab (fstSector p) (sndSector p)

private theorem continuous_sectorsAt : Continuous (sectorsAt.{w} hab) :=
  continuous_nestedHom hab continuous_fstSector continuous_sndSector

/-- The straight path of ends of sectors. -/
private def endsPath (p q : sectorEnds) : Path p q where
  toFun t := ⟨AffineMap.lineMap p.1 q.1 (t : ℝ), convex_sectorEnds.lineMap_mem p.2 q.2 t.2⟩
  continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem direction_sector_ne {l r d e : ℝ} (h : l < r) (hw : r - l ≤ 2 * π)
    (he : (e : Real.Angle) = 0) (hd : d + e ≤ l) (hd' : r ≤ d + e + 2 * π)
    {x : puncturedPlane.{w}} (hx : x ∈ range (Hom.toContinuousMap (sectorHom l r h hw))) :
    direction x ≠ d := by
  have := (range_slitHom (d + e)).subset (range_sectorHom_subset_slit h hw hd hd' hx)
  rwa [mem_ofPred_eq, Real.Angle.coe_add, he, add_zero] at this

private theorem direction_sectorsAt_ne {p : sectorEnds} {d e e' : ℝ} (he : (e : Real.Angle) = 0)
    (he' : (e' : Real.Angle) = 0) (h₁ : d + e ≤ p.1.1.1) (h₁' : p.1.1.2 ≤ d + e + 2 * π)
    (h₂ : d + e' ≤ p.1.2.1) (h₂' : p.1.2.2 ≤ d + e' + 2 * π) (x : planesUnion.{w} 2) :
    direction (Hom.toContinuousMap (sectorsAt hab p) x) ≠ d := by
  rcases (range_pairHom _ _ (disjoint_nested hab (fstSector p) (sndSector p))).subset
      (mem_range_self x : _ ∈ range (Hom.toContinuousMap (sectorsAt hab p))) with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [← hy, Hom.toContinuousMap_comp, ContinuousMap.comp_apply, direction_radialPunctured]
    exact direction_sector_ne _ _ he h₁ h₁' (mem_range_self y)
  · rw [← hy, Hom.toContinuousMap_comp, ContinuousMap.comp_apply, direction_radialPunctured]
    exact direction_sector_ne _ _ he' h₂ h₂' (mem_range_self y)

/-- Maps which avoid moving rays lift continuously to the slits at them. -/
theorem exists_lift_slit {T : Type*} [TopologicalSpace T] {D : Surface.{w} false}
    {f : T → (D ⟶ puncturedPlane)} (hf : Continuous f) {c : T → ℝ} (hc : Continuous c)
    (h : ∀ t x, direction (Hom.toContinuousMap (f t) x) ≠ (c t : Real.Angle)) :
    ∃ v : T → (D ⟶ Surface.plane.{w} false), Continuous v ∧ ∀ t, v t ≫ slitHom (c t) = f t := by
  obtain ⟨v, hv, hv'⟩ := Surface.exists_continuous_lift (slitHom.{w} 0)
    (fun t => f t ≫ rotatePunctured (-c t))
    ((Surface.continuous_comp false _ _ _).comp
      (hf.prodMk (continuous_rotatePunctured.comp hc.neg))) fun t => by
    rw [range_slitHom]
    rintro _ ⟨x, rfl⟩
    simp only [mem_ofPred_eq, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      direction_rotatePunctured, Real.Angle.coe_neg, Real.Angle.coe_zero]
    exact fun e => h t x (neg_add_eq_zero.1 e).symm
  refine ⟨v, hv, fun t => ?_⟩
  rw [← zero_add (c t), ← slitHom_rotatePunctured, ← Category.assoc, hv', Category.assoc]
  refine (congrArg (f t ≫ ·) (punctured_hom_ext fun x => ?_)).trans (Category.comp_id _)
  rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_rotatePunctured,
    puncturedCoord_rotatePunctured, ← mul_assoc, ← Complex.exp_add]
  simp
  rfl

/-! ### The agreement -/

variable {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false)
    (Surface.continuous_comp false) (Surface.IsDiskUnion false)}
  {E : Type uE} [Category.{vE} E] {G G' : F.PathCocone puncturedPlane.{w + 1} E}

/-- The union of two planes as a union of discs. -/
abbrev twoDisks : {D : Surface.{w + 1} false // D.IsDiskUnion false} :=
  ⟨planesUnion 2, isDiskUnion_planesUnion 2⟩

/-- Isomorphisms at moving slits, commuting with their path, stay so after pushing along a path of
maps which avoid the moving ray. -/
private theorem square_of_avoid {U : {D : Surface.{w + 1} false // D.IsDiskUnion false}}
    {c₀ c₁ : ℝ} {θ₀ : G.cocone.leg planeDisks (slitHom c₀) ≅ G'.cocone.leg planeDisks (slitHom c₀)}
    {θ₁ : G.cocone.leg planeDisks (slitHom c₁) ≅ G'.cocone.leg planeDisks (slitHom c₁)}
    (hθ : G.action.move planeDisks (slitPath c₀ c₁) ≫ θ₁.hom =
      θ₀.hom ≫ G'.action.move planeDisks (slitPath c₀ c₁))
    {h₀ h₁ : U.1 ⟶ puncturedPlane.{w + 1}} (H : Path h₀ h₁)
    (hH : ∀ (t : I) x,
      direction (Hom.toContinuousMap (H t) x) ≠ (AffineMap.lineMap c₀ c₁ (t : ℝ) : ℝ))
    (u₀ : U.1 ⟶ Surface.plane false) (w₀ : u₀ ≫ slitHom c₀ = h₀)
    (u₁ : U.1 ⟶ Surface.plane false) (w₁ : u₁ ≫ slitHom c₁ = h₁) :
    G.action.move U H ≫ (crossPush G.cocone G'.cocone u₁ θ₁ w₁).hom =
      (crossPush G.cocone G'.cocone u₀ θ₀ w₀).hom ≫ G'.action.move U H := by
  obtain ⟨v, hv, hvH⟩ := exists_lift_slit H.continuous
    (AffineMap.lineMap_continuous.comp continuous_subtype_val :
      Continuous fun t : I => (AffineMap.lineMap c₀ c₁ (t : ℝ) : ℝ)) hH
  have h0 := hvH 0
  have h1 := hvH 1
  simp only [Function.comp_apply, Set.Icc.coe_zero, Set.Icc.coe_one, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, H.source, H.target] at h0 h1
  refine square_of_comp (D := planeDisks.{w})
    ⟨⟨v, hv⟩, hom_eq_of_comp_eq _ (h0.trans w₀.symm), hom_eq_of_comp_eq _ (h1.trans w₁.symm)⟩
    (slitPath c₀ c₁) hθ H (fun t => ?_) w₀ w₁
  exact hvH t

/-- An isomorphism at the slit at zero agrees with its half turn on the two half planes, if pushed
to two discs at two depths there it commutes with carrying the first once round. -/
theorem crossPush_eq_of_turn
    (ζ : G.cocone.leg planeDisks (slitHom 0) ≅ G'.cocone.leg planeDisks (slitHom 0))
    (hturn : ∀ (u : twoDisks.{w}.1 ⟶ Surface.plane false)
      (hu : u ≫ slitHom 0 = nestedHom hab (slitHom 0) (slitHom 0)),
      G.action.move twoDisks (nestedTurn hab) ≫ (crossPush G.cocone G'.cocone u ζ hu).hom =
        (crossPush G.cocone G'.cocone u ζ hu).hom ≫ G'.action.move twoDisks (nestedTurn hab))
    (U : {D : Surface.{w + 1} false // D.IsDiskUnion false})
    (u v : U.1 ⟶ Surface.plane false) (h : U.1 ⟶ puncturedPlane.{w + 1})
    (hu : u ≫ slitHom 0 = h) (hv : v ≫ slitHom π = h) :
    crossPush G.cocone G'.cocone u ζ hu = crossPush G.cocone G'.cocone v
      ((G.moveIso planeDisks (slitPath 0 π)).symm ≪≫ ζ ≪≫
        G'.moveIso planeDisks (slitPath 0 π)) hv := by
  set ζπ := (G.moveIso planeDisks (slitPath.{w + 1} 0 π)).symm ≪≫ ζ ≪≫
    G'.moveIso planeDisks (slitPath 0 π) with hζπ
  have hrot : G.action.move planeDisks (slitPath 0 π) ≫ ζπ.hom =
      ζ.hom ≫ G'.action.move planeDisks (slitPath 0 π) := by
    change (G.moveIso planeDisks (slitPath 0 π)).hom ≫ _ = _
    rw [hζπ]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    rfl
  have hrefl : ∀ {c : ℝ} (θ : G.cocone.leg planeDisks (slitHom c) ≅
      G'.cocone.leg planeDisks (slitHom c)),
      G.action.move planeDisks (slitPath c c) ≫ θ.hom =
        θ.hom ≫ G'.action.move planeDisks (slitPath c c) := fun {c} θ => by
    have e : slitPath.{w + 1} c c = Path.refl _ := Path.ext (funext fun t => by
      simp [slitPath, Path.segment])
    rw [e, G.action.move_refl, G'.action.move_refl, Category.id_comp, Category.comp_id]
  -- the four pairs of ends: both slits at zero, the first a turn on, both at `π`, the half planes
  let a₀ : sectorEnds := ⟨_, mem_pt 0 0⟩
  let a₁ : sectorEnds := ⟨_, mem_pt (0 + 2 * π) 0⟩
  let b₀ : sectorEnds := ⟨_, mem_pt π π⟩
  let m : sectorEnds := ⟨_, mem_halves⟩
  let seg : ∀ p q : sectorEnds, Path (sectorsAt.{w + 1} hab p) (sectorsAt hab q) := fun p q =>
    (endsPath p q).map (continuous_sectorsAt hab)
  have h2π : ((2 * π : ℝ) : Real.Angle) = 0 := Real.Angle.coe_two_pi
  have hz : ((0 : ℝ) : Real.Angle) = 0 := Real.Angle.coe_zero
  have hseg : ∀ {p q : sectorEnds} {c₀ c₁ e e' : ℝ}, (e : Real.Angle) = 0 → (e' : Real.Angle) = 0 →
      (c₀ + e ≤ p.1.1.1 ∧ p.1.1.2 ≤ c₀ + e + 2 * π ∧ c₀ + e' ≤ p.1.2.1 ∧
        p.1.2.2 ≤ c₀ + e' + 2 * π) →
      (c₁ + e ≤ q.1.1.1 ∧ q.1.1.2 ≤ c₁ + e + 2 * π ∧ c₁ + e' ≤ q.1.2.1 ∧
        q.1.2.2 ≤ c₁ + e' + 2 * π) →
      ∀ (t : I) x, direction (Hom.toContinuousMap (seg p q t) x) ≠
        (AffineMap.lineMap c₀ c₁ (t : ℝ) : ℝ) := by
    intro p q c₀ c₁ e e' he he' hp hq t x
    refine direction_sectorsAt_ne hab he he' ?_ ?_ ?_ ?_ x <;>
      · have h0 := t.2.1
        have h1 := t.2.2
        simp only [endsPath, Path.coe_mk_mk, AffineMap.lineMap_apply_module, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
  have hin : ∀ {p : sectorEnds} {d e e' : ℝ}, (e : Real.Angle) = 0 → (e' : Real.Angle) = 0 →
      (d + e ≤ p.1.1.1 ∧ p.1.1.2 ≤ d + e + 2 * π ∧ d + e' ≤ p.1.2.1 ∧
        p.1.2.2 ≤ d + e' + 2 * π) →
      ∃ r, r ≫ slitHom.{w + 1} d = sectorsAt hab p := fun {p d e e'} he he' hp =>
    exists_comp_eq_of_range_subset _ _ (by
      rintro _ ⟨x, rfl⟩
      exact (range_slitHom d).symm.subset
        (direction_sectorsAt_ne hab he he' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 x))
  have hπ := Real.pi_pos
  obtain ⟨r₀, hr₀⟩ := hin (p := a₀) (d := 0) hz hz
    ⟨by simp [a₀], by simp [a₀], by simp [a₀], by simp [a₀]⟩
  obtain ⟨r₁, hr₁⟩ := hin (p := a₁) (d := 0) h2π hz
    ⟨by simp [a₁], by simp [a₁], by simp [a₁], by simp [a₁]⟩
  obtain ⟨rb, hrb⟩ := hin (p := b₀) (d := π) hz hz
    ⟨by simp [b₀], by simp [b₀], by simp [b₀], by simp [b₀]⟩
  obtain ⟨rm, hrm⟩ := hin (p := m) (d := 0) h2π hz
    ⟨by simp [m], by simp [m]; linarith, by simp [m]; linarith, by simp [m]⟩
  obtain ⟨rm', hrm'⟩ := hin (p := m) (d := π) hz hz
    ⟨by simp [m]; linarith, by simp [m]; linarith, by simp [m], by simp [m]; linarith⟩
  have hA : G.action.move twoDisks (seg a₁ m) ≫ (crossPush G.cocone G'.cocone rm ζ hrm).hom =
      (crossPush G.cocone G'.cocone r₁ ζ hr₁).hom ≫ G'.action.move twoDisks (seg a₁ m) :=
    square_of_avoid (hrefl ζ) _ (hseg h2π hz
      ⟨by simp [a₁], by simp [a₁], by simp [a₁], by simp [a₁]⟩
      ⟨by simp [m], by simp [m]; linarith, by simp [m]; linarith, by simp [m]⟩) _ hr₁ _ hrm
  have hB : G.action.move twoDisks (seg b₀ m) ≫ (crossPush G.cocone G'.cocone rm' ζπ hrm').hom =
      (crossPush G.cocone G'.cocone rb ζπ hrb).hom ≫ G'.action.move twoDisks (seg b₀ m) :=
    square_of_avoid (hrefl ζπ) _ (hseg hz hz
      ⟨by simp [b₀], by simp [b₀], by simp [b₀], by simp [b₀]⟩
      ⟨by simp [m]; linarith, by simp [m]; linarith, by simp [m], by simp [m]; linarith⟩)
      _ hrb _ hrm'
  have hD : G.action.move twoDisks (seg a₀ b₀) ≫ (crossPush G.cocone G'.cocone rb ζπ hrb).hom =
      (crossPush G.cocone G'.cocone r₀ ζ hr₀).hom ≫ G'.action.move twoDisks (seg a₀ b₀) :=
    square_of_avoid hrot _ (hseg hz hz
      ⟨by simp [a₀], by simp [a₀], by simp [a₀], by simp [a₀]⟩
      ⟨by simp [b₀], by simp [b₀], by simp [b₀], by simp [b₀]⟩) _ hr₀ _ hrb
  have hC : G.action.move twoDisks (seg a₀ a₁) ≫ (crossPush G.cocone G'.cocone r₁ ζ hr₁).hom =
      (crossPush G.cocone G'.cocone r₀ ζ hr₀).hom ≫ G'.action.move twoDisks (seg a₀ a₁) := by
    have key : ∀ (h' : twoDisks.{w}.1 ⟶ puncturedPlane.{w + 1})
        (_ : nestedHom hab (slitHom 0) (slitHom 0) = h')
        (δ : Path (nestedHom hab (slitHom.{w + 1} 0) (slitHom 0)) h')
        (_ : ∀ t, δ t = nestedTurn hab t) (r : twoDisks.{w}.1 ⟶ Surface.plane false)
        (e' : r ≫ slitHom 0 = h'),
        G.action.move twoDisks δ ≫ (crossPush G.cocone G'.cocone r ζ e').hom =
          (crossPush G.cocone G'.cocone r₀ ζ hr₀).hom ≫ G'.action.move twoDisks δ := by
      rintro _ rfl δ hδ r e'
      obtain rfl : δ = nestedTurn hab := Path.ext (funext hδ)
      obtain rfl : r = r₀ := hom_eq_of_comp_eq _ (e'.trans hr₀.symm)
      exact hturn r e'
    refine key (sectorsAt hab a₁) ?_ (seg a₀ a₁) (fun t => ?_) r₁ hr₁
    · exact congrArg (fun f => nestedHom hab f (slitHom 0)) (slitHom_add_two_pi 0).symm
    · change nestedHom hab _ _ = nestedHom hab (slitHom (Path.segment (0 : ℝ) (0 + 2 * π) t)) _
      simp only [fstSector, sndSector, slitHom, endsPath, Path.coe_mk_mk, a₀, a₁,
        AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Path.segment_apply, zero_add]
      congr 2 <;> ring
  -- agreement at the half planes at two depths
  have hm : crossPush G.cocone G'.cocone (X := twoDisks) (h := sectorsAt hab m) rm ζ hrm =
      crossPush G.cocone G'.cocone (X := twoDisks) (h := sectorsAt hab m) rm' ζπ hrm' := by
    have hh : Path.Homotopic ((seg a₀ a₁).trans (seg a₁ m)) ((seg a₀ b₀).trans (seg b₀ m)) := by
      have := convex_sectorEnds.contractibleSpace ⟨_, mem_halves⟩
      have h := (SimplyConnectedSpace.paths_homotopic ((endsPath a₀ a₁).trans (endsPath a₁ m))
        ((endsPath a₀ b₀).trans (endsPath b₀ m))).map ⟨_, continuous_sectorsAt.{w + 1} hab⟩
      rwa [Path.map_trans, Path.map_trans] at h
    refine Iso.ext ((cancel_epi (G.moveIso twoDisks ((seg a₀ a₁).trans (seg a₁ m))).hom).1 ?_)
    change G.action.move twoDisks _ ≫ _ = G.action.move twoDisks _ ≫ _
    conv_rhs => rw [G.action.move_congr twoDisks hh]
    rw [G.action.move_trans, G.action.move_trans, Category.assoc, Category.assoc, hA, hB,
      ← Category.assoc, hC, ← Category.assoc (G.action.move twoDisks (seg a₀ b₀)), hD,
      Category.assoc, Category.assoc, ← G'.action.move_trans, ← G'.action.move_trans,
      G'.action.move_congr twoDisks hh]
  -- from the half planes at two depths to the half planes themselves
  have hdist : Disjoint (arc.{w + 1} π (2 * π)) (arc (2 * π) (π + 2 * π)) :=
    disjoint_arc (by linarith) (by linarith)
  let R : I → (twoDisks.{w}.1 ⟶ puncturedPlane.{w + 1}) := fun t =>
    pairHom (fstSector m ≫ radialPunctured (IncreasingMap.mix t IncreasingMap.id a))
      (sndSector m ≫ radialPunctured (IncreasingMap.mix t IncreasingMap.id b)) (by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hy' := congrArg direction hy
      simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
        direction_radialPunctured] at hy'
      have h₁ := (range_sectorHom _ _).subset
        (mem_range_self x : _ ∈ range (Hom.toContinuousMap (fstSector.{w + 1} m)))
      have h₂ := (range_sectorHom _ _).subset
        (mem_range_self y : _ ∈ range (Hom.toContinuousMap (sndSector.{w + 1} m)))
      rw [arc, mem_preimage, ← hy'] at h₁
      refine disjoint_left.1 hdist h₂ ?_
      rw [show π + 2 * π = 3 * π by ring]
      exact h₁)
  have hRc : Continuous R := continuous_pairHom _ _
    ((Surface.continuous_comp false _ _ _).comp (continuous_const.prodMk
      (continuous_radialPunctured _ (IncreasingMap.continuous_mix _ _))))
    ((Surface.continuous_comp false _ _ _).comp (continuous_const.prodMk
      (continuous_radialPunctured _ (IncreasingMap.continuous_mix _ _)))) _
  let H : Path (R 0) (sectorsAt hab m) := ⟨⟨R, hRc⟩, rfl, by
    simp [R, sectorsAt, nestedHom, IncreasingMap.mix_one]⟩
  have hRdir : ∀ (t : I) x,
      direction (Hom.toContinuousMap (R t) x) ≠ ((0 : ℝ) : Real.Angle) ∧
        direction (Hom.toContinuousMap (R t) x) ≠ (π : Real.Angle) := by
    intro t x
    rcases (range_pairHom _ _ _).subset (mem_range_self x : _ ∈
        range (Hom.toContinuousMap (R t))) with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      rw [← hy, Hom.toContinuousMap_comp, ContinuousMap.comp_apply, direction_radialPunctured]
    · exact ⟨direction_sector_ne (e := 2 * π) _ _ h2π (by simp [m]) (by simp [m]; linarith)
          (mem_range_self y),
        direction_sector_ne (e := 0) _ _ hz (by simp [m]; linarith) (by simp [m]; linarith)
          (mem_range_self y)⟩
    · exact ⟨direction_sector_ne (e := 0) _ _ hz (by simp [m]; linarith) (by simp [m])
          (mem_range_self y),
        direction_sector_ne (e := 0) _ _ hz (by simp [m]) (by simp [m]; linarith)
          (mem_range_self y)⟩
  obtain ⟨us, hus⟩ := exists_comp_eq_of_range_subset (slitHom.{w + 1} 0) (R 0) (by
    rintro _ ⟨x, rfl⟩
    exact (range_slitHom 0).symm.subset (hRdir 0 x).1)
  obtain ⟨vs, hvs⟩ := exists_comp_eq_of_range_subset (slitHom.{w + 1} π) (R 0) (by
    rintro _ ⟨x, rfl⟩
    exact (range_slitHom π).symm.subset (hRdir 0 x).2)
  have hs : crossPush G.cocone G'.cocone us ζ hus = crossPush G.cocone G'.cocone vs ζπ hvs := by
    have hs₀ := square_of_avoid (hrefl ζ) H (fun t x => by
      rw [AffineMap.lineMap_same_apply]
      exact (hRdir t x).1) us hus rm hrm
    have hs₁ := square_of_avoid (hrefl ζπ) H (fun t x => by
      rw [AffineMap.lineMap_same_apply]
      exact (hRdir t x).2) vs hvs rm' hrm'
    rw [hm, hs₁] at hs₀
    exact Iso.ext ((cancel_mono (G'.moveIso twoDisks H).hom).1 hs₀.symm)
  -- every union of planes in both slits factors through the half planes
  obtain ⟨x, rfl⟩ := exists_comp_eq_of_range_subset (R 0) h (by
    rintro _ ⟨y, rfl⟩
    have h₀ : direction (Hom.toContinuousMap h y) ≠ ((0 : ℝ) : Real.Angle) :=
      (range_slitHom 0).subset ⟨_, congrArg (fun φ => Hom.toContinuousMap φ y) hu⟩
    have h₁ : direction (Hom.toContinuousMap h y) ≠ (π : Real.Angle) :=
      (range_slitHom π).subset ⟨_, congrArg (fun φ => Hom.toContinuousMap φ y) hv⟩
    have hy : Hom.toContinuousMap h y ∈ arc π (2 * π) ∪ arc (2 * π) (π + 2 * π) := by
      rw [arc_union_arc (by linarith) (by linarith)]
      exact ⟨h₁, by rwa [h2π, ← hz]⟩
    simp only [R, range_pairHom, IncreasingMap.mix_zero, radialPunctured_id, Category.comp_id]
    rcases hy with hy | hy
    · exact Or.inr ((range_sectorHom _ _).symm.subset hy)
    · refine Or.inl ((range_sectorHom _ _).symm.subset ?_)
      show _ ∈ arc (2 * π) (3 * π)
      rwa [show 3 * π = π + 2 * π by ring])
  obtain rfl : u = x ≫ us := hom_eq_of_comp_eq _ (by rw [hu, Category.assoc, hus])
  obtain rfl : v = x ≫ vs := hom_eq_of_comp_eq _ (by rw [hv, Category.assoc, hvs])
  rw [← crossPush_comp _ _ x us _ rfl ζ hus rfl, ← crossPush_comp _ _ x vs _ rfl ζπ hvs rfl, hs]

end FactorizationHomology.Bridge

end
