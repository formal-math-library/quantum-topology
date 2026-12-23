/-
Two one-sided circles in the Klein bottle, with their links in the oriented interval bundle.
-/
import Canon.Export.Skein.StateBracket
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Export.Skein.FramingCount
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Topology.FiniteCoverComponents
import Canon.Lemmas.Topology.OneSidedCircle

/-!
# Two one-sided circles of the Klein bottle

The Klein bottle is the quotient of `S¹ × ℝ` by `(z, t) ∼ (z⁻¹, t + 1)`, and the lines over the two
fixed points `1` and `-1` of `z ↦ z⁻¹` are circles in it, both one-sided.  In the oriented interval
bundle over the Klein bottle bands about the two circles with an odd number of half twists are
annuli, so they form a framed link, whose diagram is the union of the two circles.

## Main definitions

* `Export.BracketWitness.KleinBundle`: the oriented interval bundle over the Klein bottle.
* `Export.BracketWitness.kleinProj`: its projection.

## Main results

* `Surface.BoundsSmoothDisk.isTwoSidedCircle`: a circle that bounds a disc is two-sided.
* `Export.BracketWitness.exists_kleinCircles`: the two circles, the links and their half twists.
-/

open Set Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Export.BracketWitness

open Manifold MappingTorusB Skein Skein.Fibred

/-- The map onto the open interval is a local diffeomorphism. -/
theorem isLocalDiffeomorph_heightLevel : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ heightLevel :=
  fun z => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun _ => contMDiff_heightLevel.contMDiffAt) <|
      bijective_mfderiv_of_leftInverse (by simp) (contMDiff_heightLevel.mdifferentiable (by simp) z)
        ((contMDiffAt_levelHeight z).mdifferentiableAt (by simp)) levelHeight_heightLevel

/-- Opposite heights have opposite levels. -/
theorem heightLevel_neg (z : ℝ) : heightLevel (-z) = unitInterval.symm (heightLevel z) := by
  refine Subtype.ext ?_
  simp [coe_heightLevel, OpenPartialHomeomorph.univUnitBall]
  ring

/-- The model of the interval bundle over the Klein bottle. -/
abbrev kleinModel : ModelWithCorners ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ)
    (ModelProd (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) ℝ) :=
  ((𝓡∂ 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)

/-- The oriented interval bundle over the Klein bottle: the quotient of the thickened cylinder
by the identifications `((z, u), t) ∼ ((z⁻¹, 1 - u), t + 1)`. -/
abbrev KleinBundle : Type :=
  MappingTorusB (twist CircleOverHalfSpace.reflection).toHomeomorph

/-- The projection of the bundle. -/
def kleinProj (x : KleinBundle) : KleinBottle :=
  KleinBottle.ofMappingTorus (thickeningProj CircleOverHalfSpace.reflection x)

/-- The zero section of the bundle. -/
def kleinZero (y : KleinBottle) : KleinBundle :=
  thickeningZero CircleOverHalfSpace.reflection (KleinBottle.ofMappingTorus.symm y)

/-- The bundle is an interval bundle over the Klein bottle. -/
theorem isIBundleWithZeroSection_klein :
    IsIBundleWithZeroSection kleinModel (𝓡∂ 2) kleinProj kleinZero := fun b => by
  obtain ⟨e, hb, he, he', hs⟩ := isIBundleWithZeroSection_thickening
    CircleOverHalfSpace.reflection (KleinBottle.ofMappingTorus.symm b)
  refine ⟨e, hb, ?_, ?_, hs⟩
  · exact (KleinBottle.ofMappingTorus.contMDiff.prodMap contMDiff_id).comp_contMDiffOn he
  · exact he'.comp (KleinBottle.ofMappingTorus.symm.contMDiff.prodMap contMDiff_id).contMDiffOn
      fun _ hx => hx

/-- The coordinates of space, split. -/
private def split : EuclideanSpace ℝ (Fin 3)
    ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ (ℝ × ℝ) × ℝ where
  toFun q := ((q 1, q 2), q 0)
  invFun a := !₂[a.2, a.1.1, a.1.2]
  left_inv q := by
    ext i
    fin_cases i <;> rfl
  right_inv a := rfl
  contMDiff_toFun := by
    have h (i : Fin 3) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin 3) => q i := ContDiff.contMDiff (by fun_prop)
    exact ((h 1).prodMk (h 2)).prodMk (h 0)
  contMDiff_invFun := by
    have h (i : Fin 3) {f : (ℝ × ℝ) × ℝ → ℝ}
        (hf : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) :
        ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          fun a => f a • (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3)) :=
      hf.smul contMDiff_const
    refine ((h 0 contMDiff_snd).add ((h 1 (contMDiff_fst.comp contMDiff_fst)).add
      (h 2 (contMDiff_snd.comp contMDiff_fst)))).congr fun a => ?_
    ext i
    fin_cases i <;> simp <;> rfl

/-- The point of the bundle at the time `q 0`, the angle `q 1` and the height `q 2`. -/
def kleinPoint (q : EuclideanSpace ℝ (Fin 3)) : KleinBundle :=
  mk _ ((CircleOverHalfSpace.ofCircle (Circle.exp (q 1)), heightLevel (q 2)), q 0)

/-- Space covers the interior of the bundle by local diffeomorphisms. -/
theorem isLocalDiffeomorph_kleinPoint :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) kleinModel ∞ kleinPoint := fun q => by
  have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (CircleOverHalfSpace.ofCircle ∘ Circle.exp) :=
    fun x => (isLocalDiffeomorph_circleExp x).comp _ _
      (CircleOverHalfSpace.ofCircle.isLocalDiffeomorph _)
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact (split.isLocalDiffeomorph q).comp _ _
    (((h1.prodMap isLocalDiffeomorph_heightLevel).prodMap h2 (split q)).comp _ _
      (isLocalDiffeomorph_mk (twist CircleOverHalfSpace.reflection) _))

/-- The powers of the twist of the thickened circle, an involution. -/
theorem twist_zpow (n : ℤ) : (twist CircleOverHalfSpace.reflection).toHomeomorph ^ n =
    if Even n then 1 else (twist CircleOverHalfSpace.reflection).toHomeomorph := by
  have h : (twist CircleOverHalfSpace.reflection).toHomeomorph ^ (2 : ℤ) = 1 :=
    Homeomorph.ext fun a => Prod.ext (inv_inv (CircleOverHalfSpace.ofCircle.symm a.1))
      (unitInterval.symm_symm a.2)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [if_pos (even_two_mul k), zpow_mul, h, one_zpow]
  · rw [if_neg (by simp), zpow_add_one, zpow_mul, h, one_zpow, one_mul]

/-- Points of space with the same image. -/
theorem exists_of_kleinPoint_eq {q q' : EuclideanSpace ℝ (Fin 3)}
    (h : kleinPoint q = kleinPoint q') : ∃ n : ℤ, q' 0 = q 0 + n ∧
      ((Even n ∧ Circle.exp (q' 1) = Circle.exp (q 1) ∧ q' 2 = q 2) ∨
        (¬ Even n ∧ Circle.exp (q' 1) = Circle.exp (-q 1) ∧ q' 2 = -q 2)) := by
  obtain ⟨n, hn⟩ := (mk_eq_mk_iff _).1 h
  rw [twist_zpow] at hn
  refine ⟨n, congrArg Prod.snd hn, ?_⟩
  have h1 := congrArg Prod.fst hn
  have hinj : Injective heightLevel := LeftInverse.injective levelHeight_heightLevel
  by_cases hne : Even n
  · rw [if_pos hne] at h1
    exact Or.inl ⟨hne, congrArg Prod.fst h1, hinj (congrArg Prod.snd h1)⟩
  · rw [if_neg hne] at h1
    exact Or.inr ⟨hne, (congrArg Prod.fst h1).trans (Circle.exp_neg _).symm,
      hinj ((congrArg Prod.snd h1).trans (heightLevel_neg _).symm)⟩

/-- The glide of space. -/
theorem kleinPoint_add_one (s x y : ℝ) :
    kleinPoint !₂[s + 1, x, y] = kleinPoint !₂[s, -x, -y] := by
  refine Eq.trans (congrArg (mk _) (Prod.ext (Prod.ext ?_ ?_) ?_)) (mk_apply_add_one _ _ _)
  · exact (inv_eq_iff_eq_inv.1 (Circle.exp_neg x).symm)
  · exact (unitInterval.symm_symm _).symm.trans (congrArg _ (heightLevel_neg y).symm)
  · rfl

/-- Going back from a circle of the bundle at an angle `0` or `π`. -/
theorem exp_neg_add (i : ℕ) (x : ℝ) :
    Circle.exp (-(i * π + x)) = Circle.exp (i * π + -x) := by
  have h := Circle.periodic_exp.nat_mul i (-(i * π + x))
  rw [← h]
  congr 1
  ring

/-- The tubes about the two circles. -/
def kleinTube (i : Fin 2) (q : EuclideanSpace ℝ (Fin 3)) : KleinBundle :=
  kleinPoint (!₂[0, (i : ℕ) * π, 0] + q)

/-- Once round a circle its tube comes back after half a turn. -/
theorem kleinTube_add_one (i : Fin 2) (s x y : ℝ) :
    kleinTube i !₂[s + 1, x, y] = kleinTube i !₂[s, -x, -y] := by
  have h : ∀ s x y : ℝ, kleinTube i !₂[s, x, y] = kleinPoint !₂[s, (i : ℕ) * π + x, y] :=
    fun s x y => congrArg kleinPoint (by ext j; fin_cases j <;> simp)
  rw [h, h, kleinPoint_add_one]
  exact congrArg (fun z => mk _ ((CircleOverHalfSpace.ofCircle z, heightLevel (-y)), s))
    (exp_neg_add i x)

/-- The two tubes preserve orientation, for one of the two orientations of the bundle. -/
theorem exists_isTube_kleinTube : ∃ o : Orientation kleinModel KleinBundle, IsTube o kleinTube := by
  have hbij (q) : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) kleinModel kleinPoint q) :=
    (isLocalDiffeomorph_kleinPoint q).bijective_mfderiv (by simp)
  obtain ⟨o, ho⟩ : ∃ o : Orientation kleinModel KleinBundle,
      (Orientation.euclidean 3).PreservesAt o kleinPoint 0 := by
    obtain ⟨o, -⟩ := existsUnique_orientation
      (CircleOverHalfSpace.orientation.prod (Orientation.icc 0 1))
      (twist CircleOverHalfSpace.reflection)
      (preserves_twist CircleOverHalfSpace.reverses_reflection)
      ((Module.Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (Module.finrank_self ℝ).symm)).orientation
    exact (Orientation.preservesAt_or_neg (Orientation.euclidean 3) o (hbij 0)).elim
      (fun h => ⟨o, h⟩) fun h => ⟨-o, h⟩
  have hsm := isLocalDiffeomorph_kleinPoint.contMDiff
  refine ⟨o, fun i => hsm.comp (ContDiff.contMDiff (by fun_prop)), fun i s => ?_,
    fun i => .inr fun s x y => ?_⟩
  · exact (ho.of_isPreconnected isPreconnected_univ (fun x _ => (hsm x).of_le (by simp))
      (fun q _ => hbij q) (mem_univ _) (mem_univ _)).comp
        (Orientation.euclidean_preserves_add_left _ _) (hsm.mdifferentiable (by simp) _)
        (DifferentiableAt.mdifferentiableAt (by fun_prop))
  · exact kleinTube_add_one i s x y

/-- The points of the bundle over points of space are interior. -/
theorem isInteriorPoint_kleinPoint (q : EuclideanSpace ℝ (Fin 3)) :
    kleinModel.IsInteriorPoint (kleinPoint q) :=
  ((isLocalDiffeomorph_kleinPoint q).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- Turned strips are immersed. -/
theorem injective_fderiv_turnPoint {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x : ℝ × ℝ) :
    Injective (fderiv ℝ (turnPoint θ) x) := by
  let r : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ :=
    fun v => (v 0, v 1 * Real.cos (θ (v 0)) + v 2 * Real.sin (θ (v 0)))
  have hr : ContDiff ℝ ∞ r := by
    have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => θ (v 0) := hθ.comp (by fun_prop)
    exact ContDiff.prodMk (by fun_prop) (by fun_prop)
  have hid : r ∘ turnPoint θ = id := funext fun q => Prod.ext rfl <| by
    simp [r, turnPoint]
    linear_combination q.2 * Real.sin_sq_add_cos_sq (θ q.1)
  have h := fderiv_comp x (hr.differentiable (by simp) _)
    ((contDiff_turnPoint hθ).differentiable (by simp) x)
  rw [hid, fderiv_id] at h
  exact LeftInverse.injective (g := fderiv ℝ r (turnPoint θ x)) fun v =>
    (DFunLike.congr_fun h v).symm

/-- Angles near `0` or near `π` with the same point of the circle. -/
theorem eq_of_exp_eq {i j : Fin 2} {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : Circle.exp ((j : ℕ) * π + b) = Circle.exp ((i : ℕ) * π + a)) : i = j ∧ b = a := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hd : ((2 * m + (i : ℕ) - (j : ℕ) : ℤ) : ℝ) * π = b - a := by
    push_cast
    linarith
  have h0 : 2 * m + (i : ℕ) - (j : ℕ) = (0 : ℤ) := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |((2 * m + (i : ℕ) - (j : ℕ) : ℤ) : ℝ)| := mod_cast Int.one_le_abs hne
    have h2 := congrArg abs hd
    rw [abs_mul, abs_of_pos Real.pi_pos] at h2
    nlinarith [abs_sub b a, Real.pi_gt_three]
  have hij : i = j := Fin.ext (by omega)
  refine ⟨hij, ?_⟩
  rw [h0, Int.cast_zero, zero_mul] at hd
  linarith

/-- The bands about the two circles with `k i` half turns. -/
def kleinBands (k : Fin 2 → ℤ) : Fin 2 → ℝ × ℝ → KleinBundle :=
  tubeBand kleinTube fun i s => k i * π * s

theorem isBandFamily_kleinBands {k : Fin 2 → ℤ} (hk : ∀ i, Odd (k i)) :
    IsBandFamily kleinModel (kleinBands k) := by
  have hθ : ∀ i, ContDiff ℝ ∞ fun s : ℝ => k i * π * s := fun i => by fun_prop
  have hb : ∀ i q, kleinBands k i q =
      kleinPoint (!₂[0, (i : ℕ) * π, 0] + turnPoint (fun s => k i * π * s) q) := fun _ _ => rfl
  obtain ⟨o, ho⟩ := exists_isTube_kleinTube
  refine ⟨fun i => ho.contMDiff_tubeBand hθ i, fun i s t => ?_, fun i s t _ => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t _ => ?_⟩
  · have h : (k i : ℝ) * π * (s + 1) = k i * π * s + k i * π := by ring
    simp only [kleinBands, tubeBand, kleinTube_add_one, h, Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, (hk i).neg_one_zpow, neg_mul, one_mul, mul_neg, neg_neg]
  · have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (I'' := kleinModel) (g := kleinPoint)
      (f := fun q => !₂[0, (i : ℕ) * π, 0] + turnPoint (fun s => k i * π * s) q) ((s, t) : ℝ × ℝ)
      (isLocalDiffeomorph_kleinPoint.contMDiff.mdifferentiable (by simp) _)
      (((contDiff_turnPoint (hθ i)).differentiable (by simp) _).const_add _).mdifferentiableAt
    have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) kleinModel (kleinBands k i) (s, t) = _ := h
    rw [h', mfderiv_eq_fderiv, fderiv_const_add]
    exact ((isLocalDiffeomorph_kleinPoint _).bijective_mfderiv (by simp)).1.comp
      (injective_fderiv_turnPoint (hθ i) _)
  · rw [hb, hb] at h
    obtain ⟨n, hn, h'⟩ := exists_of_kleinPoint_eq h
    simp only [turnPoint, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_add] at hn h'
    have hle : ∀ {t x : ℝ}, |t| ≤ 1 → |t * Real.cos x| ≤ 1 := fun {t x} ht => by
      rw [abs_mul]
      exact mul_le_one₀ ht (abs_nonneg _) (Real.abs_cos_le_one x)
    have key : ∀ m : ℤ, (k i : ℝ) * π * (s + m) = k i * π * s + (k i * m : ℤ) * π := fun m => by
      push_cast
      ring
    have hsc := Real.sin_sq_add_cos_sq (k i * π * s)
    rcases h' with ⟨hev, h1, h2⟩ | ⟨hodd, h1, h2⟩
    · obtain ⟨rfl, h3⟩ := eq_of_exp_eq (hle ht) (hle ht') h1
      rw [hn, key, Real.cos_add_int_mul_pi, (hev.mul_left _).neg_one_zpow, one_mul] at h3
      rw [hn, key, Real.sin_add_int_mul_pi, (hev.mul_left _).neg_one_zpow, one_mul] at h2
      refine ⟨rfl, ?_, n, hn⟩
      linear_combination (t' - t) * hsc - Real.cos (k i * π * s) * h3 -
        Real.sin (k i * π * s) * h2
    · rw [exp_neg_add] at h1
      obtain ⟨rfl, h3⟩ := eq_of_exp_eq (by rw [abs_neg]; exact hle ht) (hle ht') h1
      have ho : (-1 : ℝ) ^ (k i * n) = -1 :=
        ((hk i).mul (Int.not_even_iff_odd.1 hodd)).neg_one_zpow
      rw [hn, key, Real.cos_add_int_mul_pi, ho] at h3
      rw [hn, key, Real.sin_add_int_mul_pi, ho] at h2
      refine ⟨rfl, ?_, n, hn⟩
      linear_combination (t' - t) * hsc + Real.cos (k i * π * s) * h3 +
        Real.sin (k i * π * s) * h2
  · rw [hb]
    exact isInteriorPoint_kleinPoint _

/-- The zero section over the shadows of its points. -/
theorem kleinZero_kleinProj (s a : ℝ) :
    kleinZero (kleinProj (kleinPoint !₂[s, a, 0])) = kleinPoint !₂[s, a, 0] := by
  have h : unitInterval.half = heightLevel 0 := Subtype.ext (by
    rw [coe_heightLevel, OpenPartialHomeomorph.univUnitBall_apply_zero]
    norm_num [unitInterval.half])
  exact congrArg (fun u => mk _ ((CircleOverHalfSpace.ofCircle (Circle.exp a), u), s)) h

/-- The strips of the Klein bottle about the two circles. -/
def kleinStrip (i : Fin 2) (x : ℝ × ℝ) : KleinBottle :=
  kleinProj (kleinPoint !₂[x.1, (i : ℕ) * π + OpenPartialHomeomorph.univUnitBall x.2, 0])

/-- The strips about the two circles are disjoint. -/
theorem eq_of_kleinStrip_eq {i j : Fin 2} {x y : ℝ × ℝ} (h : kleinStrip i x = kleinStrip j y) :
    i = j ∧ (x.2 = 0 → y.2 = 0) := by
  have h' := congrArg kleinZero h
  simp only [kleinStrip, kleinZero_kleinProj] at h'
  obtain ⟨n, -, hang⟩ := exists_of_kleinPoint_eq h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hang
  have hle : ∀ z : ℝ, |OpenPartialHomeomorph.univUnitBall z| ≤ 1 := fun z => by
    have h := OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs] at h
    exact h.le
  have hinj : ∀ z : ℝ, OpenPartialHomeomorph.univUnitBall z = 0 → z = 0 := fun z hz =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
      (hz.trans OpenPartialHomeomorph.univUnitBall_apply_zero.symm)
  rcases hang with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · obtain ⟨rfl, h2⟩ := eq_of_exp_eq (hle _) (hle _) h1
    exact ⟨rfl, fun h0 => hinj _ (by simp [h2, h0])⟩
  · rw [exp_neg_add] at h1
    obtain ⟨rfl, h2⟩ := eq_of_exp_eq (by rw [abs_neg]; exact hle _) (hle _) h1
    exact ⟨rfl, fun h0 => hinj _ (by simp [h2, h0])⟩

/-- The strips about the two circles are open and turn over once round the circles. -/
theorem kleinStrip_data (i : Fin 2) : Continuous (kleinStrip i) ∧ IsOpenMap (kleinStrip i) ∧
    ∀ t y, kleinStrip i (t + 1, -y) = kleinStrip i (t, y) := by
  have h1 : kleinStrip i = KleinBottle.proj ∘ Prod.map (fun y : ℝ => CircleOverHalfSpace.ofCircle
    (Circle.exp ((i : ℕ) * π + OpenPartialHomeomorph.univUnitBall y))) id ∘ Prod.swap := rfl
  have hU := (OpenPartialHomeomorph.univUnitBall (E := ℝ)).isOpenEmbedding rfl
  refine ⟨?_, ?_, fun t y => ?_⟩
  · rw [h1]
    refine KleinBottle.isPresentation_proj.continuous.comp (Continuous.comp (Continuous.prodMap ?_
      continuous_id) continuous_swap)
    exact CircleOverHalfSpace.ofCircle.continuous.comp
      (Circle.exp.continuous.comp (continuous_const.add hU.continuous))
  · rw [h1]
    refine KleinBottle.isPresentation_proj.isOpenMap.comp (IsOpenMap.comp (IsOpenMap.prodMap ?_
      IsOpenMap.id) (Homeomorph.prodComm ℝ ℝ).isOpenMap)
    exact CircleOverHalfSpace.ofCircle.toHomeomorph.isOpenMap.comp
      ((isLocalDiffeomorph_circleExp (n := ∞)).isOpenMap.comp
        ((isOpenMap_add_left _).comp hU.isOpenMap))
  · have h2 : OpenPartialHomeomorph.univUnitBall (-y) = -OpenPartialHomeomorph.univUnitBall y := by
      simp [OpenPartialHomeomorph.univUnitBall]
    have h3 : Circle.exp ((i : ℕ) * π + OpenPartialHomeomorph.univUnitBall (-y)) =
        (Circle.exp ((i : ℕ) * π + OpenPartialHomeomorph.univUnitBall y))⁻¹ := by
      rw [h2, ← exp_neg_add, Circle.exp_neg]
    exact (congrArg (fun z => KleinBottle.proj (CircleOverHalfSpace.ofCircle z, t + 1)) h3).trans
      (KleinBottle.proj_reflection _ t)

/-- **A circle that bounds a disc is two-sided.** -/
theorem _root_.Surface.BoundsSmoothDisk.isTwoSidedCircle {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {C : Set F}
    (h : Surface.BoundsSmoothDisk C) : IsTwoSidedCircle C := by
  obtain ⟨e, -, -, hball, rfl⟩ := h
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_thickening_subset_open e.open_target hball
  rw [thickening_closedBall hδ zero_le_one] at hsub
  refine ⟨e.symm '' Metric.ball 0 (δ + 1), ?_, ?_, ?_, ?_⟩
  · exact e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
  · exact image_mono fun v hv => by
      rw [mem_sphere_zero_iff_norm] at hv
      rw [mem_ball_zero_iff]
      linarith
  · exact ((Metric.isConnected_ball (by linarith))).image _ (e.continuousOn_symm.mono hsub)
  · intro hpre
    have hmem : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (δ + 1), ‖v‖ ≠ 1 →
        ‖v‖ ∈ (fun q => ‖e q‖) '' (e.symm '' Metric.ball 0 (δ + 1) \ e.symm '' Metric.sphere 0 1) :=
      fun v hv hv1 => ⟨e.symm v, ⟨mem_image_of_mem _ hv, by
        rintro ⟨w, hw, hwv⟩
        have hwt : w ∈ e.target := hball (Metric.sphere_subset_closedBall hw)
        rw [e.symm.injOn hwt (hsub hv) hwv] at hw
        exact hv1 (mem_sphere_zero_iff_norm.1 hw)⟩, by simp only [e.right_inv (hsub hv)]⟩
    have hs : e.symm '' Metric.ball 0 (δ + 1) ⊆ e.source := image_subset_iff.2 fun v hv =>
      e.map_target (hsub hv)
    have h2 : ‖(EuclideanSpace.single 0 (1 + δ / 2) : EuclideanSpace ℝ (Fin 2))‖ = 1 + δ / 2 := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    obtain ⟨q, ⟨hq, hqs⟩, hq1⟩ := (hpre.image _
      (e.continuousOn.mono (sdiff_subset.trans hs)).norm).Icc_subset
        (hmem 0 (Metric.mem_ball_self (by positivity)) (by simp))
        (hmem (EuclideanSpace.single 0 (1 + δ / 2)) (by rw [mem_ball_zero_iff, h2]; linarith)
          (by rw [h2]; linarith)) (show (1 : ℝ) ∈ _ by rw [h2, norm_zero]; constructor <;> linarith)
    exact hqs ⟨e q, mem_sphere_zero_iff_norm.2 hq1, e.left_inv (hs hq)⟩

/-- The two circles of the Klein bottle. -/
def kleinCircle (i : Fin 2) : Set KleinBottle :=
  range fun t => kleinStrip i (t, 0)

/-- The two circles are disjoint. -/
theorem disjoint_kleinCircle {i j : Fin 2} (h : i ≠ j) :
    Disjoint (kleinCircle i) (kleinCircle j) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
  exact h (eq_of_kleinStrip_eq ht').1.symm

/-- The two circles are closed. -/
theorem isClosed_kleinCircle (i : Fin 2) : IsClosed (kleinCircle i) := by
  have h : Periodic (fun t => kleinStrip i (t, 0)) 1 := fun t => by
    have h := (kleinStrip_data i).2.2 t 0
    rwa [neg_zero] at h
  exact (h.compact_of_continuous one_ne_zero
    ((kleinStrip_data i).1.comp (by fun_prop))).isClosed

/-- The two circles are one-sided. -/
theorem not_isTwoSidedCircle_kleinCircle (i : Fin 2) : ¬ IsTwoSidedCircle (kleinCircle i) := by
  rintro ⟨U, hU, hCU, hUc, hno⟩
  obtain ⟨hc, ho, hg⟩ := kleinStrip_data i
  refine hno (isPreconnected_sdiff_of_glide hc ho hg (isClosed_kleinCircle i) rfl ?_ hU hCU hUc)
  rintro t y hy ⟨t', ht'⟩
  exact hy ((eq_of_kleinStrip_eq ht').2 rfl)

/-- The one-sided circles of the union of the two circles. -/
theorem oneSidedCircles_iUnion_kleinCircle :
    oneSidedCircles (⋃ i, kleinCircle i) = range kleinCircle := by
  have hcomp : ∀ i, ∀ x ∈ kleinCircle i,
      connectedComponentIn (⋃ i, kleinCircle i) x = kleinCircle i := fun i x hx => by
    refine Subset.antisymm ?_ ?_
    · have h := connectedComponentIn_subset_biUnion_of_disjoint isClosed_kleinCircle (J := {i})
        (fun j hj k hk => disjoint_kleinCircle (by rintro rfl; exact hk hj)) rfl hx
      simpa using h
    · exact (isPreconnected_range ((kleinStrip_data i).1.comp
        (by fun_prop))).subset_connectedComponentIn hx (subset_iUnion kleinCircle i)
  ext C
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (hcomp i x hi).symm⟩
  · rintro ⟨i, rfl⟩
    have h0 : kleinStrip i (0, 0) ∈ kleinCircle i := mem_range_self 0
    exact ⟨⟨_, mem_iUnion.2 ⟨i, h0⟩, hcomp i _ h0⟩, not_isTwoSidedCircle_kleinCircle i⟩

/-- **Two one-sided circles.**  The Klein bottle has a multicurve of two one-sided circles.  For all
odd `k 0` and `k 1` it is the diagram, without crossings, of a link in the oriented interval bundle,
made of two annuli with `k 0` and `k 1` half twists against the surface. -/
theorem exists_kleinCircles : ∃ (o : Orientation kleinModel KleinBundle) (C : Set KleinBottle),
    Surface.IsSmoothMulticurve C ∧ (oneSidedCircles C).ncard = 2 ∧
      ∀ k : Fin 2 → ℤ, (∀ i, Odd (k i)) → ∃ (L : FramedLink kleinModel KleinBundle)
        (b : Fin 2 → ℝ × ℝ → KleinBundle) (D : SurfaceDiagram (∅ : Set KleinBottle)),
        IsRegularProjection o kleinProj L b ∧
          IsLinkDiagramOver o kleinProj (fun i s => b i (s, 0)) D ∧ D.carrier = C ∧
          D.crossings = ∅ ∧ IsFramingHalfTwists o kleinProj b (∑ i, k i) := by
  obtain ⟨o, ho⟩ := exists_isTube_kleinTube
  have hsec := isIBundleWithZeroSection_klein.isSectioned
  have hp := isSmoothlyFibred_of_isIBundleWithZeroSection (by simp) isIBundleWithZeroSection_klein o
  have htube : ∀ i s y, kleinTube i !₂[s, 0, y] = kleinPoint !₂[s, (i : ℕ) * π, y] := fun i s y =>
    congrArg kleinPoint (by ext j; fin_cases j <;> simp)
  have hcore : ∀ k i s, kleinBands k i (s, 0) = kleinTube i !₂[s, 0, 0] := fun k i s => by
    simp [kleinBands, tubeBand]
  have hc : IsCoreSystem kleinModel fun i s => kleinTube i !₂[s, 0, 0] := by
    simpa only [hcore] using
      isCoreSystem_of_isBandFamily (isBandFamily_kleinBands (k := 1) fun _ => odd_one)
  have hcs : ∀ i s, kleinTube i !₂[s, 0, 0] = kleinZero (kleinProj (kleinTube i !₂[s, 0, 0])) :=
    fun i s => by rw [htube, kleinZero_kleinProj]
  have hrange : ∀ i, range (fun s => kleinProj (kleinTube i !₂[s, 0, 0])) = kleinCircle i :=
    fun i => congrArg range (funext fun s => by
      simp [htube, kleinStrip])
  obtain ⟨hreg, h0⟩ := isRegularOver_of_zeroSection hsec o hc hcs
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hc hreg
  have hreg' : HasRegularShadows o kleinProj fun i s => kleinTube i !₂[s, 0, 0] := by
    simpa only [HasRegularShadows, IsRegularOver, verticalChart_iff_fibreChart, mem_univ,
      forall_const] using hreg
  refine ⟨o, ⋃ i, kleinCircle i, ⟨2, kleinCircle, fun i => ⟨?_, fun h =>
    not_isTwoSidedCircle_kleinCircle i h.isTwoSidedCircle⟩, fun i j => disjoint_kleinCircle, rfl⟩,
    ?_, fun k hk => ?_⟩
  · exact hrange i ▸ isSmoothSimpleClosedCurve_shadow hsec hc hcs i
  · have hinj : Injective kleinCircle := fun i j h => by
      by_contra hne
      exact disjoint_left.1 (disjoint_kleinCircle hne) (mem_range_self 0) (h ▸ mem_range_self 0)
    rw [oneSidedCircles_iUnion_kleinCircle, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj,
      Nat.card_fin]
  · have hb := isBandFamily_kleinBands hk
    have hr : IsRegularProjection o kleinProj (⟨bandSet (kleinBands k), 2, _, hb, rfl⟩ :
        FramedLink kleinModel KleinBundle) (kleinBands k) :=
      ⟨hp.isVerticallyFibred, hb, rfl, by simpa only [hcore] using hreg'⟩
    refine ⟨_, kleinBands k, D, hr, linkDiagram_of_shadow hr (by simpa only [hcore] using hD), ?_,
      hD.crossings_eq_empty hp hc hreg h0, isFramingHalfTwists_tubeBand hp.isVerticallyFibred ho hc
        hreg' (fun i s y => ?_) (fun i => by fun_prop) fun i s => by ring⟩
    · rw [hD.1, ← iUnion_congr hrange]
      ext y
      simp
    · rw [htube, htube]
      rfl

end Export.BracketWitness
