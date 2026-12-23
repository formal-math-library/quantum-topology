/-
The sphere cut along its equator.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Bordism.SphereMirror
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The two hemispheres

The bicollar `(τ, θ) ↦ (θ, -τ) / √(1 + τ²)` of the equator cuts the sphere into the lower
hemisphere and its mirror image, which glue back to the sphere.

## Main results

* `BordismB.exists_hemisphere`: the lower hemisphere as a bordism from a connected closed
  1-manifold to the empty one, with the gluing of its two copies.
-/

open scoped Manifold ContDiff Topology
open Set Module Function BordismB.HalfBall BordismB.SphereMirror

noncomputable section

namespace BordismB

open ClosedOrientedManifold (empty)

namespace EquatorBicollar

/-- The unit circle of the equatorial plane. -/
abbrev S1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem sq_add_sq (θ : S1) :
    (θ : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (θ : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 = 1 := by
  have h : ‖(θ : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- The coordinates of the bicollar of the equator. -/
def coordsMap (p : ℝ × S1) : ℝ × ℝ × ℝ :=
  ((p.2 : EuclideanSpace ℝ (Fin 2)) 0 / √(1 + p.1 ^ 2),
    (p.2 : EuclideanSpace ℝ (Fin 2)) 1 / √(1 + p.1 ^ 2), -p.1 / √(1 + p.1 ^ 2))

theorem sqrt_pos' (τ : ℝ) : 0 < √(1 + τ ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem normSq_coordsMap (p : ℝ × S1) : normSq (coordsMap p) = 1 := by
  have h := sq_add_sq p.2
  have h0 := (sqrt_pos' p.1).ne'
  have h2 : √(1 + p.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [normSq, coordsMap]
  field_simp
  linear_combination h - h2

/-- The bicollar of the equator. -/
def map (p : ℝ × S1) : (sphere 1).carrier := (exists_crd (normSq_coordsMap p)).choose

theorem crd_map (p : ℝ × S1) : crd (map p) = coordsMap p :=
  (exists_crd (normSq_coordsMap p)).choose_spec

/-- The height function of the bicollar. -/
def height (s : (sphere 1).carrier) : ℝ :=
  -(crd s).2.2 / max √(1 - (crd s).2.2 ^ 2) (1 / 2)

theorem height_map {p : ℝ × S1} (h : |p.1| < 1 / 2) : height (map p) = p.1 := by
  rw [height, crd_map]
  simp only [coordsMap]
  have h0 := sqrt_pos' p.1
  have h2 : √(1 + p.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 := Real.sq_sqrt (by positivity)
  have hs : √(1 - (-p.1 / √(1 + p.1 ^ 2)) ^ 2) = 1 / √(1 + p.1 ^ 2) := by
    rw [show 1 - (-p.1 / √(1 + p.1 ^ 2)) ^ 2 = (1 / √(1 + p.1 ^ 2)) ^ 2 by
      field_simp; linear_combination h2, Real.sqrt_sq (by positivity)]
  have hle : 1 / 2 ≤ 1 / √(1 + p.1 ^ 2) := by
    refine one_div_le_one_div_of_le h0 (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    nlinarith [abs_lt.1 h]
  rw [hs, max_eq_left hle]
  field_simp

theorem exists_map_eq {s : (sphere 1).carrier} (h : |height s| < 1 / 2) :
    ∃ θ : S1, map (height s, θ) = s := by
  have hn := normSq_crd s
  simp only [normSq] at hn
  obtain ⟨x, y, z⟩ : ℝ × ℝ × ℝ := crd s
  set x := (crd s).1
  set y := (crd s).2.1
  set z := (crd s).2.2
  have hr : 1 / 2 < √(1 - z ^ 2) := by
    by_contra hc
    rw [height, max_eq_right (not_lt.1 hc), abs_div, abs_neg, abs_of_pos (one_half_pos (α := ℝ)),
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)] at h
    have : z ^ 2 < (1 / 4) ^ 2 := by rw [← sq_abs z]; gcongr; linarith
    have : (1 / 2 : ℝ) < √(1 - z ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    linarith
  set r := √(1 - z ^ 2) with hrd
  have hr2 : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by
    by_contra hc
    rw [hrd, Real.sqrt_eq_zero_of_nonpos (not_le.1 hc).le] at hr
    norm_num at hr)
  have hr0 : 0 < r := lt_trans one_half_pos hr
  have hθ : (WithLp.toLp 2 ![x / r, y / r] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_eq_one]
    field_simp
    linarith
  refine ⟨⟨_, hθ⟩, injective_crd ?_⟩
  have hh : height s = -z / r := by rw [height, max_eq_left hr.le]
  have hsq : √(1 + (-z / r) ^ 2) = 1 / r := by
    rw [show 1 + (-z / r) ^ 2 = (1 / r) ^ 2 by field_simp; linarith,
      Real.sqrt_sq (by positivity)]
  rw [crd_map, hh]
  simp only [coordsMap, hsq, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [x, y, z] <;> field_simp

theorem flip_map (τ : ℝ) (θ : S1) : SphereMirror.flip (map (τ, θ)) = map (-τ, θ) :=
  injective_crd (by simp [crd_flip, crd_map, coordsMap, mirror, neg_div])

/-- The inverse of the bicollar off the poles. -/
def inv (s : (sphere 1).carrier) : ℝ × S1 :=
  (-(crd s).2.2 / √(1 - (crd s).2.2 ^ 2),
    Schoenflies.sphereRetraction 1 (WithLp.toLp 2 ![(crd s).1, (crd s).2.1]))

theorem injective_map : Injective map := by
  intro p q h
  have h' := congrArg crd h
  simp only [crd_map, coordsMap, Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have hp := sqrt_pos' p.1
  have hq := sqrt_pos' q.1
  have e : p.1 = q.1 := by
    have h4 := congrArg (fun t => t ^ 2) h3
    simp only [div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + p.1 ^ 2),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + q.1 ^ 2)] at h4
    have h5 : p.1 ^ 2 = q.1 ^ 2 := by
      field_simp at h4
      linarith
    rw [h5] at h3
    field_simp at h3
    linarith
  rw [e] at h1 h2
  refine Prod.ext e (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i
  · exact (div_left_inj' hq.ne').1 h1
  · exact (div_left_inj' hq.ne').1 h2

theorem inv_map (p : ℝ × S1) : inv (map p) = p := by
  have h0 := sqrt_pos' p.1
  have h2 : √(1 + p.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 := Real.sq_sqrt (by positivity)
  have hs : √(1 - (-p.1 / √(1 + p.1 ^ 2)) ^ 2) = 1 / √(1 + p.1 ^ 2) := by
    rw [show 1 - (-p.1 / √(1 + p.1 ^ 2)) ^ 2 = (1 / √(1 + p.1 ^ 2)) ^ 2 by
      field_simp; linear_combination h2, Real.sqrt_sq (by positivity)]
  have hv : (WithLp.toLp 2 ![(crd (map p)).1, (crd (map p)).2.1] : EuclideanSpace ℝ (Fin 2)) =
      (1 / √(1 + p.1 ^ 2)) • (p.2 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp [crd_map, coordsMap, div_eq_inv_mul]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [inv, crd_map, coordsMap, hs]
    field_simp
  · show (Schoenflies.sphereRetraction 1 _ : EuclideanSpace ℝ (Fin 2)) = _
    rw [hv, Schoenflies.coe_sphereRetraction (smul_ne_zero (by positivity)
      (fun e => by simpa [e] using norm_eq_of_mem_sphere p.2)), norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity), smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

theorem mem_range_map {s : (sphere 1).carrier} : s ∈ range map ↔ 0 < 1 - (crd s).2.2 ^ 2 := by
  constructor
  · rintro ⟨p, rfl⟩
    have h2 : √(1 + p.1 ^ 2) ^ 2 = 1 + p.1 ^ 2 := Real.sq_sqrt (by positivity)
    simp only [crd_map, coordsMap, div_pow, h2]
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith
  · intro h
    have hn := normSq_crd s
    simp only [normSq] at hn
    have hr : 0 < √(1 - (crd s).2.2 ^ 2) := Real.sqrt_pos.2 h
    set r := √(1 - (crd s).2.2 ^ 2) with hrd
    have hr2 : r ^ 2 = 1 - (crd s).2.2 ^ 2 := Real.sq_sqrt h.le
    have hθ : (WithLp.toLp 2 ![(crd s).1 / r, (crd s).2.1 / r] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sqrt_eq_one]
      field_simp
      linarith
    refine ⟨(-(crd s).2.2 / r, ⟨_, hθ⟩), injective_crd ?_⟩
    have hsq : √(1 + (-(crd s).2.2 / r) ^ 2) = 1 / r := by
      rw [show 1 + (-(crd s).2.2 / r) ^ 2 = (1 / r) ^ 2 by field_simp; linarith,
        Real.sqrt_sq (by positivity)]
    rw [crd_map]
    simp only [coordsMap, hsq, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp

theorem isLocalDiffeomorph_map :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞ map := fun p => by
  have hfact := Manifold.fact_finrank_euclideanSpace_succ 1
  have hc : Continuous fun s => (crd s).2.2 :=
    continuous_snd.comp (continuous_snd.comp isSmoothDomain_crd.contMDiff.continuous)
  have hU : IsOpen (range map) := by
    rw [show range map = {s | 0 < 1 - (crd s).2.2 ^ 2} from Set.ext fun s => mem_range_map]
    exact isOpen_lt continuous_const (continuous_const.sub (hc.pow 2))
  refine isSmoothDomain_crd.isLocalDiffeomorphAt (γ := inv) (S := univ) (U := range map)
    isOpen_univ hU (fun x _ => mem_range_self x) (mapsTo_univ _ _) (fun x _ => inv_map x)
    (by rintro _ ⟨q, rfl⟩; rw [inv_map]) ?_ ?_ (mem_univ p)
  · refine ContMDiff.contMDiffOn ?_
    have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × S1 => q.1 := contMDiff_fst
    have hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        fun q : ℝ × S1 => (q.2 : EuclideanSpace ℝ (Fin 2)) :=
      contMDiff_coe_sphere.comp contMDiff_snd
    have hF : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        ((q.2 0 / √(1 + q.1 ^ 2), q.2 1 / √(1 + q.1 ^ 2), -q.1 / √(1 + q.1 ^ 2)) : ℝ × ℝ × ℝ) := by
      have hs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => √(1 + q.1 ^ 2) :=
        (contDiff_const.add (contDiff_fst.pow 2)).sqrt fun q => by positivity
      have hne : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), √(1 + q.1 ^ 2) ≠ 0 :=
        fun q => (sqrt_pos' q.1).ne'
      exact (((contDiff_piLp_apply 2).comp contDiff_snd).div hs hne).prodMk
        ((((contDiff_piLp_apply 2).comp contDiff_snd).div hs hne).prodMk
          (contDiff_fst.neg.div hs hne))
    exact (hF.contMDiff.comp (hτ.prodMk_space hθ)).congr fun q => crd_map q
  · intro s hs
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h := mem_range_map.1 hs
    have hd := isSmoothDomain_crd.contMDiff s
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => -y.2.2 / √(1 - y.2.2 ^ 2)) (crd s) :=
      contDiff_snd.snd.neg.contDiffAt.div ((by fun_prop : ContDiffAt ℝ ∞
        (fun y : ℝ × ℝ × ℝ => 1 - y.2.2 ^ 2) (crd s)).sqrt h.ne') (Real.sqrt_pos.2 h).ne'
    have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ =>
        (WithLp.toLp 2 ![y.1, y.2.1] : EuclideanSpace ℝ (Fin 2)) :=
      contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
    have h0 : (WithLp.toLp 2 ![(crd s).1, (crd s).2.1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      intro e
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
      simp at e0 e1
      have hn := normSq_crd s
      simp only [normSq, e0, e1] at hn
      linarith
    exact (h1.contMDiffAt.comp s hd).prodMk
      ((Manifold.contMDiffAt_sphereRetraction h0).comp s (h2.contMDiff.contMDiffAt.comp s hd))

end EquatorBicollar

open EquatorBicollar in
/-- **The sphere cut along the equator.**  The lower hemisphere is a connected bordism `L` from
a connected closed 1-manifold to the empty one, included in the sphere by `j`; its mirror image
and itself glue to the sphere. -/
theorem exists_hemisphere :
    ∃ (N : ClosedOrientedManifold 1) (L : BordismB N (empty 1))
      (j : L.carrier → (sphere 1).carrier),
      ConnectedSpace N.carrier ∧ ConnectedSpace L.carrier ∧
      IsGluing L.reverse L (sphere 1) (SphereMirror.flip ∘ j) j ∧
      range j = {s | (crd s).2.2 ≤ 0} ∧
      ∀ w, w ∉ (𝓡∂ (1 + 1)).boundary L.carrier →
        (crd (j w)).2.2 < 0 ∧ IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ j w := by
  have hconn : ConnectedSpace S1 := Manifold.connectedSpace_sphere 1
  have := Manifold.fact_finrank_euclideanSpace_succ 1
  set oS := Manifold.sphereOrientation 1
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 1) S1,
      (Manifold.lineOrientation.prod o).Preserves (sphere 1).orientation map := by
    have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) map
        (0, Classical.arbitrary S1)) :=
      ((isLocalDiffeomorph_map _).mfderivToContinuousLinearEquiv (by simp)).bijective
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.lineOrientation.prod oS)
      (sphere 1).orientation hbij with h | h
    · exact ⟨oS, fun p => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun x _ => isLocalDiffeomorph_map x) (mem_univ _) (mem_univ p)⟩
    · refine ⟨-oS, fun p => ?_⟩
      rw [Manifold.Orientation.prod_neg]
      have h' := h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
        (fun x _ => isLocalDiffeomorph_map x) (mem_univ _) (mem_univ p)
      simpa [Manifold.Orientation.neg_neg] using Manifold.Orientation.preservesAt_neg_neg_iff.2 h'
  set N : ClosedOrientedManifold 1 := { carrier := S1, orientation := o }
  have hg : Continuous EquatorBicollar.height := by
    have hc : Continuous fun s => (crd s).2.2 :=
      continuous_snd.comp (continuous_snd.comp isSmoothDomain_crd.contMDiff.continuous)
    exact hc.neg.div ((continuous_const.sub (hc.pow 2)).sqrt.max continuous_const)
      fun s => (lt_max_of_lt_right one_half_pos).ne'
  have hsign : ∀ s, 0 ≤ EquatorBicollar.height s ↔ (crd s).2.2 ≤ 0 := fun s => by
    rw [EquatorBicollar.height, le_div_iff₀ (lt_max_of_lt_right one_half_pos), zero_mul, neg_nonneg]
  have hβo : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 / 2 →
      (halfLine.prod N.orientation).PreservesAt (sphere 1).orientation
        (fun q : EuclideanHalfSpace 1 × N.carrier => map (q.1.1 0, q.2)) p := fun p _ => by
    refine Manifold.Orientation.PreservesAt.comp (g := map)
      (f := Prod.map Manifold.halfLineCoord (id : S1 → S1)) (ho _) ?_ ?_ ?_
    · exact Manifold.Orientation.Preserves.prodMap Manifold.preservesAt_halfLineCoord
        (Manifold.Orientation.Preserves.id o)
        (Manifold.contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp)) mdifferentiable_id p
    · exact (isLocalDiffeomorph_map _).mdifferentiableAt (by simp)
    · exact (Manifold.contMDiff_halfLineCoord.prodMap (contMDiff_id (n := ∞))).mdifferentiable
        (by simp) p
  obtain ⟨L, j, hjs, hjinj, hjrange, hjl, ⟨ε, hε, hjc⟩, -, hglue⟩ :=
    exists_isGluing_of_bicollar (L := N) (sphere 1) map EquatorBicollar.height
      (δ := 1 / 2) one_half_pos hg (fun p _ => isLocalDiffeomorph_map p) injective_map.injOn
      hβo (fun p hp => height_map hp)
      (fun x hx => by
        obtain ⟨θ, hθ⟩ := exists_map_eq hx
        exact ⟨(EquatorBicollar.height x, θ), hx, hθ⟩)
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  rw [show {x | 0 ≤ EquatorBicollar.height x} = {s | (crd s).2.2 ≤ 0} from Set.ext hsign] at hjrange
  have hin0 : ∀ θ, j (L.inCollar (Manifold.halfLineMk 0, θ)) = map (0, θ) := fun θ => by
    have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
    rw [hjc _ (by rw [h0]; exact hε), h0]
  have hz : ∀ w, (crd (j w)).2.2 = 0 → w ∈ L.inCollar '' {p | p.1.1 0 = 0} := fun w hw => by
    have h0 : EquatorBicollar.height (j w) = 0 := by simp [EquatorBicollar.height, hw]
    obtain ⟨θ, hθ⟩ := exists_map_eq (s := j w) (by rw [h0]; norm_num)
    rw [h0, ← hin0] at hθ
    exact ⟨(Manifold.halfLineMk 0, θ), by simp [Manifold.halfLineMk], hjinj hθ⟩
  have hgl : IsGluing L.reverse L (sphere 1) (SphereMirror.flip ∘ j) j := by
    refine hglue L.reverse _ (SphereMirror.flip.continuous.comp hjs.continuous)
      (SphereMirror.flip.injective.comp hjinj) ?_ (fun w hw => ?_) ⟨ε, hε, fun p hp => ?_⟩
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    · ext s
      have key : EquatorBicollar.height s ≤ 0 ↔ 0 ≤ (crd s).2.2 := by
        rw [EquatorBicollar.height, div_le_iff₀ (lt_max_of_lt_right one_half_pos), zero_mul,
          neg_nonpos]
      show s ∈ range _ ↔ EquatorBicollar.height s ≤ 0
      rw [key]
      constructor
      · rintro ⟨w, rfl⟩
        have h : j w ∈ range j := mem_range_self w
        rw [hjrange] at h
        show 0 ≤ (crd (SphereMirror.flip (j w))).2.2
        rw [crd_flip]
        exact neg_nonneg.2 h
      · intro hs
        have h : SphereMirror.flip s ∈ range j := by
          rw [hjrange]; simpa [crd_flip, mirror] using hs
        obtain ⟨w, hw⟩ := h
        exact ⟨w, by simp [hw, SphereMirror.flip_flip]⟩
    · obtain ⟨hld, hor⟩ := hjl w hw
      refine ⟨IsLocalDiffeomorphAt.comp _ _ hld (SphereMirror.flip.isLocalDiffeomorph _), ?_⟩
      have : IsManifold (𝓡∂ (1 + 1)) 1 L.carrier := IsManifold.of_le (n := ∞) (by simp)
      have : IsManifold (𝓡∂ (1 + 1)) 1 (sphere 1).carrier := IsManifold.of_le (n := ∞) (by simp)
      have h1 := Manifold.Orientation.preservesAt_neg_neg_iff.2 hor
      have h2 : (-(sphere 1).orientation).PreservesAt (sphere 1).orientation SphereMirror.flip
          (j w) := by
        simpa [Manifold.Orientation.neg_neg] using
          Manifold.Orientation.preservesAt_neg_neg_iff.2 (reverses_flip (j w))
      exact Manifold.Orientation.PreservesAt.comp h2 h1
        (SphereMirror.flip.mdifferentiable (by simp) _) (hld.mdifferentiableAt (by simp))
    · show SphereMirror.flip (j (L.inCollar p)) = _
      rw [hjc p hp, flip_map]
  have hNc : ConnectedSpace N.carrier := hconn
  refine ⟨N, L, j, hNc, ?_, hgl, hjrange, fun w hw => ?_⟩
  · let D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
    have hD : Convex ℝ D := by
      intro a ha b hb t u ht hu htu
      simp only [D, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at *
      obtain rfl : u = 1 - t := by linarith
      nlinarith [mul_nonneg (mul_nonneg ht hu) (sq_nonneg (a.1 - b.1)),
        mul_nonneg (mul_nonneg ht hu) (sq_nonneg (a.2 - b.2)),
        mul_nonneg ht (sub_nonneg.2 ha), mul_nonneg hu (sub_nonneg.2 hb)]
    have himg : (crd ∘ j) '' univ = (fun p : ℝ × ℝ => (p.1, p.2, -√(1 - p.1 ^ 2 - p.2 ^ 2))) ''
        D := by
      ext y
      simp only [image_univ, mem_range, comp_apply]
      constructor
      · rintro ⟨w, rfl⟩
        have h : j w ∈ range j := mem_range_self w
        rw [hjrange] at h
        have hn := normSq_crd (j w)
        simp only [normSq] at hn
        refine ⟨((crd (j w)).1, (crd (j w)).2.1), ?_, ?_⟩
        · simp only [D, mem_ofPred_eq]; nlinarith
        · refine Prod.ext rfl (Prod.ext rfl ?_)
          simp only
          rw [show 1 - (crd (j w)).1 ^ 2 - (crd (j w)).2.1 ^ 2 = (-(crd (j w)).2.2) ^ 2 by linarith,
            Real.sqrt_sq (neg_nonneg.2 h), neg_neg]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨s, hs⟩ := exists_crd (y := (p.1, p.2, -√(1 - p.1 ^ 2 - p.2 ^ 2))) (by
          simp only [normSq, neg_sq]
          rw [Real.sq_sqrt (by linarith [show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp])]
          ring)
        have h : s ∈ range j := by
          rw [hjrange, mem_ofPred_eq, hs]
          exact neg_nonpos.2 (Real.sqrt_nonneg _)
        obtain ⟨w, rfl⟩ := h
        exact ⟨w, hs⟩
    have hemb : Topology.IsInducing (crd ∘ j) :=
      ((isSmoothDomain_crd.contMDiff.continuous.comp hjs.continuous).isClosedEmbedding
        (injective_crd.comp hjinj)).isInducing
    refine { toPreconnectedSpace := ⟨?_⟩, toNonempty :=
      ⟨L.inCollar (Manifold.halfLineMk 0, Classical.arbitrary _)⟩ }
    rw [← hemb.isPreconnected_image, himg]
    exact hD.isPreconnected.image _ (by fun_prop)
  · rw [L.boundary_eq] at hw
    have h1 : w ∉ L.inCollar '' {p | p.1.1 0 = 0} := fun h => hw (Or.inl h)
    have h : j w ∈ range j := mem_range_self w
    rw [hjrange] at h
    exact ⟨h.lt_of_ne fun e => h1 (hz w e), (hjl w h1).1⟩

end BordismB
