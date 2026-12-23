import Canon.AlgebraicTopology.InstantonFloer.Singular.SurfaceData
import Canon.Lemmas.InstantonFloer.PlaneModel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for local coordinates along a surface and singular bundle data
-/

open Bundle MulOpposite Manifold Set
open scoped ContDiff

noncomputable section

namespace InstantonFloer.PlaneSurface

open Manifold.PlaneTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-! ### Coordinates -/

/-- The point `(1, 2, 3, 4) ∈ ℝ⁴`. -/
def v1234 : ℝ⁴ := WithLp.toLp 2 ![1, 2, 3, 4]

/-- The tangential coordinates of `(1, 2, 3, 4)` are `(1, 2)`. -/
theorem tangentCoord_v1234 : tangentCoord v1234 = (1, 2) := by
  simp [tangentCoord, v1234]

/-- The normal coordinate of `(1, 2, 3, 4)` is `3 + 4i`. -/
theorem normalCoord_v1234 : normalCoord v1234 = ⟨3, 4⟩ := by
  simp [normalCoord, v1234]

/-- A point of `ℝ⁴` is determined by its tangential and normal coordinates. -/
theorem eq_of_tangentCoord_eq_of_normalCoord_eq {q q' : ℝ⁴} (ht : tangentCoord q = tangentCoord q')
    (hn : normalCoord q = normalCoord q') : q = q' := by
  simp only [tangentCoord, Prod.mk.injEq] at ht
  simp only [normalCoord, Complex.mk.injEq] at hn
  ext i
  fin_cases i
  exacts [ht.1, ht.2, hn.1, hn.2]

theorem continuous_normalCoord : Continuous normalCoord :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun q : ℝ⁴ => (q 2, q 3))).congr fun q =>
      Complex.ext (by simp [normalCoord]) (by simp [normalCoord])

theorem continuous_tangentCoord : Continuous tangentCoord :=
  show Continuous fun q : ℝ⁴ => (q 0, q 1) by fun_prop

/-! ### Positive charts -/

theorem stdBasis_apply (i : Fin 4) : stdBasis i = EuclideanSpace.single i 1 := by
  simp only [stdBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- Translations of `ℝ⁴` are positive charts for the standard orientation. -/
theorem isPositiveChart_add_const (x : ℝ⁴) : orientation.IsPositiveChart (· + x) := by
  intro q
  refine ⟨stdBasis, fun i => ?_, rfl⟩
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  exact stdBasis_apply i

/-- Translations of `ℝ⁴` are not positive charts for the opposite orientation. -/
theorem not_isPositiveChart_neg (x : ℝ⁴) : ¬ orientation.neg.IsPositiveChart (· + x) := by
  intro h
  obtain ⟨b, hb, ho⟩ := h 0
  have hb' : b = stdBasis := Module.Basis.eq_of_apply_eq fun i => by
    rw [hb i, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
    exact (stdBasis_apply i).symm
  subst hb'
  change stdBasis.orientation = -stdBasis.orientation at ho
  exact Module.Ray.ne_neg_self _ ho

/-- A constant map is not a positive chart: its derivative is not invertible. -/
theorem not_isPositiveChart_const : ¬ orientation.IsPositiveChart fun _ : ℝ⁴ => (0 : ℝ⁴) := by
  intro h
  obtain ⟨b, hb, -⟩ := h 0
  have h0 := hb 0
  simp only [mfderiv_const] at h0
  exact b.ne_zero 0 h0

/-- The reflection `q₃ ↦ -q₃` of `ℝ⁴`, as a continuous linear map. -/
def reflectLast : ℝ⁴ →L[ℝ] ℝ⁴ :=
  ContinuousLinearMap.id ℝ ℝ⁴ -
    (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).smulRight (EuclideanSpace.single 3 1)

/-- The reflection `q₃ ↦ -q₃` negates the last standard basis vector and fixes the others. -/
theorem reflectLast_stdBasis (i : Fin 4) :
    reflectLast (stdBasis i) =
      ((Function.update (1 : Fin 4 → ℝˣ) 3 (-1) i : ℝˣ) : ℝ) • stdBasis i := by
  rw [stdBasis_apply]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [reflectLast]
  norm_num

/-- The standard basis with the last vector negated, vector by vector. -/
theorem unitsSMul_stdBasis_apply (i : Fin 4) :
    stdBasis.unitsSMul (Function.update 1 3 (-1)) i =
      ((Function.update (1 : Fin 4 → ℝˣ) 3 (-1) i : ℝˣ) : ℝ) • stdBasis i := by
  rw [Module.Basis.unitsSMul_apply, Units.smul_def]

/-- The reflection `q₃ ↦ -q₃` is not a positive chart for the standard orientation. -/
theorem not_isPositiveChart_reflectLast : ¬ orientation.IsPositiveChart reflectLast := by
  intro h
  obtain ⟨b, hb, ho⟩ := h 0
  have hb' : b = stdBasis.unitsSMul (Function.update 1 3 (-1)) :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ← stdBasis_apply]
      exact (reflectLast_stdBasis i).trans (unitsSMul_stdBasis_apply i).symm
  subst hb'
  have h1 : stdBasis.orientation =
      (stdBasis.unitsSMul (Function.update 1 (3 : Fin 4) (-1))).orientation := ho.symm
  rw [Module.Basis.orientation_neg_single] at h1
  exact Module.Ray.ne_neg_self _ h1

/-- The derivative of `q ↦ (q₃ + 1) q` at `q` is `v ↦ (q₃ + 1) v + v₃ q`. -/
theorem hasFDerivAt_scaleLast (q : ℝ⁴) :
    HasFDerivAt (fun p : ℝ⁴ => (p 3 + 1) • p)
      ((q 3 + 1) • ContinuousLinearMap.id ℝ ℝ⁴ +
        (EuclideanSpace.proj (3 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).smulRight q) q :=
  (((EuclideanSpace.proj (3 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).hasFDerivAt).add_const 1).smul
    (hasFDerivAt_id q)

/-- At the centre `0` the derivative of `q ↦ (q₃ + 1) q` is the identity: there the images of the
standard vectors are the standard basis, which is positive. -/
theorem fderiv_scaleLast_zero :
    fderiv ℝ (fun p : ℝ⁴ => (p 3 + 1) • p) 0 = ContinuousLinearMap.id ℝ ℝ⁴ := by
  rw [(hasFDerivAt_scaleLast 0).fderiv]
  ext v : 1
  simp

/-- Positivity is asked at every point, not only at the centre or at some point. The map
`q ↦ (q₃ + 1) q` of `ℝ⁴` has the identity as derivative at `0`, but its derivative at `-e₃ / 2`
kills `e₃`; so it is not a positive chart. -/
theorem not_isPositiveChart_scaleLast :
    ¬ orientation.IsPositiveChart fun q : ℝ⁴ => (q 3 + 1) • q := by
  intro h
  obtain ⟨b, hb, -⟩ := h ((-(1 / 2 : ℝ)) • EuclideanSpace.single 3 1)
  have h3 := hb 3
  rw [mfderiv_eq_fderiv, (hasFDerivAt_scaleLast _).fderiv] at h3
  have h0 : ((((-(1 / 2 : ℝ)) • EuclideanSpace.single 3 1 : ℝ⁴) 3 + 1) •
        ContinuousLinearMap.id ℝ ℝ⁴ +
      (EuclideanSpace.proj (3 : Fin 4) : ℝ⁴ →L[ℝ] ℝ).smulRight
        ((-(1 / 2 : ℝ)) • EuclideanSpace.single 3 1 : ℝ⁴) : ℝ⁴ →L[ℝ] ℝ⁴)
      (EuclideanSpace.single 3 1) = 0 := by
    ext j
    fin_cases j <;> norm_num
  exact b.ne_zero 3 (h3.trans h0)

/-- A map is not a positive chart both for an orientation and for the opposite one, in any
dimension and on any manifold. -/
theorem not_isPositiveChart_neg_of_isPositiveChart {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) 1 X]
    (o : TangentOrientation (𝓡 n) X n) (φ : EuclideanSpace ℝ (Fin n) → X)
    (h : o.IsPositiveChart φ) : ¬ o.neg.IsPositiveChart φ := by
  intro h'
  obtain ⟨b, hb, ho⟩ := h 0
  obtain ⟨b', hb', ho'⟩ := h' 0
  have hbb : b' = b := Module.Basis.eq_of_apply_eq fun i => (hb' i).trans (hb i).symm
  subst hbb
  change b'.orientation = -o.toFun (φ 0) at ho'
  rw [ho] at ho'
  exact Module.Ray.ne_neg_self _ ho'

/-- The standard basis of the line `ℝ¹`. -/
abbrev stdBasisLine : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis

/-- The constant (standard) orientation of the line `ℝ¹`. -/
def stdOrientationLine :
    TangentOrientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)) 1 where
  toFun _ := stdBasisLine.orientation
  exists_frame _ := by
    refine ⟨Set.univ, Filter.univ_mem,
      fun i x => (tangentBundleModelSpaceHomeomorph (𝓡 1)).symm (x, stdBasisLine i), fun i =>
        ((tangentBundleModelSpaceHomeomorph (𝓡 1)).symm.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn, true, fun x _ => ?_⟩
    refine ⟨stdBasisLine, fun i => ?_, iff_of_true rfl rfl⟩
    simp only [tangentBundleModelSpaceHomeomorph_coe_symm]
    exact ⟨rfl, rfl⟩

/-- The standard basis of the line, vector by vector. -/
theorem stdBasisLine_apply (i : Fin 1) : stdBasisLine i = EuclideanSpace.single i 1 := by
  simp only [stdBasisLine, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- In dimension four the central symmetry `q ↦ -q` is a positive chart for the standard
orientation: it reverses the four vectors of a frame, an even number. -/
theorem isPositiveChart_neg_four : orientation.IsPositiveChart fun q : ℝ⁴ => -q := by
  intro q
  refine ⟨stdBasis.unitsSMul fun _ => -1, fun i => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
    change (stdBasis.unitsSMul fun _ => -1) i = -(EuclideanSpace.single i 1 : ℝ⁴)
    rw [Module.Basis.unitsSMul_apply, stdBasis_apply, Units.smul_def, Units.val_neg,
      Units.val_one, neg_one_smul]
  · change (stdBasis.unitsSMul fun _ => -1).orientation = stdBasis.orientation
    rw [Module.Basis.orientation_unitsSMul, Fin.prod_univ_four]
    simp

/-- On the line the identity is a positive chart for the standard orientation. -/
theorem isPositiveChart_id_line : stdOrientationLine.IsPositiveChart id := by
  intro q
  refine ⟨stdBasisLine, fun i => ?_, rfl⟩
  rw [mfderiv_eq_fderiv, fderiv_id]
  exact stdBasisLine_apply i

/-- On the line the symmetry `x ↦ -x` is not a positive chart for the standard orientation: in odd
dimension the central symmetry reverses the orientation. -/
theorem not_isPositiveChart_neg_line :
    ¬ stdOrientationLine.IsPositiveChart fun x : EuclideanSpace ℝ (Fin 1) => -x := by
  intro h
  obtain ⟨b, hb, ho⟩ := h 0
  have hb' : b = stdBasisLine.unitsSMul (Function.update 1 0 (-1)) :=
    Module.Basis.eq_of_apply_eq fun i => by
      rw [hb i, mfderiv_eq_fderiv, fderiv_fun_neg, fderiv_fun_id]
      change -(EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 1)) =
        (stdBasisLine.unitsSMul (Function.update 1 0 (-1))) i
      rw [Module.Basis.unitsSMul_apply, stdBasisLine_apply, Units.smul_def,
        Subsingleton.elim i 0, Function.update_self, Units.val_neg, Units.val_one, neg_one_smul]
  subst hb'
  have h1 : stdBasisLine.orientation =
      (stdBasisLine.unitsSMul (Function.update 1 (0 : Fin 1) (-1))).orientation := ho.symm
  rw [Module.Basis.orientation_neg_single] at h1
  exact Module.Ray.ne_neg_self _ h1

/-! ### Singular bundle data -/

/-- The standard tubular neighbourhood of the plane identifies the normal spaces with the normal
directions. -/
theorem isNormalTube_tube : IsNormalTube incl tube :=
  ⟨isSmoothImmersion_incl, isTubularNeighborhood_tube, exists_hasMFDerivAt_tube⟩

/-- The tubular neighbourhood of the plane that doubles the normal vectors does not. -/
theorem not_isNormalTube_stretch : ¬ IsNormalTube incl (stretch ∘ tube) := by
  intro h
  have key (w u : ℝ⁴) (hu : normalL u = 0) (h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4)
      (fun r : ℝ => stretch (inclL 0 + normalL (r • w))) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (w + u))) : normalL w = 0 := by
    have h2 : (fun r : ℝ => stretch (inclL 0 + normalL (r • w))) =
        fun r => 0 + r • (2 : ℝ) • normalL w := funext fun r => by
      rw [stretch_apply, map_zero, zero_add, normalL_normalL, map_smul, zero_add, ← two_smul ℝ,
        smul_comm]
    have h3 := hasMFDerivAt_line 0 ((2 : ℝ) • normalL w)
    rw [← h2] at h3
    have h4 : (1 : ℝ) • (w + u) = (1 : ℝ) • (2 : ℝ) • normalL w :=
      congrArg (fun L : ℝ →L[ℝ] ℝ⁴ => L 1) (hasMFDerivAt_unique h1 h3)
    have h5 := congrArg normalL h4
    rw [one_smul, one_smul, map_add, hu, map_smul, normalL_normalL, two_smul, add_zero] at h5
    exact left_eq_add.1 h5
  obtain ⟨u, hu, h1⟩ := h.2.2 0 (EuclideanSpace.single 2 1 : ℝ⁴)
  have h2 := key _ u (mem_tangentSub.1 hu) h1
  simpa [normalL] using congrArg (fun q : ℝ⁴ => q 2) h2

/-- Singular bundle data on `ℝ⁴` along the plane. -/
def data : SurfaceBundleData orientation isNormalTube_tube where
  E := ℝ² × Bool
  cover := Prod.fst
  isDoubleCover := isDoubleCover_fst
  bundle := bundle
  plane := Bundle.Trivial (ℝ² × Bool) ℝ²
  orient _ := Equiv.refl _
  rho {x} _ _ _ := rho.comp (normalCoordAt x)
  norm_rho {x} e e' h v w := (norm_rho _ _).trans (by rw [norm_normalCoordAt])
  rho_rho {x} e e' h v w hv := rho_rho ((norm_normalCoordAt v).trans hv) w
  reverses_rho {x} e e' h v θ c c' hc hθ := by
    subst hθ
    exact orientation_eq_neg hc
  orientation_rho {x} e e' h w b n a c ha ha' hc := by
    have hb : ∀ j, mfderiv (𝓡 2) (𝓡 4) incl x (b j) = inclL (b j) := fun j =>
      congrArg (fun L : ℝ² →L[ℝ] ℝ⁴ => L (b j)) (mfderiv_incl x)
    have hc' : ∀ j, c j = rho (normal (a (Fin.natAdd 2 j))) w := fun j =>
      (hc j).trans (congrArg (fun q => rho (normal q) w) (ha' j).symm)
    exact orientation_eq_iff ((ha 0).trans (hb 0)) ((ha 1).trans (hb 1)) (hc' 0) (hc' 1)
  continuous_rho T _ e w h hne v he hw hv := by
    have hv' : Continuous fun s => ((v s).1 : ℝ⁴) := contMDiff_vec.continuous.comp hv
    have hw' := (Bundle.Trivial.homeomorphProd (ℝ² × Bool) ℝ²).continuous.comp hw
    exact (Bundle.Trivial.homeomorphProd (ℝ² × Bool) ℝ²).symm.continuous.comp
      (he.prodMk (continuous_rho.comp ((continuous_normal.comp hv').prodMk hw'.snd)))
  embed {x} e v _ r _ :=
    (rotate (r.fr⁻¹ * twist e.1.2 (normal v.1))).comp xiPerp
  embed_smul {x} e v hv r hr k w := by
    have h : r.fr⁻¹ * twist e.1.2 (normal v.1) =
        k * ((r.fr * k)⁻¹ * twist e.1.2 (normal v.1)) := by group
    change (rotate (r.fr⁻¹ * twist e.1.2 (normal v.1)) (xiPerp w)).ofLp =
      (rotate k (rotate ((r.fr * k)⁻¹ * twist e.1.2 (normal v.1)) (xiPerp w))).ofLp
    rw [h, rotate_mul]
  embed_rho {x} e e' h v hv r hr hr' w hv0 := by
    have hz : normal v.1 ≠ 0 := fun h0 => hv0 (norm_eq_zero.1
      ((norm_normalCoordAt v).symm.trans ((congrArg norm h0).trans norm_zero)))
    have hs : e'.1.2 = !e.1.2 := by
      refine Bool.eq_not_iff.2 fun h' => h (Subtype.ext (Prod.ext ?_ h'.symm))
      exact (e.2 : e.1.1 = x).trans (e'.2 : e'.1.1 = x).symm
    have hρ : normalCoordAt x (‖v‖⁻¹ • v) = ‖normal v.1‖⁻¹ • normal v.1 := by
      rw [map_smul, ← norm_normalCoordAt]
      rfl
    refine (congrArg (fun c => rotate (r.fr⁻¹ * twist e.1.2 (normal v.1)) (xiPerp (rho c w)))
      hρ).trans ((rotate_twist_rho _ _ hz w).trans ?_)
    exact congrArg (fun b => rotate (r.fr⁻¹ * twist b (normal v.1)) (xiPerp w)) hs.symm
  continuous_embed T _ w v hv r hr hw hr' := by
    have hw' := (Bundle.Trivial.homeomorphProd (ℝ² × Bool) ℝ²).continuous.comp hw
    exact continuous_rotate_frame (x := fun s => (w s).proj.1) (u := fun s => (w s).2)
      (b := fun s => (w s).proj.2) (v := fun s => (v s).1) (r := r)
      (fun s => mem_normalSpace.1 (v s).2) hr hw'.fst.snd hw'.snd hr'

theorem nonempty_surfaceBundleData (ht : IsNormalTube incl tube) :
    Nonempty (SurfaceBundleData orientation ht) :=
  ⟨data⟩

/-- There are two points of the double cover above each point of the surface. -/
theorem natCard_cover (ht : IsNormalTube incl tube) (D : SurfaceBundleData orientation ht)
    (x : ℝ²) : Nat.card (D.cover ⁻¹' {x}) = 2 :=
  letI := D.topE
  D.isDoubleCover.2 x

end InstantonFloer.PlaneSurface
