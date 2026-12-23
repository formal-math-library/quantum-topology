/-
Framed manifolds with boundary and a specified collar, doubled.
-/
import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.CollaredStructure
import Canon.Lemmas.CobordismProgram.LongManifold.Projection

/-!
# Doubles of framed manifolds with boundary

A framed family of manifolds with boundary and a specified collar is glued to its mirror image along
the boundary.

## Main definition and results

* `HigherBord.CollaredFamily.double`: the double.
* `HigherBord.CollaredFamily.hasEquationAt_double`: it is a family of manifolds without boundary.
* `HigherBord.CollaredFamily.exists_isBundleMap_double`: the framing continues to the double.
-/

open Bundle Set Function CobordismProgram
open scoped ContDiff Topology

noncomputable section

namespace HigherBord

variable {r n d l : ℕ}

/-- The reflection of `ℝ^(r+1)` in the hyperplane where the first coordinate vanishes. -/
def mirror (r : ℕ) : (Fin (r + 1) → ℝ) →L[ℝ] Fin (r + 1) → ℝ :=
  .id ℝ _ - (2 : ℝ) • (ContinuousLinearMap.proj 0).smulRight (Pi.single 0 1)

/-- The reflection changes the sign of the first coordinate. -/
theorem mirror_apply (v : Fin (r + 1) → ℝ) : mirror r v = update v 0 (-v 0) := by
  rw [update_eq_add_smul]
  simp only [mirror, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.id_apply]
  module

/-- The reflection is its own inverse. -/
theorem mirror_mirror (v : Fin (r + 1) → ℝ) : mirror r (mirror r v) = v := by
  simp [mirror_apply]

/-- Equations of a set give equations of its mirror image, and the vertical tangent spaces are
mirrored. -/
theorem HasEquationAt.mirror {J : Set (Fin d)} {M M' : Set (Total (r + 1) d l)}
    {x : Total (r + 1) d l} (h : HasEquationAt n J M (mirror r x.1, x.2))
    (hM : ∀ y, y ∈ M' ↔ (HigherBord.mirror r y.1, y.2) ∈ M) :
    HasEquationAt n J M' x ∧ (x ∈ M' → verticalSpace M' x =
      (verticalSpace M (HigherBord.mirror r x.1, x.2)).comap
        (LinearMap.prodMap (HigherBord.mirror r).toLinearMap LinearMap.id)) := by
  obtain ⟨c, F, hc, hF, h1, h2⟩ := h
  let L : Ambient (r + 1) d l →L[ℝ] Ambient (r + 1) d l :=
    (HigherBord.mirror r).prodMap (.id ℝ _)
  have hL (e : Ambient (r + 1) d l) : L (L e) = e := Prod.ext (mirror_mirror e.1) rfl
  have hM' : Total.toAmbient '' M' = L ⁻¹' (Total.toAmbient '' M) := by
    ext e
    refine ⟨fun ⟨y, hy, hye⟩ => ⟨_, (hM y).1 hy, hye ▸ rfl⟩, fun ⟨y, hy, hye⟩ => ?_⟩
    refine ⟨(HigherBord.mirror r y.1, y.2), (hM _).2 ?_, ?_⟩
    · rwa [mirror_mirror]
    · exact (congrArg L hye).trans (hL e)
  have hs (y : Fin c → ℝ) : ∃ e, fderiv ℝ F (L x.toAmbient) (L e) = y :=
    (hF.2.1 y).imp' L fun e he => (congrArg _ (hL e)).trans he
  have hd (e) : fderiv ℝ (F ∘ L) x.toAmbient e = fderiv ℝ F (L x.toAmbient) (L e) := by
    rw [fderiv_comp_linear hF.1]
    rfl
  refine ⟨⟨c, F ∘ L, hc, hM' ▸ hF.comp_linear L hs, fun e he => h1 (L e) ((hd e).symm.trans he),
    fun t v hv => ?_⟩, fun hx => ?_⟩
  · obtain ⟨e, he, hev, het⟩ := h2 t v hv
    exact ⟨L e, (hd _).trans ((congrArg _ (hL e)).trans he), hev, het⟩
  · rw [verticalSpace, hM', tangentSpace_preimage_linear L
      (show L x.toAmbient ∈ Total.toAmbient '' M from ⟨_, (hM x).1 hx, rfl⟩) hF hs]
    rfl

/-- The linear map that multiplies the first coordinate direction of `ℝ^(r+1)` by `a` and all other
directions by `b`. -/
def scaleFirst (a b : ℝ) :
    (Fin (r + 1) → ℝ) × (Fin d → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  b • .id + (a - b) • (LinearMap.proj 0 ∘ₗ .fst ℝ _ _).smulRight (Pi.single 0 1, 0)

/-- The map adds a multiple of the first basis vector to a multiple of the vector. -/
theorem scaleFirst_apply (a b : ℝ) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    scaleFirst a b v = b • v + ((a - b) * v.1 0) • (Pi.single 0 1, 0) := by
  simp [scaleFirst, mul_smul]

/-- The first coordinate of a vector is multiplied by `a`. -/
theorem scaleFirst_fst_zero (a b : ℝ) (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    (scaleFirst a b v).1 0 = a * v.1 0 := by
  rw [scaleFirst_apply]
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same]
  ring

/-- The vector with the last coordinate of `w` and the other coordinates of `v`. -/
def changeLast (v w : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  v + (w (Fin.last n) - v (Fin.last n)) • EuclideanSpace.single (Fin.last n) 1

/-- Let `T` be a frame of a vector space whose last vector points to the side of the positive first
coordinates while the others have first coordinate zero, or let `a` be `1` or `-1`. Stretch vectors
in the first direction by `a` for all coordinates of `T` but the last, and in the other directions
by `a` for the last one. This gives a frame. -/
theorem exists_linearEquiv_of_scaleFirst {V W : Submodule ℝ ((Fin (r + 1) → ℝ) × (Fin d → ℝ))}
    (T : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ}
    (ha : (∀ w, SignType.sign (T w (Fin.last n)) = SignType.sign (w.1.1 0)) ∨ a * a = 1)
    (hV : ∀ v ∈ V, scaleFirst a 1 v ∈ W ∧ scaleFirst 1 a v ∈ W) (hr : Module.finrank ℝ V = n + 1) :
    ∃ L : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)), ∀ v : V,
      L v = changeLast (T ⟨_, (hV v v.2).1⟩) (T ⟨_, (hV v v.2).2⟩) := by
  let A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    T.toLinearMap ∘ₗ (scaleFirst a 1).restrict fun v hv => (hV v hv).1
  let B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    T.toLinearMap ∘ₗ (scaleFirst 1 a).restrict fun v hv => (hV v hv).2
  let L := A + ((EuclideanSpace.proj (Fin.last n)).toLinearMap ∘ₗ (B - A)).smulRight
    (EuclideanSpace.single (Fin.last n) 1)
  have hL : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    have h1 (i : Fin (n + 1)) : changeLast (A v) (B v) i = 0 := congrFun (congrArg WithLp.ofLp hv) i
    have h2 : B v (Fin.last n) = 0 := by simpa [changeLast] using h1 (Fin.last n)
    have h3 (h : A v (Fin.last n) = 0) : scaleFirst a 1 v.1 = 0 := by
      have h4 : A v = 0 := PiLp.ext fun i => by
        rcases eq_or_ne i (Fin.last n) with rfl | hi
        · exact h
        · simpa [changeLast, hi] using h1 i
      exact congrArg Subtype.val (T.map_eq_zero_iff.1 h4)
    have h4 (h : scaleFirst a 1 v.1 = 0) (h0 : v.1.1 0 = 0) : v.1 = 0 := by
      simpa [scaleFirst_apply, h0] using h
    rcases ha with ha | ha
    · have h5 := (ha ⟨_, (hV v v.2).2⟩).symm.trans (congrArg _ h2)
      rw [scaleFirst_fst_zero, one_mul, sign_zero, sign_eq_zero_iff] at h5
      have h6 := ha ⟨_, (hV v v.2).1⟩
      rw [scaleFirst_fst_zero, h5, mul_zero, sign_zero, sign_eq_zero_iff] at h6
      exact h4 (h3 h6) h5
    · have h0 : a ≠ 0 := left_ne_zero_of_mul_eq_one ha
      have h5 : B v = a • A v := by
        refine (congrArg T (Subtype.ext ?_)).trans (map_smul T _ _)
        change scaleFirst 1 a v.1 = a • scaleFirst a 1 v.1
        rw [scaleFirst_apply, scaleFirst_apply]
        match_scalars
        · simp
        · linear_combination (-v.1.1 0) * ha
      rw [h5] at h2
      have h6 := h3 ((mul_eq_zero.1 h2).resolve_left h0)
      refine h4 h6 ((mul_eq_zero.1 ?_).resolve_left h0)
      rw [← scaleFirst_fst_zero a 1 v.1, h6]
      rfl
  exact ⟨.ofInjectiveOfFinrankEq L hL (hr.trans finrank_euclideanSpace_fin.symm), fun _ => rfl⟩

/-- The map `ρ` **folds** the line onto the half-line of positive numbers. An interval between `-ε`
and `0` is sent to zero, and there `κ` changes from the orientation `-1` to `1`. -/
structure IsFold (ε : ℝ) (ρ κ : ℝ → ℝ) : Prop where
  continuous_fst : Continuous ρ
  continuous_snd : Continuous κ
  eq_self : ∀ t, 0 ≤ t → ρ t = t ∧ κ t = 1
  eq_neg : ∀ t ≤ -ε, ρ t = -t ∧ κ t = -1
  nonneg : ∀ t, 0 ≤ ρ t
  le_abs : ∀ t, ρ t ≤ |t|
  eq_zero_or : ∀ t, ρ t = 0 ∨ κ t * κ t = 1

/-- The line can be folded. -/
theorem exists_isFold {ε : ℝ} (hε : 0 < ε) : ∃ ρ κ, IsFold ε ρ κ := by
  have h1 {t : ℝ} (ht : 0 ≤ t) : max (-1) (min 1 (1 + 4 / ε * t)) = 1 := by
    have h : 0 ≤ 4 / ε * t := by positivity
    simp [h]
  have h2 {t : ℝ} (ht : t ≤ -(ε / 2)) : max (-1) (min 1 (1 + 4 / ε * t)) = -1 := by
    have h : 4 / ε * t ≤ -2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε]
      linarith
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  refine ⟨fun t => max t (min (-t) (max 0 (-2 * t - ε))), fun t => max (-1) (min 1 (1 + 4 / ε * t)),
    by fun_prop, by fun_prop, fun t ht => ⟨?_, h1 ht⟩, fun t ht => ⟨?_, h2 (by linarith)⟩,
    fun t => ?_, fun t => max_le (le_abs_self t) ((min_le_left _ _).trans (neg_le_abs t)),
    fun t => ?_⟩
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · rw [min_eq_left (le_max_of_le_right (by linarith)), max_eq_right (by linarith)]
  · rcases le_total 0 t with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (le_min (by linarith) (le_max_left _ _))
  · rcases le_total 0 t with h | h
    · exact .inr (by rw [h1 h, one_mul])
    · rcases le_total t (-(ε / 2)) with h' | h'
      · exact .inr (by rw [h2 h']; norm_num)
      · rw [max_eq_left (show -2 * t - ε ≤ 0 by linarith), min_eq_right (by linarith)]
        exact .inl (max_eq_right h)

namespace CollaredFamily

variable {D : CutDomain d l} (σ : CollaredFamily r (n + 1) D)

/-- The manifold with boundary together with its mirror image behind the hyperplane. -/
def double : Set (Total (r + 1) d l) := {x | (update x.1 0 |x.1 0|, x.2) ∈ σ.M}

/-- The double is its own mirror image. -/
theorem mem_double_iff_mirror (x : Total (r + 1) d l) :
    x ∈ σ.double ↔ (mirror r x.1, x.2) ∈ σ.double := by
  simp [double, mirror_apply]

/-- In the half-space the double is the manifold. -/
theorem mem_double_iff {x : Total (r + 1) d l} (hx : 0 ≤ x.1 0) : x ∈ σ.double ↔ x ∈ σ.M := by
  simp [double, abs_of_nonneg hx]

/-- The double is compact over compact sets of times and parameters if the manifold is. -/
theorem isCompact_double {K : Set ((Fin d → ℝ) × ExtSimplex l)}
    (hK : IsCompact (σ.M ∩ Prod.snd ⁻¹' K)) : IsCompact (σ.double ∩ Prod.snd ⁻¹' K) := by
  have h : Continuous fun x : Total (r + 1) d l => (mirror r x.1, x.2) := by fun_prop
  have h1 : σ.double ∩ Prod.snd ⁻¹' K = (σ.M ∩ Prod.snd ⁻¹' K) ∪
      (fun x => (mirror r x.1, x.2)) '' (σ.M ∩ Prod.snd ⁻¹' K) := by
    ext x
    refine ⟨fun ⟨hx, hxK⟩ => ?_, ?_⟩
    · rcases le_total 0 (x.1 0) with h0 | h0
      · exact .inl ⟨(σ.mem_double_iff h0).1 hx, hxK⟩
      · refine .inr ⟨(mirror r x.1, x.2), ⟨(σ.mem_double_iff ?_).1
          ((σ.mem_double_iff_mirror x).1 hx), hxK⟩, Prod.ext (mirror_mirror x.1) rfl⟩
        simpa [mirror_apply] using h0
    · rintro (⟨hx, hxK⟩ | ⟨x, ⟨hx, hxK⟩, rfl⟩)
      · exact ⟨(σ.mem_double_iff (σ.nonneg x hx)).2 hx, hxK⟩
      · exact ⟨(σ.mem_double_iff_mirror x).1 ((σ.mem_double_iff (σ.nonneg x hx)).2 hx), hxK⟩
  exact h1 ▸ hK.union (hK.image h)

/-- In the collar and beyond the double is the manifold with a cylinder. -/
theorem mem_double_iff_mem_cylinder {ε : ℝ} (hσ : HasCollar ε σ.cylinder) {x : Total (r + 1) d l}
    (hx : -ε < x.1 0) : x ∈ σ.double ↔ x ∈ σ.cylinder := by
  rcases le_total 0 (x.1 0) with h0 | h0
  · rw [σ.mem_double_iff h0, σ.mem_cylinder_iff h0]
  · rw [double, mem_ofPred_eq, ← σ.mem_cylinder_iff (by simp)]
    have h1 : |x.1 0| < ε := by rwa [abs_of_nonpos h0, neg_lt]
    refine ⟨fun h => ?_, fun h => hσ x h ((le_abs_self _).trans_lt h1) _ h1⟩
    simpa using hσ _ h (by simpa using h1) (x.1 0) ((le_abs_self _).trans_lt h1)

/-- In the collar and beyond the double has the equations and the vertical tangent spaces of the
manifold with a cylinder. -/
theorem hasEquationAt_double_of_lt {ε : ℝ} (hσ : HasCollar ε σ.cylinder) {x : Total (r + 1) d l}
    (hx : x ∈ σ.double) (hxε : -ε < x.1 0) : HasEquationAt (n + 1) (D.dirs x.2) σ.double x ∧
      verticalSpace σ.double x = verticalSpace σ.cylinder x := by
  have h1 : (update x.1 0 (x.1 0 + 0), x.2) = x := by simp
  have h2 := σ.hasEquationAt_cylinder ((σ.mem_double_iff_mem_cylinder hσ hxε).1 hx)
  have h3 := HasEquationAt.translate (M' := σ.double) (h1.symm ▸ h2) isOpen_Ioi hxε
    fun y hy => by simpa using σ.mem_double_iff_mem_cylinder hσ hy
  exact ⟨h3.1, (h3.2 hx).trans (congrArg _ h1)⟩

/-- **The double is a family of manifolds without boundary.** -/
theorem hasEquationAt_double {x : Total (r + 1) d l} (hx : x ∈ σ.double) :
    HasEquationAt (n + 1) (D.dirs x.2) σ.double x := by
  obtain ⟨ε, hε, hσ⟩ := σ.exists_hasCollar
  rcases lt_or_ge (-ε) (x.1 0) with h0 | h0
  · exact (σ.hasEquationAt_double_of_lt hσ hx h0).1
  · refine (HasEquationAt.mirror (σ.hasEquationAt_double_of_lt hσ
      ((σ.mem_double_iff_mirror x).1 hx) ?_).1 σ.mem_double_iff_mirror).1
    simp only [mirror_apply, update_self]
    linarith

/-- The double folds onto the manifold. Its vertical tangent vectors, stretched as the orientation
of the fold says, are sent to vertical tangent vectors. -/
theorem fold_mem {ε : ℝ} (hε : 0 < ε) (hσ : HasCollar ε σ.cylinder) {ρ κ : ℝ → ℝ}
    (h : IsFold ε ρ κ) {x : Total (r + 1) d l} (hx : x ∈ σ.double) :
    (update x.1 0 (ρ (x.1 0)), x.2) ∈ σ.M ∧ ∀ v ∈ verticalSpace σ.double x,
      scaleFirst (κ (x.1 0)) 1 v ∈ verticalSpace σ.cylinder (update x.1 0 (ρ (x.1 0)), x.2) ∧
        scaleFirst 1 (κ (x.1 0)) v ∈ verticalSpace σ.cylinder (update x.1 0 (ρ (x.1 0)), x.2) := by
  rcases le_or_gt (x.1 0) (-ε) with h0 | h0
  · -- behind the collar the double is the mirror image
    have h1 : 0 < (mirror r x.1) 0 := by
      simp only [mirror_apply, update_self]
      linarith
    have h2 := (σ.mem_double_iff_mirror x).1 hx
    have h3 := σ.hasEquationAt_double_of_lt hσ h2 (by linarith)
    have h4 (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) : scaleFirst (-1) 1 v = (mirror r v.1, v.2) := by
      rw [scaleFirst_apply, mirror_apply, update_eq_add_smul]
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst]
      module
    have h5 (v : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) : scaleFirst 1 (-1) v = -(mirror r v.1, v.2) := by
      rw [← h4, scaleFirst_apply, scaleFirst_apply]
      module
    rw [(h.eq_neg _ h0).1, (h.eq_neg _ h0).2, ← mirror_apply,
      (HasEquationAt.mirror h3.1 σ.mem_double_iff_mirror).2 hx, h3.2]
    exact ⟨(σ.mem_double_iff h1.le).1 h2, fun v hv => ⟨h4 v ▸ hv, h5 v ▸ neg_mem hv⟩⟩
  have h1 := (σ.mem_double_iff_mem_cylinder hσ h0).1 hx
  rw [(σ.hasEquationAt_double_of_lt hσ hx h0).2]
  rcases le_or_gt 0 (x.1 0) with h2 | h2
  · rw [(h.eq_self _ h2).1, (h.eq_self _ h2).2, update_eq_self]
    refine ⟨(σ.mem_double_iff h2).1 hx, fun v hv => ?_⟩
    simpa [scaleFirst_apply] using hv
  · have h3 : ρ (x.1 0) < ε := (h.le_abs _).trans_lt (by rwa [abs_of_neg h2, neg_lt])
    have h4 : ((Pi.single 0 1, 0) : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) ∈
      verticalSpace σ.cylinder x := hσ.mem_tangentSpace h1 (h2.trans hε)
    rw [σ.verticalSpace_update hσ h1 (h2.trans hε) h3]
    refine ⟨(σ.mem_cylinder_iff ?_).1 (hσ x h1 (h2.trans hε) _ h3), fun v hv => ?_⟩
    · simpa using h.nonneg _
    · simp only [scaleFirst_apply]
      exact ⟨add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ h4),
        add_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ h4)⟩

/-- **A framing continues to the double** if its last vector points inward at the boundary and the
others are tangent to the boundary. -/
theorem exists_isBundleMap_double
    (s : σ.Str (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))))
    (hs : GraphInf.IsInwardFramed s.graph) :
    ∃ f : verticalBundle σ.double → TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))),
      IsBundleMap (EuclideanSpace ℝ (Fin (n + 1))) σ.double f ∧
        bundleGraph f ∩ GraphInf.halfSpace _ _ d l = s.graph := by
  have h0 (v : Fin (r + 1) → ℝ) : extendZero (r + 1) v 0 = v 0 := by simp [extendZero]
  obtain ⟨ε, hε, hσ⟩ := σ.exists_hasCollar
  obtain ⟨ρ, κ, h⟩ := exists_isFold hε
  -- the values of the framing at the two stretched vectors
  let g (q : verticalBundle σ.double) : σ.bundle × σ.bundle :=
    (⟨((update q.1.1.1 0 (ρ (q.1.1.1 0)), q.1.1.2), scaleFirst (κ (q.1.1.1 0)) 1 q.1.2),
        (σ.fold_mem hε hσ h q.2.1).1, ((σ.fold_mem hε hσ h q.2.1).2 _ q.2.2).1⟩,
      ⟨((update q.1.1.1 0 (ρ (q.1.1.1 0)), q.1.1.2), scaleFirst 1 (κ (q.1.1.1 0)) q.1.2),
        (σ.fold_mem hε hσ h q.2.1).1, ((σ.fold_mem hε hσ h q.2.1).2 _ q.2.2).2⟩)
  have hg : Continuous g := by
    have h1 := h.continuous_fst
    have h2 := h.continuous_snd
    have h3 : Continuous fun q : verticalBundle σ.double =>
        (update q.1.1.1 0 (ρ (q.1.1.1 0)), q.1.1.2) :=
      (continuous_subtype_val.fst.fst.update 0 (by fun_prop)).prodMk (by fun_prop)
    refine .prodMk (.subtype_mk (h3.prodMk ?_) _) (.subtype_mk (h3.prodMk ?_) _) <;>
      simp only [scaleFirst_apply] <;> fun_prop
  let T (q : σ.bundle) : EuclideanSpace ℝ (Fin (n + 1)) := (s.total q).2
  have hT : Continuous T :=
    ((Bundle.Trivial.homeomorphProd _ _).continuous.comp s.continuous_triv).snd
  refine ⟨fun q => TotalSpace.mk' _ PUnit.unit (changeLast (T (g q).1) (T (g q).2)),
    ⟨?_, fun x => ?_⟩, ?_⟩
  · refine (Bundle.Trivial.homeomorphProd _ _).symm.continuous.comp (continuous_const.prodMk ?_)
    fun_prop
  · obtain ⟨hx, hv⟩ := σ.fold_mem hε hσ h x.2
    obtain ⟨L, hL⟩ := exists_linearEquiv_of_scaleFirst (s.triv ⟨_, hx⟩)
      ((h.eq_zero_or (x.1.1 0)).imp_left fun h1 w => (hs _ ⟨⟨(_, w.1), hx, w.2⟩, rfl⟩
        ((h0 (update x.1.1 0 _)).trans ((update_self ..).trans h1))).trans
          (congrArg _ (h0 w.1.1))) hv
      (LongManifold.finrank_verticalSpace
        (fun z hz => (σ.hasEquationAt_double hz).isSubmersiveOnAt hz) x.2)
    exact ⟨PUnit.unit, L, fun v => congrArg _ (hL v).symm⟩
  · have h1 (q : verticalBundle σ.double) (hq : 0 ≤ q.1.1.1 0) (q' : σ.bundle)
        (hqq' : q'.1 = q.1) :
        TotalSpace.mk' _ PUnit.unit (changeLast (T (g q).1) (T (g q).2)) = s.total q' := by
      have h2 : g q = (q', q') := Prod.ext
        (Subtype.ext (Prod.ext (by simp [g, hqq', h.eq_self _ hq])
          (by simp [g, hqq', h.eq_self _ hq, scaleFirst_apply])))
        (Subtype.ext (Prod.ext (by simp [g, hqq', h.eq_self _ hq])
          (by simp [g, hqq', h.eq_self _ hq, scaleFirst_apply])))
      rw [h2, changeLast, sub_self, zero_smul, add_zero]
    have h2 {x : Total (r + 1) d l} (hx : 0 ≤ x.1 0) (hxM : x ∈ σ.M) :
        verticalSpace σ.double x = verticalSpace σ.cylinder x :=
      (σ.hasEquationAt_double_of_lt hσ ((σ.mem_double_iff hx).2 hxM) (by linarith)).2
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      have hq0 : 0 ≤ q.1.1.1 0 := h0 q.1.1.1 ▸ hq
      have hqM := (σ.mem_double_iff hq0).1 q.2.1
      exact ⟨⟨q.1, hqM, h2 hq0 hqM ▸ q.2.2⟩, Prod.ext rfl (h1 q hq0 _ rfl).symm⟩
    · rintro ⟨q, rfl⟩
      have hq0 := σ.nonneg _ q.2.1
      exact ⟨⟨⟨q.1, (σ.mem_double_iff hq0).2 q.2.1, h2 hq0 q.2.1 ▸ q.2.2⟩,
        Prod.ext rfl (h1 _ hq0 _ rfl)⟩, (h0 q.1.1.1).ge.trans' hq0⟩

end CollaredFamily

end HigherBord

end
