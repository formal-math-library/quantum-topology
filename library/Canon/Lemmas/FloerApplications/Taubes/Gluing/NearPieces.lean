/-
Borders on a punctured surface that are close to borders on the surface and on the cylinders of its
ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearBorders
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckExhausting
import Canon.Lemmas.FloerApplications.Taubes.Gluing.PieceSpaces
import Canon.Lemmas.FloerApplications.Taubes.Orientation.EndPotentials
import Canon.Lemmas.FloerApplications.Taubes.Surface.DecayingFields

/-!
# Borders near the pieces of a punctured surface

A border on a punctured surface stays as it is if the necks at some of the punctures are cut far
out.  A family of borders the vectors and points of which move into an end, with a limit in the
coordinate of the end, becomes a border on the cylinder.

## Main definitions

* `FarFloer.Taubes.IsNearVector`, `FarFloer.Taubes.IsNearForm`: functions and forms that move into
  an end.
* `FarFloer.Taubes.IsNearEnd v p s m l' x f g`: the borders `f i` become the border `g`.

## Main results

* `FarFloer.Taubes.areNear_onBase`: borders on the surface.
* `FarFloer.Taubes.areNear_onPiece`: borders that move into an end.
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

namespace TestSpace

variable {X Y κ : Type*} {𝒳 : TestSpace X} {𝒴 : TestSpace Y} [Fintype κ] (C : Cuts 𝒳 𝒴 κ)

/-- The values of glued fields. -/
theorem Cuts.glue_apply (w : 𝒳.fields × (κ → 𝒴.fields)) (x : X) : (C.pieces.glue w).1.1 x =
    C.keep.m x (w.1.1.1 (C.keep.map x)) +
      ∑ k, (C.glue k).m x ((w.2 k).1.1 ((C.glue k).map x)) := by
  rw [pieces_glue_apply, Submodule.coe_add, Submodule.coe_sum, Prod.fst_add, Prod.fst_sum,
    BoundedMap.add_apply, BoundedMap.sum_apply]
  rfl

/-- Fields that come close do so at all points. -/
theorem tendsto_apply_sub {ι : Type*} {l : Filter ι} {w w' : ι → 𝒳.fields}
    (h : Tendsto (fun i => w i - w' i) l (𝓝 0)) (x : ι → X) :
    Tendsto (fun i => (w i).1.1 (x i) - (w' i).1.1 (x i)) l (𝓝 0) :=
  squeeze_zero_norm (fun i => norm_fst_apply_le (w i - w' i) (x i))
    (tendsto_zero_iff_norm_tendsto_zero.1 h)

end TestSpace

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {ι : Type*} {l' : Filter ι} {p : v.Domain} {s : ℤˣ} {m : ℤ}

/-- Properties near a puncture hold far out in the end. -/
theorem exists_forall_mem_source {P : v.Domain → Prop} (s : ℤˣ) (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∃ R, ∀ z ∈ (chartAt ℂ p).source, R < s * (endCoordinate v p s z).re → P z := by
  obtain ⟨R, hR⟩ := exists_endMap s h
  refine ⟨max R 0, fun z hz hzR => ?_⟩
  have hzp : z ≠ p := by
    rintro rfl
    simp [endCoordinate] at hzR
  have h1 := (hR _ ((le_max_left _ _).trans_lt hzR)).2.2
  rwa [endMap_endCoordinate s hz hzp] at h1

/-- The two coordinates of an end, after a motion. -/
theorem endMotion_tubeCoordinate (p : v.Domain) (s : ℤˣ) (c : ℝ) (z : v.Domain) :
    endMotion s c (tubeCoordinate p (chartAt ℂ p p) z) =
      ((endCoordinate v p s z).re + c, (endCoordinate v p s z).im) := by
  have h1 : endCoordinate v p s z =
      ((s : ℤ) : ℝ) * -((2 * Real.pi : ℂ)⁻¹ * log (chartAt ℂ p z - chartAt ℂ p p)) := by
    rw [endCoordinate]
    push_cast
    ring
  rw [endMotion, h1, re_ofReal_mul, im_ofReal_mul]
  rfl

/-- Continuous functions on the cylinder are continuous in the exponential of the coordinate. -/
theorem tendsto_of_tendsto_exp {W : Type*} [TopologicalSpace W] {F : ℂ → W} {ζ₀ : ℂ}
    (hF : ContinuousAt F ζ₀) (hp : Function.Periodic F I) {ζ : ι → ℂ}
    (h : Tendsto (fun i => exp (2 * Real.pi * ζ i)) l' (𝓝 (exp (2 * Real.pi * ζ₀)))) :
    Tendsto (fun i => F (ζ i)) l' (𝓝 (F ζ₀)) := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp
  have h1 : Tendsto (fun i => exp (2 * Real.pi * (ζ i - ζ₀))) l' (𝓝 1) := by
    have h2 := h.div_const (exp (2 * Real.pi * ζ₀))
    rw [div_self (exp_ne_zero _)] at h2
    refine h2.congr fun i => ?_
    rw [← exp_sub, mul_sub]
  have h2 := ((continuousAt_clog one_mem_slitPlane).tendsto.comp h1).div_const (2 * Real.pi : ℂ)
  rw [log_one, zero_div] at h2
  have h3 := hF.tendsto.comp (tendsto_const_nhds.add h2 |>.trans_eq (by rw [add_zero]))
  refine h3.congr fun i => ?_
  obtain ⟨n, hn⟩ := log_exp_exists (2 * Real.pi * (ζ i - ζ₀))
  have h4 : ζ₀ + log (exp (2 * Real.pi * (ζ i - ζ₀))) / (2 * Real.pi) = ζ i + n * I := by
    rw [hn]
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [h4]
  exact hp.int_mul n (ζ i)

variable (v p s m) in
/-- The functions `ψ i` on the surface become the function `g` on the cylinder: they live in the end
at `p`, near the time `x i`, and in the frame that turns `m` times they are close to `g` there. -/
structure IsNearVector (l' : Filter ι) (x : ι → ℝ) (ψ : ι → v.Domain → ℂ) (g : CylinderField) :
    Prop where
  contMDiffOn : ∀ᶠ i in l', ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ψ i) v.interior
  exists_support : ∃ D, ∀ᶠ i in l', ∀ z, ψ i z ≠ 0 → z ∈ v.interior ∧ z ∈ (chartAt ℂ p).source ∧
    |(endCoordinate v p s z).re - x i| ≤ D
  tendsto : Tendsto (fun y : ι × v.Domain => endTurn v p s m y.2 * ψ y.1 y.2 -
    g ((endCoordinate v p s y.2).re - x y.1) (endCoordinate v p s y.2).im) (l' ×ˢ 𝓝[≠] p) (𝓝 0)

variable (v p s) in
/-- The forms `q i` on functions on the surface become the form `q'` on functions on the
cylinder. -/
def IsNearForm (l' : Filter ι) (x : ι → ℝ) (q : ι → (v.Domain → ℂ) → ℝ) (q' : CylinderField → ℝ) :
    Prop :=
  ∃ (y : ι → v.Domain) (w : ι → ℂ →L[ℝ] ℝ) (a b : ℝ) (w' : ℂ →L[ℝ] ℝ),
    (∀ i, q i = fun f => w i (f (y i))) ∧ (q' = fun f => w' (f a b)) ∧
    (∀ᶠ i in l', y i ∈ v.interior ∧ y i ∈ (chartAt ℂ p).source) ∧ Tendsto w l' (𝓝 w') ∧
    Tendsto (fun i => exp (2 * Real.pi * (endCoordinate v p s (y i) - x i))) l'
      (𝓝 (exp (2 * Real.pi * (a + b * I))))

variable (v p s m) in
/-- The borders `f i` on functions on the surface become the border `g` on functions on the
cylinder. -/
def IsNearEnd (l' : Filter ι) (x : ι → ℝ) (f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ))
    (g : Border CylinderField CylinderField) : Prop :=
  ∃ (ψ : ι → Fin g.m → v.Domain → ℂ) (Q : ι → (v.Domain → ℂ) → Fin g.n → ℝ),
    (∀ᶠ i in l', f i = ⟨g.m, g.n, ψ i, Q i, g.M⟩) ∧
    (∀ j, IsNearVector v p s m l' x (fun i => ψ i j) (g.ψ j)) ∧
    ∀ k, IsNearForm v p s l' x (fun i u => Q i u k) fun u => g.Q u k

theorem IsNearVector.congr {x : ι → ℝ} {ψ ψ' : ι → v.Domain → ℂ} {g : CylinderField}
    (h : IsNearVector v p s m l' x ψ g) (hψ : ∀ᶠ i in l', ψ i = ψ' i) :
    IsNearVector v p s m l' x ψ' g where
  contMDiffOn := (h.contMDiffOn.and hψ).mono fun i hi => hi.2 ▸ hi.1
  exists_support := h.exists_support.imp fun D hD => (hD.and hψ).mono fun i hi => hi.2 ▸ hi.1
  tendsto := h.tendsto.congr' ((hψ.prod_inl _).mono fun y hy => by rw [hy])

section Composition

variable {κ : Type*} {l : Filter κ} {u : κ → ι} {x : ι → ℝ} (hu : Tendsto u l l')
include hu

theorem IsNearVector.comp {ψ : ι → v.Domain → ℂ} {g : CylinderField}
    (h : IsNearVector v p s m l' x ψ g) :
    IsNearVector v p s m l (fun i => x (u i)) (fun i => ψ (u i)) g where
  contMDiffOn := hu.eventually h.contMDiffOn
  exists_support := h.exists_support.imp fun _ hD => hu.eventually hD
  tendsto := by
    have h1 : Tendsto (fun y : κ × v.Domain => (u y.1, y.2)) (l ×ˢ 𝓝[≠] p) (l' ×ˢ 𝓝[≠] p) :=
      hu.prodMap tendsto_id
    simpa only [Function.comp_def] using h.tendsto.comp h1

theorem IsNearForm.comp {q : ι → (v.Domain → ℂ) → ℝ} {q' : CylinderField → ℝ}
    (h : IsNearForm v p s l' x q q') :
    IsNearForm v p s l (fun i => x (u i)) (fun i => q (u i)) q' := by
  obtain ⟨y, w, a, b, w', h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun i => y (u i), fun i => w (u i), a, b, w', fun i => h1 (u i), h2, hu.eventually h3,
    h4.comp hu, h5.comp hu⟩

theorem IsNearEnd.comp {f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    {g : Border CylinderField CylinderField} (h : IsNearEnd v p s m l' x f g) :
    IsNearEnd v p s m l (fun i => x (u i)) (fun i => f (u i)) g := by
  obtain ⟨ψ, Q, h1, h2, h3⟩ := h
  exact ⟨fun i => ψ (u i), fun i => Q (u i), hu.eventually h1, fun j => (h2 j).comp hu,
    fun k => (h3 k).comp hu⟩

end Composition

theorem abs_units_mul_sub {s : ℤˣ} {a b D : ℝ} (h : |a - b| ≤ D) :
    |(s : ℤ) * a - (s : ℤ) * b| ≤ D := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h
  · simpa [abs_sub_comm, neg_add_eq_sub] using h

/-- Far out in an end the functions have compact support off the punctures. -/
theorem IsNearVector.eventually_mem [T2Space v.Domain] {x : ι → ℝ} {ψ : ι → v.Domain → ℂ}
    {g : CylinderField} (h : IsNearVector v p s m l' x ψ g)
    (hx : Tendsto (fun i => s * x i) l' atTop) : ∀ᶠ i in l', ψ i ∈ surfaceTests v := by
  obtain ⟨D, hD⟩ := h.exists_support
  have h1 (q : v.Domain) (hq : q ∈ v.punctures) : ∀ᶠ i in l', ψ i =ᶠ[𝓝 q] 0 := by
    by_cases hqp : q = p
    · subst hqp
      filter_upwards [hD] with i hi
      have h2 : ∀ᶠ z in 𝓝[≠] q, ψ i z = 0 := by
        filter_upwards [(tendsto_re_endCoordinate q s).eventually_gt_atTop (s * x i + D)] with z hz
        by_contra h
        linarith [(abs_le.1 (abs_units_mul_sub (s := s) (hi z h).2.2)).2]
      filter_upwards [eventually_nhdsWithin_iff.1 h2] with z hz
      by_cases hzq : z = q
      · by_contra h
        exact (hi z h).1 (hzq ▸ hq)
      · exact hz hzq
    · obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation (Ne.symm hqp)
      obtain ⟨R, hR⟩ := exists_forall_mem_source s (nhdsWithin_le_nhds (hU.mem_nhds hpU))
      filter_upwards [hD, hx.eventually_gt_atTop (R + D)] with i hi hxi
      filter_upwards [hV.mem_nhds hqV] with z hz
      by_contra h
      obtain ⟨-, h2, h3⟩ := hi z h
      exact disjoint_left.1 hUV (hR z h2 (by linarith [(abs_le.1 (abs_units_mul_sub
        (s := s) h3)).1])) hz
  filter_upwards [h.contMDiffOn, (eventually_all_finset v.punctures).2 h1] with i h2 h3
  exact ⟨h2, h3⟩

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {n : ℕ}
  {e : Fin n → v.Domain} {K : Fin n → Set v.Domain} {H : Fin n → v.Domain → ℝ} {R r δ : ℝ}
  {G : v.Domain → ℝ}

namespace AreNecks

variable (hX : IsSurfaceField v σ l X) (hN : AreNecks σ l X e K H R) {τ : ι → Fin n → ℝ}
  (hτ : ∀ i k, 3 * R < τ i k) (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop)

include hl in
/-- Points stay below the necks. -/
theorem eventually_below (C : ℝ) : ∀ᶠ i in l', ∀ k, 3 * C ≤ τ i k :=
  eventually_all.2 fun k => (hl k).eventually_ge_atTop _

include hl in
/-- Cutting keeps the functions in the end. -/
theorem tendsto_glueF (w : (testSpace hX).values) : Tendsto (fun i =>
    (hN.cuts hX (hτ i)).pieces.glueF (w, 0)) l' (𝓝 w) := by
  obtain ⟨C, hC⟩ := hN.exists_isBoundedBy hX
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨_, hw', f, rfl⟩ := Metric.dense_iff.1 (TestSpace.denseRange_value (𝒳 := testSpace hX)) w
    (ε / (|C| + 1)) (by positivity)
  obtain ⟨D, hD⟩ := hN.exists_height_le f.2
  filter_upwards [eventually_below hl D] with i hi
  have h1 : (hN.cuts hX (hτ i)).pieces.glueF ((testSpace hX).inValues f, 0) =
      (testSpace hX).inValues f := by
    refine ((hN.cuts hX (hτ i)).pieces_glueF_apply _).trans ((congrArg _ (Finset.sum_eq_zero
      fun k _ => map_zero _)).trans ((add_zero _).trans (Subtype.ext (BoundedMap.ext fun z => ?_))))
    change (neckCos v H (τ i) z : ℂ) * f.1 z = f.1 z
    rcases hD z with h | ⟨h, h'⟩
    · rw [h.self_of_nhds, Pi.zero_apply, mul_zero]
    · rw [(hN.neck_below (hτ i) h fun k => (mul_le_mul_of_nonneg_left (h' k) zero_le_three).trans
        (hi k)).1, ofReal_one, one_mul]
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at hw'
  have h2 : (hN.cuts hX (hτ i)).pieces.glueF (w, 0) - w = (hN.cuts hX (hτ i)).pieces.glueF
      (w - (testSpace hX).inValues f, 0) - (w - (testSpace hX).inValues f) := by
    have h3 : ((w - (testSpace hX).inValues f, 0) : (testSpace hX).values ×
        (Fin n → cylinderSpace.values)) = (w, 0) - ((testSpace hX).inValues f, 0) :=
      Prod.ext rfl (sub_zero 0).symm
    rw [h3, map_sub, h1]
    abel
  have h3 := (hC (hτ i)).norm_glueF (w - (testSpace hX).inValues f, 0)
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h3
  rw [dist_eq_norm, h2]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left h3 _).trans_lt (lt_of_le_of_lt ?_ hw'))
  rw [mul_add, mul_one, mul_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self C) (norm_nonneg _)) _

/-- Below the necks the glued field is the field on the surface. -/
theorem glue_below {τ : Fin n → ℝ} (hτ : ∀ k, 3 * R < τ k) {z : v.Domain} (hz : z ∈ v.interior)
    (h : ∀ k, 3 * H k z ≤ τ k) (w : (testSpace hX).fields × (Fin n → cylinderSpace.fields)) :
    ((hN.cuts hX hτ).pieces.glue w).1.1 z = w.1.1.1 z := by
  obtain ⟨h1, h2⟩ := hN.neck_below hτ hz h
  rw [TestSpace.Cuts.glue_apply, Finset.sum_eq_zero fun k _ => ?_, add_zero]
  · change (neckCos v H τ z : ℂ) * w.1.1.1 z = w.1.1.1 z
    rw [h1, ofReal_one, one_mul]
  · rw [(hN.cuts_glue_apply hX hτ hz k _).1, h2, ofReal_zero, zero_mul]

/-- Above a neck the glued field is the field on the cylinder. -/
theorem glue_above {τ : Fin n → ℝ} (hτ : ∀ k, 3 * R < τ k) {z : v.Domain} (hz : z ∈ v.interior)
    {k : Fin n} (h : 2 * τ k ≤ 3 * H k z)
    (w : (testSpace hX).fields × (Fin n → cylinderSpace.fields)) :
    ((hN.cuts hX hτ).pieces.glue w).1.1 z = (w.2 k).1.1
      ((endCoordinate v (e k) (σ (e k)) z).re - (σ (e k) : ℤ) * τ k,
        (endCoordinate v (e k) (σ (e k)) z).im) := by
  obtain ⟨h1, h2, h3⟩ := hN.neck_above hτ hz h
  rw [TestSpace.Cuts.glue_apply, Finset.sum_eq_single k (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ k)).elim]
  · rw [(hN.cuts_glue_apply hX hτ hz k _).1, h2, ofReal_one, one_mul]
    refine (congrArg (· + _) ?_).trans ((zero_add _).trans (congrArg _ ?_))
    · change (neckCos v H τ z : ℂ) * w.1.1.1 z = 0
      rw [h1, ofReal_zero, zero_mul]
    · exact endMotion_tubeCoordinate (e k) (σ (e k)) _ z
  · rw [(hN.cuts_glue_apply hX hτ hz j _).1, h3 j hj, ofReal_zero, zero_mul]

variable (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)

/-- A function from its weighted values. -/
private theorem apply_eq {f : decayingSpace v σ δ} {x : (testSpace hX).fields}
    (h : (weightedSpaces hX hG hr hrδ).incl x = (weightedSpaces hX hG hr hrδ).value f)
    (z : v.Domain) : f.1 z = Real.exp (G z) * x.1.1 z := by
  have h1 : x.1.1 z = Real.exp (-G z) • f.1 z :=
    congrArg (fun w : (testSpace hX).values => w.1 z) h
  rw [h1, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ofReal_one, one_mul]

include hl in
/-- Borders on the surface stay as they are, if their forms are continuous in the Banach spaces and
depend on a compact piece only. -/
theorem areNear_onBase_of {b : Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hb : ∀ j, b.ψ j ∈ decayingSpace v σ δ)
    (hb' : ∀ k, ∃ (L : (testSpace hX).values →L[ℝ] ℝ) (D : ℝ),
      (∀ f : decayingSpace v σ δ, b.Q f k = L ((weightedSpaces hX hG hr hrδ).value f)) ∧
      ∀ w w' : (testSpace hX).values,
        (∀ z ∈ v.interior, (∀ j, H j z ≤ D) → w.1 z = w'.1 z) → L w = L w') :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) (fun _ => b)
      (onBase CylinderField n b) := by
  choose L D hL hD using hb'
  have h0 (k : Fin b.n) : IsLinearMap ℝ fun f : decayingSpace v σ δ => b.Q f k :=
    funext (hL k) ▸ ((L k).toLinearMap ∘ₗ (weightedSpaces hX hG hr hrδ).value).isLinear
  refine ⟨fun _ j => ⟨b.ψ j, hb j⟩, fun _ => b.Q, 1, 1, fun j => ⟨(b.ψ j, 0), hb j, fun _ _ =>
    zero_mem _⟩, .of_forall fun _ => rfl, fun _ => rfl, fun _ =>
    ⟨fun f g => funext fun k => (h0 k).map_add f g,
    fun c f => funext fun k => (h0 k).map_smul c f⟩,
    fun _ _ => one_pos, fun _ _ => one_pos, fun _ _ _ _ => one_mul _, fun j => ?_,
    fun f x g y hx hy hxy => tendsto_pi_nhds.2 fun (k : Fin b.n) => ?_⟩
  · have h1 := (tendsto_const_nhds (x := (weightedSpaces hX hG hr hrδ).value ⟨b.ψ j, hb j⟩)).sub
      (hN.tendsto_glueF hX hτ hl ((weightedSpaces hX hG hr hrδ).value ⟨b.ψ j, hb j⟩))
    rw [sub_self] at h1
    refine h1.congr fun i => ?_
    have h2 : (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)).value
        ⟨(b.ψ j, 0), hb j, fun _ _ => zero_mem _⟩ =
          ((weightedSpaces hX hG hr hrδ).value ⟨b.ψ j, hb j⟩, 0) :=
      Prod.ext rfl (funext fun _ => map_zero _)
    rw [h2, Pi.one_apply, Pi.one_apply, one_smul]
  · have h1 := ((((L k).comp (testSpace hX).incl).continuous.tendsto 0).comp hxy).add_const
      (L k ((testSpace hX).incl y.1))
    have h2 : b.Q g.1.1 k = L k ((testSpace hX).incl y.1) :=
      (hL k ⟨g.1.1, g.2.1⟩).trans (congrArg (L k) (congrArg Prod.fst hy).symm)
    rw [map_zero, zero_add, ← h2] at h1
    change Tendsto (fun i => 1 * b.Q (f i) k) l' (𝓝 (b.Q g.1.1 k))
    refine h1.congr' ?_
    filter_upwards [hx, eventually_below hl (D k)] with i hi hi'
    have h3 : L k ((testSpace hX).incl ((hN.cuts hX (hτ i)).pieces.glue y)) =
        L k ((testSpace hX).incl y.1) := hD k _ _ fun z hz h =>
      hN.glue_below hX (hτ i) hz (fun j => (mul_le_mul_of_nonneg_left (h j) zero_le_three).trans
        (hi' j)) y
    rw [one_mul, hL, ← hi, h2, ← h3]
    exact (congrArg (· + _) (map_sub ((L k).comp (testSpace hX).incl) _ _)).trans
      (sub_add_cancel _ _)

include hl in
/-- **Borders on the surface** stay as they are. -/
theorem areNear_onBase {b : Border (v.Domain → ℂ) (v.Domain → ℂ)}
    (hb : ∀ j, b.ψ j ∈ decayingSpace v σ δ) (hb' : ∀ k, (fun u => b.Q u k) ∈ surfaceForms v) :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) (fun _ => b)
      (onBase CylinderField n b) := by
  refine hN.areNear_onBase_of hX hτ hl hG hr hrδ hb fun k => ?_
  obtain ⟨z, hz, w, hw⟩ := hb' k
  obtain ⟨D, hD⟩ := (finite_range fun k => H k z).bddAbove
  refine ⟨
    { toFun g := w (Real.exp (G z) • g.1 z)
      map_add' g g' := by rw [← map_add, ← smul_add]; rfl
      map_smul' c g := by
        rw [RingHom.id_apply, ← map_smul, smul_comm c]
        rfl
      cont := w.continuous.comp ((continuous_const_smul (Real.exp (G z))).comp
        ((BoundedMap.continuous_apply z).comp continuous_subtype_val)) }, D, fun f => ?_,
    fun g g' h => ?_⟩
  · refine (congrFun hw f).trans (congrArg w ?_)
    change f.1 z = Real.exp (G z) • Real.exp (-G z) • f.1 z
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  · exact congrArg (fun c => w (Real.exp (G z) • c)) (h z hz fun k => hD ⟨k, rfl⟩)

/-- The values of glued functions on the cylinder `k`. -/
private theorem glueF_single_apply {τ : Fin n → ℝ} (hτ : ∀ k, 3 * R < τ k) (k : Fin n)
    (w : cylinderSpace.values) (z : v.Domain) :
    ((hN.cuts hX hτ).pieces.glueF (0, Pi.single k w)).1 z =
      ((hN.cuts hX hτ).glue k).n z (w.1 (((hN.cuts hX hτ).glue k).map z)) := by
  have h0 : (Pi.single k w : Fin n → cylinderSpace.values) k = w :=
    Pi.single_eq_same (M := fun _ => cylinderSpace.values) k w
  have h1 : (hN.cuts hX hτ).pieces.glueF (0, Pi.single k w) =
      ((hN.cuts hX hτ).glue k).onValues w := by
    refine ((hN.cuts hX hτ).pieces_glueF_apply _).trans ((congrArg₂ (· + ·) (map_zero _)
      (Finset.sum_eq_single k (fun j _ hj => ?_) fun h => (h (Finset.mem_univ k)).elim)).trans
        ((zero_add _).trans (congrArg _ h0)))
    exact (congrArg _ (Pi.single_eq_of_ne (M := fun _ => cylinderSpace.values) hj w)).trans
      (map_zero _)
  rw [h1]
  rfl

/-- The factors of gluing at a neck. -/
private theorem glue_n_eq {τ : Fin n → ℝ} (hτ : ∀ k, 3 * R < τ k) {k : Fin n} {z : v.Domain}
    (hz : z ∈ v.interior) (h : R < H k z) (c : ℂ) : ((hN.cuts hX hτ).glue k).n z c =
      (endTurn v (e k) (σ (e k)) (l (e k)) z)⁻¹ * neckSin v e H k (τ k) z * c := by
  rw [(hN.cuts_glue_apply hX hτ hz k c).2, (hN.far k hz h).2.2.1]
  rcases Int.units_eq_one_or (σ (e k)) with h | h <;> simp [h]

/-- The factors of gluing off a neck. -/
private theorem glue_n_eq_zero {τ : Fin n → ℝ} (hτ : ∀ k, 3 * R < τ k) {k : Fin n} {z : v.Domain}
    (h : ¬ (z ∈ v.interior ∧ R < H k z)) (c : ℂ) : ((hN.cuts hX hτ).glue k).n z c = 0 :=
  (comp_motionTransfer_apply _ _ (hN.glue hX (hτ k) k) z c).2.1.trans
    (((hN.glue_eq_zero_or hX (hτ k) k z).resolve_right h) _).2.1

include hl in
/-- Functions that move into an end, in the Banach spaces. -/
private theorem tendsto_vector {k : Fin n} {ψ : ι → decayingSpace v σ δ} {g : decayingFields δ}
    (h : IsNearVector v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k)
      (fun i => (ψ i).1) g.1) {D : ℝ} (hg : ∀ s t, D < |s| → g.1 s t = 0) :
    Tendsto (fun i => Real.exp (-r * ((σ (e k) : ℤ) * τ i k)) •
      (weightedSpaces hX hG hr hrδ).value (ψ i) - (hN.cuts hX (hτ i)).pieces.glueF
        (0, Pi.single k ((weightedFields hr hrδ).value g))) l' (𝓝 0) := by
  obtain ⟨D', hD'⟩ := h.exists_support
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 h.tendsto
    (ε / 2 * Real.exp (-(r * max D D'))) (by positivity))
  obtain ⟨R', hR'⟩ := exists_forall_mem_source (σ (e k)) (hpb.and ((hG.eventually_eq _
    (hN.mem k)).and (((hN.tendsto k).eventually_gt_atTop R).and (eventually_mem_interior (e k)))))
  filter_upwards [hpa, hD', (hl k).eventually_gt_atTop (R' + max D D'),
    (hl k).eventually_ge_atTop (3 * max D D')] with i h1 h2 h3 h4
  rw [dist_zero_right]
  refine ((TestSpace.norm_value_le (half_pos hε).le).2 fun z => ?_).trans_lt (half_lt_self hε)
  set x : ℝ := (σ (e k) : ℤ) * τ i k with hx
  set ζ := endCoordinate v (e k) (σ (e k)) z with hζ
  have h5 : ((hN.cuts hX (hτ i)).glue k).map z = (ζ.re - x, ζ.im) :=
    endMotion_tubeCoordinate (e k) (σ (e k)) _ z
  have h6 : ((Real.exp (-r * x) • (weightedSpaces hX hG hr hrδ).value (ψ i) -
      (hN.cuts hX (hτ i)).pieces.glueF (0, Pi.single k ((weightedFields hr hrδ).value g)) :
        (testSpace hX).values)).1 z = Real.exp (-r * x) * (Real.exp (-G z) * (ψ i).1 z) -
      ((hN.cuts hX (hτ i)).glue k).n z (Real.exp (r * (ζ.re - x)) * g.1 (ζ.re - x) ζ.im) := by
    have h7 := hN.glueF_single_apply hX (hτ i) k ((weightedFields hr hrδ).value g) z
    rw [h5] at h7
    exact congrArg (_ - ·) h7
  have h7 : (σ (e k) : ℤ) * x = τ i k := by
    rw [hx, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  have h8 (h : |ζ.re - x| ≤ max D D') : τ i k - max D D' ≤ (σ (e k) : ℤ) * ζ.re := by
    linarith [(abs_le.1 (abs_units_mul_sub (s := σ (e k)) h)).1]
  rw [h6]
  by_cases hz : z ∈ v.interior ∧ R < H k z
  · rw [hN.glue_n_eq hX (hτ i) hz.1 hz.2]
    by_cases hq : |ζ.re - x| ≤ max D D'
    · obtain ⟨g1, g2, -⟩ := hN.far k hz.1 hz.2
      rw [tubeCoordinate_fst (e k) (σ (e k))] at g2
      obtain ⟨g3, g4, -⟩ := hR' z ((hN.isTube k).subset g1) (by linarith [h8 hq])
      have g5 := hab h1 g3
      rw [dist_zero_right] at g5
      rw [(hN.neck_above (hτ i) hz.1 (k := k) (by linarith [h8 hq])).2.1]
      have g6 : Real.exp (-r * x) * Real.exp (-G z) = Real.exp (r * (ζ.re - x)) := by
        rw [← Real.exp_add, g4]
        congr 1
        ring
      have g7 : endTurn v (e k) (σ (e k)) (l (e k)) z ≠ 0 := exp_ne_zero _
      have g8 : (Real.exp (-r * x) * (Real.exp (-G z) * (ψ i).1 z) -
          (endTurn v (e k) (σ (e k)) (l (e k)) z)⁻¹ * (1 : ℝ) *
            (Real.exp (r * (ζ.re - x)) * g.1 (ζ.re - x) ζ.im) : ℂ) =
          Real.exp (r * (ζ.re - x)) * ((endTurn v (e k) (σ (e k)) (l (e k)) z)⁻¹ *
            (endTurn v (e k) (σ (e k)) (l (e k)) z * (ψ i).1 z - g.1 (ζ.re - x) ζ.im)) := by
        rw [← mul_assoc, ← ofReal_mul, g6]
        field_simp
        push_cast
        ring
      rw [g8, norm_mul, norm_mul, norm_inv, norm_endTurn, inv_one, one_mul, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ Real.exp (r * max D D') * (ε / 2 * Real.exp (-(r * max D D'))) :=
            mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hq)
              hr.le)) g5.le (norm_nonneg _) (Real.exp_pos _).le
        _ = ε / 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · have g1 : (ψ i).1 z = 0 := by
        by_contra h
        exact hq ((h2 z h).2.2.trans (le_max_right _ _))
      rw [g1, hg _ _ ((le_max_left _ _).trans_lt (not_le.1 hq)), mul_zero, mul_zero, mul_zero,
        mul_zero, sub_zero, norm_zero]
      exact (half_pos hε).le
  · rw [hN.glue_n_eq_zero hX (hτ i) hz, sub_zero]
    by_contra h9
    have h10 : (ψ i).1 z ≠ 0 := by
      intro h
      rw [h] at h9
      rw [mul_zero, mul_zero, norm_zero] at h9
      exact h9 (half_pos hε).le
    obtain ⟨g1, g2, g3⟩ := h2 z h10
    exact hz ⟨g1, (hR' z g2 (by linarith [h8 (g3.trans (le_max_right _ _))])).2.2.1⟩

include hl in
/-- Forms at points that move into an end. -/
private theorem tendsto_form {k : Fin n} {q : ι → (v.Domain → ℂ) → ℝ} {q' : CylinderField → ℝ}
    (h : IsNearForm v (e k) (σ (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) q q')
    {f : ι → decayingSpace v σ δ} {x : ι → (testSpace hX).fields} {g : decayingFields δ}
    {y : (testSpace hX).fields × (Fin n → cylinderSpace.fields)}
    (hx : ∀ᶠ i in l', (weightedSpaces hX hG hr hrδ).incl (x i) =
      (weightedSpaces hX hG hr hrδ).value (f i))
    (hy : (weightedFields hr hrδ).incl (y.2 k) = (weightedFields hr hrδ).value g)
    (hxy : Tendsto (fun i => x i - (hN.cuts hX (hτ i)).pieces.glue y) l' (𝓝 0)) :
    Tendsto (fun i => Real.exp (r * ((σ (e k) : ℤ) * τ i k)) * q i (f i)) l' (𝓝 (q' g)) := by
  obtain ⟨z, A, a, b, A', h1, h2, h3, h4, h5⟩ := h
  have h6 {W : Type} [TopologicalSpace W] {F : ℂ → W} (hF : Continuous F)
      (hp : Function.Periodic F I) := tendsto_of_tendsto_exp hF.continuousAt hp h5
  have h7 := h6 continuous_re fun c => by simp
  have h8 := h6 (F := fun c => g.1 c.re c.im) (g.2.1.1.continuous.comp
    (continuous_re.prodMk continuous_im)) fun c => by simpa using g.2.1.2 c.re c.im
  obtain ⟨R', hR'⟩ := exists_forall_mem_source (σ (e k)) ((hG.eventually_eq _ (hN.mem k)).and
    ((hN.tendsto k).eventually_gt_atTop R))
  have h9 := (((((Real.continuous_exp.comp (continuous_const_mul (-r))).tendsto _).comp
    h7).ofReal).mul (TestSpace.tendsto_apply_sub hxy z)).add h8
  have h10 := (isBoundedBilinearMap_apply.continuous.tendsto (A', _)).comp (h4.prodMk_nhds h9)
  have h11 : (a + b * I : ℂ).re = a ∧ (a + b * I : ℂ).im = b := by simp
  simp only [mul_zero, zero_add, h11] at h7 h10
  rw [h2]
  refine h10.congr' ?_
  filter_upwards [h3, hx, (h7.sub_const a).abs.eventually_le_const (u := 1) (by simp),
    (hl k).eventually_gt_atTop (R' + |a| + 1), (hl k).eventually_ge_atTop (3 * (|a| + 1))]
    with i g1 g2 g3 g4 g5
  set ζ := endCoordinate v (e k) (σ (e k)) (z i)
  have k1 : (ζ - (((σ (e k) : ℤ) * τ i k : ℝ) : ℂ)).re = ζ.re - (σ (e k) : ℤ) * τ i k := by
    rw [sub_re, ofReal_re]
  have k2 : (ζ - (((σ (e k) : ℤ) * τ i k : ℝ) : ℂ)).im = ζ.im := by
    rw [sub_im, ofReal_im, sub_zero]
  rw [k1] at g3
  have k3 : |ζ.re - (σ (e k) : ℤ) * τ i k| ≤ |a| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (ζ.re - (σ (e k) : ℤ) * τ i k) a]
  have k4 := (abs_le.1 (abs_units_mul_sub (s := σ (e k)) k3)).1
  rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at k4
  obtain ⟨k5, k6⟩ := hR' _ g1.2 (by linarith)
  have k7 := (hN.far k g1.1 k6).2.1
  rw [tubeCoordinate_fst (e k) (σ (e k))] at k7
  have k8 : ((hN.cuts hX (hτ i)).pieces.glue y).1.1 (z i) =
      Real.exp (r * (ζ.re - (σ (e k) : ℤ) * τ i k)) * g.1 (ζ.re - (σ (e k) : ℤ) * τ i k) ζ.im :=
    (hN.glue_above hX (hτ i) g1.1 (k := k) (by linarith) y).trans
      (congrArg (fun w : cylinderSpace.values => w.1 (_, _)) hy)
  simp only [Function.comp_apply]
  rw [congrFun (h1 i) (f i), k1, k2, k8, apply_eq hX hG hr hrδ g2, k5,
    ← smul_eq_mul (a := Real.exp _), ← map_smul, mul_sub, ← mul_assoc, ← ofReal_mul,
    ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, ofReal_one, one_mul, sub_add_cancel,
    real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
  congr 4
  ring

include hl in
/-- Borders that move into an end become borders on its cylinder, if their forms do so in the Banach
spaces. -/
theorem areNear_onPiece_of {k : Fin n} {f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    {g : Border CylinderField CylinderField} {ψ : ι → Fin g.m → v.Domain → ℂ}
    {Q : ι → (v.Domain → ℂ) → Fin g.n → ℝ} {c : ι → ℝ}
    (hf : ∀ᶠ i in l', f i = ⟨g.m, g.n, ψ i, Q i, g.M⟩) (hc : ∀ i, 0 < c i)
    (hψ : ∀ j, IsNearVector v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k)
      (fun i => c i • ψ i j) (g.ψ j))
    (hg : ∀ j, IsPeriodicField (g.ψ j) ∧ ∃ D : ℝ, ∀ s t, D < |s| → g.ψ j s t = 0)
    (hQ : ∀ i j, IsLinearMap ℝ fun u : decayingSpace v σ δ => Q i u j)
    (hQ' : ∀ (j : Fin g.n) (u : ι → decayingSpace v σ δ) (x : ι → (testSpace hX).fields)
      (w : decayingFields δ) (y : (testSpace hX).fields × (Fin n → cylinderSpace.fields)),
      (∀ᶠ i in l', (weightedSpaces hX hG hr hrδ).incl (x i) =
        (weightedSpaces hX hG hr hrδ).value (u i)) →
      (weightedFields hr hrδ).incl (y.2 k) = (weightedFields hr hrδ).value w →
      Tendsto (fun i => x i - (hN.cuts hX (hτ i)).pieces.glue y) l' (𝓝 0) →
        Tendsto (fun i => Real.exp (r * ((σ (e k) : ℤ) * τ i k)) / c i * Q i (u i) j) l'
          (𝓝 (g.Q w j))) :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) f
      (onPiece (v.Domain → ℂ) k g) := by
  classical
  have hx : Tendsto (fun i => (σ (e k) : ℤ) * ((σ (e k) : ℤ) * τ i k)) l' atTop := by
    refine (hl k).congr fun i => ?_
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  have hψ' (j : Fin g.m) : ∃ ψ' : ι → decayingSpace v σ δ, ∀ᶠ i in l', ψ i j = ψ' i := by
    refine ⟨fun i => if h : ψ i j ∈ decayingSpace v σ δ then ⟨ψ i j, h⟩ else 0, ?_⟩
    filter_upwards [(hψ j).eventually_mem hx] with i hi
    rw [dif_pos ((Submodule.smul_mem_iff _ (hc i).ne').1
      (mem_decayingSpace_of_mem_surfaceTests hi))]
  choose ψ' hψ' using hψ'
  have hgm (j : Fin g.m) : g.ψ j ∈ decayingFields δ :=
    mem_decayingFields_of_forall_eq_zero (hg j).1 (hg j).2.choose_spec
  have hgp (j : Fin g.m) : ((0, Pi.single k (g.ψ j)) : (v.Domain → ℂ) × (Fin n → CylinderField)) ∈
      pieceSpace n (decayingSpace v σ δ) (decayingFields δ) := by
    refine ⟨zero_mem _, fun j' _ => ?_⟩
    by_cases hj : j' = k
    · subst hj
      simpa using hgm j
    · simp [Pi.single_eq_of_ne hj]
  have hval (j : Fin g.m) : (pieceSpaces n (weightedSpaces hX hG hr hrδ)
      (weightedFields hr hrδ)).value ⟨_, hgp j⟩ =
        (0, Pi.single k ((weightedFields hr hrδ).value ⟨g.ψ j, hgm j⟩)) := by
    refine Prod.ext (map_zero (weightedSpaces hX hG hr hrδ).value) (funext fun j' => ?_)
    by_cases hj : j' = k
    · subst hj
      refine (congrArg (weightedFields hr hrδ).value (Subtype.ext ?_)).trans
        (Pi.single_eq_same (M := fun _ => cylinderSpace.values) j' _).symm
      exact Pi.single_eq_same (M := fun _ => CylinderField) j' _
    · refine (congrArg (weightedFields hr hrδ).value (Subtype.ext ?_)).trans ((map_zero _).trans
        (Pi.single_eq_of_ne (M := fun _ => cylinderSpace.values) hj _).symm)
      exact Pi.single_eq_of_ne (M := fun _ => CylinderField) hj _
  refine ⟨fun i j => ψ' j i, Q, fun i _ => Real.exp (-r * ((σ (e k) : ℤ) * τ i k)) * c i,
    fun i _ => Real.exp (r * ((σ (e k) : ℤ) * τ i k)) / c i, fun j => ⟨_, hgp j⟩, ?_, fun _ => rfl,
    fun i => ⟨fun u w => funext fun j => (hQ i j).map_add u w,
      fun a u => funext fun j => (hQ i j).map_smul a u⟩,
    fun i _ => mul_pos (Real.exp_pos _) (hc i), fun i _ => div_pos (Real.exp_pos _) (hc i),
    fun i _ _ _ => ?_, fun j => ?_,
    fun u x w y hu hy hxy => tendsto_pi_nhds.2 fun j =>
      hQ' j u x ⟨w.1.2 k, w.2.2 k trivial⟩ y hu (congrFun (congrArg Prod.snd hy) k) hxy⟩
  · filter_upwards [hf, eventually_all.2 hψ'] with i hi hi'
    rw [hi, show ψ i = fun j => (ψ' j i).1 from funext hi']
    rfl
  · rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ (hc i).ne', ← Real.exp_add,
      neg_mul, add_neg_cancel, Real.exp_zero]
  · have h4 := hN.tendsto_vector hX hτ hl hG hr hrδ (k := k) (ψ := fun i => c i • ψ' j i)
      (g := ⟨g.ψ j, hgm j⟩) ((hψ j).congr ((hψ' j).mono fun i hi => congrArg (c i • ·) hi))
        (hg j).2.choose_spec
    refine h4.congr fun i => congrArg₂ (· - ·) ?_
      (congrArg (hN.cuts hX (hτ i)).pieces.glueF (hval j).symm)
    rw [map_smul, smul_smul]

include hl in
/-- **Borders that move into an end** become borders on its cylinder. -/
theorem areNear_onPiece {k : Fin n} {f : ι → Border (v.Domain → ℂ) (v.Domain → ℂ)}
    {g : Border CylinderField CylinderField}
    (h : IsNearEnd v (e k) (σ (e k)) (l (e k)) l' (fun i => (σ (e k) : ℤ) * τ i k) f g)
    (hg : ∀ j, IsPeriodicField (g.ψ j) ∧ ∃ D : ℝ, ∀ s t, D < |s| → g.ψ j s t = 0) :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ)) f
      (onPiece (v.Domain → ℂ) k g) := by
  obtain ⟨ψ, Q, h1, h2, h3⟩ := h
  refine hN.areNear_onPiece_of hX hτ hl hG hr hrδ h1 (c := 1) (fun _ => one_pos)
    (fun j => (h2 j).congr (.of_forall fun i => (one_smul ℝ _).symm)) hg (fun i j => ?_)
    fun j u x w y hu hy hxy => ?_
  · obtain ⟨z, A, a, b, A', g1, -⟩ := h3 j
    have e : (fun u : decayingSpace v σ δ => Q i u j) = fun u => A i (u.1 (z i)) :=
      funext fun u => congrFun (g1 i) u
    exact e ▸ ⟨fun u w => map_add (A i) _ _, fun c u => map_smul (A i) _ _⟩
  · simpa only [Pi.one_apply, div_one] using hN.tendsto_form hX hτ hl hG hr hrδ (h3 j) hu hy hxy

end AreNecks

end FarFloer.Taubes
