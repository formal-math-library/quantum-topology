/-
Nondegenerate Reeb chords are the transverse double points of the Lagrangian projection.
-/
import Canon.Lemmas.Checks.KnotContact.MorseIndex
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone

/-!
# Nondegenerate chords and the Lagrangian projection

The Lagrangian projection of the unit cotangent bundle of `ℝ³` collapses the orbits of the Reeb
flow, which are the oriented lines. The distinct points of a Legendrian link with the same image
are the two ends of a Reeb chord. Where the image of the unit conormal lift of a knot, or of its
union with the fibre over a point off the knot, crosses itself, the two sheets are transverse
exactly when the chord is nondegenerate.

## Main definitions

* `Checks.LagrangianProjection.projection`: the projection.
* `Checks.LagrangianProjection.HasTransverseDoublePoints L`: the two sheets of the image of `L` at a
  double point have no common tangent vector.

## Main results

* `Checks.LagrangianProjection.projection_eq_iff`: its fibres are the Reeb orbits.
* `Checks.LagrangianProjection.hasMorseChords_iff`,
  `Checks.LagrangianProjection.hasMorseLinkChords_iff`: nondegenerate chords are
  transverse double points.
-/

open Set Filter Topology
open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Checks.LagrangianProjection

open KnotContact ReebChordIndex

/-- The Lagrangian projection: a unit covector goes to the oriented line in its direction, given by
its direction and its point closest to the origin. -/
def projection (x : Phase) : Phase :=
  (x.1 - ⟪x.1, x.2⟫ • x.2, x.2)

/-- Two unit covectors have the same projection exactly when they lie on one orbit of the Reeb
flow. -/
theorem projection_eq_iff {x y : Phase} (hx : ‖x.2‖ = 1) :
    projection x = projection y ↔ ∃ τ : ℝ, y = reebFlow τ x := by
  obtain ⟨q, u⟩ := x
  obtain ⟨q', u'⟩ := y
  constructor
  · intro h
    obtain ⟨h1, rfl⟩ : q - ⟪q, u⟫ • u = q' - ⟪q', u'⟫ • u' ∧ u = u' := Prod.mk.inj h
    refine ⟨⟪q', u⟫ - ⟪q, u⟫, Prod.ext ?_ rfl⟩
    change q' = q + (⟪q', u⟫ - ⟪q, u⟫) • u
    rw [sub_smul, ← add_sub_assoc, add_sub_right_comm, h1, sub_add_cancel]
  · rintro ⟨τ, h⟩
    obtain ⟨rfl, rfl⟩ : q' = q + τ • u ∧ u' = u := Prod.mk.inj h
    have huu : ⟪u', u'⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖u'‖ = 1 from hx, one_pow]
    refine Prod.ext ?_ rfl
    change q - ⟪q, u'⟫ • u' = q + τ • u' - ⟪q + τ • u', u'⟫ • u'
    rw [inner_add_left, real_inner_smul_left, huu, mul_one, add_smul]
    abel

/-- The differential of the Lagrangian projection. -/
theorem fderiv_projection (x v : Phase) : fderiv ℝ projection x v =
    (v.1 - ((⟪v.1, x.2⟫ + ⟪x.1, v.2⟫) • x.2 + ⟪x.1, x.2⟫ • v.2), v.2) := by
  have h1 : HasFDerivAt (fun x : Phase => x.1) (.fst ℝ Space Space) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : Phase => x.2) (.snd ℝ Space Space) x := hasFDerivAt_snd
  have h : HasFDerivAt projection _ x := (h1.sub ((h1.inner ℝ h2).smul h2)).prodMk h2
  rw [h.fderiv]
  simp [add_comm]

/-- The double points of the Lagrangian projection of a set are transverse: the images of the two
tangent spaces have only zero in common, and the projection is injective on each of them. -/
def HasTransverseDoublePoints (L : Set Phase) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → projection x = projection y →
    ∀ v ∈ tangentConeAt ℝ L x, ∀ w ∈ tangentConeAt ℝ L y,
      fderiv ℝ projection x v = fderiv ℝ projection y w → v = 0 ∧ w = 0

section TangentCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L : Set E} {x v : E}

/-- The velocity of a curve in a set is tangent to it. -/
theorem mem_tangentConeAt_of_hasDerivAt {c : ℝ → E} (hc : HasDerivAt c v 0) (h0 : c 0 = x)
    (hL : ∀ᶠ t in 𝓝 0, c t ∈ L) : v ∈ tangentConeAt ℝ L x := by
  have h := (hc.hasFDerivAt.hasFDerivWithinAt (s := c ⁻¹' L)).mapsTo_tangent_cone
    ((tangentConeAt_of_mem_nhds (𝕜 := ℝ) hL).symm ▸ mem_univ (1 : ℝ))
  rw [h0] at h
  exact tangentConeAt_mono (image_preimage_subset c L) (by simpa using h)

/-- The derivative of a function that is constant on a set vanishes on its tangent vectors. -/
theorem apply_eq_zero {f : E → F} {f' : E →L[ℝ] F} (hf : HasFDerivAt f f' x)
    (h : ∀ᶠ y in 𝓝[L] x, f y = f x) (hv : v ∈ tangentConeAt ℝ L x) : f' v = 0 :=
  hf.hasFDerivWithinAt.unique_on ((hasFDerivWithinAt_const (f x) x L).congr_of_eventuallyEq h rfl)
    hv

/-- Another closed set does not change the tangent vectors at a point off it. -/
theorem tangentConeAt_union {B : Set E} (hB : x ∉ closure B) :
    tangentConeAt ℝ (L ∪ B) x = tangentConeAt ℝ L x := by
  refine tangentConeAt_congr ?_
  rw [nhdsWithin_union, not_neBot.1 fun h => hB (mem_closure_iff_nhdsWithin_neBot.2 h), sup_bot_eq]

end TangentCone

/-- A curve of covectors that begins at a unit one, normal to its velocity, keeps its velocity when
it is scaled to unit length. -/
theorem hasDerivAt_normalize {P : ℝ → Space} {u w : Space} (hP : HasDerivAt P w 0) (h0 : P 0 = u)
    (hu : ‖u‖ = 1) (hw : ⟪u, w⟫ = 0) : HasDerivAt (fun r => ‖P r‖⁻¹ • P r) w 0 := by
  simp only [norm_eq_sqrt_real_inner]
  refine ((((hP.inner ℝ hP).sqrt (by simp [h0, hu])).inv (by simp [h0, hu])).smul hP).congr_deriv ?_
  simp [h0, hu, hw, real_inner_comm]

variable {K : SpaceKnot} {p : Space}

/-- The tangent vectors of the unit conormal lift. -/
theorem mem_tangentConeAt_unitConormal {s : ℝ} {u : Space} (hu : ‖u‖ = 1)
    (hs : ⟪u, deriv (K 0) s⟫ = 0) {v : Phase} :
    v ∈ tangentConeAt ℝ (unitConormal K) (K 0 s, u) ↔ ∃ a : ℝ, v.1 = a • deriv (K 0) s ∧
      ⟪u, v.2⟫ = 0 ∧ ⟪v.2, deriv (K 0) s⟫ + a * ⟪u, deriv (deriv (K 0)) s⟫ = 0 := by
  have hK (u : ℝ) : HasDerivAt (K 0) (deriv (K 0) u) u :=
    ((K.contDiff 0).differentiable (by simp) u).hasDerivAt
  have hK' (u : ℝ) : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) u) u :=
    ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp) u).hasDerivAt
  constructor
  · intro hv
    obtain ⟨σ, U, hU, hsU, hσ, hσs, -, hσK⟩ := Compactness.exists_smooth_parameter K s
    have h1 : HasFDerivAt (fun x : Phase => x.1) (.fst ℝ Space Space) (K 0 s, u) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : Phase => x.2) (.snd ℝ Space Space) (K 0 s, u) := hasFDerivAt_snd
    have h3 : HasFDerivAt (fun x : Phase => σ x.1) ((fderiv ℝ σ (K 0 s)).comp (.fst ℝ Space Space))
        (K 0 s, u) :=
      ((hσ.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasFDerivAt.comp (K 0 s, u) h1
    have hnear : ∀ᶠ x : Phase in 𝓝[unitConormal K] (K 0 s, u), K 0 (σ x.1) = x.1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_fst).mem_nhds hsU),
        self_mem_nhdsWithin] with x hx hxL
      obtain ⟨s', hs', -⟩ := hxL
      exact hσK _ hx ⟨s', hs'⟩
    have e1 := apply_eq_zero (h1.sub ((hK _).hasFDerivAt.comp _ h3)) (by
      filter_upwards [hnear] with x hx
      simp [hx, hσs]) hv
    have e2 := apply_eq_zero (h2.inner ℝ h2) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨-, -, hx, -⟩ := hx
      simp [hx, hu]) hv
    have e3 := apply_eq_zero (h2.inner ℝ ((hK' _).hasFDerivAt.comp _ h3)) (by
      filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxL
      simp [inner_deriv_eq_zero hxL hx, hσs, hs]) hv
    refine ⟨fderiv ℝ σ (K 0 s) v.1, ?_, ?_, ?_⟩
    · simpa [sub_eq_zero, hσs] using e1
    · simpa [real_inner_comm, ← two_mul] using e2
    · simpa [hσs, real_inner_smul_right, add_comm] using e3
  · rintro ⟨a, h1, h2, h3⟩
    set T : ℝ → Space := fun r => deriv (K 0) (s + r * a)
    have hT : HasDerivAt T (a • deriv (deriv (K 0)) (s + 0 * a)) 0 :=
      (hK' _).scomp 0 (hasDerivAt_line s a 0)
    have hT0 : T 0 = deriv (K 0) s := by simp [T]
    have hTT (r : ℝ) : ⟪T r, T r⟫ ≠ 0 := inner_self_ne_zero.2 (K.deriv_ne_zero 0 _)
    have hw : HasDerivAt (fun r : ℝ => u + r • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add u
    set P : ℝ → Space := fun r => u + r • v.2 - (⟪u + r • v.2, T r⟫ / ⟪T r, T r⟫) • T r
    have hPT (r : ℝ) : ⟪P r, T r⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ (hTT r), sub_self]
    have hP0 : P 0 = u := by simp [P, hT0, hs]
    have hP : HasDerivAt P v.2 0 := by
      refine (hw.sub (((hw.inner ℝ hT).div (hT.inner ℝ hT) (hTT 0)).smul hT)).congr_deriv ?_
      simp [hT0, hs, real_inner_smul_right, add_comm _ ⟪v.2, _⟫, h3]
    have hq : HasDerivAt (fun r => K 0 (s + r * a)) (a • deriv (K 0) (s + 0 * a)) 0 :=
      (hK _).scomp 0 (hasDerivAt_line s a 0)
    rw [show v = (a • deriv (K 0) (s + 0 * a), v.2) from
      Prod.ext (h1.trans (by rw [zero_mul, add_zero])) rfl]
    refine mem_tangentConeAt_of_hasDerivAt (hq.prodMk (hasDerivAt_normalize hP hP0 hu h2))
      (by simp [hP0, hu]) ?_
    filter_upwards [hP.continuousAt.norm.eventually_ne (by simp [hP0, hu] : ‖P 0‖ ≠ 0)] with r hr
    exact ⟨s + r * a, rfl, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr],
      (real_inner_smul_left _ _ _).trans (by rw [hPT, mul_zero])⟩

/-- The tangent vectors of a unit fibre. -/
theorem mem_tangentConeAt_unitFibre {u : Space} (hu : ‖u‖ = 1) {v : Phase} :
    v ∈ tangentConeAt ℝ (unitFibre p) (p, u) ↔ v.1 = 0 ∧ ⟪u, v.2⟫ = 0 := by
  constructor
  · intro hv
    have h1 : HasFDerivAt (fun x : Phase => x.1) (.fst ℝ Space Space) (p, u) := hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : Phase => x.2) (.snd ℝ Space Space) (p, u) := hasFDerivAt_snd
    have e1 := apply_eq_zero h1 (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx.1) hv
    have e2 := apply_eq_zero (h2.inner ℝ h2) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [hx.2, hu]) hv
    exact ⟨e1, by simpa [real_inner_comm, ← two_mul] using e2⟩
  · rintro ⟨h1, h2⟩
    have hP : HasDerivAt (fun r : ℝ => u + r • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add u
    rw [show v = (0, v.2) from Prod.ext h1 rfl]
    refine mem_tangentConeAt_of_hasDerivAt ((hasDerivAt_const 0 p).prodMk
      (hasDerivAt_normalize hP (by simp) hu h2)) (by simp [hu]) ?_
    filter_upwards [hP.continuousAt.norm.eventually_ne
      (by simp [hu] : ‖u + (0 : ℝ) • v.2‖ ≠ 0)] with r hr
    exact ⟨rfl, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]⟩

/-- At the two ends of a segment of the Reeb flow the images of two vectors agree exactly when the
vectors differ by the spreading of the lines over the segment. -/
theorem fderiv_projection_eq_iff {q u : Space} {ℓ : ℝ} (hu : ‖u‖ = 1) {v w : Phase}
    (hv : ⟪u, v.2⟫ = 0) (hv1 : ⟪v.1, u⟫ = 0) (hw1 : ⟪w.1, u⟫ = 0) :
    fderiv ℝ projection (q, u) v = fderiv ℝ projection (q + ℓ • u, u) w ↔
      v.2 = w.2 ∧ ℓ • v.2 = w.1 - v.1 := by
  rw [fderiv_projection, fderiv_projection, Prod.ext_iff, and_comm]
  refine and_congr_right fun h => ?_
  have h' : v.2 = w.2 := h
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [hv1, hw1, ← h', inner_add_left, real_inner_smul_left, hv, huu, mul_zero, add_zero,
    zero_add, mul_one, add_smul]
  constructor
  · intro e
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← sub_eq_zero.2 e]
    abel
  · intro e
    rw [← sub_eq_zero, ← sub_eq_zero.2 e]
    abel

/-- The second derivative of half the squared distance at the ends of a chord, in terms of the
equations of the tangent vectors. -/
theorem fderiv_fderiv_of_chord {s t ℓ a b : ℝ} {u w : Space} (h : K 0 t = K 0 s + ℓ • u)
    (hw : ℓ • w = b • deriv (K 0) t - a • deriv (K 0) s) (a' b' : ℝ) :
    fderiv ℝ (fderiv ℝ (halfSqDist K)) (s, t) (a, b) (a', b') =
      ℓ * (b' * (⟪w, deriv (K 0) t⟫ + b * ⟪u, deriv (deriv (K 0)) t⟫) -
        a' * (⟪w, deriv (K 0) s⟫ + a * ⟪u, deriv (deriv (K 0)) s⟫)) := by
  rw [fderiv_fderiv_halfSqDist]
  simp only
  rw [h, sub_add_cancel_left, ← neg_sub (b • deriv (K 0) t), ← hw]
  simp only [inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right]
  ring

/-- **A nondegenerate chord** is a transverse double point of the projection. -/
theorem det_hessian_ne_zero_iff (c : ReebChord K) : c.hessian.det ≠ 0 ↔
    ∀ v ∈ tangentConeAt ℝ (unitConormal K) c.start,
      ∀ w ∈ tangentConeAt ℝ (unitConormal K) c.finish,
        fderiv ℝ projection c.start v = fderiv ℝ projection c.finish w → v = 0 ∧ w = 0 := by
  obtain ⟨s, hs, hu, hsu⟩ := c.start_mem
  obtain ⟨t, ht, -, htu⟩ := c.finish_mem
  have hst : K 0 t = K 0 s + c.length • c.start.2 := by rw [ht, hs]; rfl
  have h1 : c.start = (K 0 s, c.start.2) := Prod.ext hs.symm rfl
  have h2 : c.finish = (K 0 t, c.start.2) := Prod.ext ht.symm rfl
  have hB := fderiv_fderiv_eq c hs ht
  have hiff {v w : Phase} (hv : ⟪c.start.2, v.2⟫ = 0) {a b : ℝ} (hv1 : v.1 = a • deriv (K 0) s)
      (hw1 : w.1 = b • deriv (K 0) t) :
      fderiv ℝ projection c.start v = fderiv ℝ projection c.finish w ↔
        v.2 = w.2 ∧ c.length • v.2 = b • deriv (K 0) t - a • deriv (K 0) s := by
    rw [← hv1, ← hw1, ← fderiv_projection_eq_iff hu hv (q := K 0 s), ← h1, ← hst, ← h2]
    · rw [hv1, real_inner_smul_left, real_inner_comm, hsu, mul_zero]
    · rw [hw1, real_inner_smul_left, real_inner_comm]
      exact (congrArg _ htu).trans (mul_zero _)
  constructor
  · intro hdet v hv w hw hvw
    rw [h1, mem_tangentConeAt_unitConormal hu hsu] at hv
    rw [h2, mem_tangentConeAt_unitConormal hu htu] at hw
    obtain ⟨a, hva, hvu, hvs⟩ := hv
    obtain ⟨b, hwb, hwu, hwt⟩ := hw
    obtain ⟨e, hℓ⟩ := (hiff hvu hva hwb).1 hvw
    have hab : ![a, b] = 0 := by
      by_contra h0
      refine hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨![a, b], h0, funext fun j => ?_⟩)
      rw [← dotProduct_single_one (![a, b] ᵥ* c.hessian) j, ← Matrix.dotProduct_mulVec, ← hB]
      refine (fderiv_fderiv_of_chord hst hℓ _ _).trans ?_
      rw [hvs, e, hwt, mul_zero, mul_zero, sub_zero, mul_zero]
      rfl
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨congrFun hab 0, congrFun hab 1⟩
    have hv2 : v.2 = 0 := (smul_eq_zero.1 (hℓ.trans (by simp))).resolve_left c.length_pos.ne'
    exact ⟨Prod.ext (hva.trans (zero_smul _ _)) hv2, Prod.ext (hwb.trans (zero_smul _ _))
      (e.symm.trans hv2)⟩
  · intro h hdet
    obtain ⟨z, hz, hz0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    set w : Space := c.length⁻¹ • (z 1 • deriv (K 0) t - z 0 • deriv (K 0) s)
    have hℓ : c.length • w = z 1 • deriv (K 0) t - z 0 • deriv (K 0) s :=
      smul_inv_smul₀ c.length_pos.ne' _
    have hz' (x : Fin 2 → ℝ) := (fderiv_fderiv_of_chord hst hℓ (x 0) (x 1)).symm.trans
      ((hB z x).trans (by rw [Matrix.dotProduct_mulVec, hz0, zero_dotProduct]))
    have hs0 : ⟪w, deriv (K 0) s⟫ + z 0 * ⟪c.start.2, deriv (deriv (K 0)) s⟫ = 0 := by
      have h0 := (mul_eq_zero.1 (hz' ![1, 0])).resolve_left c.length_pos.ne'
      rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
      linarith
    have ht0 : ⟪w, deriv (K 0) t⟫ + z 1 * ⟪c.start.2, deriv (deriv (K 0)) t⟫ = 0 := by
      simpa [c.length_pos.ne'] using hz' ![0, 1]
    have hwu : ⟪c.start.2, w⟫ = 0 := by
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hsu,
        show ⟪c.start.2, deriv (K 0) t⟫ = 0 from htu]
      simp
    obtain ⟨e1, e2⟩ := h (z 0 • deriv (K 0) s, w)
      (h1 ▸ (mem_tangentConeAt_unitConormal hu hsu).2 ⟨z 0, rfl, hwu, hs0⟩)
      (z 1 • deriv (K 0) t, w)
      (h2 ▸ (mem_tangentConeAt_unitConormal hu htu).2 ⟨z 1, rfl, hwu, ht0⟩)
      ((hiff hwu rfl rfl).2 ⟨rfl, hℓ⟩)
    refine hz (funext fun i => ?_)
    fin_cases i
    · exact (smul_eq_zero.1 (congrArg Prod.fst e1)).resolve_right (K.deriv_ne_zero 0 s)
    · exact (smul_eq_zero.1 (congrArg Prod.fst e2)).resolve_right (K.deriv_ne_zero 0 t)

/-- The Reeb flow backwards undoes the Reeb flow. -/
theorem reebFlow_neg_reebFlow (τ : ℝ) (x : Phase) : reebFlow (-τ) (reebFlow τ x) = x := by
  simp [reebFlow]

/-- **Nondegenerate chords are transverse double points**: the chords of the unit conormal lift of a
knot are nondegenerate exactly when its Lagrangian projection has transverse double points. -/
theorem hasMorseChords_iff (K : SpaceKnot) :
    HasMorseChords K ↔ HasTransverseDoublePoints (unitConormal K) := by
  have h1 {x : Phase} (hx : x ∈ unitConormal K) : ‖x.2‖ = 1 := by
    obtain ⟨-, -, h, -⟩ := hx
    exact h
  constructor
  · intro h x hx y hy hxy hp v hv w hw hvw
    obtain ⟨τ, rfl⟩ := (projection_eq_iff (h1 hx)).1 hp
    rcases lt_trichotomy τ 0 with hτ | rfl | hτ
    · have hx' := reebFlow_neg_reebFlow τ x
      refine ((det_hessian_ne_zero_iff ⟨_, -τ, neg_pos.2 hτ, hy, hx'.symm ▸ hx⟩).1 (h _) w hw v ?_
        (hvw.symm.trans ?_)).symm
      · change v ∈ tangentConeAt ℝ _ (reebFlow (-τ) (reebFlow τ x))
        rwa [hx']
      · exact congrArg (fun z => fderiv ℝ projection z v) hx'.symm
    · exact absurd (by simp [reebFlow]) hxy
    · exact (det_hessian_ne_zero_iff ⟨x, τ, hτ, hx, hy⟩).1 (h _) v hv w hw hvw
  · refine fun h c => (det_hessian_ne_zero_iff c).2 (h _ c.start_mem _ c.finish_mem (fun e => ?_)
      ((projection_eq_iff (h1 c.start_mem)).2 ⟨_, rfl⟩))
    have h2 : c.length • c.start.2 = 0 := left_eq_add.1 (congrArg Prod.fst e)
    rw [smul_eq_zero, ← norm_eq_zero (a := c.start.2), h1 c.start_mem] at h2
    exact h2.elim c.length_pos.ne' one_ne_zero

/-- A nondegenerate critical point of the distance to a point off the knot is a transverse double
point of the projections of the unit conormal lift and of the fibre. -/
theorem footHessian_ne_zero_iff {s τ : ℝ} {u : Space} (hu : ‖u‖ = 1)
    (hsu : ⟪u, deriv (K 0) s⟫ = 0) (hτ : τ ≠ 0) (hp : p = K 0 s + τ • u) :
    footHessian K p (K 0 s) ≠ 0 ↔ ∀ v ∈ tangentConeAt ℝ (unitConormal K) (K 0 s, u),
      ∀ w ∈ tangentConeAt ℝ (unitFibre p) (p, u),
        fderiv ℝ projection (K 0 s, u) v = fderiv ℝ projection (p, u) w → v = 0 ∧ w = 0 := by
  have hH : footHessian K p (K 0 s) =
      ⟪deriv (K 0) s, deriv (K 0) s⟫ - τ * ⟪u, deriv (deriv (K 0)) s⟫ := by
    rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2, hp, sub_add_cancel_left,
      inner_neg_left, real_inner_smul_left, sub_eq_add_neg]
  have hT := K.deriv_ne_zero 0 s
  have hiff {v w : Phase} (hv : ⟪u, v.2⟫ = 0) {a : ℝ} (hv1 : v.1 = a • deriv (K 0) s)
      (hw1 : w.1 = 0) : fderiv ℝ projection (K 0 s, u) v = fderiv ℝ projection (p, u) w ↔
        v.2 = w.2 ∧ τ • v.2 = -(a • deriv (K 0) s) := by
    rw [hp, fderiv_projection_eq_iff hu hv, hw1, hv1, zero_sub]
    · rw [hv1, real_inner_smul_left, real_inner_comm, hsu, mul_zero]
    · rw [hw1, inner_zero_left]
  constructor
  · intro h v hv w hw hvw
    obtain ⟨a, hva, hvu, hvs⟩ := (mem_tangentConeAt_unitConormal hu hsu).1 hv
    obtain ⟨hw1, -⟩ := (mem_tangentConeAt_unitFibre hu).1 hw
    obtain ⟨e, he⟩ := (hiff hvu hva hw1).1 hvw
    have ha : a * footHessian K p (K 0 s) = 0 := by
      have h1 := congrArg (fun z => ⟪z, deriv (K 0) s⟫) he
      simp only [real_inner_smul_left, inner_neg_left] at h1
      rw [hH]
      linear_combination -τ * hvs + h1
    obtain rfl := (mul_eq_zero.1 ha).resolve_right h
    have hv2 : v.2 = 0 := (smul_eq_zero.1 (he.trans (by simp))).resolve_left hτ
    exact ⟨Prod.ext (hva.trans (zero_smul _ _)) hv2, Prod.ext hw1 (e.symm.trans hv2)⟩
  · intro h h0
    have hwu : ⟪u, -(τ⁻¹ • deriv (K 0) s)⟫ = 0 := by
      rw [inner_neg_right, real_inner_smul_right, hsu, mul_zero, neg_zero]
    refine hT (congrArg Prod.fst (h (deriv (K 0) s, -(τ⁻¹ • deriv (K 0) s))
      ((mem_tangentConeAt_unitConormal hu hsu).2 ⟨1, (one_smul _ _).symm, hwu, ?_⟩)
      (0, -(τ⁻¹ • deriv (K 0) s)) ((mem_tangentConeAt_unitFibre hu).2 ⟨rfl, hwu⟩)
      ((hiff hwu (one_smul _ _).symm rfl).2 ⟨rfl, ?_⟩)).1)
    · rw [hH, sub_eq_zero] at h0
      simp only [inner_neg_left, real_inner_smul_left, h0, one_mul]
      rw [inv_mul_cancel_left₀ hτ, neg_add_cancel]
    · rw [smul_neg, smul_inv_smul₀ hτ, one_smul]

/-- **Nondegenerate chords of the link are transverse double points**: for a point off the knot, the
chords of the link of the unit conormal lift and the fibre over the point are nondegenerate exactly
when its Lagrangian projection has transverse double points. -/
theorem hasMorseLinkChords_iff (hp : ∀ s, K 0 s ≠ p) :
    HasMorseLinkChords K p ↔
      HasTransverseDoublePoints (unitConormal K ∪ unitFibre p) := by
  have hA {x : Phase} (hx : x ∈ unitConormal K) :
      tangentConeAt ℝ (unitConormal K ∪ unitFibre p) x = tangentConeAt ℝ (unitConormal K) x :=
    tangentConeAt_union fun h => by
      obtain ⟨s, hs, -⟩ := hx
      exact hp s (hs.trans (closure_minimal (t := {x : Phase | x.1 = p}) (fun y hy => hy.1)
        (isClosed_eq continuous_fst continuous_const) h))
  have hB {x : Phase} (hx : x ∈ unitFibre p) :
      tangentConeAt ℝ (unitConormal K ∪ unitFibre p) x = tangentConeAt ℝ (unitFibre p) x := by
    rw [union_comm]
    refine tangentConeAt_union fun h => ?_
    have hc : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous
      Real.two_pi_pos.ne' (K.contDiff 0).continuous).isClosed
    have hK : unitConormal K ⊆ {x : Phase | x.1 ∈ range (K 0)} := fun y ⟨s, hs, _⟩ => ⟨s, hs⟩
    obtain ⟨s, hs⟩ := closure_minimal hK (hc.preimage continuous_fst) h
    exact hp s (hs.trans hx.1)
  constructor
  · intro h
    have key {x y : Phase} (hx : x ∈ unitConormal K) (hy : y ∈ unitFibre p)
        (hxy : projection x = projection y) : ∀ v ∈ tangentConeAt ℝ (unitConormal K) x,
          ∀ w ∈ tangentConeAt ℝ (unitFibre p) y,
            fderiv ℝ projection x v = fderiv ℝ projection y w → v = 0 ∧ w = 0 := by
      obtain ⟨q, u⟩ := x
      obtain ⟨s, rfl, hu, hsu⟩ := hx
      obtain ⟨τ, rfl⟩ := (projection_eq_iff hu).1 hxy
      have hpτ : p = K 0 s + τ • u := hy.1.symm
      rw [show reebFlow τ (K 0 s, u) = (p, u) from Prod.ext hy.1 rfl]
      refine (footHessian_ne_zero_iff hu hsu ?_ hpτ).1 (h.mixed s ?_)
      · rintro rfl
        exact hp s (by rw [hpτ, zero_smul, add_zero])
      · rw [hpτ, sub_add_cancel_left, inner_neg_left, real_inner_smul_left,
          show ⟪u, deriv (K 0) s⟫ = 0 from hsu, mul_zero, neg_zero]
    intro x hx y hy hxy hp' v hv w hw hvw
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hasMorseChords_iff K).1 h.pure x hx y hy hxy hp' v ((hA hx).subset hv) w
        ((hA hy).subset hw) hvw
    · exact key hx hy hp' v ((hA hx).subset hv) w ((hB hy).subset hw) hvw
    · exact (key hy hx hp'.symm w ((hA hy).subset hw) v ((hB hx).subset hv) hvw.symm).symm
    · have h2 : (projection x).2 = (projection y).2 := congrArg Prod.snd hp'
      exact absurd (Prod.ext (hx.1.trans hy.1.symm) h2) hxy
  · intro h
    refine ⟨hp, (hasMorseChords_iff K).2 fun x hx y hy hxy hp' v hv w hw hvw =>
      h x (.inl hx) y (.inl hy) hxy hp' v ((hA hx).symm.subset hv) w ((hA hy).symm.subset hw) hvw,
      fun s hs => ?_⟩
    have hn : ‖p - K 0 s‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hp s).symm)
    obtain ⟨u, hu, hsu, hpu⟩ : ∃ u : Space, ‖u‖ = 1 ∧ ⟪u, deriv (K 0) s⟫ = 0 ∧
        p = K 0 s + ‖p - K 0 s‖ • u := by
      refine ⟨‖p - K 0 s‖⁻¹ • (p - K 0 s), ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [real_inner_smul_left, ← neg_sub, inner_neg_left, hs, neg_zero, mul_zero]
      · rw [smul_inv_smul₀ hn, add_sub_cancel]
    have hx : (K 0 s, u) ∈ unitConormal K := ⟨s, rfl, hu, hsu⟩
    have hy : (p, u) ∈ unitFibre p := ⟨rfl, hu⟩
    have hxy : projection (K 0 s, u) = projection (p, u) :=
      (projection_eq_iff (x := (K 0 s, u)) hu).2 ⟨‖p - K 0 s‖, Prod.ext hpu rfl⟩
    exact (footHessian_ne_zero_iff hu hsu hn hpu).2 fun v hv w hw => h _ (.inl hx) _ (.inr hy)
      (fun e => hp s (congrArg Prod.fst e)) hxy v ((hA hx).symm.subset hv) w
      ((hB hy).symm.subset hw)

end Checks.LagrangianProjection
