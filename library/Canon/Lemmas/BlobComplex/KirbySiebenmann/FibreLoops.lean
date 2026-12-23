/-
Loops of the fibre product over pieces of the plane.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreProduct
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PlaneCover
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.FundamentalGroup.SectionCover
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops of the fibre product over pieces of the plane

Let `f : ℝ³ × ℝ² → ℝ²` be the projection off a bounded set, and `φ` a periodic map of the plane that
stretches a square round each lattice point, turns a ring round it inside out, and is small in the
rest of the plane.  The pairs of points with equal values lie over the plane.  This file treats the
parts over the squares, over their boundaries and over the rest of the plane.

## Main definitions

* `KirbySiebenmann.LoopsDieOver π C`: the part over `C` is path connected and its loops die.
* `KirbySiebenmann.IsPlug`: the hypotheses on `φ`.
* `KirbySiebenmann.toPlane f φ`, `KirbySiebenmann.farSection`: the projection to the plane and a
  section.

## Main results

* `KirbySiebenmann.IsPlug.loopsDieOver_disc`: squares.
* `KirbySiebenmann.loopsDieOver_of_le`: where `φ` is large.
* `KirbySiebenmann.loopsDieOver_of_lt`: where `φ` is small.
-/

open Set FundamentalGroup

namespace KirbySiebenmann

/-- The part of a space over the set `C` is path connected, and its loops die in the space. -/
def LoopsDieOver {W T : Type*} [TopologicalSpace W] (π : W → T) (C : Set T) : Prop :=
  IsPathConnected (π ⁻¹' C) ∧
    ∀ (x : W) (γ : Path x x), (∀ t, π (γ t) ∈ C) → γ.Homotopic (Path.refl x)

/-- The part over `C` is parametrised by a space whose loops die. -/
theorem LoopsDieOver.of_section {X W T : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [PathConnectedSpace X] {π : W → T} {C : Set T} (j : C(X, W)) (hj : ∀ x, π (j x) ∈ C)
    (k : C(π ⁻¹' C, X)) (hjk : ∀ q, j (k q) = q)
    (h : ∀ x (g : FundamentalGroup X x), map j x g = 1) : LoopsDieOver π C := by
  refine ⟨?_, fun x γ hγ => homotopic_refl_of_section j k hjk h γ hγ⟩
  convert isPathConnected_range j.continuous using 1
  ext q
  exact ⟨fun hq => ⟨k ⟨q, hq⟩, hjk _⟩, by rintro ⟨x, rfl⟩; exact hj x⟩

/-- A periodic map of the plane with a **plug** at each lattice point: it multiplies a square round
the origin by `s`, turns a ring inside out, and is smaller than `ε` in the rest of the cell. -/
structure IsPlug (φ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (r : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)) (a b s q ε : ℝ) : Prop where
  continuous : Continuous φ
  add_intCast : ∀ t (v : Fin 2 → ℤ), φ (t + fun i => (v i : ℝ)) = φ t
  pos : 0 < a
  lt : a < b
  lt_half : b < 1 / 2
  scale_pos : 0 < s
  eq_smul : ∀ t, ‖t‖ ≤ a → φ t = s • t
  ring_eq : ∀ t ∈ r.source, r t = φ t
  source_eq : r.source = {t | ‖t‖ ∈ Ioo a b}
  target_eq : r.target = {z | ‖z‖ ∈ Ioo q (s * a)}
  norm_lt : ∀ t : Fin 2 → ℝ, (∃ i, b ≤ |t i - round (t i)|) → ‖φ t‖ < ε

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}
  {r : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)} {a b s q ε R : ℝ}

/-- Far out a flat projection is the projection. -/
theorem IsFlatProjection.exists_norm_lt_iff (hf : IsFlatProjection f) :
    ∃ R > 0, (∀ M ≥ R, ∀ u, ‖f u‖ < M ↔ ‖u.2‖ < M) ∧ ∀ u, R ≤ ‖f u‖ ∨ R ≤ ‖u.2‖ → f u = u.2 := by
  obtain ⟨R, hR⟩ := hf.exists_eq
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) 1).prod
    (isCompact_closedBall (0 : Fin 2 → ℝ) R)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
  have h1 := le_max_left (max R B) 0
  have h2 := le_max_right (max R B) 0
  have key : ∀ u, f u = u.2 ∨
      ‖f u‖ < max (max R B) 0 + 1 ∧ ‖u.2‖ < max (max R B) 0 + 1 := fun u => by
    by_cases h : (∃ i, 1 ≤ |u.1 i|) ∨ R ≤ ‖u.2‖
    · exact .inl (hR u.1 u.2 h)
    · push Not at h
      have h3 := hB u ⟨by
        simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (h.1 i).le,
        by simpa using h.2.le⟩
      exact .inr ⟨by linarith [le_max_right R B], by linarith [le_max_left R B, h.2]⟩
  refine ⟨max (max R B) 0 + 1, by linarith, fun M hM u => ?_, fun u hu => ?_⟩
  · rcases key u with h | h
    · rw [h]
    · exact iff_of_true (h.1.trans_le hM) (h.2.trans_le hM)
  · exact (key u).resolve_right fun h => hu.elim h.1.not_ge h.2.not_ge

/-- The second point of a pair with equal values. -/
def toPlane (f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) (φ : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (q : {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}) : Fin 2 → ℝ := q.1.2

/-- The map is periodic. -/
theorem IsPlug.sub_intCast (hφ : IsPlug φ r a b s q ε) (t : Fin 2 → ℝ) (v : Fin 2 → ℤ) :
    φ (t - fun i => (v i : ℝ)) = φ t := by
  rw [← hφ.add_intCast _ v, sub_add_cancel]

/-- **The part over a square round a lattice point.** -/
theorem IsPlug.loopsDieOver_disc (hφ : IsPlug φ r a b s q ε) (hf : Continuous f)
    (hM : ∀ u, ‖f u‖ < s * a ↔ ‖u.2‖ < s * a) (v : Fin 2 → ℤ) :
    LoopsDieOver (toPlane f φ) {t | ‖t - fun i => (v i : ℝ)‖ < a} := by
  have hs := hφ.scale_pos
  have hφ' : ∀ t : Fin 2 → ℝ, ‖t - fun i => (v i : ℝ)‖ < a →
      φ t = s • (t - fun i => (v i : ℝ)) := fun t ht => by
    rw [← hφ.sub_intCast t v, hφ.eq_smul _ ht.le]
  have hX : Convex ℝ {u : (Fin 3 → ℝ) × (Fin 2 → ℝ) | ‖f u‖ < s * a} := by
    simp_rw [hM, ← mem_ball_zero_iff]
    exact (convex_ball _ _).linear_preimage (LinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
  have := hX.contractibleSpace ⟨(0, 0), by simpa [hM] using mul_pos hs hφ.pos⟩
  have hn' : ∀ z : Fin 2 → ℝ, ‖z‖ < s * a ↔ ‖s⁻¹ • z‖ < a := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
  have hw : ∀ z : Fin 2 → ℝ, ‖z‖ < s * a → φ ((fun i => (v i : ℝ)) + s⁻¹ • z) = z := fun z hz => by
    rw [hφ' _ (by rwa [add_sub_cancel_left, ← hn']), add_sub_cancel_left, smul_inv_smul₀ hs.ne']
  have hq (q : toPlane f φ ⁻¹' {t | ‖t - fun i => (v i : ℝ)‖ < a}) :
      f q.1.1.1 = s • (q.1.1.2 - fun i => (v i : ℝ)) := q.1.2.trans (hφ' _ q.2)
  refine .of_section (X := {u : (Fin 3 → ℝ) × (Fin 2 → ℝ) | ‖f u‖ < s * a})
    ⟨fun u => ⟨(u.1, (fun i => (v i : ℝ)) + s⁻¹ • f u), (hw _ u.2).symm⟩, ?_⟩ (fun u => ?_)
    ⟨fun q => ⟨q.1.1.1, ?_⟩, ?_⟩ (fun q => ?_) fun x g => by rw [Subsingleton.elim g 1, map_one]
  · fun_prop
  · rw [mem_ofPred_eq, toPlane, ContinuousMap.coe_mk, add_sub_cancel_left, ← hn']
    exact u.2
  · rw [mem_ofPred_eq, hq, hn', inv_smul_smul₀ hs.ne']
    exact q.2
  · fun_prop
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp [hq, inv_smul_smul₀ hs.ne']

/-- The section far out. -/
def farSection (h : ∀ z, f (1, z) = z) (hφ : Continuous φ) :
    C(Fin 2 → ℝ, {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}) :=
  ⟨fun t => ⟨((1, φ t), t), h _⟩, by fun_prop⟩

/-- Maps through the section are null-homotopic. -/
theorem nullhomotopic_farSection_comp {X : Type*} [TopologicalSpace X] (h : ∀ z, f (1, z) = z)
    (hφ : Continuous φ) (e : C(X, Fin 2 → ℝ)) : ((farSection h hφ).comp e).Nullhomotopic :=
  ((id_nullhomotopic (Fin 2 → ℝ)).comp_left e).comp_right _

/-- **The part over a path connected set where `φ` is large.** -/
theorem loopsDieOver_of_le (h : ∀ z, f (1, z) = z) (hφ : Continuous φ)
    (hR : ∀ u, R ≤ ‖f u‖ ∨ R ≤ ‖u.2‖ → f u = u.2) {C : Set (Fin 2 → ℝ)} (hC : IsPathConnected C)
    (hC' : ∀ t ∈ C, R ≤ ‖φ t‖) : LoopsDieOver (toPlane f φ) C := by
  have := isPathConnected_iff_pathConnectedSpace.1 hC
  obtain ⟨t₀⟩ : Nonempty C := inferInstance
  have hz (q : toPlane f φ ⁻¹' C) : q.1.1.1.2 = φ q.1.1.2 :=
    (hR _ (.inl (q.1.2.symm ▸ hC' _ q.2))).symm.trans q.1.2
  refine .of_section (X := (Fin 3 → ℝ) × C)
    ⟨fun x => ⟨((x.1, φ x.2), x.2), hR _ (.inr (hC' _ x.2.2))⟩, ?_⟩ (fun x => x.2.2)
    ⟨fun q => (q.1.1.1.1, ⟨q.1.1.2, q.2⟩), ?_⟩ (fun q => ?_) fun x g => ?_
  · fun_prop
  · fun_prop
  · exact Subtype.ext (Prod.ext (Prod.ext rfl (hz q).symm) rfl)
  · refine map_eq_one_of_graph _ (.const _ 1) t₀ (fun g => ?_) (fun g => ?_) x g
    · rw [Subsingleton.elim g 1, map_one]
    · exact map_eq_one_of_nullhomotopic _ (nullhomotopic_farSection_comp h hφ
        ⟨Subtype.val, continuous_subtype_val⟩) _ _

/-- **The part over a path connected set where `φ` is small**, if its fibres die. -/
theorem loopsDieOver_of_lt (h : ∀ z, f (1, z) = z) (hφ : Continuous φ)
    [PathConnectedSpace {x | f x = 0}]
    (e : {x | f x = 0} × Metric.ball (0 : Fin 2 → ℝ) ε ≃ₜ {x | ‖f x‖ < ε})
    (he : ∀ p, f (e p) = p.2) {C D : Set (Fin 2 → ℝ)} (hC : IsPathConnected C)
    (hC' : ∀ t ∈ C, ‖φ t‖ < ε) (hD : LoopsDieOver (toPlane f φ) D) (hCD : (C ∩ D).Nonempty) :
    LoopsDieOver (toPlane f φ) C := by
  have := isPathConnected_iff_pathConnectedSpace.1 hC
  obtain ⟨t₀, ht₀, ht₀'⟩ := hCD
  let z : C(C, Metric.ball (0 : Fin 2 → ℝ) ε) :=
    ⟨fun t => ⟨φ t, by simpa using hC' t t.2⟩, by fun_prop⟩
  let j : C({x | f x = 0} × C, {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}) :=
    ⟨fun x => ⟨(e (x.1, z x.2), x.2), he _⟩, by fun_prop⟩
  have hq (q : toPlane f φ ⁻¹' C) : ‖f q.1.1.1‖ < ε := q.1.2.symm ▸ hC' _ q.2
  let k : C(toPlane f φ ⁻¹' C, {x | f x = 0} × C) :=
    ⟨fun q => ((e.symm ⟨q.1.1.1, hq q⟩).1, ⟨q.1.1.2, q.2⟩), by fun_prop⟩
  have hez (t : C) (u) (hu : ‖f u‖ < ε) (hut : f u = φ t) :
      (e ((e.symm ⟨u, hu⟩).1, z t) : (Fin 3 → ℝ) × (Fin 2 → ℝ)) = u := by
    have h1 : z t = (e.symm ⟨u, hu⟩).2 := by
      refine Subtype.ext (Eq.trans ?_ (he _))
      rw [e.apply_symm_apply]
      exact hut.symm
    rw [h1, Prod.mk.eta, e.apply_symm_apply]
  refine .of_section j (fun x => x.2.2) k
    (fun q => Subtype.ext (Prod.ext (hez _ _ (hq q) q.1.2) rfl)) fun x g => ?_
  have hu (t : C) : ‖f (1, φ t)‖ < ε := by
    rw [h]
    exact hC' t t.2
  refine map_eq_one_of_graph j ⟨fun t => (e.symm ⟨(1, φ t), hu t⟩).1, by fun_prop⟩ ⟨t₀, ht₀⟩
    (fun g => ?_) (fun g => ?_) x g
  · induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact Path.Homotopic.Quotient.eq.2 (hD.2 _ (γ.map (j.comp (sliceLeft _)).continuous)
      fun _ => ht₀')
  · refine map_eq_one_of_nullhomotopic _ ?_ _ _
    convert nullhomotopic_farSection_comp h hφ ⟨((↑) : C → _), continuous_subtype_val⟩
    exact ContinuousMap.ext fun t => Subtype.ext (Prod.ext (hez t _ (hu t) (h _)) rfl)

/-- The map is small a little beyond the rings. -/
theorem IsPlug.exists_outer (hφ : IsPlug φ r a b s q ε) : ∃ c ∈ Ico a b,
    ∀ t : Fin 2 → ℝ, (∃ i, c < |t i - round (t i)|) → ‖φ t‖ < ε := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_forall_ring (isOpen_lt hφ.continuous.norm continuous_const)
    (hφ.pos.trans hφ.lt) fun t ht => hφ.norm_lt t <| by
      by_contra! h
      have h1 : ∀ i, round (t i) = 0 := fun i => round_eq_of_abs_sub_lt <| by
        simpa using ((norm_le_pi_norm t i).trans ht.le).trans_lt hφ.lt_half
      refine ht.not_lt ((pi_norm_lt_iff (hφ.pos.trans hφ.lt)).2 fun i => ?_)
      simpa [h1] using h i
  refine ⟨max a (b - δ), ⟨le_max_left _ _, max_lt hφ.lt (sub_lt_self _ hδ.1)⟩, fun t ⟨i, hi⟩ => ?_⟩
  by_cases h : ∃ i, b ≤ |t i - round (t i)|
  · exact hφ.norm_lt t h
  push Not at h
  rw [← hφ.sub_intCast t fun i => round (t i)]
  exact hδ' _ ⟨((le_max_right _ _).trans_lt hi).trans_le
    (norm_le_pi_norm (t - fun i => (round (t i) : ℝ)) i),
    ((pi_norm_lt_iff (hφ.pos.trans hφ.lt)).2 h).trans (lt_add_of_pos_right _ hδ.1)⟩

end KirbySiebenmann
