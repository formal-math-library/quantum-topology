import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Directions
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegSquare

/-!
# Discs in which the edges from the marked points run straight up

Round the marked points of a cell decomposition there are disjoint discs in which the edges from
the marked points run straight up from the centre. The string nets with marked points depend on the
beginnings of these edges only, so they may be taken for the straight rays in such discs.

## Main results

* `BordismPresentation.StringNets.exists_straightDiscs`: the discs.
* `BordismPresentation.StringNets.exists_markedSpace_equiv`: arcs that begin in the same way give
  the same string nets.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u a b t

section Discs

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A disc round a marked point, in a given neighbourhood, in which the edge runs straight up. -/
theorem exists_straightDisc (Δ : CellDecomposition σ M base) {Φ : Set F} (f : Φ) {O : Set S}
    (hO : O ∈ nhds (Δ.point (M.vert (base.1 f)))) :
    ∃ h : ℂ → S, IsEmbeddedDisc σ univ h ∧ MapsTo h unitSquare O ∧
      h squareCentre = markedArc Δ f 0 ∧
      ∃ q ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, markedArc Δ f (q * t) = h ⟨1 / 2, (1 + t) / 2⟩ := by
  obtain ⟨h, time, place, τ, q, H, hm⟩ := exists_isLegSquare Δ f hO
  obtain ⟨m, hτ⟩ := H.leg_time
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
    have h3 : (m.1 : ℝ) ≤ 3 := mod_cast Nat.le_of_lt_succ m.2
    exact ⟨by linarith [hτ.1, (Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)], by linarith [hτ.2]⟩
  have hv : rim τ - squareCentre ≠ 0 := fun e =>
    (rim_mem hτ').2 (sub_eq_zero.1 e ▸ squareCentre_mem)
  have hb : ‖rim τ - squareCentre‖ < 2 := by
    simpa [dist_eq_norm] using unitSquare_subset_ball (rim_mem hτ').1
  let d : ℂ := -(1 / 4 : ℝ) • (Complex.I * (rim τ - squareCentre))
  have hd : d ≠ 0 := by simp [d, hv]
  have hdn : ‖d‖ < 1 / 2 := by
    simp only [d, norm_smul, norm_mul, Complex.norm_I, one_mul]
    norm_num
    linarith
  let A := similarity d (squareCentre - d * squareCentre)
  have hA : ∀ z, A z = squareCentre + d * (z - squareCentre) := fun z => by
    simp only [A, similarity_apply]; ring
  have hAm : MapsTo A unitSquare (Metric.ball squareCentre 2) := fun z hz => by
    have := unitSquare_subset_ball hz
    rw [Metric.mem_ball, dist_eq_norm] at this ⊢
    rw [hA, add_sub_cancel_left, norm_mul]
    nlinarith [norm_nonneg d, norm_nonneg (z - squareCentre)]
  refine ⟨h ∘ A, H.disc_comp A (det_similarity_linear_pos hd _) hAm,
    fun z hz => hm (Metric.ball_subset_closedBall (hAm hz)), ?_, q / 8, ?_, fun t ht => ?_⟩
  · rw [Function.comp_apply, hA, sub_self, mul_zero, add_zero, H.centre, markedArc_zero]
  · exact ⟨by linarith [H.leg_place.1], by linarith [H.leg_place.2]⟩
  · have h8 := H.leg (t / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show q / 8 * t = q * (t / 8) by ring, h8, Function.comp_apply, hA]
    congr 1
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    congr 1
    have hz : (⟨1 / 2, (1 + t) / 2⟩ : ℂ) - squareCentre = (t / 2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [hz]
    simp only [d, Complex.real_smul]
    have hI := Complex.I_mul_I
    push_cast
    linear_combination (1 / 8 * t * (rim τ - squareCentre) : ℂ) * hI

/-- **Disjoint discs round the marked points, in which the edges from them run straight up.** -/
theorem exists_straightDiscs (Δ : CellDecomposition σ M base) {Φ : Set F}
    (hΦ : Function.Injective fun f : Φ => M.vert (base.1 f)) :
    ∃ h : Φ → ℂ → S, (∀ f, IsEmbeddedDisc σ univ (h f)) ∧
      (Pairwise fun f g => Disjoint (h f '' unitSquare) (h g '' unitSquare)) ∧
      (∀ f, h f squareCentre = markedArc Δ f 0) ∧
      ∀ f, SameStart (markedArc Δ f) fun t => h f ⟨1 / 2, (1 + t) / 2⟩ := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨U, hU, hd⟩ := (finite_range Δ.point).t2_separation
  choose h hh hm hc q hq ha using fun f : Φ => exists_straightDisc Δ f
    ((hU (Δ.point (M.vert (base.1 f)))).2.mem_nhds (hU _).1)
  refine ⟨h, hh, fun f g hfg => ?_, hc, fun f => SameStart.symm (SameStart.of_time
    ⟨1, ⟨one_pos, le_rfl⟩, fun t => q f * t, mul_zero _, ?_, ?_, ?_, ha f⟩)⟩
  · exact (hd (mem_range_self _) (mem_range_self _) (Δ.point_injective.ne (hΦ.ne hfg))).mono
      (hm f).image_subset (hm g).image_subset
  · exact fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy (hq f).1
  · exact (continuous_const.mul continuous_id).continuousOn
  · exact fun t ht => ⟨mul_nonneg (hq f).1.le ht.1, by nlinarith [(hq f).1, (hq f).2, ht.1, ht.2]⟩

end Discs

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  (σ : SurfaceOrientation S) {A : Type a} {B : Type b} {v : A → ℝ → S} {V : A → C}
  {v' : B → ℝ → S} {V' : B → C} {P P' : Set S}

/-- **Arcs that begin in the same way give the same string nets with marked points.** -/
theorem exists_markedSpace_equiv (hP : P = P') (α : A ≃ B)
    (hv : ∀ a, SameStart (v a) (v' (α a)) ∧ V' (α a) = V a) :
    ∃ T : MarkedSpace k σ P v V ≃ₗ[k] MarkedSpace k σ P' v' V',
      ∀ (G : MarkedGraph σ P v V) (G' : MarkedGraph σ P' v' V'), G'.1 = G.1 →
        T (markedMk k G) = markedMk k G' := by
  subst hP
  have hv' : ∀ b, SameStart (v (α.symm b)) (v' b) ∧ V' b = V (α.symm b) := fun b => by
    simpa using hv (α.symm b)
  let e : MarkedGraph σ P v V ≃ MarkedGraph σ P v' V' := Equiv.subtypeEquivRight fun G =>
    ⟨fun hG => hG.of_sameStart (fun a => ⟨_, hv a⟩) fun b => ⟨_, hv' b⟩,
      fun hG => hG.of_sameStart (fun b => ⟨_, (hv' b).1.symm, (hv' b).2.symm⟩)
        fun a => ⟨_, (hv a).1.symm, (hv a).2.symm⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ (Finsupp.domLCongr e) ?_, fun G G' hG => ?_⟩
  · refine (Submodule.map_span _ _).trans (congrArg _ (subset_antisymm ?_ ?_))
    · rintro _ ⟨_, ⟨n, x, G, L, g, y, hd, hy, ha, h0, rfl⟩, rfl⟩
      exact ⟨n, x, fun i => e (G i), L, g, y, hd, hy, ha, h0, by simp⟩
    · rintro _ ⟨n, x, G, L, g, y, hd, hy, ha, h0, rfl⟩
      exact ⟨_, ⟨n, x, fun i => e.symm (G i), L, g, y, hd, hy, ha, h0, rfl⟩, by simp⟩
  · obtain rfl : G' = e G := Subtype.ext hG
    exact congrArg Submodule.Quotient.mk (Finsupp.domLCongr_single e G 1)

end BordismPresentation.StringNets
