/-
The defects of the curves near a given one are in a compact set of configurations.
-/
import Canon.Lemmas.BareCurves.Position.Near
import Canon.Lemmas.Manifold.BoundaryTangentFlow

/-!
# Defects near a given curve

Let `u` be a curve without the first `k` defects.  The points of the next defect of the curves near
`u` stay apart from each other, and those that are not on the boundary stay apart from it.  So the
limit of such defects is a defect of `u`, and the curves without the first `k` defects are an open
set.

## Main results

* `BareCurves.eventually_range_mem_defects`: the limits of defects are defects.
* `BareCurves.exists_isCompact_defects`: the defects are in a compact set of configurations.
* `BareCurves.IsMapFamily.eventually_defects_eq_empty`: curves without defects are an open set.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open NearMaps

section Edge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The directions of the boundary converge up to a factor. -/
theorem TendsC1.eventually_edge {κ : Type*} {l : Filter κ} {f' : κ → S → E} {f : S → E}
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f univ) {p : S} {O : Set E} (hO : O ∈ 𝓝 (edgeDeriv E f p)) :
    ∀ᶠ q in l ×ˢ 𝓝 p, q.2 ∈ (𝓡∂ 2).boundary S →
      ∃ c : ℝ, c ≠ 0 ∧ c • edgeDeriv E (f' q.1) q.2 ∈ O := by
  have h1 : Tendsto (fun q : κ × S => (q.1, extChartAt (𝓡∂ 2) p q.2)) (l ×ˢ 𝓝 p)
      (l ×ˢ 𝓝[(extChartAt (𝓡∂ 2) p).target] extChartAt (𝓡∂ 2) p p) := by
    rw [nhdsWithin_extChartAt_target_eq]
    exact tendsto_id.prodMap (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_extChartAt p).tendsto,
      .of_forall fun x => mem_range_self _⟩)
  filter_upwards [h1.eventually ((h.tendsto_mfderiv (mem_univ p)
    (EuclideanSpace.single 1 (1 : ℝ))).eventually hO), tendsto_snd.eventually
      (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p)] with q hq hqs hqb
  have hqc : q.2 ∈ (chartAt (EuclideanHalfSpace 2) p).source := by rwa [← extChartAt_source (𝓡∂ 2)]
  rw [mfderivWithin_extChartAt_symm_eq_tangentCoordChange hqc, (extChartAt (𝓡∂ 2) p).left_inv hqs]
    at hq
  set x := tangentCoordChange (𝓡∂ 2) q.2 p q.2 (EuclideanSpace.single 1 (1 : ℝ)) with hx
  have h0 : x 0 = 0 := tangentCoordChange_apply_zero hqs hqb (by simp)
  have h2 : x = x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [h0]
  have h3 : tangentCoordChange (𝓡∂ 2) p q.2 q.2 x = EuclideanSpace.single 1 (1 : ℝ) := by
    rw [hx, tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hqs⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  rw [h2, map_smul] at h3
  have h4 : x 1 ≠ 0 := fun h => (PiLp.single_eq_zero_iff _ _).not.2 one_ne_zero
    (h3.symm.trans (by rw [h, zero_smul]))
  refine ⟨(x 1)⁻¹, inv_ne_zero h4, ?_⟩
  rw [edgeDeriv, ← map_smul, ← h3, inv_smul_smul₀ h4]
  exact hq

end Edge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- Two points of a defect. -/
private theorem of_mem_defects {k : ℕ} {v : EdgedMaps E S i} {Q : Set S}
    (hQ : Q ∈ defects (E := E) i v.1 k) {p q : S} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) :
    2 ≤ k ∧ v.1 p = v.1 q ∧ (p ∈ (𝓡∂ 2).boundary S ∨ v.1 p ∈ range i ∨ k = 4) := by
  have h1 {a b : S} (h : Q = {a, b}) : p = a ∧ q = b ∨ p = b ∧ q = a := by
    rw [h] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp_all
  match k, hQ with
  | 0, ⟨a, _, ha, _⟩ | 1, ⟨a, ha, _⟩ =>
    rw [ha] at hp hq
    exact (hpq (hp.trans hq.symm)).elim
  | 2, ⟨a, ha, b, hb, hQ, _, hab, _⟩ =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h1 hQ
    exacts [⟨le_rfl, hab, .inl ha⟩, ⟨le_rfl, hab.symm, .inl hb⟩]
  | 3, ⟨a, ha, b, hb, hQ, hab⟩ =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h1 hQ
    exacts [⟨by simp, hab, .inr (.inl (hab ▸ v.2.2 hb))⟩, ⟨by simp, hab.symm, .inl hb⟩]
  | 4, ⟨a, ha, b, hb, hQ, hab, _⟩ =>
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h1 hQ
    exacts [⟨by simp, hab, .inr (.inr rfl)⟩, ⟨by simp, hab.symm, .inr (.inr rfl)⟩]
  | 5, ⟨P, _, hP, hQ, h⟩ =>
    rw [hQ] at hp hq
    obtain ⟨⟨j, rfl⟩, j', rfl⟩ := And.intro hp hq
    exact ⟨by simp, (h j).trans (h j').symm, .inl (hP (mem_range_self j))⟩

/-- A defect has at most three points. -/
private theorem exists_range_eq {k : ℕ} {v : S → X} {Q : Set S} (hQ : Q ∈ defects (E := E) i v k) :
    ∃ m ≤ 3, ∃ P : Fin m → S, Injective P ∧ Q = range P := by
  have h1 : Q.encard ≤ 3 := by
    match k, hQ with
    | 0, ⟨a, _, h, _⟩ | 1, ⟨a, h, _⟩ => simp [h]
    | 2, ⟨a, _, b, _, h, _⟩ | 3, ⟨a, _, b, _, h, _⟩ | 4, ⟨a, _, b, _, h, _⟩ =>
      rw [h]
      exact (encard_insert_le {b} a).trans (by rw [encard_singleton]; norm_num)
    | 5, ⟨P, hP, _, h, _⟩ => simp [h, ← image_univ, hP.encard_image]
  obtain ⟨h2, h3⟩ := encard_le_coe_iff_finite_ncard_le.1 h1
  have := h2.to_subtype
  let e := (Finite.equivFin Q).symm
  exact ⟨Nat.card Q, h3, fun j => e j, Subtype.val_injective.comp e.injective,
    ((e.surjective.range_comp Subtype.val).trans Subtype.range_coe).symm⟩

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [BorderedRiemannSurface S]
  {J₀ : EndoField E X} {u : S → X} (hu : IsMapFamily (fun _ : Fin 0 → ℝ => J₀) i univ fun _ => u)

include hu

/-- Defects of one point near the boundary are on the boundary. -/
private theorem eventually_mem_boundary_of_singleton {k : ℕ}
    (hk : ∀ j < k, defects (E := E) i u j = ∅) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 p, {q.2} ∈ defects (E := E) i q.1.1 k →
      q.2 ∈ (𝓡∂ 2).boundary S := by
  rcases k.eq_zero_or_pos with rfl | h0
  · exact .of_forall fun q ⟨a, ha, hq, _⟩ => (singleton_injective hq).symm ▸ ha
  have h1 : curveDeriv (E := E) u p ≠ 0 := fun h =>
    ((hk 0 h0).symm ▸ notMem_empty {p}) ⟨p, hp, rfl, h⟩
  filter_upwards [eventually_curveDeriv_ne_zero hu h1, eventually_mem_boundary hu hp h1] with
    ⟨v, q⟩ h2 h3 hQ
  have h4 {a b : S} (h : {q} = ({a, b} : Set S)) : a = q ∧ b = q :=
    ⟨h.ge (mem_insert a _), h.ge (mem_insert_of_mem a rfl)⟩
  match k, hQ with
  | 1, ⟨a, ha, h⟩ => exact (h2 ((singleton_injective ha).symm ▸ h)).elim
  | 2, ⟨a, ha, b, _, hQ, _⟩ => exact (h4 hQ).1 ▸ ha
  | 3, ⟨a, _, b, hb, hQ, _⟩ => exact (h4 hQ).2 ▸ hb
  | 4, ⟨a, ha, b, _, hQ, _, h⟩ =>
    obtain ⟨rfl, rfl⟩ := h4 hQ
    obtain ⟨m, hm, _⟩ := h rfl
    exact h3 ⟨m, hm⟩
  | 5, ⟨P, _, hP, hQ, _⟩ => exact hP (hQ.le rfl)

/-- Near a double point on the boundary with two tangents, the double points of the curves near `u`
have two tangents. -/
private theorem eventually_linearIndependent {p q : S} (hpq : u p = u q)
    (h : LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q]) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), r.2.1 ∈ (𝓡∂ 2).boundary S → r.2.2 ∈ (𝓡∂ 2).boundary S →
      r.1.1 r.2.1 = r.1.1 r.2.2 →
        LinearIndependent ℝ ![edgeDeriv E r.1.1 r.2.1, edgeDeriv E r.1.1 r.2.2] := by
  obtain ⟨g, hg, hg'⟩ := exists_contMDiff_mfderiv_eq_id (E' := E) (u p)
  have hgd := hg.mdifferentiable (n := ∞) (by simp)
  have hud := (hu.contMDiff (mem_univ 0)).mdifferentiable (n := ∞) (by simp)
  let D (x : X) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x
  have h1 {v : S → X} (hv : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) v) (p) :
      edgeDeriv E (g ∘ v) p = D (v p) (edgeDeriv E v p) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L (EuclideanSpace.single 1 (1 : ℝ)))
      (mfderiv_comp p (hgd _) (hv p))
  have h2 := (tendsC1_nearMaps hu).comp (hg.of_le (by simp))
    (fun v => v.2.1.mdifferentiable (by simp)) hud
  have h3 : ∀ᶠ x in 𝓝 (edgeDeriv E (g ∘ u) p, edgeDeriv E (g ∘ u) q),
      LinearIndependent ℝ ![x.1, x.2] := by
    refine (isOpen_setOfPred_linearIndependent.preimage (f := fun x : E × E => ![x.1, x.2])
      (by fun_prop)).mem_nhds ?_
    rw [h1 hud, h1 hud, ← hpq, show D (u p) = ContinuousLinearMap.id ℝ E from hg']
    exact h
  obtain ⟨O, hO, O', hO', hOO⟩ := mem_nhds_prod_iff.1 h3
  filter_upwards [(tendsto_fst.prodMk ((continuous_fst.tendsto (p, q)).comp tendsto_snd)).eventually
    (h2.eventually_edge hO), (tendsto_fst.prodMk ((continuous_snd.tendsto (p, q)).comp
      tendsto_snd)).eventually (h2.eventually_edge hO')] with r h4 h5 hr hr' hrr
  obtain ⟨c, hc, h6 : c • edgeDeriv E (g ∘ r.1.1) r.2.1 ∈ O⟩ := h4 hr
  obtain ⟨d, hd, h7 : d • edgeDeriv E (g ∘ r.1.1) r.2.2 ∈ O'⟩ := h5 hr'
  have h8 := LinearIndependent.pair_iff.1 (hOO (mk_mem_prod h6 h7))
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h9 := h8 (s * c⁻¹) (t * d⁻¹) (by
    rw [smul_smul, smul_smul, inv_mul_cancel_right₀ hc, inv_mul_cancel_right₀ hd,
      h1 (r.1.2.1.mdifferentiable (by simp)), h1 (r.1.2.1.mdifferentiable (by simp)), ← hrr,
      ← map_smul, ← map_smul, ← map_add, hst, map_zero])
  exact h9.imp (fun h => (mul_eq_zero.1 h).resolve_right (inv_ne_zero hc)) fun h =>
    (mul_eq_zero.1 h).resolve_right (inv_ne_zero hd)

/-- The points of a defect near the boundary are on the boundary, and different ones do not come
together. -/
private theorem eventually_mem_boundary_of_pair {k : ℕ}
    (hk : ∀ j < k, defects (E := E) i u j = ∅) (p q : S) :
    ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), ∀ Q ∈ defects (E := E) i r.1.1 k, r.2.1 ∈ Q → r.2.2 ∈ Q →
      r.2.1 ≠ r.2.2 → p ≠ q ∧ (p ∈ (𝓡∂ 2).boundary S → r.2.1 ∈ (𝓡∂ 2).boundary S) := by
  by_cases h2 : 2 ≤ k
  swap
  · exact .of_forall fun r Q hQ hp hq hr => (h2 (of_mem_defects hQ hp hq hr).1).elim
  have h0 (p) : curveDeriv (E := E) u p ≠ 0 := fun h =>
    ((hk 1 h2).symm ▸ notMem_empty {p}) ⟨p, rfl, h⟩
  have h3 : ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), p = q → r.1.1 r.2.1 = r.1.1 r.2.2 → r.2.1 = r.2.2 :=
    eventually_imp_distrib_left.2 fun h => h ▸ eventually_eq_of_eq hu (h0 p)
  have h4 : ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), p ∈ (𝓡∂ 2).boundary S → r.1.1 r.2.1 ∈ range i →
      r.2.1 ∈ (𝓡∂ 2).boundary S := eventually_imp_distrib_left.2 fun h =>
    (tendsto_fst.prodMk ((continuous_fst.tendsto (p, q)).comp tendsto_snd)).eventually
      (eventually_mem_boundary hu h (h0 p))
  have h5 : ∀ᶠ r in nearMaps E i u ×ˢ 𝓝 (p, q), k = 4 ∧ p ∈ (𝓡∂ 2).boundary S →
      r.1.1 r.2.1 = r.1.1 r.2.2 → r.2.1 ≠ r.2.2 → r.2.1 ∈ (𝓡∂ 2).boundary S :=
    eventually_imp_distrib_left.2 fun h => (eventually_mem_boundary_of_ne hu (h.1 ▸ hk) h.2 q).mono
      fun r hr h1 h2 => (hr h1 h2).1.1
  filter_upwards [h3, h4, h5] with r h3 h4 h5 Q hQ hp hq hr
  obtain ⟨-, h6, h7⟩ := of_mem_defects hQ hp hq hr
  exact ⟨fun h => hr (h3 h h6), fun h => h7.elim id fun h7 => h7.elim (h4 h) fun h7 =>
    h5 ⟨h7, h⟩ h6 hr⟩

/-- The limits of defects of different points have different points, and no more of them are on the
boundary. -/
private theorem eventually_injective_of_range {k : ℕ} (hk : ∀ j < k, defects (E := E) i u j = ∅)
    {m : ℕ} (P : Fin m → S) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 P, Injective q.2 → range q.2 ∈ defects (E := E) i q.1.1 k →
      Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S → q.2 l ∈ (𝓡∂ 2).boundary S := by
  have h1 (l l') : Tendsto (fun q : EdgedMaps E S i × (Fin m → S) => (q.1, q.2 l, q.2 l'))
      (nearMaps E i u ×ˢ 𝓝 P) (nearMaps E i u ×ˢ 𝓝 (P l, P l')) :=
    tendsto_id.prodMap (((continuous_apply l).prodMk (continuous_apply l')).tendsto P)
  have h2 (l) : Tendsto (fun q : EdgedMaps E S i × (Fin m → S) => (q.1, q.2 l))
      (nearMaps E i u ×ˢ 𝓝 P) (nearMaps E i u ×ˢ 𝓝 (P l)) :=
    tendsto_id.prodMap ((continuous_apply l).tendsto P)
  filter_upwards [eventually_all.2 fun l => eventually_all.2 fun l' => (h1 l l').eventually
    (eventually_mem_boundary_of_pair hu hk (P l) (P l')), eventually_all.2 fun l =>
      eventually_imp_distrib_left.2 fun hl => (h2 l).eventually
        (eventually_mem_boundary_of_singleton hu hk hl)] with q h1 h2 hq hQ
  refine ⟨fun l l' h => by_contra fun hl => (h1 l l' _ hQ (mem_range_self l) (mem_range_self l')
    (hq.ne hl)).1 h, fun l hl => ?_⟩
  by_cases h : ∃ l', l ≠ l'
  · obtain ⟨l', hl'⟩ := h
    exact (h1 l l' _ hQ (mem_range_self l) (mem_range_self l') (hq.ne hl')).2 hl
  · push Not at h
    have h3 : range q.2 = {q.2 l} := by
      ext p
      exact ⟨fun ⟨l', hl'⟩ => by rw [← hl', h l', mem_singleton_iff], fun hp => ⟨l, hp.symm⟩⟩
    exact h2 l hl (h3 ▸ hQ)

/-- **The limits of defects** are defects, if their points stay apart from each other and from the
boundary. -/
theorem eventually_range_mem_defects {m : ℕ} {P : Fin m → S} (hP : Injective P) (k : ℕ) :
    ∀ᶠ q in nearMaps E i u ×ˢ 𝓝 P, Injective q.2 →
      (∀ l, q.2 l ∈ (𝓡∂ 2).boundary S ↔ P l ∈ (𝓡∂ 2).boundary S) →
        range q.2 ∈ defects (E := E) i q.1.1 k → range P ∈ defects (E := E) i u k := by
  have h1 (l l') : Tendsto (fun q : EdgedMaps E S i × (Fin m → S) => (q.1, q.2 l, q.2 l'))
      (nearMaps E i u ×ˢ 𝓝 P) (nearMaps E i u ×ˢ 𝓝 (P l, P l')) :=
    tendsto_id.prodMap (((continuous_apply l).prodMk (continuous_apply l')).tendsto P)
  have h2 (l) : Tendsto (fun q : EdgedMaps E S i × (Fin m → S) => (q.1, q.2 l))
      (nearMaps E i u ×ˢ 𝓝 P) (nearMaps E i u ×ˢ 𝓝 (P l)) :=
    tendsto_id.prodMap ((continuous_apply l).tendsto P)
  filter_upwards [eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h =>
      (h2 l).eventually (eventually_curveDeriv_ne_zero hu (p := P l) h),
    eventually_all.2 fun l => eventually_all.2 fun l' => eventually_imp_distrib_left.2 fun h =>
      (h1 l l').eventually (eventually_ne hu (p := P l) (q := P l') h),
    eventually_all.2 fun l => eventually_all.2 fun l' => eventually_imp_distrib_left.2 fun h =>
      eventually_imp_distrib_left.2 fun h' =>
        (h1 l l').eventually (eventually_linearIndependent hu (p := P l) (q := P l') h h'),
    eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h =>
      (h2 l).eventually (eventually_notMem_threefoldTangent hu (p := P l) h)] with
    ⟨v, P'⟩ h3 h4 h5 h6 hP' hB hQ
  replace h4 (l l') (h : v.1 (P' l) = v.1 (P' l')) : u (P l) = u (P l') :=
    by_contra fun h' => h4 l l' h' h
  have hB' (l) (h : P' l ∈ (𝓡∂ 2).interior S) : P l ∈ (𝓡∂ 2).interior S := by
    rw [← (𝓡∂ 2).compl_boundary] at h ⊢
    exact mt (hB l).2 h
  have h7 {R : Set (Fin m)} (h : range P' = P' '' R) : range P = P '' R := by
    rw [← image_univ, ← hP'.image_injective (image_univ.trans h)]
  have h8 {a b : S} (h : range P' = {a, b}) :
      ∃ l l', P' l = a ∧ P' l' = b ∧ range P = {P l, P l'} := by
    obtain ⟨⟨l, hl⟩, l', hl'⟩ := And.intro (h.ge (mem_insert a _)) (h.ge (mem_insert_of_mem a rfl))
    exact ⟨l, l', hl, hl', (h7 (R := {l, l'}) (by rw [h, image_pair, hl, hl'])).trans
      (image_pair P l l')⟩
  match k, hQ with
  | 0, ⟨a, ha, hQ, h0⟩ =>
    obtain ⟨l, rfl⟩ : a ∈ range P' := hQ.ge rfl
    exact ⟨P l, (hB l).1 ha, by simpa using h7 (R := {l}) (by simpa), by_contra fun h => h3 l h h0⟩
  | 1, ⟨a, hQ, h0⟩ =>
    obtain ⟨l, rfl⟩ : a ∈ range P' := hQ.ge rfl
    exact ⟨P l, by simpa using h7 (R := {l}) (by simpa), by_contra fun h => h3 l h h0⟩
  | 2, ⟨a, ha, b, hb, hQ, hab, hv, hl⟩ =>
    obtain ⟨l, l', rfl, rfl, h9⟩ := h8 hQ
    exact ⟨P l, (hB l).1 ha, P l', (hB l').1 hb, h9,
      hP.ne fun h => hab (congrArg P' h), h4 l l' hv, fun h => hl (h5 l l' (h4 l l' hv) h ha hb hv)⟩
  | 3, ⟨a, ha, b, hb, hQ, hv⟩ =>
    obtain ⟨l, l', rfl, rfl, h9⟩ := h8 hQ
    exact ⟨P l, hB' l ha, P l', (hB l').1 hb, h9, h4 l l' hv⟩
  | 4, ⟨a, ha, b, hb, hQ, hv, h⟩ =>
    obtain ⟨l, l', rfl, rfl, h9⟩ := h8 hQ
    refine ⟨P l, hB' l ha, P l', hB' l' hb, h9, h4 l l' hv, fun hl => ?_⟩
    obtain ⟨m, hm, b, hb, hmb⟩ := h (congrArg P' (hP hl))
    by_contra hc
    exact h6 l (fun m hm b hb h => hc ⟨m, hm, b, hb, h⟩) m hm b hb hmb
  | 5, ⟨P'', hP'', hb, hQ, hv⟩ =>
    choose l hl using show ∀ j, ∃ l, P' l = P'' j from fun j => hQ.ge (mem_range_self j)
    obtain rfl : P' ∘ l = P'' := funext hl
    refine ⟨P ∘ l, hP.comp hP''.of_comp, ?_, ?_, fun j => h4 _ _ (hv j)⟩
    · rintro _ ⟨j, rfl⟩
      exact (hB (l j)).1 (hb (mem_range_self j))
    · rw [range_comp] at hQ ⊢
      exact h7 hQ

variable [CompactSpace S]

/-- **The defects of the curves near `u`** are in a compact set of configurations, if `u` has no
defects before the number `k`.  `B` tells which points are on the boundary. -/
theorem exists_isCompact_defects {k : ℕ} (hk : ∀ j < k, defects (E := E) i u j = ∅) :
    ∃ T : ∀ m, Set (Fin m) → Set (Fin m → S),
      (∀ m B, IsCompact (T m B) ∧
        ∀ P ∈ T m B, Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (J : V → EndoField E X) (U : Set V) (w : V → S → X), IsMapFamily J i U w →
        ∀ z₀ ∈ U, w z₀ = u → ∀ᶠ z in 𝓝 z₀, ∀ Q ∈ defects (E := E) i (w z) k,
          ∃ m ≤ 3, ∃ B, ∃ P ∈ T m B, Q = range P := by
  have h1 (m) (B : Set (Fin m)) : ∃ T, (IsCompact T ∧
      ∀ P ∈ T, Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B) ∧
      ∀ᶠ v in nearMaps E i u, ∀ P, Injective P → (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B) →
        range P ∈ defects (E := E) i v.1 k → P ∈ T := by
    have h2 : IsClosed ((𝓡∂ 2).boundary S) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
    have h3 : IsClosed {P : Fin m → S | ∀ l ∈ B, P l ∈ (𝓡∂ 2).boundary S} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun _ => h2.preimage (continuous_apply l)
    have h4 : IsOpen {P : Fin m → S | Injective P ∧ ∀ l, P l ∈ (𝓡∂ 2).boundary S → l ∈ B} := by
      refine isOpen_iff_eventually.2 fun P hP => ?_
      filter_upwards [eventually_all.2 fun l => eventually_all.2 fun l' =>
          eventually_imp_distrib_left.2 fun h : l ≠ l' =>
            (((continuous_apply l).prodMk (continuous_apply l')).tendsto P).eventually
              (isClosed_diagonal.isOpen_compl.mem_nhds (hP.1.ne h)),
        eventually_all.2 fun l => eventually_imp_distrib_left.2 fun h : l ∉ B =>
          ((continuous_apply l).tendsto P).eventually
            (h2.isOpen_compl.mem_nhds (mt (hP.2 l) h))] with P' h5 h6
      exact ⟨fun l l' h => by_contra fun hl => h5 l l' hl h, fun l hl => by_contra fun hB =>
        h6 l hB hl⟩
    obtain ⟨T, hT, hTc, hT'⟩ := exists_isCompact_of_eventually h3.isCompact h4 (l := nearMaps E i u)
      (D := fun v P => Injective P ∧ (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ l ∈ B) ∧
        range P ∈ defects (E := E) i v.1 k) fun P hP =>
          (eventually_injective_of_range hu hk P).mono fun q hq ⟨h5, h6, h7⟩ => hP.2
            ⟨(hq h5 h7).1, fun l hl => (h6 l).1 ((hq h5 h7).2 l hl)⟩
    exact ⟨T, ⟨hTc, fun P hP => ⟨(hT hP).2.1, fun l => ⟨(hT hP).2.2 l, (hT hP).1 l⟩⟩⟩, hT'.mono
      fun v hv P h5 h6 h7 => hv P (fun l hl => (h6 l).2 hl) ⟨h5, h6, h7⟩⟩
  choose T hT hT' using h1
  refine ⟨T, hT, fun V _ _ _ J U w h z₀ hz hw => ?_⟩
  subst hw
  refine h.eventually_of_nearMaps hz (P := fun v => ∀ Q ∈ defects (E := E) i v k,
    ∃ m ≤ 3, ∃ B, ∃ P ∈ T m B, Q = range P) ?_
  filter_upwards [(finite_le_nat 3).eventually_all.2 fun m _ => eventually_all.2 fun B => hT' m B]
    with v hv Q hQ
  obtain ⟨m, hm, P, hP, rfl⟩ := exists_range_eq hQ
  exact ⟨m, hm, _, P, hv m hm {l | P l ∈ (𝓡∂ 2).boundary S} P hP (fun l => Iff.rfl) hQ, rfl⟩

omit hu in
/-- **Curves without the first `k` defects** are an open set. -/
theorem IsMapFamily.eventually_defects_eq_empty {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : V → EndoField E X} {U : Set V} {w : V → S → X} (h : IsMapFamily J i U w) {k : ℕ} {z₀ : V}
    (hz : z₀ ∈ U) (hk : ∀ j < k, defects (E := E) i (w z₀) j = ∅) :
    ∀ᶠ z in 𝓝 z₀, ∀ j < k, defects (E := E) i (w z) j = ∅ := by
  have hu := h.const hz
  refine (finite_lt_nat k).eventually_all.2 fun j hj => h.eventually_of_nearMaps hz
    (P := fun v => defects (E := E) i v j = ∅) ?_
  have h1 (m : ℕ) : ∀ᶠ v in nearMaps E i (w z₀), ∀ P : Fin m → S, Injective P →
      range P ∉ defects (E := E) i v.1 j := by
    refine eventually_forall_of_nhds fun P => ?_
    by_cases hP : Injective P
    · filter_upwards [eventually_injective_of_range hu (fun j' hj' => hk j' (hj'.trans hj)) P,
        eventually_range_mem_defects hu hP j, eventually_all.2 fun l =>
          eventually_imp_distrib_left.2 fun hl : P l ∉ (𝓡∂ 2).boundary S => (tendsto_snd.eventually
            (((continuous_apply l).tendsto P).eventually ((ModelWithCorners.isClosed_boundary
              (n := ∞) (by simp)).isOpen_compl.mem_nhds hl)))] with q h2 h3 h4 hq hQ
      exact (hk j hj).le (h3 hq (fun l => ⟨fun h => by_contra fun h' => h4 l h' h,
        (h2 hq hQ).2 l⟩) hQ)
    · exact (eventually_injective_of_range hu (fun j' hj' => hk j' (hj'.trans hj)) P).mono
        fun q h2 hq hQ => hP (h2 hq hQ).1
  filter_upwards [(finite_le_nat 3).eventually_all.2 fun m _ => h1 m] with v hv
  refine eq_empty_iff_forall_notMem.2 fun Q hQ => ?_
  obtain ⟨m, hm, P, hP, rfl⟩ := exists_range_eq hQ
  exact hv m hm P hP hQ

end BareCurves
