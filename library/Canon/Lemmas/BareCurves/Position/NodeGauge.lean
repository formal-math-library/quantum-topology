/-
Equations for the node of the curves near a given one.
-/
import Canon.Lemmas.BareCurves.Position.Charts
import Canon.Lemmas.BareCurves.Position.CompactNodes

/-!
# Equations for a node that comes apart

A curve has one node, which comes apart when the curve moves.  The nodes of the curves of a family
near it solve an equation for the parameter and the points of the node.  The solutions of the
linearised equation do not take the node apart.

## Main results

* `BareCurves.IsMovingNode.defects_eq_empty`: such a curve has no defects.
* `BareCurves.IsMapFamily.exists_nodeGauge`: the equation.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : S → X} {η : S → E}

/-- Vectors of the plane in coordinates. -/
private theorem curveDeriv_apply (u : S → X) (p : S) (x : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) u p x = x 0 • curveDeriv (E := E) u p (EuclideanSpace.single 0 (1 : ℝ)) +
      x 1 • edgeDeriv E u p := by
  rw [edgeDeriv, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext k
  fin_cases k <;> simp

/-- The tangent vectors at a double point on the boundary with two tangents. -/
private theorem eq_zero_of_smul_sub {p q : S} {ξ : E}
    (hl : LinearIndependent ℝ ![edgeDeriv E u p, edgeDeriv E u q, ξ]) {c : ℝ}
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a 0 = 0) (hb : b 0 = 0)
    (h : c • ξ + (curveDeriv (E := E) u p a - curveDeriv (E := E) u q b) = 0) :
    c = 0 ∧ a = 0 ∧ b = 0 := by
  have h1 := Fintype.linearIndependent_iff.1 hl ![a 1, -b 1, c] (by
    rw [curveDeriv_apply, curveDeriv_apply u q, ha, hb] at h
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    refine Eq.trans ?_ h
    module)
  refine ⟨h1 2, ?_, ?_⟩ <;> ext k <;> fin_cases k
  exacts [ha, h1 0, hb, neg_eq_zero.1 (h1 1)]

/-- The tangent vectors at an inner point where a curve meets the threefold. -/
private theorem eq_zero_of_smul_add {p : S} {m : M} {ξ : E} (hl : LinearIndependent ℝ
      ![curveDeriv u p (EuclideanSpace.single 0 (1 : ℝ)), edgeDeriv E u p,
        threefoldDeriv i m (EuclideanSpace.single 0 (1 : ℝ)),
        threefoldDeriv i m (EuclideanSpace.single 1 (1 : ℝ)),
        threefoldDeriv i m (EuclideanSpace.single 2 (1 : ℝ)), ξ]) {c : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} {b : EuclideanSpace ℝ (Fin 3)}
    (h : c • ξ + curveDeriv (E := E) u p a = threefoldDeriv i m b) : c = 0 ∧ a = 0 := by
  have hb : threefoldDeriv (E := E) i m b =
      b 0 • threefoldDeriv (E := E) i m (EuclideanSpace.single 0 (1 : ℝ)) +
        (b 1 • threefoldDeriv (E := E) i m (EuclideanSpace.single 1 (1 : ℝ)) +
          b 2 • threefoldDeriv (E := E) i m (EuclideanSpace.single 2 (1 : ℝ))) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  have h1 := Fintype.linearIndependent_iff.1 hl ![a 0, a 1, -b 0, -b 1, -b 2, c] (by
    rw [curveDeriv_apply, hb] at h
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    refine Eq.trans ?_ (sub_eq_zero.2 h)
    module)
  refine ⟨h1 5, ?_⟩
  ext k
  fin_cases k
  exacts [h1 0, h1 1]

/-- An inner point of a surface is not on its boundary. -/
private theorem notMem_boundary {p : S} (hp : p ∈ (𝓡∂ 2).interior S) : p ∉ (𝓡∂ 2).boundary S :=
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp

/-- **A curve with one node, which comes apart**, has no defects. -/
theorem IsMovingNode.defects_eq_empty (h : IsMovingNode i u η)
    (hu : ∀ p, Injective (curveDeriv (E := E) u p)) (k : ℕ) : defects (E := E) i u k = ∅ := by
  have h0 (p) : curveDeriv (E := E) u p ≠ 0 := fun h => by
    have h1 := hu p (a₁ := EuclideanSpace.single 0 (1 : ℝ)) (a₂ := 0) (by simp [h])
    simpa using congrArg (· 0) h1
  have hn {p q : S} (hpq : p ≠ q) (hpq' : u p = u q) : p ∈ nodes i u ∧ q ∈ nodes i u :=
    ⟨.inl ⟨q, hpq.symm, hpq'.symm⟩, .inl ⟨p, hpq, hpq'⟩⟩
  refine eq_empty_of_forall_notMem fun Q hQ => ?_
  obtain ⟨p, hp, q, hq, hpq, hpq', h1, hl⟩ | ⟨p, hp, h1, hl⟩ := h
  · have h2 {r : S} (hr : r ∈ nodes i u) : r ∈ (𝓡∂ 2).boundary S := by
      rw [h1] at hr
      obtain rfl | rfl := hr <;> assumption
    match k, hQ with
    | 0, ⟨r, _, _, hr⟩ => exact h0 r hr
    | 1, ⟨r, _, hr⟩ => exact h0 r hr
    | 2, ⟨a, _, b, _, _, hab, hab', hl'⟩ =>
      obtain ⟨ha, hb⟩ := hn hab hab'
      refine hl' (LinearIndependent.pair_iff.2 fun r s hrs => ?_)
      rw [h1] at ha hb
      obtain rfl | rfl := ha <;> obtain rfl | rfl := hb
      · exact (hab rfl).elim
      · have h3 := Fintype.linearIndependent_iff.1 hl ![r, s, 0]
          (by simpa [Fin.sum_univ_succ] using hrs)
        exact ⟨h3 0, h3 1⟩
      · have h3 := Fintype.linearIndependent_iff.1 hl ![s, r, 0]
          (by simpa [Fin.sum_univ_succ, add_comm] using hrs)
        exact ⟨h3 1, h3 0⟩
      · exact (hab rfl).elim
    | 3, ⟨a, ha, b, hb, _, hab⟩ =>
      have hne : a ≠ b := fun h => notMem_boundary ha (h ▸ hb)
      exact notMem_boundary ha (h2 (hn hne hab).1)
    | 4, ⟨a, ha, b, hb, _, hab, hab'⟩ =>
      obtain rfl | hne := eq_or_ne a b
      · obtain ⟨m, hm, -⟩ := hab' rfl
        exact notMem_boundary ha (h2 (.inr ⟨ha, m, hm⟩))
      · exact notMem_boundary ha (h2 (hn hne hab).1)
    | 5, ⟨P, hP, _, _, hPu⟩ =>
      have h3 (j) : P j = p ∨ P j = q := by
        obtain ⟨l, hl⟩ := exists_ne j
        exact h1.subset (hn (hP.ne hl.symm) ((hPu j).trans (hPu l).symm)).1
      have h4 := hP.ne (by decide : (0 : Fin 3) ≠ 1)
      have h5 := hP.ne (by decide : (0 : Fin 3) ≠ 2)
      have h6 := hP.ne (by decide : (1 : Fin 3) ≠ 2)
      obtain h7 | h7 := h3 0 <;> obtain h8 | h8 := h3 1 <;> obtain h9 | h9 := h3 2 <;> simp_all
    | _ + 6, hQ => exact hQ
  · have h2 {a b : S} (hab : a ≠ b) (hab' : u a = u b) : False := by
      obtain ⟨ha, hb⟩ := hn hab hab'
      rw [h1] at ha hb
      exact hab (ha.trans hb.symm)
    match k, hQ with
    | 0, ⟨r, _, _, hr⟩ => exact h0 r hr
    | 1, ⟨r, _, hr⟩ => exact h0 r hr
    | 2, ⟨_, _, _, _, _, hab, hab', _⟩ => exact h2 hab hab'
    | 3, ⟨a, ha, b, hb, _, hab⟩ => exact h2 (fun h : a = b => notMem_boundary ha (h ▸ hb)) hab
    | 4, ⟨a, ha, b, hb, _, hab, hab'⟩ =>
      obtain rfl : a = b := by_contra fun h => h2 h hab
      obtain ⟨m, hm, b, hb, c, hc⟩ := hab' rfl
      obtain rfl : a = p := h1.subset (.inr ⟨ha, m, hm⟩ : a ∈ nodes i u)
      exact hb (eq_zero_of_smul_add (hl m hm) (c := 0) (by rw [zero_smul, zero_add, hc])).2
    | 5, ⟨P, hP, _, _, hPu⟩ =>
      exact h2 (hP.ne (by decide : (1 : Fin 3) ≠ 0)) (hPu 1)
    | _ + 6, hQ => exact hQ

variable [BorderedRiemannSurface S] [IsManifold 𝓘(ℝ, E) ∞ X] {V B : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B] {J : V → EndoField E X} {U : Set V}
  {w : V → S → X}

/-- The maps of a family near a point, in charts, with their derivative. -/
private theorem exists_hasStrictFDerivAt (h : IsMapFamily J i U w) (h0 : (0 : V) ∈ U) {c : X → B}
    {p : S} (hc : ∀ᶠ x in 𝓝 (w 0 p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ c x) :
    ∃ (g : V × directions p → B) (g' : V × directions p →L[ℝ] B),
      HasStrictFDerivAt g g' 0 ∧ g 0 = c (w 0 p) ∧
      (∀ v k, g' (v, k) = coordinatesDeriv (E := E) c (w 0 p)
        (familyVelocity E w 0 v p + curveDeriv (E := E) (w 0) p k)) ∧
      ∀ O ∈ 𝓝 (0 : directions p), ∃ N ∈ 𝓝 p, ∀ᶠ z in 𝓝 0, ∀ q ∈ N,
        (p ∈ (𝓡∂ 2).boundary S → q ∈ (𝓡∂ 2).boundary S) → ∃ a ∈ O, g (z, a) = c (w z q) := by
  have h1 := (eventually_familyInChart h.isOpen h0 h.contMDiffOn hc).self_of_nhds
  have h2 : HasStrictFDerivAt (familyInChart c w p) (fderiv ℝ (familyInChart c w p)
      (0, pointCoord p p)) ((0, pointCoord p p) + 0) := by
    rw [add_zero]
    exact h1.1.hasStrictFDerivAt (by simp)
  refine ⟨fun x => familyInChart c w p ((0, pointCoord p p) + x), _,
    h2.comp (0 : V × directions p) ((hasStrictFDerivAt_id _).const_add _), ?_, fun v k => ?_,
    fun O hO => ?_⟩
  · simp only [add_zero, familyInChart, pointOf_pointCoord (mem_extChartAt_source p) id]
  · have h3 := h1.2 v k
    simp only [pointOf_pointCoord (mem_extChartAt_source p) id] at h3
    rw [tangentCoordChange_self (mem_extChartAt_source p)] at h3
    exact h3
  · have h3 : ContinuousAt (fun q => pointCoord p q - pointCoord p p) p :=
      (continuousAt_pointCoord p).sub continuousAt_const
    have h4 := eventually_familyInChart_pointCoord h.isOpen h0 h.contMDiffOn hc
    rw [nhds_prod_eq] at h4
    obtain ⟨Z, hZ, N, hN, hZN⟩ := mem_prod_iff.1 h4
    refine ⟨N ∩ _, inter_mem hN (h3.preimage_mem_nhds (by rwa [sub_self])),
      mem_of_superset hZ fun z hz q hq hpq => ⟨_, hq.2, ?_⟩⟩
    simpa using (hZN (mk_mem_prod hz hq.1) hpq).1

variable [T2Space X] [FiniteDimensional ℝ E] [CompactSpace S]

/-- **An equation for the node** of the curves near a curve with one node, which comes apart.  The
solutions of the linearised equation keep the node. -/
theorem IsMapFamily.exists_nodeGauge (h : IsMapFamily J i U w) (h0 : (0 : V) ∈ U)
    (hu : ∀ p, Injective (curveDeriv (E := E) (w 0) p)) (hη : IsMovingNode i (w 0) η) :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
      (G : V × A → E) (G' : V × A →L[ℝ] E), HasStrictFDerivAt G G' 0 ∧ G 0 = 0 ∧
        (∀ O ∈ 𝓝 (0 : A), ∀ᶠ z in 𝓝 (0 : V), (nodes i (w z)).Nonempty → ∃ a ∈ O, G (z, a) = 0) ∧
        ∀ v a, G' (v, a) = 0 →
          ¬ IsMovingNode i (w 0) (familyVelocity E w 0 v) ∧ (v = 0 → a = 0) := by
  have hk := hη.defects_eq_empty hu
  obtain ⟨m, e, he, hen, hnear⟩ := exists_range_eq_nodes (h.const h0) hk
  replace hnear (N : S → Set S) (hN : ∀ p ∈ nodes i (w 0), N p ∈ 𝓝 p) := h.eventually_of_nearMaps h0
    (P := fun v => ∃ P ∈ univ.pi fun l => N (e l),
      (∀ l, P l ∈ (𝓡∂ 2).boundary S ↔ e l ∈ (𝓡∂ 2).boundary S) ∧ nodes i v ⊆ range P)
    (hnear _ (set_pi_mem_nhds finite_univ fun l _ => hN _ (hen ▸ mem_range_self l)))
  have hv (p : S) : familyVelocity E w 0 0 p = 0 := map_zero _
  obtain ⟨p, hp, q, hq, hpq, hpq', hn, hl⟩ | ⟨p, hp, hn, hl⟩ := hη
  · -- a double point on the boundary
    have hc : ∀ᶠ x in 𝓝 (w 0 p), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (w 0 p)) x := by
      filter_upwards [(chartAt E (w 0 p)).open_source.mem_nhds (mem_chart_source E (w 0 p))] with x
        hx using contMDiffAt_extChartAt' hx
    have hc' : Injective (coordinatesDeriv (E := E) (extChartAt 𝓘(ℝ, E) (w 0 p)) (w 0 p)) :=
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (w 0 p))).injective
    obtain ⟨g₁, g₁', hg₁, hg₁0, hg₁', hN₁⟩ := exists_hasStrictFDerivAt h h0 hc
    obtain ⟨g₂, g₂', hg₂, hg₂0, hg₂', hN₂⟩ := exists_hasStrictFDerivAt h h0
      (c := extChartAt 𝓘(ℝ, E) (w 0 p)) (p := q) (by rw [← hpq']; exact hc)
    let L₁ : V × directions p × directions q →L[ℝ] V × directions p :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ : V × directions p × directions q →L[ℝ] V × directions q :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    refine ⟨directions p × directions q, inferInstance, inferInstance, inferInstance,
      fun x => g₁ (L₁ x) - g₂ (L₂ x), _, (HasStrictFDerivAt.comp (g := g₁) (f := L₁) 0 hg₁
        L₁.hasStrictFDerivAt).sub (HasStrictFDerivAt.comp (g := g₂) (f := L₂) 0 hg₂
          L₂.hasStrictFDerivAt),
      sub_eq_zero.2 (hg₁0.trans (Eq.trans (congrArg _ hpq') hg₂0.symm)), fun O hO => ?_,
      fun v a hva => ?_⟩
    · obtain ⟨O₁, hO₁, O₂, hO₂, hO'⟩ := mem_nhds_prod_iff.1 hO
      obtain ⟨N₁, hN₁, hN₁'⟩ := hN₁ O₁ hO₁
      obtain ⟨N₂, hN₂, hN₂'⟩ := hN₂ O₂ hO₂
      have hN (r) (hr : r ∈ nodes i (w 0)) : {s | (r = p → s ∈ N₁) ∧ (r = q → s ∈ N₂)} ∈ 𝓝 r := by
        rw [hn] at hr
        obtain rfl | rfl := hr
        · exact mem_of_superset hN₁ fun s hs => ⟨fun _ => hs, fun h => (hpq h).elim⟩
        · exact mem_of_superset hN₂ fun s hs => ⟨fun h => (hpq h.symm).elim, fun _ => hs⟩
      filter_upwards [hN₁', hN₂', hnear _ hN] with z hz₁ hz₂ ⟨P, hP, hPb, hPn⟩ ⟨r, hr⟩
      have key {l l'} (hel : e l = p) (hel' : e l' = q) (hll : w z (P l) = w z (P l')) :
          ∃ a ∈ O, g₁ (L₁ (z, a)) - g₂ (L₂ (z, a)) = 0 := by
        obtain ⟨a, ha, ha'⟩ := hz₁ (P l) ((hP l trivial).1 hel) fun _ => (hPb l).2 (hel ▸ hp)
        obtain ⟨b, hb, hb'⟩ := hz₂ (P l') ((hP l' trivial).2 hel') fun _ => (hPb l').2 (hel' ▸ hq)
        exact ⟨(a, b), hO' (mk_mem_prod ha hb),
          sub_eq_zero.2 (ha'.trans ((congrArg _ hll).trans hb'.symm))⟩
      have hel (l) : e l = p ∨ e l = q := hn.le (hen ▸ mem_range_self l)
      obtain ⟨l, rfl⟩ := hPn hr
      obtain ⟨r, hr, hr'⟩ | hr := hr
      · obtain ⟨l', rfl⟩ := hPn (.inl ⟨P l, hr.symm, hr'.symm⟩ : r ∈ nodes i (w z))
        have hll : e l ≠ e l' := fun h => hr (congrArg P (he h.symm))
        obtain h1 | h1 := hel l <;> obtain h2 | h2 := hel l'
        · exact (hll (h1.trans h2.symm)).elim
        · exact key h1 h2 hr'.symm
        · exact key h2 h1 hr'
        · exact (hll (h1.trans h2.symm)).elim
      · refine (notMem_boundary hr.1 ((hPb l).2 ?_)).elim
        obtain h1 | h1 := hel l <;> rwa [h1]
    · have h1 : familyVelocity E w 0 v p + curveDeriv (E := E) (w 0) p a.1 =
          familyVelocity E w 0 v q + curveDeriv (E := E) (w 0) q a.2 := by
        refine hc' ((hg₁' v a.1).symm.trans ((sub_eq_zero.1 hva).trans ((hg₂' v a.2).trans ?_)))
        rw [hpq']
      have ha := mem_directions.1 a.1.2 hp
      have hb := mem_directions.1 a.2.2 hq
      refine ⟨?_, fun hv0 => ?_⟩
      · rintro (⟨p', hp', q', hq', hpq'', -, hn', hl'⟩ | ⟨p', hp', hn', -⟩)
        · have h2 : p' ∈ ({p, q} : Set S) := hn ▸ hn' ▸ mem_insert _ _
          have h3 : q' ∈ ({p, q} : Set S) := hn ▸ hn' ▸ mem_insert_of_mem _ rfl
          obtain rfl | rfl := h2 <;> obtain rfl | rfl := h3
          · exact hpq'' rfl
          · refine one_ne_zero (eq_zero_of_smul_sub hl' (c := 1) ha hb ?_).1
            rw [one_smul, sub_add_sub_comm, sub_eq_zero.2 h1]
          · refine one_ne_zero (eq_zero_of_smul_sub hl' (c := 1) hb ha ?_).1
            rw [one_smul, sub_add_sub_comm, sub_eq_zero.2 h1.symm]
          · exact hpq'' rfl
        · have h2 : p ∈ ({p'} : Set S) := hn' ▸ hn ▸ mem_insert _ _
          have h3 : q ∈ ({p'} : Set S) := hn' ▸ hn ▸ mem_insert_of_mem _ rfl
          exact hpq (h2.trans h3.symm)
      · rw [hv0, hv, hv, zero_add, zero_add] at h1
        have h2 := eq_zero_of_smul_sub hl (c := 0) ha hb (by rw [zero_smul, zero_add, h1, sub_self])
        exact Prod.ext (Subtype.ext h2.2.1) (Subtype.ext h2.2.2)
  · -- an inner point on the threefold
    obtain ⟨m, hm⟩ : w 0 p ∈ range i := by
      obtain ⟨q, hq, hq'⟩ | h1 := hn.ge rfl
      · exact (hq (hn.le (.inl ⟨p, hq.symm, hq'.symm⟩ : q ∈ nodes i (w 0)))).elim
      · exact h1.2
    obtain ⟨F, hF, hF0, hF'⟩ := exists_defining_function h.isSmoothEmbedding m
    obtain ⟨g, g', hg, hg0, hg', hN⟩ := exists_hasStrictFDerivAt h h0 (p := p)
      (.of_forall fun x => hF.contMDiffAt)
    refine ⟨directions p, inferInstance, inferInstance, inferInstance, g, g', hg,
      hg0.trans (hm ▸ hF0.self_of_nhds ⟨m, rfl⟩), fun O hO => ?_, fun v a hva => ?_⟩
    · obtain ⟨N, hN, hN'⟩ := hN O hO
      have hcont : ContinuousAt (fun x : V × S => w x.1 x.2) (0, p) :=
        (h.contMDiffOn.contMDiffAt (prod_mem_nhds (h.isOpen.mem_nhds h0) univ_mem)).continuousAt
      have h1 := hcont.eventually (hm ▸ hF0)
      rw [nhds_prod_eq] at h1
      obtain ⟨Z, hZ, N₁, hN₁, hZN⟩ := mem_prod_iff.1 h1
      filter_upwards [hN', hZ, hnear (fun _ => N ∩ N₁) fun r hr =>
          (hn.le hr : r = p) ▸ inter_mem hN hN₁] with z hz hzZ ⟨P, hP, hPb, hPn⟩ ⟨r, hr⟩
      have hel (l) : e l = p := hn.le (hen ▸ mem_range_self l)
      obtain ⟨l, rfl⟩ := hPn hr
      obtain ⟨r, hr, hr'⟩ | hr := hr
      · obtain ⟨l', rfl⟩ := hPn (.inl ⟨P l, hr.symm, hr'.symm⟩ : r ∈ nodes i (w z))
        exact (hr (congrArg P (he ((hel l').trans (hel l).symm)))).elim
      · obtain ⟨a, ha, ha'⟩ := hz (P l) (hP l trivial).1 fun h => (notMem_boundary hp h).elim
        exact ⟨a, ha, ha'.trans (hZN (mk_mem_prod hzZ (hP l trivial).2) hr.2)⟩
    · rw [hg', ← hm] at hva
      obtain ⟨b, hb⟩ := hF' _ hva
      refine ⟨?_, fun hv0 => Subtype.ext ?_⟩
      · rintro (⟨p', -, q', -, hpq, -, hn', -⟩ | ⟨p', hp', hn', hl'⟩)
        · have h2 : p' ∈ ({p} : Set S) := hn ▸ hn' ▸ mem_insert _ _
          have h3 : q' ∈ ({p} : Set S) := hn ▸ hn' ▸ mem_insert_of_mem _ rfl
          exact hpq (h2.trans h3.symm)
        · obtain rfl : p' = p := hn.le (hn'.ge rfl)
          exact one_ne_zero (eq_zero_of_smul_add (hl' m hm) (c := 1)
            (by rw [one_smul]; exact hb.symm)).1
      · rw [hv0, hv, zero_add] at hb
        exact (eq_zero_of_smul_add (hl m hm) (c := 0) (by rw [zero_smul, zero_add, hb])).2

end BareCurves
