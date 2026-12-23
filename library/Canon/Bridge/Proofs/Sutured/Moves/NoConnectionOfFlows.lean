/-
Bad connections of a segment are removed wherever the segments have flows.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BranchAvoidance

/-!
# Segments without bad connections on manifolds that need not be compact

Two pseudo-gradients of a Morse function with finitely many critical points, linear in common
charts at these points, are changed inside the charts until no field of the segment between them
has an orbit from a point of index at least two to one of index at most one.  Compactness of the
manifold is not needed: it is enough that the segments met on the way have flows.  The saddles of
one height are pushed together, above all orbits that the lower saddles rely on.

## Main results

* `Sutured.Moves.exists_forall_not_connected_of_flows`: the changed pseudo-gradients.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M} {p : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- In a linear chart of a saddle of index one the points of the axis are below the saddle. -/
theorem lt_of_mem_axis (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) (hc : IsLinearChart X p 1 e) {r : ℝ} (hr : 0 < r)
    (hrt : coordBox r ⊆ e.target) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    f (e.symm ((σ * (r / 2)) • EuclideanSpace.single 0 1)) < f p := by
  set y : EuclideanSpace ℝ (Fin 3) := (σ * (r / 2)) • EuclideanSpace.single 0 1
  have hy : y ∈ coordBox r := fun l => by
    rcases hσ with rfl | rfl <;> fin_cases l <;>
      simp [y, abs_of_pos (half_pos hr), hr.le]
  have hne : ¬IsCriticalPoint (𝓡 3) f (e.symm y) := fun hh => by
    have h1 := (hc.eq_zero_iff (e.map_target (hrt hy))).1 (hX.eq_zero _ hh)
    have h2 := congrArg (fun z => e z 0) h1
    simp only [e.right_inv (hrt hy), hc.map_center] at h2
    rcases hσ with rfl | rfl <;> simp [y] at h2 <;> linarith
  have hlim : Tendsto (fun t => φ t (e.symm y)) atTop (𝓝 p) := by
    refine (hc.tendsto_atTop_iff hφ hX.contMDiff_field hr hrt).2 ⟨0, ?_⟩
    rw [hφ.map_zero, e.right_inv (hrt hy)]
    refine ⟨e.map_target (hrt hy), hy, fun l hl => ?_⟩
    fin_cases l <;> simp [y, morseSign] at hl ⊢
    norm_num at hl
  have h1 : f (φ 0 (e.symm y)) < f (φ 1 (e.symm y)) := hX.strictMono_height hφ hf hne one_pos
  rw [hφ.map_zero] at h1
  exact h1.trans_le ((hX.monotone_height hφ hf _).ge_of_tendsto
    ((hf.continuous.tendsto _).comp hlim) 1)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A number below `v` above finitely many numbers below `v`. -/
theorem exists_between_finite {v : ℝ} {s : Set ℝ} (hs : s.Finite) (h : ∀ t ∈ s, t < v) :
    ∃ m < v, ∀ t ∈ s, t < m := by
  have hev : ∀ t ∈ s, ∀ᶠ m in 𝓝[<] v, t < m := fun t ht =>
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (h t ht))
  exact ((eventually_mem_nhdsWithin (a := v) (s := Iio v)).and (hs.eventually_all.2 hev)).exists

/-- The pseudo-gradients changed in the charts so that no field of their segment connects a
critical point of index at least two to one of index at most one, if the segments of the changed
fields have flows. -/
theorem exists_forall_not_connected_of_flows (hf : IsMorseFunction (𝓡 3) f)
    (hfin : {p | IsCriticalPoint (𝓡 3) f p}.Finite)
    {i : {p // IsCriticalPoint (𝓡 3) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 3) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {X₀ Y₀ : M → EuclideanSpace ℝ (Fin 3)} {L : Set M}
    (hX₀ : IsPseudoGradient f X₀) (hY₀ : IsPseudoGradient f Y₀)
    (hcX₀ : ∀ q, IsLinearChart X₀ q.1 (i q) (e q)) (hcY₀ : ∀ q, IsLinearChart Y₀ q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    (hL : ∀ q, Disjoint (e q).source L)
    (hflow : ∀ X Y, IsPseudoGradient f X → IsPseudoGradient f Y → EqOn X X₀ L → EqOn Y Y₀ L →
      ∃ Φ : ℝ → ℝ → M → M, (∀ t x, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun u => Φ u t x) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x) :
    ∃ X Y : M → EuclideanSpace ℝ (Fin 3), IsPseudoGradient f X ∧ IsPseudoGradient f Y ∧
      EqOn X X₀ L ∧ EqOn Y Y₀ L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ (φ : ℝ → M → M), IsFlowOf φ (fun x => (1 - u) • X x + u • Y x) →
        ∀ (x : M) (a b : {p // IsCriticalPoint (𝓡 3) f p}), 2 ≤ i a → i b ≤ 1 →
          Tendsto (fun t => φ t x) atBot (𝓝 a.1) → ¬Tendsto (fun t => φ t x) atTop (𝓝 b.1) := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 3) f p} := hfin.to_subtype
  have := Fintype.ofFinite {p // IsCriticalPoint (𝓡 3) f p}
  -- the saddles are treated height by height
  suffices H : ∀ S : Finset ℝ,
      ∃ (e' : {p // IsCriticalPoint (𝓡 3) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (X Y : M → EuclideanSpace ℝ (Fin 3)), IsPseudoGradient f X ∧ IsPseudoGradient f Y ∧
      EqOn X X₀ L ∧ EqOn Y Y₀ L ∧ (∀ q, IsLinearChart X q.1 (i q) (e' q)) ∧
      (∀ q, IsLinearChart Y q.1 (i q) (e' q)) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ (φ : ℝ → M → M), IsFlowOf φ (fun x => (1 - u) • X x + u • Y x) →
        ∀ (x : M) (a b : {p // IsCriticalPoint (𝓡 3) f p}), 2 ≤ i a → i b ≤ 1 → f b.1 ∈ S →
          Tendsto (fun t => φ t x) atBot (𝓝 a.1) → ¬Tendsto (fun t => φ t x) atTop (𝓝 b.1) by
    obtain ⟨-, X, Y, hX, hY, hXL, hYL, -, -, -, hno⟩ :=
      H (Finset.univ.image fun q : {p // IsCriticalPoint (𝓡 3) f p} => f q.1)
    exact ⟨X, Y, hX, hY, hXL, hYL, fun u hu φ hφ x a b ha hb =>
      hno u hu φ hφ x a b ha hb (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty => exact ⟨e, X₀, Y₀, hX₀, hY₀, fun _ _ => rfl, fun _ _ => rfl, hcX₀, hcY₀,
      fun _ => Subset.rfl, by simp⟩
  | insert v s hvs ih =>
    obtain ⟨e', X, Y, hX, hY, hXL, hYL, hcX, hcY, hsub, hno⟩ := ih
    obtain ⟨Φ, hΦs, hΦ⟩ := hflow X Y hX hY hXL hYL
    have hφX : IsFlowOf (Φ 0) X := by simpa using hΦ 0 (left_mem_Icc.2 zero_le_one)
    choose r hr hrt using fun q => exists_coordBox_subset
      ((e' q).open_target.mem_nhds ((hcX q).map_center ▸ (e' q).map_source (hcX q).mem_source))
    -- the points of the axes of the high points, and a height below the saddles of height `v`
    let Q : Set M := range fun qb : {p // IsCriticalPoint (𝓡 3) f p} × Bool =>
      (e' qb.1).symm (((if qb.2 then 1 else -1 : ℝ) * r qb.1) • EuclideanSpace.single 2 1)
    let C := {q : {p // IsCriticalPoint (𝓡 3) f p} // i q = 1 ∧ f q.1 = v}
    have : Finite C := Subtype.finite
    have := Fintype.ofFinite C
    have hc1 : ∀ q : C, IsLinearChart X q.1.1 1 (e' q.1) ∧ IsLinearChart Y q.1.1 1 (e' q.1) :=
      fun q => ⟨by simpa only [q.2.1] using hcX q.1, by simpa only [q.2.1] using hcY q.1⟩
    let axis : C × Bool → ℝ := fun qb =>
      f ((e' qb.1.1).symm (((if qb.2 then 1 else -1 : ℝ) * (r qb.1.1 / 2)) •
        EuclideanSpace.single 0 1))
    obtain ⟨m, hmv, hm⟩ := exists_between_finite (v := v)
      (s.finite_toSet.union (finite_range axis)) fun t ht => by
        rcases ht with ht | ⟨⟨q, b⟩, rfl⟩
        · exact hvs t ht
        · refine (lt_of_mem_axis hf.1 hX hφX (hc1 q).1 (hr q.1) (hrt q.1) ?_).trans_eq q.2.2
          cases b <;> simp
    choose P K hPs hKc hKsub hbK hKm hP0 hPX hPY hpush using fun q : C =>
      exists_push_avoiding (b := q.1.1) (e := e' q.1) hf hX hY (hc1 q).1 (hc1 q).2 hΦs hΦ
        (finite_range _ : Q.Finite) (hr q.1) (hrt q.1) (m := m)
        (fun σ hσ => by
          rcases hσ with rfl | rfl
          · simpa [axis] using hm _ (Or.inr ⟨(q, true), rfl⟩)
          · simpa [axis] using hm _ (Or.inr ⟨(q, false), rfl⟩))
        (hmv.trans_eq q.2.2.symm)
    -- all pushes at once
    let R : M → EuclideanSpace ℝ (Fin 3) := fun x => ∑ q, P q x
    have hRs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M) :=
      ContMDiff.sum_section fun q _ => hPs q
    have hone : ∀ (q : C), ∀ x ∈ (e' q.1).source, R x = P q x := fun q x hx =>
      Finset.sum_eq_single q (fun q' _ hne => hP0 q' x fun hK => (hdis q'.1 q.1
        fun h => hne (Subtype.ext h)).notMem_of_mem_left (hsub _ (hKsub q' hK)) (hsub _ hx))
        (fun h => absurd (Finset.mem_univ q) h)
    set U : Set M := (⋃ q, K q)ᶜ
    have hU : IsOpen U := (isClosed_iUnion_of_finite fun q => (hKc q).isClosed).isOpen_compl
    have hmem : ∀ {x}, x ∉ U → ∃ q, x ∈ K q := fun hx => mem_iUnion.1 (not_not.1 hx)
    have hR0 : ∀ x ∈ U, R x = 0 := fun x hx =>
      Finset.sum_eq_zero fun q _ => hP0 q x fun h => hx (mem_iUnion.2 ⟨q, h⟩)
    have hcU : ∀ p, IsCriticalPoint (𝓡 3) f p → p ∈ U := fun p hp => by_contra fun h => by
      obtain ⟨q, hq⟩ := hmem h
      rw [((hcX q.1).eq_zero_iff (hKsub q hq)).1 (hX.eq_zero p hp)] at hq
      exact hbK q hq
    have hmU : ∀ x, f x ≤ m → x ∈ U := fun x hx => by_contra fun h => by
      obtain ⟨q, hq⟩ := hmem h
      linarith [hKm q x hq]
    have hLU : L ⊆ U := fun x hx => by_contra fun h => by
      obtain ⟨q, hq⟩ := hmem h
      exact (hL q.1).notMem_of_mem_left (hsub _ (hKsub q hq)) hx
    have hadd : ∀ Z, IsPseudoGradient f Z → (∀ q, IsPseudoGradient f fun x => Z x + P q x) →
        IsPseudoGradient f fun x => Z x + R x := fun Z hZ hZP => by
      refine ⟨hZ.contMDiff_field.add_section hRs, fun p hp => ?_, fun x hx => ?_⟩
      · simp [hZ.eq_zero p hp, hR0 p (hcU p hp)]
      · by_cases h : x ∈ U
        · simpa [hR0 x h] using hZ.pos x hx
        · obtain ⟨q, hq⟩ := hmem h
          simpa [hone q x (hKsub q hq)] using (hZP q).pos x hx
    have hcongr : ∀ Z q, IsLinearChart Z q.1 (i q) (e' q) →
        IsLinearChart (fun x => Z x + R x) q.1 (i q) ((e' q).restr U) := fun Z q hc =>
      hc.congr hU (hcU _ q.2) fun x hx => by simp [hR0 x hx]
    refine ⟨fun q => (e' q).restr U, fun x => X x + R x, fun x => Y x + R x, hadd X hX hPX,
      hadd Y hY hPY, fun x hx => by simp [hR0 x (hLU hx), hXL hx],
      fun x hx => by simp [hR0 x (hLU hx), hYL hx], fun q => hcongr X q (hcX q),
      fun q => hcongr Y q (hcY q), fun q => ?_, fun u hu ψ hψ x a b ha hb hbv hta htb => ?_⟩
    · rw [(e' q).restr_source' U hU]
      exact inter_subset_left.trans (hsub q)
    -- no connection for the changed segment
    set Z : M → EuclideanSpace ℝ (Fin 3) := fun x => (1 - u) • X x + u • Y x with hZdef
    set W : M → EuclideanSpace ℝ (Fin 3) := fun x => (1 - u) • (X x + R x) + u • (Y x + R x)
    have hW : IsPseudoGradient f W := (hadd X hX hPX).convexComb (hadd Y hY hPY) hu.1 hu.2
    have hZp : IsPseudoGradient f Z := hX.convexComb hY hu.1 hu.2
    have hWZ : ∀ z, W z = Z z + R z := fun z => by simp only [W, hZdef]; module
    -- orbits that stay low are orbits of the old segment
    have hlowU : ∀ {z : M}, z ∈ U → Z z = W z := fun hz => by rw [hWZ, hR0 _ hz, add_zero]
    have hab : a ≠ b := fun h => by subst h; omega
    have hxa : ∀ T, ψ T x ≠ a.1 := fun T h => hab <| Subtype.ext <| by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)) htb
      show a.1 = ψ t x
      rw [← sub_add_cancel t T, hψ.map_add, h, hW.flow_eq_self hψ a.2]
    rcases Finset.mem_insert.1 hbv with hbv | hbs
    · have hxb : x ≠ b.1 := fun h => hab <| Subtype.ext <| tendsto_nhds_unique hta <|
        tendsto_const_nhds.congr fun t => by rw [h, hW.flow_eq_self hψ b.2]
      obtain hb0 | hb1 : i b = 0 ∨ i b = 1 := by omega
      · have hc : IsLinearChart W b.1 0 ((e' b).restr U) :=
          hb0 ▸ (hcongr X b (hcX b)).segment (hcongr Y b (hcY b)) u
        exact hxb (IsLinearZero.eq_of_tendsto_atTop (p := b.1)
          ⟨Nat.zero_le 3, (e' b).restr U, hc.mem_atlas, hc.mem_source, hc.map_center,
            hc.differential_apply⟩ hψ hW.contMDiff_field htb)
      · obtain ⟨T, hT, hav⟩ := hpush ⟨b, hb1, hbv⟩ u hu W ψ hW.contMDiff_field hψ
          (fun z hz => by rw [hWZ, hone ⟨b, hb1, hbv⟩ z hz]) x hxb htb
        set p := ψ T x
        obtain ⟨ε, hεm, hε0⟩ : ∃ ε, f (ψ ε p) < m ∧ 0 < ε :=
          ((((hf.1.continuous.comp (hψ.continuous.comp (continuous_id.prodMk
              continuous_const))).tendsto' 0 _ (by simp [p, hψ.map_zero])).eventually
            (eventually_lt_nhds hT)).filter_mono nhdsWithin_le_nhds |>.and
              (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
        have hlim : Tendsto (fun t => Φ u t p) atBot (𝓝 a.1) := by
          refine ((hta.comp (tendsto_atBot_add_const_right _ T tendsto_id)).congr fun t =>
            hψ.map_add t T x).congr' ?_
          filter_upwards [eventually_le_atBot 0] with t ht
          exact (hψ.eqOn_of_forall_eq (hΦ u hu) hZp.contMDiff_field (a := t - 1) (b := ε)
            ⟨by linarith, hε0⟩ (fun w hw => hlowU (hmU _
              ((hW.monotone_height hψ hf.1 p hw.2.le).trans hεm.le)))
            ⟨by linarith, by linarith⟩).symm
        obtain ⟨t, σ, hσ, ht⟩ := ((hcX a).segment (hcY a) u).exists_flow_eq_axis (hΦ u hu)
          hZp.contMDiff_field (d := -1) (Or.inr rfl) (hr a) (hrt a) (l₀ := 2)
          (fun l hl => by
            have : (l : ℕ) < i a := by
              have h2 : (l : ℕ) ≠ 2 := fun h => hl (Fin.ext h)
              omega
            simp [morseSign, this])
          (hxa T) ((hlim.comp tendsto_neg_atTop_atBot).congr fun t => by rw [neg_one_mul]; rfl)
        refine hav ((e' a).symm ((σ * r a) • EuclideanSpace.single 2 1)) ?_ (-t)
          (by rw [← ht, (hΦ u hu).neg_apply])
        rcases hσ with rfl | rfl
        · exact ⟨(a, true), by simp⟩
        · exact ⟨(a, false), by simp⟩
    · have heq : ∀ t, Φ u t x = ψ t x := hψ.eq_of_forall_eq (hΦ u hu) hZp.contMDiff_field fun t =>
        hlowU (hmU _ (((hW.monotone_height hψ hf.1 x).ge_of_tendsto
          ((hf.1.continuous.tendsto _).comp htb) t).trans (hm _ (Or.inl hbs)).le))
      exact hno u hu (Φ u) (hΦ u hu) x a b ha hb hbs (hta.congr fun t => (heq t).symm)
        (htb.congr fun t => (heq t).symm)

end Sutured.Moves
