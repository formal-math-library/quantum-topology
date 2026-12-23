/-
Collapsing the tree of tetrahedra.
-/
import Canon.Lemmas.EulerStructure.Vect.Degrees

/-!
# Collapsing the tree

Away from the root the tetrahedra are collapsed through their triangles towards the root, from the
largest rank down: a field which is the given one on the horn of such a tetrahedron is homotopic
to it relative to the horn, along the retraction of the tetrahedron to the horn.

## Main results

* `EulerVect.exists_hornHomotopy`: the homotopy on one tetrahedron.
* `EulerVect.exists_step_collapse`: the field is made the given one off the root.
-/

open Set Metric Function Filter AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [Nonempty M] {T : TriangulationB M}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [IsManifold 𝓘(ℝ, E3) ∞ M] in
/-- **The horn.**  Two fields without zeros on a tetrahedron which agree on the points where a
coordinate at the triangle `t` vanishes are homotopic relative to these points. -/
theorem exists_hornHomotopy (hι : IsImmersion E3 ι) {s t : Finset (Fin T.numVertices)}
    (hs : s ∈ T.faces) (hsc : s.card = 4) (hts : t ⊆ s) (htc : t.card = 3) (A : M → E3 →L[ℝ] E3)
    (hAb : ∀ x ∈ T.simplex s, Bijective (A x))
    (hAc : ContinuousOn (fun x => ambient ι x ∘L A x) (T.simplex s)) {g v : M → E3}
    (hg : Continuous fun x => ambient ι x (g x)) (hv : Continuous fun x => ambient ι x (v x))
    (hg0 : ∀ x ∈ T.simplex s, g x ≠ 0) (hv0 : ∀ x ∈ T.simplex s, v x ≠ 0)
    (hhorn : ∀ x ∈ T.simplex s, (∃ i ∈ t, coords T x i = 0) → g x = v x) :
    ∃ F : ℝ → M → E3,
      ContinuousOn (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2)) (Icc 0 1 ×ˢ T.simplex s) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.simplex s, F r x ≠ 0 ∧ F 0 x = g x ∧ F 1 x = v x ∧
        ((∃ i ∈ t, coords T x i = 0) → F r x = v x) := by
  classical
  obtain ⟨b, c, e, hbc, hbe, hce, rfl⟩ := Finset.card_eq_three.1 htc
  obtain ⟨a, has, hat⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b, c, e} : Finset (Fin T.numVertices)).card < s.card by rw [htc, hsc]; norm_num)
  set m : (Fin T.numVertices → ℝ) → ℝ := fun y => min (y b) (min (y c) (y e)) with hm
  set R : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun y i =>
    y i + m y * ((if i = a then 3 else 0) - if i ∈ ({b, c, e} : Finset _) then 1 else 0) with hR
  have hRc : Continuous R := continuous_pi fun i => by simp only [hR, hm]; fun_prop
  have hRmem : ∀ y ∈ closedFace s, R y ∈ closedFace s := by
    intro y hy
    have hm0 : 0 ≤ m y := le_min (hy.1.1 b) (le_min (hy.1.1 c) (hy.1.1 e))
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · show 0 ≤ R y i
      simp only [hR]
      by_cases hi : i ∈ ({b, c, e} : Finset _)
      · have hia : i ≠ a := fun h => hat (h ▸ hi)
        have hle : m y ≤ y i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _)
        rw [if_neg hia, if_pos hi]
        linarith
      · rw [if_neg hi, sub_zero]
        exact add_nonneg (hy.1.1 i) (mul_nonneg hm0 (by split_ifs <;> norm_num))
    · simp only [hR, Finset.sum_add_distrib, hy.1.2, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, htc]
      norm_num
    · have hia : i ≠ a := fun h => hi (h ▸ has)
      have hit : i ∉ ({b, c, e} : Finset _) := fun h => hi (hts h)
      simp only [hR, if_neg hia, if_neg hit, hy.2 i hi]
      ring
  have hRhorn : ∀ y : Fin T.numVertices → ℝ,
      ∃ i ∈ ({b, c, e} : Finset _), R y i = 0 := fun y => by
    have hne : ∀ i ∈ ({b, c, e} : Finset _), i ≠ a := fun i hi h => hat (h ▸ hi)
    rcases min_choice (y b) (min (y c) (y e)) with h | h
    · refine ⟨b, by simp, ?_⟩
      simp only [hR, if_neg (hne b (by simp)), if_pos (show b ∈ ({b, c, e} : Finset _) by simp)]
      rw [hm]; dsimp only; rw [h]; ring
    rcases min_choice (y c) (y e) with h' | h'
    · refine ⟨c, by simp, ?_⟩
      simp only [hR, if_neg (hne c (by simp)), if_pos (show c ∈ ({b, c, e} : Finset _) by simp)]
      rw [hm]; dsimp only; rw [h, h']; ring
    · refine ⟨e, by simp, ?_⟩
      simp only [hR, if_neg (hne e (by simp)), if_pos (show e ∈ ({b, c, e} : Finset _) by simp)]
      rw [hm]; dsimp only; rw [h, h']; ring
  have hRid : ∀ y ∈ closedFace s, (∃ i ∈ ({b, c, e} : Finset _), y i = 0) → R y = y := by
    rintro y hy ⟨i, hi, h0⟩
    have hm0 : m y = 0 := by
      refine le_antisymm ?_ (le_min (hy.1.1 b) (le_min (hy.1.1 c) (hy.1.1 e)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact h0 ▸ min_le_left _ _
      · exact h0 ▸ (min_le_right _ _).trans (min_le_left _ _)
      · exact h0 ▸ (min_le_right _ _).trans (min_le_right _ _)
    funext k
    simp [hR, hm0]
  set φ : (M → E3) → (Fin T.numVertices → ℝ) → E3 := fun u y =>
    framedCoord ι A u (extendMap T y)
  have hpt : ∀ y ∈ closedFace s, extendMap T y ∈ T.simplex s := fun y hy =>
    mem_simplex_iff_carrier_subset.2 (carrier_subset_iff.2 (by rwa [coords_extendMap hs hy]))
  have hφc : ∀ u : M → E3, Continuous (fun x => ambient ι x (u x)) →
      ContinuousOn (φ u) (closedFace s) := fun u hu =>
    (continuousOn_framedCoord hι hAc hAb hu).comp
      (continuousOn_extendMap.mono fun y hy => closedFace_subset_realization _ hs hy) hpt
  have hφ0 : ∀ u : M → E3, (∀ x ∈ T.simplex s, u x ≠ 0) → ∀ y ∈ closedFace s, φ u y ≠ 0 :=
    fun u hu y hy h0 => hu _ (hpt y hy)
      (by rw [← apply_framedCoord hι (hAb _ (hpt y hy)) u, show framedCoord ι A u _ = 0 from h0,
        map_zero])
  have hφe : ∀ y ∈ closedFace s, (∃ i ∈ ({b, c, e} : Finset _), y i = 0) → φ g y = φ v y :=
    fun y hy hh => by
      simp only [φ, framedCoord]
      rw [hhorn _ (hpt y hy) (by rw [coords_extendMap hs hy]; exact hh)]
  set P₁ : ℝ × M → Fin T.numVertices → ℝ := fun q =>
    (1 - 2 * q.1) • coords T q.2 + (2 * q.1) • R (coords T q.2)
  set P₂ : ℝ × M → Fin T.numVertices → ℝ := fun q =>
    (2 - 2 * q.1) • R (coords T q.2) + (2 * q.1 - 1) • coords T q.2
  have hy : ∀ x ∈ T.simplex s, coords T x ∈ closedFace s := fun x hx =>
    carrier_subset_iff.1 (mem_simplex_iff_carrier_subset.1 hx)
  have hP₁ : ∀ q : ℝ × M, q.1 ∈ Icc (0 : ℝ) (1 / 2) → q.2 ∈ T.simplex s → P₁ q ∈ closedFace s :=
    fun q hq hx => convex_closedFace s (hy _ hx) (hRmem _ (hy _ hx)) (by linarith [hq.2])
      (by linarith [hq.1]) (by ring)
  have hP₂ : ∀ q : ℝ × M, q.1 ∈ Icc (1 / 2 : ℝ) 1 → q.2 ∈ T.simplex s → P₂ q ∈ closedFace s :=
    fun q hq hx => convex_closedFace s (hRmem _ (hy _ hx)) (hy _ hx) (by linarith [hq.2])
      (by linarith [hq.1]) (by ring)
  set G : ℝ → M → E3 := fun r x => if r ≤ 1 / 2 then φ g (P₁ (r, x)) else φ v (P₂ (r, x))
  have hc0 : Continuous fun q : ℝ × M => coords T q.2 := continuous_coords.comp continuous_snd
  have hP₁c : Continuous P₁ :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).smul hc0).add
      ((continuous_const.mul continuous_fst).smul (hRc.comp hc0))
  have hP₂c : Continuous P₂ :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).smul (hRc.comp hc0)).add
      (((continuous_const.mul continuous_fst).sub continuous_const).smul hc0)
  have hGc : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Icc 0 1 ×ˢ T.simplex s) := by
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have hfr : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      have e1 : P₁ (q.1, q.2) = R (coords T q.2) := by simp [P₁, hfr]
      have e2 : P₂ (q.1, q.2) = R (coords T q.2) := by
        simp only [P₂, hfr]; norm_num
      show φ g (P₁ (q.1, q.2)) = φ v (P₂ (q.1, q.2))
      rw [e1, e2]
      exact hφe _ (hRmem _ (hy _ hq.1.2)) (hRhorn _)
    · refine (hφc g hg).comp hP₁c.continuousOn fun q hq => hP₁ q ⟨hq.1.1.1, ?_⟩ hq.1.2
      exact (isClosed_le continuous_fst continuous_const).closure_subset hq.2
    · refine (hφc v hv).comp hP₂c.continuousOn fun q hq => hP₂ q ⟨?_, hq.1.1.2⟩ hq.1.2
      exact closure_minimal (s := {q : ℝ × M | ¬ q.1 ≤ 1 / 2})
        (t := {q : ℝ × M | 1 / 2 ≤ q.1}) (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hq.2
  refine ⟨fun r x => A x (G r x), continuousOn_ambient_frame hAc hGc, fun r hr x hx =>
    ⟨fun h => ?_, ?_, ?_, fun hh => ?_⟩⟩
  · have h' := (map_eq_zero_iff (A x) (hAb x hx).injective).1 h
    simp only [G] at h'
    split_ifs at h' with hh
    · exact hφ0 g hg0 _ (hP₁ (r, x) ⟨hr.1, hh⟩ hx) h'
    · exact hφ0 v hv0 _ (hP₂ (r, x) ⟨(not_le.1 hh).le, hr.2⟩ hx) h'
  · have e0 : G 0 x = framedCoord ι A g x := by
      simp [G, P₁, φ, extendMap_coords]
    beta_reduce
    rw [e0, apply_framedCoord hι (hAb x hx)]
  · have e1 : G 1 x = framedCoord ι A v x := by
      norm_num [G, P₂, φ, extendMap_coords]
    beta_reduce
    rw [e1, apply_framedCoord hι (hAb x hx)]
  · have hyR := hRid _ (hy x hx) hh
    have eG : G r x = framedCoord ι A v x := by
      simp only [G, P₁, P₂, hyR, ← add_smul]
      split_ifs
      · rw [show 1 - 2 * r + 2 * r = (1 : ℝ) by ring, one_smul, hφe _ (hy x hx) hh]
        simp [φ, extendMap_coords]
      · rw [show 2 - 2 * r + (2 * r - 1) = (1 : ℝ) by ring, one_smul]
        simp [φ, extendMap_coords]
    beta_reduce
    rw [eG, apply_framedCoord hι (hAb x hx)]

variable [T2Space M] [CompactSpace M] {σ : Finset (Fin T.numVertices)}
  {rank : Finset (Fin T.numVertices) → ℕ}
  {tri : Finset (Fin T.numVertices) → Finset (Fin T.numVertices)} {Z : Set M}

open scoped Classical in
/-- **Collapse.**  A step makes a field which is the given one on the edges and free triangles the
given one off the root. -/
theorem exists_step_collapse (hι : IsImmersion E3 ι) (hp : IsPure T) (hσ : σ.card = 4)
    (hframe : ∀ s ∈ T.faces, ∃ A : M → E3 →L[ℝ] E3, (∀ x ∈ T.simplex s, Bijective (A x)) ∧
      ContinuousOn (fun x => ambient ι x ∘L A x) (T.simplex s))
    (htree : ∀ s ∈ T.faces, s.card = 4 → s ≠ σ → tri s ⊆ s ∧ (tri s).card = 3 ∧
      ∃ s' ∈ T.faces, s'.card = 4 ∧ tri s ⊆ s' ∧ rank s' < rank s)
    (htwo : ∀ F ∈ T.faces, F.card = 3 → ((Finset.univ : Finset (Finset (Fin T.numVertices))).filter
      fun s => s ∈ T.faces ∧ s.card = 4 ∧ F ⊆ s).card ≤ 2)
    (hZ : Z.Finite) (hZσ : ∀ z ∈ Z, carrier T z = σ) {g v : M → E3}
    (hg : Continuous fun x => ambient ι x (g x)) (hg0 : ∀ x ∉ Z, g x ≠ 0)
    (hv : Continuous fun x => ambient ι x (v x)) (hv0 : ∀ x, v x ≠ 0)
    (hgv : EqOn g v {x | (carrier T x).card ≤ 2 ∨ carrier T x ∈ freeTriangles T σ tri}) :
    ∃ g', Step ι Z g g' ∧ EqOn g' v {x | carrier T x ≠ σ} := by
  set K := {x | (carrier T x).card ≤ 2 ∨ carrier T x ∈ freeTriangles T σ tri}
  set R := (Finset.univ : Finset (Finset (Fin T.numVertices))).filter
    fun s => s ∈ T.faces ∧ s.card = 4 ∧ s ≠ σ
  have hR : ∀ {s}, s ∈ R ↔ s ∈ T.faces ∧ s.card = 4 ∧ s ≠ σ := fun {s} => by simp [R]
  suffices ∀ n, ∀ Q ⊆ R, (R \ Q).card = n → (∀ r ∈ Q, ∀ r' ∈ R \ Q, rank r' ≤ rank r) →
      ∀ g₁, Step ι Z g g₁ → EqOn g₁ v (K ∪ ⋃ r ∈ Q, T.simplex r) →
      ∃ g', Step ι Z g g' ∧ EqOn g' v (K ∪ ⋃ r ∈ R, T.simplex r) by
    obtain ⟨g', hs, he⟩ := this _ ∅ (Finset.empty_subset R) rfl (by simp) g (.refl hg hg0)
      fun x hx => hgv (hx.resolve_right (by simp))
    refine ⟨g', hs, fun x hx => he ?_⟩
    have h4 := hp.card_le (carrier_mem_faces x)
    rcases Nat.lt_or_ge (carrier T x).card 3 with h | h
    · exact Or.inl (Or.inl (by omega))
    rcases h.lt_or_eq with h | h
    · exact Or.inr (mem_biUnion (hR.2 ⟨carrier_mem_faces x, by omega, hx⟩)
        (mem_simplex_iff_carrier_subset.2 subset_rfl))
    by_cases hfree : carrier T x ∈ freeTriangles T σ tri
    · exact Or.inl (Or.inr hfree)
    rw [mem_freeTriangles] at hfree
    push Not at hfree
    obtain ⟨r, hr, hrc, hrσ, he'⟩ := hfree (carrier_mem_faces x) h.symm
    exact Or.inr (mem_biUnion (hR.2 ⟨hr, hrc, hrσ⟩)
      (mem_simplex_iff_carrier_subset.2 (he' ▸ (htree r hr hrc hrσ).1)))
  intro n
  induction n with
  | zero =>
    intro Q hQ hn _ g₁ hs₁ he₁
    exact ⟨g₁, hs₁, (hQ.antisymm (Finset.sdiff_eq_empty_iff_subset.1
      (Finset.card_eq_zero.1 hn))) ▸ he₁⟩
  | succ n ih =>
    intro Q hQ hn hord g₁ hs₁ he₁
    obtain ⟨s, hs, hmax⟩ := (R \ Q).exists_max_image rank (Finset.card_pos.1 (by omega))
    obtain ⟨hsR, hsQ⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨hsf, hsc, hsσ⟩ := hR.1 hsR
    obtain ⟨hts, htc, p, hpf, hpc, htp, hlt⟩ := htree s hsf hsc hsσ
    have htf : tri s ∈ T.faces := T.down_closed s hsf _ hts (Finset.card_pos.1 (by omega))
    have hnot : ∀ r ∈ Q, ¬ tri s ⊆ r := fun r hr htr => by
      obtain ⟨hrf, hrc, -⟩ := hR.1 (hQ hr)
      have hrs : r ≠ s := fun e => hsQ (e ▸ hr)
      have hrp : r ≠ p := fun e => by
        have := hord r hr s hs
        rw [e] at this
        omega
      have hps : p ≠ s := fun e => by rw [e] at hlt; omega
      have h3 : ({r, s, p} : Finset (Finset (Fin T.numVertices))).card = 3 :=
        Finset.card_eq_three.2 ⟨r, s, p, hrs, hrp, hps.symm, rfl⟩
      have := (Finset.card_le_card (show ({r, s, p} : Finset (Finset (Fin T.numVertices))) ⊆
          Finset.univ.filter fun q => q ∈ T.faces ∧ q.card = 4 ∧ tri s ⊆ q from fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · simp [hrf, hrc, htr]
        · simp [hsf, hsc, hts]
        · simp [hpf, hpc, htp])).trans (htwo _ htf htc)
      omega
    have hsimpQ : IsClosed (⋃ r ∈ Q, T.simplex r) :=
      Q.finite_toSet.isClosed_biUnion fun r _ => isClosed_simplex r
    have hKc : IsClosed K := by
      refine isClosed_setOf_carrier_mem
        (P := {r | r.card ≤ 2 ∨ r ∈ freeTriangles T σ tri}) ?_
      rintro r (hr | hr) t' ht' -
      · exact Or.inl ((Finset.card_le_card ht').trans hr)
      · rcases (Finset.card_le_card ht').lt_or_eq with h | h
        · exact Or.inl (by rw [(mem_freeTriangles.1 hr).2.1] at h; omega)
        · exact Or.inr (Finset.eq_of_subset_of_card_le ht' h.ge ▸ hr)
    have hnσ : ∀ r ∈ R, ∀ x ∈ T.simplex r, carrier T x ≠ σ := fun r hr x hx h => by
      have hsub := mem_simplex_iff_carrier_subset.1 hx
      rw [h] at hsub
      exact (hR.1 hr).2.2 (Finset.eq_of_subset_of_card_le hsub (by rw [(hR.1 hr).2.1, hσ])).symm
    have hd : Disjoint Z ((K ∪ ⋃ r ∈ Q, T.simplex r) ∪ T.simplex s) :=
      disjoint_left.2 fun x hx hxS => by
        rcases hxS with (h | h) | h
        · rcases h with h | h
          · rw [hZσ x hx, hσ] at h
            omega
          · have := (mem_freeTriangles.1 h).2.1
            rw [hZσ x hx, hσ] at this
            omega
        · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 h
          exact hnσ r (hQ hr) x hxr (hZσ x hx)
        · exact hnσ s hsR x h (hZσ x hx)
    obtain ⟨A, hAb, hAc⟩ := hframe s hsf
    obtain ⟨F, hF, hFp⟩ := exists_hornHomotopy hι hsf hsc hts htc A hAb hAc hs₁.1 hv
      (fun x hx => hs₁.2.1 x fun h => disjoint_left.1 hd h (Or.inr hx)) (fun x _ => hv0 x)
      fun x hx ⟨i, hi, hi0⟩ => he₁ (by
        have hsub := mem_simplex_iff_carrier_subset.1 hx
        have hne : carrier T x ≠ tri s := fun e =>
          mem_carrier.1 (e.symm ▸ hi : i ∈ carrier T x) hi0
        have hlt4 : (carrier T x).card < 4 := by
          by_contra h
          exact mem_carrier.1 ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm ▸ hts hi :
            i ∈ carrier T x) hi0
        rcases Nat.lt_or_ge (carrier T x).card 3 with h | h
        · exact Or.inl (Or.inl (by omega))
        by_cases hfree : carrier T x ∈ freeTriangles T σ tri
        · exact Or.inl (Or.inr hfree)
        rw [mem_freeTriangles] at hfree
        push Not at hfree
        obtain ⟨q, hqf, hqc, hqσ, he⟩ := hfree (carrier_mem_faces x) (by omega)
        obtain ⟨htq, htqc, q', hq'f, hq'c, htq', hlt'⟩ := htree q hqf hqc hqσ
        have hqs : q ≠ s := fun e => hne (by rw [← he, e])
        have hq's : q' = s := by
          by_contra hq's
          have hqq' : q ≠ q' := fun e => by rw [e] at hlt'; omega
          have := (Finset.card_le_card (show ({q, q', s} : Finset (Finset (Fin T.numVertices))) ⊆
              Finset.univ.filter fun w => w ∈ T.faces ∧ w.card = 4 ∧ tri q ⊆ w from fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · simp [hqf, hqc, htq]
            · simp [hq'f, hq'c, htq']
            · simp [hsf, hsc, he, hsub])).trans (htwo _ (he ▸ carrier_mem_faces x) htqc)
          rw [Finset.card_eq_three.2 ⟨q, q', s, hqq', hqs, hq's, rfl⟩] at this
          omega
        refine Or.inr (mem_biUnion ?_ (mem_simplex_iff_carrier_subset.2 (he ▸ htq)))
        by_contra hqQ
        have := hmax q (Finset.mem_sdiff.2 ⟨hR.2 ⟨hqf, hqc, hqσ⟩, hqQ⟩)
        rw [hq's] at hlt'
        omega)
    obtain ⟨g₂, hs₂, he₂⟩ := exists_step hι hZ.isClosed (hKc.union hsimpQ) (isClosed_simplex s)
      hd hs₁.1 hs₁.2.1 hv he₁ F hF (fun r hr x hx => (hFp r hr x hx).1)
      (fun x hx => (hFp 0 ⟨le_rfl, zero_le_one⟩ x hx).2.1)
      (fun x hx => (hFp 1 ⟨zero_le_one, le_rfl⟩ x hx).2.2.1)
      fun r hr x ⟨hxA, hx⟩ => (hFp r hr x hx).2.2.2 (by
        by_contra hno
        push Not at hno
        have hsub : tri s ⊆ carrier T x := fun i hi => mem_carrier.2 (hno i hi)
        rcases hxA with (h | h) | h
        · have := (Finset.card_le_card hsub).trans h
          omega
        · exact (mem_freeTriangles.1 h).2.2 s hsf hsc hsσ
            (Finset.eq_of_subset_of_card_le hsub (by rw [htc, (mem_freeTriangles.1 h).2.1]))
        · obtain ⟨r', hr', hxr⟩ := mem_iUnion₂.1 h
          exact hnot r' hr' (hsub.trans (mem_simplex_iff_carrier_subset.1 hxr)))
    refine ih (insert s Q) (Finset.insert_subset hsR hQ) ?_ (fun r hr r' hr' => ?_) g₂
      (hs₁.trans hs₂) ?_
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hs, hn]
      rfl
    · obtain ⟨hr'R, hr'n⟩ := Finset.mem_sdiff.1 hr'
      have hr'' : r' ∈ R \ Q :=
        Finset.mem_sdiff.2 ⟨hr'R, fun h => hr'n (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact hmax r' hr''
      · exact hord r hr r' hr''
    · rw [Finset.set_biUnion_insert]
      intro x hx
      refine he₂ ?_
      rcases hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

end EulerVect
