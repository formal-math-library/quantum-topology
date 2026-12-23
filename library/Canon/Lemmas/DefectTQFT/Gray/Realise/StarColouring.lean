/-
The colours of the link of a planar star.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.AngularOrder
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleChart
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading

/-!
# Colours of links in the order of the angle

Near a vertex with a planar star a picture may be a fan: finitely many rays carry signed surfaces
and between two rays there is the bulk reached from the direction `0` counterclockwise. Then every
ray runs through a vertex of the link, and the link is a coloured circle whose word is that of the
fan, read clockwise with the opposite signs.

## Main results

* `DefectTQFT.squareAngle_smul`
* `DefectTQFT.StratifiedComplex.IsPlanarStar.label_link_eq`
* `DefectTQFT.StratifiedComplex.IsPlanarStar.isColoured_of_fan`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- The angle only depends on the direction. -/
theorem squareAngle_smul {q : ℝ} (hq : 0 < q) (u : ℝ × ℝ) :
    squareAngle (q • u) = squareAngle u := by
  simp only [squareAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hq,
    ← mul_add, mul_div_mul_left _ _ hq.ne', mul_nonneg_iff_of_pos_left hq]

namespace StratifiedComplex.IsPlanarStar

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 1} {v : ℕ} {e : ℕ → ℝ × ℝ}

/-- If the stratum of a point of the open star is a function of its direction, then so is that of
a simplex of the link: it is read in the direction of any of its inner points. -/
theorem label_link_eq (h : IsPlanarStar P v e) {m : ℝ → Σ i, L i}
    (hm : ∀ x : P.Space, 0 < x.1 v → evalAt P e x ≠ 0 →
      P.labelAt x = some (m (squareAngle (evalAt P e x))))
    {s : Finset ℕ} (hs : s ∈ (P.link v).faces) {w : ℕ → ℝ} (hw : ∀ a ∈ s, 0 < w a)
    (hu : ∑ a ∈ s, w a • e a ≠ 0) :
    (P.link v).label s = some (m (squareAngle (∑ a ∈ s, w a • e a))) := by
  obtain ⟨hv, hne, hf⟩ := mem_faces_link.1 hs
  have hsum : 0 ≤ ∑ a ∈ s, w a := Finset.sum_nonneg fun a ha => (hw a ha).le
  set r : ℝ := 1 / (∑ a ∈ s, w a + 1) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r * ∑ a ∈ s, w a < 1 := by
    rw [hr, one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith
  obtain ⟨x, hxv, hxs, hx0, hxe⟩ := h.exists_point hf hv (fun a ha => (hw a ha).le) hr0.le hr1
  have hsupp : P.support x.1 = insert v s := by
    ext a
    rw [← ne_zero_iff_mem_support x a, Finset.mem_insert]
    by_cases hav : a = v
    · simp [hav, hxv.ne']
    · by_cases has : a ∈ s
      · simp [hxs a has, hr0.ne', (hw a has).ne', has]
      · simp [hx0 a hav has, hav, has]
  have hl := hm x hxv (by rw [hxe]; exact smul_ne_zero hr0.ne' hu)
  rw [labelAt, hsupp, hxe, squareAngle_smul hr0] at hl
  simpa [link, hv, hne.ne_empty] using hl

end StratifiedComplex.IsPlanarStar

namespace StratifiedComplex.IsPlanarStar

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {P : StratifiedComplex D.Label 1}
  {v : ℕ} {e : ℕ → ℝ × ℝ}

/-- When the picture at a planar star is the fan of the chain `l` from `s₀` to `s₀` at the angles
`φ`, the sign of a link vertex on a surface being that of its letter, the link is coloured and
its word is `l` read backwards with the opposite signs, starting in the bulk `s₀`. -/
theorem isColoured_of_fan (h : IsPlanarStar P v e) (C : CyclicOrder (P.link v))
    (hmono : StrictMonoOn (fun i => squareAngle (e (C.vertex i))) (Iio C.size))
    {s₀ : D.Label 3} {l : List (D.Label 2 × ℤˣ)} (hl : IsChainFrom A.data s₀ l s₀) {φ : ℕ → ℝ}
    (hφ : StrictMonoOn φ (Iio l.length)) (hφ4 : ∀ j < l.length, φ j ∈ Ico (0 : ℝ) 4)
    (hlab : ∀ x : P.Space, 0 < x.1 v → evalAt P e x ≠ 0 →
      P.labelAt x = some (stackMark A.source A.target s₀ (placed l fun j => -φ j)
        (-squareAngle (evalAt P e x))).stratum)
    (hsign : ∀ w ∈ (P.link v).vertices, ∀ y,
      stackMark A.source A.target s₀ (placed l fun j => -φ j) (-squareAngle (e w)) = .surface y →
        (P.link v).orient {w} = y.2) :
    C.IsColoured A.source A.target ∧ C.word = (l.map fun p => (p.1, -p.2)).reverse ∧
      (P.link v).label {C.vertex (C.size - 1), C.vertex C.size} = some ⟨3, s₀⟩ := by
  classical
  set n := l.length with hn
  set N := C.size with hN
  have hN3 : 3 ≤ N := C.three_le
  set θ : ℕ → ℝ := fun i => squareAngle (e (C.vertex i)) with hθ
  set bulk : ℕ → D.Label 3 := bulkAfter A.source A.target s₀ l with hbulk
  have hanti : StrictAntiOn (fun j => -φ j) (Iio n) := fun a ha b hb hab =>
    neg_lt_neg (hφ ha hb hab)
  -- the picture in a direction
  have hbetween : ∀ {k : ℕ} {t : ℝ}, k ≤ n → (∀ j < k, φ j < t) →
      (∀ j, k ≤ j → j < n → t < φ j) →
      stackMark A.source A.target s₀ (placed l fun j => -φ j) (-t) = .bulk (bulk k) :=
    fun {k t} hk h1 h2 => stackMark_placed_between s₀ hk (fun j hj => neg_lt_neg (h1 j hj))
      fun j hj hj' => neg_lt_neg (h2 j hj hj')
  have hlevel : ∀ j (hj : j < n),
      stackMark A.source A.target s₀ (placed l fun j => -φ j) (-φ j) = .surface l[j] :=
    fun j hj => stackMark_placed_level s₀ hanti hj
  have hlink : ∀ {s : Finset ℕ}, s ∈ (P.link v).faces → ∀ {w : ℕ → ℝ}, (∀ a ∈ s, 0 < w a) →
      ∑ a ∈ s, w a • e a ≠ 0 → (P.link v).label s =
        some (stackMark A.source A.target s₀ (placed l fun j => -φ j)
          (-squareAngle (∑ a ∈ s, w a • e a))).stratum := fun hs _ hw hu =>
    h.label_link_eq (m := fun t =>
      (stackMark A.source A.target s₀ (placed l fun j => -φ j) (-t)).stratum) hlab hs hw hu
  -- consecutive vertices turn to the left
  have hcross : ∀ i, 0 < planeCross (e (C.vertex i)) (e (C.vertex (i + 1))) := by
    intro i
    obtain ⟨hv, -, hf⟩ := mem_faces_link.1 (C.edge_mem i)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rcases (C.vertex_ne_succ i).lt_or_gt with hlt | hlt
    · have h1 := h.orient_link hv.1 hv.2 hlt hf
      rw [C.orient_edge i, if_pos hlt] at h1
      simpa using h1
    · have h1 := h.orient_link hv.2 hv.1 hlt (by rwa [Finset.pair_comm])
      rw [Finset.pair_comm, C.orient_edge i, if_neg hlt.not_gt, planeCross_swap] at h1
      simpa using h1
  -- every ray runs through a vertex
  have hray : ∀ j < n, ∃ i < N, θ i = φ j := by
    intro j hj
    by_contra hno
    push Not at hno
    obtain ⟨hu, hut⟩ := squareAngle_squareDir (hφ4 j hj)
    set u := squareDir (φ j)
    obtain ⟨a, b, ha, hb, hf, hab, hpos, hau, hub⟩ := h.exists_angle hu fun a ha he => by
      obtain ⟨i, hi, hs⟩ := (C.isSome_label {a}).1 ha
      rcases hs with hs | hs
      · rw [Finset.singleton_inj] at hs
        exact hno i hi (by simp only [hθ, ← hs, he, hut])
      · exact absurd (congrArg Finset.card hs)
          (by rw [Finset.card_pair (C.vertex_ne_succ i), Finset.card_singleton]; omega)
    obtain ⟨hva, -⟩ := mem_vertices_link.1 ha
    obtain ⟨hvb, -⟩ := mem_vertices_link.1 hb
    have hs : ({a, b} : Finset ℕ) ∈ (P.link v).faces :=
      mem_faces_link.2 ⟨by simp [hva, hvb], by simp, hf⟩
    have hsum : ∑ c ∈ ({a, b} : Finset ℕ), (if c = a then planeCross u (e b) /
        planeCross (e a) (e b) else planeCross (e a) u / planeCross (e a) (e b)) • e c = u := by
      rw [Finset.sum_pair hab, if_pos rfl, if_neg hab.symm]
      have := hpos.ne'
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff this] <;>
        simp only [planeCross] <;> ring
    have hl' := hlink hs (w := fun c => if c = a then planeCross u (e b) /
        planeCross (e a) (e b) else planeCross (e a) u / planeCross (e a) (e b))
      (fun c _ => by split_ifs <;> positivity) (by rw [hsum]; exact hu)
    rw [hsum, hut, hlevel j hj] at hl'
    have hc := (P.link v).card_le hl'
    rw [Finset.card_pair hab] at hc
    norm_num [Mark.stratum] at hc
  choose! g hgN hgθ using hray
  have hg : StrictMonoOn g (Iio n) := fun a ha b hb hab => by
    have h1 : θ (g a) < θ (g b) := by rw [hgθ a ha, hgθ b hb]; exact hφ ha hb hab
    exact (hmono.lt_iff_lt (hgN a ha) (hgN b hb)).1 h1
  -- the number of rays before a vertex
  have hex : ∀ i, ∃ c ≤ n, ∀ j < n, (j < c ↔ g j < i) := by
    intro i
    have hex' : ∃ c, n ≤ c ∨ i ≤ g c := ⟨n, .inl le_rfl⟩
    refine ⟨Nat.find hex', Nat.find_le (.inl le_rfl), fun j hj => ⟨fun hjc => ?_, fun hji => ?_⟩⟩
    · have h1 := Nat.find_min hex' hjc
      omega
    · by_contra hjc
      rcases Nat.find_spec hex' with h1 | h1
      · omega
      · have h2 : g (Nat.find hex') ≤ g j :=
          hg.monotoneOn (show _ < n by omega) hj (not_lt.1 hjc)
        omega
  choose cnt hcnt hcnt' using hex
  have hcnt0 : cnt 0 = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    have := (hcnt' 0 0 (hpos.trans_le (hcnt 0))).1 hpos
    omega
  have hcntN : cnt N = n := le_antisymm (hcnt N) (not_lt.1 fun hlt =>
    absurd ((hcnt' N _ hlt).2 (hgN _ hlt)) (lt_irrefl _))
  have hend : bulk n = s₀ := IsChainFrom.bulkAfter_length hl
  -- the vertices
  have hvtx : ∀ i < N, (∃ j, ∃ hj : j < n, g j = i ∧
        (P.link v).label {C.vertex i} = some ⟨2, (l[j]).1⟩ ∧
        (P.link v).orient {C.vertex i} = (l[j]).2 ∧ cnt i = j ∧ cnt (i + 1) = j + 1) ∨
      (P.link v).label {C.vertex i} = some ⟨3, bulk (cnt i)⟩ ∧ cnt (i + 1) = cnt i := by
    intro i hi
    have hl' := hlink (s := {C.vertex i}) (C.vertex_mem i) (w := fun _ => 1)
      (fun _ _ => one_pos) (by simpa using h.ne_zero (C.vertex_mem i))
    rw [Finset.sum_singleton, one_smul] at hl'
    by_cases hex : ∃ j < n, g j = i
    · obtain ⟨j, hj, rfl⟩ := hex
      have hm := hlevel j hj
      rw [← hgθ j hj] at hm
      have hmem : ∀ {k}, k ≤ n → (∀ j' < n, (j' < k ↔ g j' < g j)) → k = j := fun {k} hk hk' =>
        le_antisymm (not_lt.1 fun hjk => by have := (hk' j hj).1 hjk; omega)
          (not_lt.1 fun hkj => by
            have := (hk' k (by omega)).2 (hg (show k < n by omega) hj hkj)
            omega)
      refine .inl ⟨j, hj, rfl, ?_, hsign _ (C.vertex_mem _) _ hm, hmem (hcnt _) (hcnt' _), ?_⟩
      · simp only [hθ] at hm
        rw [hl', hm]
        rfl
      · refine le_antisymm (not_lt.1 fun hlt => ?_) ?_
        · have h1 : j + 1 < n := lt_of_lt_of_le hlt (hcnt _)
          have h2 := hg hj (show j + 1 < n from h1) (Nat.lt_succ_self j)
          have h3 := (hcnt' _ _ h1).1 hlt
          omega
        · exact (hcnt' (g j + 1) j hj).2 (Nat.lt_succ_self _)
    · push Not at hex
      have hsame : cnt (i + 1) = cnt i := le_antisymm
        (not_lt.1 fun hlt => by
          have hj : cnt i < n := lt_of_lt_of_le hlt (hcnt _)
          have h1 := (hcnt' _ _ hj).1 hlt
          have h2 := hex _ hj
          have := (hcnt' i _ hj).2 (by omega)
          omega)
        (not_lt.1 fun hlt => by
          have hj : cnt (i + 1) < n := lt_of_lt_of_le hlt (hcnt _)
          have h1 := (hcnt' _ _ hj).1 hlt
          have := (hcnt' (i + 1) _ hj).2 (by omega)
          omega)
      refine .inr ⟨?_, hsame⟩
      have hm := hbetween (t := θ i) (hcnt i) (fun j hj => by
          have hjn : j < n := hj.trans_le (hcnt i)
          rw [← hgθ j hjn]
          exact hmono (hgN j hjn) hi ((hcnt' i j hjn).1 hj))
        (fun j hj hjn => by
          rw [← hgθ j hjn]
          refine hmono hi (hgN j hjn) (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hex j hjn).symm)
          have := (hcnt' i j hjn).2 hlt
          omega)
      simp only [hθ] at hm
      rw [hl', hm]
      rfl
  -- the edges
  have hedge : ∀ i < N, (P.link v).label {C.vertex i, C.vertex (i + 1)} =
      some ⟨3, bulk (cnt (i + 1))⟩ := by
    intro i hi
    have hc := hcross i
    set u := e (C.vertex i)
    set w := e (C.vertex (i + 1))
    have hsum : ∑ a ∈ ({C.vertex i, C.vertex (i + 1)} : Finset ℕ), (1 : ℝ) • e a = u + w := by
      simp [Finset.sum_pair (C.vertex_ne_succ i), u, w]
    have hu1 : 0 < planeCross u (u + w) := by
      rw [show planeCross u (u + w) = planeCross u w by simp [planeCross]; ring]
      exact hc
    have hu2 : 0 < planeCross (u + w) w := by
      rw [show planeCross (u + w) w = planeCross u w by simp [planeCross]; ring]
      exact hc
    have hne : u + w ≠ 0 := fun h0 => by simp [h0, planeCross] at hu1
    have hl' := hlink (C.edge_mem i) (w := fun _ => 1) (fun _ _ => one_pos) (by rwa [hsum])
    rw [hsum] at hl'
    have hb := (isBetween_iff (h.ne_zero (C.vertex_mem i)) hne
      (h.ne_zero (C.vertex_mem (i + 1))) hc).2 ⟨hu1, hu2⟩
    set t := squareAngle (u + w)
    change IsBetween (θ i) t (θ (i + 1)) at hb
    rcases (by omega : i + 1 < N ∨ i + 1 = N) with hi' | hi'
    · have h12 : θ i < θ (i + 1) := hmono hi hi' (Nat.lt_succ_self i)
      obtain ⟨ht1, ht2⟩ : θ i < t ∧ t < θ (i + 1) := by
        rcases hb with hb | ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hb
        · linarith
        · linarith
      rw [hl', hbetween (hcnt (i + 1)) (fun j hj => ?_) (fun j hj hjn => ?_)]
      · rfl
      · have hjn : j < n := hj.trans_le (hcnt _)
        have := (hcnt' _ j hjn).1 hj
        rw [← hgθ j hjn]
        exact (hmono.monotoneOn (hgN j hjn) hi (by omega)).trans_lt ht1
      · have h1 : ¬g j < i + 1 := fun hlt => by
          have := (hcnt' _ j hjn).2 hlt
          omega
        rw [← hgθ j hjn]
        exact ht2.trans_le (hmono.monotoneOn hi' (hgN j hjn) (by omega))
    · have h0 : θ (i + 1) = θ 0 := by
        simp only [hθ]
        rw [hi', hN, ← Nat.zero_add C.size, C.periodic 0]
      have h12 : θ 0 < θ i := hmono (Nat.lt_of_lt_of_le (by norm_num) hN3) hi (by omega)
      rw [hl', hi', hcntN, hend]
      rw [h0] at hb
      rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
      · linarith
      · rw [hbetween (k := 0) (Nat.zero_le _) (fun j hj => absurd hj (Nat.not_lt_zero j))
          fun j _ hjn => ?_]
        · rfl
        · rw [← hgθ j hjn]
          exact b1.trans_le (hmono.monotoneOn (Nat.lt_of_lt_of_le (by norm_num) hN3) (hgN j hjn)
            (Nat.zero_le _))
      · rw [hbetween (k := n) le_rfl (fun j hjn => ?_) fun j hj hjn => absurd hj (not_le.2 hjn),
          hend]
        · rfl
        · rw [← hgθ j hjn]
          exact (hmono.monotoneOn (hgN j hjn) hi (by have := hgN j hjn; omega)).trans_lt b2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · -- the regions beside the vertex `(i + 1) % N`
    set m := (i + 1) % N
    have hm : m < N := Nat.mod_lt _ (by omega)
    set k := i % N
    have hk : k < N := Nat.mod_lt _ (by omega)
    have e0 : C.vertex i = C.vertex k := (C.periodic.map_mod_nat i).symm
    have e1 : C.vertex (i + 1) = C.vertex m := (C.periodic.map_mod_nat _).symm
    have e1' : C.vertex (i + 1) = C.vertex (k + 1) :=
      C.vertex_eq_iff.2 (Nat.mod_add_mod i C.size 1).symm
    have e2 : C.vertex (i + 2) = C.vertex (m + 1) :=
      C.vertex_eq_iff.2 (Nat.mod_add_mod (i + 1) C.size 1).symm
    have hbefore : (P.link v).label {C.vertex i, C.vertex (i + 1)} = some ⟨3, bulk (cnt m)⟩ := by
      rw [e0, e1', hedge k hk]
      rcases (by omega : k + 1 < N ∨ k + 1 = N) with hk' | hk'
      · rw [show m = k + 1 by rw [← Nat.mod_eq_of_lt hk']; exact (Nat.mod_add_mod i N 1).symm]
      · rw [show m = 0 by
          rw [show m = (k + 1) % N from (Nat.mod_add_mod i N 1).symm, hk', Nat.mod_self],
          hk', hcntN, hend, hcnt0]
        rfl
    have hafter : (P.link v).label {C.vertex (i + 1), C.vertex (i + 2)} =
        some ⟨3, bulk (cnt (m + 1))⟩ := by
      rw [e1, e2, hedge m hm]
    rw [hbefore, hafter, e1]
    rcases hvtx m hm with ⟨j, hj, -, hlab', hor, hc0, hc1⟩ | ⟨hlab', hc1⟩
    · refine .inr ⟨_, hlab', ?_⟩
      rw [hor, hc0, hc1]
      obtain ⟨-, hdrop⟩ := IsChainFrom.take_drop hl (k := j) hj.le
      erw [List.drop_eq_getElem_cons hj] at hdrop
      have h1 : bulk j = DefectData₃.signedEnd A.source A.target l[j] := hdrop.1.symm
      have h2 : bulk (j + 1) = DefectData₃.signedEnd A.target A.source l[j] := by
        simp [hbulk, bulkAfter, List.getElem?_eq_getElem hj]
      rw [h1, h2]
      rcases Int.units_eq_one_or (l[j]).2 with ho | ho <;> simp [DefectData₃.signedEnd, ho]
    · exact .inl ⟨bulk (cnt m), hlab', rfl, by rw [hc1]⟩
  · -- the surfaces in the order of the vertices
    have key : ∀ i ≤ N, C.wallsBefore i = (l.take (cnt i)).map fun p => (p.1, -p.2) := by
      intro i hi
      induction i with
      | zero => simp [hcnt0, CyclicOrder.wallsBefore]
      | succ i ih =>
        rw [C.wallsBefore_succ, ih (by omega)]
        rcases hvtx i (by omega) with ⟨j, hj, -, hlab', hor, hc0, hc1⟩ | ⟨hlab', hc1⟩
        · rw [show C.wall i = some ((l[j]).1, -(l[j]).2) by simp [CyclicOrder.wall, hlab', hor],
            hc0, hc1, List.take_succ_eq_append_getElem hj, List.map_append]
          rfl
        · rw [show C.wall i = none by simp [CyclicOrder.wall, hlab'], hc1]
          simp
    rw [CyclicOrder.word, key N le_rfl, hcntN, hn, List.take_length]
  · have h1 := hedge (N - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega), hcntN, hend] at h1
    exact h1

end StratifiedComplex.IsPlanarStar

end DefectTQFT

end
