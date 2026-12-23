/-
Cone sets cover a matched piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FrontierCones

/-!
# Cone sets cover the piece

A weight on a frontier simplex of a matched piece is a combination of the pulled back vertices of
one member of the subdivision, as the map of the frontier is simplicial and one to one.  A weight
off the frontier is the centre of its support and a weight of smaller support.

## Main results

* `LowDimensionalTopology.Tower.exists_coneSet`: every weight is a combination on a cone set.
-/

open Set Function NormalSurfaces Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY dZ d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

/-- **Every weight is a combination on a cone set** of vertices in its support. -/
theorem exists_coneSet (hp : IsMatchedPiece s dY X g d P f π) (hR : IsSubdividedTarget s dY dZ R)
    {l : List ℕ} (hl : l ∈ d.2) {u : Fin (d.1 + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hul : ∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → u i = 0) :
    ∃ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
      IsConeSet dZ R d X g P S ∧ (∀ a, 0 ≤ c a) ∧ (∀ a ∈ S, a ∈ faceSet d.1 l) ∧
      (∀ a ∈ S, ∀ i, a i ≠ 0 → u i ≠ 0) ∧ ∑ a ∈ S, c a • a = u := by
  classical
  suffices ∀ (n : ℕ) (u : Fin (d.1 + 1) → ℝ), (∀ i, 0 ≤ u i) →
      (∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → u i = 0) →
      (Finset.univ.filter fun i => u i ≠ 0).card ≤ n →
      ∃ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
        IsConeSet dZ R d X g P S ∧ (∀ a, 0 ≤ c a) ∧ (∀ a ∈ S, a ∈ faceSet d.1 l) ∧
        (∀ a ∈ S, ∀ i, a i ≠ 0 → u i ≠ 0) ∧ ∑ a ∈ S, c a • a = u by
    exact this _ u hu hul le_rfl
  clear! u
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu hul hn
    set G := Finset.univ.filter fun i => u i ≠ 0 with hG
    have hGu : ∀ i, i ∈ G ↔ u i ≠ 0 := fun i => by simp [G]
    rcases G.eq_empty_or_nonempty with h0 | hne
    · refine ⟨∅, 0, ⟨by simp, ⟨l, hl, by simp⟩, by simp, by simp, by simp, fun v hv hS => ?_⟩,
        fun a => le_rfl, by simp, by simp, ?_⟩
      · obtain ⟨m, -, hvm⟩ := mem_space_iff_faceSet.1 hv
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra! h
          simpa [h] using hvm.1.2
        obtain ⟨a, ha, -⟩ := hS i hi
        simp at ha
      · funext i
        simpa using (not_not.1 fun h => by simp [← hGu, h0] at h : u i = 0).symm
    have hb : supportCentre G ∈ faceSet d.1 l := by
      refine mem_faceSet.2 ⟨⟨fun i => ?_, ?_⟩, fun i hi => not_not.1 fun h =>
        (hGu i).1 (supportCentre_ne_zero.1 h) (hul i hi)⟩
      · unfold supportCentre
        split_ifs <;> positivity
      · unfold supportCentre
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hne))]
    by_cases hfr : P (supportCentre G) ∈ frontier X
    · -- the pulled back member
      set m := ∑ i, u i
      have hm : 0 < m := Finset.sum_pos' (fun i _ => hu i)
        (let ⟨i, hi⟩ := hne; ⟨i, Finset.mem_univ i, (hu i).lt_of_ne' ((hGu i).1 hi)⟩)
      have hub : m⁻¹ • u ∈ faceSet d.1 l := mem_faceSet.2
        ⟨⟨fun i => mul_nonneg (inv_nonneg.2 hm.le) (hu i), by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hm.ne'⟩, fun i hi => by simp [hul i hi]⟩
      have hufr : P (m⁻¹ • u) ∈ frontier X := hp.frontier_faces _ (faceSet_member_subset hl hb) _
        (faceSet_member_subset hl hub) (fun i hi => by
          simp [show u i = 0 from not_not.1 fun h => supportCentre_ne_zero.2 ((hGu i).2 h) hi]) hfr
      obtain ⟨ζ, hζ, hζu⟩ := hR.image_eq.superset (edgeSet_subset _ (hp.bijOn.mapsTo hufr))
      obtain ⟨L, hL, hζL⟩ := mem_space_iff_faceSet.1 hζ
      set Z := Finset.univ.filter fun z => ζ z ≠ 0
      -- the weights over the vertices of the member
      have hv : ∀ z ∈ Z, ∃ v ∈ faceSet d.1 l, (∀ i, v i ≠ 0 → u i ≠ 0) ∧ P v ∈ frontier X ∧
          g (P v) = R (Pi.single z 1) := by
        intro z hz
        have hz' : ζ z ≠ 0 := by simpa [Z] using hz
        have hzf := List.mem_flatten.2 ⟨L, hL, mem_of_mem_faceSet hζL hz'⟩
        set y := R (Pi.single z 1) with hy
        obtain ⟨hy0, hy1⟩ := hR.single_mem_stdSimplex hzf
        have hGf : ∀ j, y j ≠ 0 → j ∈ G.image f := by
          intro j hj
          have h₁ : R ζ j ≠ 0 := ((mul_pos ((hζL.1.1 z).lt_of_ne' hz')
            ((hy0 j).lt_of_ne' hj)).trans_le (hR.mul_single_le hζ z j)).ne'
          rw [hζu, hp.linear_frontier _ (faceSet_member_subset hl hub) hufr, Finset.sum_apply] at h₁
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          have hui : m⁻¹ * u i ≠ 0 := left_ne_zero_of_mul hi
          rw [hp.vertex_frontier _ (faceSet_member_subset hl hub) hufr i hui] at hi
          refine Finset.mem_image.2 ⟨i, (hGu i).2 (right_ne_zero_of_mul hui), ?_⟩
          by_contra hne'
          exact right_ne_zero_of_mul hi (Pi.single_eq_of_ne (Ne.symm hne') _)
        choose! sec hsec hsec' using fun j (h : j ∈ G.image f) => Finset.mem_image.1 h
        let v : Fin (d.1 + 1) → ℝ := ∑ j ∈ G.image f, y j • Pi.single (sec j) 1
        have hy1' : ∑ j ∈ G.image f, y j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj => not_not.1 (mt (hGf j) hj)]
          exact hy1
        have hvl : v ∈ faceSet d.1 l := (convex_faceSet d.1 l).sum_mem
          (fun j _ => hy0 j) hy1' fun j hj => single_mem_faceSet (not_not.1 fun h =>
            (hGu _).1 (hsec j hj) (hul _ h))
        have hvu : ∀ i, v i ≠ 0 → u i ≠ 0 := fun i hi => by
          simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
          obtain ⟨j, hj, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
          obtain rfl : i = sec j := by
            by_contra h
            exact right_ne_zero_of_mul hne' (Pi.single_eq_of_ne h _)
          exact (hGu _).1 (hsec j hj)
        have hvfr : P v ∈ frontier X := hp.frontier_faces _ (faceSet_member_subset hl hub) _
          (faceSet_member_subset hl hvl) (fun i hi => not_not.1 fun h =>
            hvu i h (by simpa [hm.ne'] using hi)) hufr
        refine ⟨v, hvl, hvu, hvfr, ?_⟩
        obtain ⟨G₀, hG₀, hG₁⟩ := hp.exists_frontierLinear
        rw [hG₀ v (faceSet_member_subset hl hvl) hvfr, map_sum]
        have : ∀ j ∈ G.image f, G₀ (y j • Pi.single (sec j) 1) = y j • Pi.single j 1 := by
          intro j hj
          rw [map_smul]
          congr 1
          rw [hG₁, hp.vertex_frontier _ (faceSet_member_subset hl hub) hufr (sec j)
            (by simpa [hm.ne'] using (hGu _).1 (hsec j hj)), hsec' j hj]
        rw [Finset.sum_congr rfl this]
        conv_rhs => rw [pi_eq_sum_univ' y]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simp [show y j = 0 from not_not.1 (mt (hGf j) hj)]
      choose! v hvl hvu hvfr hvg using hv
      have hvp : ∀ z ∈ Z, IsPulledVertex dZ R d X g P (v z) := fun z hz =>
        ⟨faceSet_member_subset hl (hvl z hz), hvfr z hz, z, List.mem_flatten.2
          ⟨L, hL, mem_of_mem_faceSet hζL (by simpa [Z] using hz)⟩, hvg z hz⟩
      have hvinj : InjOn v (Z : Set (Fin (dZ.1 + 1))) := fun z hz w hw e => by
        have hzL := single_mem_faceSet (n := dZ.1)
          (mem_of_mem_faceSet hζL (by simpa [Z] using hz))
        have hwL := single_mem_faceSet (n := dZ.1)
          (mem_of_mem_faceSet hζL (by simpa [Z] using hw))
        have := hR.injOn (faceSet_member_subset hL hzL) (faceSet_member_subset hL hwL)
          ((hvg z hz).symm.trans ((congrArg (fun x => g (P x)) e).trans (hvg w hw)))
        by_contra hne'
        simpa [hne'] using congrFun this z
      let c : (Fin (d.1 + 1) → ℝ) → ℝ := fun a => ∑ z ∈ Z, if v z = a then m * ζ z else 0
      have hc : ∀ z ∈ Z, c (v z) = m * ζ z := fun z hz => by
        simp only [c]
        rw [Finset.sum_eq_single z (fun w hw hne' => if_neg fun e => hne' (hvinj hw hz e))
          (fun h => absurd hz h), if_pos rfl]
      have hmem : ∀ a ∈ Z.image v, a ∈ faceSet d.1 l ∧ IsPulledVertex dZ R d X g P a ∧
          ∀ i, a i ≠ 0 → u i ≠ 0 := fun a ha => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ha
        exact ⟨hvl z hz, hvp z hz, hvu z hz⟩
      refine ⟨Z.image v, c, ⟨fun a ha => .inl (hmem a ha).2.1, ⟨l, hl, fun a ha => (hmem a ha).1⟩,
        fun a ha b _ hac _ => absurd (hmem a ha).2.1.2.1 hac.1,
        fun a _ b hb _ hbc => absurd (hmem b hb).2.1.2.1 hbc.1,
        fun _ _ _ => ⟨L, hL, fun b hb _ => ?_⟩, fun w hw hS => ?_⟩,
        fun a => Finset.sum_nonneg fun z _ => by
          split_ifs
          exacts [mul_nonneg hm.le (hζL.1.1 z), le_rfl],
        fun a ha => (hmem a ha).1, fun a ha => (hmem a ha).2.2, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
        exact ⟨z, mem_of_mem_faceSet hζL (by simpa [Z] using hz), hvg z hz⟩
      · refine hp.frontier_faces _ (faceSet_member_subset hl hub) w hw (fun i hi => ?_) hufr
        by_contra hwi
        obtain ⟨a, ha, -, hai⟩ := hS i hwi
        exact (hmem a ha).2.2 i hai (by simpa [hm.ne'] using hi)
      rw [Finset.sum_image hvinj, Finset.sum_congr rfl fun z hz => by rw [hc z hz]]
      -- one point of the frontier
      have hsum : ∑ z ∈ Z, ζ z = 1 := by
        rw [Finset.sum_filter_ne_zero]
        exact hζL.1.2
      have hw : ∑ z ∈ Z, ζ z • v z ∈ faceSet d.1 l :=
        (convex_faceSet d.1 l).sum_mem (fun z _ => hζL.1.1 z) hsum hvl
      have hwfr : P (∑ z ∈ Z, ζ z • v z) ∈ frontier X := by
        refine hp.frontier_faces _ (faceSet_member_subset hl hub) _ (faceSet_member_subset hl hw)
          (fun i hi => ?_) hufr
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [show v z i = 0 from not_not.1 fun h => hvu z hz i h (by simpa [hm.ne'] using hi),
          mul_zero]
      have hgw : g (P (∑ z ∈ Z, ζ z • v z)) = g (P (m⁻¹ • u)) := by
        obtain ⟨G₀, hG₀, -⟩ := hp.exists_frontierLinear
        rw [hG₀ _ (faceSet_member_subset hl hw) hwfr, map_sum,
          Finset.sum_congr rfl fun z hz => by
            rw [map_smul, ← hG₀ _ (faceSet_member_subset hl (hvl z hz)) (hvfr z hz), hvg z hz],
          ← hζu, linearMap_eq_sum R ζ]
        exact Finset.sum_filter_of_ne fun z _ hz h0 => hz (by rw [h0, zero_smul])
      have heq := hp.injOn (faceSet_member_subset hl hw) (faceSet_member_subset hl hub)
        (hp.bijOn.injOn hwfr hufr hgw)
      rw [Finset.sum_congr rfl fun z _ => mul_smul m (ζ z) (v z), ← Finset.smul_sum, heq,
        smul_inv_smul₀ hm.ne']
    · -- a centre
      obtain ⟨i₀, hi₀, hmin⟩ := G.exists_min_image u hne
      have hcard : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.2 hne
      set t := u i₀ * G.card
      set u' := u - t • supportCentre G with hu'
      have hin : ∀ i ∈ G, u' i = u i - u i₀ := fun i hi => by
        simp [u', t, supportCentre, hi, hcard.ne']
      have hout : ∀ i ∉ G, u' i = 0 := fun i hi => by
        simp [u', supportCentre, hi, show u i = 0 from not_not.1 (mt (hGu i).2 hi)]
      have hsub : ∀ i, u' i ≠ 0 → u i ≠ 0 := fun i hi =>
        (hGu i).1 (by_contra fun h => hi (hout i h))
      obtain ⟨S, c, hS, hc, hSl, hSu, hsum⟩ := ih ((Finset.univ.filter fun i => u' i ≠ 0).card) (by
          refine lt_of_lt_of_le
            (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2
            ⟨i₀, hi₀, by simp [hin i₀ hi₀]⟩)) hn
          simpa [hGu] using hsub i (by simpa using hi)) u'
        (fun i => by
          by_cases hi : i ∈ G
          · rw [hin i hi]; exact sub_nonneg.2 (hmin i hi)
          · rw [hout i hi])
        (fun i hi => not_not.1 fun h => hsub i h (hul i hi)) le_rfl
      have hbS : supportCentre G ∉ S := fun h => by
        have := hSu _ h i₀ (supportCentre_ne_zero.2 hi₀)
        exact this (by rw [hin i₀ hi₀, sub_self])
      have hcore : IsCoreVertex d X P (supportCentre G) := ⟨hfr, G, rfl⟩
      have hbelow : ∀ a ∈ S, ∀ i, a i ≠ 0 → supportCentre G i ≠ 0 := fun a ha i hi =>
        supportCentre_ne_zero.2 ((hGu i).2 (hsub i (hSu a ha i hi)))
      have hnot : ∀ a, IsPulledVertex dZ R d X g P a → a ≠ supportCentre G := fun a ha e =>
        hfr (e ▸ ha.2.1)
      refine ⟨insert (supportCentre G) S, Function.update c (supportCentre G) t,
        ⟨?_, ⟨l, hl, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨.inr hcore, hS.vertex⟩
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨hb, hSl⟩
      · refine (Finset.forall_mem_insert _ _ _).2 ⟨(Finset.forall_mem_insert _ _ _).2
          ⟨fun _ _ => .inl fun i h => h, fun a ha _ _ => .inr (hbelow a ha)⟩,
          fun a ha => (Finset.forall_mem_insert _ _ _).2 ⟨fun _ _ => .inl (hbelow a ha),
            hS.core_chain a ha⟩⟩
      · refine (Finset.forall_mem_insert _ _ _).2 ⟨fun b _ h => absurd rfl (hnot _ h), fun a ha =>
          (Finset.forall_mem_insert _ _ _).2 ⟨fun _ _ => hbelow a ha, hS.pulled_below a ha⟩⟩
      · refine (Finset.forall_mem_insert _ _ _).2 ⟨fun h => absurd rfl (hnot _ h), fun a ha h => ?_⟩
        obtain ⟨L, hL, hLS⟩ := hS.over_member a ha h
        exact ⟨L, hL, (Finset.forall_mem_insert _ _ _).2 ⟨fun h' => absurd rfl (hnot _ h'), hLS⟩⟩
      · intro w hw hwS
        refine hS.frontier_face w hw fun i hi => ?_
        obtain ⟨a, ha, hap, hai⟩ := hwS i hi
        exact ⟨a, (Finset.mem_insert.1 ha).resolve_left (hnot a hap), hap, hai⟩
      · intro a
        by_cases e : a = supportCentre G
        · simp only [e, Function.update_self]
          exact mul_nonneg (hu i₀) hcard.le
        · simp [Function.update_of_ne e, hc a]
      · exact (Finset.forall_mem_insert _ _ _).2 ⟨hb, hSl⟩
      · exact (Finset.forall_mem_insert _ _ _).2
          ⟨fun i hi => (hGu i).1 (supportCentre_ne_zero.1 hi),
          fun a ha i hi => hsub i (hSu a ha i hi)⟩
      · rw [Finset.sum_insert hbS, Function.update_self, Finset.sum_congr rfl fun a ha => by
          rw [Function.update_of_ne (fun e : a = supportCentre G => hbS (e ▸ ha))], hsum, hu']
        abel

end LowDimensionalTopology.Tower
