/-
The class modulo two of a link of a standard handlebody is given by its signs round the holes.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLongitude
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.HoleLift
import Canon.Other.Proofs.Lemmas.Skein.SpinSign.Degree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.LoopClass

/-!
# The class modulo two and the signs round the holes

The sign of the winding of a link under a map to the circle depends only on the class modulo two
of the link. In the standard handlebody of genus `g` the classes are at most `2 ^ g` in number and
the signs round the holes take every value, so these signs determine the class.

## Main results

* `Export.windingSign_eq_of_modTwoDegree_eq`
* `Export.modTwoDegree_eq_iff_holeAngle`
-/

noncomputable section

open Set Function Canon Canon.BHMVPlanar
open scoped Manifold ContDiff

namespace Export

/-- The sign of the winding under a differentiable map to the circle depends only on the class
modulo two. -/
theorem windingSign_eq_of_modTwoDegree_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [PathConnectedSpace M] (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {π : M → Circle} (hπ : MDifferentiable I 𝓘(ℝ, ℂ) fun x => (π x : ℂ)) {x₀ : M}
    {L L' : Canon.FramedLink I M}
    (h : Canon.Skein.modTwoDegree x₀ L = Canon.Skein.modTwoDegree x₀ L') :
    L.windingSign π = L'.windingSign π := by
  refine Canon.Skein.eq_of_modTwoDegree_eq (x₀ := x₀) o hE (fun L => L.windingSign π)
    (fun L L' h => FramedLink.windingSign_eq_of_isIsotopic
      (Topology.IsInducing.subtypeVal.continuous_iff.2 hπ.continuous) h)
    (fun L LA LB h => ?_) (fun L L' h => ?_) h
  · obtain ⟨φ, K, hφ, hL, hLA, hLB⟩ := h
    exact ⟨(FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLA).symm,
      (FramedLink.windingSign_eq_of_agreesWith hφ hπ hL hLB).symm⟩
  · obtain ⟨φ, hφ, hU⟩ := h
    have h0 : Canon.Skein.AgreesWith φ L.support ∅ L :=
      ⟨hU.1, by simp [Canon.Skein.localPiece]⟩
    exact (FramedLink.windingSign_eq_of_agreesWith hφ hπ h0 hU).symm

variable {g : ℕ} [PathConnectedSpace (standardHandlebodyUnion [g])]

omit [PathConnectedSpace (standardHandlebodyUnion [g])] in
/-- A finite set of holes is where a link has the sign `-1`. -/
theorem exists_windingSign_holeAngle (s : Finset (Hole [g])) :
    ∃ L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (∀ q, L.windingSign (holeAngle q) = if q ∈ s then -1 else 1) ∧
      (inSpace L).image ⊆ {x | ∃ q ∈ s, x 2 = ((q.2 : ℕ) + 1 : ℝ) / (g + 2)} := by
  classical
  have hlast : ∀ q : Hole [g], ((q.1 : ℕ) : ℝ) = 0 := fun q => by
    exact_mod_cast Nat.lt_one_iff.1 q.1.isLt
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨FramedLink.emptyLink _ _, fun q => ?_, fun x hx => ?_⟩
    · rw [if_neg (Finset.notMem_empty q)]
      rfl
    · obtain ⟨i, t, -⟩ := FramedLink.mem_image.1 hx
      exact i.elim0
  | insert a s ha ih =>
    obtain ⟨L, hsgn, himg⟩ := ih
    have hht : ∀ _i : Fin 1, ((a.2 : ℕ) + 1 : ℝ) / (g + 2) - 2 * (a.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      intro
      rw [hlast a, mul_zero, sub_zero]
      refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
      have : (a.2 : ℕ) < g := by
        simpa using a.2.isLt
      have : ((a.2 : ℕ) : ℝ) < g := mod_cast this
      linarith
    obtain ⟨C, hsupp, hmiss, hn, htr⟩ :=
      exists_circleStack a hht (Function.injective_of_subsingleton _)
    have hCimg : (inSpace C).image ⊆ {x | x 2 = ((a.2 : ℕ) + 1 : ℝ) / (g + 2)} := by
      rw [FramedLink.image, hsupp, image_iUnion]
      refine iUnion_subset fun i => ?_
      rw [LoopKind.proj_support]
      rintro x ⟨y, ⟨_, _, -, -, -, hy⟩, rfl⟩
      simpa [longitudeKind, circleShape] using hy
    have hCsgn : ∀ q, C.windingSign (holeAngle q) = if q = a then -1 else 1 := fun q => by
      by_cases hq : q = a
      · subst hq
        rw [if_pos rfl, windingSign_holeAngle_eq _ C htr hn, pow_one]
      · rw [if_neg hq, windingSign_holeAngle_eq q C (n := 0)
          (fun i t hmem => absurd hmem (Set.disjoint_left.1 (hmiss q hq)
            ((inSpace C).proj_band_mem_image i t)))
          (by rw [(hmiss q hq).inter_eq, encard_empty]; rfl), pow_zero]
    have hd : Disjoint C.image L.image := by
      rw [← disjoint_image_iff Subtype.val_injective]
      have hval : ∀ K : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
          Subtype.val '' K.image = (inSpace K).image := fun K => by
        simp [inSpace, FramedLink.image_map]
      rw [hval, hval]
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨q, hq, hq'⟩ := himg hx'
      have he := (hCimg hx).symm.trans hq'
      rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at he
      obtain ⟨qk, qj⟩ := q
      obtain ⟨ak, aj⟩ := a
      obtain rfl : qk = ak := Fin.ext ((Nat.lt_one_iff.1 qk.isLt).trans (Nat.lt_one_iff.1 ak.isLt).symm)
      obtain rfl : qj = aj := Fin.ext he.symm
      exact ha hq
    refine ⟨C.union L hd, fun q => ?_, fun x hx => ?_⟩
    · rw [FramedLink.windingSign_union _ _ _ hd, hCsgn, hsgn]
      by_cases hq : q = a
      · subst hq
        simp [ha]
      · simp [hq]
    · have hu : (inSpace (C.union L hd)).image = (inSpace C).image ∪ (inSpace L).image := by
        simp [inSpace, FramedLink.image_map, FramedLink.image_union, image_union]
      rcases hu.subset hx with h | h
      · exact ⟨a, Finset.mem_insert_self a s, hCimg h⟩
      · obtain ⟨q, hq, hq'⟩ := himg h
        exact ⟨q, Finset.mem_insert_of_mem hq, hq'⟩

/-- A group with `g` generators has at most `2 ^ g` classes modulo squares. -/
theorem exists_surjective_squareClass {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (f : ι → G) (hf : Subgroup.closure (range f) = ⊤) :
    Surjective fun s : Finset ι => ∏ i ∈ s, Canon.Skein.squareClass (f i) := by
  intro a
  obtain ⟨x, rfl⟩ := Canon.Skein.squareClass_surjective a
  have hx : x ∈ Subgroup.closure (range f) := hf ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨{i}, by simp⟩
  | one => exact ⟨∅, by simp⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨s, hs⟩ := ihy
    obtain ⟨t, ht⟩ := ihz
    simp only at hs ht ⊢
    rw [map_mul, ← hs, ← ht]
    clear hs ht
    induction t using Finset.induction_on generalizing s with
    | empty => exact ⟨s, by simp⟩
    | insert i t hi ih =>
      by_cases h : i ∈ s
      · obtain ⟨u, hu⟩ := ih (s.erase i)
        refine ⟨u, ?_⟩
        rw [hu, Finset.prod_insert hi, ← Finset.mul_prod_erase s _ h, mul_mul_mul_comm,
          Canon.Skein.squareQuotient_mul_self, one_mul]
      · obtain ⟨u, hu⟩ := ih (insert i s)
        refine ⟨u, ?_⟩
        rw [hu, Finset.prod_insert hi, Finset.prod_insert h, mul_right_comm, ← mul_assoc,
          mul_comm (∏ x ∈ s, _)]
        ac_rfl
  | inv y _ ihy =>
    obtain ⟨s, hs⟩ := ihy
    refine ⟨s, ?_⟩
    simp only at hs ⊢
    rw [map_inv, ← hs]
    exact (inv_eq_of_mul_eq_one_left (Canon.Skein.squareQuotient_mul_self _)).symm

/-- Two links of the standard handlebody have one class modulo two exactly when they have the
same signs round the holes. -/
theorem modTwoDegree_eq_iff_holeAngle (x₀ : standardHandlebodyUnion [g])
    {L L' : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g])} :
    Canon.Skein.modTwoDegree x₀ L = Canon.Skein.modTwoDegree x₀ L' ↔
      ∀ q, L.windingSign (holeAngle q) = L'.windingSign (holeAngle q) := by
  classical
  have hfwd : ∀ K K' : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      Canon.Skein.modTwoDegree x₀ K = Canon.Skein.modTwoDegree x₀ K' →
      ∀ q, K.windingSign (holeAngle q) = K'.windingSign (holeAngle q) := fun K K' h q =>
    windingSign_eq_of_modTwoDegree_eq (standardHandlebodyOrientation [g])
      finrank_euclideanSpace_fin (mdifferentiable_holeAngle q) h
  refine ⟨hfwd L L', fun h => ?_⟩
  let Q := Canon.Skein.SquareQuotient (FundamentalGroup (standardHandlebodyUnion [g]) x₀)
  have hgen : ∃ f : Fin g → FundamentalGroup (standardHandlebodyUnion [g]) x₀,
      Subgroup.closure (range f) = ⊤ := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined (HandlebodyGates.mark g 0) x₀
    refine ⟨fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath γ (LoopOperator.generator i), ?_⟩
    rw [range_comp', ← MonoidHom.coe_coe, ← MonoidHom.map_closure,
      LoopOperator.closure_range_generator]
    exact Subgroup.map_top_of_surjective _ (MulEquiv.surjective _)
  obtain ⟨f, hf⟩ := hgen
  have hsurj := exists_surjective_squareClass f hf
  have : Finite Q := Finite.of_surjective _ hsurj
  have hcard : Nat.card Q ≤ 2 ^ g := (Nat.card_le_card_of_surjective _ hsurj).trans (by simp)
  choose K hK _ using fun s : Finset (Hole [g]) => exists_windingSign_holeAngle s
  have hinj : Injective fun s => Canon.Skein.modTwoDegree x₀ (K s) := fun s t hst => by
    ext q
    have := hfwd _ _ hst q
    rw [hK, hK] at this
    by_cases h1 : q ∈ s <;> by_cases h2 : q ∈ t <;> simp_all
  have hholes : Fintype.card (Hole [g]) = g := by simp [Hole]
  have hbij : Bijective fun s => Canon.Skein.modTwoDegree x₀ (K s) := by
    have := Fintype.ofFinite Q
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, le_antisymm
      (Fintype.card_le_of_injective _ hinj) ?_⟩
    rw [← Nat.card_eq_fintype_card, Fintype.card_finset, hholes]
    exact hcard
  obtain ⟨s, hs⟩ := hbij.2 (Canon.Skein.modTwoDegree x₀ L)
  obtain ⟨t, ht⟩ := hbij.2 (Canon.Skein.modTwoDegree x₀ L')
  simp only at hs ht
  have hst : s = t := by
    ext q
    have := (hfwd _ _ hs q).trans ((h q).trans (hfwd _ _ ht q).symm)
    rw [hK, hK] at this
    by_cases h1 : q ∈ s <;> by_cases h2 : q ∈ t <;> simp_all
  rw [← hs, ← ht, hst]

end Export
