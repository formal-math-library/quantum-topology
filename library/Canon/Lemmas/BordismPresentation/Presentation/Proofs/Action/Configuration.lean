/-
Humphries systems as configurations of Wajnryb's presentation, and the action through them.
-/
import Canon.Lyubashenko.Proofs.MappingClass.SurfaceAction
import Canon.Surface.HumphriesSystem
import Canon.Surface.Wajnryb.Proofs.Relations.ModelNeighbourhood

/-!
# Actions through a Humphries system

The curve `c 0` of a Humphries system misses the chain but for one crossing with `c 4`, in one of
the two gaps next to the crossing with `c 3`.  So up to isotopy it is one of the two boundary
circles of a neighbourhood of `c 1, c 2, c 3`, and the system is a configuration of Wajnryb's
presentation.  Hence twists along handles with the relations of a closed surface are the images
of the Dehn twists about the curves of any Humphries system under one homomorphism.

## Main results

* `BordismPresentation.Action.exists_isWajnrybNeighbourhood`: the configuration of a system.
* `BordismPresentation.Action.exists_systemAction`,
  `BordismPresentation.Action.exists_systemAction_inv`: the actions through a system.
-/

open Set Function Surface
open Canon Canon.StandardSurface Canon.HandlebodyProfile
open scoped Manifold ContDiff

noncomputable section

universe v

namespace BordismPresentation.Action

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {c : ℕ → Set S}

/-- In genus two and more the labels are `0, …, 2 g`. -/
theorem mem_humphriesIndices (hg : 2 ≤ g) {i : ℕ} (hi : i ≤ 2 * g) : i ∈ humphriesIndices g := by
  rw [humphriesIndices, if_pos hg, Finset.mem_range]
  omega

omit [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The positive labels of a Humphries system form a chain. -/
theorem isCurveChain_of_isHumphriesSystem (hg : 2 ≤ g) (hc : IsHumphriesSystem g c) :
    IsCurveChain fun i : Fin (2 * g) => c (i + 1) where
  isSimpleClosedCurve i :=
    (hc.isNonseparatingCurve _ (mem_humphriesIndices hg (by omega))).1
  crossOnce i j hij := hc.crossOnce _ (mem_humphriesIndices hg (by omega)) _
    (mem_humphriesIndices hg (by omega)) (.inl ⟨by omega, by omega⟩)
  disjoint i j hij := hc.disjoint _ (mem_humphriesIndices hg (by omega)) _
    (mem_humphriesIndices hg (by omega)) (by omega) fun h => by
      rcases h with h | h | h | h <;> omega

/-- A curve which misses a full chain but for one crossing with the fourth member is isotopic to
a boundary circle of a neighbourhood of the first three. -/
theorem exists_isWajnrybNeighbourhood_of_crossOnce (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) (hC : IsSimpleClosedCurve (c 0))
    (hd : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (c 0) (c i)) (h4 : CrossOnce (c 0) (c 4)) :
    ∃ C₀ d N, IsWajnrybNeighbourhood g (update c 0 C₀) d N ∧
      IsotopicWithCompactSupport C₀ (c 0) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have hn : 4 ≤ 2 * g := by omega
  obtain ⟨c', d, N, hcc, hN⟩ := hc.exists_isChainNeighbourhood Sg hg
  have hupd : ∀ X : Set S, update c' 0 X = update c 0 X := fun X => funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  have hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1) := by
    rwa [show (fun i : Fin (2 * g) => c' (i + 1)) = fun i : Fin (2 * g) => c (i + 1) from
      funext fun i => hcc _ (by omega)]
  have hd' : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (c 0) (c' i) := fun i h1 hi hi4 => by
    rw [hcc i (by omega)]
    exact hd i h1 hi hi4
  have h4' : CrossOnce (c 0) (c' 4) := by rwa [hcc 4 (by norm_num)]
  obtain ⟨P⟩ := hc'.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨Q, x, y, hx, hy, hxc, hyd⟩ := hN.exists_crossings P hg
  set r : ℝ := if 5 ≤ 2 * g then 1 / 2 else 1
  have hgap : ∀ lo : ℝ, lo = 0 ∨ lo = -r → Q.IsGap lo (lo + r) := by
    intro lo hlo t ht k
    have hr : r ≤ 1 := by simp only [r]; split_ifs <;> norm_num
    refine ⟨fun e => ?_, fun h5 e => ?_⟩
    · rcases hlo with rfl | rfl
      · have h1 : (0 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 1 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
      · have h1 : (-1 : ℝ) < k := by linarith [ht.1]
        have h2 : (k : ℝ) < 0 := by linarith [ht.2]
        norm_cast at h1 h2
        omega
    · have hr' : r = 1 / 2 := if_pos h5
      have h1 : (-1 : ℝ) < k := by rcases hlo with rfl | rfl <;> linarith [ht.1]
      have h2 : (k : ℝ) < 0 := by rcases hlo with rfl | rfl <;> linarith [ht.2]
      norm_cast at h1 h2
      omega
  -- the crossing, seen in the fourth strip
  obtain ⟨φ, -, hφ, -⟩ := h4'
  obtain ⟨hp, hp4⟩ := hφ.symm.subset (mem_singleton (φ (0, 0)))
  rw [← Q.range_core 4 (by norm_num) hn] at hp4
  obtain ⟨s, hs⟩ := hp4
  have hs' : Q.strip 4 (s : ℂ) ∈ c 0 := by
    rw [show Q.strip 4 (s : ℂ) = φ (0, 0) from hs]
    exact hp
  have hshift : ∀ (t : ℝ) (k : ℤ), Q.strip 4 ((t + k : ℝ) : ℂ) = Q.strip 4 (t : ℂ) := fun t k => by
    rw [← Q.periodic 4 (t : ℂ) k]
    push_cast
    rfl
  have h3 : Q.strip 4 ((0 : ℝ) : ℂ) ∈ c' 3 :=
    (Q.strip_four_mem_three hn (by simpa using Q.width_pos) (by simpa using Q.width_pos)).2
      (by simp)
  have h5 : 5 ≤ 2 * g → Q.strip 4 ((1 / 2 : ℝ) : ℂ) ∈ c' 5 := fun h => by
    rw [← Q.range_core 5 (by norm_num) (by omega)]
    refine ⟨0, ?_⟩
    show Q.strip 5 _ = _
    rw [Q.cross 4 (by norm_num) (by omega) ((0 : ℝ) : ℂ) (by simpa using Q.width_pos)
      (by simpa using Q.width_pos)]
    simp
  set t := s - round s
  have ht : Q.strip 4 (t : ℂ) ∈ c 0 := by
    rw [← hshift t (round s), show t + (round s : ℝ) = s by simp [t]]
    exact hs'
  obtain ⟨hl, hu⟩ := abs_le.1 (abs_sub_round s : |t| ≤ 1 / 2)
  have ht0 : t ≠ 0 := fun e => disjoint_left.1 (hd' 3 (by norm_num) (by omega) (by norm_num))
    (e ▸ ht) h3
  have hth : 5 ≤ 2 * g → t ≠ 1 / 2 ∧ t ≠ -(1 / 2) := fun h => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · exact disjoint_left.1 (hd' 5 (by norm_num) h (by norm_num)) (e ▸ ht) (h5 h)
    · refine disjoint_left.1 (hd' 5 (by norm_num) h (by norm_num)) ?_ (h5 h)
      have := hshift t 1
      rw [e, show (-(1 / 2) : ℝ) + ((1 : ℤ) : ℝ) = 1 / 2 by norm_num] at this
      rw [this]
      exact e ▸ ht
  have hz : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 4 → Disjoint (c' 0) (c' i) :=
    fun i h1 hi hi4 => hN.disjoint_zero (by omega) hi4 hi
  by_cases hside : 0 < t ∨ ¬5 ≤ 2 * g
  · refine ⟨c' 0, d, N, by rwa [← hupd, update_eq_self], ?_⟩
    obtain ⟨u, hu01, huC⟩ : ∃ u ∈ Ioo (0 : ℝ) (0 + r), Q.strip 4 (u : ℂ) ∈ c 0 := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have h5' := hside.resolve_left hneg.not_gt
        refine ⟨t + ((1 : ℤ) : ℝ), ⟨?_, ?_⟩, by rw [hshift]; exact ht⟩
        · push_cast; linarith
        · simp only [r, if_neg h5']; push_cast; linarith
      · refine ⟨t, ⟨hpos, ?_⟩, ht⟩
        by_cases h : 5 ≤ 2 * g
        · simp only [r, if_pos h, zero_add]
          exact hu.lt_of_ne (hth h).1
        · simp only [r, if_neg h]
          linarith
    exact Q.isotopicWithCompactSupport_of_gap Sg hg hc' (hgap 0 (.inl rfl))
      hN.isSimpleClosedCurve_fst hC hz hd' hN.crossOnce_zero (by rwa [hcc 4 (by norm_num)])
      ⟨hx.1, by simpa using hx.2⟩ hu01 hxc huC
  · push Not at hside
    obtain ⟨hle, h5'⟩ := hside
    have hneg : t < 0 := hle.lt_of_ne ht0
    refine ⟨d, c' 0, N, by rw [← hupd]; exact hN.swap, ?_⟩
    have hr' : r = 1 / 2 := if_pos h5'
    exact Q.isotopicWithCompactSupport_of_gap Sg hg hc' (hgap (-r) (.inr rfl))
      hN.isSimpleClosedCurve_snd hC (fun i h1 hi hi4 => hN.disjoint_other h1 hi4 hi) hd'
      hN.crossOnce_other (by rwa [hcc 4 (by norm_num)]) ⟨hy.1, by simpa using hy.2⟩
      ⟨by rw [hr']; exact lt_of_le_of_ne hl (hth h5').2.symm, by simpa using hneg⟩ hyd ht

/-- **Systems are configurations.**  A Humphries system in genus two or more is, with `c 0` moved
by an isotopy, a configuration of Wajnryb's presentation. -/
theorem exists_isWajnrybNeighbourhood (Sg : ClosedOriented S g) (hg : 2 ≤ g)
    (hc : IsHumphriesSystem g c) :
    ∃ C₀ d N, IsWajnrybNeighbourhood g (update c 0 C₀) d N ∧
      IsotopicWithCompactSupport C₀ (c 0) :=
  exists_isWajnrybNeighbourhood_of_crossOnce Sg hg (isCurveChain_of_isHumphriesSystem hg hc)
    (hc.isNonseparatingCurve 0 (mem_humphriesIndices hg (Nat.zero_le _))).1
    (fun i h1 hi hi4 => hc.disjoint 0 (mem_humphriesIndices hg (Nat.zero_le _)) i
      (mem_humphriesIndices hg (by omega)) (by omega)
      fun h => by rcases h with h | h | h | h <;> omega)
    (hc.crossOnce 0 (mem_humphriesIndices hg (Nat.zero_le _)) 4
      (mem_humphriesIndices hg (by omega)) (.inr (.inr (.inl ⟨rfl, rfl⟩))))

open Lyubashenko.MappingClass

variable {Q : Type v} [Group Q] {T : HandleData Q}

/-- Handle twists with the relations of a closed surface are the images of the left-handed twists
about the curves of a Humphries system. -/
theorem exists_homeoSystemAction (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    (hc : IsHumphriesSystem g c) (h : T.IsClosedHandleTwists g) :
    ∃ f : HomeoMod Sg.orientation (∅ : Set S) →* Q, ∀ i ∈ humphriesIndices g, ∀ u,
      IsLeftDehnTwist Sg.orientation (c i) u → f u = T.chainTwist i := by
  have := Sg.isOfType.compactSpace
  rcases Nat.lt_or_ge g 2 with h1 | h2
  · obtain rfl : g = 1 := by omega
    have hi : humphriesIndices 1 = {1, 2} := by decide
    have hch : IsCurveChain ![c 1, c 2] := by
      refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => absurd hij (by omega)⟩
      · fin_cases i <;> exact (hc.isNonseparatingCurve _ (by simp [hi])).1
      · fin_cases i <;> fin_cases j <;> simp at hij
        exact hc.crossOnce 1 (by simp [hi]) 2 (by simp [hi]) (.inl ⟨le_rfl, rfl⟩)
    choose U hU using fun i => Sg.exists_isLeftDehnTwist (hch.isSimpleClosedCurve i)
    obtain ⟨hsurj, hker⟩ := Wajnryb.isPresentation_genus_one Sg _ U hch hU
    let φ := FreeGroup.lift ![T.d 1, T.b 1]
    have hle : (FreeGroup.lift U).ker ≤ φ.ker := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ (rfl | rfl) <;>
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, φ, map_mul, map_inv, map_pow,
          FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_inv_eq_one]
      exacts [h.d_braid le_rfl le_rfl, h.pow_six_one rfl]
    let f := (FreeGroup.lift U).liftOfSurjective hsurj ⟨φ, hle⟩
    have hf : ∀ x, f (FreeGroup.lift U x) = φ x := fun x =>
      (FreeGroup.lift U).liftOfRightInverse_comp_apply (surjInv hsurj)
        (rightInverse_surjInv hsurj) ⟨φ, hle⟩ x
    refine ⟨f, fun i hmem u hu => ?_⟩
    rw [hi, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [hu.eq (Sg := Sg) (φ' := U 0) (hU 0)]
      simpa [φ, HandleData.chainTwist] using hf (FreeGroup.of 0)
    · rw [hu.eq (Sg := Sg) (φ' := U 1) (hU 1)]
      simpa [φ, HandleData.chainTwist] using hf (FreeGroup.of 1)
  · obtain ⟨C, d, N, hN, hiso⟩ := exists_isWajnrybNeighbourhood Sg h2 hc
    obtain ⟨C', d', N', hN', hiso'⟩ := exists_isWajnrybNeighbourhood_of_crossOnce
      (closedOriented g) h2 (isCurveChain_stdCurve h2)
      (isSimpleClosedCurve_stdCurve h2 (Nat.zero_le _))
      (fun i hi hi' h4 => disjoint_stdCurve_zero h2 hi h4 hi') (crossOnce_stdCurve_zero h2)
    have hchain : ∀ {X : Type} {c : ℕ → Set X} (C : Set X),
        (fun i : Fin (2 * g) => update c 0 C (i + 1)) = fun i : Fin (2 * g) => c (i + 1) :=
      fun C => funext fun i => update_of_ne (by omega) _ _
    have hchainS : (fun i : Fin (2 * g) => update c 0 C (i + 1)) =
        fun i : Fin (2 * g) => c (i + 1) := funext fun i => update_of_ne (by omega) _ _
    obtain ⟨E, hE, -⟩ := Sg.exists_homeoModEquiv_configuration (closedOriented g) h2
      (by rw [hchainS]; exact isCurveChain_of_isHumphriesSystem h2 hc) hN
      (by rw [hchain]; exact isCurveChain_stdCurve h2) hN'
    obtain ⟨D⟩ := exists_twistPairs h2
    obtain ⟨f, hf⟩ := exists_hom_of_hasRelations h2 D (h.hasRelations h2)
    refine ⟨f.comp E.toMonoidHom, fun i hmem u hu => ?_⟩
    have hi : i ≤ 2 * g := by
      simp only [humphriesIndices, if_pos h2, Finset.mem_range] at hmem
      omega
    have hu' : IsLeftDehnTwist Sg.orientation (update c 0 C i) u := by
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [update_self]
        exact hu.of_isotopic hiso.symm
      · rwa [update_of_ne hi0]
    have hD : IsLeftDehnTwist (closedOriented g).orientation (update (stdCurve g) 0 C' i)
        (D.twist i) := by
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [update_self]
        exact IsLeftDehnTwist.of_isotopic (D.isLeftDehnTwist 0 hi) hiso'.symm
      · rw [update_of_ne hi0]
        exact D.isLeftDehnTwist i hi
    show f (E u) = _
    rw [hE i hi u _ hu' hD]
    exact hf i hi

/-- Handle twists with the relations of a closed surface are the images of the inverses of the
Dehn twists about the curves of a Humphries system. -/
theorem exists_systemAction_inv (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    (hc : IsHumphriesSystem g c) (h : T.IsClosedHandleTwists g) :
    ∃ ρ : Mod Sg.orientation (∅ : Set S) →* Q, ∀ i ∈ humphriesIndices g, ∀ t,
      IsDehnTwist Sg.orientation ∅ (c i) t → ρ t⁻¹ = T.chainTwist i := by
  obtain ⟨f, hf⟩ := exists_homeoSystemAction Sg hg hc h
  exact ⟨f.comp (toHomeoMod Sg.orientation), fun i hi t ht => hf i hi _ ht.isLeftDehnTwist⟩

/-- **The action through a system.**  Handle twists with the relations of a closed surface are
the images of the Dehn twists about the curves of a Humphries system under a homomorphism of the
mapping class group. -/
theorem exists_systemAction (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    (hc : IsHumphriesSystem g c) (h : T.IsClosedHandleTwists g) :
    ∃ ρ : Mod Sg.orientation (∅ : Set S) →* Q, ∀ i ∈ humphriesIndices g, ∀ t,
      IsDehnTwist Sg.orientation ∅ (c i) t → ρ t = T.chainTwist i := by
  obtain ⟨ρ, hρ⟩ := exists_systemAction_inv ⟨-Sg.orientation, Sg.isOfType⟩ hg hc h
  refine ⟨ρ.comp (negModEquiv Sg.orientation).toMonoidHom, fun i hi t ht => ?_⟩
  have := hρ i hi _ (isDehnTwist_negModEquiv Sg.orientation ht)
  rwa [inv_inv] at this

end BordismPresentation.Action
