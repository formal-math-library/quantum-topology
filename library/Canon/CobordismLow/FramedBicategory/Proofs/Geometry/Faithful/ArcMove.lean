import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Duals.Crossings

/-!
# Curves dual to one curve of a cut system are carried to one another

Two curves which cross one curve of a system of curves once and miss the others are carried to one
another by twists along that curve, by maps with compact support off the system and by isotopies.
The twists used off the system are narrowed: a twist differs from the twist along the narrowed band
by an isotopy with compact support.

## Main results

* `CobordismLow.exists_narrowed_twist`: a twist is isotopic to one supported near its core;
* `CobordismLow.exists_dual_move`: the move of dual curves.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band over a thin closed interval of heights lies in a given open set holding the core. -/
theorem exists_image_band_subset {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {V : Set F}
    (hV : IsOpen V) (hcore : range (fun x => e (x, 0)) ⊆ V) :
    ∃ k, 0 < k ∧ k ≤ 1 ∧ e '' (univ ×ˢ Icc (-k) k) ⊆ V := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e (x, s) ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun q : ℝ × ℝ => e (q.2, q.1) :=
      he.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)
    exact hc.continuousAt (hV.mem_nhds (hcore ⟨x, rfl⟩))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
  rintro _ ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
  have hs' : |s| ≤ min (r / 2) 1 := abs_le.2 hs
  have hd : dist s 0 < r := by
    rw [Real.dist_eq, sub_zero]
    linarith [hs'.trans (min_le_left _ _)]
  have := hball hd (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rwa [← he.apply_add_int (Int.fract x) s ⌊x⌋, Int.fract_add_floor] at this

omit [IsManifold (𝓡 2) ∞ F] in
/-- A twist is the twist along a band with the same core, which moves only points of a compact part
of a given open set about the core, followed by an isotopy with compact support. -/
theorem exists_narrowed_twist {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (n : ℤ) {V : Set F}
    (hV : IsOpen V) (hcore : range (fun x => e (x, 0)) ⊆ V) :
    ∃ (e' : ℝ × ℝ → F) (he' : IsAnnularBand (𝓡 2) e') (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F),
      IsCompactlyIsotopicToId (𝓡 2) φ ∧
      (∃ K, IsCompact K ∧ K ⊆ V ∧ ∀ x ∉ K, bandTwist he' n x = x) ∧
      bandTwist he n = (bandTwist he' n).trans φ := by
  obtain ⟨k, hk, hk1, hkV⟩ := exists_image_band_subset he hV hcore
  set c : ℝ → ℝ := fun r => k + smoothTransition r * (1 - k) with hcdef
  have hc : ∀ r, 0 < c r ∧ c r ≤ 1 ∧ k ≤ c r := fun r => by
    have h0 := smoothTransition.nonneg r
    have h1 := smoothTransition.le_one r
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hcdef] <;> nlinarith
  have hb : ∀ r, IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => e (q.1, c r * q.2) := fun r =>
    he.comp_height (φ := fun s => c r * s) (by fun_prop) (mul_right_injective₀ (hc r).1.ne')
      fun s => by simp [(hc r).1.ne']
  have hs : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞
      fun p : ℝ × (ℝ × ℝ) => e (p.2.1, c p.1 * p.2.2) :=
    he.contMDiff.comp ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk_space
      (((contDiff_const.add (smoothTransition.contDiff.mul contDiff_const)).contMDiff.comp
        contMDiff_fst).mul (contDiff_snd.contMDiff.comp contMDiff_snd)))
  -- the twist along the band scaled by `c r` moves only points of height at most `c r / 2`
  have hfix : ∀ r (m : ℤ) x, x ∉ e '' (univ ×ˢ Icc (-(c r)) (c r)) →
      Band.twist (fun q : ℝ × ℝ => e (q.1, c r * q.2)) m x = x := fun r m x hx => by
    by_cases hm : x ∈ range fun q : ℝ × ℝ => e (q.1, c r * q.2)
    · obtain ⟨q, rfl⟩ := hm
      refine Band.twist_apply_of_notMem_Icc (hb r) m fun hq => hx ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
      constructor <;> nlinarith [hq.1, hq.2, (hc r).1]
    · exact Band.twist_of_notMem hm m
  set T₀ := bandTwist (hb 0) n
  let Φ : ℝ → F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := fun r => T₀.symm.trans (bandTwist (hb r) n)
  have htw : ∀ m : ℤ, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × F => Band.twist (fun q : ℝ × ℝ => e (q.1, c p.1 * q.2)) m p.2) := fun m =>
    Band.contMDiff_twist_family (e := fun r (q : ℝ × ℝ) => e (q.1, c r * q.2)) hs hb m
  have hiso : IsCompactlyIsotopicToId (𝓡 2) (Φ 1) := by
    refine ⟨Φ, (htw n).comp (contMDiff_fst.prodMk (T₀.symm.contMDiff.comp contMDiff_snd)),
      T₀.contMDiff.comp (htw (-n)), fun x => T₀.apply_symm_apply x, rfl,
      e '' (univ ×ˢ Icc (-1 : ℝ) 1), he.isCompact_image _ _, fun r x hx => ?_⟩
    have hout : ∀ r', x ∉ e '' (univ ×ˢ Icc (-(c r')) (c r')) := fun r' hm =>
      hx (image_mono (Set.prod_mono Subset.rfl (Icc_subset_Icc (by linarith [(hc r').2.1])
        (hc r').2.1)) hm)
    change Band.twist _ n (Band.twist _ (-n) x) = x
    rw [hfix 0 (-n) x (hout 0), hfix r n x (hout r)]
  refine ⟨_, hb 0, Φ 1, hiso, ⟨_, he.isCompact_image _ _, ?_, hfix 0 n⟩,
    Diffeomorph.ext fun x => ?_⟩
  · have : c 0 = k := by simp [hcdef, smoothTransition.zero]
    rw [this]
    exact hkV
  · have : c 1 = 1 := by simp [hcdef, smoothTransition.one]
    change Band.twist e n x = Band.twist _ n (Band.twist _ (-n) (Band.twist _ n x))
    rw [← Band.twist_add (hb 0), neg_add_cancel, Band.twist_zero (hb 0)]
    simp only [this, one_mul]

variable [ConnectedSpace F]

/-- Two curves which cross the curve `a i` once and miss the other curves are carried to one
another by a composite of twists along bands about `a i`, of orientation-preserving maps with
compact support off the curves, and of isotopies with compact support. -/
theorem exists_dual_move (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (a : ι → SimpleClosedCurve (𝓡 2) F)
    (hdis : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (G : (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) → Prop)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    (hsupp : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ →
      (∃ K, IsCompact K ∧ K ⊆ (⋃ j, (a j).range)ᶜ ∧ ∀ x ∉ K, φ x = x) → G φ)
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) {i : ι}
    (htwist : ∀ (n : ℤ) (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e),
      range (fun x => e (x, 0)) = (a i).range → G (bandTwist he n))
    {b c : SimpleClosedCurve (𝓡 2) F}
    (hbt : (a i).IsTransverse b) (hb1 : ((a i).range ∩ b.range).ncard = 1)
    (hb : ∀ j, j ≠ i → Disjoint (a j).range b.range)
    (hct : (a i).IsTransverse c) (hc1 : ((a i).range ∩ c.range).ncard = 1)
    (hc : ∀ j, j ≠ i → Disjoint (a j).range c.range) :
    ∃ s : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, G s ∧ IsOrientationPreserving o o s ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, s x = x) ∧ s '' b.range = c.range := by
  classical
  have hclosed : ∀ j, IsClosed (a j).range := fun j => (a j).isCompact_range.isClosed
  set U : Set F := (⋃ j : {j // j ≠ i}, (a j).range)ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j).isOpen_compl
  have hmem : ∀ S : Set F, (∀ j, j ≠ i → Disjoint (a j).range S) → S ⊆ U := fun S hS x hx hm => by
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hS j hj) hxj hx
  obtain ⟨u, hu, h, hh, -, him⟩ := CarriedKeeping.of_meetsOnce o hU
    (hmem _ fun j hj => hdis hj) (hmem _ hb) (hmem _ hc)
    ⟨hbt.symm, by rwa [inter_comm]⟩ ⟨hct.symm, by rwa [inter_comm]⟩
  let P : (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) → Prop := fun s =>
    G s ∧ IsOrientationPreserving o o s ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, s x = x
  have hPtrans : ∀ φ ψ, P φ → P ψ → P (φ.trans ψ) := by
    rintro φ ψ ⟨hφ, hφo, K, hK, hφK⟩ ⟨hψ, hψo, L, hL, hψL⟩
    refine ⟨htrans φ ψ hφ hψ, hψo.comp hφo (ψ.mdifferentiable (by simp))
      (φ.mdifferentiable (by simp)), K ∪ L, hK.union hL, fun x hx => ?_⟩
    rw [mem_union, not_or] at hx
    change ψ (φ x) = x
    rw [hφK x hx.1, hψL x hx.2]
  have hPiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → P φ := fun φ hφ => by
    refine ⟨hiso φ hφ, hφ.isOrientationPreserving, ?_⟩
    obtain ⟨Φ, -, -, -, h1, K, hK, hfix⟩ := hφ
    exact ⟨K, hK, fun x hx => by rw [← h1]; exact hfix 1 x hx⟩
  have hPletter : ∀ l : SignedBand F, IsDualLetter o U (a i) l → P l.twist := fun l hl => by
    refine ⟨?_, Band.isOrientationPreserving_twist o l.isAnnularBand _,
      _, l.isAnnularBand.isCompact_image (-(1 / 2)) (1 / 2), fun x hx => ?_⟩
    · obtain ⟨-, -, -, -, hlU, hy | hy⟩ := hl
      · exact htwist _ _ l.isAnnularBand hy
      · have hV : IsOpen (⋃ j, (a j).range)ᶜ := (isClosed_iUnion_of_finite hclosed).isOpen_compl
        have hlV : range (fun x => l.band (x, 0)) ⊆ (⋃ j, (a j).range)ᶜ := fun x hx hm => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hm
          rcases eq_or_ne j i with rfl | hji
          · exact disjoint_left.1 hy hx hj
          · exact hlU hx (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
        obtain ⟨e', he', φ, hφ, hK, hcomp⟩ :=
          exists_narrowed_twist l.isAnnularBand (l.sign : ℤ) hV hlV
        change G (bandTwist l.isAnnularBand (l.sign : ℤ))
        rw [hcomp]
        exact htrans _ _ (hsupp _ (Band.isOrientationPreserving_twist o he' _) hK) (hiso φ hφ)
    · by_cases hm : x ∈ range l.band
      · obtain ⟨q, rfl⟩ := hm
        exact Band.twist_apply_of_notMem_Icc l.isAnnularBand _ fun hq =>
          hx ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
      · exact Band.twist_of_notMem hm _
  have hPword : P (TwistWord.toDiffeomorph u) := by
    clear him
    induction u with
    | nil =>
      exact hPiso (Diffeomorph.refl (𝓡 2) F ∞)
        (IsIsotopicToIdIn.id (U := (univ : Set F))).isCompactlyIsotopicToId
    | cons l u ih =>
      exact hPtrans _ _ (hPletter l (hu l List.mem_cons_self))
        (ih fun m hm => hu m (List.mem_cons_of_mem _ hm))
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  obtain ⟨hG, ho, hK⟩ := hPtrans _ φ hPword (hPiso φ (by rw [hφ]; exact hh.isCompactlyIsotopicToId))
  refine ⟨_, hG, ho, hK, ?_⟩
  rw [← him, Diffeomorph.coe_trans, hφ, image_comp]

end CobordismLow
