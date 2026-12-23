/-
The classes of a gadget with a ball centre.
-/
import Canon.Lemmas.CassonGordon.StarFilling.BallEnds
import Canon.Lemmas.CassonGordon.StarFilling.Signature

/-!
# The classes of a gadget with a ball centre

A gadget with a ball centre inside a closed oriented manifold has, up to compact parts, only the
ends read by the ratios `b / m` of the legs.  When their symmetric sum of order two is negative the
classes with compact support in the gadget have signature zero, and the group fixes them.

## Main results

* `CassonGordon.BallCoords.exists_isStarEnd`: every compact set avoids an end.
* `CassonGordon.BallCoords.signatureOn_classesIn_eq_zero`.
* `CassonGordon.BallCoords.cohomologyRep_eq_self`.
-/

open Set Function Topology Manifold AlgebraicTopology
open Knot.CassonGordon.SquareSurface (pairEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G] {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]
  {K : Centre L C} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W]
  {X : Type} [TopologicalSpace X] (Γ : Gadget K W) (j : C(W, X))

/-- The centre and the legs make up the gadget. -/
theorem Gadget.centreSet_union_legSet :
    Γ.centreSet j ∪ ⋃ i, Γ.legSet j i = range j := by
  refine subset_antisymm (union_subset (image_subset_range _ _)
    (iUnion_subset fun i => image_subset_range _ _)) ?_
  rintro _ ⟨w, rfl⟩
  rcases Γ.exists_eq w with ⟨x, rfl⟩ | ⟨i, q, rfl⟩
  · exact Or.inl (mem_image_of_mem _ (mem_range_self x))
  · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_range_self q)⟩)

namespace BallCoords

variable {σ : ℝ} {m : Fin 3 → ℕ} (D : BallCoords K σ m) {R ε : ℝ}

/-- A point of the centre in the end. -/
theorem centreMap_mem_endPart_iff (hj : IsOpenEmbedding j) (hR : D.level ≤ R) (hε : ε ≤ 1)
    (p : D.domain × Circle) :
    D.centreMap Γ j p ∈ D.endPart Γ j R ε ↔ R < ballRadius (p.1 : ℂ × ℝ) := by
  refine ⟨fun h => ?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rcases h with ⟨p', hp', e⟩ | h
  · rwa [(D.isOpenEmbedding_centreMap Γ j hj).injective e] at hp'
  · obtain ⟨i, v, hv, e⟩ := mem_iUnion.1 h
    obtain ⟨hr, rfl⟩ := D.mem_region_of_legIn_eq Γ j hj i e
    rw [D.coords_arm i hr, D.lt_ballRadius_regionPos i R hR]
    rcases hv with hv | hv
    · have h1 : ‖(v : EuclideanSpace ℝ (Fin 4))‖ < ε := hv
      linarith [Leg.norm_fst_le (v : EuclideanSpace ℝ (Fin 4)), Leg.mem_region.1 hr]
    · exact (show R < ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ from hv).trans_eq
        ((L i).norm_coord_snd hr).symm

/-- A point of a leg in the end. -/
theorem legIn_mem_endPart_iff (hj : IsOpenEmbedding j) (hR : D.level ≤ R)
    (hsurj : ∀ i, Surjective (L i).char) (i : Fin 3) (v : (L i).Plane) :
    Γ.legIn j i v ∈ D.endPart Γ j R ε ↔ v ∈ (L i).inner ε ∪ (L i).outer R := by
  have hmem : Γ.legIn j i v ∈ Γ.legSet j i :=
    (Γ.range_legIn j (hsurj i)).subset (mem_range_self v)
  have hinv : ∀ h, ∀ w ∈ (L i).inner ε ∪ (L i).outer R, h • w ∈ (L i).inner ε ∪ (L i).outer R :=
    fun h w hw => hw.imp (Leg.smul_mem_inner ε h w) (Leg.smul_mem_outer R h w)
  rw [← (Leg.preimage_image_eq (Γ.legIn j i) (Γ.legIn_eq_iff j hj i) hinv), mem_preimage,
    ← D.endPart_inter_legSet Γ j hj hR hsurj i]
  exact ⟨fun h => ⟨h, hmem⟩, fun h => h.1⟩

/-- The gadget without an end is compact. -/
theorem isCompact_diff_endPart [T2Space X] (hj : IsOpenEmbedding j) (hR : D.level ≤ R)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hsurj : ∀ i, Surjective (L i).char) :
    IsCompact ((Γ.centreSet j ∪ ⋃ i, Γ.legSet j i) \ D.endPart Γ j R ε) := by
  obtain ⟨Kc, hKc, hcov⟩ := D.exists_isCompact_cover R
  let T : ∀ i, Set (L i).Plane := fun i => Subtype.val ⁻¹'
    (pairEquiv '' (Metric.closedBall (0 : ℂ) 2 ×ˢ Metric.closedBall (0 : ℂ) R) ∩ {v | ε ≤ ‖v‖})
  have hT : ∀ i, IsCompact (T i) := fun i => by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 (show _ ⊆ ((L i).points : Set (EuclideanSpace ℝ (Fin 4))) from
        fun v hv => Or.inl fun e => by
          have h : ε ≤ ‖v‖ := hv.2
          rw [e, norm_zero] at h
          exact absurd h (not_le.2 hε))]
    exact (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      pairEquiv.continuous).inter_right (isClosed_le continuous_const continuous_norm)
  have hTmem : ∀ i (v : (L i).Plane), ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 →
      ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ ≤ R →
      ε ≤ ‖(v : EuclideanSpace ℝ (Fin 4))‖ → v ∈ T i := fun i v h1 h2 h3 =>
    ⟨⟨(_, _), ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩,
      Leg.pairEquiv_fst_snd _⟩, h3⟩
  have hcen : Continuous fun x => j (Γ.centre x) :=
    j.continuous.comp Γ.isOpenEmbedding_centre.continuous
  set Ktot := (fun x => j (Γ.centre x)) '' Kc ∪ ⋃ i, Γ.legIn j i '' T i with hKtot
  have hK : IsCompact Ktot :=
    (hKc.image hcen).union (isCompact_iUnion fun i => (hT i).image (Γ.legIn j i).continuous)
  -- a point of the centre outside the end
  have hcentre : ∀ x, j (Γ.centre x) ∉ D.endPart Γ j R ε → j (Γ.centre x) ∈ Ktot := fun x hx => by
    rw [← D.centreMap_coords Γ j, D.centreMap_mem_endPart_iff Γ j hj hR hε1, not_lt] at hx
    rcases hcov hx with hk | hk
    · exact Or.inl (mem_image_of_mem _ hk)
    · obtain ⟨i, v, ⟨hr, hv2⟩, rfl⟩ := mem_iUnion.1 hk
      rw [D.coords_arm i hr, ← not_lt, D.lt_ballRadius_regionPos i R hR, not_lt] at hx
      have hs : ‖Leg.snd v‖ ≤ R := ((L i).norm_coord_snd hr).symm.trans_le hx
      refine Or.inr (mem_iUnion.2 ⟨i, ⟨v, (L i).mem_points_of_mem_region hr⟩,
        hTmem i ⟨v, _⟩ hv2 hs ?_, ?_⟩)
      · linarith [Leg.norm_fst_le v, Leg.mem_region.1 hr]
      · rw [D.legIn_eq_centreMap Γ j i (v := ⟨v, _⟩) hr, D.centreMap_coords]
  have hsub : (Γ.centreSet j ∪ ⋃ i, Γ.legSet j i) \ D.endPart Γ j R ε ⊆ Ktot := by
    rintro y ⟨hy, hyE⟩
    rcases hy with ⟨_, ⟨x, rfl⟩, rfl⟩ | hy
    · exact hcentre x hyE
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain ⟨v, rfl⟩ := (Γ.range_legIn j (hsurj i)).symm.subset hi
    rw [D.legIn_mem_endPart_iff Γ j hj hR hsurj] at hyE
    rcases le_or_gt ‖Leg.fst (v : EuclideanSpace ℝ (Fin 4))‖ 2 with h2 | h2
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hTmem i v h2
        (not_lt.1 fun h => hyE (Or.inr h)) (not_lt.1 fun h => hyE (Or.inl h)))⟩)
    · have hr : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region := by
        rw [Leg.mem_region]; linarith
      have hE := (D.legIn_mem_endPart_iff Γ j hj hR hsurj i v).not.2 hyE
      rw [D.legIn_eq_centreMap Γ j i hr, D.centreMap_coords] at hE ⊢
      exact hcentre _ hE
  have e : (Γ.centreSet j ∪ ⋃ i, Γ.legSet j i) \ D.endPart Γ j R ε =
      Ktot \ D.endPart Γ j R ε := by
    refine subset_antisymm (fun y hy => ⟨hsub hy, hy.2⟩) (fun y hy => ⟨?_, hy.2⟩)
    rw [Γ.centreSet_union_legSet j]
    rcases hy.1 with ⟨x, -, rfl⟩ | hy
    · exact mem_range_self _
    · obtain ⟨i, v, -, rfl⟩ := mem_iUnion.1 hy
      exact mem_range_self _
  rw [e]
  exact hK.diff (D.isOpen_endPart Γ j hj R ε)

/-- The ratio of a leg at the ends. -/
def ratio (L : Fin 3 → Leg G) (m : Fin 3 → ℕ) (i : Fin 3) : ℚ := ((L i).weight : ℚ) / m i

/-- **Every compact set avoids an end.** -/
theorem exists_isStarEnd [T2Space X] (hσ : 0 < σ) (hσ1 : σ < 1) (hj : IsOpenEmbedding j)
    (hm : ∀ i, 0 < m i) (hN : ∀ i, (L i).order ≠ 1) (hsurj : ∀ i, Surjective (L i).char)
    {S : Set X} (hS : IsCompact S) (hSV : S ⊆ Γ.centreSet j ∪ ⋃ i, Γ.legSet j i) :
    ∃ E, Disjoint E S ∧
      IsStarEnd (Γ.centreSet j) (Γ.legSet j) E (D.period Γ j) (ratio L m) := by
  let R : ℕ → ℝ := fun n => D.level + n
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let U : ℕ → Set X := fun n => D.centreMap Γ j '' {p | ballRadius (p.1 : ℂ × ℝ) < R n} ∪
    ⋃ i, Γ.legIn j i '' {v | ε n < ‖(v : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ < R n}
  have hR : ∀ n, D.level ≤ R n := fun n => le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hUopen : ∀ n, IsOpen (U n) := fun n =>
    ((D.isOpenEmbedding_centreMap Γ j hj).isOpenMap _ (isOpen_lt
      (continuous_ballRadius.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const)).union (isOpen_iUnion fun i =>
        (Γ.isLocalHomeomorph_legIn j hj i).isOpenMap _
          ((isOpen_lt continuous_const continuous_subtype_val.norm).inter (isOpen_lt
            (Leg.contDiff_snd.continuous.comp continuous_subtype_val).norm continuous_const)))
  have hmono : Monotone U := fun a b hab => by
    have h1 : R a ≤ R b := by simpa [R] using hab
    have h2 : ε b ≤ ε a := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      simpa using hab
    exact union_subset_union (image_mono fun p hp => lt_of_lt_of_le hp h1)
      (iUnion_mono fun i => image_mono fun v hv => ⟨h2.trans_lt hv.1, hv.2.trans_le h1⟩)
  have hcover : S ⊆ ⋃ n, U n := fun y hy => by
    rcases hSV hy with hy | hy
    · obtain ⟨p, rfl⟩ := (D.range_centreMap Γ j).symm.subset hy
      obtain ⟨n, hn⟩ := exists_nat_gt (ballRadius (p.1 : ℂ × ℝ) - D.level)
      exact mem_iUnion.2 ⟨n, Or.inl (mem_image_of_mem _ (sub_lt_iff_lt_add'.1 hn))⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨v, rfl⟩ := (Γ.range_legIn j (hsurj i)).symm.subset hi
      have hv : 0 < ‖(v : EuclideanSpace ℝ (Fin 4))‖ :=
        norm_pos_iff.2 (v.2.resolve_right (hN i))
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (‖Leg.snd (v : EuclideanSpace ℝ (Fin 4))‖ - D.level)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hv
      refine mem_iUnion.2 ⟨max n₁ n₂, ?_⟩
      have hle₁ : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
      have hle₂ : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
      refine Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨?_, ?_⟩⟩)
      · exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn₂
      · show _ < D.level + _
        linarith
  obtain ⟨n, hn⟩ := hS.elim_directed_cover U hUopen hcover hmono.directed_le
  refine ⟨D.endPart Γ j (R n) (ε n), disjoint_right.2 fun y hy => ?_,
    D.isOpen_endPart Γ j hj _ _, D.isCompact_diff_endPart Γ j hj (hR n) (hε n) (hε1 n) hsurj,
    D.periods_endPart Γ j hσ hσ1 hj (hR n) (hε n) ((hε1 n).trans (D.one_le_level.trans (hR n)))
      hm hN hsurj⟩
  rcases hn hy with ⟨p, hp, rfl⟩ | hy'
  · rw [D.centreMap_mem_endPart_iff Γ j hj (hR n) (hε1 n)]
    exact not_lt.2 (le_of_lt hp)
  · obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hy'
    rw [D.legIn_mem_endPart_iff Γ j hj (hR n) hsurj]
    rintro (h | h)
    · exact lt_asymm hv.1 h
    · exact lt_asymm hv.2 h

variable [T2Space X] [CompactSpace X] {O : singularChain X 4 → X → Prop}

include Γ D in
/-- **The classes in a gadget with a ball centre have signature zero.** -/
theorem signatureOn_classesIn_eq_zero (hO : IsOrientation O) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hj : IsOpenEmbedding j) (hm : ∀ i, 0 < m i) (hN : ∀ i, (L i).order ≠ 1)
    (hsurj : ∀ i, Surjective (L i).char)
    (hf : ratio L m 0 * ratio L m 1 + ratio L m 1 * ratio L m 2 + ratio L m 2 * ratio L m 0 < 0) :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range j) 2) = 0 := by
  obtain ⟨Θ, h⟩ := D.exists_isStarCover Γ j hj hm hN hsurj
  rw [← Γ.centreSet_union_legSet j]
  exact IsStarCover.signatureOn_classesIn_eq_zero hO h hf fun S hS hSV =>
    D.exists_isStarEnd Γ j hσ hσ1 hj hm hN hsurj hS hSV

include Γ D in
/-- **The group fixes the classes in a gadget with a ball centre.** -/
theorem cohomologyRep_eq_self [MulAction G X] [ContinuousConstSMul G X] (hO : IsOrientation O)
    (hgO : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    (hj : IsOpenEmbedding j) (hjg : ∀ (g : G) w, j (g • w) = g • j w) (hm : ∀ i, 0 < m i)
    (hN : ∀ i, (L i).order ≠ 1) (hsurj : ∀ i, Surjective (L i).char) (g : G)
    {x : singularCohomologyB ℚ X ℚ 2} (hx : x ∈ classesIn (range j) 2) :
    cohomologyRep G X 2 g x = x := by
  obtain ⟨Θ, h⟩ := D.exists_isStarCover Γ j hj hm hN hsurj
  rw [← Γ.centreSet_union_legSet j] at hx
  exact IsStarCover.cohomologyRep_eq_self hO hgO h (D.mapsTo_smul_centreSet Γ j hjg)
    (fun g i => Γ.mapsTo_smul_legSet j hjg g i)
    (fun g i _ hη => D.period_smul Γ j hj hm hsurj hjg g i hη) g hx

end BallCoords

end CassonGordon
