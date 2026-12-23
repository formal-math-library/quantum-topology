/-
The strands of two halves seen from the split along a pushed tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.Strands
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalfCircles
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeSplitPieces
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# From two halves to the split along a pushed tube

The split along the surface tubed along the strand `i` and pushed off the torus has the other
strands, in their order after `i`.  Its surface is injective with some of them filled when the
tubed surface is, and the circles of its strands are, in the groups with some of them filled, the
circles of the halves.

## Main definitions

* `CyclicSurgery.Split.otherStrand`: the strands other than `i`, numbered after it.

## Main results

* `CyclicSurgery.Split.isFilledInjective_tubedAt_iff`: injectivity with strands filled.
* `CyclicSurgery.Split.comap_circleKernel_univ_le_of_isFilledInjective`: the capped surface.
* `CyclicSurgery.Split.DoubledHalves.exists_bijective_pieceLoop`: the circles of the strands.
* `CyclicSurgery.Split.DoubledHalves.hasSections_tubeSplit`: sections, with a handle.
* `CyclicSurgery.Split.DoubledHalves.isAsphericalRelator_pieceLoop_of_ne`,
  `not_isOfFinOrder_pieceLoop`: planar halves.
-/

open Set Function Topology FundamentalGroup
open Manifold3.CyclicSurgery.Tower
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M]

/-- A map that carries circles to circles carries the kernels along. -/
theorem map_circleKernel_le_of_mapsTo (S S' : Split M) {A B : Set M} (g : C(A, B)) (x : A)
    {L L' : Set ℕ}
    (h : ∀ l ∈ L, ∃ l' ∈ L', ∀ (a : A) u, (a : M) = S.circle l u → (g a : M) = S'.circle l' u) :
    (S.circleKernel x L).map (FundamentalGroup.map g x) ≤ S'.circleKernel (g x) L' := by
  rw [Subgroup.map_le_iff_le_comap]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨l, hl, f, hf, y, c, p, rfl⟩
  obtain ⟨l', hl', hgl⟩ := h l hl
  refine Subgroup.subset_normalClosure ⟨l', hl', g.comp f, fun u => hgl _ u (hf u), y,
    c.map g.continuous, p, ?_⟩
  refine congrArg FundamentalGroup.fromPath ?_
  show qmk _ = _
  congr 1
  simp [Path.map_trans, Path.map_symm]

/-- A homeomorphism that matches circles matches the kernels. -/
theorem map_circleKernel_homeomorph (S S' : Split M) {A B : Set M} (E : A ≃ₜ B) (x : A)
    {L L' : Set ℕ}
    (h : ∀ l ∈ L, ∃ l' ∈ L', ∀ (a : A) u, (a : M) = S.circle l u → (E a : M) = S'.circle l' u)
    (h' : ∀ l' ∈ L', ∃ l ∈ L, ∀ (b : B) u, (b : M) = S'.circle l' u →
      (E.symm b : M) = S.circle l u) :
    (S.circleKernel x L).map (FundamentalGroup.map (E : C(A, B)) x) =
      S'.circleKernel (E x) L' := by
  refine le_antisymm (S.map_circleKernel_le_of_mapsTo S' (E : C(A, B)) x h) fun d hd => ?_
  obtain ⟨d₀, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective E x).surjective d
  refine ⟨d₀, ?_, rfl⟩
  have key : ∀ k : C(A, A), k = ContinuousMap.id A →
      FundamentalGroup.map k x d₀ ∈ S.circleKernel (k x) L → d₀ ∈ S.circleKernel x L := by
    rintro k rfl hk
    rwa [FundamentalGroup.map_id_apply] at hk
  refine key ((E.symm : C(B, A)).comp (E : C(A, B))) (by ext; simp) ?_
  rw [FundamentalGroup.map_comp_apply]
  exact S'.map_circleKernel_le_of_mapsTo S (E.symm : C(B, A)) (E x) h' ⟨_, hd, rfl⟩

variable (S : Split M)

/-- The circle kernels move along paths. -/
theorem map_circleKernel_mulEquivOfPath {A : Set M} {x y : A} (P : Path x y) (L : Set ℕ) :
    (S.circleKernel x L).map (fundamentalGroupMulEquivOfPath P).toMonoidHom =
      S.circleKernel y L := by
  have key : ∀ {a b : A} (Q : Path a b), (S.circleKernel a L).map
      (fundamentalGroupMulEquivOfPath Q).toMonoidHom ≤ S.circleKernel b L := by
    intro a b Q
    rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨l, hl, f, hf, z, c, p, rfl⟩
    refine Subgroup.subset_normalClosure ⟨l, hl, f, hf, z, Q.symm.trans c, p, ?_⟩
    show (qmk Q.symm).trans ((qmk _).trans (qmk Q)) = qmk _
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  refine le_antisymm (key P) fun g hg => ⟨_, key P.symm ⟨g, hg, rfl⟩, ?_⟩
  simpa using fundamentalGroupMulEquivOfPath_symm_apply P.symm g

/-- The strand `m` counted among those other than `i`, from the one after `i`. -/
def otherStrand (i m : ℕ) : ℕ := (m + i + 1) % S.num

theorem otherStrand_lt (i m : ℕ) : S.otherStrand i m < S.num := Nat.mod_lt _ S.num_pos

theorem otherStrand_ne {i m : ℕ} (hi : i < S.num) (hm : m < S.num - 1) :
    S.otherStrand i m ≠ i := fun h => by
  have h' : m + i + 1 ≡ i [MOD S.num] := h.trans (Nat.mod_eq_of_lt hi).symm
  have h'' : m + 1 ≡ 0 [MOD S.num] := Nat.ModEq.add_right_cancel' i (by
    rw [zero_add, show m + 1 + i = m + i + 1 by omega]; exact h')
  exact absurd (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.1 h'')) (by omega)

theorem otherStrand_injOn (i : ℕ) :
    InjOn (S.otherStrand i) ↑(Finset.range (S.num - 1)) := fun a ha b hb h => by
  have ha' := Finset.mem_range.1 ha
  have hb' := Finset.mem_range.1 hb
  exact ((Nat.ModEq.add_right_cancel' (i + 1) h : a ≡ b [MOD S.num]).eq_of_lt_of_lt (by omega)
    (by omega))

/-- All strands but `i` are numbered. -/
theorem image_otherStrand {i : ℕ} (hi : i < S.num) :
    (Finset.range (S.num - 1)).image (S.otherStrand i) = (Finset.range S.num).erase i := by
  refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun m hm =>
    Finset.mem_erase.2 ⟨S.otherStrand_ne hi (Finset.mem_range.1 hm),
      Finset.mem_range.2 (S.otherStrand_lt i m)⟩) ?_
  rw [Finset.card_image_of_injOn (S.otherStrand_injOn i),
    Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, Finset.card_range]

/-- The ends of the strand `m` move by the tube. -/
theorem add_tube_modEq (i m p : ℕ) :
    2 * m + p + (2 * i + 1) + 1 ≡ 2 * S.otherStrand i m + p [MOD 2 * S.num] := by
  rw [show 2 * m + p + (2 * i + 1) + 1 = 2 * (m + i + 1) + p by ring]
  exact (Nat.ModEq.mul_left' 2 (Nat.mod_modEq _ _).symm).add_right p

/-- In the old numbers the filled circles of the new strands are those of the other strands. -/
theorem circleKernel_image_otherStrand {A : Set M} (x : A) (i : ℕ) (L' : Finset ℕ) :
    S.circleKernel x ((fun k => k + (2 * i + 1) + 1) '' filledCircles L') =
      S.circleKernel x (filledCircles (L'.image (S.otherStrand i))) := by
  refine le_antisymm (S.circleKernel_le_of_modEq x ?_) (S.circleKernel_le_of_modEq x ?_)
  · rintro _ ⟨k, ⟨m, hm, rfl | rfl⟩, rfl⟩
    exacts [⟨_, ⟨_, Finset.mem_image_of_mem _ hm, .inl rfl⟩, S.add_tube_modEq i m 1⟩,
      ⟨_, ⟨_, Finset.mem_image_of_mem _ hm, .inr rfl⟩, S.add_tube_modEq i m 2⟩]
  · rintro k ⟨j, hj, hk⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
    rcases hk with rfl | rfl
    exacts [⟨_, ⟨_, ⟨m, hm, .inl rfl⟩, rfl⟩, (S.add_tube_modEq i m 1).symm⟩,
      ⟨_, ⟨_, ⟨m, hm, .inr rfl⟩, rfl⟩, (S.add_tube_modEq i m 2).symm⟩]

/-- Filled circles of strands of the new split are among its first period. -/
theorem filledCircles_subset_Icc {n : ℕ} {L' : Finset ℕ} (hL' : L' ⊆ Finset.range n) :
    filledCircles L' ⊆ Icc 1 (2 * n) := by
  rintro k ⟨m, hm, hk⟩
  have := Finset.mem_range.1 (hL' hm)
  exact ⟨by omega, by omega⟩

/-- Filling all strands kills all circles. -/
theorem circleKernel_filledCircles_range {A : Set M} (x : A) :
    S.circleKernel x (filledCircles (Finset.range S.num)) = S.circleKernel x univ :=
  le_antisymm (S.circleKernel_mono _ (subset_univ _))
    (S.circleKernel_le_of_modEq _ fun k _ => exists_filledCircles_modEq S.num_pos k)

variable [T2Space M] [CompactSpace M]

/-- **The push, in the first piece.** -/
theorem exists_tubeSplit_push (i : ℕ) (hn : 2 ≤ S.num) :
    ∃ E : S.tubedAt (2 * i + 1) ≃ₜ (S.tubeSplit (odd_two_mul_add_one i) hn).surface,
      (∀ k ∈ Icc 1 (2 * (S.num - 1)), ∀ (a : S.tubedAt (2 * i + 1)) u,
        (a : M) = S.circle (k + (2 * i + 1) + 1) u →
          (E a : M) = (S.tubeSplit (odd_two_mul_add_one i) hn).circle k u) ∧
      Nonempty (ContinuousMap.Homotopy
        (⟨Set.inclusion (S.tubedAt_subset_pieceOne i), continuous_inclusion _⟩ :
          C(S.tubedAt (2 * i + 1), S.pieceOne))
        ((S.pushedIncl (2 * i + 1)).comp
          ((⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
            C((S.tubeSplit (odd_two_mul_add_one i) hn).surface, S.pushedOne (2 * i + 1))).comp
              (E : C(_, (S.tubeSplit (odd_two_mul_add_one i) hn).surface))))) := by
  obtain ⟨E, K, hK0, hK1, hKmem, hfix⟩ :=
    S.exists_tubedAt_homeomorph_pushedTube (odd_two_mul_add_one i)
  refine ⟨E, fun k hk a u ha => ?_, ⟨{
    toFun := fun p => ⟨K p, hKmem p⟩
    continuous_toFun := K.continuous.subtype_mk _
    map_zero_left := fun a => Subtype.ext (hK0 a)
    map_one_left := fun a => Subtype.ext (hK1 a) }⟩⟩
  rw [S.tubeSplit_circle _ hn hk.1 hk.2]
  refine (hK1 a).symm.trans (hfix u _ (fun hb => ?_) 1 a ha)
  refine S.rimAngle_notMem_window_of_le ?_ ?_ (S.band_subset_window _ hb)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    push_cast
    linarith
  · have : (k : ℝ) + 2 ≤ 2 * S.num := by exact_mod_cast (show k + 2 ≤ 2 * S.num by
      have := hk.2; omega)
    push_cast
    linarith

/-- **Injectivity with strands filled.** The tubed surface is injective with strands other than
its own filled exactly when the surface of the split along it is with the same ones filled. -/
theorem isFilledInjective_tubedAt_iff (i : ℕ) (hn : 2 ≤ S.num) {L' : Finset ℕ}
    (hL' : L' ⊆ Finset.range (S.num - 1)) :
    S.IsFilledInjective (S.tubedAt_subset_pieceOne i) (L'.image (S.otherStrand i)) ↔
      (S.tubeSplit (odd_two_mul_add_one i) hn).IsFilledInjective
        (inter_subset_left : (S.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) L' := by
  obtain ⟨E, hE, ⟨G⟩⟩ := S.exists_tubeSplit_push i hn
  let S' := S.tubeSplit (odd_two_mul_add_one i) hn
  let l := 2 * i + 1
  have hIcc := filledCircles_subset_Icc hL'
  let jn : C(S'.surface, S.pushedOne l) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  -- the two questions at one point
  have key : ∀ x : S.tubedAt l,
      ((S.circleKernel (Set.inclusion (S.tubedAt_subset_pieceOne i) x)
          (filledCircles (L'.image (S.otherStrand i)))).comap
        (FundamentalGroup.map ⟨Set.inclusion (S.tubedAt_subset_pieceOne i),
          continuous_inclusion _⟩ x) ≤
        S.circleKernel x (filledCircles (L'.image (S.otherStrand i)))) ↔
      ((S'.circleKernel (jn (E x)) (filledCircles L')).comap (FundamentalGroup.map jn (E x)) ≤
        S'.circleKernel (E x) (filledCircles L')) := by
    intro x
    have hT : (S.circleKernel x (filledCircles (L'.image (S.otherStrand i)))).map
        (FundamentalGroup.map (E : C(S.tubedAt l, S'.surface)) x) =
          S'.circleKernel (E x) (filledCircles L') := by
      rw [← S.circleKernel_image_otherStrand x i L']
      refine S.map_circleKernel_homeomorph S' E x ?_ fun k hk =>
        ⟨_, ⟨k, hk, rfl⟩, fun b u hb => ?_⟩
      · rintro _ ⟨k, hk, rfl⟩
        exact ⟨k, hk, hE k (hIcc hk)⟩
      · have hmem : S.circle (k + l + 1) u ∈ S.tubedAt l := .inl (S.circle_mem_surface _ u)
        have h2 : E ⟨_, hmem⟩ = b := Subtype.ext ((hE k (hIcc hk) _ u rfl).trans hb.symm)
        rw [← h2, E.symm_apply_apply]
    have hP : ∀ d, (FundamentalGroup.map ⟨Set.inclusion (S.tubedAt_subset_pieceOne i),
        continuous_inclusion _⟩ x d ∈ S.circleKernel _
          (filledCircles (L'.image (S.otherStrand i)))) ↔
        FundamentalGroup.map jn (E x)
          (FundamentalGroup.map (E : C(S.tubedAt l, S'.surface)) x d) ∈
            S'.circleKernel (jn (E x)) (filledCircles L') := by
      intro d
      have h2 := S.map_circleKernel_tubeSplit (odd_two_mul_add_one i) hn (jn (E x)) hIcc
      rw [S.circleKernel_image_otherStrand] at h2
      have h3 := map_eq_mulEquivOfPath_evalAt G x d
      rw [← Subgroup.mem_map_iff_mem
          (f := FundamentalGroup.map (S.pushedIncl l) (jn (E x)))
          (S.bijective_map_pushedIncl (odd_two_mul_add_one i) _).injective,
        ← Subgroup.mem_map_iff_mem (f := (fundamentalGroupMulEquivOfPath (G.evalAt x)).toMonoidHom)
          (fundamentalGroupMulEquivOfPath (G.evalAt x)).injective,
        S.map_circleKernel_mulEquivOfPath, h2, MulEquiv.coe_toMonoidHom, ← h3,
        FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
      rfl
    constructor
    · intro h d hd
      obtain ⟨d₀, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective E x).surjective d
      rw [← hT]
      exact ⟨d₀, h ((hP d₀).2 hd), rfl⟩
    · intro h d hd
      rw [← Subgroup.mem_map_iff_mem
        (f := FundamentalGroup.map (E : C(S.tubedAt l, S'.surface)) x)
        (FundamentalGroup.map_homeomorph_bijective E x).injective, hT]
      exact h ((hP d).1 hd)
  constructor
  · intro h z
    obtain ⟨x, rfl⟩ := E.surjective z
    exact (key x).1 (h x)
  · exact fun h x => (key x).2 (h (E x))

/-- **The capped surface is injective in the capped piece.** -/
theorem comap_circleKernel_univ_le_of_isFilledInjective {i : ℕ} (hi : i < S.num) (hn : 2 ≤ S.num)
    (h : S.IsFilledInjective (S.tubedAt_subset_pieceOne i) ((Finset.range S.num).erase i))
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) :
    ((S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
        (Set.inclusion (inter_subset_left :
          (S.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ).comap
        ((S.tubeSplit (odd_two_mul_add_one i) hn).surfaceHomOne x) ≤
      (S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel x univ := by
  rw [← S.image_otherStrand hi, S.isFilledInjective_tubedAt_iff i hn subset_rfl] at h
  rw [← circleKernel_filledCircles_range, ← circleKernel_filledCircles_range]
  exact h x

namespace DoubledHalves

variable {S} (H : S.DoubledHalves)

include H in
/-- **The circle of a strand.** With strands filled the group of the first piece of the split
along a tube is that of the first piece, and its circles are those of the halves. -/
theorem exists_bijective_pieceLoop {i : ℕ} (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) {L' : Finset ℕ}
    (hL' : L' ⊆ Finset.range (S.num - 1)) {m : ℕ} (hm : m < S.num - 1) (a : H.half true)
    (f : C(Circle, H.half true))
    (hf : ∀ u, (f u : M) = S.circle (2 * S.otherStrand i m + 1) u)
    {c : FundamentalGroup (H.half true) a} (hc : RepresentsLoop c f) :
    ∃ Φ : FundamentalGroup (S.tubeSplit (odd_two_mul_add_one i) hn).pieceOne
          (Set.inclusion inter_subset_left x) ⧸
        (S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
          (Set.inclusion inter_subset_left x) (filledCircles L') →*
      FundamentalGroup S.pieceOne (Set.inclusion (H.half_subset true) a) ⧸
        S.circleKernel (Set.inclusion (H.half_subset true) a)
          (filledCircles (L'.image (S.otherStrand i))),
      Bijective Φ ∧ IsConj
        (Φ (QuotientGroup.mk' _ ((S.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x m)))
        (QuotientGroup.mk' _ (FundamentalGroup.map
          ⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩ a c)) := by
  obtain ⟨E, -, ⟨G⟩⟩ := S.exists_tubeSplit_push i hn
  let S' := S.tubeSplit (odd_two_mul_add_one i) hn
  let l := 2 * i + 1
  let jn : C(S'.surface, S'.pieceOne) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let inc : C(S'.pieceOne, S.pieceOne) := S.pushedIncl l
  -- the base points are joined in the first piece
  obtain ⟨P⟩ : Joined (inc (jn x)) (Set.inclusion (H.half_subset true) a) := by
    have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected_tubedAt i)
    have h1 := (PathConnectedSpace.joined (E.symm x)
      ⟨a, .inl (H.half_subset_surface true a.2)⟩).map
        (continuous_inclusion (S.tubedAt_subset_pieceOne i))
    have h2 : Joined (Set.inclusion (S.tubedAt_subset_pieceOne i) (E.symm x))
        (inc (jn (E (E.symm x)))) := ⟨G.evalAt (E.symm x)⟩
    rw [E.apply_symm_apply] at h2
    exact h2.symm.trans h1
  have hbij : Bijective (FundamentalGroup.map inc (jn x)) :=
    S.bijective_map_pushedIncl (odd_two_mul_add_one i) (jn x)
  let e : FundamentalGroup S'.pieceOne (jn x) ≃*
      FundamentalGroup S.pieceOne (Set.inclusion (H.half_subset true) a) :=
    (MulEquiv.ofBijective _ hbij).trans (fundamentalGroupMulEquivOfPath P)
  have he : (S'.circleKernel (jn x) (filledCircles L')).map e.toMonoidHom =
      S.circleKernel (Set.inclusion (H.half_subset true) a)
        (filledCircles (L'.image (S.otherStrand i))) := by
    have h := S.map_circleKernel_tubeSplit (odd_two_mul_add_one i) hn (jn x)
      (filledCircles_subset_Icc hL')
    rw [S.circleKernel_image_otherStrand] at h
    exact ((Subgroup.map_map _ (fundamentalGroupMulEquivOfPath P).toMonoidHom
      (FundamentalGroup.map inc (jn x))).symm.trans
        (congrArg (Subgroup.map (fundamentalGroupMulEquivOfPath P).toMonoidHom) h)).trans
      (S.map_circleKernel_mulEquivOfPath P _)
  refine ⟨(QuotientGroup.congr _ _ e he).toMonoidHom, (QuotientGroup.congr _ _ e he).bijective,
    ?_⟩
  have hcirc : S'.circle (2 * m + 1) = S.circle (2 * S.otherStrand i m + 1) := by
    rw [S.tubeSplit_circle _ hn (by omega) (by omega)]
    exact S.circle_eq_of_modEq (S.add_tube_modEq i m 1)
  have hloop : RepresentsLoop (e (S'.pieceLoop x m))
      ((⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩ :
        C(H.half true, S.pieceOne)).comp f) := by
    show RepresentsLoop (fundamentalGroupMulEquivOfPath P
      (FundamentalGroup.map inc (jn x) (S'.pieceLoop x m))) _
    refine (representsLoop_mulEquivOfPath_iff P).2 ?_
    have h := ((S'.representsLoop_loop x (2 * m)).map jn).map inc
    rwa [show inc.comp (jn.comp (S'.circleMap (2 * m))) =
        (⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩ :
          C(H.half true, S.pieceOne)).comp f from
      ContinuousMap.ext fun u => Subtype.ext ((congrArg (· u) hcirc).trans (hf u).symm)] at h
  exact (QuotientGroup.mk' _).map_isConj (hloop.isConj (hc.map _))

include H in
/-- Asphericity of a circle of the halves passes to the strand of the split along a tube. -/
theorem isAsphericalRelator_pieceLoop {i : ℕ} (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) {L' : Finset ℕ}
    (hL' : L' ⊆ Finset.range (S.num - 1)) {m : ℕ} (hm : m < S.num - 1)
    (h : H.IsAsphericalAt (L'.image (S.otherStrand i)) (S.otherStrand i m)) :
    IsAsphericalRelator (QuotientGroup.mk' ((S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
      (Set.inclusion inter_subset_left x) (filledCircles L'))
        ((S.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x m)) := by
  obtain ⟨a, ha⟩ := (H.isPathConnected true).nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected true)
  have hmem : ∀ u, S.circle (2 * S.otherStrand i m + 1) u ∈ H.half true := fun u => by
    simpa using H.circle_mem (2 * S.otherStrand i m + 1) u
  let f : C(Circle, H.half true) :=
    ⟨fun u => ⟨_, hmem u⟩, (S.circle _).continuous.subtype_mk hmem⟩
  obtain ⟨c, hc⟩ := exists_representsLoop ⟨a, ha⟩ f
  obtain ⟨Φ, hΦ, hconj⟩ := H.exists_bijective_pieceLoop hn x hL' hm ⟨a, ha⟩ f (fun _ => rfl) hc
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  refine IsAsphericalRelator.of_bijective (φ := (MulAut.conj g).toMonoidHom.comp Φ) ?_
    ((MulAut.conj g).bijective.comp hΦ)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hg]
  exact h ⟨a, ha⟩ f (fun _ => rfl) c hc

include H in
/-- **Sections over the capped piece.** With a handle the strands of the split along a tube have
sections, if the circles of the halves are aspherical while there is room. -/
theorem hasSections_tubeSplit (hasph : ∀ L ⊆ Finset.range S.num, ∀ j < S.num, j ∉ L →
      H.HasRoom (insert j L) → H.IsAsphericalAt L j)
    (hg : H.genus ≠ 0) {i : ℕ} (hi : i < S.num) (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) :
    HasSections (QuotientGroup.mk' ((S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
        (Set.inclusion (inter_subset_left :
          (S.tubeSplit (odd_two_mul_add_one i) hn).surface ⊆ _) x) univ))
      fun j : Fin (S.tubeSplit (odd_two_mul_add_one i) hn).num =>
        (S.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x j := by
  refine (S.tubeSplit _ hn).hasSections_capped x fun L' hL' m hm hmL => ?_
  refine H.isAsphericalRelator_pieceLoop hn x hL' hm (hasph _ ?_ _ (S.otherStrand_lt i m) ?_
    ⟨i, hi, ?_, .inl hg⟩)
  · exact Finset.image_subset_iff.2 fun k _ => Finset.mem_range.2 (S.otherStrand_lt i k)
  · rw [Finset.mem_image]
    rintro ⟨k, hk, e⟩
    exact hmL (S.otherStrand_injOn i (hL' hk) (Finset.mem_range.2 hm) e ▸ hk)
  · rw [Finset.mem_insert, Finset.mem_image]
    rintro (e | ⟨k, hk, e⟩)
    exacts [S.otherStrand_ne hi hm e.symm, S.otherStrand_ne hi (Finset.mem_range.1 (hL' hk)) e]

include H in
/-- **Planar halves: aspherical circles.** With one more strand left the circles of the others
are aspherical, if those of the halves are while there is room. -/
theorem isAsphericalRelator_pieceLoop_of_ne (hasph : ∀ L ⊆ Finset.range S.num, ∀ j < S.num,
      j ∉ L → H.HasRoom (insert j L) → H.IsAsphericalAt L j)
    {i : ℕ} (hi : i < S.num) (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) {j : ℕ} (hj : j < S.num - 1)
    {L' : Finset ℕ} (hL' : L' ⊆ (Finset.range (S.num - 1)).erase j) {m : ℕ}
    (hm : m ∈ (Finset.range (S.num - 1)).erase j) (hmL : m ∉ L') :
    IsAsphericalRelator (QuotientGroup.mk' ((S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
      (Set.inclusion inter_subset_left x) (filledCircles L'))
        ((S.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x m)) := by
  have hmr := Finset.mem_of_mem_erase hm
  have hL'r : L' ⊆ Finset.range (S.num - 1) := hL'.trans (Finset.erase_subset _ _)
  have hne : ∀ k ∈ L', k ≠ j := fun k hk => Finset.ne_of_mem_erase (hL' hk)
  refine H.isAsphericalRelator_pieceLoop hn x hL'r (Finset.mem_range.1 hmr) (hasph _ ?_ _
    (S.otherStrand_lt i m) ?_ ⟨i, hi, ?_, .inr ⟨S.otherStrand i j, S.otherStrand_lt i j, ?_,
      S.otherStrand_ne hi hj⟩⟩)
  · exact Finset.image_subset_iff.2 fun k _ => Finset.mem_range.2 (S.otherStrand_lt i k)
  · rw [Finset.mem_image]
    rintro ⟨k, hk, e⟩
    exact hmL (S.otherStrand_injOn i (hL'r hk) hmr e ▸ hk)
  · rw [Finset.mem_insert, Finset.mem_image]
    rintro (e | ⟨k, hk, e⟩)
    exacts [S.otherStrand_ne hi (Finset.mem_range.1 hmr) e.symm,
      S.otherStrand_ne hi (Finset.mem_range.1 (hL'r hk)) e]
  · rw [Finset.mem_insert, Finset.mem_image]
    rintro (e | ⟨k, hk, e⟩)
    · exact Finset.ne_of_mem_erase hm
        (S.otherStrand_injOn i hmr (Finset.mem_range.2 hj) e.symm)
    · exact hne k hk (S.otherStrand_injOn i (hL'r hk) (Finset.mem_range.2 hj) e)

include H in
/-- **Planar halves: the last circle.** If the halves are injective with all strands but two
filled, the circle of one of them has infinite order in the piece of the split along the other
with those strands filled. -/
theorem not_isOfFinOrder_pieceLoop {i : ℕ} (hi : i < S.num) (hn : 2 ≤ S.num)
    [PathConnectedSpace (S.tubeSplit (odd_two_mul_add_one i) hn).surface]
    (x : (S.tubeSplit (odd_two_mul_add_one i) hn).surface) {j : ℕ} (hj : j < S.num - 1)
    (hinj : H.InjectiveAt (((Finset.range S.num).erase i).erase (S.otherStrand i j))) :
    ¬ IsOfFinOrder (QuotientGroup.mk' ((S.tubeSplit (odd_two_mul_add_one i) hn).circleKernel
      (Set.inclusion inter_subset_left x) (filledCircles ((Finset.range (S.num - 1)).erase j)))
        ((S.tubeSplit (odd_two_mul_add_one i) hn).pieceLoop x j)) := by
  have himg : ((Finset.range (S.num - 1)).erase j).image (S.otherStrand i) =
      ((Finset.range S.num).erase i).erase (S.otherStrand i j) := by
    rw [← S.image_otherStrand hi]
    ext k
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨m, ⟨hne, hm⟩, rfl⟩
      exact ⟨fun e => hne (S.otherStrand_injOn i hm (Finset.mem_range.2 hj) e), m, hm, rfl⟩
    · rintro ⟨hne, m, hm, rfl⟩
      exact ⟨m, ⟨fun e => hne (e ▸ rfl), hm⟩, rfl⟩
  obtain ⟨a, ha⟩ := (H.isPathConnected true).nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected true)
  have hmem : ∀ u, S.circle (2 * S.otherStrand i j + 1) u ∈ H.half true := fun u => by
    simpa using H.circle_mem (2 * S.otherStrand i j + 1) u
  let f : C(Circle, H.half true) :=
    ⟨fun u => ⟨_, hmem u⟩, (S.circle _).continuous.subtype_mk hmem⟩
  obtain ⟨c, hc⟩ := exists_representsLoop ⟨a, ha⟩ f
  obtain ⟨Φ, -, hconj⟩ := H.exists_bijective_pieceLoop hn x
    (L' := (Finset.range (S.num - 1)).erase j) (Finset.erase_subset _ _) hj ⟨a, ha⟩ f
    (fun _ => rfl) hc
  intro hfin
  obtain ⟨g, hg⟩ := isConj_iff.1 hconj
  have h1 := ((MulAut.conj g).toMonoidHom.comp Φ).isOfFinOrder hfin
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hg, himg,
    isOfFinOrder_iff_pow_eq_one] at h1
  obtain ⟨n, hn0, hpow⟩ := h1
  rw [← map_pow, ← map_pow] at hpow
  refine H.zpow_notMem_filledCircles ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (S.otherStrand_lt i j) (Finset.notMem_erase _ _) (.inl rfl) (fun _ => rfl) hc
    (.inr ⟨i, hi, fun h => Finset.notMem_erase i _ (Finset.mem_of_mem_erase h),
      (S.otherStrand_ne hi hj).symm⟩) (Int.natCast_ne_zero.2 hn0.ne') ?_
  rw [zpow_natCast]
  exact (hinj true ⟨a, ha⟩
      ((QuotientGroup.eq_one_iff (FundamentalGroup.map
        ⟨Set.inclusion (H.half_subset true), continuous_inclusion _⟩ _ (c ^ n))).1 hpow))

end DoubledHalves

end CyclicSurgery.Split

end
