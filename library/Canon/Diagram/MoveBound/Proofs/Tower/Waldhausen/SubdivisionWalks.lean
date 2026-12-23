/-
The walks of a subdivided target in both directions.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PieceEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SubdividedCells
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Mathlib.Tactic.Positivity

/-!
# The walks of a subdivision

A subdivision carries members into members, so a label of the support of the image of every vertex
gives a map by walks to the subdivided list that is an equivalence of edge paths.  In the other
direction an edge goes to a walk along it through the cells of the subdivision, and a vertex is
joined to the labels of its support by such walks; round a triangle of one member the walks move
into each other boundedly.

## Main results

* `LowDimensionalTopology.Tower.IsSubdividedTarget.collapse`: the map to the subdivided list.
* `LowDimensionalTopology.Tower.exists_subdivisionWalks`: the map back, and the tracks.
-/

open Set Function NormalSurfaces Manifold3
open Diagram (iteratedExp)
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY dZ : ℕ × List (List ℕ)}
  {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

namespace IsSubdividedTarget

variable (hR : IsSubdividedTarget s dY dZ R)
include hR

/-- The image of a vertex has no negative weight and sum one. -/
theorem single_mem_stdSimplex {z : Fin (dZ.1 + 1)} (hz : (z : ℕ) ∈ dZ.2.flatten) :
    R (Pi.single z 1) ∈ stdSimplex ℝ (Fin (dY.1 + 1)) := by
  obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 hz
  obtain ⟨_, -, h⟩ := mem_space_iff_faceSet.1 (hR.image_eq.subset
    (mem_image_of_mem R (faceSet_member_subset hl (single_mem_faceSet hzl))))
  exact h.1

/-- A weight of the vertices in the support gives a weight of the image. -/
theorem mul_single_le {u : Fin (dZ.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace dZ)
    (k : Fin (dZ.1 + 1)) (j : Fin (dY.1 + 1)) : u k * R (Pi.single k 1) j ≤ R u j := by
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  rw [linearMap_eq_sum R u, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine Finset.single_le_sum (f := fun k => u k * R (Pi.single k 1) j) (fun i _ => ?_)
    (Finset.mem_univ k)
  by_cases hi : u i = 0
  · simp [hi]
  · exact mul_nonneg (hul.1.1 i)
      ((hR.single_mem_stdSimplex (List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hi⟩)).1 j)

/-- The vertices of the support of a point stay in a member that holds its image. -/
theorem single_mem_of_image {u : Fin (dZ.1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace dZ)
    {k : Fin (dZ.1 + 1)} (hk : u k ≠ 0) {m : List ℕ} (hm : R u ∈ faceSet dY.1 m) :
    R (Pi.single k 1) ∈ faceSet dY.1 m := by
  obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
  have hk' := hR.single_mem_stdSimplex (List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hk⟩)
  refine ⟨hk', fun j hj => ?_⟩
  have h := hR.mul_single_le hu k j
  rw [hm.2 j hj] at h
  exact (nonpos_of_mul_nonpos_right h ((hul.1.1 k).lt_of_ne' hk)).antisymm (hk'.1 j)

/-- A label of the support of the image of every vertex. -/
theorem exists_supportLabel : ∃ ψ : Fin (dZ.1 + 1) → Fin (dY.1 + 1),
    ∀ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten → R (Pi.single z 1) (ψ z) ≠ 0 :=
  ⟨fun z => Classical.epsilon fun y => R (Pi.single z 1) y ≠ 0, fun _ hz =>
    Classical.epsilon_spec (p := fun y => R (Pi.single _ 1) y ≠ 0) (by
      by_contra! h0
      simpa [h0] using (hR.single_mem_stdSimplex hz).2)⟩

/-- **The map to the subdivided list** is an equivalence of edge paths. -/
theorem collapse {ψ : Fin (dZ.1 + 1) → Fin (dY.1 + 1)}
    (hψ : ∀ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten → R (Pi.single z 1) (ψ z) ≠ 0) :
    let π := fun a b => if a = b then [ψ a] else [ψ a, ψ b]
    IsWalkMap (listFace dZ) (listFace dY) 1 2 ψ π ∧
      IsPathEquivalence (listFace dZ) (listFace dY) ψ π := by
  intro π
  have : CompactSpace (tetrahedraSpace dZ) := compactSpace_tetrahedraSpace
  have hm : MapsTo R (tetrahedraSpace dZ) (tetrahedraSpace dY) :=
    fun x hx => hR.image_eq ▸ mem_image_of_mem R hx
  let φ : C(tetrahedraSpace dZ, tetrahedraSpace dY) :=
    ⟨hm.restrict R _ _,
      (R.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩
  let Ψ : tetrahedraSpace dZ ≃ₜ tetrahedraSpace dY := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ
      ⟨(hm.restrict_inj).2 hR.injOn, (hm.restrict_surjective_iff).2 hR.image_eq.superset⟩)
    φ.continuous
  have hpos : ∀ (u : tetrahedraSpace dZ) (i : Fin (dZ.1 + 1)), u.1 i ≠ 0 → R u.1 (ψ i) ≠ 0 := by
    intro u i hi
    obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 u.2
    have hiz := List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hi⟩
    refine ((mul_pos ((hul.1.1 i).lt_of_ne' hi)
      (((hR.single_mem_stdSimplex hiz).1 _).lt_of_ne' (hψ i hiz))).trans_le
      (hR.mul_single_le u.2 i _)).ne'
  obtain ⟨h, hnull, hpre, hto⟩ := exists_walkMap_of_homotopic φ Ψ ⟨ContinuousMap.Homotopy.refl φ⟩
    (fun l hl => by
      obtain ⟨hlen, -, hle⟩ := hR.isList l hl
      obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
      obtain ⟨M, hM, hsub⟩ := exists_member_of_image hR.image_eq.subset hl
        ⟨⟨v, Nat.lt_succ_of_le (hle v hv).2⟩, hv⟩
      exact ⟨M, hM, fun u hu => (mem_faceSet.1 (hsub (mem_image_of_mem R (mem_faceSet.2
        ⟨(mem_space_iff_faceSet.1 u.2).choose_spec.2.1, hu⟩)))).2⟩) ψ hpos
  refine ⟨h, (isPathEquivalence_iff h).2 ⟨fun a ha => ?_, hnull, hpre, hto⟩⟩
  obtain ⟨_, hmem, hul⟩ := mem_space_iff_faceSet.1 (hR.image_eq.subset (mem_image_of_mem R
    (faceSet_member_subset (List.mem_flatten.1 ha).choose_spec.1
      (single_mem_faceSet (List.mem_flatten.1 ha).choose_spec.2))))
  exact List.mem_flatten.2 ⟨_, hmem, mem_of_mem_faceSet hul (hψ a ha)⟩

/-- A chosen vertex of the support over every point. -/
theorem exists_vertexOver : ∃ ν : (Fin (dY.1 + 1) → ℝ) → Fin (dZ.1 + 1),
    ∀ p ∈ tetrahedraSpace dY, ∃ u ∈ tetrahedraSpace dZ, R u = p ∧ u (ν p) ≠ 0 := by
  refine ⟨fun p => Classical.epsilon fun z => ∃ u ∈ tetrahedraSpace dZ, R u = p ∧ u z ≠ 0,
    fun p hp => ?_⟩
  refine Classical.epsilon_spec (p := fun z => ∃ u ∈ tetrahedraSpace dZ, R u = p ∧ u z ≠ 0) ?_
  obtain ⟨u, hu, hup⟩ := hR.image_eq.superset hp
  obtain ⟨l, -, hul⟩ := mem_space_iff_faceSet.1 hu
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h0
    simpa [h0] using hul.1.2
  exact ⟨i, u, hu, hup, hi⟩

end IsSubdividedTarget

/-- The bound on the walks of a subdivision is below a tower of three levels. -/
theorem two_pow_walks_le (s : ℕ) : 2 ^ (4 * (3 * (s + 2) ^ 2) + 8) ≤ iteratedExp 3 (s + 10) := by
  rw [LowDimensionalTopology.iteratedExp_succ 2]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 : 4 * (3 * (s + 2) ^ 2) + 8 ≤ (s + 10) ^ 3 := by nlinarith [Nat.zero_le (s ^ 3)]
  have h2 : (s + 10) ^ 3 ≤ 2 ^ (3 * (s + 10)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
  refine h1.trans (h2.trans ?_)
  rw [LowDimensionalTopology.iteratedExp_succ 1, LowDimensionalTopology.iteratedExp_succ 0,
    LowDimensionalTopology.iteratedExp_zero]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 10 ≤ s + 10 by omega)
  calc 3 * (s + 10) ≤ 3 * 2 ^ (s + 8) + 3 * 2 := by
        have := (Nat.lt_two_pow_self : s + 8 < 2 ^ (s + 8))
        omega
    _ ≤ 2 ^ (s + 10) := by
        have : 2 ^ (s + 10) = 4 * 2 ^ (s + 8) := by ring
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 3 ≤ s + 8 by omega)
        omega

/-- **The walks of a subdivision.**  The map back by walks is an equivalence of edge paths, every
vertex has tracks to the labels of its support, and over an edge in one member the tracks and the
walk of their labels move boundedly to the edge. -/
theorem exists_subdivisionWalks (hlab : dY.1 ≤ s) (hR : IsSubdividedTarget s dY dZ R) :
    ∃ (θ : Fin (dY.1 + 1) → Fin (dZ.1 + 1))
      (ρ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)))
      (τ : Fin (dZ.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1))) (K : ℕ),
      K ≤ iteratedExp 3 (s + 10) ∧ IsWalkMap (listFace dY) (listFace dZ) K K θ ρ ∧
      IsPathEquivalence (listFace dY) (listFace dZ) θ ρ ∧
      (∀ (z : Fin (dZ.1 + 1)) (y : Fin (dY.1 + 1)), (z : ℕ) ∈ dZ.2.flatten →
        R (Pi.single z 1) y ≠ 0 → IsTrack (listFace dZ) K (τ z y) z (θ y)) ∧
      ∀ (z z' : Fin (dZ.1 + 1)) (y y' : Fin (dY.1 + 1)) (l : List ℕ), l ∈ dZ.2 →
        (z : ℕ) ∈ l → (z' : ℕ) ∈ l → ∀ m ∈ dY.2, R (Pi.single z 1) ∈ faceSet dY.1 m →
        R (Pi.single z' 1) ∈ faceSet dY.1 m → (y : ℕ) ∈ m → (y' : ℕ) ∈ m →
          MovesWithin (listFace dZ) K [z, z'] (τ z y ++ ρ y y' ++ (τ z' y').reverse) := by
  classical
  obtain ⟨q, φ, hq, hφ⟩ := exists_cell_functions hlab hR
  obtain ⟨ν, hν⟩ := hR.exists_vertexOver
  obtain ⟨ψ, hψ⟩ := hR.exists_supportLabel
  obtain ⟨hψw, hψe⟩ := hR.collapse hψ
  set Q := 3 * (s + 2) ^ 2
  set n := 2 ^ Q with hn
  have hqn : 2 ^ Fintype.card (Fin q) ≤ n := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) hq
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  -- vertices over the points of one member lie in one face
  have hcell : ∀ m ∈ dY.2, ∀ a ∈ faceSet dY.1 m, ∀ b ∈ faceSet dY.1 m,
      ∀ c ∈ faceSet dY.1 m, SameSigns φ a b → SameSigns φ b c → SameSigns φ a c →
        listFace dZ (ν a) (ν b) (ν c) := by
    intro m hm a ha b hb c hc hab hbc hac
    obtain ⟨l, hl, hla, hlb, hlc⟩ := hφ _ (faceSet_member_subset hm) (convex_faceSet dY.1 m)
      a ha b hb c hc hab hbc hac
    have key : ∀ p ∈ faceSet dY.1 m, p ∈ R '' faceSet dZ.1 l → (ν p : ℕ) ∈ l := by
      rintro p hp ⟨v, hv, rfl⟩
      obtain ⟨u, hu, hup, hne⟩ := hν _ (faceSet_member_subset hm hp)
      obtain rfl := hR.injOn hu (faceSet_member_subset hl hv) hup
      exact mem_of_mem_faceSet hv hne
    exact ⟨l, hl, key a ha hla, key b hb hlb, key c hc hlc⟩
  have hνz : ∀ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten → ν (R (Pi.single z 1)) = z := by
    intro z hz
    obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 hz
    have he := faceSet_member_subset hl (single_mem_faceSet hzl)
    obtain ⟨u, hu, hup, hne⟩ := hν _ (hR.image_eq.subset (mem_image_of_mem R he))
    obtain rfl := hR.injOn hu he hup
    by_contra h
    exact hne (Pi.single_eq_of_ne (M := fun _ => ℝ) h _)
  choose W hW using fun x y : Fin (dY.1 + 1) → ℝ =>
    (exists_isSegmentWalk (φ := φ) ν x y).imp fun w hw => hw.mono hqn
  let e : Fin (dY.1 + 1) → Fin (dY.1 + 1) → ℝ := fun y => Pi.single y 1
  let θ : Fin (dY.1 + 1) → Fin (dZ.1 + 1) := fun y => ν (e y)
  let ρ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)) := fun a b =>
    if a = b then [θ a] else W (e a) (e b)
  let τ : Fin (dZ.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)) := fun z y =>
    W (R (Pi.single z 1)) (e y)
  set T := 8 ^ Q * (12 * n + 4) with hT
  set K := 2 ^ (4 * Q + 8)
  have hK : T + 7 * n + 20 ≤ K ∧ 2 * T + 5 * n + 20 ≤ K := by
    have h8 : (8 : ℕ) ^ Q = 2 ^ (3 * Q) := (pow_mul (2 : ℕ) 3 Q).symm
    have h4 : 2 ^ (4 * Q + 8) = 256 * (2 ^ (3 * Q) * n) := by
      rw [hn]; ring
    have h1 : 1 ≤ 2 ^ (3 * Q) := Nat.one_le_two_pow
    have : n ≤ 2 ^ (3 * Q) * n := Nat.le_mul_of_pos_left _ h1
    have : 2 ^ (3 * Q) ≤ 2 ^ (3 * Q) * n := Nat.le_mul_of_pos_right _ hn1
    show T + 7 * n + 20 ≤ 2 ^ (4 * Q + 8) ∧ 2 * T + 5 * n + 20 ≤ 2 ^ (4 * Q + 8)
    rw [hT, h8, h4]
    constructor <;> nlinarith
  have hρ : ∀ a b, ∃ w, IsSegmentWalk φ ν n (e a) (e b) w ∧
      MovesWithin (listFace dZ) 1 (ρ a b) w := by
    intro a b
    by_cases h : a = b
    · subst h
      refine ⟨[θ a, θ a], (IsSegmentWalk.of_sameSigns fun i => mul_self_nonneg _).mono hn1, ?_⟩
      simp only [ρ, if_true]
      exact MovesWithin.repeat_last rfl
    · exact ⟨_, hW _ _, by simp only [ρ, if_neg h]; exact .refl _ _⟩
  have htri : ∀ m ∈ dY.2, ∀ {x y z} {u v w : List (Fin (dZ.1 + 1))}, x ∈ faceSet dY.1 m →
      y ∈ faceSet dY.1 m → z ∈ faceSet dY.1 m → IsSegmentWalk φ ν n x y u →
      IsSegmentWalk φ ν n y z v → IsSegmentWalk φ ν n x z w →
        MovesWithin (listFace dZ) T (u ++ v.tail) w := fun m hm x y z u v w hx hy hz h₁ h₂ h₃ =>
    (IsSegmentWalk.triangle (hcell m hm) (convex_faceSet dY.1 m) hqn hx hy hz h₁ h₂ h₃).mono
      (by rw [hT, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq))
  have hwalk : IsWalkMap (listFace dY) (listFace dZ) K K θ ρ := by
    refine ⟨fun a => if_pos rfl, fun a b => ?_, fun a b hab => ?_, fun a b c habc => ?_⟩
    · by_cases h : a = b
      · subst h; simp [ρ]
      · simp only [ρ, if_neg h]
        exact ⟨(hW _ _).head?, (hW _ _).getLast?⟩
    · obtain ⟨m, hm, ha, -, hb⟩ := hab
      by_cases h : a = b
      · simp [ρ, h]
      · simp only [ρ, if_neg h]
        exact ⟨(hW _ _).isChain (hcell m hm) (convex_faceSet dY.1 m)
          (single_mem_faceSet ha) (single_mem_faceSet hb),
          (hW _ _).length_le.trans (by omega)⟩
    · obtain ⟨m, hm, ha, hb, hc⟩ := habc
      obtain ⟨u, hu, hu'⟩ := hρ a b
      obtain ⟨v, hv, hv'⟩ := hρ b c
      obtain ⟨w, hw, hw'⟩ := hρ a c
      have h₁ := hu'.append_right (ρ b c).tail
      have h₂ := hv'.append_head hu.getLast? (hv'.head?_eq.trans hv.head?)
      exact (((h₁.trans h₂).trans (htri m hm (single_mem_faceSet ha) (single_mem_faceSet hb)
        (single_mem_faceSet hc) hu hv hw)).trans hw'.symm).mono (by omega)
  have htrack : ∀ (z : Fin (dZ.1 + 1)) (y : Fin (dY.1 + 1)), (z : ℕ) ∈ dZ.2.flatten →
      R (Pi.single z 1) y ≠ 0 → IsTrack (listFace dZ) K (τ z y) z (θ y) := by
    intro z y hz hy
    obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 hz
    obtain ⟨m, hm, hzm⟩ := mem_space_iff_faceSet.1 (hR.image_eq.subset
      (mem_image_of_mem R (faceSet_member_subset hl (single_mem_faceSet hzl))))
    have hw := hW (R (Pi.single z 1)) (e y)
    refine (IsTrack.of_edges isFaceRel_listFace ?_ hw.getLast?
      (hw.isChain (hcell m hm) (convex_faceSet dY.1 m) hzm
        (single_mem_faceSet (mem_of_mem_faceSet hzm hy)))).mono
      (hw.length_le.trans (by omega))
    rw [hw.head?, hνz z hz]
  have hid : ∀ a, listFace dY a a a → ψ (θ a) = a := by
    intro a ⟨m, hm, ha, _⟩
    obtain ⟨u, hu, hup, hne⟩ := hν _ (faceSet_member_subset hm (single_mem_faceSet ha))
    obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
    have hz := List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hne⟩
    have hone : R u ∈ faceSet dY.1 [(a : ℕ)] := by
      rw [hup]; exact single_mem_faceSet (List.mem_singleton_self _)
    have := mem_of_mem_faceSet (hR.single_mem_of_image hu hne hone) (hψ _ hz)
    exact Fin.ext (List.mem_singleton.1 this)
  refine ⟨θ, ρ, τ, K, two_pow_walks_le s, hwalk, ?_, htrack, ?_⟩
  · -- the collapse is a left inverse
    refine IsPathEquivalence.of_leftInverse isFaceRel_listFace isFaceRel_listFace hwalk hψe hψw
      (fun a ⟨m, hm, ha, _⟩ => ?_) hid fun a b hab => ?_
    · obtain ⟨u, hu, -, hne⟩ := hν _ (faceSet_member_subset hm (single_mem_faceSet ha))
      obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
      have := mem_of_mem_faceSet hul hne
      exact ⟨l, hl, this, this, this⟩
    obtain ⟨m, hm, ha, -, hb⟩ := hab
    have hA := hid a ⟨m, hm, ha, ha, ha⟩
    have hB := hid b ⟨m, hm, hb, hb, hb⟩
    by_cases h : a = b
    · subst h
      refine ⟨1, ?_⟩
      simp only [ρ, if_true, walkImage, hA]
      exact MovesWithin.repeat_last rfl
    simp only [ρ, if_neg h]
    obtain ⟨r, hr⟩ := exists_eq_cons (hW (e a) (e b)).head?
    obtain ⟨k, hk⟩ := exists_movesWithin_walkImage_map ψ rfl (ν (e a)) r
    rw [← hr] at hk
    refine ⟨_, hk.trans (MovesWithin.of_filled (F := listFace dY) (u := a) (v := b)
      (S := {v : Fin (dY.1 + 1) | (v : ℕ) ∈ m})
      (fun a ha b hb c hc => ⟨m, hm, ha, hb, hc⟩) (fun v hv => ?_) ?_ ?_)⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      obtain ⟨p, hp, rfl⟩ := (hW (e a) (e b)).exists_point (convex_faceSet dY.1 m)
        (single_mem_faceSet ha) (single_mem_faceSet hb) hx
      obtain ⟨u, hu, hup, hne⟩ := hν _ (faceSet_member_subset hm hp)
      obtain ⟨l, hl, hul⟩ := mem_space_iff_faceSet.1 hu
      exact mem_of_mem_faceSet (hR.single_mem_of_image hu hne (hup ▸ hp))
        (hψ _ (List.mem_flatten.2 ⟨l, hl, mem_of_mem_faceSet hul hne⟩))
    · rw [List.head?_map, (hW _ _).head?]
      exact congrArg some hA
    · rw [List.getLast?_map, (hW _ _).getLast?]
      exact congrArg some hB
  · intro z z' y y' l hl hz hz' m hm hzm hzm' hy hy'
    have hzf := List.mem_flatten.2 ⟨l, hl, hz⟩
    have hzf' := List.mem_flatten.2 ⟨l, hl, hz'⟩
    have hey := single_mem_faceSet (n := dY.1) hy
    have hey' := single_mem_faceSet (n := dY.1) hy'
    set x := R (Pi.single z 1)
    set x' := R (Pi.single z' 1)
    obtain ⟨v, hv, hv'⟩ := hρ y y'
    obtain ⟨t, ht⟩ := exists_eq_cons hv.head?
    -- the track and the walk to the far label
    have e₁ : MovesWithin (listFace dZ) (2 + T) (τ z y ++ ρ y y') (W x (e y')) := by
      have h₁ := hv'.append_left (τ z y)
      have h₂ : MovesWithin (listFace dZ) 1 (τ z y ++ v) (τ z y ++ v.tail) := by
        rw [ht]
        exact (MovesWithin.repeat_join (hW x (e y)).getLast? t).symm
      exact ((h₁.trans h₂).trans (htri m hm hzm hey hey' (hW _ _) hv (hW _ _))).mono (by omega)
    -- the same through the far vertex
    have e₂ : MovesWithin (listFace dZ) (1 + T) (W x (e y')) (W x x' ++ τ z' y') := by
      obtain ⟨r, hr⟩ := exists_eq_cons (hW x' (e y')).head?
      have h₁ := htri m hm hzm hzm' hey' (hW x x') (hW x' (e y')) (hW x (e y'))
      have h₂ : MovesWithin (listFace dZ) 1 (W x x' ++ (W x' (e y')).tail) (W x x' ++ τ z' y') := by
        show MovesWithin _ _ _ (W x x' ++ W x' (e y'))
        rw [hr]
        exact MovesWithin.repeat_join (hW x x').getLast? r
      exact (h₁.symm.trans h₂).mono (by omega)
    -- the track and back again
    have e₃ : MovesWithin (listFace dZ) (2 * (n + 1) + 1)
        (W x x' ++ τ z' y' ++ (τ z' y').reverse) (W x x') := by
      have hy0 : IsTrack (listFace dZ) (n + 1) (τ z' y') (ν x') (θ y') :=
        (IsTrack.of_edges isFaceRel_listFace (hW x' (e y')).head? (hW _ _).getLast?
          ((hW x' (e y')).isChain (hcell m hm) (convex_faceSet dY.1 m) hzm' hey')).mono
          (hW x' (e y')).length_le
      have h₁ := hy0.moves_append_reverse.append_left (W x x')
      rw [← List.append_assoc] at h₁
      exact h₁.trans (MovesWithin.repeat_last (hW x x').getLast?).symm
    -- the vertices over the segment lie in the member
    have e₄ : MovesWithin (listFace dZ) (n + 1) (W x x') [z, z'] := by
      refine (MovesWithin.of_filled (S := {v : Fin (dZ.1 + 1) | (v : ℕ) ∈ l})
        (fun a ha b hb c hc => ⟨l, hl, ha, hb, hc⟩) (fun v hv => ?_) ?_ ?_).mono
        (hW x x').length_le
      · obtain ⟨p, hp, rfl⟩ := (hW x x').exists_point
          (C := faceSet dY.1 m ∩ R '' faceSet dZ.1 l)
          ((convex_faceSet dY.1 m).inter ((convex_faceSet dZ.1 l).linear_image R))
          ⟨hzm, mem_image_of_mem R (single_mem_faceSet hz)⟩
          ⟨hzm', mem_image_of_mem R (single_mem_faceSet hz')⟩ hv
        obtain ⟨hpm, v', hv', hpv⟩ := hp
        obtain ⟨u, hu, hup, hne⟩ := hν _ (faceSet_member_subset hm hpm)
        obtain rfl := hR.injOn hu (faceSet_member_subset hl hv') (hup.trans hpv.symm)
        exact mem_of_mem_faceSet hv' hne
      · rw [(hW _ _).head?, hνz z hzf]
      · rw [(hW _ _).getLast?, hνz z' hzf']
    exact ((((e₁.append_right _).trans (e₂.append_right _)).trans e₃).trans e₄).symm.mono
      (by omega)

end LowDimensionalTopology.Tower
