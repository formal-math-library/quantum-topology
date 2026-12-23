/-
The map by walks from a target off its surface to the list of the cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutTargetCells

/-!
# The labels of a target on its cut

The segments in the sides of a target give walks in the cells of the cut with bounded moves round
triangles.  The corners of the target then map to the cut by walks along the uncrossed edges, a
label of the cut is tracked to the corners of its carrier on its side, and the map is an
equivalence of edge path groupoids.

## Main results

* `LowDimensionalTopology.Tower.IsTargetCut.exists_cut_walkMap`: the map and its tracks.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet faceSet_subset
  mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

namespace IsTargetCut

variable {s j : ℕ} {dY dZ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} (hy : IsTargetCut s j dY V y)
  (hY : IsTetrahedronList dY) (hZ : IsTetrahedronList dZ)
  (φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y))
  {L : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}
  (hφ : ∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = L z)
  (hmem : ∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
    L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4))

include hy hY hZ hφ hmem in
/-- **The labels of a target on its cut.** -/
theorem exists_cut_walkMap (hZlen : (tetraList dZ).length ≤ s) (hZlab : dZ.1 ≤ s) :
    ∃ (ζ : Fin (dY.1 + 1) → Fin (dZ.1 + 1))
      (ρ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)))
      (τ : Fin (dZ.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1))),
      IsWalkMap (offFaces (listFace dY) (IsCrossed V y)) (listFace dZ)
        (64 ^ (s + 2) ^ 2) (64 ^ (s + 2) ^ 2) ζ ρ ∧
      (∀ i : Fin (dY.1 + 1), (i : ℕ) ∈ dY.2.flatten →
        (ζ i : ℕ) ∈ dZ.2.flatten ∧ L (Pi.single (ζ i) 1) = Pi.single i 1) ∧
      (∀ (a : Fin (dY.1 + 1)) (l : List (Fin (dY.1 + 1))),
        (a :: l).IsChain (fun u v => offFaces (listFace dY) (IsCrossed V y) u u v) →
        (a :: l).getLast? = some a → IsNullPath dZ (walkImage ζ ρ (a :: l)) →
        ∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n (a :: l) [a]) ∧
      (∀ (a b : Fin (dY.1 + 1)) (v : List (Fin (dZ.1 + 1))),
        (a : ℕ) ∈ dY.2.flatten → (b : ℕ) ∈ dY.2.flatten →
        (ζ a :: v).IsChain (fun u w => listFace dZ u u w) → (ζ a :: v).getLast? = some (ζ b) →
        ∃ l, (a :: l).IsChain (fun u w => offFaces (listFace dY) (IsCrossed V y) u u w) ∧
          (a :: l).getLast? = some b ∧
          ∃ n, MovesWithin (listFace dZ) n (walkImage ζ ρ (a :: l)) (ζ a :: v)) ∧
      (∀ c : Fin (dZ.1 + 1), (c : ℕ) ∈ dZ.2.flatten →
        ∃ (a : Fin (dY.1 + 1)) (v : List (Fin (dZ.1 + 1))), (a : ℕ) ∈ dY.2.flatten ∧
          (ζ a :: v).IsChain (fun u w => listFace dZ u u w) ∧ (ζ a :: v).getLast? = some c) ∧
      (∀ (c : Fin (dZ.1 + 1)) (i : Fin (dY.1 + 1)), (c : ℕ) ∈ dZ.2.flatten →
        L (Pi.single c 1) i ≠ 0 → (∀ r ∈ Ioo (0 : ℝ) 1,
          (1 - r) • L (Pi.single c 1) + r • Pi.single i 1 ∉ placedBand V y {0}) →
        IsTrack (listFace dZ) (64 ^ (s + 2) ^ 2) (τ c i) c (ζ i)) ∧
      ∀ (c c' : Fin (dZ.1 + 1)) (i i' : Fin (dY.1 + 1)), listFace dZ c c c' →
        L (Pi.single c 1) i ≠ 0 → (∀ r ∈ Ioo (0 : ℝ) 1,
          (1 - r) • L (Pi.single c 1) + r • Pi.single i 1 ∉ placedBand V y {0}) →
        L (Pi.single c' 1) i' ≠ 0 → (∀ r ∈ Ioo (0 : ℝ) 1,
          (1 - r) • L (Pi.single c' 1) + r • Pi.single i' 1 ∉ placedBand V y {0}) →
        offFaces (listFace dY) (IsCrossed V y) i i i' ∧
          MovesWithin (listFace dZ) (64 ^ (s + 2) ^ 2) (τ c i ++ ρ i i' ++ (τ c' i').reverse)
            [c, c'] := by
  classical
  obtain ⟨θ, ν, hν, hcell⟩ := hy.exists_cells hZ φ hφ hmem
  obtain ⟨h, hh, hnear⟩ := hy.exists_near hY hZ φ hφ hmem
  set q := Fintype.card (Fin (tetraList dZ).length × Fin (dZ.1 + 1)) with hq
  set n := 2 ^ q with hn
  set T := 8 ^ q * (12 * n + 4) with hT
  have hB : 3 * T + 10 * n + 30 ≤ 64 ^ (s + 2) ^ 2 := by
    have h1 : n ≤ 8 ^ q := Nat.pow_le_pow_left (by norm_num) q
    have h2 : 1 ≤ n := Nat.one_le_two_pow
    have h3 : 8 ^ q * 8 ^ q = 64 ^ q := by rw [← mul_pow]; norm_num
    have h4 : 1 ≤ 8 ^ q := Nat.one_le_pow _ _ (by norm_num)
    have h5 : q + 2 ≤ (s + 2) ^ 2 := by
      rw [hq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith
    calc 3 * T + 10 * n + 30 ≤ 64 ^ 2 * (8 ^ q * 8 ^ q) := by rw [hT]; nlinarith
      _ = 64 ^ (q + 2) := by rw [h3, pow_add, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h5
  have hX := hy.isMarking hY
  set K := offFaces (listFace dY) (IsCrossed V y)
  set F := listFace dZ
  have hbij := bijOn_cut φ hφ
  have hC : ∀ t a, Convex ℝ (cornerSide V y t a) := convex_cornerSide V y
  -- vertices of points
  have hvmem : ∀ z ∈ cutComplement V y, (ν z : ℕ) ∈ dZ.2.flatten ∧
      ∃ u ∈ tetrahedraSpace dZ, L u = z ∧ u (ν z) ≠ 0 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := hbij.surjOn hz
    obtain ⟨l, hl, -, h0⟩ := mem_tetrahedraSpace.1 hu
    exact ⟨List.mem_flatten.2 ⟨l, hl, not_not.1 fun hn => hν _ hz u hu rfl (h0 _ hn)⟩,
      u, hu, rfl, hν _ hz u hu rfl⟩
  have hnearν : ∀ t a, ∀ z ∈ cornerSide V y t a, z (h (ν z)) ≠ 0 ∧
      ∃ b, V t b = h (ν z) ∧ ¬IsCrossed V y (V t a) (V t b) := by
    intro t a z hz
    obtain ⟨-, u, hu, rfl, hne⟩ := hvmem z (hy.cornerSide_subset hz)
    exact hnear t a u hu hz _ hne
  have hsingle : ∀ {c : Fin (dZ.1 + 1)} {l : List ℕ}, (c : ℕ) ∈ l →
      Pi.single c (1 : ℝ) ∈ faceSet dZ.1 l := fun {c l} hcl => mem_faceSet.2
    ⟨single_mem_stdSimplex ℝ _, fun i hi => by simp [show i ≠ c from fun e => hi (e ▸ hcl)]⟩
  have hνL : ∀ c : Fin (dZ.1 + 1), (c : ℕ) ∈ dZ.2.flatten → ν (L (Pi.single c 1)) = c := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    have hu := faceSet_subset hl (fun _ h => h) (hsingle hcl)
    by_contra hne
    exact hν _ (hbij.mapsTo hu) _ hu rfl (by simp [hne])
  let ζ : Fin (dY.1 + 1) → Fin (dZ.1 + 1) := fun i => ν (Pi.single i 1)
  -- corners
  have hKt : ∀ {a b c : Fin (dY.1 + 1)}, K a b c → ∃ t α,
      a = V t α ∧ (∃ β, b = V t β ∧ ¬IsCrossed V y (V t α) (V t β)) ∧
        ∃ γ, c = V t γ ∧ ¬IsCrossed V y (V t α) (V t γ) := by
    rintro a b c ⟨hF, hab, hbc⟩
    obtain ⟨t, ⟨α, rfl⟩, ⟨β, rfl⟩, ⟨γ, rfl⟩⟩ := (listFace_iff_exists hY hy.label).1 hF
    exact ⟨t, α, rfl, ⟨β, rfl, hab⟩, γ, rfl, fun h => by
      have := (hX.even hF).1 h
      tauto⟩
  have hcorner : ∀ i : Fin (dY.1 + 1), (i : ℕ) ∈ dY.2.flatten → (ζ i : ℕ) ∈ dZ.2.flatten ∧
      L (Pi.single (ζ i) 1) = Pi.single i 1 ∧ h (ζ i) = i := by
    intro i hi
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 hi
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hY hy.label hl
    obtain ⟨α, rfl⟩ := (ht i).2 hil
    have hz : Pi.single (V t α) (1 : ℝ) ∈ cornerSide V y t α :=
      single_mem_cornerSide (hX.irrefl _)
    obtain ⟨hf, u, hu, hLu, hne⟩ := hvmem _ (hy.cornerSide_subset hz)
    obtain ⟨l', hl', hcl⟩ := List.mem_flatten.1 hf
    obtain ⟨t', a', hside⟩ := hy.exists_member_side hY hZ φ hφ hmem hl'
    obtain ⟨h0, -, h1⟩ := hy.placed_spec (hside _ (hsingle hcl)).1
    have hzero : ∀ k, k ≠ V t α → L (Pi.single (ζ (V t α)) 1) k = 0 := fun k hk =>
      hy.apply_eq_zero hmem hu hne (by simp [hLu, hk])
    refine ⟨hf, funext fun k => ?_, ?_⟩
    · by_cases hk : k = V t α
      · rw [hk, Pi.single_eq_same]
        exact (Finset.sum_eq_single _ (fun k _ hk => hzero k hk)
          fun h => absurd (Finset.mem_univ _) h).symm.trans h1
      · rw [hzero k hk, Pi.single_eq_of_ne hk]
    · by_contra hne'
      refine (hnearν t α _ hz).1 ?_
      simp only [ζ] at hne'
      rw [Pi.single_eq_of_ne hne']
  -- walks
  choose W hW using fun x y => exists_isSegmentWalk (φ := θ) ν x y
  have hWF : ∀ t a, ∀ x ∈ cornerSide V y t a, ∀ z ∈ cornerSide V y t a,
      (W x z).IsChain fun u v => F u u v := fun t a x hx z hz =>
    (hW x z).isChain (hcell t a) (hC t a) hx hz
  have hWlen : ∀ x z, (W x z).length ≤ n + 1 := fun x z => (hW x z).length_le
  have hWtri : ∀ t a, ∀ x ∈ cornerSide V y t a, ∀ p ∈ cornerSide V y t a,
      ∀ z ∈ cornerSide V y t a, MovesWithin F T (W x p ++ (W p z).tail) (W x z) :=
    fun t a x hx p hp z hz =>
      IsSegmentWalk.triangle (hcell t a) (hC t a) le_rfl hx hp hz (hW x p) (hW p z) (hW x z)
  let ρ : Fin (dY.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)) := fun i i' =>
    if i = i' then [ζ i] else W (Pi.single i 1) (Pi.single i' 1)
  let τ : Fin (dZ.1 + 1) → Fin (dY.1 + 1) → List (Fin (dZ.1 + 1)) := fun c i =>
    W (L (Pi.single c 1)) (Pi.single i 1)
  have hWρ : ∀ {t a i i'}, Pi.single i (1 : ℝ) ∈ cornerSide V y t a →
      MovesWithin F (n + 2) (W (Pi.single i 1) (Pi.single i' 1)) (ρ i i') := by
    intro t a i i' hi
    by_cases hii : i = i'
    · subst hii
      have hfill : F (ζ i) (ζ i) (ζ i) := hcell t a _ hi _ hi _ hi (fun _ => mul_self_nonneg _)
        (fun _ => mul_self_nonneg _) (fun _ => mul_self_nonneg _)
      have h1 := MovesWithin.of_filled (F := F) (S := {ζ i}) (by simp [hfill])
        (l := W (Pi.single i 1) (Pi.single i 1)) (fun v hv => by
          obtain ⟨r, -, rfl⟩ := (hW _ _).exists_eq hv
          simp [ζ]) (hW _ _).head? (hW _ _).getLast?
      simp only [ρ, if_true]
      exact ((h1.mono (hWlen _ _)).trans
        (MovesWithin.of_move (.repeated [] [] (ζ i)))).mono (by omega)
    · simp only [ρ, if_neg hii]
      exact .refl _ _
  have hρends : ∀ a b, (ρ a b).head? = some (ζ a) ∧ (ρ a b).getLast? = some (ζ b) := fun a b => by
    by_cases hab : a = b
    · simp [ρ, hab]
    · simp only [ρ, if_neg hab]
      exact ⟨(hW _ _).head?, (hW _ _).getLast?⟩
  have hmap : IsWalkMap K F (64 ^ (s + 2) ^ 2) (64 ^ (s + 2) ^ 2) ζ ρ := by
    refine ⟨fun a => by simp [ρ], hρends, fun a b hab => ?_, fun a b c habc => ?_⟩
    · obtain ⟨t, α, rfl, -, β, rfl, hβ⟩ := hKt hab
      by_cases he : V t α = V t β
      · simp [ρ, he]
      · simp only [ρ, if_neg he]
        exact ⟨hWF t α _ (single_mem_cornerSide (hX.irrefl _)) _ (single_mem_cornerSide hβ),
          (hWlen _ _).trans (by omega)⟩
    · obtain ⟨t, α, rfl, ⟨β, rfl, hβ⟩, γ, rfl, hγ⟩ := hKt habc
      have mα := single_mem_cornerSide (V := V) (y := y) (hX.irrefl (V t α))
      have mβ := single_mem_cornerSide (V := V) (y := y) hβ
      have mγ := single_mem_cornerSide (V := V) (y := y) hγ
      have e₁ := (hWρ mα (i' := V t β)).symm.append_right (ρ (V t β) (V t γ)).tail
      have e₂ := (hWρ mβ (i' := V t γ)).symm.append_head (hW (Pi.single (V t α) 1) _).getLast?
        (hρends _ _).1
      exact (((e₁.trans e₂).trans (hWtri t α _ mα _ mβ _ mγ)).trans (hWρ mα)).mono (by omega)
  -- tracks and squares
  let Near : Fin (dZ.1 + 1) → Fin (dY.1 + 1) → Prop := fun c i =>
    L (Pi.single c 1) i ≠ 0 ∧ 5 / 8 ≤ sideWeight (IsCrossed V y) i (L (Pi.single c 1))
  have hside : ∀ {c i t a}, Near c i → L (Pi.single c 1) ∈ cornerSide V y t a →
      ∃ b, V t b = i ∧ Pi.single i (1 : ℝ) ∈ cornerSide V y t a ∧
        ¬IsCrossed V y (V t a) (V t b) := by
    intro c i t a hci hc
    obtain ⟨b, rfl⟩ : i ∈ range (V t) :=
      not_not.1 fun hn => hci.1 ((hy.placed_spec hc.1).1 _ hn)
    have hab := hy.not_isCrossed_of_mem hY hc ⟨hc.1, hci.2⟩
    exact ⟨b, rfl, single_mem_cornerSide hab, hab⟩
  have hsquare : ∀ {c c' i i'}, F c c c' → Near c i → Near c' i' → K i i i' ∧
      MovesWithin F (64 ^ (s + 2) ^ 2) (τ c i ++ ρ i i' ++ (τ c' i').reverse) [c, c'] := by
    rintro c c' i i' ⟨l, hl, -, hcl, hcl'⟩ hci hci'
    obtain ⟨t, a, hl'⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
    have mc := hl' _ (hsingle hcl)
    have mc' := hl' _ (hsingle hcl')
    obtain ⟨b, rfl, mi, hb⟩ := hside hci mc
    obtain ⟨b', rfl, mi', hb'⟩ := hside hci' mc'
    have hK : K (V t b) (V t b) (V t b') := by
      refine ⟨(listFace_iff_exists hY hy.label).2 ⟨t, mem_range_self _, mem_range_self _,
        mem_range_self _⟩, hX.irrefl _, fun hx => ?_⟩
      have := hX.even ((listFace_iff_exists hY hy.label).2
        ⟨t, mem_range_self a, mem_range_self b, mem_range_self b'⟩)
      tauto
    refine ⟨hK, ?_⟩
    have hc : (c : ℕ) ∈ dZ.2.flatten := List.mem_flatten.2 ⟨l, hl, hcl⟩
    have hc' : (c' : ℕ) ∈ dZ.2.flatten := List.mem_flatten.2 ⟨l, hl, hcl'⟩
    set x := L (Pi.single c 1)
    set x' := L (Pi.single c' 1)
    set p : Fin (dY.1 + 1) → ℝ := Pi.single (V t b) 1
    set p' : Fin (dY.1 + 1) → ℝ := Pi.single (V t b') 1
    have lastτ : (τ c (V t b)).getLast? = some (ζ (V t b)) := (hW _ _).getLast?
    have lastτ' : (τ c' (V t b')).getLast? = some (ζ (V t b')) := (hW _ _).getLast?
    have headR : ((τ c' (V t b')).reverse).head? = some (ζ (V t b')) := by
      simpa using lastτ'
    obtain ⟨r₁, hr₁⟩ := List.head?_eq_some_iff.1 (hρends (V t b) (V t b')).1
    have lastU : (τ c (V t b) ++ (ρ (V t b) (V t b')).tail).getLast? = some (ζ (V t b')) := by
      obtain ⟨u₀, hu₀⟩ := List.getLast?_eq_some_iff.1 lastτ
      rw [hu₀, List.append_assoc, List.singleton_append, hr₁, List.tail_cons, ← hr₁,
        List.getLast?_append, (hρends _ _).2]
      rfl
    have e₁ := (MovesWithin.join (F := F) lastτ (hρends (V t b) (V t b')).1).append_right
      (τ c' (V t b')).reverse
    have e₂ := MovesWithin.join (F := F) lastU headR
    have e₃ := ((hWρ mi (i' := V t b')).symm.append_head lastτ (hρends _ _).1).append_right
      (τ c' (V t b')).reverse.tail
    have e₄ := (hWtri t a x mc p mi p' mi').append_right (τ c' (V t b')).reverse.tail
    have e₅ := (hWtri t a x mc x' mc' p' mi').symm.append_right (τ c' (V t b')).reverse.tail
    have hcc : MovesWithin F (n + 1) (W x x') [c, c'] := by
      refine (MovesWithin.of_filled (F := F) (S := {c, c'}) ?_ ?_
        ((hW x x').head?.trans (by rw [hνL c hc]))
        ((hW x x').getLast?.trans (by rw [hνL c' hc']))).mono (hWlen _ _)
      · intro u hu v hv w hw
        refine ⟨l, hl, ?_, ?_, ?_⟩
        · rcases hu with rfl | rfl <;> assumption
        · rcases hv with rfl | rfl <;> assumption
        · rcases hw with rfl | rfl <;> assumption
      · intro v hv
        obtain ⟨r, hr, rfl⟩ := (hW x x').exists_eq hv
        have hlm := (convex_faceSet dZ.1 l).lineMap_mem (hsingle hcl) (hsingle hcl') hr
        have e : L (AffineMap.lineMap (Pi.single c 1) (Pi.single c' 1) r) =
            AffineMap.lineMap x x' r := by
          simp [AffineMap.lineMap_apply_module, x, x']
        have hne := hν _ (e ▸ hbij.mapsTo (faceSet_subset hl (fun _ h => h) hlm)) _
          (faceSet_subset hl (fun _ h => h) hlm) e
        by_contra hno
        simp only [mem_insert_iff, mem_singleton_iff, not_or,
          AffineMap.lineMap_apply_module] at hno hne
        exact hne (by simp [hno.1, hno.2])
    have e₆ := (hcc.append_right (W x' p').tail).append_right (τ c' (V t b')).reverse.tail
    have headτ' : (τ c' (V t b')).head? = some c' := (hW _ _).head?.trans (by rw [hνL c' hc'])
    have e₇ : MovesWithin F (2 * (n + 1) + 3)
        ([c, c'] ++ (W x' p').tail ++ (τ c' (V t b')).reverse.tail) [c, c'] := by
      obtain ⟨r₂, hr₂⟩ := List.head?_eq_some_iff.1 headτ'
      have g₁ : MovesWithin F 1 ([c, c'] ++ (τ c' (V t b')).tail) ([c, c'] ++ τ c' (V t b')) :=
        (MovesWithin.join (F := F) rfl headτ').symm
      have g₂ : MovesWithin F 1 (τ c' (V t b') ++ (τ c' (V t b')).reverse.tail)
          (τ c' (V t b') ++ (τ c' (V t b')).reverse) :=
        (MovesWithin.join (F := F) lastτ' headR).symm
      have hchain : IsTrack F (n + 1) (τ c' (V t b')) c' (ζ (V t b')) :=
        ⟨headτ', lastτ', (hWF t a _ mc' _ mi').imp fun _ _ h =>
          IsWalkMap.track_step isFaceRel_listFace h, hWlen _ _⟩
      have g₃ := ((g₂.trans hchain.moves_append_reverse).congr [c, c'] []).trans
        (MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [c] [] c'))
      simp only [List.append_nil] at g₃
      exact ((g₁.append_right _).trans (by simpa [List.append_assoc] using g₃)).mono (by omega)
    exact (((((((e₁.trans e₂).trans e₃).trans e₄).trans e₅)).trans e₆).trans e₇).mono (by omega)
  have hmiss : ∀ {c : Fin (dZ.1 + 1)} {i}, (c : ℕ) ∈ dZ.2.flatten → L (Pi.single c 1) i ≠ 0 →
      (∀ r ∈ Ioo (0 : ℝ) 1,
        (1 - r) • L (Pi.single c 1) + r • Pi.single i 1 ∉ placedBand V y {0}) → Near c i := by
    intro c i hc hi hm
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    obtain ⟨t, a, hl'⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
    have mc := hl' _ (hsingle hcl)
    obtain ⟨b, rfl⟩ : i ∈ range (V t) := not_not.1 fun hn => hi ((hy.placed_spec mc.1).1 _ hn)
    exact ⟨hi, (hy.mem_cornerSide_of_miss hY mc.1 (hy.cornerSide_subset mc) hm).2⟩
  have htrack : ∀ {c : Fin (dZ.1 + 1)} {i}, (c : ℕ) ∈ dZ.2.flatten → Near c i →
      IsTrack F (64 ^ (s + 2) ^ 2) (τ c i) c (ζ i) := by
    intro c i hc hci
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    obtain ⟨t, a, hl'⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
    obtain ⟨b, rfl, mi, -⟩ := hside hci (hl' _ (hsingle hcl))
    exact ⟨(hW _ _).head?.trans (by rw [hνL c hc]), (hW _ _).getLast?,
      (hWF t a _ (hl' _ (hsingle hcl)) _ mi).imp fun _ _ h =>
        IsWalkMap.track_step isFaceRel_listFace h, (hWlen _ _).trans (by omega)⟩
  have hfl : ∀ {a b c : Fin (dY.1 + 1)}, K a b c → (a : ℕ) ∈ dY.2.flatten :=
    fun ⟨⟨l, hl, ha, _⟩, _⟩ => List.mem_flatten.2 ⟨l, hl, ha⟩
  have hFfl : ∀ {a b c : Fin (dZ.1 + 1)}, F a b c → (a : ℕ) ∈ dZ.2.flatten ∧
      (c : ℕ) ∈ dZ.2.flatten := fun ⟨l, hl, ha, _, hc⟩ =>
    ⟨List.mem_flatten.2 ⟨l, hl, ha⟩, List.mem_flatten.2 ⟨l, hl, hc⟩⟩
  have hface : ∀ a b c, F a b c → K (h a) (h b) (h c) := by
    rintro a b c ⟨l, hl, ha, hb, hc⟩
    have hf : ∀ {v : Fin (dZ.1 + 1)}, (v : ℕ) ∈ l → (v : ℕ) ∈ dZ.2.flatten := fun hv =>
      List.mem_flatten.2 ⟨l, hl, hv⟩
    have k₁ := (hsquare ⟨l, hl, ha, ha, hb⟩ (hh a (hf ha)) (hh b (hf hb))).1
    have k₂ := (hsquare ⟨l, hl, hb, hb, hc⟩ (hh b (hf hb)) (hh c (hf hc))).1
    obtain ⟨t, p, hl'⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
    obtain ⟨α, hα, -⟩ := hside (hh a (hf ha)) (hl' _ (hsingle ha))
    obtain ⟨β, hβ, -⟩ := hside (hh b (hf hb)) (hl' _ (hsingle hb))
    obtain ⟨γ, hγ, -⟩ := hside (hh c (hf hc)) (hl' _ (hsingle hc))
    exact ⟨(listFace_iff_exists hY hy.label).2 ⟨t, ⟨α, hα⟩, ⟨β, hβ⟩, γ, hγ⟩, k₁.2.2, k₂.2.2⟩
  -- the image along the near labels
  have hback : ∀ (a : Fin (dY.1 + 1)) (l : List (Fin (dY.1 + 1))), (a : ℕ) ∈ dY.2.flatten →
      (a :: l).IsChain (fun u v => K u u v) →
      ∃ k, MovesWithin K k ((walkImage ζ ρ (a :: l)).map h) (a :: l) := by
    intro a l
    induction l generalizing a with
    | nil => exact fun ha _ => ⟨0, by simp [walkImage, (hcorner a ha).2.2, MovesWithin.refl]⟩
    | cons b l ih =>
      intro ha hc
      obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
      have hb : (b : ℕ) ∈ dY.2.flatten := by
        obtain ⟨⟨m, hm, -, -, hbm⟩, -⟩ := hab
        exact List.mem_flatten.2 ⟨m, hm, hbm⟩
      obtain ⟨k, hk⟩ := ih b hb hc'
      obtain ⟨t, α, rfl, -, β, rfl, hβ⟩ := hKt hab
      set a := V t α
      set b := V t β
      have mα : Pi.single a (1 : ℝ) ∈ cornerSide V y t α := single_mem_cornerSide (hX.irrefl _)
      have mβ : Pi.single b (1 : ℝ) ∈ cornerSide V y t α := single_mem_cornerSide hβ
      have hS : ∀ u ∈ ({a, b} : Set _), ∀ v ∈ ({a, b} : Set _), ∀ w ∈ ({a, b} : Set _),
          K u v w := by
        have hr : ∀ u ∈ ({a, b} : Set _), u ∈ range (V t) := by
          rintro u (rfl | rfl) <;> exact mem_range_self _
        have hn : ∀ u ∈ ({a, b} : Set _), ∀ v ∈ ({a, b} : Set _), ¬IsCrossed V y u v := by
          rintro u (rfl | rfl) v (rfl | rfl)
          exacts [hX.irrefl _, hβ, fun e => hβ (hX.symm e), hX.irrefl _]
        exact fun u hu v hv w hw => ⟨(listFace_iff_exists hY hy.label).2
          ⟨t, hr u hu, hr v hv, hr w hw⟩, hn u hu v hv, hn v hv w hw⟩
      have hmem' : ∀ v ∈ (ρ a b).map h, v ∈ ({a, b} : Set _) := by
        intro v hv
        obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hv
        by_cases he : a = b
        · simp only [ρ, if_pos he, List.mem_singleton] at hcm
          exact hcm ▸ .inl (hcorner a ha).2.2
        simp only [ρ, if_neg he] at hcm
        obtain ⟨r, hr, rfl⟩ := (hW _ _).exists_eq hcm
        have hne := (hnearν t α _ ((hC t α).lineMap_mem mα mβ hr)).1
        by_contra hno
        simp only [mem_insert_iff, mem_singleton_iff, not_or,
          AffineMap.lineMap_apply_module] at hno hne
        exact hne (by simp [hno.1, hno.2])
      have hfill := MovesWithin.of_filled hS hmem' (u := a) (v := b)
        (by simp [List.head?_map, (hρends a b).1, (hcorner a ha).2.2])
        (by simp [List.getLast?_map, (hρends a b).2, (hcorner b hb).2.2])
      have e₁ := hk.append_head (u := (ρ a b).map h) (p := b)
        (by simp [List.getLast?_map, (hρends a b).2, (hcorner b hb).2.2])
        (by simp [List.head?_map, hmap.head?_walkImage b l, (hcorner b hb).2.2])
      have e₂ := hfill.append_right (b :: l).tail
      have e := e₁.trans e₂
      rw [← List.map_tail, ← List.map_append] at e
      exact ⟨_, e⟩
  have hself : ∀ a : Fin (dY.1 + 1), (a : ℕ) ∈ dY.2.flatten → Near (ζ a) a ∧
      MovesWithin F (n + 2) (τ (ζ a) a) [ζ a] := by
    intro a ha
    obtain ⟨hf, hL, hha⟩ := hcorner a ha
    have := hh (ζ a) hf
    rw [hha] at this
    refine ⟨this, ?_⟩
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 ha
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_mem hY hy.label hl
    obtain ⟨α, rfl⟩ := (ht a).2 hcl
    have := hWρ (i' := V t α) (single_mem_cornerSide (V := V) (y := y) (hX.irrefl (V t α)))
    simpa [τ, hL, ρ] using this
  -- the preimage of a path
  have hlift : ∀ (w : List (Fin (dZ.1 + 1))) (a z : Fin (dZ.1 + 1)), (a : ℕ) ∈ dZ.2.flatten →
      (a :: w).IsChain (fun u v => F u u v) → (a :: w).getLast? = some z →
      ∃ k, MovesWithin F k (walkImage ζ ρ ((a :: w).map h))
        ((τ a (h a)).reverse ++ (a :: w) ++ τ z (h z)) := by
    intro w
    induction w with
    | nil =>
      intro a z ha _ hz
      obtain rfl : a = z := by simpa using hz
      have ht := htrack ha (hh a ha)
      have e := ht.moves_reverse_append.symm.trans (MovesWithin.repeat_join (F := F) (b := a)
        (w := (τ a (h a)).reverse) (by simpa using ht.head) (τ a (h a)))
      exact ⟨_, by simpa [walkImage] using e⟩
    | cons b w ih =>
      intro a z ha hc hz
      obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
      rw [List.getLast?_cons_cons] at hz
      obtain ⟨k, hk⟩ := ih b z (hFfl hab).2 hc' hz
      have hta := htrack ha (hh a ha)
      have htb := htrack (hFfl hab).2 (hh b (hFfl hab).2)
      have sq := (hsquare hab (hh a ha) (hh b (hFfl hab).2)).2
      obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 (hρends (h a) (h b)).1
      obtain ⟨r', hr'⟩ := List.getLast?_eq_some_iff.1 (hρends (h a) (h b)).2
      obtain ⟨k₁, e₁⟩ : ∃ k₁, MovesWithin F k₁ (ρ (h a) (h b))
          ((τ a (h a)).reverse ++ [a, b] ++ τ b (h b)) := by
        have g₁ := (hta.moves_reverse_append.symm).congr [] (ρ (h a) (h b))
        have g₂ := (htb.moves_reverse_append.symm).congr
          ((τ a (h a)).reverse ++ τ a (h a) ++ ρ (h a) (h b)) []
        have g₀ : MovesWithin F (1 + 1) (ρ (h a) (h b))
            ([ζ (h a)] ++ ρ (h a) (h b) ++ [ζ (h b)]) := by
          refine ((MovesWithin.repeat_last (F := F) (hρends (h a) (h b)).2).trans ?_)
          refine MovesWithin.append_right ?_ [ζ (h b)]
          rw [hr]
          exact (MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [] r _)).symm
        simp only [List.nil_append, List.append_nil] at g₁ g₂
        have g := sq.congr (τ a (h a)).reverse (τ b (h b))
        simp only [List.append_assoc] at g g₁ g₂ g₀
        have g₁' := g₁.append_right [ζ (h b)]
        simp only [List.append_assoc] at g₁'
        have g' := ((g₀.trans g₁').trans g₂).trans g
        exact ⟨_, by simpa [List.append_assoc] using g'⟩
      have e₂ : MovesWithin F 1 (ρ (h a) (h b) ++ (walkImage ζ ρ ((b :: w).map h)).tail)
          (ρ (h a) (h b) ++ walkImage ζ ρ ((b :: w).map h)) :=
        (MovesWithin.join (F := F) (hρends (h a) (h b)).2
          (hmap.head?_walkImage (h b) (w.map h))).symm
      have e₃ := (e₁.append_right (walkImage ζ ρ ((b :: w).map h))).trans
        (hk.append_left ((τ a (h a)).reverse ++ [a, b] ++ τ b (h b)))
      have e₄ := htb.moves_append_reverse.congr ((τ a (h a)).reverse ++ [a, b])
        ((b :: w) ++ τ z (h z))
      have e₅ : MovesWithin F (1 + 1) ((τ a (h a)).reverse ++ [a, b] ++ [b] ++ ((b :: w) ++
          τ z (h z))) ((τ a (h a)).reverse ++ (a :: b :: w) ++ τ z (h z)) := by
        refine MovesWithin.trans (w' := (τ a (h a)).reverse ++ [a, b] ++ ((b :: w) ++ τ z (h z)))
          ?_ ?_
        · simpa [List.append_assoc] using MovesWithin.of_move (PathMove.repeated (F := F)
            ((τ a (h a)).reverse ++ [a]) ((b :: w) ++ τ z (h z)) b)
        · simpa [List.append_assoc] using MovesWithin.of_move (PathMove.repeated (F := F)
            ((τ a (h a)).reverse ++ [a]) (w ++ τ z (h z)) b)
      refine ⟨_, e₂.trans (e₃.trans (?_ : MovesWithin F (2 * 64 ^ (s + 2) ^ 2 + (1 + 1)) _ _))⟩
      convert e₄.trans e₅ using 1
      simp [List.append_assoc]
  refine ⟨ζ, ρ, τ, hmap, fun i hi => ⟨(hcorner i hi).1, (hcorner i hi).2.1⟩,
    fun a l hc hlast hnull => ?_, fun a b v ha hb hv hvb => ?_, fun c hc => ?_,
    fun c i hc hi hm => htrack hc (hmiss hc hi hm),
    fun c c' i i' hcc hi hm hi' hm' =>
      hsquare hcc (hmiss (hFfl hcc).1 hi hm) (hmiss (hFfl hcc).2 hi' hm')⟩
  · cases l with
    | nil => exact ⟨0, .refl _ _⟩
    | cons x l =>
      have ha := hfl (List.isChain_cons_cons.1 hc).1
      obtain ⟨z, hz, k, hk⟩ := hnull
      obtain rfl : ζ a = z := by simpa [hmap.head?_walkImage] using hz
      obtain ⟨k', hk'⟩ := hback a (x :: l) ha hc
      exact ⟨_, hk'.symm.trans (by simpa [(hcorner a ha).2.2] using hk.map hface)⟩
  · obtain ⟨hfa, -, hha⟩ := hcorner a ha
    obtain ⟨-, -, hhb⟩ := hcorner b hb
    obtain ⟨k, hk⟩ := hlift v (ζ a) (ζ b) hfa hv hvb
    have hc₁ : a :: v.map h = (ζ a :: v).map h := by simp [hha]
    have hc₂ : (a :: v.map h).IsChain (fun u w => K u u w) := by
      rw [hc₁]
      exact (List.isChain_map _).2 (hv.imp fun u w e => hface u u w e)
    have hc₃ : (a :: v.map h).getLast? = some b := by
      rw [hc₁, List.getLast?_map, hvb]
      simp [hhb]
    obtain ⟨v₀, hv₀⟩ := List.getLast?_eq_some_iff.1 hvb
    rw [← hc₁, hha, hhb] at hk
    have g₁ := (((hself a ha).2.reverse fun _ _ _ e => isFaceRel_listFace.swap
      (isFaceRel_listFace.rot (isFaceRel_listFace.swap e))).congr [] (ζ a :: v)).append_right
      (τ (ζ b) b)
    have g₂ := (hself b hb).2.congr ([ζ a] ++ (ζ a :: v)) []
    have g₃ : MovesWithin F (1 + 1) ([ζ a] ++ (ζ a :: v) ++ [ζ b]) (ζ a :: v) := by
      refine MovesWithin.trans (w' := [ζ a] ++ (ζ a :: v)) ?_
        (MovesWithin.of_move (by simpa using PathMove.repeated (F := F) [] v (ζ a)))
      rw [hv₀]
      simpa [List.append_assoc] using
        MovesWithin.of_move (PathMove.repeated (F := F) (ζ a :: v₀) [] (ζ b))
    simp only [List.nil_append, List.append_nil, List.reverse_singleton] at g₁ g₂
    exact ⟨v.map h, hc₂, hc₃, _, ((hk.trans g₁).trans g₂).trans g₃⟩
  · obtain ⟨hne, hwt⟩ := hh c hc
    have ht := htrack hc (hh c hc)
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.1 (show (τ c (h c)).reverse.head? = some (ζ (h c))
      by simpa using ht.last)
    refine ⟨h c, v, ?_, ?_, ?_⟩
    · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
      obtain ⟨t, a, hl'⟩ := hy.exists_member_side hY hZ φ hφ hmem hl
      obtain ⟨b, hb, -⟩ := hside (hh c hc) (hl' _ (hsingle hcl))
      obtain ⟨m, hm, hbm, -⟩ := (listFace_iff_exists hY hy.label).2
        ⟨t, ⟨b, hb⟩, ⟨b, hb⟩, b, hb⟩
      exact List.mem_flatten.2 ⟨m, hm, hbm⟩
    · rw [← hv]
      refine (List.isChain_reverse.2 ?_)
      exact ht.chain.imp fun u w e =>
        (show F w w u from isFaceRel_listFace.dup e.2)
    · rw [← hv]
      simpa using ht.head

end IsTargetCut

end LowDimensionalTopology.Tower
