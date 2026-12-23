/-
Null walks on the surface of a target have bounded fillings.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SurfaceLoops
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCollapse
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# Fillings on the surface of a target

Two walks in the surface of a cut whose sides on the right are homotopic in the target make a
closed walk of crossed edges that is null in the target.  As discs retreat into the surface it is
null in the complex of crossed edges, which collapses, so it is null within boundedly many moves
there and its sides on the left are within boundedly many moves off the surface.

## Main results

* `LowDimensionalTopology.Tower.exists_targetFilling`: **null walks have bounded fillings**.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Conjugacy (faceSet faceSet_subset mem_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Moves through faces that other faces replace. -/
theorem exists_movesWithin_of_replaced {α : Type*} {F G : α → α → α → Prop}
    (hF : ∀ a b c, F a b c → ∃ m, MovesWithin G m [a, b, c] [a, c]) {n : ℕ} {w w' : List α}
    (h : MovesWithin F n w w') : ∃ m, MovesWithin G m w w' := by
  have hmove : ∀ {u u' : List α}, PathMove F u u' → ∃ m, MovesWithin G m u u' := by
    intro u u' hm
    cases hm with
    | face u v a b c hf =>
      obtain ⟨m, hm⟩ := hF a b c hf
      exact ⟨m, by simpa using hm.congr u v⟩
    | repeated u v a => exact ⟨1, .of_move (.repeated u v a)⟩
  induction h with
  | refl => exact ⟨0, .refl _ _⟩
  | head hs _ ih =>
    obtain ⟨m, hm⟩ := ih
    rcases hs with hs | hs
    · obtain ⟨k, hk⟩ := hmove hs
      exact ⟨k + m, hk.trans hm⟩
    · obtain ⟨k, hk⟩ := hmove hs
      exact ⟨k + m, hk.symm.trans hm⟩

/-- A triangle through a cone point is a move. -/
theorem exists_movesWithin_of_cone {α : Type*} {G : α → α → α → Prop} {a b c o : α}
    (hab : G a o b) (hbc : G b o c) (hbo : G o b o) (hac : G a o c) :
    ∃ m, MovesWithin G m [a, b, c] [a, c] := by
  have h1 : MovesWithin G 1 [a, b, c] [a, o, b, c] :=
    (MovesWithin.of_move (by simpa using PathMove.face [] [c] a o b hab)).symm
  have h2 : MovesWithin G 1 [a, o, b, c] [a, o, b, o, c] :=
    (MovesWithin.of_move (by simpa using PathMove.face [a, o] [] b o c hbc)).symm
  have h3 : MovesWithin G 1 [a, o, b, o, c] [a, o, o, c] :=
    MovesWithin.of_move (by simpa using PathMove.face [a] [c] o b o hbo)
  have h4 : MovesWithin G 1 [a, o, o, c] [a, o, c] :=
    MovesWithin.of_move (by simpa using PathMove.repeated (F := G) [a] [c] o)
  have h5 : MovesWithin G 1 [a, o, c] [a, c] :=
    MovesWithin.of_move (by simpa using PathMove.face [] [] a o c hac)
  exact ⟨_, h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩

/-- The bound of the fillings is below three exponentials. -/
theorem targetFilling_arith (s n : ℕ) :
    4 * ((n + 2) * 2 ^ (4 * s)) + 2 + (3 * n + 4) ≤ iteratedExp 3 (s + n + 10) := by
  set x := s + n + 10 with hx
  have h1 : n + 2 ≤ 2 ^ x := le_trans (by omega : n + 2 ≤ x) Nat.lt_two_pow_self.le
  have h2 : 2 ^ (4 * s) ≤ 2 ^ (4 * x) := Nat.pow_le_pow_right two_pos (by omega)
  have h3 : 4 * ((n + 2) * 2 ^ (4 * s)) ≤ 2 ^ (5 * x + 2) := by
    calc 4 * ((n + 2) * 2 ^ (4 * s)) ≤ 4 * (2 ^ x * 2 ^ (4 * x)) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1 h2)
      _ = 2 ^ (5 * x + 2) := by
          rw [show 5 * x + 2 = x + 4 * x + 2 by omega, pow_add, pow_add]
          ring
  have h4 : 3 * n + 6 ≤ 2 ^ (5 * x + 2) :=
    le_trans (by omega : 3 * n + 6 ≤ 5 * x + 2) Nat.lt_two_pow_self.le
  have h5 : 5 * x + 3 ≤ 2 ^ (2 ^ x) := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (show x + 3 ≤ 2 ^ x from ?_))
    · have := (Nat.lt_two_pow_self (n := x)).le
      rw [pow_add]
      omega
    · have := Nat.lt_two_pow_self (n := x - 2)
      rw [show x = x - 2 + 2 by omega, pow_add]
      omega
  rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h5)
  rw [show 5 * x + 3 = 5 * x + 2 + 1 by omega, pow_succ]
  omega

/-- The numbers of the labels of a member. -/
theorem exists_member_of_tetrahedron {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (t : Fin (tetraList d).length) :
    ∃ l ∈ d.2, ∀ v : Fin (d.1 + 1), (v : ℕ) ∈ l ↔ v ∈ range (V t) := by
  obtain ⟨l, hl, he⟩ := (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩
  exact ⟨l, hl, fun v => by simpa [eq_comm] using (Finset.ext_iff.1 he v).symm⟩

open Classical in
/-- A point of the surface as weights on the directed crossed edges: four times the product of
the weights of the ends. -/
def surfaceSpread {d : ℕ × List (List ℕ)} (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
    (y : Fin (tetraList d).length × Fin 10 → ℕ) (pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop)
    (z : Fin (d.1 + 1) → ℝ) (i : Fin ((d.1 + 1) * (d.1 + 1) + 1)) : ℝ :=
  if (IsCrossed V y (crossingPair i).1 (crossingPair i).2 ∧
      pos (crossingPair i).1 (crossingPair i).2) ∧ crossingCode (crossingPair i) = i then
    4 * (z (crossingPair i).1 * z (crossingPair i).2) else 0

namespace IsTargetCut

variable {s j : ℕ} {d : ℕ × List (List ℕ)}
  {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop}
  (hy : IsTargetCut s j d V y) (hd : IsTetrahedronList d)
  (hanti : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hslide : ∀ p q, IsSlide (listFace d) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))
include hy hd hanti hslide

/-- The starts of the vertices in one tetrahedron are on one side, and the ends on the other. -/
theorem not_isCrossed_of_member {t : Fin (tetraList d).length}
    {x z : Fin ((d.1 + 1) * (d.1 + 1) + 1)} (hx : x ∈ tetraPairs V y pos t)
    (hz : z ∈ tetraPairs V y pos t) :
    ¬ IsCrossed V y (crossingPair x).1 (crossingPair z).1 ∧
      ¬ IsCrossed V y (crossingPair x).2 (crossingPair z).2 := by
  obtain ⟨k, A, hk, -, -, hA, φ, hφ, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide ⟨x, hx⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (e ▸ hx)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (e ▸ hz)
  simp only [Finset.mem_product, Finset.mem_compl] at hp hq
  simp only [hφ, crossingPair_code, hy.isCrossed_disc_iff hk]
  rcases hA with rfl | rfl
  · exact ⟨by tauto, by tauto⟩
  · simp only [Finset.mem_compl] at hp hq
    exact ⟨by tauto, by tauto⟩

/-- A point of a disc spread over the vertices of its member. -/
theorem spread_mem_member {t : Fin (tetraList d).length} {k : Fin 7}
    (hk : y (t, k.castLE (by norm_num)) ≠ 0) {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4))
    (hhalf : ∑ b ∈ separatedCorners k, w b = 1 / 2) :
    surfaceSpread V y pos (placeMap V t w) ∈
      faceSet (surfaceList V y pos).1 ((tetraPairs V y pos t).toList.map Fin.val) := by
  have hinj := hy.numbers.label_injective
  have hother : ∑ b ∈ (separatedCorners k)ᶜ, w b = 1 / 2 := by
    have := (Finset.sum_add_sum_compl (separatedCorners k) w).trans hw.2
    linarith
  -- the member is not empty
  have hne : (tetraPairs V y pos t).Nonempty := by
    obtain ⟨a, ha⟩ := (by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty) k
    obtain ⟨b, hb⟩ := (by decide : ∀ k : Fin 7, (separatedCorners k)ᶜ.Nonempty) k
    rw [Finset.mem_compl] at hb
    have hX : IsCrossed V y (V t a) (V t b) := (hy.isCrossed_disc_iff hk).2 (by tauto)
    by_cases hpos : pos (V t a) (V t b)
    · exact ⟨crossingCode (V t a, V t b), mem_tetraPairs.2 (by simp [hX, hpos])⟩
    · exact ⟨crossingCode (V t b, V t a), mem_tetraPairs.2
        (by simp [(hy.isMarking hd).symm hX, (hanti _ _ hX).2 hpos])⟩
  obtain ⟨k', A, hk', -, -, hA, φ, hφ, e⟩ := hy.exists_tetraPairs_eq hd hanti hslide hne
  obtain rfl := hy.eq_of_ne_zero hk hk'
  set g := surfaceSpread V y pos (placeMap V t w) with hg
  have hout : ∀ i, i ∉ tetraPairs V y pos t → g i = 0 := by
    intro i hi
    simp only [hg, surfaceSpread]
    split_ifs with h
    · by_contra h0
      refine hi (mem_tetraPairs.2 ⟨h.1, h.2, ?_, ?_⟩) <;>
        by_contra hr <;>
        exact h0 (by simp [placeMap_apply_of_notMem _ _ fun b e => hr ⟨b, e⟩])
    · rfl
  have h0 : ∀ v, 0 ≤ placeMap V t w v := fun v => by
    by_cases hv : ∃ b, V t b = v
    · obtain ⟨b, rfl⟩ := hv
      rw [placeMap_apply_label hinj]
      exact hw.1 b
    · push Not at hv
      rw [placeMap_apply_of_notMem _ _ hv]
  refine mem_faceSet.2 ⟨⟨fun i => ?_, ?_⟩, fun i hi => hout i fun h => hi
    (List.mem_map.2 ⟨i, Finset.mem_toList.2 h, rfl⟩)⟩
  · simp only [hg, surfaceSpread]
    split_ifs
    exacts [mul_nonneg (by norm_num) (mul_nonneg (h0 _) (h0 _)), le_rfl]
  · show ∑ i, g i = 1
    rw [← Finset.sum_subset (Finset.subset_univ (tetraPairs V y pos t)) fun i _ hi => hout i hi, e,
      Finset.sum_map, Finset.sum_product]
    have hval : ∀ a ∈ A, ∀ b ∈ Aᶜ, g (φ (a, b)) = 4 * (w a * w b) := fun a ha b hb => by
      obtain ⟨h1, h2, -⟩ := mem_tetraPairs.1
        (e ▸ Finset.mem_map_of_mem φ (Finset.mem_product.2 ⟨ha, hb⟩) :
          φ (a, b) ∈ tetraPairs V y pos t)
      simp only [hg, surfaceSpread, if_pos (And.intro h1 h2)]
      simp [hφ, placeMap_apply_label hinj]
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hval a ha)]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rcases hA with rfl | rfl
    · rw [hhalf, hother]; norm_num
    · rw [compl_compl, hhalf, hother]; norm_num

/-- Loops of crossed edges that are null beside the surface are null by moves. -/
theorem exists_movesWithin_surface (hy' : Canon.Chartwise.DiscsRetreat (tetrahedraSpace d)
      (placedBand V y {0}))
    {g : Fin ((d.1 + 1) * (d.1 + 1) + 1) → Fin (d.1 + 1)}
    (hg : ∀ t x, x ∈ tetraPairs V y pos t → g x ∈ range (V t))
    {w : List (Fin ((d.1 + 1) * (d.1 + 1) + 1))} {a : Fin ((d.1 + 1) * (d.1 + 1) + 1)}
    (h₀ : w.head? = some a) (h₁ : w.getLast? = some a)
    (hw : w.IsChain fun x z => listFace (surfaceList V y pos) x x z)
    (ha : listFace (surfaceList V y pos) a a a)
    (hnull : ∃ n, MovesWithin (listFace d) n (w.map g) [g a]) :
    ∃ n, MovesWithin (listFace (surfaceList V y pos)) n w [a] := by
  classical
  have hinj := hy.numbers.label_injective
  let mid : Fin ((d.1 + 1) * (d.1 + 1) + 1) → Fin (d.1 + 1) → ℝ := fun i =>
    (1 / 2 : ℝ) • Pi.single (crossingPair i).1 1 + (1 / 2 : ℝ) • Pi.single (crossingPair i).2 1
  have hmemb : ∀ m ∈ (surfaceList V y pos).2,
      ∃ t, m = (tetraPairs V y pos t).toList.map Fin.val := fun m hm => by
    simp only [surfaceList, List.mem_map, List.mem_finRange, true_and] at hm
    exact hm.imp fun t h => h.symm
  have hmember : ∀ t,
      (tetraPairs V y pos t).toList.map Fin.val ∈ (surfaceList V y pos).2 := fun t => by
    simp only [surfaceList, List.mem_map, List.mem_finRange, true_and]
    exact ⟨t, rfl⟩
  have hplaced : ∀ {t} {w : Fin 4 → ℝ}, w ∈ stdSimplex ℝ (Fin 4) → ∀ {l : List ℕ},
      (∀ v : Fin (d.1 + 1), (v : ℕ) ∈ l ↔ v ∈ range (V t)) →
        placeMap V t w ∈ faceSet d.1 l := fun {t w} hw {l} hl =>
    mem_faceSet.2 ⟨placeMap_mem_stdSimplex t hw, fun v hv =>
      placeMap_apply_of_notMem _ _ fun b e => hv ((hl v).2 ⟨b, e⟩)⟩
  refine exists_movesWithin_of_discsRetreat (c := surfaceList V y pos) (f := g) hy'
    (Ψ := fun u : Fin ((d.1 + 1) * (d.1 + 1) + 1) → ℝ => ∑ i, u i • mid i)
    (G := surfaceSpread V y pos)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
    (fun m hm u hu => ?_) ?_ (continuous_pi fun i => ?_) ?_ (fun x z h => ?_) h₀ h₁ hw ha hnull
  · -- a member lies over a disc
    obtain ⟨t, rfl⟩ := hmemb m hm
    change Fin ((d.1 + 1) * (d.1 + 1) + 1) → ℝ at u
    have hu0 : ∀ i, i ∉ tetraPairs V y pos t → u i = 0 := fun i hi =>
      (mem_faceSet.1 hu).2 i fun h => hi (by simpa [Fin.val_inj] using h)
    obtain ⟨i₀, hi₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := tetraPairs V y pos t) (f := u) (by
        rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hu0 i hi]
        exact ((mem_faceSet.1 hu).1.2).trans_ne one_ne_zero)
    obtain ⟨k, A, hk, -, -, hA, φ, hφ, e⟩ :=
      hy.exists_tetraPairs_eq hd hanti hslide ⟨i₀, hi₀⟩
    have hconv : Convex ℝ (placeMap V t ''
        (stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners k, w b = 1 / 2})) := by
      refine Convex.linear_image ((convex_stdSimplex ℝ _).inter ?_) _
      intro p (hp : ∑ b ∈ _, p b = 1 / 2) q (hq : ∑ b ∈ _, q b = 1 / 2) a b _ _ hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
      rw [← add_mul, hab, one_mul]
    have hmid : ∀ i ∈ tetraPairs V y pos t, mid i ∈ placeMap V t ''
        (stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners k, w b = 1 / 2}) := by
      intro i hi
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_map.1 (e ▸ hi)
      simp only [Finset.mem_product, Finset.mem_compl] at hp
      refine ⟨(1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1,
        ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
          (by norm_num) (by norm_num) (by norm_num), ?_⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single']
        rcases hA with rfl | rfl
        · simp [hp.1, hp.2]
        · simp only [Finset.mem_compl, not_not] at hp
          simp [hp.1, hp.2]
      · have hsingle : ∀ c, placeMap V t (Pi.single c 1) = Pi.single (V t c) 1 := fun c => by
          rw [placeMap, LinearMap.sum_apply,
            Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
          simp
        simp only [mid, hφ, crossingPair_code, map_add, map_smul, hsingle]
    have hΨ : ∑ i, u i • mid i ∈ placeMap V t ''
        (stdSimplex ℝ (Fin 4) ∩ {w | ∑ b ∈ separatedCorners k, w b = 1 / 2}) := by
      rw [← Finset.sum_subset (Finset.subset_univ (tetraPairs V y pos t)) fun i _ hi => by
        rw [hu0 i hi, zero_smul]]
      refine hconv.sum_mem (fun i _ => (mem_faceSet.1 hu).1.1 i) ?_ hmid
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hu0 i hi]
      exact (mem_faceSet.1 hu).1.2
    obtain ⟨w', ⟨hw', hhalf⟩, hwe⟩ := hΨ
    simp only [← hwe]
    obtain ⟨l, hl, hlv⟩ := exists_member_of_tetrahedron hd hy.label t
    refine ⟨hy.mem_placedBand_zero.2 ⟨t, k, hk, w', hw', hhalf, rfl⟩,
      hy.spread_mem_member hd hanti hslide hk hw' hhalf, l, hl, hplaced hw' hlv, fun i hi => ?_⟩
    exact (hlv _).2 (hg t i (by_contra fun h => hi (hu0 i h)))
  · intro z hz
    obtain ⟨t, k, hk, w', hw', -, rfl⟩ := hy.mem_placedBand_zero.1 hz
    obtain ⟨l, hl, hlv⟩ := exists_member_of_tetrahedron hd hy.label t
    exact faceSet_subset (c := d) hl (List.Subset.refl l) (hplaced hw' hlv)
  · simp only [surfaceSpread]
    split_ifs
    exacts [continuous_const.mul ((continuous_apply _).mul (continuous_apply _)), continuous_const]
  · intro z hz
    obtain ⟨t, k, hk, w', hw', hhalf, rfl⟩ := hy.mem_placedBand_zero.1 hz
    exact faceSet_subset (c := surfaceList V y pos) (hmember t) (List.Subset.refl _)
      (hy.spread_mem_member hd hanti hslide hk hw' hhalf)
  · obtain ⟨t, hxt, -, hzt⟩ := listFace_surfaceList_iff.1 h
    exact (listFace_iff_exists hd hy.label).2 ⟨t, hg t x hxt, hg t x hxt, hg t z hzt⟩

omit hanti in
/-- A walk in the surface on the positive side is a walk of crossed edges. -/
theorem exists_codeWalk {p q : Fin (d.1 + 1) × Fin (d.1 + 1)} {k : ℕ}
    {L R : List (Fin (d.1 + 1))} (h : SlideWalk (listFace d) (IsCrossed V y) p q k L R)
    (hp : pos p.1 p.2) :
    ∃ l : List (Fin ((d.1 + 1) * (d.1 + 1) + 1)), l.head? = some (crossingCode p) ∧
      l.getLast? = some (crossingCode q) ∧ l.length = k + 1 ∧
      l.IsChain (fun x z => listFace (surfaceList V y pos) x x z) ∧
      (∀ x ∈ l, listFace (surfaceList V y pos) x x x) ∧
      l.map (fun x => (crossingPair x).1) = L ∧ l.map (fun x => (crossingPair x).2) = R := by
  induction h with
  | single a b hX =>
    obtain ⟨t, i, i', rfl, rfl, -⟩ := id hX
    have hmem : crossingCode (V t i, V t i') ∈ tetraPairs V y pos t := mem_tetraPairs.2
      (by simp [hX, show pos (V t i) (V t i') from hp])
    refine ⟨[crossingCode (V t i, V t i')], rfl, rfl, rfl, List.isChain_singleton _,
      fun x hx => ?_, by simp, by simp⟩
    rw [List.mem_singleton.1 hx]
    exact listFace_surfaceList_iff.2 ⟨t, hmem, hmem, hmem⟩
  | @cons a b p q k L R hs h' ih =>
    have hp' : pos p.1 p.2 := (hslide (a, b) p hs).1 hp
    obtain ⟨l, h1, h2, h3, h4, h5, h6, h7⟩ := ih hp'
    obtain ⟨t, hat, hbt, hpt⟩ : ∃ t, a ∈ range (V t) ∧ b ∈ range (V t) ∧
        p.1 ∈ range (V t) ∧ p.2 ∈ range (V t) := by
      obtain ⟨-, -, ⟨e, hF⟩ | ⟨e, hF⟩⟩ := hs
      · obtain ⟨t, h1, h2, h3⟩ := (listFace_iff_exists hd hy.label).1 hF
        exact ⟨t, h1, h2, e ▸ h1, h3⟩
      · obtain ⟨t, h1, h2, h3⟩ := (listFace_iff_exists hd hy.label).1 hF
        exact ⟨t, h1, h3, h2, e ▸ h3⟩
    have hnew : crossingCode (a, b) ∈ tetraPairs V y pos t := mem_tetraPairs.2
      (by simp [show IsCrossed V y a b from hs.1, show pos a b from hp, hat, hbt])
    have hold : crossingCode p ∈ tetraPairs V y pos t := mem_tetraPairs.2
      (by simp [show IsCrossed V y p.1 p.2 from hs.2.1, hp', hpt.1, hpt.2])
    obtain ⟨l₀, rfl⟩ := exists_eq_cons h1
    refine ⟨crossingCode (a, b) :: crossingCode p :: l₀, rfl,
      by rw [List.getLast?_cons_cons]; exact h2, by simp at h3 ⊢; omega,
      List.isChain_cons_cons.2 ⟨listFace_surfaceList_iff.2 ⟨t, hnew, hnew, hold⟩, h4⟩,
      fun x hx => ?_, by rw [List.map_cons, h6]; simp, by rw [List.map_cons, h7]; simp⟩
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [listFace_surfaceList_iff.2 ⟨t, hnew, hnew, hnew⟩, h5 x hx]

/-- The filling for a choice of the side to be filled. -/
theorem movesWithin_filling (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hlen : (tetraList d).length ≤ s)
    {f g : Fin ((d.1 + 1) * (d.1 + 1) + 1) → Fin (d.1 + 1)}
    (hf : ∀ t x, x ∈ tetraPairs V y pos t → f x ∈ range (V t))
    (hfoff : ∀ t x z, x ∈ tetraPairs V y pos t → z ∈ tetraPairs V y pos t →
      ¬ IsCrossed V y (f x) (f z))
    (hg : ∀ t x, x ∈ tetraPairs V y pos t → g x ∈ range (V t))
    {l l' : List (Fin ((d.1 + 1) * (d.1 + 1) + 1))} {a b : Fin ((d.1 + 1) * (d.1 + 1) + 1)}
    {k k' : ℕ} (hla : l.head? = some a) (hlb : l.getLast? = some b) (hl : l.length = k + 1)
    (hlc : l.IsChain fun x z => listFace (surfaceList V y pos) x x z)
    (hlr : ∀ x ∈ l, listFace (surfaceList V y pos) x x x)
    (hla' : l'.head? = some a) (hlb' : l'.getLast? = some b) (hl' : l'.length = k' + 1)
    (hlc' : l'.IsChain fun x z => listFace (surfaceList V y pos) x x z)
    (hnull : ∃ i, MovesWithin (listFace d) i (l.map g) (l'.map g))
    (hback : MovesWithin (offFaces (listFace d) (IsCrossed V y)) (3 * k' + 1)
      ((l'.map f).reverse ++ l'.map f) [f b]) :
    MovesWithin (offFaces (listFace d) (IsCrossed V y))
      (4 * ((k + k' + 2) * 2 ^ (4 * s)) + 2 + (3 * (k + k') + 4)) (l.map f) (l'.map f) := by
  classical
  set c := surfaceList V y pos
  have hc := isFaceRel_listFace (c := c)
  obtain ⟨u, rfl⟩ := exists_eq_concat hlb
  obtain ⟨u', rfl⟩ := exists_eq_cons hla'
  have hb : listFace c b b b := hlr b (by simp)
  have ha : listFace c a a a := hlr a (List.mem_of_mem_head? (by rw [hla]; rfl))
  -- the closed walk
  set W := (u ++ [b]) ++ (a :: u').reverse with hW
  have hW₀ : W.head? = some a := by rw [hW, List.head?_append, hla]; rfl
  have hW₁ : W.getLast? = some a := by
    rw [hW, List.getLast?_append, List.getLast?_reverse]
    simp [hla']
  have hWc : W.IsChain fun x z => listFace c x x z := by
    refine List.isChain_append.2 ⟨hlc, List.isChain_reverse.2 (hlc'.imp fun x z h =>
      hc.dup (hc.swap (hc.rot h))), fun x hx z hz => ?_⟩
    obtain rfl : x = b := Option.some.inj (hx.symm.trans hlb)
    obtain rfl : z = x := Option.some.inj (hz.symm.trans (List.head?_reverse.trans hlb'))
    exact hb
  have hWnull : ∃ n, MovesWithin (listFace d) n (W.map g) [g a] := by
    obtain ⟨i, hi⟩ := hnull
    have hchain : ((a :: u').map g).IsChain fun x z => listFace d x x z := by
      rw [List.isChain_map]
      refine hlc'.imp fun x z h => ?_
      obtain ⟨t, hxt, -, hzt⟩ := listFace_surfaceList_iff.1 h
      exact (listFace_iff_exists hd hy.label).2 ⟨t, hg t x hxt, hg t x hxt, hg t z hzt⟩
    have hn := (isTrack_of_isChain (a := g a) (b := g b) (by simp)
      (by rw [List.getLast?_map, hlb']; rfl) hchain).moves_append_reverse
    have h1 := hi.congr [] ((a :: u').map g).reverse
    simp only [List.nil_append] at h1
    exact ⟨_, (by simpa [hW] using h1 : MovesWithin (listFace d) i (W.map g)
      ((a :: u').map g ++ ((a :: u').map g).reverse)).trans hn⟩
  obtain ⟨n, hn⟩ := hy.exists_movesWithin_surface hd hanti hslide hy.discsRetreat hg hW₀ hW₁ hWc
    ha hWnull
  -- in the triangles
  have hcone : ∀ x z v, listFace c x z v →
      ∃ m, MovesWithin (triangleFill (surfaceTriangles V y pos)) m [x, z, v] [x, v] := by
    intro x z v h
    obtain ⟨t, hx, hz, hv⟩ := listFace_surfaceList_iff.1 h
    set o := (tetraPairs V y pos t).min' ⟨x, hx⟩
    have htri : ∀ {p q}, p ∈ tetraPairs V y pos t → q ∈ tetraPairs V y pos t →
        triangleFill (surfaceTriangles V y pos) p o q := fun {p q} hp hq => by
      obtain ⟨τ, hτ, h1, h2, h3⟩ := hy.exists_coneTriangle hd hanti hslide hp hq
      exact ⟨τ, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, hτ⟩, h1, h3, h2⟩
    exact exists_movesWithin_of_cone (htri hx hz) (htri hz hv)
      ((isFaceRel_triangleFill _).rot (htri (Finset.min'_mem _ _) hz)) (htri hx hv)
  have htriangle : ∀ {x z}, listFace c x x z →
      triangleFill (surfaceTriangles V y pos) x x z := fun {x z} h => by
    obtain ⟨t, hx, -, hz⟩ := listFace_surfaceList_iff.1 h
    obtain ⟨τ, hτ, h1, h2, -⟩ := hy.exists_coneTriangle hd hanti hslide hx hz
    exact ⟨τ, Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, hτ⟩, h1, h1, h2⟩
  obtain ⟨rank, free, hcol⟩ := hy.exists_surfaceCollapse hd hman hanti hslide
  have hbound := hcol.movesWithin hW₀ hW₁ (hWc.imp fun x z h => htriangle h) (htriangle ha)
    (exists_movesWithin_of_replaced hcone hn)
  -- beside the surface
  have hface : ∀ x z v, triangleFill (surfaceTriangles V y pos) x z v →
      offFaces (listFace d) (IsCrossed V y) (f x) (f z) (f v) := by
    rintro x z v ⟨τ, hτ, hx, hz, hv⟩
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hτ
    have hin := (mem_coneTriangles.1 ht).1
    exact ⟨(listFace_iff_exists hd hy.label).2 ⟨t, hf t x (hin hx), hf t z (hin hz),
      hf t v (hin hv)⟩, hfoff t x z (hin hx) (hin hz), hfoff t z v (hin hz) (hin hv)⟩
  have hleft := hbound.map (g := f) hface
  have hKle : (surfaceTriangles V y pos).card ≤ 4 * s := by
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun t _ => ?_).trans ?_
    · rcases (tetraPairs V y pos t).eq_empty_or_nonempty with h | h
      · simp [coneTriangles, h]
      · refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_powersetCard]
        exact (Nat.choose_le_choose 3 (hy.card_tetraPairs hd hanti hslide h).2).trans (by decide)
    · rw [Finset.card_univ, Fintype.card_fin]
      omega
  have hWlen : W.length = k + k' + 2 := by
    simp only [hW, List.length_append, List.length_reverse, hl, hl']
    omega
  have hA := hleft.mono (n := 4 * ((k + k' + 2) * 2 ^ (4 * s)) + 2) (by
    rw [hWlen]
    have := Nat.mul_le_mul_left (k + k' + 2) (Nat.pow_le_pow_right two_pos hKle)
    omega)
  have h1 : MovesWithin (offFaces (listFace d) (IsCrossed V y)) 1
      ((u ++ [b]).map f ++ [f b]) ((u ++ [b]).map f) := by
    simpa using MovesWithin.of_move (.repeated (F := offFaces (listFace d) (IsCrossed V y))
      (u.map f) [] (f b))
  have h2 : MovesWithin (offFaces (listFace d) (IsCrossed V y)) (3 * k' + 1)
      (W.map f ++ (a :: u').map f) ((u ++ [b]).map f ++ [f b]) := by
    simpa [hW] using hback.congr ((u ++ [b]).map f) []
  have h3 : MovesWithin (offFaces (listFace d) (IsCrossed V y))
      (4 * ((k + k' + 2) * 2 ^ (4 * s)) + 2)
      (W.map f ++ (a :: u').map f) ([f a] ++ (a :: u').map f) := by
    simpa using hA.congr [] ((a :: u').map f)
  have h4 : MovesWithin (offFaces (listFace d) (IsCrossed V y)) 1
      ([f a] ++ (a :: u').map f) ((a :: u').map f) := by
    simpa using MovesWithin.of_move (.repeated (F := offFaces (listFace d) (IsCrossed V y))
      [] (u'.map f) (f a))
  exact (h1.symm.trans (h2.symm.trans (h3.trans h4))).mono (by omega)

end IsTargetCut

/-- **Null walks on the surface of a target have bounded fillings.** -/
theorem exists_targetFilling {s j : ℕ} {dY : ℕ × List (List ℕ)}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ}
    (hY : IsTetrahedronList dY) (hlen : (tetraList dY).length ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hy : IsTargetCut s j dY V y) :
    IsMarking (listFace dY) (IsCrossed V y) ∧
    (∃ pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop,
      (∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b)) ∧
      ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2)) ∧
    ∃ Φ : ℕ → ℕ, Monotone Φ ∧ (∀ n, Φ n ≤ iteratedExp 3 (s + n + 10)) ∧
      ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ} {L R L' R' : List (Fin (dY.1 + 1))},
        SlideWalk (listFace dY) (IsCrossed V y) p q k L R →
        SlideWalk (listFace dY) (IsCrossed V y) p q k' L' R' →
        (∃ i, MovesWithin (listFace dY) i R R') →
        MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) L L' := by
  have hM := hy.isMarking hY
  obtain ⟨pos, hanti, hslide⟩ := hy.exists_side hY
  refine ⟨hM, ⟨pos, hanti, hslide⟩, fun n => 4 * ((n + 2) * 2 ^ (4 * s)) + 2 + (3 * n + 4),
    fun m n hmn => ?_, targetFilling_arith s, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ (4 * s)) (show m + 2 ≤ n + 2 by omega)
    simp only
    omega
  intro p q k k' L R L' R' h h' hnull
  have hoff := fun (t : Fin (tetraList dY).length) x z
    (hx : x ∈ tetraPairs V y pos t) (hz : z ∈ tetraPairs V y pos t) =>
      hy.not_isCrossed_of_member hY hanti hslide hx hz
  by_cases hp : pos p.1 p.2
  · obtain ⟨l, h1, h2, h3, h4, h5, rfl, rfl⟩ := hy.exists_codeWalk hY hslide h hp
    obtain ⟨l', h1', h2', h3', h4', -, rfl, rfl⟩ := hy.exists_codeWalk hY hslide h' hp
    exact hy.movesWithin_filling hY hanti hslide hman hlen
      (f := fun x => (crossingPair x).1) (g := fun x => (crossingPair x).2)
      (fun t x hx => (mem_tetraPairs.1 hx).2.2.1) (fun t x z hx hz => (hoff t x z hx hz).1)
      (fun t x hx => (mem_tetraPairs.1 hx).2.2.2) h1 h2 h3 h4 h5 h1' h2' h3' h4' hnull
      (by simpa using h'.moves_back hM)
  · have hp' : pos p.swap.1 p.swap.2 := (hanti _ _ h.cross.1).2 hp
    obtain ⟨l, h1, h2, h3, h4, h5, rfl, rfl⟩ :=
      hy.exists_codeWalk hY hslide (h.swap hM) hp'
    obtain ⟨l', h1', h2', h3', h4', -, rfl, rfl⟩ :=
      hy.exists_codeWalk hY hslide (h'.swap hM) hp'
    exact hy.movesWithin_filling hY hanti hslide hman hlen
      (f := fun x => (crossingPair x).2) (g := fun x => (crossingPair x).1)
      (fun t x hx => (mem_tetraPairs.1 hx).2.2.2) (fun t x z hx hz => (hoff t x z hx hz).2)
      (fun t x hx => (mem_tetraPairs.1 hx).2.2.1) h1 h2 h3 h4 h5 h1' h2' h3' h4' hnull
      (by simpa using h'.moves_back hM)

end LowDimensionalTopology.Tower
