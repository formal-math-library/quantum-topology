/-
The regions of a bundle piece in the balls are products with the squares on their spheres upright.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Faces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Regions
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BallBand
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.BlocksOfPieces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.RegionSquares

/-!
# The charts of the regions

A region of an interval bundle piece in a ball meets two faces at most, each in a connected set.
The rest of its sphere falls into squares between them that meet in whole vertical sides alone.
Turned to begin in the same face they form a band, so the region is a product of a disc with the
interval over whose rim they stand upright.

## Main results

* `SkeinStructure.Guts.exists_ballChart_of_turned_squares`: the squares may be given either way up.
* `SkeinStructure.Guts.Walls.exists_region_charts`
-/

open Set Topology Metric BallCut
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X}

/-- **A ball whose sphere is two parts of the pattern and squares between them, either way up, is
a product**: each square lies over an arc of the rim, and each line of the rim is one of a square. -/
theorem exists_ballChart_of_turned_squares {K T : Set X} (hK : IsBallPair (ℂ × ℝ) K T)
    (hKP : K ∩ P ⊆ T) (F : Bool → Set X) (hF : ∀ b, IsClosed (F b))
    (hFc : ∀ b, IsPreconnected (F b)) (hFd : Disjoint (F false) (F true))
    (hFP : F false ∪ F true = K ∩ P) {ι : Type*} [Finite ι] [Nonempty ι] (R : ι → C(I × I, X))
    (hRi : ∀ i, Function.Injective (R i)) (hR : ∀ i p, R i p ∈ K ∩ T)
    (hRP : ∀ i p, R i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hends : ∀ i, ∃ f : Bool, ∀ a,
      R i (a, turnHeight f 0) ∈ F false ∧ R i (a, turnHeight f 1) ∈ F true)
    (hcover : (K ∩ T) \ P ⊆ ⋃ i, range (R i))
    (hmeet : ∀ i j p p', R i p = R j p' → (i = j ∧ p = p') ∨
      ((p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) ∧ ∃ L : I → X, Function.Injective L ∧
        ((∀ u, R i (p.1, u) = L u) ∨ ∀ u, R i (p.1, u) = L (unitInterval.symm u)) ∧
        ((∀ u, R j (p'.1, u) = L u) ∨ ∀ u, R j (p'.1, u) = L (unitInterval.symm u)))) :
    ∃ g : C(closedBall (0 : ℂ) 1 × I, X), IsEmbedding g ∧ range g = K ∧
      (∀ p, g p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ p, g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        ∃ i a, ∃ f : Bool, ∀ u, g (z, u) = R i (a, turnHeight f u)) ∧
      ∀ i, ∃ θ θ', ∃ f : Bool, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
        ∀ a u, g (rimArc θ θ' a, u) = R i (a, turnHeight f u) := by
  choose f hf using hends
  have hturn : ∀ b, Function.Injective (turnHeight b) := fun b =>
    Function.LeftInverse.injective (turnHeight_turnHeight b)
  let S : ι → C(I × I, X) := fun i => (R i).comp ⟨fun p => (p.1, turnHeight (f i) p.2),
    continuous_fst.prodMk ((continuous_turnHeight _).comp continuous_snd)⟩
  have hcoverS : (K ∩ T) \ P ⊆ ⋃ i, range (S i) := fun v hv => by
    obtain ⟨i, ⟨a, u⟩, rfl⟩ := mem_iUnion.1 (hcover hv)
    exact mem_iUnion.2 ⟨i, (a, turnHeight (f i) u), by simp [S]⟩
  have halong : ∀ (b : Bool) (i : ι) (a : I) (L : I → X),
      ((∀ u, R i (a, u) = L u) ∨ ∀ u, R i (a, u) = L (unitInterval.symm u)) →
      (∀ u, R i (a, turnHeight b u) = L u) ∨
        ∀ u, R i (a, turnHeight b u) = L (unitInterval.symm u) := by
    rintro (_ | _) i a L h
    · exact h
    · rcases h with h | h
      · exact Or.inr fun u => h _
      · exact Or.inl fun u => (h _).trans (congrArg L (unitInterval.symm_symm u))
  obtain ⟨g, hgi, hgr, hgT, hgP, -, hgR⟩ := exists_ballChart_of_squares hK hKP F hF hFc hFP S
    (fun i p q h => Prod.ext (congrArg Prod.fst (hRi i h) :)
      (hturn _ (congrArg Prod.snd (hRi i h) :)))
    (fun i p => hR i _) (fun i p => (hRP i _).trans turnHeight_end_iff)
    (fun i a => (hf i a).1) (fun i a => (hf i a).2) hcoverS
    fun i j p p' he => by
      rcases hmeet i j _ _ he with ⟨rfl, h⟩ | ⟨hp, hp', L, -, hi, hj⟩
      · exact Or.inl ⟨rfl, Prod.ext (congrArg Prod.fst h :) (hturn _ (congrArg Prod.snd h :))⟩
      have hsame := eq_of_along (f := fun u => S i (p.1, u)) (g := fun u => S j (p'.1, u)) hFd
        (halong (f i) i p.1 L hi) (halong (f j) j p'.1 L hj) (hf i p.1).1 (hf j p'.1).2
      exact Or.inr ⟨hp, hp', hturn (f j) (congrArg Prod.snd (hRi j
        (show S j (p'.1, p'.2) = S j (p'.1, p.2) from he.symm.trans (hsame p.2).symm))), hsame⟩
  refine ⟨g, hgi, hgr, hgT, hgP, fun z hz => ?_, fun i => ?_⟩
  · let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hP' : g (z, h) ∉ P := fun e => by
      rcases (hgP _).1 e with e | e <;> simp [h, Subtype.ext_iff] at e
    obtain ⟨i, ⟨a, u⟩, hau⟩ := mem_iUnion.1
      (hcoverS ⟨⟨hgr ▸ mem_range_self _, (hgT _).2 (Or.inl hz)⟩, hP'⟩)
    obtain ⟨θ, θ', -, -, hg⟩ := hgR i
    have : g (rimArc θ θ' a, u) = g (z, h) := (hg a u).symm.trans hau
    refine ⟨i, a, f i, fun v => ?_⟩
    have hz' : rimArc θ θ' a = z := congrArg Prod.fst (hgi.injective this)
    rw [← hz']
    exact (hg a v).symm
  · obtain ⟨θ, θ', h1, h2, h3⟩ := hgR i
    exact ⟨θ, θ', f i, h1, h2, fun a u => (h3 a u).symm⟩

variable {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- A face meets a square between two faces in one horizontal side at most. -/
theorem isPreconnected_face_inter_square {c : C(I × I, X)} (hcut : ∀ p, c p ∈ D.cut)
    (hcP : ∀ p, c p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hne : D.face (c (0, 0)) ≠ D.face (c (0, 1))) (v : X) :
    IsPreconnected (D.face v ∩ range c) := by
  by_cases hv : (D.face v ∩ range c).Nonempty
  · obtain ⟨_, hw, ⟨a, h⟩, rfl⟩ := hv
    have hh : h = 0 ∨ h = 1 := (hcP (a, h)).1 (connectedComponentIn_subset _ _ hw).1
    have he : D.face v = D.face (c (0, h)) :=
      (connectedComponentIn_eq hw).trans (face_eq_of_square hcut hcP hh a 0)
    rw [show D.face v ∩ range c = range fun a => c (a, h) from ?_]
    · exact isPreconnected_range (by fun_prop)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hu, ⟨a', h'⟩, rfl⟩
      have hh' : h' = 0 ∨ h' = 1 := (hcP (a', h')).1 (connectedComponentIn_subset _ _ hu).1
      have he' : D.face (c (0, h)) = D.face (c (0, h')) :=
        (he.symm.trans (connectedComponentIn_eq hu)).trans (face_eq_of_square hcut hcP hh' a' 0)
      obtain rfl : h' = h := by
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl
        exacts [rfl, absurd he' hne, absurd he'.symm hne, rfl]
      exact ⟨a', rfl⟩
    · rintro _ ⟨a', rfl⟩
      refine ⟨?_, mem_range_self _⟩
      rw [he, ← face_eq_of_square hcut hcP hh a' 0]
      exact mem_connectedComponentIn ⟨(hcP _).2 hh, hcut _⟩
  · rw [not_nonempty_iff_eq_empty.1 hv]
    exact isPreconnected_empty

namespace Walls

variable {C R : Set X} {K : Chords D (frontier C ∪ R)} (𝒲 : Walls K) {x y : X}

omit [T2Space X] in
/-- A region of a component lies in it and in the cut. -/
theorem region_subset_component (hy : y ∈ connectedComponentIn C x ∩ D.cut) :
    D.region C y ⊆ connectedComponentIn C x ∩ D.cut := fun _ hv =>
  ⟨subset_connectedComponentIn_of_nonempty (L := D.region C y)
    (fun _ hw => (connectedComponentIn_subset _ _ hw).1) isPreconnected_connectedComponentIn
    ⟨y, mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩, hy.1⟩ hv,
    (connectedComponentIn_subset _ _ hv).2⟩

section Region

variable (hX : IsPared P) (hR : IsClosed R) (hCR : Disjoint (frontier C) R)
  (hcl : closure (interior C) = C)
  (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
  (hy : y ∈ connectedComponentIn C x ∩ D.cut)

include 𝒲 hX hR hCR hcl hprod hy in
/-- **The pattern in a region has the faces of two given points only.** -/
theorem face_eq_or_eq (hD : D.IsPrime) (hm : 0 < m)
    (hI : Manifold3.IsIntervalBundlePiece P (connectedComponentIn C x))
    (hIc : IsCompact (connectedComponentIn C x)) {a b v : X}
    (ha : a ∈ P ∩ D.region C y) (hb : b ∈ P ∩ D.region C y) (hne : D.face a ≠ D.face b)
    (hv : v ∈ P ∩ D.region C y) : D.face v = D.face a ∨ D.face v = D.face b := by
  have := hX.connectedSpace
  obtain ⟨𝒦, h𝒦⟩ := 𝒲.exists_regions hcl hprod hR hCR hX.isManifold hm hy.2
  obtain ⟨-, ⟨e, -⟩, -⟩ :=
    h𝒦 y ⟨connectedComponentIn_subset _ _ hy.1, mem_connectedComponentIn hy.2⟩
  have : PathConnectedSpace (closedBall (0 : ℂ × ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have : PathConnectedSpace (D.region C y) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hjoin : P ∩ D.region C y ⊆ P ∩ {w | JoinedIn (connectedComponentIn C x ∩ D.cut) y w} :=
    fun w hw => ⟨hw.1, ((isPathConnected_iff_pathConnectedSpace.2 this).joinedIn y
      (mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩) w hw.2).mono
        (region_subset_component hy)⟩
  by_contra! hn
  have hle := hD.ncard_faces_le_two hX.isClosed hI hIc y
  have hsub : ({D.face v, D.face a, D.face b} : Set (Set X)) ⊆
      D.face '' (P ∩ {w | JoinedIn (connectedComponentIn C x ∩ D.cut) y w}) :=
    insert_subset (mem_image_of_mem _ (hjoin hv)) (insert_subset (mem_image_of_mem _ (hjoin ha))
      (singleton_subset_iff.2 (mem_image_of_mem _ (hjoin hb))))
  have := (encard_le_encard hsub).trans hle
  rw [encard_eq_three.2 ⟨_, _, _, hn.1, hn.2, hne, rfl⟩] at this
  norm_num at this

include 𝒲 hX hR hCR hcl hprod hy in
/-- A face meets a region in a connected set. -/
theorem isPreconnected_face_inter_region (hD : D.IsPrime) (hm : 0 < m)
    (hFA : Disjoint (frontier C) (parabolic P)) (v : X) :
    IsPreconnected (D.face v ∩ D.region C y) := by
  have := hX.connectedSpace
  obtain ⟨𝒦, h𝒦⟩ := 𝒲.exists_regions hcl hprod hR hCR hX.isManifold hm hy.2
  obtain ⟨-, -, hconn⟩ :=
    h𝒦 y ⟨connectedComponentIn_subset _ _ hy.1, mem_connectedComponentIn hy.2⟩
  refine hconn _ (DiscSystem.isClosed_face hX.isClosed v) ?_ fun k hk => ?_
  · rcases (D.face v ∩ connectedComponentIn D.cut y).eq_empty_or_nonempty with h | ⟨w, hw, hwB⟩
    · rw [h]; exact isPreconnected_empty
    · rw [inter_eq_left.2]
      · exact isPreconnected_connectedComponentIn
      · rw [connectedComponentIn_eq hwB]
        exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hw
          fun u hu => (connectedComponentIn_subset _ _ hu).2
  · refine isPreconnected_face_inter_square
      (fun p => (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, p, rfl⟩)).2) (𝒲.wall_mem_iff k) ?_ v
    rcases 𝒲.vertical k 0 (Or.inl rfl) with ⟨l, b, h | h⟩ | ⟨h, -⟩
    · rw [show 𝒲.wall k (0, 0) = _ from h 0, show 𝒲.wall k (0, 1) = _ from h 1]
      exact K.face_side_end_ne hD l b
    · rw [show 𝒲.wall k (0, 0) = _ from h 0, show 𝒲.wall k (0, 1) = _ from h 1,
        unitInterval.symm_zero, unitInterval.symm_one]
      exact (K.face_side_end_ne hD l b).symm
    · exact absurd (h 0).1 (disjoint_left.1 hFA (hk (mem_range_self _)))

include 𝒲 hX hR hCR hcl hprod hy in
/-- The sphere of a region is not all in the pattern. -/
theorem exists_sphere_notMem (hm : 0 < m) :
    ∃ v ∈ D.region C y, v ∈ D.cutSphere ∪ frontier C ∧ v ∉ P := by
  have := hX.connectedSpace
  have hM := hX.isManifold
  have hC : IsClosed C := hcl ▸ isClosed_closure
  set A := D.region C y
  have hAcl : ∀ v, IsClosed (D.region C v) := fun v => by
    by_cases hv : v ∈ C ∩ D.cut
    · exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
        |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hv))
          (closure_minimal (connectedComponentIn_subset _ _) (hC.inter DiscSystem.isClosed_cut)))
    · rw [DiscSystem.region, connectedComponentIn_eq_empty hv]
      exact isClosed_empty
  set m₂ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  by_cases hf : ∃ v ∈ A, v ∈ frontier C
  · obtain ⟨v, hvA, hv⟩ := hf
    obtain ⟨k, hvk, hk⟩ :=
      𝒲.exists_frontier_wall hR hCR ⟨hv, (connectedComponentIn_subset _ _ hvA).2⟩
    have hkA : range (𝒲.wall k) ⊆ A := subset_connectedComponentIn_of_nonempty
      (fun w hw => ⟨hC.frontier_subset (hk hw),
        (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hw⟩)).2⟩)
      (isPreconnected_range (𝒲.wall k).continuous) ⟨v, hvk, hvA⟩
    refine ⟨_, hkA (mem_range_self (m₂, m₂)), Or.inr (hk (mem_range_self _)), fun h => ?_⟩
    rcases (𝒲.wall_mem_iff k _).1 h with h | h <;> simp [m₂, Subtype.ext_iff] at h
  · -- the ball lies in the piece
    push Not at hf
    set B := connectedComponentIn D.cut y
    let others := ⋃ A' ∈ D.region C '' (C ∩ D.cut) \ {A}, A'
    have hothers : IsClosed others := (𝒲.finite_regions hcl hprod hR hCR hM hm).sdiff
      |>.isClosed_biUnion fun A' hA' => by
        obtain ⟨v, -, rfl⟩ := hA'.1
        exact hAcl v
    have hAU : A ⊆ interior C \ others := fun v hvA => by
      refine ⟨?_, fun h => ?_⟩
      · have := hf v hvA
        rw [frontier, hC.closure_eq] at this
        exact not_not.1 fun h => this ⟨(connectedComponentIn_subset _ _ hvA).1, h⟩
      · obtain ⟨A', ⟨⟨u, -, rfl⟩, hne⟩, hvA'⟩ := mem_iUnion₂.1 h
        exact hne ((connectedComponentIn_eq hvA').trans (connectedComponentIn_eq hvA).symm)
    have hyA : y ∈ A := mem_connectedComponentIn ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩
    have hBA : B ⊆ A := by
      intro w hw
      by_contra hwA
      obtain ⟨v, hvB, hvU, hvA⟩ := isPreconnected_connectedComponentIn (interior C \ others) Aᶜ
        (isOpen_interior.sdiff hothers) (hAcl y).isOpen_compl
        (fun v _ => by by_cases hvA : v ∈ A; exacts [Or.inl (hAU hvA), Or.inr hvA])
        ⟨y, mem_connectedComponentIn hy.2, hAU hyA⟩ ⟨w, hw, hwA⟩
      have hvC : v ∈ C ∩ D.cut := ⟨interior_subset hvU.1, connectedComponentIn_subset _ _ hvB⟩
      refine hvU.2 (mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hvC, fun h => hvA ?_⟩,
        mem_connectedComponentIn hvC⟩)
      exact (show D.region C v = A from h) ▸ mem_connectedComponentIn hvC
    obtain ⟨i, b, hib⟩ := DiscSystem.exists_side_mem hM hm hy.2
    refine ⟨_, hBA (hib (mem_range_self ⟨0, mem_closedBall_self zero_le_one⟩)),
      Or.inl (Or.inl (mem_iUnion₂.2 ⟨i, b, mem_range_self _⟩)), fun h => ?_⟩
    have := ((D.slab_mem_iff _ _).1 h).1
    simp at this

end Region

include 𝒲 in
/-- **The regions of an interval bundle piece are products with the squares on their spheres
upright.**  Their rim lines are in the frontier or the parabolic part, or are lines of strips; the
strips beside them are products of arcs of the rims, and the vertical sides of the further walls
are rim lines. -/
theorem exists_region_charts (hX : IsPared P) (hD : D.IsPrime) (hm : 0 < m)
    (hR : IsClosed R) (hRC : R ⊆ interior C) (hcl : closure (interior C) = C)
    (hFA : Disjoint (frontier C) (parabolic P))
    (hprod : ∀ i z (t : ℝ), |t| ≤ 2 → (D.slab i (z, t) ∈ C ↔ D.slab i (z, 0) ∈ C))
    (hI : Manifold3.IsIntervalBundlePiece P (connectedComponentIn C x))
    (hIc : IsCompact (connectedComponentIn C x))
    {N : ℕ} (di : Fin N → Fin m) (G : Fin N → C(I × I, closedBall (0 : ℂ) 1))
    (hGi : ∀ s, Function.Injective (G s))
    (hGd : Pairwise fun s s' => di s = di s' → Disjoint (range (G s)) (range (G s')))
    (hGW : ∀ i v, D.slab i (v, 0) ∈ connectedComponentIn C x ↔ ∃ s, di s = i ∧ v ∈ range (G s))
    (hGe : ∀ s p, G s p ∈ D.edges (di s) ↔ p.2 = 0 ∨ p.2 = 1)
    (hGj : ∀ s, ∃ j k : Fin (D.sides (di s)), j ≠ k ∧
      ∀ a, G s (a, 0) ∈ D.edgeArc (di s) j ∧ G s (a, 1) ∈ D.edgeArc (di s) k)
    (hGn : ∀ s p, ‖(G s p : ℂ)‖ = 1 → (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1)
    (hGf : ∀ s p, D.slab (di s) (G s p, 0) ∈ frontier C → p.1 = 0 ∨ p.1 = 1)
    (hGs : ∀ s (e : I), e = 0 ∨ e = 1 → IsStripSide K (di s) (G s) e)
    (hGc : ∀ s k, K.disc k = di s → (range (K.chord k) ∩ range (G s)).Nonempty →
      D.slab (di s) (K.chord k 0, 0) ∉ frontier C →
      ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧ range (K.chord k) = range fun u => G s (a, u)) :
    ∃ (ρ : ℕ) (g : Fin ρ → C(closedBall (0 : ℂ) 1 × I, X)),
      (∀ r, Function.Injective (g r)) ∧
      (Pairwise fun r r' => Disjoint (range (g r)) (range (g r'))) ∧
      (⋃ r, range (g r)) = connectedComponentIn C x ∩ D.cut ∧
      (∀ r p, g r p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (∀ r p, ‖(p.1 : ℂ)‖ < 1 → g r p ∉ frontier C) ∧
      (∀ r (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
        (∀ u, g r (z, u) ∈ frontier C) ∨ (∀ u, g r (z, u) ∈ parabolic P) ∨
          ∃ s b, ∃ a : I, a ≠ 0 ∧ a ≠ 1 ∧
            ∀ u, g r (z, u) ∈ range fun v => D.side (di s) b (G s (a, v))) ∧
      (∀ s b, ∃ r θ θ', ∃ f : Bool, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
        ∀ a u, g r (rimArc θ θ' a, u) = D.side (di s) b (G s (a, turnHeight f u))) ∧
      ∀ k (e : I), e = 0 ∨ e = 1 → 𝒲.wall k (0, 0) ∈ connectedComponentIn C x →
        ¬ range (𝒲.wall k) ⊆ frontier C →
        ∃ r, ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧
          range (fun u => 𝒲.wall k (e, u)) = range fun u => g r (z, u) := by
  classical
  have := hX.connectedSpace
  have hC : IsClosed C := hcl ▸ isClosed_closure
  have hCR : Disjoint (frontier C) R := disjoint_left.2 fun v hv hvR => hv.2 (hRC hvR)
  obtain ⟨n, S, hSi, hSW, hSP, hSface, hScover, hSmeet, hStri, hSside, hSwall⟩ :=
    𝒲.exists_squares hX hD hR hRC hC hFA hprod di G hGi hGd hGW hGe hGj hGn hGf hGs hGc
  set W := connectedComponentIn C x
  have hScut : ∀ i p, S i p ∈ D.cut := fun i p => (hSW i (mem_range_self p)).1.2
  have hWC : W ⊆ C := connectedComponentIn_subset _ _
  have hgrow : ∀ i {y}, y ∈ W ∩ D.cut → (range (S i) ∩ D.region C y).Nonempty →
      range (S i) ⊆ D.region C y := fun i y hy hne =>
    subset_connectedComponentIn_of_nonempty (fun w hw => ⟨hWC (hSW i hw).1.1, (hSW i hw).1.2⟩)
      (isPreconnected_range (S i).continuous) hne
  -- one region
  have hone : ∀ y ∈ W ∩ D.cut, ∃ g : C(closedBall (0 : ℂ) 1 × I, X),
      IsEmbedding g ∧ range g = D.region C y ∧
      (∀ p, g p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) ∧ (∀ p, ‖(p.1 : ℂ)‖ < 1 → g p ∉ frontier C) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        ∃ i a, ∃ f : Bool, ∀ u, g (z, u) = S i (a, turnHeight f u)) ∧
      ∀ i, range (S i) ⊆ D.region C y → ∃ θ θ', ∃ f : Bool, θ ≠ θ' ∧ |θ' - θ| < 2 * π ∧
        ∀ a u, g (rimArc θ θ' a, u) = S i (a, turnHeight f u) := by
    intro y hy
    set A := D.region C y
    obtain ⟨𝒦, h𝒦⟩ := 𝒲.exists_regions hcl hprod hR hCR hX.isManifold hm hy.2
    obtain ⟨-, hball, -⟩ := h𝒦 y ⟨hWC hy.1, mem_connectedComponentIn hy.2⟩
    let ι := {i : Fin n // range (S i) ⊆ A}
    have hcover : (A ∩ (D.cutSphere ∪ frontier C)) \ P ⊆ ⋃ i : ι, range (S i.1) := by
      rintro v ⟨⟨hvA, hvT⟩, hvP⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hScover ⟨⟨region_subset_component hy hvA, hvT⟩, hvP⟩)
      exact mem_iUnion.2 ⟨⟨i, hgrow i hy ⟨v, hi, hvA⟩⟩, hi⟩
    obtain ⟨i₀⟩ : Nonempty ι := by
      obtain ⟨v, hvA, hvT, hvP⟩ := 𝒲.exists_sphere_notMem hX hR hCR hcl hprod hy hm
      obtain ⟨i, -⟩ := mem_iUnion.1 (hcover ⟨⟨hvA, hvT⟩, hvP⟩)
      exact ⟨i⟩
    have : Nonempty ι := ⟨i₀⟩
    have hmem : ∀ (i : ι) a h, (h = 0 ∨ h = 1) → S i.1 (a, h) ∈ P ∩ A := fun i a h hh =>
      ⟨(hSP i.1 _).2 hh, i.2 (mem_range_self _)⟩
    let F : Bool → Set X := fun b => D.face (S i₀.1 (0, if b then 1 else 0)) ∩ A
    have hF : ∀ v ∈ P ∩ A, ∀ b, D.face v = D.face (S i₀.1 (0, if b then 1 else 0)) → v ∈ F b :=
      fun v hv b h => ⟨h ▸ mem_connectedComponentIn
        ⟨hv.1, (connectedComponentIn_subset _ _ hv.2).2⟩, hv.2⟩
    have htwo : ∀ v ∈ P ∩ A, D.face v = D.face (S i₀.1 (0, 0)) ∨
        D.face v = D.face (S i₀.1 (0, 1)) := fun v hv =>
      𝒲.face_eq_or_eq hX hR hCR hcl hprod hy hD hm hI hIc (hmem i₀ 0 0 (Or.inl rfl))
        (hmem i₀ 0 1 (Or.inr rfl)) (hSface _ 0 0) hv
    obtain ⟨g, hgi, hgr, hgT, hgP, hgrim, hgR⟩ := exists_ballChart_of_turned_squares hball
      (fun v hv => Or.inl (Or.inr (hX.subset_boundary hv.2))) F
      (fun b => (DiscSystem.isClosed_face hX.isClosed _).inter hball.isClosed)
      (fun b => 𝒲.isPreconnected_face_inter_region hX hR hCR hcl hprod hy hD hm hFA _)
      (disjoint_left.2 fun v h h' =>
        hSface i₀.1 0 0 ((connectedComponentIn_eq h.1).trans (connectedComponentIn_eq h'.1).symm))
      (Subset.antisymm
        (by rintro v (⟨hv, hvA⟩ | ⟨hv, hvA⟩) <;>
          exact ⟨hvA, (connectedComponentIn_subset _ _ hv).1⟩)
        fun v hv => (htwo v ⟨hv.2, hv.1⟩).imp (hF v ⟨hv.2, hv.1⟩ false)
          (hF v ⟨hv.2, hv.1⟩ true))
      (fun i : ι => S i.1) (fun i => hSi i.1)
      (fun i p => ⟨i.2 (mem_range_self p), (hSW i.1 (mem_range_self p)).2⟩) (fun i => hSP i.1)
      (fun i => by
        have hrow : ∀ a h, (h = 0 ∨ h = 1) →
            D.face (S i.1 (a, h)) = D.face (S i.1 (0, h)) :=
          fun a h hh => face_eq_of_square (hScut i.1) (hSP i.1) hh a 0
        rcases htwo _ (hmem i 0 0 (Or.inl rfl)) with h | h
        · have h1 := (htwo _ (hmem i 0 1 (Or.inr rfl))).resolve_left
            fun h' => hSface i.1 0 0 (h.trans h'.symm)
          exact ⟨false, fun a => ⟨hF _ (hmem i a 0 (Or.inl rfl)) _ ((hrow a 0 (Or.inl rfl)).trans h),
            hF _ (hmem i a 1 (Or.inr rfl)) _ ((hrow a 1 (Or.inr rfl)).trans h1)⟩⟩
        · have h1 := (htwo _ (hmem i 0 1 (Or.inr rfl))).resolve_right
            fun h' => hSface i.1 0 0 (h.trans h'.symm)
          refine ⟨true, fun a => ?_⟩
          simp only [turnHeight, if_true, unitInterval.symm_zero, unitInterval.symm_one]
          exact ⟨hF _ (hmem i a 1 (Or.inr rfl)) _ ((hrow a 1 (Or.inr rfl)).trans h1),
            hF _ (hmem i a 0 (Or.inl rfl)) _ ((hrow a 0 (Or.inl rfl)).trans h)⟩)
      hcover fun i j p p' he => (hSmeet i.1 j.1 p p' he).imp_left fun h =>
        ⟨Subtype.ext h.1, h.2⟩
    refine ⟨g, hgi, hgr, hgP, fun p hp hf => ?_,
      fun z hz => let ⟨i, h⟩ := hgrim z hz; ⟨i.1, h⟩, fun i hi => hgR ⟨i, hi⟩⟩
    have hT := (hgT p).1 (Or.inr hf)
    have hP : g p ∈ P := (hgP p).2 (hT.resolve_left hp.ne)
    obtain ⟨k, ⟨q, hq⟩, hk⟩ := 𝒲.exists_frontier_wall hR hCR
      ⟨hf, (connectedComponentIn_subset _ _ (hgr.subset (mem_range_self p))).2⟩
    -- a line of the wall off the pattern lies over the rim
    have hwA : range (𝒲.wall k) ⊆ A := subset_connectedComponentIn_of_nonempty
      (fun w hw => ⟨hC.frontier_subset (hk hw),
        (𝒲.iUnion_wall.subset (mem_iUnion.2 ⟨k, hw⟩)).2⟩)
      (isPreconnected_range (𝒲.wall k).continuous)
      ⟨_, ⟨q, hq⟩, hgr.subset (mem_range_self p)⟩
    have hclosed : IsClosed {w : closedBall (0 : ℂ) 1 × I | ‖(w.1 : ℂ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have hcls : IsClosed (g '' {w | ‖(w.1 : ℂ)‖ = 1}) :=
      (hclosed.isCompact.image g.continuous).isClosed
    have hmid : (fun w => 𝒲.wall k w) '' (univ ×ˢ Ioo (0 : I) 1) ⊆
        g '' {w | ‖(w.1 : ℂ)‖ = 1} := by
      rintro _ ⟨⟨a, u⟩, ⟨-, hu⟩, rfl⟩
      obtain ⟨w, hw⟩ := hgr.symm.subset (hwA (mem_range_self (a, u)))
      refine ⟨w, ((hgT w).1 (hw ▸ Or.inr (hk (mem_range_self _)))).resolve_right fun h => ?_, hw⟩
      rcases (𝒲.wall_mem_iff k (a, u)).1 (hw ▸ (hgP w).2 h) with h' | h'
      exacts [hu.1.ne' h', hu.2.ne h']
    have hqc : q ∈ closure (univ ×ˢ Ioo (0 : I) 1) := by
      rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
      exact ⟨mem_univ _, q.2.2.1, q.2.2.2⟩
    obtain ⟨w, hw, hwp⟩ := closure_minimal hmid hcls (image_closure_subset_closure_image
      (𝒲.wall k).continuous ⟨q, hqc, hq⟩)
    exact hp.ne (hgi.injective hwp ▸ hw)
  -- all regions
  have hfin : (D.region C '' (W ∩ D.cut)).Finite :=
    (𝒲.finite_regions hcl hprod hR hCR hX.isManifold hm).subset
      (image_mono (inter_subset_inter_left _ hWC))
  have := hfin.fintype
  let e := (Fintype.equivFin (D.region C '' (W ∩ D.cut))).symm
  choose y hy hye using fun r => (e r).2
  choose g hgi hgr hgP hgin hgrim hgR using fun r => hone (y r) (hy r)
  have hreg : ∀ v ∈ W ∩ D.cut, ∃ r, D.region C v = range (g r) := fun v hv =>
    ⟨e.symm ⟨_, v, hv, rfl⟩, by rw [hgr, hye, e.apply_symm_apply]⟩
  have hsq : ∀ i, ∃ r, range (S i) ⊆ D.region C (y r) := fun i => by
    obtain ⟨r, hr⟩ := hreg (S i (0, 0)) (hSW i (mem_range_self _)).1
    refine ⟨r, hgrow i (hy r) ⟨_, mem_range_self (0, 0), ?_⟩⟩
    rw [← hgr, ← hr]
    exact mem_connectedComponentIn ⟨hWC (hSW i (mem_range_self _)).1.1, hScut i _⟩
  refine ⟨_, g, fun r => (hgi r).injective, fun r r' hne => ?_, Subset.antisymm ?_ fun v hv => ?_,
    hgP, hgin, fun r z hz => ?_, fun s b => ?_, fun k a ha hk hkf => ?_⟩
  · refine disjoint_left.2 fun v hv hv' => hne (e.injective (Subtype.ext ?_))
    rw [hgr] at hv hv'
    rw [← hye, ← hye]
    exact (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hv').symm
  · exact iUnion_subset fun r => (hgr r).subset.trans (region_subset_component (hy r))
  · obtain ⟨r, hr⟩ := hreg v hv
    exact mem_iUnion.2 ⟨r, hr.subset (mem_connectedComponentIn ⟨hWC hv.1, hv.2⟩)⟩
  · obtain ⟨i, a, f, h⟩ := hgrim r z hz
    rcases hStri i a with h' | h' | ⟨s, b, h0, h1, h'⟩
    · exact Or.inl fun u => h u ▸ h' _
    · exact Or.inr (Or.inl fun u => h u ▸ h' _)
    · exact Or.inr (Or.inr ⟨s, b, a, h0, h1, fun u => ⟨_, (h' _).symm.trans (h u).symm⟩⟩)
  · obtain ⟨i, hi⟩ := hSside s b
    obtain ⟨r, hr⟩ := hsq i
    obtain ⟨θ, θ', f, h1, h2, h3⟩ := hgR r i hr
    exact ⟨r, θ, θ', f, h1, h2, fun a u => (h3 a u).trans (hi _)⟩
  · obtain ⟨i, a', h⟩ := hSwall k a ha hk hkf
    obtain ⟨r, hr⟩ := hsq i
    obtain ⟨θ, θ', f, -, -, h3⟩ := hgR r i hr
    refine ⟨r, rimArc θ θ' a', Circle.norm_coe _, h.trans ?_⟩
    ext v
    simp only [mem_range, h3]
    exact ⟨fun ⟨u, hu⟩ => ⟨turnHeight f u, by rw [turnHeight_turnHeight]; exact hu⟩,
      fun ⟨u, hu⟩ => ⟨_, hu⟩⟩

end Walls

end SkeinStructure.Guts

end
