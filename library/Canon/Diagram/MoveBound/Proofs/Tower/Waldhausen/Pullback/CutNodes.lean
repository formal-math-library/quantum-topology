/-
Pulled cuts from maps of the pattern of the surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodeEquivalence
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodeWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides

/-!
# A pulled cut from a split map

The numbers of the surface are read in the sorted names of the corners, and the list of the chains
of faces of the cut complex is mapped by the nodes of the split graph at its labels.  Off the
surface this is a map by walks, twins go across crossed edges, and with twins identified it
differs from the old equivalence of edge paths by tracks.

## Main definitions

* `LowDimensionalTopology.Tower.cutNodesBound`: the numbers of the cut.

## Main results

* `LowDimensionalTopology.Tower.exists_isPulledCut_of_splitMap`: a split map gives a pulled cut.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex Canon.Chartwise
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound on a pulled cut over a surface with `E` points, tetrahedra, labels and steps. -/
def cutNodesBound (Φ : ℕ → ℕ) (E : ℕ) : ℕ := E ^ 16 * (Φ (E ^ 16) + 1)

/-- The numbers of a pulled cut stay below its bound. -/
theorem cutNodesBound_le {Φ : ℕ → ℕ} (hmono : Monotone Φ) {E a : ℕ} (hE : 24 ≤ E) :
    (a ≤ E ^ 16 → a ≤ cutNodesBound Φ E) ∧
      (a ≤ E ^ 7 → a * (Φ a + 5 * a + 6) ≤ cutNodesBound Φ E) := by
  refine ⟨fun h => h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)), fun h => ?_⟩
  have h16 : a ≤ E ^ 16 := h.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h9 : 5 * a + 6 ≤ E ^ 9 := by
    have h₁ : 1 ≤ E ^ 7 := Nat.one_le_pow _ _ (by omega)
    have h₂ : 11 ≤ E ^ 2 := by nlinarith
    calc 5 * a + 6 ≤ 11 * E ^ 7 := by omega
      _ ≤ E ^ 2 * E ^ 7 := Nat.mul_le_mul_right _ h₂
      _ = E ^ 9 := (pow_add E 2 7).symm
  calc a * (Φ a + 5 * a + 6) ≤ E ^ 7 * (Φ (E ^ 16) + E ^ 9) :=
        Nat.mul_le_mul h (by have := hmono h16; omega)
    _ = E ^ 7 * Φ (E ^ 16) + E ^ 16 := by rw [mul_add, ← pow_add]
    _ ≤ E ^ 16 * Φ (E ^ 16) + E ^ 16 := Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))) _
    _ = cutNodesBound Φ E := by rw [cutNodesBound]; ring

/-- The size of the list and of the walks. -/
theorem cutSize_le {E B K t w : ℕ} (hE : 24 ≤ E) (hB : B + 1 ≤ E) (hK : K + 1 ≤ 2 * E)
    (ht : t ≤ E) (hw : w + 1 ≤ E) :
    5600 * (t * (w + 1) ^ 7) ≤ E ^ 16 ∧ 14 * (60 * (B + 1) * (K + 1)) ≤ E ^ 7 := by
  have h₂ : 576 ≤ E ^ 2 := by nlinarith
  constructor
  · calc 5600 * (t * (w + 1) ^ 7) ≤ (E ^ 2 * E ^ 2) * (E * E ^ 7) :=
          Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul ht (Nat.pow_le_pow_left hw 7))
      _ = E ^ 12 := by ring
      _ ≤ E ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc 14 * (60 * (B + 1) * (K + 1)) ≤ 14 * (60 * E * (2 * E)) := by gcongr
      _ = 1680 * E ^ 2 := by ring
      _ ≤ (E ^ 2 * E ^ 2) * E ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = E ^ 6 := by ring
      _ ≤ E ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)

variable {d : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ} {h : IsStageData v}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}
  {node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode}

/-- The label of a vertex is in a member of the list. -/
theorem IsRenamed.vertexLabel_mem (H : IsRenamed d Vd v x₀ x) (a : h.simplicialComplex.Vertex) :
    (h.vertexLabel a : ℕ) ∈ d.2.flatten := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, hb⟩ := (H.range_eq (dartEquiv h e).1).superset ⟨(dartEquiv h e).2.1, rfl⟩
  have hmem : placeMap Vd (dartEquiv h e).1 (Pi.single b 1) ∈ tetrahedraSpace d := by
    rw [← iUnion_placeMap_eq_space H.isList H.label]
    exact mem_iUnion.2 ⟨_, _, single_mem_stdSimplex ℝ b, rfl⟩
  obtain ⟨m, hm, -, hm0⟩ := Conjugacy.mem_tetrahedraSpace.1 hmem
  refine List.mem_flatten.2 ⟨m, hm, not_not.1 fun hn => one_ne_zero (α := ℝ) ?_⟩
  rw [← hm0 _ hn, show h.vertexLabel ⟦e⟧ = Vd (dartEquiv h e).1 b from
      (h.vertexLabel_vertexOf e).trans hb.symm,
    placeMap_apply_label H.sorted.label_injective, Pi.single_eq_same]

/-- A centre is nonnegative, with weight wherever the place of the node has. -/
theorem IsNodeChoice.centre_pos {H : IsRenamed d Vd v x₀ x} (hn : IsNodeChoice H s node)
    {a : Fin ((cutChains d x₀).1 + 1)} (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten)
    (i : Fin (d.1 + 1)) :
    0 ≤ centreOf (chainFace d x₀ a) i ∧
      (nodePlace x s (node a) i ≠ 0 → 0 < centreOf (chainFace d x₀ a) i) := by
  classical
  obtain ⟨c, S, -, hSa⟩ := H.exists_isFaceOf ha
  have hnonneg : ∀ z ∈ chainFace d x₀ a, 0 ≤ z i := fun z hz => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hSa.symm ▸ hz :
      z ∈ Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
    exact (placeMap_mem_stdSimplex _
      (mem_stdSimplex_of_mem_cutBody (cutPoint_mem_cutBody j))).1 i
  set C := chainFace d x₀ a with hC
  have hmem : nodePlace x s (node a) ∈ C := hn.place a ha
  have hterm : ∀ z ∈ C, 0 ≤ ((C.card : ℝ)⁻¹ • z) i := fun z hz =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hnonneg z hz)
  rw [centreOf, Finset.sum_apply]
  exact ⟨Finset.sum_nonneg hterm, fun hne => lt_of_lt_of_le
    (mul_pos (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hmem⟩)))
      ((hnonneg _ hmem).lt_of_ne' hne)) (Finset.single_le_sum hterm hmem)⟩

/-- Twins apart are over the surface. -/
theorem IsRenamed.collapse_mem_band (H : IsRenamed d Vd v x₀ x)
    {a b : Fin ((cutChains d x₀).1 + 1)} (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) (hne : a ≠ b)
    (ht : IsTwin H.collapse a b) : H.collapse (Pi.single a 1) ∈ placedBand v x {0} := by
  classical
  by_contra hband
  have hb := H.mem_flatten_of_twin ha ht
  have e := injOn_collapseMap H.numbers H.injective_face H.exists_face
    ⟨H.single_mem ha, hband⟩ ⟨H.single_mem hb, fun hb' => hband (by
      have ht' : H.collapse (Pi.single a 1) = H.collapse (Pi.single b 1) := ht
      rw [ht']
      exact hb')⟩ ht
  exact hne (by simpa [Pi.single_apply] using (congrFun e a).symm)

/-- The linear map to the centres places the list onto what the bands leave, in the old space. -/
theorem IsRenamed.exists_place (H : IsRenamed d Vd v x₀ x) {w : ℕ}
    (hw : ∀ t, ∑ k : Fin 10, x₀ (t, k) ≤ w) :
    ∃ L : (Fin ((cutChains d x₀).1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ,
      IsTetrahedronList (cutChains d x₀) ∧
      (tetraList (cutChains d x₀)).length ≤ 5600 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (cutChains d x₀).1 ≤ 5600 * ((tetraList d).length * (w + 1) ^ 7) ∧
      InjOn L (tetrahedraSpace (cutChains d x₀)) ∧
      L '' tetrahedraSpace (cutChains d x₀) = cutComplement Vd x₀ ∧
      (∀ u, L u = chainPoint (chainFace d x₀) u) ∧
      ∀ u ∈ tetrahedraSpace (cutChains d x₀), L u ∈ tetrahedraSpace d := by
  classical
  obtain ⟨φ, L, q₀, hL, hlist, hlen, hlab, hφ, -⟩ :=
    exists_chainList_retriangulation H.label H.sorted hw
  have himage : L '' tetrahedraSpace (cutChains d x₀) = cutComplement Vd x₀ :=
    Subset.antisymm (image_subset_iff.2 fun u hu =>
      show L u ∈ _ from hφ ⟨u, hu⟩ ▸ (φ ⟨u, hu⟩).2) fun z hz =>
        ⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2, by rw [← hφ, φ.apply_symm_apply]⟩
  refine ⟨L, hlist, hlen.trans (Nat.mul_le_mul_right _ (by norm_num)), hlab,
    fun u hu u' hu' e => congrArg Subtype.val (φ.injective (Subtype.ext ((hφ ⟨u, hu⟩).trans
      (e.trans (hφ ⟨u', hu'⟩).symm)))), himage, fun u => ?_, fun u hu =>
    cutComplement_subset_space H.isList H.label x₀ (himage.subset (mem_image_of_mem L hu))⟩
  rw [linearMap_eq_sum L u, chainPoint]
  exact Finset.sum_congr rfl fun a _ => by rw [hL]

/-- The marks of a point over a lake are over it. -/
theorem IsNodeChoice.inFace_of_chainPoint {H : IsRenamed d Vd v x₀ x} (hn : IsNodeChoice H s node)
    {u : Fin ((cutChains d x₀).1 + 1) → ℝ} (hu : u ∈ tetrahedraSpace (cutChains d x₀))
    {e : Fin h.simplicialComplex.size}
    (he : InFace h e (chainPoint (chainFace d x₀) u)) {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : u a ≠ 0) : InFace h e (nodePlace x s (node a)) := fun i hi => he i <| by
  obtain ⟨m, hm, hu1, hu0⟩ := Conjugacy.mem_tetrahedraSpace.1 hu
  have hmem : ∀ {b}, u b ≠ 0 → (b : ℕ) ∈ (cutChains d x₀).2.flatten := fun {b} hb =>
    List.mem_flatten.2 ⟨m, hm, not_not.1 fun h' => hb (hu0 b h')⟩
  have hterm : ∀ b ∈ Finset.univ, 0 ≤ (u b • centreOf (chainFace d x₀ b)) i := fun b _ => by
    by_cases hb : u b = 0
    · simp [hb]
    · exact mul_nonneg (hu1.1 b) (hn.centre_pos (hmem hb) i).1
  rw [chainPoint, Finset.sum_apply]
  exact (lt_of_lt_of_le (mul_pos ((hu1.1 a).lt_of_ne' ha) ((hn.centre_pos (hmem ha) i).2 hi))
    (Finset.single_le_sum hterm (Finset.mem_univ a))).ne'

/-- **A pulled cut.**  A split map of the pattern of a surface over a marked target gives the
preimage of the marked surface with the map on the list of its cut. -/
theorem exists_isPulledCut_of_splitMap {w L A B : ℕ} {dY d : ℕ × List (List ℕ)}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {Pl : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop} {Φ : ℕ → ℕ}
    (hmark : IsMarking (listFace dY) (IsCrossed V y)) (hmono : Monotone Φ)
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l')
    (hedge : ∀ a b, IsCrossed V y a b → listFace dY a a b)
    (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (he : IsPathEquivalence (listFace d) (listFace dY) f π)
    (hd : IsTetrahedronList d) (hne : 0 < (tetraList d).length)
    (hVd : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = Vd t b)
    (hv : ∀ t b, v t b = Vd t (σ t b))
    (h : IsStageData v) (hinj : Injective h.vertexLabel)
    (hC : IsTriangular h.simplicialComplex)
    (hx : IsLabelledNumbers v x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
    {P : h.simplicialComplex.Pattern} (hcount : ∀ e, P.count e + 1 = dartGaps x e)
    (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
    {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    {f' : h.simplicialComplex.Vertex → Fin (dY.1 + 1)}
    {π' : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → List (Fin (dY.1 + 1))}
    {θ : h.simplicialComplex.Vertex → List (Fin (dY.1 + 1))}
    {r : Point P.count → Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    {τ : Point P.count → List (Fin (dY.1 + 1))}
    (hr : P.IsRelativeSplitMap (stillFaces (listFace dY)) (IsCrossed V y) pos (f ∘ h.vertexLabel)
      (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B f' π' θ s r τ)
    (hfrontier : ∀ z ∈ tetrahedraSpace d, Pl z ∈ frontier X →
      ∃ e, h.simplicialComplex.kind e ≠ .glued ∧
        ∀ i, z i ≠ 0 → ∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = i)
    (hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
      let a := v (dartEquiv h e).1 (dartEquiv h e).2.1
      let b := v (dartEquiv h e).1 (far (dartEquiv h e).2)
      P.count e ≤ 1 ∧ (P.count e = 1 ↔ IsCrossed V y (f a) (f b)) ∧ π a b = [f a, f b])
    (hpoint : ∀ p : Point P.count, h.simplicialComplex.kind p.1 ≠ .glued →
      let a := f (v (dartEquiv h p.1).1 (dartEquiv h p.1).2.1)
      let b := f (v (dartEquiv h p.1).1 (far (dartEquiv h p.1).2))
      r p = (if s p then (a, b) else (b, a)) ∧
        MovesWithin (listFace dY) B (τ p) [(r p).1, a])
    (hgaps : ∀ t i j,
      Pl ((1 / 2 : ℝ) • Pi.single (v t i) 1 + (1 / 2 : ℝ) • Pi.single (v t j) 1) ∈ frontier X →
        edgeGaps x t i j ≤ 2 ∧
          (edgeGaps x t i j = 2 ↔ IsCrossed V y (f (v t i)) (f (v t j))))
    (hmeet : ∀ z ∈ placedBand v x {0},
      (connectedComponentIn (placedBand v x {0}) z ∩ Pl ⁻¹' frontier X).Nonempty)
    (hside : ∃ ν, NormalSurfaces.Haken.Hierarchy.IsEdgeSideChoice v x ν)
    (hret : DiscsRetreat (tetrahedraSpace d) (placedBand v x {0})) :
    ∃ x₀ d₁ L₁ q f₁ π₁, IsPulledCut (cutNodesBound Φ (Fintype.card (Point P.count) +
      h.simplicialComplex.size + (tetraList d).length + d.1 + w + L + A + B + 24))
      dY V y X d Pl f Vd x₀ d₁ L₁ q f₁ π₁ := by
  classical
  -- the numbers in the sorted names
  obtain ⟨ν, hν⟩ := hside
  have hV : ∀ t a, Vd t a = v t ((σ t).symm a) := fun t a => by rw [hv, Equiv.apply_symm_apply]
  obtain ⟨x₀, ν₀, hx₀, hν₀, hgaps₀, hsum₀, hband, hcompl, -⟩ :=
    exists_relabelledSides (ρ := fun t => (σ t).symm) hx hV hν
  have H : IsRenamed d Vd v x₀ x := ⟨hd, hVd, hx₀, hx, fun t => by
    rw [show Vd t = v t ∘ (σ t).symm from funext (hV t), (σ t).symm.surjective.range_comp],
    hband, hcompl⟩
  have hb0 : placedBand Vd x₀ {0} = placedBand v x {0} := hband _ fun r hr => by simpa using hr
  have hb4 : placedBand Vd x₀ {r | |r| ≤ 1 / 4} = placedBand v x {r | |r| ≤ 1 / 4} :=
    hband _ fun r hr => by simpa using hr
  -- the retriangulation
  obtain ⟨L₁, hlist, hlen, hlab, hinjL, himage, hLp, hspace⟩ :=
    H.exists_place (w := w) fun t => (hsum₀ t).le.trans (hw t)
  -- the nodes and the map
  obtain ⟨node, hn⟩ := exists_nodeChoice H hcount hs hinj hC harc hne
  have hX : IsMarking (stillFaces (listFace dY)) (IsCrossed V y) := hmark.stillFaces
  have hedge' : ∀ a b, IsCrossed V y a b → stillFaces (listFace dY) a a b :=
    fun a b e => Or.inl (hedge a b e)
  have hrefl := stillFaces_self (listFace dY)
  set K := 2 * Fintype.card (Point P.count) + h.simplicialComplex.size with hKdef
  have hK : Nat.card P.SplitNode ≤ K := by
    have : Finite h.simplicialComplex.Vertex := Quotient.finite _
    have := Fintype.ofFinite h.simplicialComplex.Vertex
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    have := Fintype.card_le_of_surjective h.simplicialComplex.vertexOf Quotient.mk_surjective
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨π₁, hmap, hnear, hflat, htwin, hstraight⟩ := hn.exists_nodeMap hx hcount hinj hr hX
    hrefl hedge' hlake
    (fun p hp => ⟨(hpoint p hp).1, movesWithin_stillFaces_iff.2 (hpoint p hp).2⟩) hs hC harc hK
  set f₁ := fun a => sideValue f' r (node a) with hf₁
  set M := 60 * (B + 1) * (K + 1) with hMdef
  set E := Fintype.card (Point P.count) + h.simplicialComplex.size + (tetraList d).length + d.1 +
    w + L + A + B + 24 with hEdef
  obtain ⟨hsize, hM⟩ := cutSize_le (E := E) (B := B) (K := K) (t := (tetraList d).length) (w := w)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hMdef] at hM
  have hsmall : ∀ {a : ℕ}, a ≤ E ^ 16 → a ≤ cutNodesBound Φ E := fun {a} =>
    (cutNodesBound_le hmono (by omega)).1
  have hoff : ∀ {a : ℕ}, a ≤ E ^ 7 → a * (Φ a + 5 * a + 6) ≤ cutNodesBound Φ E := fun {a} =>
    (cutNodesBound_le hmono (by omega)).2
  have hM16 : M ≤ E ^ 16 := le_trans (by omega)
    (hM.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  -- every node is used
  have hused : ∀ a, IsTrack (listFace dY) (B + 1 + B)
      (sideTrack f' r τ (node a) ++ θ (P.nodeVertex (node a))) (f₁ a)
      (f (h.vertexLabel (P.nodeVertex (node a)))) ∧ listFace dY (f₁ a) (f₁ a) (f₁ a) := fun a => by
    have h' := ((hr.toIsSplitMap.isTrack_node hX hedge' (node a)).append
      (hr.track_base (P.nodeVertex (node a))) (hrefl _)).of_stillFaces isFaceRel_listFace
      (Or.inr (he.maps_vertex _ (listFace_self_iff.2 (H.vertexLabel_mem _))))
    exact ⟨by simpa [hf₁] using h'.1, h'.2.1⟩
  have hG := H.isFaceRel_twinFace
  have hmapY : IsWalkMap (twinFace (cutChains d x₀) H.collapse) (listFace dY) M (7 * M) f₁ π₁ :=
    hmap.of_stillFaces hG isFaceRel_listFace fun a _ => (hused a).2
  have hcut : IsWalkMap (listFace (cutChains d x₀)) (offFaces (listFace dY) (IsCrossed V y)) M
      (7 * M * (Φ (7 * M) + 5 * (7 * M) + 6)) f₁ π₁ :=
    IsWalkMap.of_stillFaces_off hmark isFaceRel_listFace
      (hmap.restrict hX (fun _ _ _ e => H.twinFace_of_listFace e) isFaceRel_listFace hmono
        (hmark.fill_stillFaces hfill) hflat) fun a _ => (hused a).2
  obtain ⟨hnull, hpre, hto⟩ := hn.edge_paths H hcount harc hπ he hmapY (fun a => (hused a).1)
    fun a b hab => by
      obtain ⟨n, hn'⟩ := hr.homotopic _ _ (hn.cellFill hcount hinj hab)
      have e := (hnear a b hab).trans ((hn'.append_right
        (sideTrack f' r τ (node b)).reverse).append_left (sideTrack f' r τ (node a)))
      exact ⟨_, movesWithin_stillFaces_iff.1
        (by simpa [List.reverse_append, List.append_assoc] using e)⟩
  -- points over the frontier
  have hlakeOf : ∀ u ∈ tetrahedraSpace (cutChains d x₀), Pl (L₁ u) ∈ frontier X → ∃ e,
      h.simplicialComplex.kind e ≠ .glued ∧
        ∀ a, u a ≠ 0 → InFace h e (nodePlace x s (node a)) := fun u hu hf => by
    obtain ⟨e, he', hsupp⟩ := hfrontier _ (hspace u hu) hf
    exact ⟨e, he', fun a ha => hn.inFace_of_chainPoint hu (hLp u ▸ hsupp) ha⟩
  have hsingle : ∀ {a : Fin ((cutChains d x₀).1 + 1)}, (a : ℕ) ∈ (cutChains d x₀).2.flatten →
      Pi.single a 1 ∈ tetrahedraSpace (cutChains d x₀) :=
    fun ha => H.space_eq.superset (H.single_mem ha)
  have hflatten : ∀ {a b : Fin ((cutChains d x₀).1 + 1)}, listFace (cutChains d x₀) a a b →
      (a : ℕ) ∈ (cutChains d x₀).2.flatten ∧ (b : ℕ) ∈ (cutChains d x₀).2.flatten :=
    fun ⟨m, hm, ha, _, hb⟩ =>
    ⟨List.mem_flatten.2 ⟨m, hm, ha⟩, List.mem_flatten.2 ⟨m, hm, hb⟩⟩
  refine ⟨x₀, (cutChains d x₀), L₁, H.collapse, f₁, π₁, ?_⟩
  refine
  { label := hVd
    numbers := hx₀
    weight_le := fun t => (hsum₀ t).le.trans ((hw t).trans (hsmall (le_trans (by omega)
      (Nat.le_self_pow (by norm_num) E))))
    frontier_gaps := fun t i j hf => by
      rw [hgaps₀, hV, hV]
      rw [hV, hV] at hf
      exact hgaps t _ _ hf
    meets_frontier := by rw [hb0]; exact hmeet
    discsRetreat := hb0 ▸ hret
    two_sided := ⟨ν₀, hν₀⟩
    isList := hlist
    card_tetraList_le := hlen.trans (hsmall hsize)
    card_label_le := hlab.trans (hsmall hsize)
    injOn_place := hinjL
    image_place := himage
    mapsTo_collapse := fun u hu => H.collapse_mem (H.space_eq.subset hu)
    surjOn_collapse := fun z hz => by
      obtain ⟨u, hu, e⟩ := H.exists_collapse_eq hz
      exact ⟨u, H.space_eq.superset hu, e⟩
    injOn_collapse := by
      rw [hb0]
      exact (injOn_collapseMap hx H.injective_face H.exists_face).mono
        (Set.sdiff_subset_sdiff_left H.space_eq.subset)
    two_collapse := by
      rw [hb0, H.space_eq]
      exact fun z hz => ncard_collapseMap_preimage hx H.injective_face H.exists_face hz
    supp_collapse := fun u hu i => by
      rw [hLp]
      exact collapseMap_eq_zero_iff hx (H.space_eq.subset hu) i
    band_collapse := fun u hu => by
      rw [hb0, hb4, hLp]
      exact ⟨collapseMap_mem_disc_iff hx (H.space_eq.subset hu),
        collapseMap_mem_disc_iff_forall hx (H.space_eq.subset hu)⟩
    isWalkMap := hcut.mono (hsmall hM16) (hoff (by omega))
    twin := fun a b _ _ hne ht => htwin a b hne ht
    twin_face := by rw [hb0]; exact fun m hm => H.exists_twin_member hm
    slide := ?_
    approximates := ?_
    walk_frontier := ?_
    null_of_image := hnull
    exists_preimage := hpre
    exists_path_to := hto }
  · intro a a' b b' hna ht ht' hnb hab hab'
    obtain ⟨ha, hb⟩ := hflatten hab
    obtain ⟨k, l, l', hk, hwalk, hl, hl'⟩ := hn.exists_nodeSlide hcount hinj hr hX hedge' hs hC
      harc hK hna ht ht' hnb hab ⟨H.collapse_mem_band ha hna ht, H.collapse_mem_band hb hnb ht'⟩
    obtain ⟨hflat₁, hflat₂⟩ := hwalk.isFlat hX
    have key : ∀ {u z : Fin ((cutChains d x₀).1 + 1)} {m : List (Fin (dY.1 + 1))},
        listFace (cutChains d x₀) u u z →
        IsFlat (IsCrossed V y) m →
        MovesWithin (stillFaces (listFace dY)) M m (sideTrack f' r τ (node u) ++
          (π' (P.nodeVertex (node u)) (P.nodeVertex (node z)) ++
            (sideTrack f' r τ (node z)).reverse)) →
        MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (cutNodesBound Φ E) (π₁ u z) m :=
      fun {u z m} huz hm hmove => ((movesWithin_offFaces_stillFaces_iff hmark).1
        (movesWithin_off hX hmono (hmark.fill_stillFaces hfill) (hflat u z huz) hm
          ((hnear u z (H.twinFace_of_listFace huz)).trans hmove.symm))).mono
        (hoff (by omega))
    exact ⟨k, hk.trans (hsmall hM16), l, l', (slideWalk_stillFaces_iff hmark).1 hwalk,
      key hab hflat₁ hl, key hab' hflat₂ hl'⟩
  · intro a ha hf
    obtain ⟨e, he', hin⟩ := hlakeOf _ (hsingle ha) hf
    obtain ⟨we, -, -, hwe, hval, hpos', -⟩ := exists_lakeEnd hr hinj hlake hX hedge'
      (fun p hp => ⟨(hpoint p hp).1, movesWithin_stillFaces_iff.2 (hpoint p hp).2⟩) hx hcount hs
      hC hn ha he' (hin a (by simp))
    refine ⟨h.vertexLabel we, ?_, hval.trans hwe⟩
    rw [hLp, show chainPoint (chainFace d x₀) (Pi.single a 1) = centreOf (chainFace d x₀ a) by
      simp [chainPoint, Pi.single_apply]]
    exact ((hn.centre_pos ha _).2 (by intro e0; rw [e0] at hpos'; norm_num at hpos')).ne'
  · intro u hu hf a b ha hb hne
    obtain ⟨e, he', hin⟩ := hlakeOf u hu hf
    obtain ⟨m, hm, hum⟩ := H.exists_member (H.space_eq.subset hu)
    exact hstraight a b hne ⟨m, hm, hum a ha, hum a ha, hum b hb⟩ ⟨e, he', hin a ha, hin b hb⟩

end LowDimensionalTopology.Tower
