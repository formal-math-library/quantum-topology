/-
The complement of the arcs of a grid diagram in the join is the complement of its knot.
-/
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinSphere
import Canon.Lemmas.Diagram.PolygonRoundingIsotopy
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.Grid.CubicalKnot.GridPolygon
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.StereoIsotopyProper
import Canon.Lemmas.Knot.UnknotGroup

/-!
# The join less the arcs is a knot complement

In `ℝ³` the arcs of a grid diagram are the segments between the columns, marked on a line at
height one, and the rows, marked on a skew line at height minus one.  For a diagram with one
component these segments are the edges of its join polygon, whose knot is the one presented.  So
the join less the arcs is homeomorphic to the complement of that knot; for the trivial knot it is
path connected and its fundamental group is infinite cyclic.

## Main results

* `LowDimensionalTopology.GridJoin.nonempty_homeomorph_join_diff_arcs`
* `LowDimensionalTopology.GridJoin.pathConnectedSpace_join_diff_arcs`
* `LowDimensionalTopology.GridJoin.nonempty_fundamentalGroup_mulEquiv_int`
-/

noncomputable section

open Set

open Canon.FacetComplex (realization joinFacets edgePoint)
open Canon.GridDiagram (markPoint)
open scoped Manifold

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n]

/-- A grid diagram with a positive grid number, as the structure of the other part of the library. -/
def positiveGrid (G : Grid.Diagram n) : Canon.GridDiagram n :=
  ⟨G.O, G.X, G.O_ne_X, NeZero.pos n⟩

omit [NeZero n] in
/-- The segments of the arcs of a grid diagram in `ℝ³`. -/
def arcSegments (G : Grid.Diagram n) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ (i j : Fin n) (s : ℝ), (j = G.X i ∨ j = G.O i) ∧ s ∈ Icc (0 : ℝ) 1 ∧
    p = markPoint i j s}

/-- A folded point is on an arc exactly when the point is. -/
theorem foldJoin_mem_faceSpace_arcFaces (hn : 3 ≤ n) (G : Grid.Diagram n) {x : ℕ → ℝ}
    (hx : x ∈ realization (2 * (n + 1)) (joinFacets n)) :
    foldJoin n x ∈ faceSpace (arcFaces G) ↔
      x ∈ realization (2 * (n + 1)) (positiveGrid G).joinEdges := by
  obtain ⟨e, he⟩ := exists_homeomorph_foldJoin (n := n) hn
  rw [(positiveGrid G).mem_realization_joinEdges, mem_faceSpace_arcFaces]
  constructor
  · rintro ⟨⟨h0, h1⟩, i, r, hr, hsupp⟩
    have hsum : foldJoin n x (.inl i) + foldJoin n x (.inr r) = 1 := by
      rw [← h1, Fintype.sum_eq_add _ _ Sum.inl_ne_inr fun v hv => by_contra fun h =>
        (hsupp v h).elim hv.1 hv.2]
    have hs : foldJoin n x (.inr r) ∈ Icc (0 : ℝ) 1 := ⟨h0 _, by linarith [h0 (.inl i)]⟩
    refine ⟨i, r, foldJoin n x (.inr r), hr.symm, hs, ?_⟩
    refine congrArg Subtype.val (e.injective (a₁ := ⟨x, hx⟩)
      (a₂ := ⟨_, Canon.GridDiagram.edgePoint_mem_joinFacets i r hs⟩) (Subtype.ext ?_))
    rw [he, he, foldJoin_edgePoint]
    funext v
    rcases v with c | c
    · rcases eq_or_ne c i with rfl | h
      · simp
        linarith
      · simpa [h] using by_contra fun hne => (hsupp (.inl c) hne).elim (by simpa using h) (by simp)
    · rcases eq_or_ne c r with rfl | h
      · simp
      · simpa [h] using by_contra fun hne => (hsupp (.inr c) hne).elim (by simp) (by simpa using h)
  · rintro ⟨i, j, s, hj, hs, rfl⟩
    rw [foldJoin_edgePoint]
    refine ⟨⟨?_, ?_⟩, i, j, hj.symm, ?_⟩
    · rintro (c | c) <;> simp [Pi.single_apply] <;> split_ifs <;> linarith [hs.1, hs.2]
    · simp
    · rintro (c | c) h <;> simp [Pi.single_apply] at h ⊢ <;> exact h.1

/-- **The join less the arcs** is the complement of the segments in the three-sphere. -/
theorem nonempty_homeomorph_join_diff_segments (hn : 3 ≤ n) (G : Grid.Diagram n) :
    Nonempty (↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)) ≃ₜ
      ↥(Knot.stereoInv '' arcSegments G)ᶜ) := by
  obtain ⟨e, he⟩ := exists_homeomorph_foldJoin (n := n) hn
  obtain ⟨g⟩ := (positiveGrid G).nonempty_homeomorph_compl_link
  obtain ⟨Ω, hΩ⟩ := Canon.SphereThree.exists_homeomorph_extend (positiveGrid G).straightening
  have himage : Ω '' (positiveGrid G).link.sphereImage = Knot.stereoInv '' arcSegments G := by
    rw [← Knot.toSphereThree_eq_stereoInv, Canon.Link.sphereImage, image_image,
      show arcSegments G = (positiveGrid G).straightening '' (positiveGrid G).link.image from
        (positiveGrid G).straightening_image_link.symm, image_image]
    exact image_congr fun p _ => hΩ p
  have hE : ∀ x : realization (2 * (n + 1)) (joinFacets n),
      x.1 ∈ realization (2 * (n + 1)) (positiveGrid G).joinEdges ↔
      (e x).1 ∈ faceSpace (arcFaces G) := fun x => by
    rw [he]
    exact (foldJoin_mem_faceSpace_arcFaces hn G x.2).symm
  let f : ↥(realization (2 * (n + 1)) (joinFacets n) \
      realization (2 * (n + 1)) (positiveGrid G).joinEdges) ≃ₜ
      ↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)) :=
    { toFun := fun x => ⟨(e ⟨x.1, x.2.1⟩).1, (e ⟨x.1, x.2.1⟩).2,
        fun h => x.2.2 ((hE ⟨x.1, x.2.1⟩).2 h)⟩
      invFun := fun y => ⟨(e.symm ⟨y.1, y.2.1⟩).1, (e.symm ⟨y.1, y.2.1⟩).2,
        fun h => y.2.2 (by simpa using (hE _).1 h)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨f.symm.trans (g.symm.trans (Ω.subtype fun v => not_congr (by
    rw [← himage]
    exact Ω.injective.mem_set_image.symm)))⟩

omit [NeZero n] in
/-- The join polygon of a diagram with one component runs through the segments of all its arcs,
and a knot presented by the diagram lies beside it. -/
theorem exists_presents_ambientIsotopic_arcSegments {G : Grid.Diagram n} {i : Fin n}
    (hone : ∀ c, G.next.SameCycle i c) :
    ∃ M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      G.Presents M.toSphere ∧ Knot.AmbientIsotopic (arcSegments G) M.carrier := by
  set a : Fin n → ℝ := fun c => ((c : ℕ) : ℝ) / 2 with hadef
  have ha : StrictMono a := fun c d h => by
    have : ((c : ℕ) : ℝ) < (d : ℕ) := by exact_mod_cast h
    simp only [hadef]
    linarith
  have hp := Grid.Diagram.minimalPeriod_pos G.next i
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) + 1 = 2 * Function.minimalPeriod G.next i :=
    ⟨2 * Function.minimalPeriod G.next i - 1, by omega⟩
  set W := Grid.Diagram.joinSeq G i a a with hWdef
  have hW : Function.Periodic W ((m : ℤ) + 1) := hm ▸ Grid.Diagram.periodic_joinSeq G i a a
  -- the two edges at a step along the link
  have hedge : ∀ (q : ℤ) (t : ℝ),
      AffineMap.lineMap (W (2 * q)) (W (2 * q + 1)) t =
          markPoint ((G.next ^ q) i) (G.O ((G.next ^ q) i)) t ∧
        AffineMap.lineMap (W (2 * q + 1)) (W (2 * q + 1 + 1)) t =
          markPoint ((G.next ^ (q + 1)) i) (G.O ((G.next ^ q) i)) (1 - t) := by
    intro q t
    simp only [hWdef, Grid.Diagram.joinSeq, show (2 * q) % 2 = 0 by omega,
      show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1 + 1) % 2 = 0 by omega,
      show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega,
      show (2 * q + 1 + 1) / 2 = q + 1 by omega, if_true, one_ne_zero, if_false, hadef]
    refine ⟨?_, ?_⟩ <;> ext k <;> fin_cases k <;>
      simp [AffineMap.lineMap_apply_module, markPoint, mul_div_cancel₀] <;> ring
  have hcases : ∀ r : ℤ, ∃ q, r = 2 * q ∨ r = 2 * q + 1 := fun r => ⟨r / 2, by omega⟩
  have hcoord : ∀ (c d c' d' : Fin n) (s s' : ℝ), markPoint c d s = markPoint c' d' s' →
      s = s' ∧ (s ≠ 1 → c = c') ∧ (s ≠ 0 → d = d') := by
    intro c d c' d' s s' h
    have h0 := congrArg (fun p => p 0) h
    have h1 := congrArg (fun p => p 1) h
    have h2 := congrArg (fun p => p 2) h
    simp [markPoint] at h0 h1 h2
    subst h2
    refine ⟨rfl, fun hs => Fin.ext ?_, fun hs => Fin.ext ?_⟩
    · simpa [sub_eq_zero, Ne.symm hs] using h0
    · simpa [hs] using h1
  have hv : InjOn (Knot.polygonPath fun r : Fin (m + 1) => W ((r : ℕ) : ℤ))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
    refine Knot.injOn_polygonPath_of_periodic hW fun r r' hr0 hr hr0' hr' t ht t' ht' he => ?_
    obtain ⟨q, rfl | rfl⟩ := hcases r <;> obtain ⟨q', rfl | rfl⟩ := hcases r'
    all_goals
      have hinj := Grid.Diagram.zpow_apply_injective_turn G i (q := q) (q' := q')
        (by omega) (by omega) (by omega) (by omega)
    · rw [(hedge q t).1, (hedge q' t').1] at he
      obtain ⟨rfl, hc, -⟩ := hcoord _ _ _ _ _ _ he
      exact ⟨by rw [hinj (hc ht.2.ne)], rfl⟩
    · rw [(hedge q t).1, (hedge q' t').2] at he
      obtain ⟨rfl, hc, hd⟩ := hcoord _ _ _ _ _ _ he
      have e := hc ht.2.ne
      rw [hinj (G.O.injective (hd (by linarith [ht'.2]))),
        Grid.Diagram.next_zpow_add_one] at e
      exact absurd e.symm (G.next_ne _)
    · rw [(hedge q t).2, (hedge q' t').1] at he
      obtain ⟨rfl, hc, hd⟩ := hcoord _ _ _ _ _ _ he
      have e := hc ht'.2.ne
      rw [← hinj (G.O.injective (hd (by linarith [ht.2]))),
        Grid.Diagram.next_zpow_add_one] at e
      exact absurd e (G.next_ne _)
    · rw [(hedge q t).2, (hedge q' t').2] at he
      obtain ⟨ht'', -, hd⟩ := hcoord _ _ _ _ _ _ he
      exact ⟨by rw [hinj (G.O.injective (hd (by linarith [ht.2])))], by linarith⟩
  obtain ⟨L, ρ, hρ, ε, hε, H⟩ := Knot.exists_nearIso_polygonLoop hv
  obtain ⟨M, hM, hiso⟩ :=
    Diagram.exists_isNear_ambientIsotopic_polygonCarrier (Knot.injOn_polygonPoint_single hv) hρ hε
  refine ⟨M, G.presents_toSphere_of_nearIso_joinSeq i hone ha ha hm
    (Knot.NearIso.isotopic ⟨ρ, hρ, ε, hε, H⟩ (H M hM).symm), ?_⟩
  -- a point of any edge, also with the end, is on the polygon
  set v := fun _ : Fin 1 => fun r : Fin (m + 1) => W ((r : ℕ) : ℤ)
  have hmem : ∀ (r : ℤ), ∀ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (W r) (W (r + 1)) t ∈ Diagram.polygonCarrier v := by
    have hlt : ∀ (r : ℤ), ∀ t ∈ Ico (0 : ℝ) 1,
        AffineMap.lineMap (W r) (W (r + 1)) t ∈ Diagram.polygonCarrier v := by
      intro r t ht
      have h1 := Int.emod_nonneg r (b := (m : ℤ) + 1) (by omega)
      have h2 := Int.emod_lt_of_pos r (b := (m : ℤ) + 1) (by omega)
      obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), ((k : ℕ) : ℤ) = r % ((m : ℤ) + 1) :=
        ⟨⟨(r % ((m : ℤ) + 1)).toNat, by omega⟩, by simpa using h1⟩
      refine ⟨(⟨0, k⟩, t), ⟨mem_univ _, ht⟩, ?_⟩
      show AffineMap.lineMap (W ((k : ℕ) : ℤ)) (W (((k + 1 : Fin (m + 1)) : ℕ) : ℤ)) t = _
      rw [Knot.periodic_apply_add_one hW, hk, Knot.periodic_apply_emod hW,
        ← Knot.periodic_apply_emod hW (r % ((m : ℤ) + 1) + 1), Int.emod_add_emod,
        Knot.periodic_apply_emod hW]
    intro r t ht
    rcases ht.2.lt_or_eq with h | rfl
    · exact hlt r t ⟨ht.1, h⟩
    · have := hlt (r + 1) 0 ⟨le_rfl, one_pos⟩
      rw [AffineMap.lineMap_apply_zero] at this
      rwa [AffineMap.lineMap_apply_one]
  convert hiso using 1
  ext p
  constructor
  · rintro ⟨c, d, s, hd, hs, rfl⟩
    obtain ⟨q, rfl⟩ := hone c
    rcases hd with rfl | rfl
    · have h := hmem (2 * (q - 1) + 1) (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [(hedge (q - 1) (1 - s)).2] at h
      rw [Grid.Diagram.X_zpow]
      simpa using h
    · have h := hmem (2 * q) s hs
      rwa [(hedge q s).1] at h
  · rintro ⟨⟨⟨j, k⟩, t⟩, ⟨-, ht⟩, rfl⟩
    show AffineMap.lineMap (W ((k : ℕ) : ℤ)) (W (((k + 1 : Fin (m + 1)) : ℕ) : ℤ)) t ∈ _
    rw [Knot.periodic_apply_add_one hW]
    obtain ⟨q, hq | hq⟩ := hcases ((k : ℕ) : ℤ)
    · rw [hq, (hedge q t).1]
      exact ⟨_, _, t, .inr rfl, ⟨ht.1, ht.2.le⟩, rfl⟩
    · rw [hq, (hedge q t).2]
      exact ⟨_, _, 1 - t, .inl (by rw [Grid.Diagram.X_zpow]; simp),
        ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

/-- A diagram that presents a knot has one component. -/
theorem sameCycle_zero_of_presents {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (c : Fin n) : G.next.SameCycle 0 c := by
  obtain ⟨start, -, ⟨hstart, -⟩, -⟩ := h
  obtain ⟨k, hk⟩ := hstart.2 (G.comp c)
  obtain ⟨k', hk'⟩ := hstart.2 (G.comp 0)
  refine G.comp_eq_comp_iff.1 ?_
  rw [← hk, ← hk', Subsingleton.elim k k']

/-- **The join less the arcs is the complement of the presented knot.** -/
theorem nonempty_homeomorph_join_diff_arcs (hn : 3 ≤ n) {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) :
    Nonempty (↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)) ≃ₜ ↥K.carrierᶜ) := by
  obtain ⟨g⟩ := nonempty_homeomorph_join_diff_segments hn G
  obtain ⟨M, hM, hiso⟩ :=
    exists_presents_ambientIsotopic_arcSegments (sameCycle_zero_of_presents h)
  obtain ⟨φ, -, -, hφ⟩ := hiso.image_stereoInv
  rw [← Knot.Link.carrier_toSphere] at hφ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ⟩ := (hM.isotopic h).coarseEquivalent_carrier_sphere
  exact ⟨g.trans (((φ 1).trans ψ).subtype fun v => not_congr (by
    rw [← hψ, ← hφ]
    simp [image_image]))⟩

/-- **For the trivial knot the join less the arcs is path connected.** -/
theorem pathConnectedSpace_join_diff_arcs (hn : 3 ≤ n) {G : Grid.Diagram n}
    (h : G.Presents Knot.unknot.toSphere) :
    PathConnectedSpace ↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)) := by
  obtain ⟨g⟩ := nonempty_homeomorph_join_diff_arcs hn h
  have := Sphere3.pathConnectedSpace_compl Knot.carrier_unknot_toSphere_eq_greatCircle
  exact g.symm.surjective.pathConnectedSpace g.symm.continuous

/-- **For the trivial knot the group of the join less the arcs is infinite cyclic.** -/
theorem nonempty_fundamentalGroup_mulEquiv_int (hn : 3 ≤ n) {G : Grid.Diagram n}
    (h : G.Presents Knot.unknot.toSphere)
    (x : ↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G))) :
    Nonempty (FundamentalGroup ↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)) x ≃*
      Multiplicative ℤ) := by
  obtain ⟨g⟩ := nonempty_homeomorph_join_diff_arcs hn h
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv g.toHomotopyEquiv x).trans
    (Knot.unknotGroupEquiv _)⟩

end LowDimensionalTopology.GridJoin
