import Canon.GukovManolescu.PlumbedComplement
import Canon.GukovManolescu.PlumbedKnot.Sanity
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Existence
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Framing
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Presentation
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Torus
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Tests for plumbed knot complements

Every weighted tree has a knot complement at each of its vertices, in a closed oriented manifold,
and the notion does not change under diffeomorphisms.  For the 3-sphere the knots are the plumbed
knots of the tree.  The longitude is tested on the source's diagrams: the point of weight `p` is the
unknot framed by `p`, the edge `p - 1`, `-1` as well, and the leaf of weight `p` at the centre of
`-1; -2, -3` is the trefoil framed by `p + 6`.  In general a change of the weight of the vertex
twists the tube, and the framing number is a quotient of two determinants.
-/

namespace FurtherTheory

open Metric Knot Matrix
open scoped Manifold ContDiff

section General

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K}

/-- Every weighted tree has a knot complement at every vertex, also at one of degree two or more,
in a closed oriented manifold. -/
theorem exists_plumbedKnotComplement (hΓ : Γ.graph.IsTree) (v : Fin (s + 1)) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K : Link (𝓡 3) N.carrier 1) (U : Tube K),
      IsPlumbedKnotComplement Γ v N.orientation U :=
  exists_isPlumbedKnotComplement_of_isTree hΓ v

/-- A graph with a cycle or with more than one part has no knot complement. -/
theorem IsPlumbedKnotComplement.isTree (h : IsPlumbedKnotComplement Γ v₀ o U) : Γ.graph.IsTree := by
  obtain ⟨L, T, φ, hL, -⟩ := h
  exact hL.1.1

/-- The tube preserves the orientation, so the torus that bounds the knot complement is oriented
by its meridian and its longitude as the source asks. -/
theorem IsPlumbedKnotComplement.preservesOrientation (h : IsPlumbedKnotComplement Γ v₀ o U) :
    U.PreservesOrientation o := by
  obtain ⟨L, T, φ, -, hT, hφ, hU⟩ := h
  obtain ⟨K', U', hU', hUg⟩ := hφ.exists_pushedTube hT (Fin.succAbove_ne v₀)
  intro i
  rw [Fin.fin_one_eq_zero i]
  refine U.preserves_of_preservesAt 0 (x₀ := (0, 0)) ?_
  refine (hU' 0 (0, 0)).congr_of_eventuallyEq (Filter.EventuallyEq.symm ?_)
  filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
    (show ((0, 0) : ℝ × ℂ) ∈ Prod.snd ⁻¹' ball (0 : ℂ) 1 by simp)] with x hx
  rw [hUg]
  exact hU x.1 x.2 (mem_ball_zero_iff.1 hx).le

/-- The knot complement is defined up to orientation-preserving diffeomorphism. -/
theorem IsPlumbedKnotComplement.map_diffeomorph (h : IsPlumbedKnotComplement Γ v₀ o U)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} (g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hg : o.Preserves oN g) {K' : Link (𝓡 3) N 1} {U' : Tube K'}
    (hU' : ∀ x, U' 0 x = g (U 0 x)) : IsPlumbedKnotComplement Γ v₀ oN U' := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  exact ⟨L, T, fun x => g (φ x), hL, hT, hφ.comp_diffeomorph g hg, fun t w hw => by
    rw [hU', hU t w hw]⟩

/-- **Change of the longitude.**  Changing the weight of the distinguished vertex changes the
longitude by as many meridians, in any plumbed manifold: the tube is twisted. -/
theorem isPlumbedKnotComplement_twist_iff {Γ' : Plumbing.Graph (s + 1)}
    (hG : Γ.graph = Γ'.graph) (hw : ∀ i, i ≠ v₀ → Γ.weight i = Γ'.weight i) :
    IsPlumbedKnotComplement Γ' v₀ o (U.twist fun _ => Γ'.weight v₀ - Γ.weight v₀) ↔
      IsPlumbedKnotComplement Γ v₀ o U := by
  have hn : ∀ (k : ℤ) (t : ℝ) (w : ℂ), ‖Complex.exp (k * (t : ℂ) * Complex.I) * w‖ = ‖w‖ := by
    intro k t w
    rw [norm_mul, show (k : ℂ) * (t : ℂ) * Complex.I = ((k * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have key : ∀ {Γ Γ' : Plumbing.Graph (s + 1)} {K : Link (𝓡 3) M 1} {U : Tube K},
      Γ.graph = Γ'.graph → (∀ i, i ≠ v₀ → Γ.weight i = Γ'.weight i) →
      IsPlumbedKnotComplement Γ v₀ o U →
        IsPlumbedKnotComplement Γ' v₀ o (U.twist fun _ => Γ'.weight v₀ - Γ.weight v₀) := by
    rintro Γ Γ' K U hG hw ⟨L, T, φ, ⟨hL, hf⟩, hT, hφ, hU⟩
    set k := Γ'.weight v₀ - Γ.weight v₀
    refine ⟨L, T.twist (Pi.single v₀ k), φ, ⟨hG ▸ hL, fun i => ?_⟩,
      fun i => Tube.twist_preserves _ (hT i), ?_, fun t w hw => ?_⟩
    · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hT, hf]
      rcases eq_or_ne i v₀ with rfl | hi
      · rw [Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne hi, add_zero, hw i hi]
    · have := hφ.of_equiv ((T.twist (Pi.single v₀ k)).sublink (Fin.succAboveEmb v₀))
        (Equiv.refl _) fun i x => by
          change T.twist (Pi.single v₀ k) (v₀.succAbove i) x = T (v₀.succAbove i) x
          obtain ⟨t, w⟩ := x
          rw [Tube.twist_apply, Pi.single_eq_of_ne (Fin.succAbove_ne v₀ i)]
          simp
      simpa using this
    · rw [Tube.twist_apply, Tube.twist_apply, Pi.single_eq_same]
      exact hU t _ (by rwa [hn])
  refine ⟨fun h => ?_, key hG hw⟩
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := key hG.symm (fun i hi => (hw i hi).symm) h
  refine ⟨L, T, φ, hL, hT, hφ, fun t w hw => ?_⟩
  rw [← hU t w hw, Tube.twist_apply, Tube.twist_apply, ← mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

/-- For a leaf the change of its weight `m` to `m'` adds `m' - m` meridians to the longitude. -/
theorem isPlumbedKnotComplement_attachChain_iff {Γ : Plumbing.Graph s} {v : Fin s} (m m' : ℤ) :
    IsPlumbedKnotComplement (Γ.attachChain v ![m']) (Fin.last s) o (U.twist fun _ => m' - m) ↔
      IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s) o U := by
  have hl : ∀ m : ℤ, (Γ.attachChain v ![m]).weight (Fin.last s) = m := fun m =>
    Plumbing.Graph.weight_attachChain_natAdd (Γ := Γ) (v := v) (k := ![m]) 0
  have h := isPlumbedKnotComplement_twist_iff (o := o) (U := U) (v₀ := Fin.last s)
    (Γ := Γ.attachChain v ![m]) (Γ' := Γ.attachChain v ![m']) rfl fun i hi => by
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast i =>
        exact (Plumbing.Graph.weight_attachChain_castAdd ..).trans
          (Plumbing.Graph.weight_attachChain_castAdd ..).symm
  rwa [hl, hl] at h

end General

section Sphere

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Tube K}

/-- **The knots of the 3-sphere from plumbings.**  A knot has a tube that cuts out the knot
complement of the tree exactly when it is the plumbed knot of the tree. -/
theorem exists_isPlumbedKnotComplement_iff :
    (∃ U : Tube K, IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U) ↔
      Plumbing.IsPlumbedKnot Γ v₀ K :=
  ⟨fun ⟨_, h⟩ => h.isPlumbedKnot, exists_isPlumbedKnotComplement⟩

/-- **The graph framing in the 3-sphere.**  The framing number is the determinant of the linking
matrix of the tree, divided by that of the tree without the distinguished vertex. -/
theorem IsPlumbedKnotComplement.det_eq
    (h : IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U) :
    Γ.linkingMatrix.det = (Γ.deleteVertex v₀).linkingMatrix.det *
      (U.corePair 0).sphereLinkingNumber 0 1 := by
  classical
  obtain ⟨β, hβ1, hβ⟩ := h.exists_mulVec_eq_single
  have h1 := congrArg (fun x => (Γ.linkingMatrix.adjugate *ᵥ x) v₀) hβ
  have h2 : Γ.linkingMatrix.submatrix v₀.succAbove v₀.succAbove =
      (Γ.deleteVertex v₀).linkingMatrix := by
    ext i j
    simp [Plumbing.Graph.linkingMatrix, Plumbing.Graph.deleteVertex]
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, hβ1,
    smul_eq_mul, mul_one, mulVec_single, col_apply,
    adjugate_fin_succ_eq_det_submatrix, h2] at h1
  rw [h1, ← two_mul, pow_mul]
  simp

/-- **The Seifert framing.**  For a leaf of weight `m` at the vertex `v` the Seifert longitude is the
blackboard one and `m - n` meridians, for the framing number `n`. -/
theorem IsPlumbedKnotComplement.isSeifertFraming {Γ : Plumbing.Graph s} {v : Fin s} {m : ℤ}
    (h : IsPlumbedKnotComplement (Γ.attachChain v ![m]) (Fin.last s)
      (Manifold.sphereOrientation 3) U) (hdet : Γ.linkingMatrix.det ≠ 0) :
    Γ.IsSeifertFraming v (m - (U.corePair 0).sphereLinkingNumber 0 1) := by
  have hu : IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
    rw [isUnit_iff_ne_zero, show (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det =
      ((Γ.linkingMatrix.det : ℤ) : ℚ) from ((Int.castRingHom ℚ).map_det Γ.linkingMatrix).symm]
    exact Int.cast_ne_zero.2 hdet
  refine Γ.isSeifertFraming_iff.2
    ⟨(Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single v 1, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  · rw [h.framing_eq hdet]
    simp [mulVec_single]

/-! ### The unknot -/

/-- **The source's left diagram of the unknot.**  A tube of an unknot cuts out the complement of a
single vertex exactly when it preserves the orientation and is framed by the weight `p`. -/
theorem isPlumbedKnotComplement_point_iff (hK : K.IsotopicB unknot.toSphere) (p : ℤ) :
    IsPlumbedKnotComplement ⟨⊥, fun _ : Fin 1 => p⟩ 0 (Manifold.sphereOrientation 3) U ↔
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (U.corePair 0).sphereLinkingNumber 0 1 = p := by
  refine ⟨fun h => ⟨h.preservesOrientation, ?_⟩, fun ⟨hU, hf⟩ =>
    isPlumbedKnotComplement_iff.2
      ⟨K, U, id, isKnotPresentation_id hK hU hf, fun _ _ _ => rfl⟩⟩
  have h1 := h.det_eq
  simpa [Plumbing.Graph.linkingMatrix] using h1.symm

/-- **The source's right diagram of the unknot.**  The vertex of weight `p - 1` joined to one of
weight `-1` is an unknot of the 3-sphere, framed by `p`. -/
theorem isPlumbedKnotComplement_edge (p : ℤ) :
    (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      K.IsotopicB unknot.toSphere ∧ IsPlumbedKnotComplement
        ⟨SimpleGraph.starGraph 0, ![p - 1, -1]⟩ 0 (Manifold.sphereOrientation 3) U) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      IsPlumbedKnotComplement ⟨SimpleGraph.starGraph 0, ![p - 1, -1]⟩ 0
        (Manifold.sphereOrientation 3) U → (U.corePair 0).sphereLinkingNumber 0 1 = p := by
  refine ⟨?_, fun K U h => ?_⟩
  · obtain ⟨U, hU⟩ :=
      exists_isPlumbedKnotComplement (Plumbing.isPlumbedKnot_edgeGraph_neg_one (p - 1))
    exact ⟨_, U, Plumbing.complexHopf_component_one_isotopic_unknot, hU⟩
  · have h1 := h.det_eq
    simp [Matrix.det_fin_two, Plumbing.Graph.linkingMatrix, Plumbing.Graph.deleteVertex] at h1
    exact h1.symm

/-- Next to a vertex of weight other than `1` and `-1` no knot of the 3-sphere has this knot
complement. -/
theorem not_isPlumbedKnotComplement_edge (p : ℤ) {m : ℤ} (hm : m ≠ 1) (hm' : m ≠ -1) :
    ¬ IsPlumbedKnotComplement ⟨SimpleGraph.starGraph 0, ![p, m]⟩ 0
      (Manifold.sphereOrientation 3) U :=
  fun h => Plumbing.not_isPlumbedKnot_edgeGraph p hm hm' K h.isPlumbedKnot

/-! ### The trefoil and the torus knots -/

/-- The trefoil is not cut out by a tree with two vertices, whatever the tube. -/
theorem not_isPlumbedKnotComplement_trefoil (p m : ℤ) (h : Int.gcd 3 2 = 1)
    (U : Tube (torusKnot 3 2 h)) :
    ¬ IsPlumbedKnotComplement ⟨SimpleGraph.starGraph 0, ![p, m]⟩ 0
      (Manifold.sphereOrientation 3) U :=
  fun hU => Plumbing.not_isPlumbedKnot_edgeGraph_trefoil p m h hU.isPlumbedKnot

/-- **The source's trefoil.**  The leaf of weight `p` at the centre of `-1; -2, -3` is the trefoil,
with a longitude that has the linking number `p + 6` with it. -/
theorem isPlumbedKnotComplement_trefoil (p : ℤ) (h : Int.gcd (2 : ℕ) (3 : ℕ) = 1) :
    (∃ U : Tube (torusKnot (2 : ℕ) (3 : ℕ) h), IsPlumbedKnotComplement
      ((Plumbing.twoLegStar ![-2] ![-3]).attachChain (Plumbing.starCentre 0 0) ![p]) (Fin.last 3)
        (Manifold.sphereOrientation 3) U) ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      IsPlumbedKnotComplement
        ((Plumbing.twoLegStar ![-2] ![-3]).attachChain (Plumbing.starCentre 0 0) ![p]) (Fin.last 3)
          (Manifold.sphereOrientation 3) U → (U.corePair 0).sphereLinkingNumber 0 1 = p + 6 := by
  have hM : (Plumbing.twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).linkingMatrix =
      !![-1, 1, 1; 1, -2, 0; 1, 0, -3] := by
    ext i j
    simp only [Plumbing.Graph.linkingMatrix, Matrix.of_apply, Plumbing.twoLegStar,
      Plumbing.Graph.attachChain, SimpleGraph.sup_adj, SimpleGraph.map_adj, SimpleGraph.edge_adj,
      SimpleGraph.bot_adj, SimpleGraph.pathGraph_adj, false_and, false_or, exists_false]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨?_, fun K U hU => ?_⟩
  · obtain ⟨U, hU⟩ := exists_isPlumbedKnotComplement (Plumbing.isPlumbedKnot_trefoil h)
    exact ⟨_, (isPlumbedKnotComplement_attachChain_iff 0 p).2 hU⟩
  · have h1 := hU.isSeifertFraming (by rw [hM]; decide)
    have h2 : (Plumbing.twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).IsSeifertFraming
        (Plumbing.starCentre 0 0) (-6) :=
      (Plumbing.Graph.isSeifertFraming_iff _).2 ⟨![-6, -3, -2], by
        rw [hM, show Plumbing.starCentre 0 0 = (0 : Fin 3) from rfl]
        funext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num, rfl⟩
    have h3 := h1.unique _ h2
    have h4 : ((U.corePair 0).sphereLinkingNumber 0 1 : ℚ) = ((p + 6 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h4

/-- **The torus knots.**  The source's graph of the torus knot `T(a, b)`, with weight `-a b` at the
distinguished vertex, has the Seifert longitude as graph longitude. -/
theorem exists_isPlumbedKnotComplement_twoLegGraph {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ)
      (h : Plumbing.IsTorusKnotLegs a b k₁ k₂) (U : Tube (torusKnot a b hab)),
      (U.corePair 0).sphereLinkingNumber 0 1 = 0 ∧
        IsPlumbedKnotComplement (Plumbing.twoLegGraph h) (Fin.last _)
          (Manifold.sphereOrientation 3) U := by
  obtain ⟨l₁, l₂, k₁, k₂, h, -, U, hU, hK⟩ := exists_isPlumbedKnotComplement_torusKnot ha hb hab
  refine ⟨l₁, l₂, k₁, k₂, h, _, ?_,
    (isPlumbedKnotComplement_attachChain_iff 0 (-((a : ℤ) * b))).2 hK⟩
  rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hK.preservesOrientation, hU]
  ring

end Sphere

end FurtherTheory
