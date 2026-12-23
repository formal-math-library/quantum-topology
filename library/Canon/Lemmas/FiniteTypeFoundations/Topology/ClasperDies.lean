/-
Classes away from a clasper which die keep dying after its surgery.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.YkSurgeryKernel

/-!
# Surgery along a clasper and classes away from it

Off the cores of the framed link of a connected clasper with a node and without disk-leaves, and
off a compact part of the manifold of the clasper, a class which dies winds about no component at
a node.  So it is a sum of meridians at leaves, each up to sign the parallel of a component at a
node, and it dies after the surgery.

## Main results

* `FiniteTypeFoundations.exists_compact_dies_regluing`.
-/

open Set Metric Topology TopManifold AlgebraicTopology SingularHomology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {oX : Manifold.Orientation (𝓡 3) X}

/-- **A class away from a compact part of a clasper which dies in the space dies in the result
of the surgery**, wherever the manifold of the clasper is placed. -/
theorem exists_compact_dies_regluing {G : GraphClasper oX (∅ : Set X)}
    (hconn : IsConnected G.carrier) (hA : G.IsAllowable) {U : Set X}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → X} (hκG : G.IsSurgeryTube U κ) :
    ∃ K : Set X, IsCompact K ∧ GraphClasper.tubeCores κ ⊆ K ∧
      ∀ {M R : Type} [TopologicalSpace M] [TopologicalSpace R], IsTopologicalManifold 3 M →
        ∀ {j : X → M}, IsOpenEmbedding j →
        ∀ {φ : M → R} {ν : Fin G.numEdges × Bool → ℝ × ℂ → R},
          IsTopologicalRegluing (fun i => j ∘ κ i) φ ν →
        ∀ {D : Type} [TopologicalSpace D] (w : C(D, M)), (∀ z, w z ∉ j '' K) →
        ∀ u : integralH1 D, integralH1.map w u = 0 →
        ∀ Φ : C(D, R), (∀ z, Φ z = φ (w z)) → integralH1.map Φ u = 0 := by
  classical
  have hn : 0 < G.numNodes := Nat.pos_of_ne_zero fun h0 =>
    GraphClasper.not_isAllowable_of_numNodes_eq_zero h0 hconn.nonempty hA
  have hd := hA.1
  have hκ := hκG.isFramedTubes
  obtain ⟨ends, twist, χ, hat, -, hκχ⟩ := hκG
  have hcon := hat.connected_incidenceGraph hconn
  let S : Fin G.numNodes × Fin 3 → Set X := fun p =>
    (fun r => χ (Sum.inr (Sum.inr p.1)) (slotRot p.2 r)) '' windingSupport
  have hS : ∀ p, IsCompact (S p) := fun p => (exists_nodeWinding_compact hat p.1 p.2).1
  refine ⟨GraphClasper.tubeCores κ ∪ ⋃ p, S p,
    (isCompact_tubeCores_of_isFramedTubes hκ).union (isCompact_iUnion hS), subset_union_left,
    fun {M R} _ _ hM {j} hj {φ ν} hreg {D} _ w hw u hu Φ hΦ => ?_⟩
  have := hM.t2Space
  let a : Fin G.numEdges × Bool → ℝ × ℂ → M := fun i => j ∘ κ i
  have ha : ∀ x t (v : ℂ), ‖v‖ ≤ 1 →
      a (ends x) (t, v) = j (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, v)))) :=
    fun x t v hv => congrArg j (hκχ x t v hv)
  have hac : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) := fun i =>
    hj.continuous.comp_continuousOn (hκ.2.1 i).continuousOn
  have hainj : ∀ i i', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a i q = a i' q' ↔ i = i' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun i i' q hq q' hq' => ⟨fun e => (hκ.2.2.2 i i' q hq q' hq').1 (hj.injective e),
      fun e => congrArg j ((hκ.2.2.2 i i' q hq q' hq').2 e)⟩
  have hball : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  have hc0 : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := fun i =>
    (hac i).mono hball
  have hinj0 := fun i i' q (hq : q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) q'
    (hq' : q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) => hainj i i' q (hball hq) q' (hball hq')
  obtain ⟨mer, par, hmer, hpar, hm, hp⟩ := exists_tubeLoops hac hainj
  obtain ⟨d, hd', hdd, hda, hL, hdL, hLd⟩ := exists_tubeFamily hM hc0 hinj0
  let Ψ : C(↥(GraphClasper.tubeCores a)ᶜ, R) := ⟨fun p => φ p, hreg.1.continuous⟩
  have hwC : ∀ z, w z ∈ (GraphClasper.tubeCores a)ᶜ := fun z hz => by
    rw [GraphClasper.tubeCores_comp] at hz
    exact hw z (image_mono subset_union_left hz)
  let w₀ : C(D, ↥(GraphClasper.tubeCores a)ᶜ) :=
    ⟨fun z => ⟨w z, hwC z⟩, w.continuous.subtype_mk _⟩
  let incl : C(↥(GraphClasper.tubeCores a)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : integralH1.map incl (integralH1.map w₀ u) = 0 := by
    rw [← integralH1.map_comp_apply]
    exact hu
  choose W hW1 hWm hWp using fun p => exists_windings hj hat ha hm hp p
  have hWu : ∀ p, integralH1.map (W p) (integralH1.map w₀ u) = 0 := fun p => by
    rw [← integralH1.map_comp_apply, show (W p).comp w₀ = ContinuousMap.const _ 1 from
      ContinuousMap.ext fun z => hW1 p _ fun hz => hw z
        (image_mono (subset_union_of_subset_right (subset_iUnion S p) _) hz),
      integralH1.map_const]
    rfl
  have hpar0 : ∀ i, integralH1.map Ψ (circuit (par i)) = 0 := fun i => by
    rw [map_circuit]
    exact hreg.circuit_parallel_eq_zero Ψ (fun _ => rfl) i _ (hpar i)
  -- the class is a sum of meridians
  let up : C(M, (univ : Set M)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  obtain ⟨n, hn'⟩ : ∃ n : Fin G.numEdges × Bool → ℤ,
      integralH1.map w₀ u = ∑ i, n i • circuit (mer i) :=
    exists_eq_sum_meridians isOpen_univ hL hd' hdd (fun i => subset_univ _) hdL hLd
      (compl_eq_univ_sdiff _) (mapsTo_univ id _) mer
      (fun i z => (hmer i z).trans (by rw [← Circle.exp_zero, hda])) _ (by
        show integralH1.map (up.comp incl) _ = 0
        rw [integralH1.map_comp_apply, hincl, map_zero])
  rw [show Φ = Ψ.comp w₀ from ContinuousMap.ext hΦ, integralH1.map_comp_apply, hn', map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨x, rfl⟩ := ends.surjective i
  rw [map_zsmul]
  rcases x with l | e | p
  · obtain ⟨q, hq⟩ : ∃ p, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1 := by
      obtain ⟨v, k, e⟩ := exists_node_of_connected_incidenceGraph hcon hd hn l
        (y := ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2)) (by simp) fun e => by
          have h := congrArg (fun y => (ends y).2) e
          simp only [Equiv.apply_symm_apply] at h
          cases hb : (ends (Sum.inl l)).2 <;> simp [hb] at h
      exact ⟨(v, k), by rw [← e]; simp⟩
    obtain ⟨ε, hε, e⟩ :=
      exists_parallel_eq_meridian hj hat ha hm hp hM hd hc0 hinj0 hmer q l hq
    have e1 := congrArg (integralH1.map Ψ) e
    rw [hpar0, map_zsmul] at e1
    rw [← one_zsmul (integralH1.map Ψ (circuit (mer (ends (Sum.inl l))))), ← hε, mul_zsmul, ← e1,
      zsmul_zero]
    exact zsmul_zero _
  · exact (hd ▸ e).elim0
  · have e1 := congrArg (integralH1.map (W p)) hn'
    rw [hWu, map_sum, Finset.sum_eq_single (ends (Sum.inr (Sum.inr p)))] at e1
    · rw [map_zsmul, hWm, if_pos rfl, one_zsmul] at e1
      rw [eq_zero_of_zsmul_circuit_eq_zero e1.symm, zero_zsmul]
    · intro i _ hi
      obtain ⟨y, rfl⟩ := ends.surjective i
      rw [map_zsmul, hWm, if_neg fun e => hi (congrArg ends e), zero_zsmul]
      exact zsmul_zero _
    · exact fun h => absurd (Finset.mem_univ _) h

end FiniteTypeFoundations

end
