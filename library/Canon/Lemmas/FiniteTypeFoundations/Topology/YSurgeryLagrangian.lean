/-
Surgery along a Y-graph keeps a cobordism Lagrangian.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.NodeCircle
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeFirstHomology
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries

/-!
# Surgery along a Y-graph and the Lagrangian conditions

Off the cores of the six solid tori of a Y-graph the classes of the boundary have winding zero
about the components at the node.  The parallel of such a component is a meridian of the
component at its leaf, and the parallel of a component at a leaf winds once about the component
at the node.  So in the result the meridians at the leaves die, those at the node come from the
boundary, and both Lagrangian conditions survive.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.surjective_map`: the complement of the cores
  carries the first homology of the reglued space.
* `FiniteTypeFoundations.Cobordism.IsYGraphSurgery.isLagrangian`.
-/

open Set Metric Topology TopManifold AlgebraicTopology SingularHomology Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {ι M R : Type} [TopologicalSpace M] [TopologicalSpace R]

/-- The closed unit disc without its centre. -/
abbrev PuncturedClosedDisc : Type :=
  {v : ℂ // v ∈ closedBall (0 : ℂ) 1 ∧ v ≠ 0}

/-- A solid torus, periodic in the angle, as a map of the circle times the closed disc. -/
theorem exists_closedTubeMap {a : ℝ × ℂ → M}
    (hc : ContinuousOn a ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hper : ∀ (t t' : ℝ) (v : ℂ), ‖v‖ ≤ 1 →
      Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) →
      a (t, v) = a (t', v)) :
    ∃ b : C(Circle × closedBall (0 : ℂ) 1, M), ∀ t v, b (Circle.exp t, v) = a (t, (v : ℂ)) := by
  let b : Circle × closedBall (0 : ℂ) 1 → M := fun p => a ((p.1 : ℂ).arg, p.2)
  have hb : ∀ t v, b (Circle.exp t, v) = a (t, (v : ℂ)) := fun t v =>
    hper _ t v (mem_closedBall_zero_iff.1 v.2) ((exp_arg_eq _).trans (Circle.coe_exp t))
  have hQ : IsOpenQuotientMap
      (Prod.map Circle.exp (id : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1)) :=
    IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      IsOpenQuotientMap.id
  refine ⟨⟨b, hQ.isQuotientMap.continuous_iff.2 ?_⟩, hb⟩
  exact (hc.comp_continuous (f := fun q : ℝ × closedBall (0 : ℂ) 1 => (q.1, (q.2 : ℂ)))
    (by fun_prop) fun q => ⟨trivial, q.2.2⟩).congr fun q => (hb q.1 q.2).symm

/-- Disjoint open solid tori in a manifold, as open embeddings of the circle times the disc, with
their cores. -/
theorem exists_tubeFamily (hM : IsTopologicalManifold 3 M) {a : ι → ℝ × ℂ → M}
    (hc : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    ∃ d : ι → Circle × ball (0 : ℂ) 1 → M, (∀ x, IsOpenEmbedding (d x)) ∧
      Pairwise (Function.onFun Disjoint fun x => range (d x)) ∧
      (∀ x t v, d x (Circle.exp t, v) = a x (t, (v : ℂ))) ∧
      (∀ x, IsClosed (range fun t : ℝ => a x (t, 0))) ∧
      (∀ x p, d x p ∈ (range fun t : ℝ => a x (t, 0)) ↔ (p.2 : ℂ) = 0) ∧
      ∀ x, (range fun t : ℝ => a x (t, 0)) ⊆ range (d x) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have := hM.t2Space
  obtain ⟨k, hk, -, hka⟩ := exists_coreEmbedding hM hc hinj
  let o : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  have hslice : ∀ x, IsOpenEmbedding (Prod.mk x : Circle × ball (0 : ℂ) 1 → NewTori ι) := fun x =>
    .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.mk_inj.1 h).2)
      fun S hS => by
        rw [show Prod.mk x '' S = {x} ×ˢ S from singleton_prod.symm]
        exact (isOpen_discrete _).prod hS
  have hcore : ∀ x, (range fun t : ℝ => a x (t, 0)) = range fun z => k (x, z, o) := fun x => by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, hka x t o⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, (hka x t o).symm⟩
  refine ⟨fun x p => k (x, p), fun x => hk.comp (hslice x), fun x y hxy => disjoint_left.2 ?_,
    fun x t v => hka x t v, fun x => ?_, fun x p => ?_, fun x => ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    exact hxy (congrArg Prod.fst (hk.injective e)).symm
  · rw [hcore]
    exact (isCompact_range (hk.continuous.comp (by fun_prop))).isClosed
  · rw [hcore]
    constructor
    · rintro ⟨z, e⟩
      rw [← congrArg Prod.snd (congrArg Prod.snd (hk.injective e))]
    · intro h0
      exact ⟨p.1, congrArg k (Prod.ext rfl (Prod.ext rfl (Subtype.ext h0.symm)))⟩
  · rw [hcore]
    rintro _ ⟨z, rfl⟩
    exact mem_range_self _

/-- **The complement of the cores carries the first homology of the reglued space.** -/
theorem IsTopologicalRegluing.surjective_map [Finite ι] (hR : IsTopologicalManifold 3 R)
    {a : ι → ℝ × ℂ → M} {φ : M → R} {ν : ι → ℝ × ℂ → R} (h : IsTopologicalRegluing a φ ν)
    (ha : ∀ x t (v : ℂ), ‖v‖ < 1 → v ≠ 0 → a x (t, v) ∈ (GraphClasper.tubeCores a)ᶜ)
    (Ψ : C(↥(GraphClasper.tubeCores a)ᶜ, R)) (hΨ : ∀ p, Ψ p = φ p) :
    Function.Surjective (integralH1.map Ψ) := by
  obtain ⟨hemb, ⟨hc, hinj⟩, hnc, hcov, hglue⟩ := h
  obtain ⟨d, hd, hdd, hdν, hL, hdL, hLd⟩ := exists_tubeFamily hR (fun x => (hc x).1) hinj
  set A : Set R := φ '' (GraphClasper.tubeCores a)ᶜ with hA
  have hA' : A = univ \ ⋃ x, range fun t : ℝ => ν x (t, 0) := by
    refine Subset.antisymm (fun y hy => ⟨trivial, fun hm => ?_⟩) fun y hy => ?_
    · obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hm
      exact hnc x t hy
    · rcases hcov.ge (mem_univ y) with h | h
      · exact h
      obtain ⟨x, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      have hw0 : w ≠ 0 := fun h0 => hy.2 (mem_iUnion.2 ⟨x, s, h0 ▸ rfl⟩)
      have hr : ‖w‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
      refine ⟨a x (w.arg, (‖w‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)),
        ha x _ _ ?_ ?_, ?_⟩
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg w)]
        exact hr.2
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _)
      · rw [hglue x w.arg (-s) ‖w‖ hr, neg_neg, Complex.norm_mul_exp_arg_mul_I]
  have hrange : range ((GraphClasper.tubeCores a)ᶜ.domRestrict φ) = A := Set.range_domRestrict φ _
  let e := hemb.isEmbedding.toHomeomorph
  let g : C(A, ↥(GraphClasper.tubeCores a)ᶜ) := ⟨fun y => e.symm ⟨y.1, hrange.symm ▸ y.2⟩,
    e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let val : C((univ : Set R), R) := ⟨Subtype.val, continuous_subtype_val⟩
  have hg : Ψ.comp g = val.comp (restrictPair (ContinuousMap.id R) (mapsTo_univ id A)) :=
    ContinuousMap.ext fun y =>
      (hΨ (g y)).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hrange.symm ▸ y.2⟩))
  intro x
  let up : C(R, (univ : Set R)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  obtain ⟨y, hy⟩ := surjective_incl_compl_cores isOpen_univ hL hd hdd
    (fun x => subset_univ _) hdL hLd hA' (mapsTo_univ id A) (integralH1.map up x)
  refine ⟨integralH1.map g y, ?_⟩
  rw [← integralH1.map_comp_apply, hg, integralH1.map_comp_apply, hy,
    ← integralH1.map_comp_apply]
  have : val.comp up = ContinuousMap.id R := rfl
  rw [this, integralH1.map_id, LinearMap.id_apply]

/-- A parallel of a reglued solid torus dies in the reglued space. -/
theorem IsTopologicalRegluing.circuit_parallel_eq_zero {a : ι → ℝ × ℂ → M} {φ : M → R}
    {ν : ι → ℝ × ℂ → R} (h : IsTopologicalRegluing a φ ν)
    (Ψ : C(↥(GraphClasper.tubeCores a)ᶜ, R)) (hΨ : ∀ p, Ψ p = φ p) (x : ι)
    (ℓ : C(Circle, ↥(GraphClasper.tubeCores a)ᶜ))
    (hℓ : ∀ θ : ℝ, (ℓ (Circle.exp θ) : M) = a x (θ, 1 / 2)) :
    circuit (Ψ.comp ℓ) = 0 := by
  obtain ⟨-, ⟨hc, -⟩, -, -, hglue⟩ := h
  let D : C(ball (0 : ℂ) 1, R) := ⟨fun v => ν x (0, v),
    (hc x).1.comp_continuous (by fun_prop) fun v => ⟨trivial, v.2⟩⟩
  have hD : Ψ.comp ℓ = D.comp halfCircle := ContinuousMap.ext fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    show Ψ (ℓ (Circle.exp θ)) = ν x (0, (1 / 2 : ℂ) * Circle.exp θ)
    rw [hΨ, hℓ, Circle.coe_exp]
    have := hglue x θ 0 (1 / 2) (by norm_num)
    simpa using this
  have hh : circuit halfCircle = 0 := by
    refine circuit_eq_zero ⟨0, mem_ball_self one_pos⟩ ⟨⟨⟨fun q =>
      ⟨(1 - (q.1 : ℝ)) • (halfCircle q.2 : ℂ), ?_⟩, ?_⟩, fun z => Subtype.ext (by simp),
      fun z => Subtype.ext (by simp)⟩⟩
    · have h1 := (convex_ball (0 : ℂ) 1) (halfCircle q.2).2 (mem_ball_self one_pos)
        (show (0 : ℝ) ≤ 1 - q.1 by linarith [q.1.2.2]) q.1.2.1 (by ring)
      simpa using h1
    · exact Continuous.subtype_mk (by fun_prop) _
  rw [hD, ← map_circuit, hh, map_zero]

/-- In a Y-graph every component at the node is clasped with a component at a leaf, and every
component at a leaf with one at the node. -/
theorem exists_partners {nl nd nn ne : ℕ}
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : nn = 1) (hl : nl = 3) :
    (∀ l, ∃ p, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1) ∧
      ∀ p, ∃ l, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1 := by
  classical
  have h1 : ∀ l, ∃ p, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1 := fun l => by
    set y := ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) with hy
    have hy1 : (ends y).1 = (ends (Sum.inl l)).1 := by simp [hy]
    have hy2 : y ≠ Sum.inl l := fun e => by
      have h : ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) = ends (Sum.inl l) := by
        conv_rhs => rw [← e, hy, Equiv.apply_symm_apply]
      have h' := congrArg Prod.snd h
      cases hb : (ends (Sum.inl l)).2 <;> simp [hb] at h'
    obtain ⟨v, k, hvk⟩ := exists_node_of_connected_incidenceGraph hcon hd (by omega) l hy1 hy2
    exact ⟨(v, k), by rw [← hy1, hvk]⟩
  choose F hF using h1
  have hinj : Function.Injective F := fun l l' e => by
    have key : ∀ m, ends (Sum.inl m) =
        ((ends (Sum.inr (Sum.inr (F m)))).1, !(ends (Sum.inr (Sum.inr (F m)))).2) := fun m =>
      (ne_and_edge_eq_iff ends _ _).1 ⟨by simp, hF m⟩
    exact Sum.inl_injective (ends.injective (by rw [key, key, e]))
  have hsurj : Function.Surjective F :=
    ((Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, by simp [hl, hn]⟩).2
  exact ⟨fun l => ⟨F l, hF l⟩, fun p => (hsurj p).elim fun l e => ⟨l, e ▸ hF l⟩⟩

/-- The sweep at a node of a clasper in an open part, in the complement of the cores at the leaves:
the inner parallel of the component at the node is a meridian of the component at its leaf, run
one way or the other. -/
theorem exists_sweep [T2Space M] {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {oX : Manifold.Orientation (𝓡 3) X} {j : X → M} (hj : IsOpenEmbedding j)
    {nl nd nn ne : ℕ} {γ : Set X} {leaf : Fin nl → Set X}
    {diskLeaf : Fin nd → Set X} {node : Fin nn → Set X} {edge : Fin ne → Set X}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → X}
    (h : IsAtlas oX γ leaf diskLeaf node edge ends twist χ)
    (p : Fin nn × Fin 3) (l : Fin nl)
    (he : (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1) :
    let tor := fun (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (q : ℝ × ℂ) =>
      j (χ (endConstituent x) (slotRot (endSlot x) (stdTube q)))
    ∃ lam mu : C(Circle, ↥(⋃ m : Fin nl, range fun t : ℝ => tor (Sum.inl m) (t, 0))ᶜ),
      (∀ z : Circle, (lam z : M) = tor (Sum.inr (Sum.inr p)) ((z : ℂ).arg, -1)) ∧
      ((∀ z : Circle, (mu z : M) = tor (Sum.inl l) (0, z)) ∨
        ∀ z : Circle, (mu z : M) = tor (Sum.inl l) (0, (z⁻¹ : Circle))) ∧
      lam.Homotopic mu := by
  intro tor
  classical
  obtain ⟨c, e, L, T, hT, -⟩ := h.exists_tube isDiscCompression_discCompress
  have hT' : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
      ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
    intro j x t w hj hw
    rw [hT, hj, Equiv.symm_apply_apply]
    exact placeTube_of_norm_le_one χ isDiscCompression_discCompress x t hw
  let S : Finset (Fin c) := Finset.univ.filter fun j => ∃ m, e j = ends (Sum.inl m)
  obtain ⟨v, k⟩ := p
  obtain ⟨lam, mu, hlam, hmu, hhom⟩ :=
    h.exists_homotopic_parallel_meridian T e hT' v k S fun j hj => (Finset.mem_filter.1 hj).2
  have hpartner : ((ends (Sum.inr (Sum.inr (v, k)))).1,
      !(ends (Sum.inr (Sum.inr (v, k)))).2) = ends (Sum.inl l) :=
    ((ne_and_edge_eq_iff ends _ _).1 ⟨by simp, he⟩).symm
  let J : C(L.complementOf S, ↥(⋃ m : Fin nl, range fun t : ℝ => tor (Sum.inl m) (t, 0))ᶜ) :=
    ⟨fun w => ⟨j w, fun hw => by
      obtain ⟨m, t, hmt⟩ := mem_iUnion.1 hw
      refine (L.mem_complementOf S w.1).1 w.2 (e.symm (ends (Sum.inl m)))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, m, e.apply_symm_apply _⟩) t ?_
      rw [← T.core, hT' _ _ t 0 (e.apply_symm_apply _) (by simp)]
      exact hj.injective hmt⟩,
      (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨J.comp lam, J.comp mu, fun z => ?_, ?_, (ContinuousMap.Homotopic.refl J).comp hhom⟩
  · show j (lam z : X) = _
    rw [hlam, hT' _ _ _ _ (e.apply_symm_apply _) (by simp)]
  · rw [hpartner] at hmu
    refine hmu.imp (fun hm z => ?_) fun hm z => ?_
    · show j (mu z : X) = _
      rw [hm, hT' _ _ _ _ (e.apply_symm_apply _) (Circle.norm_coe z).le]
    · show j (mu z : X) = _
      rw [hm, hT' _ _ _ _ (e.apply_symm_apply _) (Circle.norm_coe (z⁻¹)).le]

/-- Meridians and parallels of framed solid tori in the complement of their cores, at the radii
one half and one. -/
theorem exists_tubeLoops {a : ι → ℝ × ℂ → M}
    (hc : ∀ x, ContinuousOn (a x) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a x q = a x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    ∃ mer par : ι → C(Circle, ↥(GraphClasper.tubeCores a)ᶜ),
      (∀ x z, (mer x z : M) = a x (0, halfCircle z)) ∧
      (∀ x (θ : ℝ), (par x (Circle.exp θ) : M) = a x (θ, 1 / 2)) ∧
      (∀ x, ∃ ℓ, circuit (mer x) = circuit ℓ ∧ ∀ z : Circle, (ℓ z : M) = a x (0, z)) ∧
      ∀ x (w : ℂ), w = 1 ∨ w = -1 →
        ∃ ℓ, circuit (par x) = circuit ℓ ∧ ∀ z : Circle, (ℓ z : M) = a x ((z : ℂ).arg, w) := by
  choose b hb using fun x => exists_closedTubeMap (hc x) fun t t' v hv e =>
    (hinj x x _ ⟨trivial, mem_closedBall_zero_iff.2 hv⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv⟩).2 ⟨rfl, rfl, e⟩
  let pt : ι → C(Circle × PuncturedClosedDisc, ↥(GraphClasper.tubeCores a)ᶜ) := fun x =>
    ⟨fun q => ⟨b x (q.1, ⟨q.2.1, q.2.2.1⟩), fun hmem => by
        obtain ⟨t, ht⟩ := Circle.exp_surjective q.1
        rw [← ht, hb] at hmem
        obtain ⟨y, s, e⟩ := mem_iUnion.1 hmem
        exact q.2.2.2 ((hinj y x _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
          ⟨trivial, q.2.2.1⟩).1 e).2.1.symm⟩,
      ((b x).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hpt : ∀ x t (v : PuncturedClosedDisc),
      (pt x (Circle.exp t, v) : M) = a x (t, (v : ℂ)) := fun x t v => hb x t ⟨v.1, v.2.1⟩
  have hcirc : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 ∧ (z : ℂ) ≠ 0 := fun z =>
    ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe z).le, z.coe_ne_zero⟩
  have hrad : ∀ (s : I) (z : Circle), (((1 + (s : ℝ)) / 2 : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 ∧
      (((1 + (s : ℝ)) / 2 : ℝ) : ℂ) * z ≠ 0 := fun s z =>
    ⟨by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [s.2.1])]
      linarith [s.2.2],
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [s.2.1])) z.coe_ne_zero⟩
  let eM : C(Circle, Circle × PuncturedClosedDisc) :=
    ⟨fun z => (1, ⟨halfCircle z, ball_subset_closedBall (halfCircle z).2, halfCircle_ne_zero z⟩),
      continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  let eM1 : C(Circle, Circle × PuncturedClosedDisc) := ⟨fun z => (1, ⟨z, hcirc z⟩),
    continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩
  let eP : C(Circle, Circle × PuncturedClosedDisc) :=
    ⟨fun z => (z, ⟨1 / 2, by rw [mem_closedBall_zero_iff]; norm_num, by norm_num⟩), by fun_prop⟩
  let eP1 : C(Circle, Circle × PuncturedClosedDisc) :=
    ⟨fun z => (z, ⟨1, by simp, one_ne_zero⟩), by fun_prop⟩
  let ePn : C(Circle, Circle × PuncturedClosedDisc) :=
    ⟨fun z => (z, ⟨-1, by simp, by norm_num⟩), by fun_prop⟩
  have hEM : circuit eM = circuit eM1 := circuit_eq_of_homotopic ⟨⟨⟨fun q =>
    (1, ⟨_, hrad q.1 q.2⟩), continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩,
    fun z => Prod.ext rfl (Subtype.ext (by simp [eM, halfCircle])),
    fun z => Prod.ext rfl (Subtype.ext (by norm_num [eM1]))⟩⟩
  have hEP : circuit eP = circuit eP1 := circuit_eq_of_homotopic ⟨⟨⟨fun q => (q.2,
    ⟨_, hrad q.1 1⟩), continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩,
    fun z => Prod.ext rfl (Subtype.ext (by simp [eP])),
    fun z => Prod.ext rfl (Subtype.ext (by norm_num [eP1]))⟩⟩
  have hEN : circuit eP1 = circuit ePn := circuit_eq_of_homotopic ⟨⟨⟨fun q => (q.2,
    ⟨Circle.exp (Real.pi * (q.1 : ℝ)), hcirc _⟩),
    continuous_snd.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩,
    fun z => Prod.ext rfl (Subtype.ext (by simp [eP1])),
    fun z => Prod.ext rfl (Subtype.ext (by simp [ePn, Circle.coe_exp, Complex.exp_pi_mul_I]))⟩⟩
  have harg : ∀ x (z : Circle) (v : PuncturedClosedDisc),
      (pt x (z, v) : M) = a x ((z : ℂ).arg, (v : ℂ)) := fun x z v => by
    conv_lhs => rw [← Circle.exp_arg z, hpt]
  refine ⟨fun x => (pt x).comp eM, fun x => (pt x).comp eP, fun x z => ?_,
    fun x θ => hpt x θ _, fun x => ⟨(pt x).comp eM1, ?_, fun z => ?_⟩, fun x w hw => ?_⟩
  · show (pt x (1, _) : M) = _
    rw [← Circle.exp_zero, hpt]
  · rw [← map_circuit, hEM, map_circuit]
  · show (pt x (1, ⟨z, hcirc z⟩) : M) = _
    rw [← Circle.exp_zero, hpt]
  · rcases hw with rfl | rfl
    · exact ⟨(pt x).comp eP1, by rw [← map_circuit, hEP, map_circuit], fun z => harg x z _⟩
    · exact ⟨(pt x).comp ePn, by rw [← map_circuit, hEP, hEN, map_circuit], fun z => harg x z _⟩

section Clasper

variable [T2Space M] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {oX : Manifold.Orientation (𝓡 3) X} {j : X → M} (hj : IsOpenEmbedding j) {nl nd nn ne : ℕ}
  {γ : Set X} {leaf : Fin nl → Set X}
  {diskLeaf : Fin nd → Set X} {node : Fin nn → Set X}
  {edge : Fin ne → Set X}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → X}
  (hat : IsAtlas oX γ leaf diskLeaf node edge ends twist χ)
  {a : Fin ne × Bool → ℝ × ℂ → M}
  (ha : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
    a (ends x) (t, w) = j (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))))
  {mer par : Fin ne × Bool → C(Circle, ↥(GraphClasper.tubeCores a)ᶜ)}
  (hm : ∀ x, ∃ ℓ, circuit (mer x) = circuit ℓ ∧ ∀ z : Circle, (ℓ z : M) = a x (0, z))
  (hp : ∀ x (w : ℂ), w = 1 ∨ w = -1 →
    ∃ ℓ, circuit (par x) = circuit ℓ ∧ ∀ z : Circle, (ℓ z : M) = a x ((z : ℂ).arg, w))

include hj hat ha hm hp in
/-- **The windings about the components at the nodes**, `1` off a compact part of the piece. -/
theorem exists_windings (p : Fin nn × Fin 3) :
    ∃ W : C(↥(GraphClasper.tubeCores a)ᶜ, Circle),
      (∀ q : ↥(GraphClasper.tubeCores a)ᶜ,
        (q : M) ∉ j '' ((fun r => χ (Sum.inr (Sum.inr p.1)) (slotRot p.2 r)) '' windingSupport) →
          W q = 1) ∧
      (∀ x, integralH1.map W (circuit (mer (ends x))) =
        (if x = Sum.inr (Sum.inr p) then (1 : ℤ) else 0) • circuit (ContinuousMap.id Circle)) ∧
      ∀ x, integralH1.map W (circuit (par (ends x))) =
        (if x ≠ Sum.inr (Sum.inr p) ∧ (ends x).1 = (ends (Sum.inr (Sum.inr p))).1
          then (if twist (ends x).1 then (1 : ℤ) else -1) else 0) •
            circuit (ContinuousMap.id Circle) := by
  obtain ⟨v, k⟩ := p
  obtain ⟨Φ, hΦc, hΦ1, hΦd⟩ := exists_nodeCircle hj hat v k
  let W : C(↥(GraphClasper.tubeCores a)ᶜ, Circle) :=
    ⟨fun q => Φ q, hΦc.comp_continuous continuous_subtype_val fun q hq => by
      obtain ⟨_, ⟨t, rfl⟩, e⟩ := hq
      exact q.2 (mem_iUnion.2 ⟨ends (Sum.inr (Sum.inr (v, k))), t,
        (ha (Sum.inr (Sum.inr (v, k))) t 0 (by simp)).trans e⟩)⟩
  refine ⟨W, fun q hq => hΦ1 _ hq, fun x => ?_, fun x => ?_⟩
  · obtain ⟨ℓ, e, hℓ⟩ := hm (ends x)
    rw [e, map_circuit, circuit_circle, (hΦd x _).1 fun z => ?_]
    exact congrArg Φ ((hℓ z).trans (ha x 0 z (Circle.norm_coe z).le))
  · obtain ⟨ℓ, e, hℓ⟩ := hp (ends x) 1 (Or.inl rfl)
    rw [e, map_circuit, circuit_circle, (hΦd x _).2 fun z => ?_]
    exact congrArg Φ ((hℓ z).trans (ha x _ 1 (by simp)))

include hj hat ha hm hp in
/-- **The parallel of a component at a node is a meridian** of the component at its leaf, run one
way or the other, in the first homology of the complement of all the cores. -/
theorem exists_parallel_eq_meridian (hM : IsTopologicalManifold 3 M) (hd : nd = 0)
    (hac : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hainj : ∀ i i', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, a i q = a i' q' ↔ i = i' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I))
    (hmer : ∀ i z, (mer i z : M) = a i (0, halfCircle z))
    (p : Fin nn × Fin 3) (l : Fin nl)
    (he : (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1) :
    ∃ ε : ℤ, ε * ε = 1 ∧
      circuit (par (ends (Sum.inr (Sum.inr p)))) = ε • circuit (mer (ends (Sum.inl l))) := by
  classical
  obtain ⟨d, hd', hdd, hda, hL, hdL, hLd⟩ := exists_tubeFamily hM hac hainj
  obtain ⟨lam, mu, hlam, hmu, hhom⟩ := exists_sweep hj hat p l he
  let T := (⋃ m : Fin nl, range fun t : ℝ => a (ends (Sum.inl m)) (t, 0))ᶜ
  have hTo : IsOpen T := (isClosed_iUnion_of_finite fun m => hL _).isOpen_compl
  let at' := fun q : Fin nn × Fin 3 => ends (Sum.inr (Sum.inr q))
  have hat' : Function.Injective at' := fun q q' e => by simpa [at'] using e
  have hdT : ∀ q, range (d (at' q)) ⊆ T := fun q y hy hy' => by
    obtain ⟨m, hm'⟩ := mem_iUnion.1 hy'
    exact Set.disjoint_left.1 (hdd fun e => by simp [at'] at e) hy (hLd _ hm')
  have hXT : (GraphClasper.tubeCores a)ᶜ = T \ ⋃ q, range fun t : ℝ => a (at' q) (t, 0) := by
    ext y
    simp only [T, GraphClasper.tubeCores, mem_compl_iff, mem_sdiff, mem_iUnion]
    constructor
    · exact fun hy => ⟨fun ⟨m, hm'⟩ => hy ⟨_, hm'⟩, fun ⟨q, hq⟩ => hy ⟨_, hq⟩⟩
    · rintro ⟨hy1, hy2⟩ ⟨i, hi⟩
      obtain ⟨x, rfl⟩ := ends.surjective i
      rcases x with m | d | q
      · exact hy1 ⟨m, hi⟩
      · exact (hd ▸ d).elim0
      · exact hy2 ⟨q, hi⟩
  let tor := fun (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (q : ℝ × ℂ) =>
    j (χ (endConstituent x) (slotRot (endSlot x) (stdTube q)))
  let J : C(↥(⋃ m : Fin nl, range fun t : ℝ => tor (Sum.inl m) (t, 0))ᶜ, T) :=
    ⟨fun y => ⟨y.1, fun hy' => y.2 (by
      obtain ⟨m, t, e⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨m, t, (ha (Sum.inl m) t 0 (by simp)).symm.trans e⟩)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let toT : C(↥(GraphClasper.tubeCores a)ᶜ, T) :=
    restrictPair (ContinuousMap.id _) fun y hy => (hXT ▸ hy).1
  have h1 : integralH1.map toT (circuit (par (ends (Sum.inr (Sum.inr p))))) =
      circuit (J.comp lam) := by
    obtain ⟨ℓ, e, hℓ⟩ := hp (ends (Sum.inr (Sum.inr p))) (-1) (Or.inr rfl)
    rw [e, map_circuit]
    exact congrArg circuit (ContinuousMap.ext fun z => Subtype.ext
      ((hℓ z).trans ((ha _ _ (-1) (by simp)).trans (hlam z).symm)))
  obtain ⟨ℓ, eℓ, hℓ⟩ := hm (ends (Sum.inl l))
  obtain ⟨ε, hε, h2⟩ : ∃ ε : ℤ, ε * ε = 1 ∧
      circuit (J.comp mu) = ε • integralH1.map toT (circuit (mer (ends (Sum.inl l)))) := by
    rw [eℓ, map_circuit]
    rcases hmu with hmu | hmu
    · refine ⟨1, by norm_num, ?_⟩
      rw [one_zsmul]
      exact congrArg circuit (ContinuousMap.ext fun z => Subtype.ext
        ((hmu z).trans ((ha _ 0 z (Circle.norm_coe z).le).symm.trans (hℓ z).symm)))
    · refine ⟨-1, by norm_num, ?_⟩
      rw [neg_one_zsmul, ← circuit_comp_inv]
      exact congrArg circuit (ContinuousMap.ext fun z => Subtype.ext ((hmu z).trans
        ((ha _ 0 _ (Circle.norm_coe (z⁻¹)).le).symm.trans ((hℓ _).symm.trans
          (by simp [Circle.zpowMap, toT, restrictPair]; rfl)))))
  refine ⟨ε, hε, ?_⟩
  set u := circuit (par (ends (Sum.inr (Sum.inr p)))) - ε • circuit (mer (ends (Sum.inl l)))
    with hu
  have hkill : integralH1.map toT u = 0 := by
    rw [hu, map_sub, map_zsmul, h1,
      circuit_eq_of_homotopic ((ContinuousMap.Homotopic.refl J).comp hhom), h2, sub_self]
  obtain ⟨n, hn⟩ := exists_eq_sum_meridians hTo (fun q => hL (at' q)) (fun q => hd' (at' q))
    (fun q q' e => hdd fun e' => e (hat' e')) hdT (fun q => hdL (at' q)) (fun q => hLd (at' q))
    hXT (fun y hy => (hXT ▸ hy).1) (fun q => mer (at' q))
    (fun q z => by rw [hmer, ← Circle.exp_zero, hda]) u hkill
  have hn0 : ∀ q, n q = 0 := fun q => by
    apply eq_zero_of_zsmul_circuit_eq_zero
    obtain ⟨W, -, hWm, hWp⟩ := exists_windings hj hat ha hm hp q
    have e1 := congrArg (integralH1.map W) hn
    rw [hu, map_sub, map_zsmul, hWp, hWm, if_neg (show (Sum.inl l : Fin nl ⊕ Fin nd ⊕
      Fin nn × Fin 3) ≠ Sum.inr (Sum.inr q) from Sum.inl_ne_inr), map_sum,
      Finset.sum_eq_single q] at e1
    · rw [if_neg, zero_zsmul, map_zsmul, hWm, if_pos rfl, one_zsmul] at e1
      · refine e1.symm.trans ?_
        erw [zsmul_zero, sub_zero]
      · rintro ⟨hne, he'⟩
        -- the partner of a component at the node is at a leaf
        have h3 := (ne_and_edge_eq_iff ends (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr q))).1
          ⟨hne, he'⟩
        have h4 := (ne_and_edge_eq_iff ends (Sum.inl l) (Sum.inr (Sum.inr q))).1
          ⟨by simp, he.trans he'⟩
        exact Sum.inl_ne_inr (ends.injective (h4.trans h3.symm))
    · intro q' _ hq'
      rw [map_zsmul, hWm, if_neg (by simpa using hq'), zero_zsmul]
      exact zsmul_zero _
    · exact fun hq => absurd (Finset.mem_univ q) hq
  rw [Finset.sum_eq_zero fun q _ => by rw [hn0 q, zero_zsmul], hu, sub_eq_zero] at hn
  exact hn

end Clasper

namespace Cobordism

/-- **Surgery along a Y-graph keeps a cobordism Lagrangian.** -/
theorem IsYGraphSurgery.isLagrangian {g f : ℕ} {N N' : Cobordism g f}
    (h : N.IsYGraphSurgery N') (hN : N.IsLagrangian) : N'.IsLagrangian := by
  classical
  obtain ⟨P, G, ⟨hn, hl, hd, hconn⟩, U, κ, hκG, -, -, φ, ν, hreg, hmφ⟩ := h
  have hκ := hκG.isFramedTubes
  obtain ⟨ends, twist, χ, hat, -, hκχ⟩ := hκG
  have : T2Space N.carrier := N.isTopologicalManifold.t2Space
  obtain ⟨hLN, hNL⟩ := exists_partners ends (hat.connected_incidenceGraph hconn) hd hn hl
  -- the solid tori in the cobordism
  let a : Fin G.numEdges × Bool → ℝ × ℂ → N.carrier := fun i => P.map ∘ κ i
  have hP := P.isOrientedPiece.1
  have ha : ∀ x t (w : ℂ), ‖w‖ ≤ 1 →
      a (ends x) (t, w) = P.map (χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :=
    fun x t w hw => congrArg P.map (hκχ x t w hw)
  have hac : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1) := fun i =>
    hP.continuous.comp_continuousOn (hκ.2.1 i).continuousOn
  have hainj : ∀ i i', ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, a i q = a i' q' ↔ i = i' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) :=
    fun i i' q hq q' hq' => ⟨fun e => (hκ.2.2.2 i i' q hq q' hq').1 (hP.injective e),
      fun e => congrArg P.map ((hκ.2.2.2 i i' q hq q' hq').2 e)⟩
  have hball : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 ⊆ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono Subset.rfl ball_subset_closedBall
  have hoff : ∀ i t (v : ℂ), ‖v‖ < 1 → v ≠ 0 → a i (t, v) ∈ (GraphClasper.tubeCores a)ᶜ := by
    intro i t v hv hv0 hmem
    obtain ⟨y, s, e⟩ := mem_iUnion.1 hmem
    exact hv0 ((hainj y i _ ⟨trivial, mem_closedBall_self zero_le_one⟩ _
      ⟨trivial, mem_closedBall_zero_iff.2 hv.le⟩).1 e).2.1.symm
  have hc0 : ∀ i, ContinuousOn (a i) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := fun i =>
    (hac i).mono hball
  have hinj0 := fun i i' q (hq : q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) q'
    (hq' : q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) => hainj i i' q (hball hq) q' (hball hq')
  obtain ⟨mer, par, hmer, hpar, hm, hp⟩ := exists_tubeLoops hac hainj
  obtain ⟨d, hd', hdd, hda, hL, hdL, hLd⟩ :=
    exists_tubeFamily N.isTopologicalManifold hc0 hinj0
  let Ψ : C(↥(GraphClasper.tubeCores a)ᶜ, N'.carrier) := ⟨fun p => φ p, hreg.1.continuous⟩
  have hsurj := hreg.surjective_map N'.isTopologicalManifold hoff Ψ fun _ => rfl
  let bd : C(modelSurface g f, ↥(GraphClasper.tubeCores a)ᶜ) :=
    ⟨fun p => ⟨N.param p,
      (Cobordism.isOpen_compl_tubeCores hκ).2 (N.range_param.le (mem_range_self p))⟩,
      N.param.continuous.subtype_mk _⟩
  let topX := bd.comp (modelTop g f)
  let botX := bd.comp (modelBottom g f)
  let incl : C(↥(GraphClasper.tubeCores a)ᶜ, N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hΨ : ∀ c, integralH1.map Ψ (integralH1.map topX c) = integralH1.map N'.top c :=
    fun c => by
    rw [← integralH1.map_comp_apply,
      show Ψ.comp topX = N'.top from ContinuousMap.ext fun x => hmφ _]
  have hΨ' : ∀ c, integralH1.map Ψ (integralH1.map botX c) = integralH1.map N'.bottom c :=
    fun c => by
    rw [← integralH1.map_comp_apply,
      show Ψ.comp botX = N'.bottom from ContinuousMap.ext fun x => hmφ _]
  have hincl : ∀ c, integralH1.map incl (integralH1.map topX c) = integralH1.map N.top c :=
    fun c => (integralH1.map_comp_apply incl topX c).symm
  have hincl' : ∀ c, integralH1.map incl (integralH1.map botX c) = integralH1.map N.bottom c :=
    fun c => (integralH1.map_comp_apply incl botX c).symm
  -- classes of the boundary have no winding
  choose W hW1 hWm hWp using fun p => exists_windings P.isOrientedPiece.1 hat ha hm hp p
  have hWbd : ∀ p {n : ℕ} (s : C(standardSurface n, modelSurface g f)) c,
      integralH1.map (W p) (integralH1.map (bd.comp s) c) = 0 := fun p n s c => by
    rw [← integralH1.map_comp_apply, show (W p).comp (bd.comp s) = ContinuousMap.const _ 1 from
      ContinuousMap.ext fun x => hW1 p _ fun hx => ?_, integralH1.map_const]
    · rfl
    · obtain ⟨w, -, hw⟩ := hx
      obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
      exact hint (hw ▸ N.range_param.le (mem_range_self (s x)))
  have hWsum : ∀ p (n : Fin G.numEdges × Bool → ℤ),
      integralH1.map (W p) (∑ i, n i • circuit (mer i)) =
        n (ends (Sum.inr (Sum.inr p))) • circuit (ContinuousMap.id Circle) := fun p n => by
    rw [map_sum, Finset.sum_eq_single (ends (Sum.inr (Sum.inr p)))]
    · rw [map_zsmul, hWm, if_pos rfl, one_zsmul]
    · intro i _ hi
      obtain ⟨x, rfl⟩ := ends.surjective i
      rw [map_zsmul, hWm, if_neg fun e => hi (congrArg ends e), zero_zsmul]
      exact zsmul_zero _
    · exact fun hp => absurd (Finset.mem_univ _) hp
  -- every class which dies in the cobordism is a sum of meridians
  have hker : ∀ u, integralH1.map incl u = 0 →
      ∃ n : Fin G.numEdges × Bool → ℤ, u = ∑ i, n i • circuit (mer i) := fun u hu => by
    let up : C(N.carrier, (univ : Set N.carrier)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
    refine exists_eq_sum_meridians isOpen_univ hL hd' hdd (fun i => subset_univ _) hdL hLd
      (compl_eq_univ_sdiff _) (mapsTo_univ id _) mer
      (fun i z => (hmer i z).trans (by rw [← Circle.exp_zero, hda])) u ?_
    show integralH1.map (up.comp incl) u = 0
    rw [integralH1.map_comp_apply, hu, map_zero]
  have hpar0 : ∀ i, integralH1.map Ψ (circuit (par i)) = 0 := fun i => by
    rw [map_circuit]
    exact hreg.circuit_parallel_eq_zero Ψ (fun _ => rfl) i _ (hpar i)
  -- the meridians at the leaves die
  have hleaf : ∀ l, integralH1.map Ψ (circuit (mer (ends (Sum.inl l)))) = 0 := fun l => by
    obtain ⟨p, hp'⟩ := hLN l
    obtain ⟨ε, hε, e⟩ := exists_parallel_eq_meridian P.isOrientedPiece.1 hat ha hm hp
      N.isTopologicalManifold hd hc0 hinj0 hmer p l hp'
    have e1 := congrArg (integralH1.map Ψ) e
    rw [hpar0, map_zsmul] at e1
    rw [← one_zsmul (integralH1.map Ψ (circuit (mer (ends (Sum.inl l))))), ← hε, mul_zsmul, ← e1]
    exact zsmul_zero _
  let Lf : Submodule ℤ (integralH1 (standardSurface f)) := surfaceLagrangian f
  let Lg : Submodule ℤ (integralH1 (standardSurface g)) := surfaceLagrangian g
  have hN1 : ∀ x : integralH1 N.carrier, ∃ a' ∈ Lf, ∃ c : integralH1 (standardSurface g),
      integralH1.map N.bottom a' + integralH1.map N.top c = x := fun x => by
    obtain ⟨_, ⟨a', ha', rfl⟩, _, ⟨c, rfl⟩, hac'⟩ :=
      Submodule.mem_sup.1 (hN.1.ge (Submodule.mem_top (x := x)))
    exact ⟨a', ha', c, hac'⟩
  have hN2 : ∀ a' ∈ Lg, ∃ b' ∈ Lf, integralH1.map N.bottom b' = integralH1.map N.top a' :=
    fun a' ha' => hN.2 ⟨a', ha', rfl⟩
  let Tg : Submodule ℤ (integralH1 N'.carrier) :=
    Lf.map (integralH1.map N'.bottom) ⊔ LinearMap.range (integralH1.map N'.top)
  have hTgB : ∀ c, c ∈ Lf → integralH1.map N'.bottom c ∈ Tg := fun c hc =>
    Submodule.mem_sup_left ⟨c, hc, rfl⟩
  have hTgT : ∀ c, integralH1.map N'.top c ∈ Tg := fun c => Submodule.mem_sup_right ⟨c, rfl⟩
  -- a class of the cobordism is one of the boundary
  have hgen : ∀ z, ∃ a' ∈ Lf, ∃ (c : integralH1 (standardSurface g))
      (n : Fin G.numEdges × Bool → ℤ), z = integralH1.map botX a' + integralH1.map topX c +
        ∑ i, n i • circuit (mer i) := fun z => by
    obtain ⟨a', ha', c, hac'⟩ := hN1 (integralH1.map incl z)
    obtain ⟨n, hn⟩ := hker (z - (integralH1.map botX a' + integralH1.map topX c)) (by
      rw [map_sub, map_add, hincl', hincl]
      exact sub_eq_zero.2 hac'.symm)
    exact ⟨a', ha', c, n, by rw [← hn, add_sub_cancel]⟩
  -- the meridians at the node come from the boundary
  have hnode : ∀ p, integralH1.map Ψ (circuit (mer (ends (Sum.inr (Sum.inr p))))) ∈ Tg :=
    fun p => by
    obtain ⟨l, hl'⟩ := hNL p
    obtain ⟨a', ha', c, n, hz⟩ := hgen (circuit (par (ends (Sum.inl l))))
    have hnq : ∀ q, n (ends (Sum.inr (Sum.inr q))) =
        if q = p then (if twist (ends (Sum.inl l)).1 then (1 : ℤ) else -1) else 0 := fun q => by
      have e1 := congrArg (integralH1.map (W q)) hz
      rw [map_add, map_add, hWbd, hWbd, zero_add, zero_add, hWsum, hWp] at e1
      rw [← sub_eq_zero]
      apply eq_zero_of_zsmul_circuit_eq_zero
      erw [sub_zsmul, ← e1]
      rw [← sub_eq_add_neg, sub_eq_zero]
      congr 1
      by_cases hqp : q = p
      · subst hqp
        rw [if_pos rfl, if_pos ⟨by simp, hl'⟩]
      · rw [if_neg hqp, if_neg]
        rintro ⟨-, he⟩
        have h1 := (ne_and_edge_eq_iff ends (Sum.inl l) (Sum.inr (Sum.inr p))).1 ⟨by simp, hl'⟩
        have h2 := (ne_and_edge_eq_iff ends (Sum.inr (Sum.inr q)) (Sum.inr (Sum.inr p))).1
          ⟨by simpa using hqp, he.symm.trans hl'⟩
        exact Sum.inl_ne_inr (ends.injective (h1.trans h2.symm))
    have e2 := congrArg (integralH1.map Ψ) hz
    rw [hpar0, map_add, map_add, hΨ', hΨ, map_sum,
      Finset.sum_eq_single (ends (Sum.inr (Sum.inr p)))] at e2
    · rw [map_zsmul, hnq, if_pos rfl] at e2
      have hmem := Tg.add_mem (hTgB a' ha') (hTgT c)
      rw [eq_neg_of_add_eq_zero_left e2.symm, Tg.neg_mem_iff] at hmem
      split_ifs at hmem
      · simpa using hmem
      · simpa using hmem
    · intro i _ hi
      obtain ⟨x, rfl⟩ := ends.surjective i
      rcases x with m | d | q
      · rw [map_zsmul, hleaf]
        exact zsmul_zero _
      · exact (hd ▸ d).elim0
      · rw [map_zsmul, hnq, if_neg fun e => hi (by rw [e]), zero_zsmul]
    · exact fun hp => absurd (Finset.mem_univ _) hp
  refine ⟨eq_top_iff.2 fun x _ => ?_, ?_⟩
  · -- the homology is filled
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨a', ha', c, n, rfl⟩ := hgen z
    show integralH1.map Ψ _ ∈ Tg
    rw [map_add, map_add, hΨ', hΨ, map_sum]
    refine Tg.add_mem (Tg.add_mem (hTgB a' ha') (hTgT c)) (Submodule.sum_mem _ fun i _ => ?_)
    obtain ⟨x, rfl⟩ := ends.surjective i
    rw [map_zsmul]
    refine zsmul_mem ?_ _
    rcases x with m | d | q
    · rw [hleaf]
      exact Tg.zero_mem
    · exact (hd ▸ d).elim0
    · exact hnode q
  · -- the top Lagrangian stays in the bottom one
    suffices key : ∀ a' ∈ Lg, ∃ b' ∈ Lf,
        integralH1.map N'.bottom b' = integralH1.map N'.top a' by
      rintro _ ⟨a', ha', rfl⟩
      exact key a' ha'
    intro a' ha'
    obtain ⟨b', hb', hab⟩ := hN2 a' ha'
    obtain ⟨n, hn⟩ := hker (integralH1.map botX b' - integralH1.map topX a') (by
      rw [map_sub, hincl', hincl]
      exact sub_eq_zero.2 hab)
    refine ⟨b', hb', sub_eq_zero.1 ?_⟩
    have e2 := congrArg (integralH1.map Ψ) hn
    rw [map_sub, hΨ', hΨ, map_sum, Finset.sum_eq_zero] at e2
    · exact e2
    intro i _
    obtain ⟨x, rfl⟩ := ends.surjective i
    rcases x with m | d | q
    · rw [map_zsmul, hleaf]
      exact zsmul_zero _
    · exact (hd ▸ d).elim0
    · have e1 := congrArg (integralH1.map (W q)) hn
      rw [map_sub, hWbd, hWbd, sub_zero, hWsum] at e1
      rw [map_zsmul, eq_zero_of_zsmul_circuit_eq_zero e1.symm, zero_zsmul]

end Cobordism

end FiniteTypeFoundations
