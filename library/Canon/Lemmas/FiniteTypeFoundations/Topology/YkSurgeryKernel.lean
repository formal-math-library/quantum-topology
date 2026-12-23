/-
Surgery along a graph clasper keeps the kernel and image of the boundary in first homology.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.Topology.YSurgeryLagrangian

/-!
# Surgery along a graph clasper and the kernel of the boundary

Off the cores of the framed link of a connected graph clasper with a node the classes of the
boundary wind about no component at a node.  The classes which die in the cobordism are sums of
meridians and those which die in the result are sums of parallels; the windings leave only the
meridians at the leaves and the parallels of their partners, which agree up to sign and die in
both.  So a class of the boundary dies in the cobordism exactly when it dies in the result.  In
the same way, as each meridian at a node is up to sign and a class of the boundary the parallel of
its partner, the classes of the boundary fill the cobordism exactly when they fill the result.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.exists_eq_sum_parallels`: what dies in the
  reglued space is a sum of parallels.
* `FiniteTypeFoundations.Cobordism.IsYkSurgery.param_comp_iff`, `param_eq_zero_iff`.
* `FiniteTypeFoundations.YkEquivalent.param_eq_zero_iff`.
-/

open Set Metric Topology TopManifold AlgebraicTopology SingularHomology Clasper
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {ι M R : Type} [TopologicalSpace M] [TopologicalSpace R]

/-- The circle of radius one half is trivial in the open disc. -/
theorem circuit_halfCircle : circuit halfCircle = 0 := by
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic (ball (0 : ℂ) 1)
  exact circuit_eq_zero y (by simpa using hy.comp (ContinuousMap.Homotopic.refl halfCircle))

/-- A class of the complement of the cores which dies in the reglued space is a sum of
parallels. -/
theorem IsTopologicalRegluing.exists_eq_sum_parallels [Fintype ι]
    (hR : IsTopologicalManifold 3 R) {a : ι → ℝ × ℂ → M} {φ : M → R} {ν : ι → ℝ × ℂ → R}
    (h : IsTopologicalRegluing a φ ν)
    (ha : ∀ x t (v : ℂ), ‖v‖ < 1 → v ≠ 0 → a x (t, v) ∈ (GraphClasper.tubeCores a)ᶜ)
    (Ψ : C(↥(GraphClasper.tubeCores a)ᶜ, R)) (hΨ : ∀ p, Ψ p = φ p)
    {par : ι → C(Circle, ↥(GraphClasper.tubeCores a)ᶜ)}
    (hpar : ∀ x (θ : ℝ), (par x (Circle.exp θ) : M) = a x (θ, 1 / 2))
    (u : integralH1 ↥(GraphClasper.tubeCores a)ᶜ) (hu : integralH1.map Ψ u = 0) :
    ∃ n : ι → ℤ, u = ∑ x, n x • circuit (par x) := by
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
  let toA : C(↥(GraphClasper.tubeCores a)ᶜ, A) :=
    ⟨fun p => ⟨φ p, mem_image_of_mem φ p.2⟩, hemb.continuous.subtype_mk _⟩
  have hrange : range ((GraphClasper.tubeCores a)ᶜ.domRestrict φ) = A := Set.range_domRestrict φ _
  let e := hemb.isEmbedding.toHomeomorph
  let back : C(A, ↥(GraphClasper.tubeCores a)ᶜ) :=
    ⟨fun y => e.symm ⟨y.1, hrange.symm ▸ y.2⟩,
      e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hback : back.comp toA = ContinuousMap.id _ :=
    ContinuousMap.ext fun p => e.symm_apply_apply p
  let up : C(R, (univ : Set R)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  have hm : ∀ x z, (toA.comp (par x) z : R) = d x (1, halfCircle z) := fun x z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    show φ (par x (Circle.exp θ)) = d x (1, halfCircle (Circle.exp θ))
    rw [hpar, ← Circle.exp_zero, hdν]
    have h1 := hglue x θ 0 (1 / 2) (by norm_num)
    simpa [halfCircle, Circle.coe_exp] using h1
  have hk : integralH1.map (restrictPair (ContinuousMap.id R) (mapsTo_univ id A))
      (integralH1.map toA u) = 0 := by
    rw [← integralH1.map_comp_apply, show (restrictPair (ContinuousMap.id R)
      (mapsTo_univ id A)).comp toA = up.comp Ψ from
        ContinuousMap.ext fun p => Subtype.ext (hΨ p).symm, integralH1.map_comp_apply, hu,
      map_zero]
  obtain ⟨n, hn⟩ := exists_eq_sum_meridians isOpen_univ hL hd hdd (fun x => subset_univ _) hdL
    hLd hA' (mapsTo_univ id A) (fun x => toA.comp (par x)) hm (integralH1.map toA u) hk
  refine ⟨n, ?_⟩
  have e1 := congrArg (integralH1.map back) hn
  rw [← integralH1.map_comp_apply, hback, integralH1.map_id, LinearMap.id_apply, map_sum] at e1
  refine e1.trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_zsmul, map_circuit, ← ContinuousMap.comp_assoc, hback, ContinuousMap.id_comp]

/-- **Surgery along a connected graph clasper with nodes and without disk-leaves keeps the classes
of a part of the boundary which die, and whether they fill the cobordism.** -/
theorem Cobordism.IsYkSurgery.param_comp_iff {g f k : ℕ} {N N' : Cobordism g f}
    (h : N.IsYkSurgery k N') {K : Type} [TopologicalSpace K] (s : C(K, modelSurface g f)) :
    (∀ c, integralH1.map (N'.param.comp s) c = 0 ↔ integralH1.map (N.param.comp s) c = 0) ∧
      (Function.Surjective (integralH1.map (N'.param.comp s)) ↔
        Function.Surjective (integralH1.map (N.param.comp s))) := by
  classical
  obtain ⟨P, G, hconn, hA, hk, U, κ, hκG, -, -, φ, ν, hreg, hmφ⟩ := h
  have hn : 0 < G.numNodes := Nat.pos_of_ne_zero fun h0 =>
    GraphClasper.not_isAllowable_of_numNodes_eq_zero h0 hconn.nonempty hA
  have hd := hA.1
  have hκ := hκG.isFramedTubes
  obtain ⟨ends, twist, χ, hat, -, hκχ⟩ := hκG
  have : T2Space N.carrier := N.isTopologicalManifold.t2Space
  have hcon := hat.connected_incidenceGraph hconn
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
  let incl : C(↥(GraphClasper.tubeCores a)ᶜ, N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let bd : C(modelSurface g f, ↥(GraphClasper.tubeCores a)ᶜ) :=
    ⟨fun p => ⟨N.param p,
      (Cobordism.isOpen_compl_tubeCores hκ).2 (N.range_param.le (mem_range_self p))⟩,
      N.param.continuous.subtype_mk _⟩
  let bs := bd.comp s
  have hΨ : ∀ c, integralH1.map Ψ (integralH1.map bs c) =
      integralH1.map (N'.param.comp s) c := fun c => by
    rw [← integralH1.map_comp_apply,
      show Ψ.comp bs = N'.param.comp s from ContinuousMap.ext fun x => hmφ _]
  have hincl : ∀ c, integralH1.map incl (integralH1.map bs c) =
      integralH1.map (N.param.comp s) c :=
    fun c => (integralH1.map_comp_apply incl bs c).symm
  choose W hW1 hWm hWp using fun p => exists_windings P.isOrientedPiece.1 hat ha hm hp p
  have hWu : ∀ p c, integralH1.map (W p) (integralH1.map bs c) = 0 := fun p c => by
    rw [← integralH1.map_comp_apply, show (W p).comp bs = ContinuousMap.const _ 1 from
      ContinuousMap.ext fun x => hW1 p _ fun ⟨w, _, hw⟩ => ?_, integralH1.map_const]
    · rfl
    · obtain ⟨-, hint, -⟩ := P.isOrientedPiece.2 w
      exact hint (hw ▸ N.range_param.le (mem_range_self (s x)))
  -- the meridians die in the cobordism, the parallels in the result
  have hmer0 : ∀ i, integralH1.map incl (circuit (mer i)) = 0 := fun i => by
    let D : C(ball (0 : ℂ) 1, N.carrier) := ⟨fun v => a i (0, v),
      (hc0 i).comp_continuous (by fun_prop) fun v => ⟨trivial, v.2⟩⟩
    rw [map_circuit, show incl.comp (mer i) = D.comp halfCircle from
      ContinuousMap.ext fun z => hmer i z, ← map_circuit, circuit_halfCircle, map_zero]
  have hpar0 : ∀ i, integralH1.map Ψ (circuit (par i)) = 0 := fun i => by
    rw [map_circuit]
    exact hreg.circuit_parallel_eq_zero Ψ (fun _ => rfl) i _ (hpar i)
  have hpair : ∀ p l, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1 →
      integralH1.map incl (circuit (par (ends (Sum.inr (Sum.inr p))))) = 0 ∧
        integralH1.map Ψ (circuit (mer (ends (Sum.inl l)))) = 0 := fun p l he => by
    obtain ⟨ε, hε, e⟩ :=
      exists_parallel_eq_meridian P.isOrientedPiece.1 hat ha hm hp
        N.isTopologicalManifold hd hc0 hinj0 hmer p l he
    refine ⟨by rw [e, map_zsmul, hmer0]; exact zsmul_zero _, ?_⟩
    have e1 := congrArg (integralH1.map Ψ) e
    rw [hpar0, map_zsmul] at e1
    rw [← one_zsmul (integralH1.map Ψ (circuit (mer (ends (Sum.inl l))))), ← hε, mul_zsmul, ← e1]
    exact zsmul_zero _
  -- the partner of an end
  have hpartner : ∀ x, ∃ y, y ≠ x ∧ (ends y).1 = (ends x).1 := fun x =>
    ⟨ends.symm ((ends x).1, !(ends x).2), fun e => by
      have h1 := congrArg (fun y => (ends y).2) e
      simp only [Equiv.apply_symm_apply] at h1
      cases hb : (ends x).2 <;> simp [hb] at h1, by simp⟩
  have hleaf : ∀ l, ∃ p, (ends (Sum.inl l)).1 = (ends (Sum.inr (Sum.inr p))).1 := fun l => by
    obtain ⟨y, hy, he⟩ := hpartner (Sum.inl l)
    obtain ⟨v, k, rfl⟩ := exists_node_of_connected_incidenceGraph hcon hd hn l he hy
    exact ⟨(v, k), he.symm⟩
  -- the winding of a parallel about a component at a node
  have hWpar : ∀ q x, integralH1.map (W q) (circuit (par (ends x))) =
      (if ends x = ((ends (Sum.inr (Sum.inr q))).1, !(ends (Sum.inr (Sum.inr q))).2)
        then (if twist (ends x).1 then (1 : ℤ) else -1) else 0) •
          circuit (ContinuousMap.id Circle) := fun q x => by
    rw [hWp]
    congr 1
    exact if_congr (ne_and_edge_eq_iff ends x _) rfl rfl
  have hunit : ∀ b : Bool, (if b then (1 : ℤ) else -1) * (if b then (1 : ℤ) else -1) = 1 := by
    intro b; cases b <;> rfl
  have hWmer : ∀ q (n : Fin G.numEdges × Bool → ℤ),
      integralH1.map (W q) (∑ i, n i • circuit (mer i)) =
        n (ends (Sum.inr (Sum.inr q))) • circuit (ContinuousMap.id Circle) := fun q n => by
    rw [map_sum, Finset.sum_eq_single (ends (Sum.inr (Sum.inr q)))]
    · rw [map_zsmul, hWm, if_pos rfl, one_zsmul]
    · intro i _ hi
      obtain ⟨x, rfl⟩ := ends.surjective i
      rw [map_zsmul, hWm, if_neg fun e => hi (congrArg ends e), zero_zsmul]
      exact zsmul_zero _
    · exact fun h => absurd (Finset.mem_univ _) h
  let opp := fun q => ((ends (Sum.inr (Sum.inr q))).1, !(ends (Sum.inr (Sum.inr q))).2)
  have hopp : Function.Injective opp := fun q q' e => by
    have e' : ends (Sum.inr (Sum.inr q)) = ends (Sum.inr (Sum.inr q')) :=
      Prod.ext (congrArg Prod.fst e :) (Bool.not_inj (congrArg Prod.snd e :))
    simpa using ends.injective e'
  have hWparsum : ∀ q (n : Fin G.numEdges × Bool → ℤ),
      integralH1.map (W q) (∑ i, n i • circuit (par i)) =
        (n (opp q) * if twist (opp q).1 then (1 : ℤ) else -1) •
          circuit (ContinuousMap.id Circle) := fun q n => by
    rw [map_sum, Finset.sum_eq_single (opp q)]
    · obtain ⟨x, hx⟩ := ends.surjective (opp q)
      rw [← hx, map_zsmul, hWpar, if_pos hx, ← mul_zsmul]
    · intro i _ hi
      obtain ⟨x, rfl⟩ := ends.surjective i
      rw [map_zsmul, hWpar, if_neg hi, zero_zsmul]
      exact zsmul_zero _
    · exact fun h => absurd (Finset.mem_univ _) h
  let up : C(N.carrier, (univ : Set N.carrier)) := ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  let val : C((univ : Set N.carrier), N.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hleaf0 : ∀ l, integralH1.map Ψ (circuit (mer (ends (Sum.inl l)))) = 0 := fun l =>
    (hleaf l).elim fun p hp' => (hpair p l hp').2
  have hedge : ∀ i, (∃ r, opp r = i) ∨ integralH1.map incl (circuit (par i)) = 0 := fun i => by
    obtain ⟨x, rfl⟩ := ends.surjective i
    obtain ⟨y, hy, he⟩ := hpartner x
    rcases y with l | d | r
    · rcases x with l' | d | p
      · obtain ⟨r, hr⟩ := hleaf l'
        have h1 := (ne_and_edge_eq_iff ends (Sum.inl l) (Sum.inl l')).1 ⟨hy, he⟩
        have h2 := (ne_and_edge_eq_iff ends (Sum.inr (Sum.inr r)) (Sum.inl l')).1
          ⟨by simp, hr.symm⟩
        exact absurd (ends.injective (h1.trans h2.symm)) (by simp)
      · exact (hd ▸ d).elim0
      · exact .inr (hpair p l he).1
    · exact (hd ▸ d).elim0
    · exact .inl ⟨r, ((ne_and_edge_eq_iff ends _ _).1 ⟨hy.symm, he.symm⟩).symm⟩
  refine ⟨fun c => ⟨fun h0 => ?_, fun h0 => ?_⟩, ?_, ?_⟩
  · obtain ⟨n, hn'⟩ := hreg.exists_eq_sum_parallels N'.isTopologicalManifold hoff Ψ
      (fun _ => rfl) hpar (integralH1.map bs c) ((hΨ c).trans h0)
    rw [← hincl, hn', map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul]
    rcases hedge i with ⟨r, rfl⟩ | h
    · have e := congrArg (integralH1.map (W r)) hn'
      rw [hWu, hWparsum] at e
      rw [(mul_eq_zero.1 (eq_zero_of_zsmul_circuit_eq_zero e.symm)).resolve_right
        (by split_ifs <;> decide), zero_zsmul]
    · rw [h]
      exact zsmul_zero _
  · obtain ⟨n, hn'⟩ : ∃ n : Fin G.numEdges × Bool → ℤ,
        integralH1.map bs c = ∑ i, n i • circuit (mer i) :=
      exists_eq_sum_meridians isOpen_univ hL hd' hdd (fun i => subset_univ _) hdL hLd
        (compl_eq_univ_sdiff _) (mapsTo_univ id _) mer
        (fun i z => (hmer i z).trans (by rw [← Circle.exp_zero, hda])) _ (by
          show integralH1.map (up.comp incl) (integralH1.map bs c) = 0
          rw [integralH1.map_comp_apply, hincl, h0, map_zero])
    rw [← hΨ, hn', map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨x, rfl⟩ := ends.surjective i
    rw [map_zsmul]
    rcases x with l | d | p
    · rw [hleaf0]
      exact zsmul_zero _
    · exact (hd ▸ d).elim0
    · have e := congrArg (integralH1.map (W p)) hn'
      rw [hWu, hWmer] at e
      rw [eq_zero_of_zsmul_circuit_eq_zero e.symm, zero_zsmul]
  · intro hs'
    -- every class of the complement is one of the boundary and parallels
    have hgen : ∀ z, ∃ c, ∃ n : Fin G.numEdges × Bool → ℤ,
        z = integralH1.map bs c + ∑ i, n i • circuit (par i) := fun z => by
      obtain ⟨c, hc⟩ := hs' (integralH1.map Ψ z)
      obtain ⟨n, hn'⟩ := hreg.exists_eq_sum_parallels N'.isTopologicalManifold hoff Ψ
        (fun _ => rfl) hpar (z - integralH1.map bs c) (by rw [map_sub, hΨ, hc, sub_self])
      exact ⟨c, n, by rw [← hn', add_sub_cancel]⟩
    let T := LinearMap.range (integralH1.map (N.param.comp s))
    have hT : ∀ c, integralH1.map (N.param.comp s) c ∈ T := fun c => ⟨c, rfl⟩
    have hone : ∀ i, integralH1.map incl (circuit (par i)) ∈ T := fun i => by
      rcases hedge i with ⟨q, rfl⟩ | h
      swap
      · rw [h]
        exact T.zero_mem
      obtain ⟨c, n, hz⟩ := hgen (circuit (mer (ends (Sum.inr (Sum.inr q)))))
      have hnr : ∀ r, n (opp r) * (if twist (opp r).1 then (1 : ℤ) else -1) =
          if r = q then 1 else 0 := fun r => by
        have e1 := congrArg (integralH1.map (W r)) hz
        rw [map_add, hWu, zero_add, hWparsum, hWm] at e1
        rw [← sub_eq_zero]
        apply eq_zero_of_zsmul_circuit_eq_zero
        erw [sub_zsmul, ← e1]
        rw [← sub_eq_add_neg, sub_eq_zero]
        congr 1
        simp [eq_comm]
      have e2 := congrArg (integralH1.map incl) hz
      rw [hmer0, map_add, hincl, map_sum, Finset.sum_eq_single (opp q)] at e2
      · have hmem := hT c
        rw [eq_neg_of_add_eq_zero_left e2.symm, T.neg_mem_iff, map_zsmul] at hmem
        have h3 := zsmul_mem hmem (if twist (opp q).1 then (1 : ℤ) else -1)
        rw [← mul_zsmul, mul_comm, hnr, if_pos rfl, one_zsmul] at h3
        exact h3
      · intro i _ hi
        rw [map_zsmul]
        rcases hedge i with ⟨r, rfl⟩ | h
        · have h0 := hnr r
          rw [if_neg fun e => hi (congrArg opp e)] at h0
          rw [(mul_eq_zero.1 h0).resolve_right (by split_ifs <;> decide), zero_zsmul]
        · rw [h]
          exact zsmul_zero _
      · exact fun h => absurd (Finset.mem_univ _) h
    intro y
    obtain ⟨z, hz⟩ := surjective_incl_compl_cores isOpen_univ hL hd' hdd
      (fun i => subset_univ _) hdL hLd (compl_eq_univ_sdiff _) (mapsTo_univ id _)
      (integralH1.map up y)
    have hy : integralH1.map incl z = y := by
      have e := congrArg (integralH1.map val) hz
      rw [← integralH1.map_comp_apply, ← integralH1.map_comp_apply] at e
      exact e.trans (by rw [show val.comp up = ContinuousMap.id _ from rfl, integralH1.map_id]; rfl)
    obtain ⟨c, n, rfl⟩ := hgen z
    show y ∈ T
    rw [← hy, map_add, hincl, map_sum]
    exact T.add_mem (hT c) (Submodule.sum_mem _ fun i _ => by
      rw [map_zsmul]; exact zsmul_mem (hone i) _)
  · intro hs
    -- every class of the complement is one of the boundary and meridians
    have hgen : ∀ z, ∃ c, ∃ n : Fin G.numEdges × Bool → ℤ,
        z = integralH1.map bs c + ∑ i, n i • circuit (mer i) := fun z => by
      obtain ⟨c, hc⟩ := hs (integralH1.map incl z)
      obtain ⟨n, hn'⟩ : ∃ n : Fin G.numEdges × Bool → ℤ,
          z - integralH1.map bs c = ∑ i, n i • circuit (mer i) :=
        exists_eq_sum_meridians isOpen_univ hL hd' hdd (fun i => subset_univ _) hdL hLd
          (compl_eq_univ_sdiff _) (mapsTo_univ id _) mer
          (fun i z => (hmer i z).trans (by rw [← Circle.exp_zero, hda])) _ (by
            show integralH1.map (up.comp incl) (z - integralH1.map bs c) = 0
            rw [integralH1.map_comp_apply, map_sub, hincl, hc, sub_self, map_zero])
      exact ⟨c, n, by rw [← hn', add_sub_cancel]⟩
    let T := LinearMap.range (integralH1.map (N'.param.comp s))
    have hT : ∀ c, integralH1.map (N'.param.comp s) c ∈ T := fun c => ⟨c, rfl⟩
    have hone : ∀ i, integralH1.map Ψ (circuit (mer i)) ∈ T := fun i => by
      obtain ⟨x, rfl⟩ := ends.surjective i
      rcases x with l | d | q
      · rw [hleaf0]
        exact T.zero_mem
      · exact (hd ▸ d).elim0
      obtain ⟨y, hy⟩ := ends.surjective (opp q)
      obtain ⟨c, n, hz⟩ := hgen (circuit (par (ends y)))
      have hnr : ∀ r, n (ends (Sum.inr (Sum.inr r))) =
          if r = q then (if twist (opp q).1 then (1 : ℤ) else -1) else 0 := fun r => by
        have e1 := congrArg (integralH1.map (W r)) hz
        rw [map_add, hWu, zero_add, hWmer, hWpar, hy] at e1
        rw [← sub_eq_zero]
        apply eq_zero_of_zsmul_circuit_eq_zero
        erw [sub_zsmul, ← e1]
        rw [← sub_eq_add_neg, sub_eq_zero]
        congr 1
        by_cases hr : r = q
        · subst hr
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hr, if_neg fun e => hr (hopp e).symm]
      have e2 := congrArg (integralH1.map Ψ) hz
      rw [hpar0, map_add, hΨ, map_sum, Finset.sum_eq_single (ends (Sum.inr (Sum.inr q)))] at e2
      · have hmem := hT c
        rw [eq_neg_of_add_eq_zero_left e2.symm, T.neg_mem_iff, map_zsmul, hnr, if_pos rfl] at hmem
        split_ifs at hmem
        · simpa using hmem
        · simpa using hmem
      · intro i _ hi
        obtain ⟨x, rfl⟩ := ends.surjective i
        rw [map_zsmul]
        rcases x with l | d | r
        · rw [hleaf0]
          exact zsmul_zero _
        · exact (hd ▸ d).elim0
        · rw [hnr, if_neg fun e => hi (by rw [e]), zero_zsmul]
      · exact fun h => absurd (Finset.mem_univ _) h
    intro y
    obtain ⟨z, rfl⟩ := hreg.surjective_map N'.isTopologicalManifold hoff Ψ (fun _ => rfl) y
    obtain ⟨c, n, rfl⟩ := hgen z
    show _ ∈ T
    rw [map_add, hΨ, map_sum]
    exact T.add_mem (hT c) (Submodule.sum_mem _ fun i _ => by
      rw [map_zsmul]; exact zsmul_mem (hone i) _)

/-- **Surgery along a connected graph clasper with nodes and without disk-leaves keeps the
classes of the boundary which die.** -/
theorem Cobordism.IsYkSurgery.param_eq_zero_iff {g f k : ℕ} {N N' : Cobordism g f}
    (h : N.IsYkSurgery k N') (c : integralH1 (modelSurface g f)) :
    integralH1.map N'.param c = 0 ↔ integralH1.map N.param c = 0 :=
  (h.param_comp_iff (ContinuousMap.id _)).1 c

/-- **`Y_k`-equivalent cobordisms have the same classes of the boundary which die.** -/
theorem YkEquivalent.param_eq_zero_iff {g f k : ℕ} {M N : Cobordism g f}
    (h : YkEquivalent k (Quot.mk _ M : CobordismClass g f) (Quot.mk _ N))
    (c : integralH1 (modelSurface g f)) :
    integralH1.map M.param c = 0 ↔ integralH1.map N.param c = 0 := by
  have hEq : ∀ A B : Cobordism g f, A.Equivalent B →
      integralH1.map A.param c = 0 → integralH1.map B.param c = 0 := by
    rintro A B ⟨F, hF, -⟩ hA
    rw [show B.param = (⟨F, F.continuous⟩ : C(A.carrier, B.carrier)).comp A.param from
      ContinuousMap.ext fun p => (hF p).symm, integralH1.map_comp_apply, hA, map_zero]
  let dies : CobordismClass g f → Prop := Quot.lift (fun A => integralH1.map A.param c = 0)
    fun A B hAB => propext ⟨hEq A B hAB, hEq B A (Cobordism.equivalent_of_mk_eq
      (Quot.sound hAB).symm)⟩
  suffices ∀ a b, YkEquivalent k a b → (dies a ↔ dies b) from this _ _ h
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨A, B, rfl, rfl, hAB⟩ := hab
    exact (hAB.param_eq_zero_iff c).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FiniteTypeFoundations
