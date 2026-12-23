/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.EdgeCriterion
import Canon.Lemmas.Cluster.Farey.PunctureIdentities
import Canon.Lemmas.Cluster.Farey.TaggedSeed
import Canon.Lemmas.FareySet.OfSurface

/-!
# The seed at which the development starts

A seed whose matrix is that of labelled arcs forming a triangulation is the seed of their tagged
arcs in the development over that triangulation, read in suitable indeterminates: at a loop the
variable is the product of that of the seed with that of the enclosed arc, and at an enclosed arc
the coefficient is the quotient of that of the seed by that at the loop.

## Main results

* `Cluster.Farey.algebraicIndependent_mul_prod`: the change of indeterminates.
* `Cluster.Farey.exists_start_at`: the development over given triangles.
* `Cluster.Farey.exists_start`: the development with the rules of tagged flips and this seed;
  the variables of its darts are monomials in the cluster.
-/

open Set FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey

open Classical in
/-- Multiplying each indeterminate by those related to it keeps a family algebraically
independent, when no related one has one related to it. -/
theorem algebraicIndependent_mul_prod {R A κ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype κ] {x : κ → A} (hx : AlgebraicIndependent R x) (rel : κ → κ → Prop)
    (h : ∀ l a b, rel l a → ¬ rel a b) :
    AlgebraicIndependent R fun i => x i * ∏ a with rel i a, x a := by
  set d : κ → κ →₀ ℕ := fun i => Finsupp.single i 1 + ∑ a with rel i a, Finsupp.single a 1
  set ψ : (κ →₀ ℕ) →+ (κ →₀ ℕ) := (Finsupp.linearCombination ℕ d).toAddMonoidHom
  have hψ : ∀ m j, ψ m j = m j + ∑ i with rel i j, m i := fun m j => by
    simp only [ψ, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ (fun i a => a • d i) fun i => zero_smul ℕ _]
    simp only [d, smul_add, Finset.sum_add_distrib, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mem_filter, true_and]
    rw [Finset.sum_filter]
  have hinj : Function.Injective ψ := by
    intro m m' e
    have hroot : ∀ i, (∀ l, ¬ rel l i) → m i = m' i := fun i hi => by
      have := congrArg (fun f : κ →₀ ℕ => f i) e
      simpa [hψ, Finset.filter_eq_empty_iff.2 fun l _ => hi l] using this
    ext j
    have h1 := congrArg (fun f : κ →₀ ℕ => f j) e
    simp only [hψ] at h1
    have h2 : ∑ i with rel i j, m i = ∑ i with rel i j, m' i :=
      Finset.sum_congr rfl fun i hi =>
        hroot i fun l hl => h l i j hl (Finset.mem_filter.1 hi).2
    omega
  have key : (MvPolynomial.aeval fun i => x i * ∏ a with rel i a, x a : _ →ₐ[R] A) =
      (MvPolynomial.aeval x).comp (AddMonoidAlgebra.mapDomainAlgHom R R ψ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hXi : AddMonoidAlgebra.mapDomainAlgHom R R ψ (MvPolynomial.X i) =
        MvPolynomial.monomial (d i) (1 : R) := by
      simp [MvPolynomial.X, MvPolynomial.monomial, ψ]
    rw [AlgHom.comp_apply, hXi]
    simp only [d, MvPolynomial.monomial_single_add, MvPolynomial.monomial_sum_one, map_mul,
      map_prod, pow_one]
    simp [MvPolynomial.aeval_monomial]
  rw [algebraicIndependent_iff_injective_aeval, key]
  rw [AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.1 hx).comp
    (AddMonoidAlgebra.mapDomain_injective hinj)

variable {S X C G ι κ : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G]
  [CircularOrder C] [MulAction G C] [IsFareyAction G C] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {T : FareySet.IdealTriangulation G p cusp ι}

open Classical in
/-- The development over a given triangulation with the arcs `Y`, on the chart of given triangles
beneath it: the seed is that of the tagged arcs of `Y`, and the darts have the variables and the
coefficients of the seed changed at the loops and at the enclosed arcs. -/
theorem exists_start_at (hι : T.HasEnoughEdges) {Y : κ → ArcOrbit C G}
    (hinj : Function.Injective Y) (hY : (T.arcSystem hι).IsTriangulation (range Y))
    {A : SemifieldSeed P F κ} (hB : IsArcMatrix ι p cusp Y A.B)
    {V : FareySet.IdealTriangulation G p cusp ι} {e : κ ↪ ι} (hV : V.ArcsAt Y e)
    {edge : ι → Option κ} (hedge : ∀ i, edge (e i) = some i)
    (hedge' : ∀ {j}, ¬ V.IsInnerEdge j → edge j = none) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G V.label T₀.side π) :
    ∃ (M : CuspModel (sideChart T₀.side_le_two edge) G V.label π)
      (E : (sideChart T₀.side_le_two edge).Evaluation P F),
      E.coeff = SemifieldSeed.coeff ∧ M.ExchangeRules E ∧
      M.IsTaggedSeed E (fun i => (T.arcSystem hι).tag (Y i)) A ∧
      (∀ {a b : RationalFunctions (κ ⊕ κ)}, a ∈ (sideChart T₀.side_le_two edge).pos →
        b ∈ (sideChart T₀.side_le_two edge).pos → E.normalized a = E.normalized b →
        (sideChart T₀.side_le_two edge).pos.value a =
          (sideChart T₀.side_le_two edge).pos.value b) ∧
      (∀ d, E.normalized ((sideChart T₀.side_le_two edge).x d) = (edge (T₀.side d.1 d.2)).elim 1
        fun i => A.x i * ∏ b with ∃ o, IsLoopAround (Y i) (Y b) o, A.x b) ∧
      ∀ d, E.toP ((sideChart T₀.side_le_two edge).y d) = (edge (T₀.side d.1 d.2)).elim 1
        fun i => A.y i / ∏ l with ∃ o, IsLoopAround (Y l) (Y i) o, A.y l := by
  classical
  have hVι : V.HasEnoughEdges := hι
  obtain ⟨h1, h2, h3, h4⟩ := id hπ
  have hT : IsLabelling G V.label := ⟨V.label_smul, V.exists_smul_eq, V.label_eq_none_of_isDiag,
    V.not_crosses, V.finite_crosses, V.exists_crosses, V.exists_three⟩
  have : ConnectedSpace S :=
    V.isQuotientCoveringMap.surjective.connectedSpace V.isQuotientCoveringMap.continuous
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  -- the indeterminates
  let rel : κ → κ → Prop := fun l a => ∃ o, IsLoopAround (Y l) (Y a) o
  have hrel : ∀ l a b, rel l a → ¬ rel a b := fun l a b ⟨o, hl⟩ ⟨o', ha⟩ =>
    (T.arcSystem hι).not_isLoop_of_isLoop hl _ _ ha
  have huniq : ∀ {l a b : κ} {o : CuspOrbit C G}, IsLoopAround (Y l) (Y a) o → rel l b → b = a :=
    fun hl ⟨o', hl'⟩ => hinj ((T.arcSystem hι).eq_of_isLoop hl' hl).1
  have huniq' : ∀ {l l' a : κ} {o : CuspOrbit C G}, IsLoopAround (Y l) (Y a) o → rel l' a →
      l' = l := fun hl ⟨o', hl'⟩ => hinj
    (T.eq_of_isLoopAround_isLoopAround hι hY (mem_range_self _) (mem_range_self _) hl' hl)
  have hloopx : ∀ {l a : κ} {o : CuspOrbit C G}, IsLoopAround (Y l) (Y a) o →
      (∏ b with rel l b, A.x b) = A.x a := fun {l a o} hl => by
    rw [Finset.prod_eq_single_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, o, hl⟩)
      fun b hb hba => absurd (huniq hl (Finset.mem_filter.1 hb).2) hba]
  obtain ⟨M⟩ := exists_cuspModel hs edge (reflTransGen_faceLinked_of_connectedSpace T₀) hT hπ
  let E : (sideChart hs edge).Evaluation P F := Chart.Evaluation.ofCluster FareySet.Development.next (partner T₀.side)
    FareySet.Development.next_next_next (partner_partner hs) (fun a => edge (T₀.side a.1 a.2))
    (fun a => congrArg edge (side_partner a))
    (fun i => A.y i / ∏ l with rel l i, A.y l)
    (algebraicIndependent_mul_prod A.algebraicIndependent rel hrel)
  -- the values at the edges
  have hcorner : ∀ {v x y : C}, IdealTriangulation.IsCorner V.label v x y → ∀ {j},
      V.label s(v, x) = some j →
      M.clusterVar E (v, false) (x, false) =
        (edge j).elim 1 (fun i => A.x i * ∏ b with rel i b, A.x b) := by
    intro v x y hc j hj
    have hjd : T₀.side (π (v, x, y)).1 (π (v, x, y)).2 = j :=
      Option.some_injective _ ((h1 v x y hc).symm.trans hj)
    rw [M.clusterVar_side E hc]
    cases hi : edge j with
    | none =>
      exact Chart.Evaluation.normalized_x_ofCluster_of_none _ _ _ _ _ _ _ _ (by rw [hjd, hi])
    | some i =>
      exact Chart.Evaluation.normalized_x_ofCluster _ _ _ _ _ _ _ _ (by rw [hjd, hi])
  have hvar : ∀ {a c : C} {j}, V.label s(a, c) = some j →
      M.clusterVar E (a, false) (c, false) =
        (edge j).elim 1 (fun i => A.x i * ∏ b with rel i b, A.x b) := by
    intro a c j hj
    obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome (a := a) (b := c) (by rw [hj]; rfl)
    · exact hcorner hz hj
    · rw [← M.clusterVar_comm E]
      exact hcorner hz (by rwa [Sym2.eq_swap])
  have hsquare : ∀ {v x y z : C} {i : κ}, IdealTriangulation.IsCorner V.label v x y →
      IdealTriangulation.IsCorner V.label x v z → V.label s(v, x) = some (e i) →
      M.coefficient E (x, false) (y, false) (v, false) (z, false) =
        A.y i / ∏ l with rel l i, A.y l := by
    intro v x y z i hc hc' hi
    have hjd : T₀.side (π (v, x, y)).1 (π (v, x, y)).2 = e i :=
      Option.some_injective _ ((h1 v x y hc).symm.trans hi)
    rw [M.coefficient_square E hc hc']
    refine (Chart.Evaluation.toP_y_ofCluster _ _ _ _ _ _ _ _ _).trans ?_
    rw [hjd, hedge]
    rfl
  -- the rules
  have hR : M.ExchangeRules E := by
    refine ⟨fun hg i => M.clusterVar_mul_clusterVar_notched E hT h4 hg i,
      fun {g b u t} hg ht hb i j s => ?_, fun {a c} hac hin => ?_⟩
    · exact M.coefficient_loop_enclosed E hT h4 hg i s (z := (t, j))
        (fun e => sbtw_asymm (e ▸ ht) hb.cyclic_right.cyclic_right.cyclic_right)
        (fun e => sbtw_irrefl_left (e ▸ ht)) (fun e => sbtw_irrefl_right (e ▸ ht))
    · obtain ⟨j, hj⟩ := V.isEdge_iff_exists.1 ((hV.isEdge_iff hac).2 (Or.inl hin))
      rw [hvar hj, hedge' fun h => hin ((V.isInnerPair_iff hj).2 h)]
      rfl
  have hplain : ∀ v : C, mark (∅ : Set (CuspOrbit C G)) v = (v, false) := fun v => by simp [mark]
  -- the cluster
  have harc : ∀ i, M.arcVar E ∅ (Y i) = A.x i * ∏ b with rel i b, A.x b := fun i => by
    obtain ⟨t, hti, hts, hYi⟩ := (Y i).exists_mk
    induction t using Sym2.ind with
    | _ v x =>
      have ht : Quotient.mk _ s(v, x) = (Y i).1 := by rw [← hYi]; rfl
      rw [M.arcVar_eq E ∅ ht, CuspModel.pairVar_mk, hplain, hplain, hvar (hV.1 i _ ht), hedge]
      rfl
  have hx : A.x = fun i => M.taggedVar E ((T.arcSystem hι).tag (Y i)) := by
    funext i
    rw [← ArcSystem.Tagged.toggle_empty ((T.arcSystem hι).tag (Y i))]
    by_cases h : (T.arcSystem hι).IsEnclosing (Y i)
    · obtain ⟨a', o, hl⟩ := h
      obtain ⟨a, rfl⟩ := (hY.enclosed (S := T.arcSystem hι) hl (mem_range_self i)).1
      rw [CuspModel.taggedVar_of_isLoopAround hl]
      have key := hR.arcVar_mul_arcVar ∅ hl
      rw [harc, harc, hloopx hl, Finset.filter_false_of_mem fun b _ => hrel i a b ⟨o, hl⟩,
        Finset.prod_empty, mul_one] at key
      exact mul_left_cancel₀ (A.algebraicIndependent.ne_zero a) (by rw [key, mul_comm])
    · rw [CuspModel.taggedVar_of_not_isEnclosing h, harc,
        Finset.filter_false_of_mem fun b _ ⟨o, hb⟩ => h ⟨_, o, hb⟩, Finset.prod_empty, mul_one]
  have hlab : FlipSystem.IsLabelling (ArcSystem.Tagged.Compatible (S := T.arcSystem hι))
      fun i => (T.arcSystem hι).tag (Y i) := by
    refine ⟨(ArcSystem.tag_injective (S := T.arcSystem hι)).comp hinj, ?_⟩
    rw [show (fun i => (T.arcSystem hι).tag (Y i)) = (T.arcSystem hι).tag ∘ Y from rfl, range_comp]
    exact hY.image_tag (S := T.arcSystem hι)
  refine ⟨M, E, rfl, hR, ?_, fun ha hb h =>
    Chart.Evaluation.value_eq_of_normalized_eq _ _ _ _ _ _ _ _ ha hb h, fun d => ?_,
    fun d => Chart.Evaluation.toP_y_ofCluster _ _ _ _ _ _ _ _ _⟩
  rotate_left
  · show E.normalized ((sideChart hs edge).x d) = _
    cases hi : edge (T₀.side d.1 d.2) with
    | none => exact Chart.Evaluation.normalized_x_ofCluster_of_none _ _ _ _ _ _ _ _ hi
    | some i => exact Chart.Evaluation.normalized_x_ofCluster _ _ _ _ _ _ _ _ hi
  refine CuspModel.IsTaggedSeed.of_presentation hlab hx hinj hY
    (fun i => (ArcSystem.Tagged.toggle_empty _).symm) hB (fun i hi => ?_) fun i l o hl => ?_
  · -- the square around an arc that no loop encloses
    obtain ⟨t, hti, hts, hYi⟩ := (Y i).exists_mk
    induction t using Sym2.ind with
    | _ v x =>
      have ht : Quotient.mk _ s(v, x) = (Y i).1 := by rw [← hYi]; rfl
      have hlab := hV.1 i _ ht
      have hsome : (V.label s(v, x)).isSome := by rw [hlab]; rfl
      obtain ⟨c₁, hc₁⟩ := hti x v Sym2.eq_swap
      obtain ⟨y, hy⟩ := hT.exists_isCorner_beyond (by rwa [Sym2.eq_swap]) hc₁
      obtain ⟨c₂, hc₂⟩ := hti v x rfl
      obtain ⟨z, hz⟩ := hT.exists_isCorner_beyond hsome hc₂
      refine CuspModel.IsArcCoefficient.of_square hV hy.rotate hz.rotate
        (by rw [Sym2.eq_swap]; exact ht) ?_
      simp only [hplain]
      rw [hsquare hy hz hlab, Finset.filter_false_of_mem fun b _ ⟨o, hb⟩ => hi b o hb,
        Finset.prod_empty, div_one]
  · -- the square around the loop, the tag changed at the enclosed puncture
    obtain ⟨b, u, g, rfl, hg, horb, ha, hl'⟩ := hl
    have hlo : IsLoopAround (Y l) (Y i) (CuspOrbit.mk b) :=
      ⟨b, u, g, rfl, hg, horb, ha, hl'⟩
    have hbu := hV.1 i _ ha.symm
    have hug := hV.1 l _ hl'.symm
    have c₀ := isCorner_of_turnsOnce hg (V.isEdge_of_label_eq_some hbu)
      (V.isEdge_of_label_eq_some hug)
    have c₁ := c₀.rotate
    have hin : IsInnerPair s(u, g • u) := (V.isInnerPair_iff hug).2 (hV.isInnerEdge l)
    obtain ⟨c, hc⟩ := hin u (g • u) rfl
    obtain ⟨t, ht⟩ := hT.exists_isCorner_beyond (by rw [hug]; rfl) hc
    have hgi : g⁻¹ • b = b := inv_smul_eq_iff.2 hg.smul_eq.symm
    have c₂ : IdealTriangulation.IsCorner V.label u b (g⁻¹ • u) := by
      have := ((isCorner_smul_iff (fun g x y => V.label_smul_mk g x y) g⁻¹).2 c₀).rotate.rotate
      rwa [inv_smul_smul, hgi] at this
    have hy_loop := hsquare c₁ ht hug
    rw [Finset.filter_false_of_mem fun m _ hm => hrel m l i hm ⟨_, hlo⟩, Finset.prod_empty,
      div_one] at hy_loop
    have hy_arc := hsquare c₀ c₂ hbu
    rw [Finset.prod_eq_single_of_mem l
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, hlo⟩)
      fun m hm hml => absurd (huniq' hlo (Finset.mem_filter.1 hm).2) hml] at hy_arc
    have hu : CuspOrbit.mk u ≠ (CuspOrbit.mk b : CuspOrbit C G) := fun e => by
      obtain ⟨k, hk⟩ := CuspOrbit.mk_eq_mk_iff.1 e
      exact horb k hk
    have htb : CuspOrbit.mk t ≠ (CuspOrbit.mk b : CuspOrbit C G) := by
      intro ho
      rcases eq_or_ne (V.label s(t, g • u)) (V.label s(t, u)) with he | he
      · obtain ⟨g', hg', hgu, horb'⟩ :=
          exists_turnsOnce_of_corner (T := V) ht.rotate.rotate he
        obtain ⟨-, e'⟩ := hg.eq_of_loop_eq (V.isSimplePair_of_isEdge
          (V.isEdge_of_label_eq_some hbu)).2 horb hg'
          (V.isSimplePair_of_isEdge ht.rotate.rotate.2.1).2 horb'
          (by rw [hgu, Sym2.eq_swap]) hVι
        exact c₁.ne_fst_snd e'.symm
      · have hp : IsPunctureCusp G t := CuspOrbit.isPunctureCusp_of_isPuncture
          ⟨b, ho.symm, hg.isPunctureCusp⟩
        have key : ∀ {w : C}, V.IsEdge s(t, w) → Quotient.mk _ s(t, w) = (Y i).1 := by
          intro w hw
          obtain ⟨j, hj⟩ := ((hV.isEdge_iff hw.ne).1 hw).resolve_left
            (not_not_intro (hp.isInnerPair hw.ne))
          rw [hj]
          refine congrArg Subtype.val ((hY.enclosed (S := T.arcSystem hι) hlo
            (mem_range_self l)).2 _ (mem_range_self j) ?_)
          obtain ⟨hji, hjs⟩ := ArcOrbit.isSimplePair_of_mk_eq hj
          rw [show Y j = ArcOrbit.mk _ hji hjs from Subtype.ext hj.symm]
          show CuspOrbit.mk b ∈ (ArcOrbit.mk _ hji hjs).ends
          rw [ArcOrbit.ends_mk, ← ho]
          exact mem_insert _ _
        exact he (label_eq_of_mk_eq ((key ht.rotate.rotate.2.1).trans
          (key (V.isEdge_comm.1 ht.rotate.rotate.2.2.2)).symm))
    have hV' : V.ArcsAt (Y ∘ Equiv.swap i l) ((Equiv.swap i l).toEmbedding.trans e) :=
      ⟨fun j s hs => hV.1 _ s hs, fun j hj => by
        obtain ⟨m, rfl⟩ := hV.2 j hj
        exact ⟨Equiv.swap i l m, by simp⟩⟩
    refine CuspModel.IsArcCoefficient.of_square hV' (p₁ := u) (q₁ := t) (r₁ := g • u) (s₁ := b)
      ht.rotate c₁.rotate (by simpa using hl'.symm) ?_
    have hone : symmDiff {(CuspOrbit.mk b : CuspOrbit C G)} ∅ = {CuspOrbit.mk b} :=
      symmDiff_bot (a := ({CuspOrbit.mk b} : Set (CuspOrbit C G)))
    rw [hone]
    have hgu : CuspOrbit.mk (g • u) = (CuspOrbit.mk u : CuspOrbit C G) :=
      CuspOrbit.mk_eq_mk_iff.2 ⟨g, rfl⟩
    have m₁ : mark {(CuspOrbit.mk b : CuspOrbit C G)} b = (b, true) := by
      simp [mark, hg.isPunctureCusp]
    have m₂ : ∀ {w : C}, CuspOrbit.mk w ≠ (CuspOrbit.mk b : CuspOrbit C G) →
        mark {(CuspOrbit.mk b : CuspOrbit C G)} w = (w, false) := fun h => by simp [mark, h]
    rw [m₁, m₂ hu, m₂ htb, m₂ (hgu ▸ hu)]
    have htag := M.coefficient_loop_tag E hT h4 hg false false (z := (t, false))
      (fun e => ht.ne_snd_thd e) (fun e => ht.ne_fst_thd e)
    simp only [Bool.not_false] at htag
    rw [htag, ← M.coefficient_half_turn E (u, false) (t, false), hy_loop,
      ← M.coefficient_half_turn E (b, false) (g⁻¹ • u, false), hy_arc]
    exact (mul_div_cancel _ _).symm

open Classical in
/-- **The start of the development.**  For a seed with the matrix of labelled arcs `Y` forming a
triangulation there are a triangulation with these arcs, a cusp model of a chart over it and an
evaluation with the rules of tagged flips in which the seed is that of the tagged arcs of `Y`. -/
theorem exists_start (hι : T.HasEnoughEdges) {Y : κ → ArcOrbit C G}
    (hinj : Function.Injective Y) (hY : (T.arcSystem hι).IsTriangulation (range Y))
    {A : SemifieldSeed P F κ} (hB : IsArcMatrix ι p cusp Y A.B) :
    ∃ (V : FareySet.IdealTriangulation G p cusp ι) (e : κ ↪ ι) (D : Type) (_ : Finite D)
      (H : Chart D (RationalFunctions (κ ⊕ κ))) (π : C × C × C → D)
      (M : CuspModel H G V.label π) (E : H.Evaluation P F),
      V.ArcsAt Y e ∧ V.HasEnoughEdges ∧ IsLabelling G V.label ∧
      E.coeff = SemifieldSeed.coeff ∧ M.ExchangeRules E ∧
      M.IsTaggedSeed E (fun i => (T.arcSystem hι).tag (Y i)) A ∧
      (∀ {a b : RationalFunctions (κ ⊕ κ)}, a ∈ H.pos → b ∈ H.pos →
        E.normalized a = E.normalized b → H.pos.value a = H.pos.value b) ∧
      (∀ {v x y : C}, IdealTriangulation.IsCorner V.label v x y →
        H.period (H.dest M.base (M.word x)) = 1 → V.label s(x, y) = V.label s(v, x)) ∧
      (∀ d, H.rot d ≠ d) ∧ ∀ d, E.normalized (H.x d) ∈ Submonoid.closure (range A.x) := by
  classical
  obtain ⟨V, e, hV⟩ := T.exists_arcsAt hι hinj hY
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := V.exists_surface
  have hπ : IsCornerMap G V.label T₀.side π := ⟨h1, h2, h3, h4⟩
  have hedge' : ∀ {j}, ¬ V.IsInnerEdge j → Function.partialInv e j = none := fun {j} hj => by
    rw [← Option.not_isSome_iff_eq_none]
    rintro hsome
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hsome
    rw [← (e.injective.isPartialInv i j).1 hi] at hj
    exact hj (hV.isInnerEdge i)
  obtain ⟨M, E, hco, hR, hseed, hν, hx, -⟩ :=
    exists_start_at hι hinj hY hB hV (Function.partialInv_left e.injective) hedge' T₀ hπ
  refine ⟨V, e, _, inferInstance, _, π, M, E, hV, hι, ⟨V.label_smul, V.exists_smul_eq,
    V.label_eq_none_of_isDiag, V.not_crosses, V.finite_crosses, V.exists_crosses, V.exists_three⟩,
    hco, hR, hseed, hν, fun hc h => M.label_eq_of_period_eq_one hπ hc h, fun d h => ?_,
    fun d => ?_⟩
  · simpa [sideChart, Chart.ofEdges, FareySet.Development.next] using congrArg Prod.snd h
  · rw [hx d]
    cases Function.partialInv e (T₀.side d.1 d.2) with
    | none => exact Submonoid.one_mem _
    | some i =>
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (mem_range_self i))
        (Submonoid.prod_mem _ fun b _ => Submonoid.subset_closure (mem_range_self b))

end Cluster.Farey
