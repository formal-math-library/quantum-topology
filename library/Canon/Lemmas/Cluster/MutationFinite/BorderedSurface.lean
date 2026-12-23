import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.IdealRealization.InteriorEuler
import Canon.Lemmas.Surface.IdealRealization.LoopBoundary
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.IdealTriangulation.PuncturedBordered
import Canon.Lemmas.Surface.InteriorOpens
import Canon.Lemmas.Surface.TorusType
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# Glued triangles with at least three arcs form a bordered surface with marked points

Finitely many triangles glued into a connected space, with at least three edges that are sides
twice, form after adding the vertices a compact oriented surface in which the vertices are marked
points, none of the cases excluded by Fomin, Shapiro and Thurston: the Euler characteristic bounds
the number of these edges in each of those cases.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- Removing finitely many points from a surface of type `(g, 0, p)` adds as many punctures. -/
theorem IsOfType.compl_finite {X : Type*} [TopologicalSpace X] {g p : ℕ} (h : IsOfType X g 0 p)
    {C : Set X} (hC : C.Finite) : IsOfType ↥Cᶜ g 0 (p + C.ncard) := by
  classical
  obtain ⟨D, P, -, -, -, hcard, ⟨e⟩⟩ := h
  set ψ : X → standard g := fun x => (e x : standard g) with hψ
  have hψinj : Injective ψ := Subtype.val_injective.comp e.injective
  have hP : ∀ x : X, ψ x ∉ (P : Set (standard g)) := fun x hx => (e x).2 (Or.inr hx)
  have hrange : range ψ = (P : Set (standard g))ᶜ := by
    refine subset_antisymm (fun y ⟨x, hx⟩ => hx ▸ hP x) fun y hy => ?_
    refine ⟨e.symm ⟨y, ?_⟩, by simp [hψ]⟩
    rintro (h | h)
    · obtain ⟨j, -⟩ := mem_iUnion.1 h
      exact j.elim0
    · exact hy h
  refine ⟨fun j => Fin.elim0 j, P ∪ (hC.image ψ).toFinset, fun j => Fin.elim0 j,
    fun i => Fin.elim0 i, fun j => Fin.elim0 j, ?_, ⟨?_⟩⟩
  · rw [Finset.card_union_of_disjoint, hcard, ← Set.ncard_eq_toFinset_card _ (hC.image ψ),
      Set.ncard_image_of_injective _ hψinj]
    rw [Finset.disjoint_right]
    intro z hz hzP
    obtain ⟨x, -, rfl⟩ := (hC.image ψ).mem_toFinset.1 hz
    exact hP x hzP
  · have hemb : IsEmbedding fun x : ↥Cᶜ => ψ x.1 :=
      (IsEmbedding.subtypeVal.comp e.isEmbedding).comp IsEmbedding.subtypeVal
    refine hemb.toHomeomorph.trans (Homeomorph.setCongr ?_)
    ext y
    simp only [mem_range, Subtype.exists, mem_compl_iff, iUnion_of_empty, empty_union,
      Finset.coe_union, Set.Finite.coe_toFinset, mem_union, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩ (h | ⟨x', hx', h⟩)
      · exact hP x h
      · exact hx (hψinj h ▸ hx')
    · intro hy
      rw [not_or] at hy
      have hyP : y ∈ range ψ := by rw [hrange]; exact hy.1
      obtain ⟨x, rfl⟩ := hyP
      exact ⟨x, fun hx => hy.2 ⟨x, hx, rfl⟩, rfl⟩

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- A corner is glued to at most one following corner. -/
theorem cornerGlued_rightUnique (hs : SideLeTwo side) :
    Relator.RightUnique (CornerGlued side) := by
  intro p q q' hq hq'
  rcases hs (p.1, p.2) (q.1, q.2 + 2) (q'.1, q'.2 + 2) hq.2 (hq.2.symm.trans hq'.2) with h | h | h
  · exact absurd h hq.1
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (add_right_cancel h2)
  · exact absurd h hq'.1

/-- The start corners of two boundary sides are identified only if the sides are equal. -/
theorem eq_of_isBoundarySide_of_quot_eq (hs : SideLeTwo side) {p q : F × Fin 3}
    (hp : IsBoundarySide side p.1 p.2) (hq : IsBoundarySide side q.1 q.2)
    (h : Quot.mk (CornerGlued side) p = Quot.mk (CornerGlued side) q) : p = q := by
  have hterm : ∀ {p : F × Fin 3}, IsBoundarySide side p.1 p.2 →
      ∀ {r}, Relation.ReflTransGen (CornerGlued side) p r → p = r := by
    intro p hp r hr
    rcases hr.cases_head with rfl | ⟨c, hc, -⟩
    · rfl
    · exact absurd (hp _ hc.2.symm).symm hc.1
  have hjoin : Relation.Join (Relation.ReflTransGen (CornerGlued side)) p q := by
    have h' := Quot.eqvGen_exact h
    clear h hp hq hterm
    induction h' with
    | rel a b hab => exact ⟨b, Relation.ReflTransGen.single hab, Relation.ReflTransGen.refl⟩
    | refl a => exact ⟨a, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | symm a b _ ih =>
      obtain ⟨c, h1, h2⟩ := ih
      exact ⟨c, h2, h1⟩
    | trans a b c _ _ ih ih' =>
      obtain ⟨u, h1, h2⟩ := ih
      obtain ⟨v, h3, h4⟩ := ih'
      rcases Relation.ReflTransGen.total_of_right_unique (cornerGlued_rightUnique hs) h2 h3 with
        h | h
      · exact ⟨v, h1.trans h, h4⟩
      · exact ⟨u, h1, h4.trans h⟩
  obtain ⟨r, h1, h2⟩ := hjoin
  rw [hterm hp h1, hterm hq h2]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
  {j : IdealRealization side → K}

/-- In a compactification the boundary sides are at most as many as the added points on the
boundary. -/
theorem card_isBoundarySide_le_ncard [hs : Fact (SideLeTwo side)] [Finite F]
    [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) 1 K]
    (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) :
    Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} ≤
      (P ∩ (𝓡∂ 2).boundary K).ncard := by
  let c : {p : F × Fin 3 // IsBoundarySide side p.1 p.2} → K := fun s =>
    cornerLimit hP hj hr s.1
  have hcinj : Injective c := fun s s' h =>
    Subtype.ext (eq_of_isBoundarySide_of_quot_eq hs.out s.2 s'.2
      (quot_eq_of_cornerLimit_eq hs.out hP hj hr h))
  have hmem : range c ⊆ P ∩ (𝓡∂ 2).boundary K := by
    rintro _ ⟨s, rfl⟩
    refine ⟨cornerLimit_mem hP hj hr _, ?_⟩
    refine closure_minimal ?_ isClosed_boundary
      (cornerLimit_mem_closure_image_sideSet hP hj hr s.1.1 s.1.2)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (apply_mem_boundary_iff hj _).2 ((mk_mem_boundary_iff s.1.1 x).2 ⟨s.1.2, hx, s.2⟩)
  rw [← Nat.card_range_of_injective hcinj, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard hmem (hP.subset inter_subset_left)

/-- The sides are twice the edges that are sides twice, plus the boundary sides. -/
theorem three_mul_card_eq [Finite F] [Finite E] (hs : SideLeTwo side)
    (hsurj : ∀ e, ∃ f k, side f k = e) :
    3 * Nat.card F = 2 * Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} +
      Nat.card {p : F × Fin 3 // IsBoundarySide side p.1 p.2} := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (F × Fin 3)))
    (t := (Finset.univ : Finset E)) (f := fun p => side p.1 p.2) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  have hfib : ∀ e, (Finset.univ.filter fun p : F × Fin 3 => side p.1 p.2 = e).card =
      (if ∃! p : F × Fin 3, side p.1 p.2 = e then 1 else 2) := by
    intro e
    by_cases hu : ∃! p : F × Fin 3, side p.1 p.2 = e
    rotate_left
    · rw [if_neg hu]
      obtain ⟨f, k, hfk⟩ := hsurj e
      obtain ⟨q, hq, hne⟩ : ∃ q : F × Fin 3, side q.1 q.2 = e ∧ q ≠ (f, k) := by
        by_contra hno
        push Not at hno
        exact hu ⟨(f, k), hfk, hno⟩
      refine Finset.card_eq_two.2 ⟨(f, k), q, hne.symm, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hr => ?_, ?_⟩
      · rcases hs (f, k) q r (hfk.trans hq.symm) (hq.trans hr.symm) with h | h | h
        · exact absurd h hne.symm
        · exact Or.inr h.symm
        · exact Or.inl h.symm
      · rintro (rfl | rfl)
        exacts [hfk, hq]
    · rw [if_pos hu]
      obtain ⟨p, hp, huniq⟩ := hu
      refine Finset.card_eq_one.2 ⟨p, Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, fun r hr => ?_⟩⟩
      exact huniq r (Finset.mem_filter.1 hr).2
  simp only [hfib, Finset.sum_ite, Finset.sum_const, smul_eq_mul] at h
  rw [card_isBoundarySide_eq_card_existsUnique, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  omega

end IdealRealization

/-- A homeomorphic copy of the sphere has no boundary. -/
theorem boundary_eq_empty_of_homeomorph_sphere {K : Type*} [TopologicalSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) 1 K]
    (e : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (𝓡∂ 2).boundary K = ∅ := by
  have hint : (𝓡∂ 2).interior K = univ := by
    refine (interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin).trans
      (eq_univ_of_forall fun x => ?_)
    exact (isPlanarAt_homeomorph_iff (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm))).1
      (StandardModel.exists_chart 0 _)
  rw [← (𝓡∂ 2).compl_interior, hint, compl_univ]

/-- **Bordered surfaces from glued triangles.**  A connected space glued from finitely many
triangles with at least two edges that are sides twice is, with its vertices added, a bordered
surface with marked points, triangulated by these triangles; when there are two triangles and no
boundary side, it is asked that they have fewer than three vertices after the gluing. -/
theorem exists_isBordered_of_side {F E : Type} [Fintype F] [Finite E] (side : F → Fin 3 → E)
    (hs : SideLeTwo side) (hsurj : ∀ e, ∃ f k, side f k = e)
    [ConnectedSpace (IdealRealization side)]
    (harcs : 2 ≤ Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e})
    (hsph : Nat.card F = 2 → (∀ f k, ¬ IdealRealization.IsBoundarySide side f k) →
      Nat.card (Quot (CornerGlued side)) < 3) :
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : ConnectedSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) 1 S) (o : Manifold.Orientation (𝓡∂ 2) S) (M : Finset S)
      (T : PuncturedIdealTriangulation S (M : Set S) F E),
      MarkedSurface.IsBordered o M ∧ T.side = side := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have hne : Nonempty F := by
    obtain ⟨z⟩ := (inferInstance : ConnectedSpace (IdealRealization side)).toNonempty
    obtain ⟨f, -, -⟩ := IdealRealization.exists_rep z
    exact ⟨f⟩
  obtain ⟨K, _, _, _, oK, P, U, e, hcomp, ht2, hPfin, hPne, hmeet, hU, -⟩ :=
    IdealRealization.isPuncturedBordered_of_sideLeTwo (side := side)
  have : ConnectedSpace U := e.toHomeomorph.surjective.connectedSpace e.continuous
  have hK : ConnectedSpace K := connectedSpace_of_opens_eq_compl_finite hPfin hU
  set j : IdealRealization side → K := fun x => (e x : K) with hjdef
  have hj : IsOpenEmbedding j :=
    U.2.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding
  have hr : range j = Pᶜ := by
    rw [← hU]
    exact subset_antisymm (fun y ⟨x, hx⟩ => hx ▸ (e x).2)
      fun y hy => ⟨e.symm ⟨y, hy⟩, by simp [hjdef]⟩
  have hPcard := IdealRealization.ncard_eq_card_quot_cornerGlued hs hPfin hj hr
  obtain ⟨T, hT, -⟩ := IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding
    hs hsurj hPfin hj hr (hr ▸ dense_compl_of_finite hPfin) hPcard.ge
  have hM : (↑hPfin.toFinset : Set K) = P := hPfin.coe_toFinset
  refine ⟨K, inferInstance, ht2, hcomp, hK, inferInstance, inferInstance, oK, hPfin.toFinset,
    T.copy _ hM, ?_, hT⟩
  -- the count
  have hb := IdealRealization.card_isBoundarySide_le_ncard hPfin hj hr
  have hF := IdealRealization.three_mul_card_eq hs hsurj
  have hE : Nat.card E = Nat.card {p : F × Fin 3 // IdealRealization.IsBoundarySide side p.1 p.2} +
      Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} := by
    rw [IdealRealization.card_isBoundarySide_eq_card_existsUnique, ← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl fun e => ∃! p : F × Fin 3, side p.1 p.2 = e)).symm
  have count : ∀ q, IsOfType ((𝓡∂ 2).interior K) 0 0 q →
      q + (P ∩ (𝓡∂ 2).interior K).ncard + Nat.card E = 2 * Nat.card F + 2 := by
    intro q hq
    obtain ⟨φ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e hU
    set C : Set ((𝓡∂ 2).interior K) := Subtype.val ⁻¹' P
    have hC : C.Finite := hPfin.preimage Subtype.val_injective.injOn
    have hCcard : C.ncard = (P ∩ (𝓡∂ 2).interior K).ncard := by
      rw [← Set.ncard_image_of_injective C Subtype.val_injective,
        Subtype.image_preimage_coe, inter_comm]
    have hemb : IsEmbedding fun x : ↥Cᶜ => (x.1.1 : K) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have heq : range (fun x : ↥Cᶜ => (x.1.1 : K)) = (𝓡∂ 2).interior K \ P := by
      ext y
      constructor
      · rintro ⟨⟨⟨z, hz⟩, hzC⟩, rfl⟩
        exact ⟨hz, hzC⟩
      · rintro ⟨hz, hzP⟩
        exact ⟨⟨⟨y, hz⟩, hzP⟩, rfl⟩
    have h := ((hq.compl_finite hC).of_homeomorph
      (hemb.toHomeomorph.trans (Homeomorph.setCongr heq))).of_homeomorph φ.symm
    have := IdealRealization.two_mul_add_card_of_isOfType_interior hsurj h
    omega
  have disc : Nonempty (K ≃ₜ Metric.closedBall (0 : ℂ) 1) →
      Nat.card {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} + 3 ≤
        (P ∩ (𝓡∂ 2).boundary K).ncard + 3 * (P ∩ (𝓡∂ 2).interior K).ncard := by
    rintro ⟨φ⟩
    have := count 1 ((isOfType_closedBall_complex.of_homeomorph φ.symm).interior (𝓡∂ 2)
      finrank_euclideanSpace_fin)
    omega
  constructor
  · rw [← hPfin.toFinset_nonempty] at hPne
    exact hPne
  · intro x hx
    obtain ⟨p, hp, hpP⟩ := hmeet x hx
    exact ⟨p, hPfin.mem_toFinset.2 hpP, hp⟩
  · rintro ⟨φ⟩ hmem
    have hbd := boundary_eq_empty_of_homeomorph_sphere φ
    have htype : IsOfType K 0 0 0 :=
      (isOfType_of_homeomorph_standard (Homeomorph.refl _)).of_homeomorph
        (φ.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm)).symm
    have := count 0 (htype.interior (𝓡∂ 2) finrank_euclideanSpace_fin)
    have hint : P ∩ (𝓡∂ 2).interior K = P := by
      rw [inter_eq_left, ← (𝓡∂ 2).compl_boundary, hbd, compl_empty]
      exact subset_univ _
    rw [hint] at this
    have hb0 : Nat.card {p : F × Fin 3 // IdealRealization.IsBoundarySide side p.1 p.2} = 0 := by
      rw [hbd, inter_empty, ncard_empty] at hb
      omega
    rw [← Set.ncard_eq_toFinset_card P hPfin] at hmem
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    have h2 : Nat.card F = 2 := by omega
    have hnb : ∀ f k, ¬ IdealRealization.IsBoundarySide side f k := by
      intro f k hfk
      have : Nonempty {p : F × Fin 3 // IdealRealization.IsBoundarySide side p.1 p.2} :=
        ⟨⟨(f, k), hfk⟩⟩
      exact Nat.card_pos.ne' hb0
    have := hsph h2 hnb
    omega
  all_goals intro hd hcard
  all_goals have := disc hd
  all_goals rw [hM] at hcard ⊢
  all_goals omega

end Surface
