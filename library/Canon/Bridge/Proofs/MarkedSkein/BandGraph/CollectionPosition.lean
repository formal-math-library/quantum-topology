/-
Simultaneous position of compatible collections of arcs and essential loops.
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionCurves
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.EdgeIsotopy
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopEdges
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelExists
import Canon.Bridge.Proofs.MarkedSkein.DisjointLoops
import Canon.Lemmas.MarkedSurface.BandGraph.CurveIsotopy
import Canon.Lemmas.MarkedSurface.BandGraph.LoopValue
import Canon.Lemmas.MarkedSurface.SnakeGraph.MinimalItinerary
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcDictionary
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationLift
import Canon.MarkedSurface.TaggedArc.Proofs.IdealFlip
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Position of a compatible collection

The arcs of a compatible collection are edges of one ideal triangulation. Its loops can be made
disjoint, and each of them can be moved off each of these edges; so one isotopy moves all of them
off all these edges. Hence the collection has representatives that meet only in marked points,
those of its arcs being edges.

## Main results

* `MarkedSurface.exists_representatives_on_edges`: simultaneous position, arcs on edges.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- Two classes of curves with a common representative are one class. -/
theorem CurveClass.IsRepresentative.unique [T2Space S] {a b : CurveClass (𝓡∂ 2) M} {K : Set S}
    (h : a.IsRepresentative K) (h' : b.IsRepresentative K) : a = b := by
  rcases a with γ | ℓ <;> rcases b with γ' | ℓ' <;> obtain ⟨hK, e⟩ := h <;>
    obtain ⟨hK', e'⟩ := h'
  · exact congrArg Sum.inl (e.symm.trans e')
  · obtain ⟨x, hx⟩ := hK.isIrreducible.2.2
    exact absurd hx (by rw [hK'.inter_marked_eq_empty]; exact notMem_empty x)
  · obtain ⟨x, hx⟩ := hK'.isIrreducible.2.2
    exact absurd hx (by rw [hK.inter_marked_eq_empty]; exact notMem_empty x)
  · exact congrArg Sum.inr (e.symm.trans e')

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- Finitely many classes of arcs and essential loops, no two of which cross, have representatives
that meet only in marked points, those of the arcs being closed edges of one realisation of an
ideal triangulation. -/
theorem exists_representatives_on_edges {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    {A : Finset (CurveClass (𝓡∂ 2) M)}
    (hA : (A : Set (CurveClass (𝓡∂ 2) M)).Pairwise CurveClass.Noncrossing) :
    ∃ (n : ℕ) (T : Fin n → Arc (𝓡∂ 2) M) (R : Realisation o T)
      (rep : CurveClass (𝓡∂ 2) M → Set S), (∀ a ∈ A, a.IsRepresentative (rep a)) ∧
      ((A : Set (CurveClass (𝓡∂ 2) M)).Pairwise fun a b => rep a ∩ rep b ⊆ ↑M) ∧
      ∀ γ, (Sum.inl γ : CurveClass (𝓡∂ 2) M) ∈ A → ∃ i,
        rep (Sum.inl γ) = closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have hSM : IsMarkedSurface (𝓡∂ 2) S (M : Set S) :=
    ⟨finrank_euclideanSpace_fin, M.finite_toSet⟩
  -- the arcs are edges of one triangulation
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  obtain ⟨U, -, hU⟩ := L.exists_subset_arcs
    (X := arcOrbit L '' {γ | (Sum.inl γ : CurveClass (𝓡∂ 2) M) ∈ A}) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      refine (compatible_arcOrbit_iff L a b).2 ?_
      rcases hA ha hb (fun e => hne (by rw [Sum.inl.inj e])) with e | ⟨K, K', hK, hK', hd⟩
      exacts [Or.inl (Sum.inl.inj e), Or.inr ⟨K, K', hK, hK', hd⟩])
  have hX : IsIdealTriangulation (arcOrbit L ⁻¹' U.arcs) := by
    rw [isIdealTriangulation_iff_image_arcOrbit L, image_preimage_eq _ (arcOrbit_surjective L)]
    exact U.maximal_arcs
  have := (hL.finite_and_ncard_eq hX hX).1.to_subtype
  obtain ⟨n, ⟨eT⟩⟩ := Finite.exists_equiv_fin ↥(arcOrbit L ⁻¹' U.arcs)
  set T : Fin n → Arc (𝓡∂ 2) M := fun i => (eT.symm i).1 with hT
  have hTinj : Function.Injective T := Subtype.val_injective.comp eT.symm.injective
  have hTrange : range T = arcOrbit L ⁻¹' U.arcs := by
    exact (eT.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe
  have hTA : ∀ γ, (Sum.inl γ : CurveClass (𝓡∂ 2) M) ∈ A → ∃ i, T i = γ := fun γ hγ => by
    have : γ ∈ range T := hTrange ▸ hU (mem_image_of_mem _ hγ)
    exact this
  obtain ⟨R⟩ := hL.exists_realisation hTinj (hTrange.symm ▸ hX)
  set e : Fin n → Set S := fun i =>
    closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) with he
  -- the loops, made disjoint
  have hfinL : Finite {ℓ // (Sum.inr ℓ : CurveClass (𝓡∂ 2) M) ∈ A} :=
    Finite.of_injective (fun ℓ => (⟨_, ℓ.2⟩ : A)) fun a b h =>
      Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
  obtain ⟨m, ⟨eL⟩⟩ := Finite.exists_equiv_fin {ℓ // (Sum.inr ℓ : CurveClass (𝓡∂ 2) M) ∈ A}
  have hrep : ∀ k : Fin m, ∃ K, EssentialLoop.IsRepresentative (eL.symm k).1 K := fun k => by
    obtain ⟨⟨K, hK⟩, e⟩ := Quot.exists_rep (eL.symm k).1
    exact ⟨K, hK, e⟩
  choose C₀ hC₀ using hrep
  have hcls : ∀ k k', k ≠ k' → (Sum.inr (eL.symm k).1 : CurveClass (𝓡∂ 2) M) ≠
      Sum.inr (eL.symm k').1 := fun k k' h e =>
    h (eL.symm.injective (Subtype.ext (Sum.inr.inj e)))
  have hloopM : ∀ {ℓ : EssentialLoop (𝓡∂ 2) M} {K}, ℓ.IsRepresentative K →
      K ∩ (M : Set S) = ∅ := fun h => h.1.inter_marked_eq_empty
  obtain ⟨C₁, hC₁, hC₁d⟩ := Canon.MarkedSurface.exists_disjoint_loops o hSM
    (fun x _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter, ncard_coe_finset]
      omega)
    C₀ (fun k => ⟨((hC₀ k).1.isIrreducible hbd).1, ((hC₀ k).1.isIrreducible hbd).2.1⟩)
    (fun k => hloopM (hC₀ k))
    (fun k k' hkk h => hcls k k' hkk (CurveClass.IsRepresentative.unique
      ((show CurveClass.IsRepresentative (Sum.inr (eL.symm k).1) (C₀ k) from hC₀ k).of_ambientIsotopic h)
      (show CurveClass.IsRepresentative (Sum.inr (eL.symm k').1) (C₀ k') from hC₀ k')))
    (fun k k' hkk => by
      rcases hA (eL.symm k).2 (eL.symm k').2 (hcls k k' hkk) with e | ⟨K, K', hK, hK', hd⟩
      · exact absurd e (hcls k k' hkk)
      · exact ⟨K, K', CurveClass.IsRepresentative.ambientIsotopic
            (show CurveClass.IsRepresentative (Sum.inr (eL.symm k).1) (C₀ k) from hC₀ k) hK,
          CurveClass.IsRepresentative.ambientIsotopic
            (show CurveClass.IsRepresentative (Sum.inr (eL.symm k').1) (C₀ k') from hC₀ k') hK',
          hd⟩)
  have hC₁r : ∀ k, CurveClass.IsRepresentative
      (Sum.inr (eL.symm k).1 : CurveClass (𝓡∂ 2) M) (C₁ k) :=
    fun k => CurveClass.IsRepresentative.of_ambientIsotopic
      (show CurveClass.IsRepresentative (Sum.inr (eL.symm k).1) (C₀ k) from hC₀ k) (hC₁ k)
  -- for each loop and each arc, the loop moved off the edge
  let P := {q : Fin m × Fin n // (Sum.inl (T q.2) : CurveClass (𝓡∂ 2) M) ∈ A}
  have hpair : ∀ q : P, ∃ K, EssentialLoop.IsRepresentative (eL.symm q.1.1).1 K ∧
      K ∩ e q.1.2 ⊆ ↑M := fun q => by
    rcases hA (eL.symm q.1.1).2 q.2 Sum.inr_ne_inl with e' | ⟨K, K', hK, hK', hd⟩
    · exact absurd e' Sum.inr_ne_inl
    obtain ⟨g, hc, h0, hfix, hge⟩ :=
      Arc.IsRepresentative.ambientIsotopic hK' (R.isRepresentative q.1.2)
    refine ⟨g 1 '' K, hK.of_ambientIsotopic ⟨g, hc, h0, hfix, rfl⟩, ?_⟩
    show g 1 '' K ∩ closure _ ⊆ _
    rw [← hge, ← image_inter (g 1).injective]
    exact (image_mono hd).trans ((image_congr (hfix 1)).trans (image_id' _)).subset
  choose Lp hLp hLpe using hpair
  -- a model with the disjoint loops in one group and each pair in its own
  obtain ⟨nP, ⟨eP⟩⟩ := Finite.exists_equiv_fin P
  let num : Fin (nP + 1) → ℕ := Fin.cons m fun _ => 2
  let cls : ∀ a, Fin (num a) → CurveClass (𝓡∂ 2) M := Fin.cons
    (fun k => .inr (eL.symm k).1) fun u =>
      ![.inr (eL.symm (eP.symm u).1.1).1, .inl (T (eP.symm u).1.2)]
  let C : ∀ a, Fin (num a) → Set S := Fin.cons C₁ fun u => ![Lp (eP.symm u), e (eP.symm u).1.2]
  have hC : ∀ a i, (cls a i).IsRepresentative (C a i) := fun a => by
    induction a using Fin.cases with
    | zero => exact hC₁r
    | succ u =>
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      exacts [hLp (eP.symm u), R.isRepresentative (eP.symm u).1.2]
  have hCd : ∀ a, Pairwise fun i j => C a i ∩ C a j ⊆ (↑M : Set S) := fun a => by
    induction a using Fin.cases with
    | zero =>
      intro k k' hne
      show C₁ k ∩ C₁ k' ⊆ _
      rw [(hC₁d hne).inter_eq]
      exact empty_subset _
    | succ u =>
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact hLpe (eP.symm u)
        | exact inter_comm (Lp (eP.symm u)) (e (eP.symm u).1.2) ▸ hLpe (eP.symm u)
  obtain ⟨tm, C', hiso', hd', hcurve⟩ := exists_triangulatedModel_of_groups R hbd C
    (fun a i => (hC a i).isIrreducible hbd) hCd
  choose D hDn hDc hDi using hcurve
  have hQ : ∀ a i, (cls a i).IsRepresentative (C' a i) := fun a i =>
    (hC a i).of_ambientIsotopic (hiso' a i)
  -- facts about the model
  have hback' : ∀ Z, tm.h.symm '' (tm.h '' Z) = Z := fun Z => by
    rw [← image_comp, tm.h.symm_comp_self, image_id]
  have hmodelM : tm.h.symm '' (M : Set S) = (tm.X.marked : Set tm.X.carrier) := by
    rw [← tm.image_marked, hback']
  have hmem : ∀ x : tm.X.carrier, x ∈ tm.X.marked ↔ tm.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← tm.image_marked, tm.h.injective.mem_set_image]
  have hB : tm.X.BoundaryMarked := fun x hx => by
    have := hbd _ ((hmem x).1 hx)
    rwa [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary tm.h,
      tm.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at this
  have hsphere : ¬ tm.X.HasOncePuncturedSphereComponent := by
    rintro ⟨x, -, hx⟩
    have : ConnectedSpace tm.X.carrier := tm.h.symm.surjective.connectedSpace tm.h.symm.continuous
    rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter] at hx
    have := congrArg ncard tm.image_marked
    rw [ncard_image_of_injective _ tm.h.injective, hx, ncard_coe_finset] at this
    omega
  have hirr : ∀ a i, (D a i).IsIrreducible := fun a i => by
    refine (D a i).isIrreducible_of_image (hDn a i) (hDc a i) ?_
    have := ((hQ a i).isIrreducible hbd).1.image tm.h.symm
    rwa [hmodelM, ← hDi a i, hback'] at this
  have hone : ∀ a i (k : Fin (D a i).numCurves), (D a i).component k = (D a i).image :=
    fun a i k => Subset.antisymm (subset_iUnion _ k) (iUnion_subset fun k' => by
      rw [show k' = k from Fin.ext (by have := k.2; have := k'.2; have := hDn a i; omega)])
  have hkind : ∀ a i (k : Fin (D a i).numCurves),
      (D a i).isArc k = false ↔ (cls a i).isRight = true := fun a i k => by
    rw [← Canon.MarkedSurface.CurveDiagram.component_inter_marked_eq_empty_iff, hone,
      ← image_eq_empty (f := tm.h), image_inter tm.h.injective, hDi, tm.image_marked]
    generalize hc : cls a i = c
    rcases c with γ | ℓ
    · have := ((hc ▸ hQ a i : CurveClass.IsRepresentative (Sum.inl γ) (C' a i))).1.isIrreducible.2.2
      simp [this.ne_empty]
    · have := ((hc ▸ hQ a i : CurveClass.IsRepresentative (Sum.inr ℓ) (C' a i))).1.inter_marked_eq_empty
      simp [this]
  -- all loops off all edges
  obtain ⟨Y, hY, hYe⟩ := Canon.MarkedSurface.exists_ambientIsotopic_disjoint_edges hB hsphere
    tm.U (fun k => D 0 k) (fun k => hDn 0 k) (fun k => hirr 0 k)
    (fun k i => (hkind 0 k i).2 rfl)
    (fun k k' hne => by
      refine (disjoint_image_iff tm.h.injective).1 ?_
      rw [hDi, hDi, disjoint_iff_inter_eq_empty]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hM : x ∈ (M : Set S) := hd' 0 hne hx
      have := hloopM (show EssentialLoop.IsRepresentative _ _ from hQ 0 k)
      exact notMem_empty x (this.subset ⟨hx.1, hM⟩))
    {u | ∃ i, (Sum.inl (T i) : CurveClass (𝓡∂ 2) M) ∈ A ∧ tm.edgeEquiv (.inl i) = u}
    (by
      rintro k u ⟨i, hi, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w, eP.symm w = ⟨(k, i), hi⟩ := ⟨eP ⟨(k, i), hi⟩, eP.symm_apply_apply _⟩
      let aw : Fin (nP + 1) := w.succ
      let i₀ : Fin (num aw) := (0 : Fin 2)
      let i₁ : Fin (num aw) := (1 : Fin 2)
      have hc₀ : cls aw i₀ = .inr (eL.symm k).1 := by
        show (![.inr (eL.symm (eP.symm w).1.1).1, .inl (T (eP.symm w).1.2)] : Fin 2 → CurveClass (𝓡∂ 2) M) 0 = _
        rw [hw]
        rfl
      have hc₁ : cls aw i₁ = .inl (T i) := by
        show (![.inr (eL.symm (eP.symm w).1.1).1, .inl (T (eP.symm w).1.2)] : Fin 2 → CurveClass (𝓡∂ 2) M) 1 = _
        rw [hw]
        rfl
      refine ⟨D aw i₀, hDn _ _, hirr _ _, fun l => (hkind _ _ l).2 (by rw [hc₀]; rfl), ?_,
        D aw i₁, hDc _ _, ?_, ?_⟩
      · have hmk : ∀ a i (j : Fin (D a i).numCurves),
            Canon.MarkedSurface.ClassicalSkeinAlgebra.mk (D a i) =
            Canon.MarkedSurface.ClassicalSkeinAlgebra.mk ((D a i).single j) := fun a i j =>
          Canon.MarkedSurface.ClassicalSkeinAlgebra.mk_eq_of_image_eq (by
            rw [Canon.MarkedSurface.CurveDiagram.single_image, hone])
        rw [hmk aw i₀ ⟨0, by rw [hDn]; exact one_pos⟩, hmk 0 k ⟨0, by rw [hDn]; exact one_pos⟩]
        refine Canon.MarkedSurface.CurveDiagram.mk_single_eq_of_ambientIsotopic
          ((hDc _ _).single _) ((hDc _ _).single _) ((hkind _ _ _).2 (by rw [hc₀]; rfl))
          ((hkind _ _ _).2 rfl) ?_
        rw [hone, hone]
        have := ((hc₀ ▸ hQ aw i₀ : CurveClass.IsRepresentative _ (C' aw i₀)).ambientIsotopic
          (show CurveClass.IsRepresentative (Sum.inr (eL.symm k).1) (C' 0 k) from hQ 0 k)).image
            tm.h.symm
        rwa [hmodelM, ← hDi aw i₀, ← hDi 0 k, hback', hback'] at this
      · refine tm.U.isEdgeLink_flatLink_of_ambientIsotopic tm.image_marked (hDn _ _) (fun l => ?_)
          (hDc _ _) ?_
        · by_contra hf
          rw [Bool.not_eq_true, hkind, hc₁] at hf
          exact Bool.false_ne_true hf
        · rw [hDi, Canon.IdealTriangulation.image_edge_eq_closure (tm.image_inner (.inl i))]
          exact CurveClass.IsRepresentative.ambientIsotopic (hc₁ ▸ hQ aw i₁)
            (show CurveClass.IsRepresentative (Sum.inl (T i)) _ from R.isRepresentative i)
      · rw [← image_subset_image_iff tm.h.injective, image_inter tm.h.injective, hDi, hDi,
          tm.image_marked]
        exact hd' aw (show (0 : Fin 2) ≠ 1 by decide))
  -- back on the surface
  have hback'' : AmbientIsotopic (↑M) (⋃ k, C' 0 k) (tm.h '' Y) := by
    have := hY.image tm.h
    rwa [tm.image_marked, image_iUnion, iUnion_congr fun k => hDi 0 k] at this
  obtain ⟨f, hfc, hf0, hffix, hfY⟩ := hback''
  let r : Fin m → Set S := fun k => f 1 '' C' 0 k
  have hr : ∀ k, EssentialLoop.IsRepresentative (eL.symm k).1 (r k) := fun k =>
    (hQ 0 k).of_ambientIsotopic ⟨f, hfc, hf0, hffix, rfl⟩
  have hrr : ∀ k k', k ≠ k' → r k ∩ r k' ⊆ ↑M := fun k k' hne => by
    show f 1 '' _ ∩ f 1 '' _ ⊆ _
    rw [← image_inter (f 1).injective]
    exact (image_mono (hd' 0 hne)).trans
      ((image_congr (hffix 1)).trans (image_id' _)).subset
  have hre : ∀ k i, (Sum.inl (T i) : CurveClass (𝓡∂ 2) M) ∈ A → r k ∩ e i ⊆ ↑M :=
    fun k i hi x hx => by
    by_contra hxM
    have hxY : x ∈ tm.h '' Y := hfY ▸ image_mono (subset_iUnion _ k) hx.1
    obtain ⟨y, hy, rfl⟩ := hxY
    refine disjoint_left.1 (hYe _ ⟨i, hi, rfl⟩) hy ?_
    rw [← tm.h.injective.mem_set_image, tm.image_inner]
    refine ⟨⟨_, hxM⟩, ?_, rfl⟩
    rw [← (R.triangulation.isClosed_edgeSet _).closure_eq]
    exact closure_subtype.2 hx.2
  refine ⟨n, T, R, Sum.elim (fun γ => if h : (Sum.inl γ : CurveClass (𝓡∂ 2) M) ∈ A then
      e (hTA γ h).choose else ∅)
    (fun ℓ => if h : (Sum.inr ℓ : CurveClass (𝓡∂ 2) M) ∈ A then r (eL ⟨ℓ, h⟩) else ∅), ?_, ?_,
    fun γ ha => ⟨(hTA γ ha).choose, by simp only [Sum.elim_inl, dif_pos ha, e]⟩⟩
  · rintro (γ | ℓ) ha <;> simp only [Sum.elim_inl, Sum.elim_inr, dif_pos ha]
    · show Arc.IsRepresentative γ _
      have := R.isRepresentative (hTA γ ha).choose
      rwa [(hTA γ ha).choose_spec] at this
    · show EssentialLoop.IsRepresentative ℓ _
      simpa using hr (eL ⟨ℓ, ha⟩)
  · rintro (γ | ℓ) ha (γ' | ℓ') hb hne <;>
      simp only [Finset.mem_coe] at ha hb <;>
      simp only [Sum.elim_inl, Sum.elim_inr, dif_pos ha, dif_pos hb]
    · refine R.closure_edgeSet_inter_subset fun h => hne ?_
      rw [← (hTA γ ha).choose_spec, h, (hTA γ' hb).choose_spec]
    · rw [inter_comm]
      exact hre _ _ ((hTA γ ha).choose_spec.symm ▸ ha)
    · exact hre _ _ ((hTA γ' hb).choose_spec.symm ▸ hb)
    · exact hrr _ _ fun h => hne (congrArg Sum.inr (Subtype.ext_iff.1 (eL.injective h)))

end MarkedSurface

end
