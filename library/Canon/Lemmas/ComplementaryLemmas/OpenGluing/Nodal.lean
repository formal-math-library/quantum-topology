/-
Gluing of nodal surfaces along open marked points when nothing is contracted.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Components

/-!
# Gluing by nodes as a case of stable gluing

The composite of two surfaces with open marked points is glued by nodes, and then unstable discs are
contracted.  If the surface glued by nodes is stable, nothing is contracted and it is the composite.

## Main results

* `mem_special_nodal_inl`, `mem_special_nodal_inr`: the special points of the first stage.
* `isDisc_inl_iff`, `isDisc_inr_iff`: the discs of a disjoint union.
* `loops_nodal`: no disc of the first stage has just the two branches of one node.
* `isStableGluing_of_isGluing`: a surface glued by nodes is the composite.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)
open StableMappingClass.Moduli (image_connectedComponent_eq)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

/-- The special points of the first stage on a circle of `S` are those of `S`. -/
theorem mem_special_nodal_inl (i : Fin S.holes) (p : Fin S.holes × Circle) :
    Prod.map .inl id p ∈ (nodal S T).special (.inl i) ↔
      p.1 = i ∧ p ∈ range (specialPoints S.openIn S.openOut S.node) := by
  obtain ⟨j, ζ⟩ := p
  rw [mem_range_specialPoints]
  simp only [special, nodal, mem_ofPred_eq, mem_union, mem_range, Prod.map, Prod.ext_iff, id_eq,
    Sum.inl.injEq, reduceCtorEq, false_and, exists_false, false_or]
  refine and_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨z, (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨o, rfl⟩, hz⟩ <;>
      simp only [Sym2.mem_iff, Prod.ext_iff, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at hz
    · exact .inr ⟨k, hz⟩
    · exact .inl ⟨o, hz.1.symm, hz.2.symm⟩
  · rintro (⟨o, h⟩ | ⟨k, h⟩)
    · refine ⟨_, .inr ⟨o, rfl⟩, ?_⟩
      simp [Prod.ext_iff, h]
    · refine ⟨_, .inl (.inl ⟨k, rfl⟩), ?_⟩
      simpa [Prod.ext_iff] using h

/-- The special points of the first stage on a circle of `T` are those of `T`. -/
theorem mem_special_nodal_inr (i : Fin T.holes) (p : Fin T.holes × Circle) :
    Prod.map .inr id p ∈ (nodal S T).special (.inr i) ↔
      p.1 = i ∧ p ∈ range (specialPoints T.openIn T.openOut T.node) := by
  obtain ⟨j, ζ⟩ := p
  rw [mem_range_specialPoints]
  simp only [special, nodal, mem_ofPred_eq, mem_union, mem_range, Prod.map, Prod.ext_iff, id_eq,
    Sum.inr.injEq, reduceCtorEq, false_and, exists_false, false_or]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro (h | ⟨z, (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨o, rfl⟩, hz⟩)
    · exact .inr (.inl h)
    all_goals
      simp only [Sym2.mem_iff, Prod.ext_iff, Sum.inr.injEq, reduceCtorEq, false_and, or_false,
        false_or] at hz
    · exact .inr (.inr ⟨k, hz⟩)
    · exact .inl ⟨o, hz.1.symm, hz.2.symm⟩
  · rintro (⟨o, h⟩ | h | ⟨k, h⟩)
    · refine .inr ⟨_, .inr ⟨o, rfl⟩, ?_⟩
      simp [Prod.ext_iff, h]
    · exact .inl h
    · refine .inr ⟨_, .inl (.inr ⟨k, rfl⟩), ?_⟩
      simpa [Prod.ext_iff] using h

/-- The discs of the first surface remain discs in the disjoint union. -/
theorem isDisc_inl_iff (i : Fin S.holes) : IsDisc S T (.inl i) ↔
    Surface.HasGenus (connectedComponent (S.coords.point i)) 0 ∧
      ∀ j, S.coords.point j ∈ connectedComponent (S.coords.point i) → j = i := by
  refine and_congr (hasGenus_image .inl isClosed_range_inl _ 0) ⟨fun h j hj => ?_, ?_⟩
  · exact Sum.inl_injective (h (.inl j)
      ((apply_mem_connectedComponent .inl isClosed_range_inl _ _).2 hj))
  · rintro h (j | j) hj
    · exact congrArg _ (h j ((apply_mem_connectedComponent .inl isClosed_range_inl _ _).1 hj))
    · exact absurd hj (inr_notMem_connectedComponent_inl _ _)

/-- The discs of the second surface remain discs in the disjoint union. -/
theorem isDisc_inr_iff (i : Fin T.holes) : IsDisc S T (.inr i) ↔
    Surface.HasGenus (connectedComponent (T.coords.point i)) 0 ∧
      ∀ j, T.coords.point j ∈ connectedComponent (T.coords.point i) → j = i := by
  refine and_congr (hasGenus_image .inr isClosed_range_inr _ 0) ⟨fun h j hj => ?_, ?_⟩
  · exact Sum.inr_injective (h (.inr j)
      ((apply_mem_connectedComponent .inr isClosed_range_inr _ _).2 hj))
  · rintro h (j | j) hj
    · exact absurd hj (inl_notMem_connectedComponent_inr _ _)
    · exact congrArg _ (h j ((apply_mem_connectedComponent .inr isClosed_range_inr _ _).1 hj))

/-- The special points of the first stage on a circle of `S`, as a set. -/
theorem special_nodal_inl (i : Fin S.holes) : (nodal S T).special (.inl i) =
    Prod.map .inl id '' {p | p.1 = i ∧ p ∈ range (specialPoints S.openIn S.openOut S.node)} := by
  ext ⟨j | j, ζ⟩
  · rw [show ((Sum.inl j, ζ) : (Fin S.holes ⊕ Fin T.holes) × Circle) = Prod.map .inl id (j, ζ)
      from rfl, mem_special_nodal_inl,
      (Sum.inl_injective.prodMap injective_id).mem_set_image]
    rfl
  · refine iff_of_false (fun h => Sum.inr_ne_inl h.1) ?_
    rintro ⟨p, -, h⟩
    exact Sum.inl_ne_inr (congrArg Prod.fst h)

/-- The special points of the first stage on a circle of `T`, as a set. -/
theorem special_nodal_inr (i : Fin T.holes) : (nodal S T).special (.inr i) =
    Prod.map .inr id '' {p | p.1 = i ∧ p ∈ range (specialPoints T.openIn T.openOut T.node)} := by
  ext ⟨j | j, ζ⟩
  · refine iff_of_false (fun h => Sum.inl_ne_inr h.1) ?_
    rintro ⟨p, -, h⟩
    exact Sum.inr_ne_inl (congrArg Prod.fst h)
  · rw [show ((Sum.inr j, ζ) : (Fin S.holes ⊕ Fin T.holes) × Circle) = Prod.map .inr id (j, ζ)
      from rfl, mem_special_nodal_inr,
      (Sum.inr_injective.prodMap injective_id).mem_set_image]
    rfl

/-- A node of the first stage with both branches on one circle is a node of `S` or of `T`. -/
theorem exists_node_of_mem_node_nodal {q r : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (h : s(q, r) ∈ (nodal S T).node) (hqr : q.1 = r.1) :
    (∃ k, q.1 = .inl (S.node k).1.1) ∨ ∃ k, q.1 = .inr (T.node k).1.1 := by
  rcases h with (⟨k, hk⟩ | ⟨k, hk⟩) | ⟨o, ho⟩
  · rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨k, rfl⟩, .inl ⟨k, hqr⟩]
  · rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inr ⟨k, rfl⟩, .inr ⟨k, hqr⟩]
  · rcases Sym2.eq_iff.1 ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd hqr Sum.inl_ne_inr, absurd hqr Sum.inr_ne_inl]

/-- In the first stage no disc has just the two branches of one node. -/
theorem loops_nodal : (nodal S T).loops = ∅ := by
  refine eq_empty_of_forall_notMem fun i => ?_
  rintro ⟨hi, q, r, hqr, hsp⟩
  have hq : q.1 = i := (hsp.symm ▸ mem_insert q {r} : q ∈ (nodal S T).special i).1
  have hr : r.1 = i := (hsp.symm ▸ mem_insert_of_mem q rfl : r ∈ (nodal S T).special i).1
  have h2 : ((nodal S T).special i).ncard ≤ 2 :=
    hsp ▸ (ncard_insert_le q {r}).trans_eq (by rw [ncard_singleton])
  rcases exists_node_of_mem_node_nodal hqr (hq.trans hr.symm) with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain rfl := hq.symm.trans hk
    obtain ⟨h0, h1⟩ := (isDisc_inl_iff _).1 hi
    rw [special_nodal_inl,
      ncard_image_of_injective _ (Sum.inl_injective.prodMap injective_id)] at h2
    exact absurd (three_le_ncard_special S h0 h1 k (.inl rfl)) (by omega)
  · obtain rfl := hq.symm.trans hk
    obtain ⟨h0, h1⟩ := (isDisc_inr_iff _).1 hi
    rw [special_nodal_inr,
      ncard_image_of_injective _ (Sum.inr_injective.prodMap injective_id)] at h2
    exact absurd (three_le_ncard_special T h0 h1 k (.inl rfl)) (by omega)

/-- **If the surface glued by nodes is stable, it is the composite.** -/
theorem isStableGluing_of_isGluing {U : BorderedNodalSurface α γ} (h : S.IsGluing T U) :
    IsStableGluing S T U := by
  obtain ⟨e, σ, τ, hS, hT, hnode, hin, hout, hclosed, hlS, hlT⟩ := h
  refine ⟨nodal S T, .refl, e.toEquiv.symm, σ, ?_⟩
  intro f point label
  have hcont : Continuous e.toEquiv := e.mdifferentiable_toFun.continuous
  have hcont' : Continuous e.toEquiv.symm := e.mdifferentiable_invFun.continuous
  have hloop : ∀ z : Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle), ∀ p ∈ z,
      p.1 ∉ (nodal S T).loops := fun z p _ h => (loops_nodal ▸ h : p.1 ∈ (∅ : Set _)).elim
  refine ⟨e.mdifferentiable_invFun, (Homeomorph.mk e.toEquiv.symm hcont' hcont).isOpenEmbedding,
    ?_, ?_, ?_, ?_, ?_, ?_, hclosed, ?_, ?_⟩
  · rw [e.toEquiv.symm.surjective.range_eq]
    exact (eq_univ_of_forall fun x i hi => hi.elim).symm
  · rintro (i | i) -
    · exact ⟨e.toEquiv.symm_apply_eq.2 (hS i).1.symm, fun ζ =>
        e.toEquiv.symm_apply_eq.2 ((hS i).2 ζ).symm⟩
    · exact ⟨e.toEquiv.symm_apply_eq.2 (hT i).1.symm, fun ζ =>
        e.toEquiv.symm_apply_eq.2 ((hT i).2 ζ).symm⟩
  · intro j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact absurd ⟨i, fun h => h.elim, rfl⟩ hj
  · ext z
    constructor
    · rintro ⟨k, rfl⟩
      beta_reduce
      rw [hnode k]
      rcases τ k with a | b | o
      exacts [⟨_, ⟨.inl (.inl ⟨a, rfl⟩), hloop _⟩, rfl⟩, ⟨_, ⟨.inl (.inr ⟨b, rfl⟩), hloop _⟩, rfl⟩,
        ⟨_, ⟨.inr ⟨o, rfl⟩, hloop _⟩, rfl⟩]
    · rintro ⟨_, ⟨(⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨o, rfl⟩, -⟩, rfl⟩
      exacts [⟨τ.symm (.inl a), (hnode _).trans (by rw [τ.apply_symm_apply]; rfl)⟩,
        ⟨τ.symm (.inr (.inl b)), (hnode _).trans (by rw [τ.apply_symm_apply]; rfl)⟩,
        ⟨τ.symm (.inr (.inr o)), (hnode _).trans (by rw [τ.apply_symm_apply]; rfl)⟩]
  · funext o
    exact hin o
  · funext o
    exact hout o
  · rintro ⟨i | i, ζ⟩ - - -
    exacts [hlS (i, ζ), hlT (i, ζ)]
  · rw [loops_nodal]
    exact fun i hi => hi.elim

end ComplementaryLemmas.GluingStage
