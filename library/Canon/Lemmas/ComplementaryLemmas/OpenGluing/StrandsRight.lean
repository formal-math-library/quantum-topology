/-
Gluing identity strands and one exceptional disc on the right.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Presents
import Mathlib.Order.Fin.Basic

/-!
# Exceptional discs on the right

If the second surface consists of discs with one incoming and one outgoing marked point, these are
contracted one after another, and the first surface is left.  A further disc with two incoming
points joins two outgoing points of the first surface by a node, and one with a single incoming
point forgets an outgoing point of the first surface.

## Main results

* `exists_strands_right`: the strands are contracted.
* `isStableGluing_of_isIdentity_right`, `isStableGluing_of_isSelfGluing_right`,
  `isStableGluing_of_isForgetting_right`: the three rules.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {P : Set (Fin β.numOpen)} {ι : Fin γ.numOpen → Fin β.numOpen}

/-- The circles of a surface that consists of discs bound discs in the disjoint union. -/
theorem isDisc_inr_of_isDiscUnion (hT : T.IsDiscUnion) (i : Fin T.holes) : IsDisc S T (.inr i) :=
  (isDisc_inr_iff i).2 (hT.2 i)

/-- Two incoming points on one disc, one of them on a strand, are equal. -/
theorem eq_of_fst_openIn_eq (hT : T.IsExceptionalIn P ι) {b : Fin β.numOpen} {c : Fin γ.numOpen}
    (h : (T.openIn b).1 = (T.openIn (ι c)).1) : b = ι c := by
  obtain ⟨-, -, hι, -, hb, -⟩ := hT
  rcases (hb b (ι c)).1 h with h | ⟨-, h⟩
  · exact h
  · exact absurd h (hι ▸ mem_range_self c : ι c ∈ Pᶜ)

/-- **Strands on the right are contracted one after another**: the outgoing point of a strand comes
to lie at the outgoing point of the first surface to which the strand was glued. -/
theorem exists_strands_right (hT : T.IsExceptionalIn P ι) (F : Finset (Fin γ.numOpen)) :
    ∃ G : GluingStage S T, Relation.ReflTransGen Contracts (nodal S T) G ∧
      G.contracted = (fun c => .inr (T.openOut c).1) '' (F : Set (Fin γ.numOpen)) ∧
      G.node = range (fun k => s(Prod.map .inl id (S.node k).1, Prod.map .inl id (S.node k).2)) ∪
        (fun b => s(Prod.map .inl id (S.openOut b), Prod.map .inr id (T.openIn b))) ''
          (ι '' (F : Set (Fin γ.numOpen)))ᶜ ∧
      (∀ o, G.openIn o = Prod.map .inl id (S.openIn o)) ∧
      ∀ c, G.openOut c = if c ∈ F then Prod.map .inl id (S.openOut (ι c))
        else Prod.map .inr id (T.openOut c) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨nodal S T, .refl, by simp [nodal], ?_, fun _ => rfl, fun c => by simp [nodal]⟩
    have : IsEmpty (Fin T.nodes) := hT.1.1 ▸ Fin.isEmpty
    have h0 : range (fun k => (s(Prod.map .inr id (T.node k).1, Prod.map .inr id (T.node k).2) :
        Sym2 ((Fin S.holes ⊕ Fin T.holes) × Circle))) = ∅ := range_eq_empty _
    simp [nodal, h0]
  | insert c₀ F hc₀ ih =>
    obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := ih
    have hι := hT.2.1.injective
    have hio := hT.2.2.2.2.2
    set q : (Fin S.holes ⊕ Fin T.holes) × Circle := Prod.map .inr id (T.openIn (ι c₀)) with hq
    set r : (Fin S.holes ⊕ Fin T.holes) × Circle := Prod.map .inl id (S.openOut (ι c₀)) with hr
    let c : (Fin S.holes ⊕ Fin T.holes) × Circle → (Fin S.holes ⊕ Fin T.holes) × Circle :=
      fun p => if p.1 = q.1 then r else p
    have hcl : ∀ p : Fin S.holes × Circle, c (Prod.map .inl id p) = Prod.map .inl id p := fun p =>
      if_neg Sum.inl_ne_inr
    have hcr : ∀ b, b ≠ ι c₀ → c (Prod.map .inr id (T.openIn b)) = Prod.map .inr id (T.openIn b) :=
      fun b hb => if_neg fun h => hb (eq_of_fst_openIn_eq hT (Sum.inr_injective h))
    have hco : ∀ a, (T.openOut a).1 = (T.openIn (ι c₀)).1 ↔ a = c₀ := fun a => by
      rw [hio a]
      exact ⟨fun h => hι (eq_of_fst_openIn_eq hT h), fun h => by rw [h]⟩
    refine ⟨⟨insert q.1 G.contracted, Sym2.map c '' (G.node \ {s(q, r)}), c ∘ G.openIn,
      c ∘ G.openOut⟩, hG.tail ⟨q, r, ?_, Sum.inl_ne_inr, isDisc_inr_of_isDiscUnion hT.1 _, ?_, rfl,
        rfl, rfl, rfl⟩, ?_, ?_, fun o => ?_, fun a => ?_⟩
    · rw [hnode, Sym2.eq_swap]
      exact .inr ⟨ι c₀, fun ⟨a, ha, h⟩ => hc₀ (hι h ▸ ha), rfl⟩
    · have hsub : G.special q.1 ⊆ {q, Prod.map .inr id (T.openOut c₀)} := by
        rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
        · rw [hin] at hp
          exact absurd hp Sum.inl_ne_inr
        · rw [hout] at hp ⊢
          split_ifs at hp ⊢ with ha
          · exact absurd hp Sum.inl_ne_inr
          · obtain rfl := (hco a).1 (Sum.inr_injective hp)
            exact .inr rfl
        · rw [hnode] at hz
          rcases hz with ⟨k, rfl⟩ | ⟨b, hb, rfl⟩
          · rcases Sym2.mem_iff.1 hpz with rfl | rfl <;> exact absurd hp Sum.inl_ne_inr
          · rcases Sym2.mem_iff.1 hpz with rfl | rfl
            · exact absurd hp Sum.inl_ne_inr
            · obtain rfl := eq_of_fst_openIn_eq hT (Sum.inr_injective hp)
              exact .inl rfl
      exact (encard_le_encard hsub).trans ((encard_insert_le _ _).trans_eq (by
        rw [encard_singleton]; rfl))
    · rw [Finset.coe_insert, image_insert_eq, hcon, hio c₀]
      rfl
    · rw [hnode]
      ext z
      constructor
      · rintro ⟨w, ⟨⟨k, rfl⟩ | ⟨b, hb, rfl⟩, hw⟩, rfl⟩
        · exact .inl ⟨k, by simp only [Sym2.map_mk, hcl]⟩
        · have hbc : b ≠ ι c₀ := fun h => hw (h ▸ Sym2.eq_swap)
          refine .inr ⟨b, ?_, by simp only [Sym2.map_mk, hcl, hcr b hbc]⟩
          rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_insert.1 ha with rfl | ha
          exacts [hbc rfl, hb ⟨a, ha, rfl⟩]
      · rintro (⟨k, rfl⟩ | ⟨b, hb, rfl⟩)
        · refine ⟨_, ⟨.inl ⟨k, rfl⟩, fun h => ?_⟩, by simp only [Sym2.map_mk, hcl]⟩
          rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;>
            exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
        · have hbc : b ≠ ι c₀ := fun h => hb ⟨c₀, Finset.mem_insert_self _ _, h.symm⟩
          refine ⟨_, ⟨.inr ⟨b, fun ⟨a, ha, h⟩ => hb ⟨a, Finset.mem_insert_of_mem ha, h⟩, rfl⟩,
            fun h => ?_⟩, by simp only [Sym2.map_mk, hcl, hcr b hbc]⟩
          rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
          · exact hbc (eq_of_fst_openIn_eq hT (Sum.inr_injective (congrArg Prod.fst h)))
    · exact (congrArg c (hin o)).trans (hcl _)
    · refine (congrArg c (hout a)).trans ?_
      by_cases ha : a = c₀
      · subst ha
        rw [if_neg hc₀, if_pos (Finset.mem_insert_self _ _)]
        exact if_pos (congrArg Sum.inr (hio a))
      · by_cases haF : a ∈ F
        · rw [if_pos haF, if_pos (Finset.mem_insert_of_mem haF), hcl]
        · rw [if_neg haF, if_neg (by simp [ha, haF])]
          exact if_neg fun h => ha ((hco a).1 (Sum.inr_injective h))

/-- A boundary circle lies in the component of the centre of its hole. -/
theorem boundaryParam_mem_connectedComponent {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {n : ℕ} (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ connectedComponent (c.point i) := by
  have hconn : IsPreconnected ((c.coord i).symm '' Metric.closedBall 0 1) :=
    (convex_closedBall _ _).isPreconnected.image _
      ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))
  refine hconn.subset_connectedComponent ?_ ⟨(ζ : ℂ)⁻¹, ?_, rfl⟩
  · exact ⟨0, Metric.mem_closedBall_self zero_le_one, by
      rw [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)]⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Circle.norm_coe, inv_one]

/-- Without nodes, every component has a hole. -/
theorem exists_mem_connectedComponent_point (hT : T.nodes = 0) (x : T.carrier) :
    ∃ i, x ∈ connectedComponent (T.coords.point i) := by
  have : IsEmpty (Fin T.nodes) := hT ▸ Fin.isEmpty
  obtain ⟨i, ζ, -, -, h⟩ := T.free_boundary x
  refine ⟨i, ?_⟩
  have key : ∀ {a b : T.carrier}, Relation.EqvGen (fun a b => b ∈ connectedComponent a ∨
      ∃ k, a = T.coords.boundaryParam (T.node k).1.1 (T.node k).1.2 ∧
        b = T.coords.boundaryParam (T.node k).2.1 (T.node k).2.2) a b →
      connectedComponent a = connectedComponent b := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases h with h | ⟨k, -⟩
      exacts [connectedComponent_eq h, isEmptyElim k]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ h1 h2 => exact h1.trans h2
  rw [connectedComponent_eq (boundaryParam_mem_connectedComponent T.coords i ζ), ← key h]
  exact mem_connectedComponent

/-- A surface of exceptional discs has no closed boundary. -/
theorem isEmpty_numClosed (hT : T.IsExceptionalIn P ι) : IsEmpty (Fin γ.numClosed) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨b, hb⟩ := hT.2.2.2.1 (T.closedOut c)
  exact T.special_not_closed (.inl b) ⟨c, hb.symm⟩

/-- **The first surface is left** when all discs of the second one have been contracted, with the
nodes and marked points of the stage. -/
theorem presents_left (hT : T.IsExceptionalIn P ι) {G : GluingStage S T}
    {U : BorderedNodalSurface α γ} {N : Set (Sym2 (Fin S.holes × Circle))}
    (hcon : G.contracted = range .inr) (hnode : G.node = Sym2.map (Prod.map .inl id) '' N)
    (hin : ∀ o, G.openIn o = Prod.map .inl id (S.openIn o))
    (hout : ∀ c, G.openOut c = Prod.map .inl id (S.openOut (ι c)))
    (e : RiemannSurface.Biholomorph S.carrier U.carrier) (σ : Fin S.holes ≃ Fin U.holes)
    (hc : ∀ i, e.toEquiv (S.coords.point i) = U.coords.point (σ i) ∧
      ∀ ζ, e.toEquiv (S.coords.boundaryParam i ζ) = U.coords.boundaryParam (σ i) ζ)
    (hU : range (fun k => s((U.node k).1, (U.node k).2)) = Sym2.map (fun q => (σ q.1, q.2)) '' N)
    (hUin : ∀ o, U.openIn o = (σ (S.openIn o).1, (S.openIn o).2))
    (hUout : ∀ c, U.openOut c = (σ (S.openOut (ι c)).1, (S.openOut (ι c)).2))
    (hl : ∀ q, q ∉ range (specialPoints S.openIn S.openOut S.node) →
      U.label (σ q.1, q.2) = S.label q) : G.Presents U := by
  have := isEmpty_numClosed hT
  choose b hb using hT.2.2.2.1
  have hcont : Continuous e.toEquiv := e.mdifferentiable_toFun.continuous
  have hcont' : Continuous e.toEquiv.symm := e.mdifferentiable_invFun.continuous
  refine presents_of_embedding (fun x => .inl (e.toEquiv.symm x))
    (Sum.elim σ fun j => σ (S.openOut (b j)).1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((ContMDiff.inl (I := 𝓘(ℂ)) (n := 1)).mdifferentiable one_ne_zero).comp
      e.mdifferentiable_invFun
  · exact IsOpenEmbedding.inl.comp (Homeomorph.mk e.toEquiv.symm hcont' hcont).isOpenEmbedding
  · ext x
    rw [hcon]
    rcases x with x | x
    · refine iff_of_true ⟨e.toEquiv x, congrArg _ (e.toEquiv.symm_apply_apply x)⟩ ?_
      rintro _ ⟨j, rfl⟩
      exact inl_notMem_connectedComponent_inr _ _
    · refine iff_of_false (fun ⟨y, hy⟩ => Sum.inl_ne_inr hy) fun h => ?_
      obtain ⟨j, hj⟩ := exists_mem_connectedComponent_point hT.1.1 x
      exact h (.inr j) ⟨j, rfl⟩ ((apply_mem_connectedComponent .inr isClosed_range_inr _ _).2 hj)
  · rintro (i | i) hi
    · exact ⟨congrArg _ (e.toEquiv.symm_apply_eq.2 (hc i).1.symm), fun ζ =>
        congrArg _ (e.toEquiv.symm_apply_eq.2 ((hc i).2 ζ).symm)⟩
    · exact absurd (hcon ▸ mem_range_self i) hi
  · intro j
    refine ⟨.inl (σ.symm j), fun h => ?_, σ.apply_symm_apply j⟩
    obtain ⟨i, hi⟩ := (hcon ▸ h : _ ∈ range Sum.inr)
    exact Sum.inr_ne_inl hi
  · intro i hi
    obtain ⟨j, rfl⟩ := (hcon ▸ hi : _ ∈ range Sum.inr)
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
    · rw [hin] at hp
      exact Sum.inl_ne_inr hp
    · rw [hout] at hp
      exact Sum.inl_ne_inr hp
    · obtain ⟨w, -, rfl⟩ := (hnode ▸ hz : z ∈ _)
      obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 hpz
      exact Sum.inl_ne_inr hp
  · rw [hU, hnode, image_image]
    congr 1
    funext z
    rw [Sym2.map_map]
    rfl
  · intro o
    rw [hUin, hin]
    rfl
  · intro c
    rw [hUout, hout]
    rfl
  · exact fun c => isEmptyElim c
  · rintro ⟨i | i, ζ⟩ h1 h2
    · refine hl (i, ζ) fun h => h2 ?_
      exact (mem_special_nodal_inl i (i, ζ)).2 ⟨rfl, h⟩
    · exact absurd (hcon ▸ mem_range_self i) h1

/-- The nodes of a surface, each as the unordered pair of its branches. -/
def nodePairs {α β : OpenClosedBoundary Λ} (S : BorderedNodalSurface α β) :
    Set (Sym2 (Fin S.holes × Circle)) := range fun k => s((S.node k).1, (S.node k).2)

/-- Gluing identity strands only: all of them are contracted. -/
theorem exists_stage_of_strands_right (hT : T.IsExceptionalIn ∅ ι) :
    ∃ G : GluingStage S T, Relation.ReflTransGen Contracts (nodal S T) G ∧
      G.contracted = range .inr ∧ G.node = Sym2.map (Prod.map .inl id) '' nodePairs S ∧
      (∀ o, G.openIn o = Prod.map .inl id (S.openIn o)) ∧
      ∀ c, G.openOut c = Prod.map .inl id (S.openOut (ι c)) := by
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_strands_right (S := S) hT Finset.univ
  have hι : range ι = univ := by rw [hT.2.2.1, compl_empty]
  refine ⟨G, hG, ?_, ?_, hin, fun c => (hout c).trans (if_pos (Finset.mem_univ c))⟩
  · rw [hcon, Finset.coe_univ, image_univ]
    refine Subset.antisymm (range_subset_iff.2 fun c => mem_range_self _) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, rfl⟩ := hT.2.2.2.1 j
    obtain ⟨c, rfl⟩ : b ∈ range ι := hι ▸ mem_univ b
    exact ⟨c, congrArg Sum.inr (hT.2.2.2.2.2 c)⟩
  · rw [hnode, Finset.coe_univ, image_univ, hι, compl_univ, image_empty, union_empty, nodePairs,
      ← range_comp]
    rfl

/-- Gluing identity strands and one disc with the incoming points `o` and perhaps one more: the
strands and the disc are contracted, the disc to outgoing `o` of the first surface. -/
theorem exists_stage_of_disc_right (hT : T.IsExceptionalIn P ι) {o o' : Fin β.numOpen}
    (ho : o ∈ P) (hP : P ⊆ {o, o'}) :
    ∃ G : GluingStage S T, Relation.ReflTransGen Contracts (nodal S T) G ∧
      G.contracted = range .inr ∧ G.node = Sym2.map (Prod.map .inl id) ''
        (nodePairs S ∪ (fun b => s(S.openOut b, S.openOut o)) '' (P \ {o})) ∧
      (∀ o, G.openIn o = Prod.map .inl id (S.openIn o)) ∧
      ∀ c, G.openOut c = Prod.map .inl id (S.openOut (ι c)) := by
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_strands_right (S := S) hT Finset.univ
  simp only [Finset.coe_univ, image_univ, hT.2.2.1, compl_compl, Finset.mem_univ, if_true]
    at hcon hnode hout
  have hPo : ∀ b, (T.openIn b).1 = (T.openIn o).1 ↔ b ∈ P := fun b => by
    rw [hT.2.2.2.2.1]
    exact ⟨fun h => h.elim (fun h => h ▸ ho) And.left, fun h => .inr ⟨h, ho⟩⟩
  set q : (Fin S.holes ⊕ Fin T.holes) × Circle := Prod.map .inr id (T.openIn o) with hq
  set r : (Fin S.holes ⊕ Fin T.holes) × Circle := Prod.map .inl id (S.openOut o) with hr
  let c : (Fin S.holes ⊕ Fin T.holes) × Circle → (Fin S.holes ⊕ Fin T.holes) × Circle :=
    fun p => if p.1 = q.1 then r else p
  have hcl : ∀ p : Fin S.holes × Circle, c (Prod.map .inl id p) = Prod.map .inl id p := fun p =>
    if_neg Sum.inl_ne_inr
  have hcr : ∀ b ∈ P, c (Prod.map .inr id (T.openIn b)) = r := fun b hb =>
    if_pos (congrArg Sum.inr ((hPo b).2 hb))
  refine ⟨⟨insert q.1 G.contracted, Sym2.map c '' (G.node \ {s(q, r)}), c ∘ G.openIn,
    c ∘ G.openOut⟩, hG.tail ⟨q, r, ?_, Sum.inl_ne_inr, isDisc_inr_of_isDiscUnion hT.1 _, ?_, rfl,
      rfl, rfl, rfl⟩, ?_, ?_, fun o => (congrArg c (hin o)).trans (hcl _),
    fun a => (congrArg c (hout a)).trans (hcl _)⟩
  · rw [hnode, Sym2.eq_swap]
    exact .inr ⟨o, ho, rfl⟩
  · have hsub : G.special q.1 ⊆ {q, Prod.map .inr id (T.openIn o')} := by
      rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
      · rw [hin] at hp
        exact absurd hp Sum.inl_ne_inr
      · rw [hout] at hp
        exact absurd hp Sum.inl_ne_inr
      · rw [hnode] at hz
        rcases hz with ⟨k, rfl⟩ | ⟨b, hb, rfl⟩
        · rcases Sym2.mem_iff.1 hpz with rfl | rfl <;> exact absurd hp Sum.inl_ne_inr
        · rcases Sym2.mem_iff.1 hpz with rfl | rfl
          · exact absurd hp Sum.inl_ne_inr
          · rcases hP hb with rfl | rfl
            exacts [.inl rfl, .inr rfl]
    exact (encard_le_encard hsub).trans ((encard_insert_le _ _).trans_eq (by
      rw [encard_singleton]; rfl))
  · refine Subset.antisymm (insert_subset ⟨_, rfl⟩ (hcon ▸ range_subset_iff.2 fun c => ⟨_, rfl⟩)) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, rfl⟩ := hT.2.2.2.1 j
    by_cases hb : b ∈ P
    · exact .inl (congrArg Sum.inr ((hPo b).2 hb))
    · obtain ⟨c, rfl⟩ : b ∈ range ι := hT.2.2.1 ▸ hb
      exact .inr (hcon ▸ ⟨c, congrArg Sum.inr (hT.2.2.2.2.2 c)⟩)
  · rw [hnode]
    ext z
    constructor
    · rintro ⟨w, ⟨⟨k, rfl⟩ | ⟨b, hb, rfl⟩, hw⟩, rfl⟩
      · exact ⟨_, .inl ⟨k, rfl⟩, by simp only [Sym2.map_mk, hcl]⟩
      · refine ⟨_, .inr ⟨b, ⟨hb, fun h => hw ?_⟩, rfl⟩, ?_⟩
        · obtain rfl : b = o := h
          exact Sym2.eq_swap
        · simp only [Sym2.map_mk, hcl, hcr b hb, hr]
    · rintro ⟨_, ⟨k, rfl⟩ | ⟨b, ⟨hb, hbo⟩, rfl⟩, rfl⟩
      · refine ⟨_, ⟨.inl ⟨k, rfl⟩, fun h => ?_⟩, by simp only [Sym2.map_mk, hcl]⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;>
          exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
      · refine ⟨_, ⟨.inr ⟨b, hb, rfl⟩, fun h => ?_⟩, by simp only [Sym2.map_mk, hcl, hcr b hb, hr]⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
        · have := S.injective_special (a₁ := .inr (.inl b)) (a₂ := .inr (.inl o))
            ((Sum.inl_injective.prodMap injective_id) h)
          exact hbo (Sum.inl_injective (Sum.inr_injective this))

/-- **Gluing the identity surface on the right is the identity.** -/
theorem isStableGluing_of_isIdentity_right {T : BorderedNodalSurface β β} (hT : T.IsIdentity) :
    IsStableGluing S T S := by
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_stage_of_strands_right (S := S) hT
  refine ⟨G, hG, presents_left hT hcon hnode hin hout
    { Equiv.refl S.carrier with
      mdifferentiable_toFun := mdifferentiable_id, mdifferentiable_invFun := mdifferentiable_id }
    (Equiv.refl _) (fun i => ⟨rfl, fun ζ => rfl⟩) ?_ (fun _ => rfl) (fun _ => rfl)
    fun _ _ => rfl⟩
  rw [show (Sym2.map fun q : Fin S.holes × Circle => (Equiv.refl (Fin S.holes) q.1, q.2)) = id from
    Sym2.map_id, image_id]
  rfl

/-- A strictly increasing map of a finite interval onto itself is the identity. -/
theorem eq_id_of_strictMono {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (h : range f = univ) : f = id :=
  (hf.range_inj strictMono_id).1 (h.trans range_id.symm)

/-- **A disc with two incoming points beside identity strands** joins the two outgoing points to
which it is glued by a node. -/
theorem isStableGluing_of_isSelfGluing_right {U : BorderedNodalSurface α γ} {o o' : Fin β.numOpen}
    (hT : T.IsExceptionalIn {o, o'} ι) (hU : S.IsSelfGluing (.inr o) (.inr o') U) :
    IsStableGluing S T U := by
  obtain ⟨hne, e, σ, τ, ιIn, ιOut, κ, hιIn, hrIn, hιOut, hrOut, -, -, hc, hnode', hin', hout', -,
    hl⟩ := hU
  have hoo : o' ≠ o := fun h => hne (h ▸ rfl)
  obtain rfl : ιIn = id := eq_id_of_strictMono hιIn (by rw [hrIn]; ext; simp)
  obtain rfl : ιOut = ι := (hιOut.range_inj hT.2.1).1 (by rw [hrOut, hT.2.2.1]; ext; simp)
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ :=
    exists_stage_of_disc_right (S := S) hT (mem_insert o {o'}) Subset.rfl
  refine ⟨G, hG, presents_left hT hcon hnode hin hout e σ hc ?_ hin' hout' hl⟩
  rw [show (fun k => s((U.node k).1, (U.node k).2)) = Sum.elim _ _ ∘ τ from funext hnode',
    τ.surjective.range_comp, Sum.elim_range, image_union, nodePairs, ← range_comp, range_const,
    insert_sdiff_of_mem _ (mem_singleton o), sdiff_singleton_eq_self (fun h => hoo (id h.symm)),
    image_singleton, image_singleton, Sym2.map_mk, Sym2.eq_swap]
  rfl

/-- **A disc with one incoming point beside identity strands** forgets the outgoing point to which
it is glued. -/
theorem isStableGluing_of_isForgetting_right {U : BorderedNodalSurface α γ} {o : Fin β.numOpen}
    (hT : T.IsExceptionalIn {o} ι) (hU : S.IsForgetting (.inr o) U) : IsStableGluing S T U := by
  obtain ⟨e, σ, τ, ιIn, ιOut, κ, hιIn, hrIn, hιOut, hrOut, -, -, hc, hnode', hin', hout', -, hl⟩ :=
    hU
  obtain rfl : ιIn = id := eq_id_of_strictMono hιIn (by rw [hrIn]; ext; simp)
  obtain rfl : ιOut = ι := (hιOut.range_inj hT.2.1).1 (by rw [hrOut, hT.2.2.1]; ext; simp)
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ :=
    exists_stage_of_disc_right (S := S) hT (mem_singleton o) (subset_insert o {o})
  refine ⟨G, hG, presents_left hT hcon hnode hin hout e σ hc ?_ hin' hout' hl⟩
  rw [show (fun k => s((U.node k).1, (U.node k).2)) = (fun a => Sym2.map _
    s((S.node a).1, (S.node a).2)) ∘ τ from funext hnode', τ.surjective.range_comp, sdiff_self,
    image_empty, union_empty, nodePairs, ← range_comp]
  rfl

end ComplementaryLemmas.GluingStage
