/-
Gluing identity strands and one exceptional disc on the left.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.StrandsRight

/-!
# Exceptional discs on the left

If the first surface consists of discs with one incoming and one outgoing marked point, these are
contracted one after another, and the second surface is left.  A further disc with two outgoing
points joins two incoming points of the second surface by a node, and one with a single outgoing
point forgets an incoming point of the second surface.

## Main results

* `exists_strands_left`: the strands are contracted.
* `isStableGluing_of_isIdentity_left`, `isStableGluing_of_isSelfGluing_left`,
  `isStableGluing_of_isForgetting_left`: the three rules.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

open BorderedNodalSurface (specialPoints)

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {D : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {P : Set (Fin β.numOpen)} {ι : Fin α.numOpen → Fin β.numOpen}

/-- The circles of a surface that consists of discs bound discs in the disjoint union. -/
theorem isDisc_inl_of_isDiscUnion (hD : D.IsDiscUnion) (i : Fin D.holes) : IsDisc D T (.inl i) :=
  (isDisc_inl_iff i).2 (hD.2 i)

/-- Two outgoing points on one disc, one of them on a strand, are equal. -/
theorem eq_of_fst_openOut_eq (hD : D.IsExceptionalOut P ι) {b : Fin β.numOpen} {a : Fin α.numOpen}
    (h : (D.openOut b).1 = (D.openOut (ι a)).1) : b = ι a := by
  obtain ⟨-, -, hι, -, hb, -⟩ := hD
  rcases (hb b (ι a)).1 h with h | ⟨-, h⟩
  · exact h
  · exact absurd h (hι ▸ mem_range_self a : ι a ∈ Pᶜ)

/-- **Strands on the left are contracted one after another**: the incoming point of a strand comes
to lie at the incoming point of the second surface to which the strand was glued. -/
theorem exists_strands_left (hD : D.IsExceptionalOut P ι) (F : Finset (Fin α.numOpen)) :
    ∃ G : GluingStage D T, Relation.ReflTransGen Contracts (nodal D T) G ∧
      G.contracted = (fun a => .inl (D.openIn a).1) '' (F : Set (Fin α.numOpen)) ∧
      G.node = range (fun k => s(Prod.map .inr id (T.node k).1, Prod.map .inr id (T.node k).2)) ∪
        (fun b => s(Prod.map .inl id (D.openOut b), Prod.map .inr id (T.openIn b))) ''
          (ι '' (F : Set (Fin α.numOpen)))ᶜ ∧
      (∀ a, G.openIn a = if a ∈ F then Prod.map .inr id (T.openIn (ι a))
        else Prod.map .inl id (D.openIn a)) ∧
      ∀ c, G.openOut c = Prod.map .inr id (T.openOut c) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨nodal D T, .refl, by simp [nodal], ?_, fun a => by simp [nodal], fun _ => rfl⟩
    have : IsEmpty (Fin D.nodes) := hD.1.1 ▸ Fin.isEmpty
    have h0 : range (fun k => (s(Prod.map .inl id (D.node k).1, Prod.map .inl id (D.node k).2) :
        Sym2 ((Fin D.holes ⊕ Fin T.holes) × Circle))) = ∅ := range_eq_empty _
    simp [nodal, h0]
  | insert a₀ F ha₀ ih =>
    obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := ih
    have hι := hD.2.1.injective
    have hio := hD.2.2.2.2.2
    set q : (Fin D.holes ⊕ Fin T.holes) × Circle := Prod.map .inl id (D.openOut (ι a₀)) with hq
    set r : (Fin D.holes ⊕ Fin T.holes) × Circle := Prod.map .inr id (T.openIn (ι a₀)) with hr
    let c : (Fin D.holes ⊕ Fin T.holes) × Circle → (Fin D.holes ⊕ Fin T.holes) × Circle :=
      fun p => if p.1 = q.1 then r else p
    have hcr : ∀ p : Fin T.holes × Circle, c (Prod.map .inr id p) = Prod.map .inr id p := fun p =>
      if_neg Sum.inr_ne_inl
    have hcl : ∀ b, b ≠ ι a₀ →
        c (Prod.map .inl id (D.openOut b)) = Prod.map .inl id (D.openOut b) :=
      fun b hb => if_neg fun h => hb (eq_of_fst_openOut_eq hD (Sum.inl_injective h))
    have hco : ∀ a, (D.openIn a).1 = (D.openOut (ι a₀)).1 ↔ a = a₀ := fun a => by
      rw [hio a]
      exact ⟨fun h => hι (eq_of_fst_openOut_eq hD h), fun h => by rw [h]⟩
    refine ⟨⟨insert q.1 G.contracted, Sym2.map c '' (G.node \ {s(q, r)}), c ∘ G.openIn,
      c ∘ G.openOut⟩, hG.tail ⟨q, r, ?_, Sum.inr_ne_inl, isDisc_inl_of_isDiscUnion hD.1 _, ?_, rfl,
        rfl, rfl, rfl⟩, ?_, ?_, fun a => ?_, fun o => ?_⟩
    · rw [hnode]
      exact .inr ⟨ι a₀, fun ⟨a, ha, h⟩ => ha₀ (hι h ▸ ha), rfl⟩
    · have hsub : G.special q.1 ⊆ {q, Prod.map .inl id (D.openIn a₀)} := by
        rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
        · rw [hin] at hp ⊢
          split_ifs at hp ⊢ with ha
          · exact absurd hp Sum.inr_ne_inl
          · obtain rfl := (hco a).1 (Sum.inl_injective hp)
            exact .inr rfl
        · rw [hout] at hp
          exact absurd hp Sum.inr_ne_inl
        · rw [hnode] at hz
          rcases hz with ⟨k, rfl⟩ | ⟨b, hb, rfl⟩
          · rcases Sym2.mem_iff.1 hpz with rfl | rfl <;> exact absurd hp Sum.inr_ne_inl
          · rcases Sym2.mem_iff.1 hpz with rfl | rfl
            · obtain rfl := eq_of_fst_openOut_eq hD (Sum.inl_injective hp)
              exact .inl rfl
            · exact absurd hp Sum.inr_ne_inl
      exact (encard_le_encard hsub).trans ((encard_insert_le _ _).trans_eq (by
        rw [encard_singleton]; rfl))
    · rw [Finset.coe_insert, image_insert_eq, hcon, hio a₀]
      rfl
    · rw [hnode]
      ext z
      constructor
      · rintro ⟨w, ⟨⟨k, rfl⟩ | ⟨b, hb, rfl⟩, hw⟩, rfl⟩
        · exact .inl ⟨k, by simp only [Sym2.map_mk, hcr]⟩
        · have hbc : b ≠ ι a₀ := fun h => hw (h ▸ rfl)
          refine .inr ⟨b, ?_, by simp only [Sym2.map_mk, hcr, hcl b hbc]⟩
          rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_insert.1 ha with rfl | ha
          exacts [hbc rfl, hb ⟨a, ha, rfl⟩]
      · rintro (⟨k, rfl⟩ | ⟨b, hb, rfl⟩)
        · refine ⟨_, ⟨.inl ⟨k, rfl⟩, fun h => ?_⟩, by simp only [Sym2.map_mk, hcr]⟩
          rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;>
            exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
        · have hbc : b ≠ ι a₀ := fun h => hb ⟨a₀, Finset.mem_insert_self _ _, h.symm⟩
          refine ⟨_, ⟨.inr ⟨b, fun ⟨a, ha, h⟩ => hb ⟨a, Finset.mem_insert_of_mem ha, h⟩, rfl⟩,
            fun h => ?_⟩, by simp only [Sym2.map_mk, hcr, hcl b hbc]⟩
          rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
          · exact hbc (eq_of_fst_openOut_eq hD (Sum.inl_injective (congrArg Prod.fst h)))
          · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
    · refine (congrArg c (hin a)).trans ?_
      by_cases ha : a = a₀
      · subst ha
        rw [if_neg ha₀, if_pos (Finset.mem_insert_self _ _)]
        exact if_pos (congrArg Sum.inl (hio a))
      · by_cases haF : a ∈ F
        · rw [if_pos haF, if_pos (Finset.mem_insert_of_mem haF), hcr]
        · rw [if_neg haF, if_neg (by simp [ha, haF])]
          exact if_neg fun h => ha ((hco a).1 (Sum.inl_injective h))
    · exact (congrArg c (hout o)).trans (hcr _)

/-- **The second surface is left** when all discs of the first one have been contracted, with the
nodes and marked points of the stage. -/
theorem presents_right (hD : D.IsExceptionalOut P ι) {G : GluingStage D T}
    {U : BorderedNodalSurface α γ} {N : Set (Sym2 (Fin T.holes × Circle))}
    (hcon : G.contracted = range .inl) (hnode : G.node = Sym2.map (Prod.map .inr id) '' N)
    (hin : ∀ a, G.openIn a = Prod.map .inr id (T.openIn (ι a)))
    (hout : ∀ c, G.openOut c = Prod.map .inr id (T.openOut c))
    (e : RiemannSurface.Biholomorph T.carrier U.carrier) (σ : Fin T.holes ≃ Fin U.holes)
    (hc : ∀ i, e.toEquiv (T.coords.point i) = U.coords.point (σ i) ∧
      ∀ ζ, e.toEquiv (T.coords.boundaryParam i ζ) = U.coords.boundaryParam (σ i) ζ)
    (hU : range (fun k => s((U.node k).1, (U.node k).2)) = Sym2.map (fun q => (σ q.1, q.2)) '' N)
    (hUin : ∀ a, U.openIn a = (σ (T.openIn (ι a)).1, (T.openIn (ι a)).2))
    (hUout : ∀ c, U.openOut c = (σ (T.openOut c).1, (T.openOut c).2))
    (hUclosed : ∀ c, U.closedOut c = σ (T.closedOut c) ∧ U.closedMark c = T.closedMark c)
    (hl : ∀ q, q ∉ range (specialPoints T.openIn T.openOut T.node) →
      U.label (σ q.1, q.2) = T.label q) : G.Presents U := by
  choose b hb using hD.2.2.2.1
  have hcont : Continuous e.toEquiv := e.mdifferentiable_toFun.continuous
  have hcont' : Continuous e.toEquiv.symm := e.mdifferentiable_invFun.continuous
  refine presents_of_embedding (fun x => .inr (e.toEquiv.symm x))
    (Sum.elim (fun j => σ (T.openIn (b j)).1) σ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ((ContMDiff.inr (I := 𝓘(ℂ)) (n := 1)).mdifferentiable one_ne_zero).comp
      e.mdifferentiable_invFun
  · exact IsOpenEmbedding.inr.comp (Homeomorph.mk e.toEquiv.symm hcont' hcont).isOpenEmbedding
  · ext x
    rw [hcon]
    rcases x with x | x
    · refine iff_of_false (fun ⟨y, hy⟩ => Sum.inr_ne_inl hy) fun h => ?_
      obtain ⟨j, hj⟩ := exists_mem_connectedComponent_point hD.1.1 x
      exact h (.inl j) ⟨j, rfl⟩ ((apply_mem_connectedComponent .inl isClosed_range_inl _ _).2 hj)
    · refine iff_of_true ⟨e.toEquiv x, congrArg _ (e.toEquiv.symm_apply_apply x)⟩ ?_
      rintro _ ⟨j, rfl⟩
      exact inr_notMem_connectedComponent_inl _ _
  · rintro (i | i) hi
    · exact absurd (hcon ▸ mem_range_self i) hi
    · exact ⟨congrArg _ (e.toEquiv.symm_apply_eq.2 (hc i).1.symm), fun ζ =>
        congrArg _ (e.toEquiv.symm_apply_eq.2 ((hc i).2 ζ).symm)⟩
  · intro j
    refine ⟨.inr (σ.symm j), fun h => ?_, σ.apply_symm_apply j⟩
    obtain ⟨i, hi⟩ := (hcon ▸ h : _ ∈ range Sum.inl)
    exact Sum.inl_ne_inr hi
  · intro i hi
    obtain ⟨j, rfl⟩ := (hcon ▸ hi : _ ∈ range Sum.inl)
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
    · rw [hin] at hp
      exact Sum.inr_ne_inl hp
    · rw [hout] at hp
      exact Sum.inr_ne_inl hp
    · obtain ⟨w, -, rfl⟩ := (hnode ▸ hz : z ∈ _)
      obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 hpz
      exact Sum.inr_ne_inl hp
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
  · exact hUclosed
  · rintro ⟨i | i, ζ⟩ h1 h2
    · exact absurd (hcon ▸ mem_range_self i) h1
    · refine hl (i, ζ) fun h => h2 ?_
      exact (mem_special_nodal_inr i (i, ζ)).2 ⟨rfl, h⟩

/-- Gluing identity strands only: all of them are contracted. -/
theorem exists_stage_of_strands_left (hD : D.IsExceptionalOut ∅ ι) :
    ∃ G : GluingStage D T, Relation.ReflTransGen Contracts (nodal D T) G ∧
      G.contracted = range .inl ∧ G.node = Sym2.map (Prod.map .inr id) '' nodePairs T ∧
      (∀ a, G.openIn a = Prod.map .inr id (T.openIn (ι a))) ∧
      ∀ c, G.openOut c = Prod.map .inr id (T.openOut c) := by
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_strands_left (T := T) hD Finset.univ
  have hι : range ι = univ := by rw [hD.2.2.1, compl_empty]
  refine ⟨G, hG, ?_, ?_, fun a => (hin a).trans (if_pos (Finset.mem_univ a)), hout⟩
  · rw [hcon, Finset.coe_univ, image_univ]
    refine Subset.antisymm (range_subset_iff.2 fun c => mem_range_self _) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, rfl⟩ := hD.2.2.2.1 j
    obtain ⟨a, rfl⟩ : b ∈ range ι := hι ▸ mem_univ b
    exact ⟨a, congrArg Sum.inl (hD.2.2.2.2.2 a)⟩
  · rw [hnode, Finset.coe_univ, image_univ, hι, compl_univ, image_empty, union_empty, nodePairs,
      ← range_comp]
    rfl

/-- Gluing identity strands and one disc with the outgoing points `o` and perhaps one more: the
strands and the disc are contracted, the disc to incoming `o` of the second surface. -/
theorem exists_stage_of_disc_left (hD : D.IsExceptionalOut P ι) {o o' : Fin β.numOpen}
    (ho : o ∈ P) (hP : P ⊆ {o, o'}) :
    ∃ G : GluingStage D T, Relation.ReflTransGen Contracts (nodal D T) G ∧
      G.contracted = range .inl ∧ G.node = Sym2.map (Prod.map .inr id) ''
        (nodePairs T ∪ (fun b => s(T.openIn b, T.openIn o)) '' (P \ {o})) ∧
      (∀ a, G.openIn a = Prod.map .inr id (T.openIn (ι a))) ∧
      ∀ c, G.openOut c = Prod.map .inr id (T.openOut c) := by
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_strands_left (T := T) hD Finset.univ
  simp only [Finset.coe_univ, image_univ, hD.2.2.1, compl_compl, Finset.mem_univ, if_true]
    at hcon hnode hin
  have hPo : ∀ b, (D.openOut b).1 = (D.openOut o).1 ↔ b ∈ P := fun b => by
    rw [hD.2.2.2.2.1]
    exact ⟨fun h => h.elim (fun h => h ▸ ho) And.left, fun h => .inr ⟨h, ho⟩⟩
  set q : (Fin D.holes ⊕ Fin T.holes) × Circle := Prod.map .inl id (D.openOut o) with hq
  set r : (Fin D.holes ⊕ Fin T.holes) × Circle := Prod.map .inr id (T.openIn o) with hr
  let c : (Fin D.holes ⊕ Fin T.holes) × Circle → (Fin D.holes ⊕ Fin T.holes) × Circle :=
    fun p => if p.1 = q.1 then r else p
  have hcr : ∀ p : Fin T.holes × Circle, c (Prod.map .inr id p) = Prod.map .inr id p := fun p =>
    if_neg Sum.inr_ne_inl
  have hcl : ∀ b ∈ P, c (Prod.map .inl id (D.openOut b)) = r := fun b hb =>
    if_pos (congrArg Sum.inl ((hPo b).2 hb))
  refine ⟨⟨insert q.1 G.contracted, Sym2.map c '' (G.node \ {s(q, r)}), c ∘ G.openIn,
    c ∘ G.openOut⟩, hG.tail ⟨q, r, ?_, Sum.inr_ne_inl, isDisc_inl_of_isDiscUnion hD.1 _, ?_, rfl,
      rfl, rfl, rfl⟩, ?_, ?_, fun a => (congrArg c (hin a)).trans (hcr _),
    fun o => (congrArg c (hout o)).trans (hcr _)⟩
  · rw [hnode]
    exact .inr ⟨o, ho, rfl⟩
  · have hsub : G.special q.1 ⊆ {q, Prod.map .inl id (D.openOut o')} := by
      rintro p ⟨hp, ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨z, hz, hpz⟩⟩
      · rw [hin] at hp
        exact absurd hp Sum.inr_ne_inl
      · rw [hout] at hp
        exact absurd hp Sum.inr_ne_inl
      · rw [hnode] at hz
        rcases hz with ⟨k, rfl⟩ | ⟨b, hb, rfl⟩
        · rcases Sym2.mem_iff.1 hpz with rfl | rfl <;> exact absurd hp Sum.inr_ne_inl
        · rcases Sym2.mem_iff.1 hpz with rfl | rfl
          · rcases hP hb with rfl | rfl
            exacts [.inl rfl, .inr rfl]
          · exact absurd hp Sum.inr_ne_inl
    exact (encard_le_encard hsub).trans ((encard_insert_le _ _).trans_eq (by
      rw [encard_singleton]; rfl))
  · refine Subset.antisymm (insert_subset ⟨_, rfl⟩ (hcon ▸ range_subset_iff.2 fun c => ⟨_, rfl⟩)) ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, rfl⟩ := hD.2.2.2.1 j
    by_cases hb : b ∈ P
    · exact .inl (congrArg Sum.inl ((hPo b).2 hb))
    · obtain ⟨a, rfl⟩ : b ∈ range ι := hD.2.2.1 ▸ hb
      exact .inr (hcon ▸ ⟨a, congrArg Sum.inl (hD.2.2.2.2.2 a)⟩)
  · rw [hnode]
    ext z
    constructor
    · rintro ⟨w, ⟨⟨k, rfl⟩ | ⟨b, hb, rfl⟩, hw⟩, rfl⟩
      · exact ⟨_, .inl ⟨k, rfl⟩, by simp only [Sym2.map_mk, hcr]⟩
      · refine ⟨_, .inr ⟨b, ⟨hb, fun h => hw ?_⟩, rfl⟩, ?_⟩
        · obtain rfl : b = o := h
          rfl
        · simp only [Sym2.map_mk, hcr, hcl b hb, hr]
          exact Sym2.eq_swap
    · rintro ⟨_, ⟨k, rfl⟩ | ⟨b, ⟨hb, hbo⟩, rfl⟩, rfl⟩
      · refine ⟨_, ⟨.inl ⟨k, rfl⟩, fun h => ?_⟩, by simp only [Sym2.map_mk, hcr]⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩ <;>
          exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
      · refine ⟨_, ⟨.inr ⟨b, hb, rfl⟩, fun h => ?_⟩, ?_⟩
        · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
          · have := T.injective_special (a₁ := .inl b) (a₂ := .inl o)
              ((Sum.inr_injective.prodMap injective_id) h)
            exact hbo (Sum.inl_injective this)
          · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
        · simp only [Sym2.map_mk, hcr, hcl b hb, hr]
          exact Sym2.eq_swap

/-- **Gluing the identity surface on the left is the identity.** -/
theorem isStableGluing_of_isIdentity_left {D : BorderedNodalSurface β β} (hD : D.IsIdentity) :
    IsStableGluing D T T := by
  have hD' : D.IsExceptionalOut ∅ id := by
    obtain ⟨h1, -, -, h2, h3, h4⟩ := hD
    refine ⟨h1, strictMono_id, by rw [range_id, compl_empty], fun j => ?_, fun b b' => ?_,
      fun a => (h4 a).symm⟩
    · obtain ⟨b, rfl⟩ := h2 j
      exact ⟨b, h4 b⟩
    · exact (by rw [h4 b, h4 b']; exact h3 b b' :
        (D.openOut b).1 = (D.openOut b').1 ↔ b = b' ∨ b ∈ (∅ : Set _) ∧ b' ∈ (∅ : Set _))
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ := exists_stage_of_strands_left (T := T) hD'
  refine ⟨G, hG, presents_right hD' hcon hnode hin hout
    { Equiv.refl T.carrier with
      mdifferentiable_toFun := mdifferentiable_id, mdifferentiable_invFun := mdifferentiable_id }
    (Equiv.refl _) (fun i => ⟨rfl, fun ζ => rfl⟩) ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨rfl, rfl⟩) fun _ _ => rfl⟩
  rw [show (Sym2.map fun q : Fin T.holes × Circle => (Equiv.refl (Fin T.holes) q.1, q.2)) = id from
    Sym2.map_id, image_id]
  rfl

/-- **A disc with two outgoing points beside identity strands** joins the two incoming points to
which it is glued by a node. -/
theorem isStableGluing_of_isSelfGluing_left {U : BorderedNodalSurface α γ} {o o' : Fin β.numOpen}
    (hD : D.IsExceptionalOut {o, o'} ι) (hU : T.IsSelfGluing (.inl o) (.inl o') U) :
    IsStableGluing D T U := by
  obtain ⟨hne, e, σ, τ, ιIn, ιOut, κ, hιIn, hrIn, hιOut, hrOut, hκ, hκ', hc, hnode', hin', hout',
    hclosed, hl⟩ := hU
  have hoo : o' ≠ o := fun h => hne (h ▸ rfl)
  obtain rfl : ιOut = id := eq_id_of_strictMono hιOut (by rw [hrOut]; ext; simp)
  obtain rfl : κ = id := eq_id_of_strictMono hκ hκ'.range_eq
  obtain rfl : ιIn = ι := (hιIn.range_inj hD.2.1).1 (by rw [hrIn, hD.2.2.1]; ext; simp)
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ :=
    exists_stage_of_disc_left (T := T) hD (mem_insert o {o'}) Subset.rfl
  refine ⟨G, hG, presents_right hD hcon hnode hin hout e σ hc ?_ hin' hout' hclosed hl⟩
  rw [show (fun k => s((U.node k).1, (U.node k).2)) = Sum.elim _ _ ∘ τ from funext hnode',
    τ.surjective.range_comp, Sum.elim_range, image_union, nodePairs, ← range_comp, range_const,
    insert_sdiff_of_mem _ (mem_singleton o), sdiff_singleton_eq_self (fun h => hoo (id h.symm)),
    image_singleton, image_singleton, Sym2.map_mk, Sym2.eq_swap]
  rfl

/-- **A disc with one outgoing point beside identity strands** forgets the incoming point to which
it is glued. -/
theorem isStableGluing_of_isForgetting_left {U : BorderedNodalSurface α γ} {o : Fin β.numOpen}
    (hD : D.IsExceptionalOut {o} ι) (hU : T.IsForgetting (.inl o) U) : IsStableGluing D T U := by
  obtain ⟨e, σ, τ, ιIn, ιOut, κ, hιIn, hrIn, hιOut, hrOut, hκ, hκ', hc, hnode', hin', hout',
    hclosed, hl⟩ := hU
  obtain rfl : ιOut = id := eq_id_of_strictMono hιOut (by rw [hrOut]; ext; simp)
  obtain rfl : κ = id := eq_id_of_strictMono hκ hκ'.range_eq
  obtain rfl : ιIn = ι := (hιIn.range_inj hD.2.1).1 (by rw [hrIn, hD.2.2.1]; ext; simp)
  obtain ⟨G, hG, hcon, hnode, hin, hout⟩ :=
    exists_stage_of_disc_left (T := T) hD (mem_singleton o) (subset_insert o {o})
  refine ⟨G, hG, presents_right hD hcon hnode hin hout e σ hc ?_ hin' hout' hclosed hl⟩
  rw [show (fun k => s((U.node k).1, (U.node k).2)) = (fun a => Sym2.map _
    s((T.node a).1, (T.node a).2)) ∘ τ from funext hnode', τ.surjective.range_comp, sdiff_self,
    image_empty, union_empty, nodePairs, ← range_comp]
  rfl

end ComplementaryLemmas.GluingStage
