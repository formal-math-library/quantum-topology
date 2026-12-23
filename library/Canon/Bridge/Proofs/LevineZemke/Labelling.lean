/-
Labellings of surfaces by the components of graphs of births and saddles.
-/
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.Movie
import Canon.Lemmas.Combinatorics.SaddleGraph
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Canon.Lemmas.Knot.Isotopy

/-!
# Surfaces labelled by graphs of births and saddles

A surface cut into disjoint closed pieces, one for each component of a graph, is labelled by that
graph.  Labellings pass along isotopies and to stacks, where the graphs are put on top of one
another.  A moving family is labelled by the graph of its bijection of components, and a birth by
the graph with one birth.

## Main definitions

* `Knot.LinkCobordism.IsLabelledBy`: the components of the surface go to those of a graph.

## Main results

* `Knot.LinkCobordism.isLabelledBy_of_cover`;
* `Knot.LinkCobordism.IsLabelledBy.of_isotopicB`, `Knot.LinkCobordism.IsLabelledBy.stack`;
* `Knot.LinkCobordism.isLabelledBy_of_window`;
* `Knot.IsTrace.isLabelledBy`, `Knot.IsBirthStep.isLabelledBy`.
-/

noncomputable section

open scoped Manifold Topology
open Set Metric

namespace SaddleGraph

variable {ι κ μ : Type*}

/-- A component of the lower graph as one of the composite. -/
def compLeft (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) :
    g.Component → (g.comp g').Component :=
  Quot.map (Sum.map id Sum.inl) fun _ _ h =>
    Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨_, h, rfl⟩))

/-- A component of the upper graph as one of the composite. -/
def compRight (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) :
    g'.Component → (g.comp g').Component :=
  Quot.map (Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr)) fun _ _ h =>
    Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ⟨_, h, rfl⟩))

/-- A component of the lower graph goes to its component in the composite. -/
theorem compLeft_component (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) (v : ι ⊕ g.born) :
    g.compLeft g' (g.component v) = (g.comp g').component (Sum.map id Sum.inl v) := rfl

/-- A component of the upper graph goes to the component of its root in the composite. -/
theorem compRight_component (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) (v : κ ⊕ g'.born) :
    g.compRight g' (g'.component v) = (g.comp g').component
      (Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr) v) := rfl

end SaddleGraph

namespace Knot.LinkCobordism

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- The surface of the cobordism has a locally constant map onto the components of the graph that
takes each lower and each upper circle to its vertex. -/
def IsLabelledBy (S : LinkCobordism L₀ L₁) (g : SaddleGraph (Fin n₀) (Fin n₁)) : Prop :=
  ∃ f : S.surface → g.Component, IsLocallyConstant f ∧ Function.Surjective f ∧
    (∀ (p : S.surface) (i : Fin n₀) (θ : ℝ),
      p.1 = (L₀ i θ, (0 : ℝ)) → f p = g.component (.inl i)) ∧
      ∀ (p : S.surface) (j : Fin n₁) (θ : ℝ),
        p.1 = (L₁ j θ, (1 : ℝ)) → f p = g.component (g.root j)

/-- A map to finitely many values is locally constant if each is taken on a closed set. -/
theorem isLocallyConstant_of_isClosed_fiber {α β : Type*} [TopologicalSpace α] [Finite β]
    {f : α → β} (h : ∀ b, IsClosed (f ⁻¹' {b})) : IsLocallyConstant f :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun b => by
    have e : f ⁻¹' {b} = (⋃ b' ∈ ({b}ᶜ : Set β), f ⁻¹' {b'})ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, exists_prop,
        not_exists, not_and]
      exact ⟨fun hx i hi hi' => hi (hi'.symm.trans hx), fun hx => by_contra fun hne => hx _ hne rfl⟩
    rw [e]
    exact ((Set.toFinite _).isClosed_biUnion fun b' _ => h b').isOpen_compl

/-- A point of the lower link at the height `0` lies on the surface. -/
theorem bottom_mem_surface (S : LinkCobordism L₀ L₁) (i : Fin n₀) (θ : ℝ) :
    (L₀ i θ, (0 : ℝ)) ∈ S.surface := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  exact ⟨((h 0 hε).1 _).2 (mem_iUnion.2 ⟨i, θ, rfl⟩), le_rfl, zero_le_one⟩

/-- A point of the upper link at the height `1` lies on the surface. -/
theorem top_mem_surface (S : LinkCobordism L₀ L₁) (j : Fin n₁) (θ : ℝ) :
    (L₁ j θ, (1 : ℝ)) ∈ S.surface := by
  obtain ⟨ε, hε, h⟩ := S.top'
  exact ⟨((h 1 (by linarith)).1 _).2 (mem_iUnion.2 ⟨j, θ, rfl⟩), zero_le_one, le_rfl⟩

/-- The points of the surface at the height `0` are those of the lower link. -/
theorem exists_eq_of_snd_eq_zero (S : LinkCobordism L₀ L₁) {p : Canon.SpaceTime}
    (hp : p ∈ S.surface) (h0 : p.2 = 0) : ∃ i θ, p = (L₀ i θ, (0 : ℝ)) := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (((h p.2 (h0 ▸ hε)).1 p.1).1 hp.1)
  exact ⟨i, θ, Prod.ext hθ.symm h0⟩

/-- A locally constant map on the surface is constant on every lower circle. -/
theorem eq_of_isLocallyConstant_bottom (S : LinkCobordism L₀ L₁) {β : Type*} {f : S.surface → β}
    (hf : IsLocallyConstant f) (i : Fin n₀) (θ θ' : ℝ) :
    f ⟨_, S.bottom_mem_surface i θ⟩ = f ⟨_, S.bottom_mem_surface i θ'⟩ :=
  (hf.comp_continuous (f := fun θ => (⟨_, S.bottom_mem_surface i θ⟩ : S.surface))
    (((L₀.contDiff i).continuous.prodMk
      continuous_const).subtype_mk _)).apply_eq_of_preconnectedSpace θ θ'

/-- A locally constant map on the surface is constant on every upper circle. -/
theorem eq_of_isLocallyConstant_top (S : LinkCobordism L₀ L₁) {β : Type*} {f : S.surface → β}
    (hf : IsLocallyConstant f) (j : Fin n₁) (θ θ' : ℝ) :
    f ⟨_, S.top_mem_surface j θ⟩ = f ⟨_, S.top_mem_surface j θ'⟩ :=
  (hf.comp_continuous (f := fun θ => (⟨_, S.top_mem_surface j θ⟩ : S.surface))
    (((L₁.contDiff j).continuous.prodMk
      continuous_const).subtype_mk _)).apply_eq_of_preconnectedSpace θ θ'

/-- **A surface in disjoint closed pieces, one for each component of a graph, is labelled by
it.** -/
theorem isLabelledBy_of_cover {S : LinkCobordism L₀ L₁} {g : SaddleGraph (Fin n₀) (Fin n₁)}
    (A : g.Component → Set Canon.SpaceTime) (hA : ∀ c, IsClosed (A c))
    (hcov : ∀ p ∈ S.surface, ∃ c, p ∈ A c)
    (hdisj : ∀ p ∈ S.surface, ∀ c c', p ∈ A c → p ∈ A c' → c = c')
    (hne : ∀ c, ∃ p ∈ S.surface, p ∈ A c)
    (hbot : ∀ i, ∃ θ, (L₀ i θ, (0 : ℝ)) ∈ A (g.component (.inl i)))
    (htop : ∀ j, ∃ θ, (L₁ j θ, (1 : ℝ)) ∈ A (g.component (g.root j))) :
    S.IsLabelledBy g := by
  choose f hf using fun p : S.surface => hcov p p.2
  have hfe : ∀ {p : S.surface} {c}, p.1 ∈ A c → f p = c := fun {p c} h =>
    hdisj p p.2 _ _ (hf p) h
  have hloc : IsLocallyConstant f := isLocallyConstant_of_isClosed_fiber fun c => by
    have e : f ⁻¹' {c} = Subtype.val ⁻¹' A c :=
      Set.ext fun p => ⟨fun h => (show f p = c from h) ▸ hf p, hfe⟩
    exact e ▸ (hA c).preimage continuous_subtype_val
  refine ⟨f, hloc, fun c => ?_, fun p i θ hp => ?_, fun p j θ hp => ?_⟩
  · obtain ⟨p, hp, hpA⟩ := hne c
    exact ⟨⟨p, hp⟩, hfe hpA⟩
  · obtain ⟨θ', hθ'⟩ := hbot i
    obtain rfl : p = ⟨_, S.bottom_mem_surface i θ⟩ := Subtype.ext hp
    exact (S.eq_of_isLocallyConstant_bottom hloc i θ θ').trans (hfe hθ')
  · obtain ⟨θ', hθ'⟩ := htop j
    obtain rfl : p = ⟨_, S.top_mem_surface j θ⟩ := Subtype.ext hp
    exact (S.eq_of_isLocallyConstant_top hloc j θ θ').trans (hfe hθ')

/-- A labelling passes along isotopies. -/
theorem IsLabelledBy.of_isotopicB {S S' : LinkCobordism L₀ L₁}
    {g : SaddleGraph (Fin n₀) (Fin n₁)} (h : S.IsotopicB S') (hS : S.IsLabelledBy g) :
    S'.IsLabelledBy g := by
  obtain ⟨f, hf, hsurj, hbot, htop⟩ := hS
  obtain ⟨ψ, -, -, hfix, him, -⟩ := h
  have hslab : ∀ p, (0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1) ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 := fun p => by
    by_cases hp : p.2 ≤ 0 ∨ 1 ≤ p.2
    · rw [hfix 1 p hp]
    · have hq : ¬((ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2) := fun hq =>
        hp (by rwa [(ψ 1).injective (hfix 1 (ψ 1 p) hq)] at hq)
      push Not at hp hq
      exact iff_of_true ⟨hq.1.le, hq.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  have hback : ∀ q ∈ S'.surface, (ψ 1).symm q ∈ S.surface := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := him.symm.subset hq.1
    rw [(ψ 1).symm_apply_apply]
    exact ⟨hp, (hslab p).1 hq.2⟩
  let e : S'.surface → S.surface := fun q => ⟨(ψ 1).symm q, hback q q.2⟩
  have he : Continuous e :=
    ((ψ 1).symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hend : ∀ q : S'.surface, q.1.2 ≤ 0 ∨ 1 ≤ q.1.2 → (e q).1 = q.1 := fun q hq => by
    show (ψ 1).symm q.1 = q.1
    conv_lhs => rw [← hfix 1 q.1 hq]
    exact (ψ 1).symm_apply_apply q.1
  refine ⟨f ∘ e, hf.comp_continuous he, fun c => ?_, fun q i θ hq => ?_, fun q j θ hq => ?_⟩
  · obtain ⟨p, rfl⟩ := hsurj c
    refine ⟨⟨ψ 1 p, him.subset (mem_image_of_mem _ p.2.1), (hslab p).2 p.2.2⟩, congrArg f ?_⟩
    exact Subtype.ext ((ψ 1).symm_apply_apply p.1)
  · exact hbot (e q) i θ ((hend q (.inl (by rw [hq]))).trans hq)
  · exact htop (e q) j θ ((hend q (.inr (by rw [hq]))).trans hq)

/-- **Stacks are labelled by the graphs on top of one another.** -/
theorem IsLabelledBy.stack {S : LinkCobordism L₀ L₁} {S' : LinkCobordism L₁ L₂}
    {g : SaddleGraph (Fin n₀) (Fin n₁)} {g' : SaddleGraph (Fin n₁) (Fin n₂)}
    (hS : S.IsLabelledBy g) (hS' : S'.IsLabelledBy g') :
    (S.stack S').IsLabelledBy (g.comp g') := by
  obtain ⟨f, hf, hsurj, hbot, htop⟩ := hS
  obtain ⟨f', hf', hsurj', hbot', htop'⟩ := hS'
  have hlow : ∀ p ∈ (S.stack S').surface, p.2 ≤ 1 / 2 → (p.1, 2 * p.2 + 0) ∈ S.surface := by
    rintro ⟨x, t⟩ hp ht
    exact ⟨((stack_isPieceOn_left S S' t ht x).1).1 hp.1,
      show 0 ≤ 2 * t + 0 by linarith [show 0 ≤ t from hp.2.1],
      show 2 * t + 0 ≤ 1 by linarith [show t ≤ 1 / 2 from ht]⟩
  have hhigh : ∀ p ∈ (S.stack S').surface, 1 / 2 ≤ p.2 → (p.1, 2 * p.2 + -1) ∈ S'.surface := by
    rintro ⟨x, t⟩ hp ht
    exact ⟨((stack_isPieceOn_right S S' t ht x).1).1 hp.1,
      show 0 ≤ 2 * t + -1 by linarith [show 1 / 2 ≤ t from ht],
      show 2 * t + -1 ≤ 1 by linarith [show t ≤ 1 from hp.2.2]⟩
  classical
  let F : (S.stack S').surface → (g.comp g').Component := fun p =>
    if h : p.1.2 ≤ 1 / 2 then g.compLeft g' (f ⟨_, hlow p p.2 h⟩)
    else g.compRight g' (f' ⟨_, hhigh p p.2 (le_of_not_ge h)⟩)
  -- on the seam the two halves agree
  have hR : ∀ (p : (S.stack S').surface) (h : 1 / 2 ≤ p.1.2),
      F p = g.compRight g' (f' ⟨_, hhigh p p.2 h⟩) := fun p h => by
    rcases h.eq_or_lt with he | hlt
    · obtain ⟨j, θ, hθ⟩ := S'.exists_eq_of_snd_eq_zero (hhigh p p.2 h)
        (by show 2 * p.1.2 + -1 = 0; rw [← he]; norm_num)
      have hl : (p.1.1, 2 * p.1.2 + 0) = (L₁ j θ, (1 : ℝ)) :=
        Prod.ext (congrArg Prod.fst hθ :) (by show 2 * p.1.2 + 0 = 1; rw [← he]; norm_num)
      have h1 := htop ⟨_, hlow p p.2 he.symm.le⟩ j θ hl
      have h2 := hbot' ⟨_, hhigh p p.2 h⟩ j θ hθ
      simp only [F, dif_pos he.symm.le, h1, h2, SaddleGraph.compLeft_component,
        SaddleGraph.compRight_component]
      rfl
    · exact dif_neg (not_le.2 hlt)
  have hloc : IsLocallyConstant F := by
    refine isLocallyConstant_of_isClosed_fiber fun c => ?_
    have e : F ⁻¹' {c} = (Subtype.val '' ((fun p : {p : (S.stack S').surface | p.1.2 ≤ 1 / 2} =>
          g.compLeft g' (f ⟨_, hlow p.1 p.1.2 p.2⟩)) ⁻¹' {c})) ∪
        Subtype.val '' ((fun p : {p : (S.stack S').surface | 1 / 2 ≤ p.1.2} =>
          g.compRight g' (f' ⟨_, hhigh p.1 p.1.2 p.2⟩)) ⁻¹' {c}) := by
      ext p
      constructor
      · intro hp
        rcases le_or_gt p.1.2 (1 / 2) with h | h
        · exact .inl ⟨⟨p, h⟩, (dif_pos h).symm.trans hp, rfl⟩
        · exact .inr ⟨⟨p, h.le⟩, (hR p h.le).symm.trans hp, rfl⟩
      · rintro (⟨⟨p, h⟩, hp, rfl⟩ | ⟨⟨p, h⟩, hp, rfl⟩)
        · exact (dif_pos h).trans hp
        · exact (hR p h).trans hp
    have hc2 : Continuous fun p : (S.stack S').surface => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    rw [e]
    refine IsClosed.union ?_ ?_
    · refine (isClosed_le hc2 continuous_const).isClosedEmbedding_subtypeVal.isClosedMap _
        (((hf.comp_continuous (f := fun p : {p : (S.stack S').surface | p.1.2 ≤ 1 / 2} =>
          (⟨_, hlow p.1 p.1.2 p.2⟩ : S.surface)) ?_).comp (g.compLeft g')).isClosed_fiber c)
      exact Continuous.subtype_mk (by fun_prop) _
    · refine (isClosed_le continuous_const hc2).isClosedEmbedding_subtypeVal.isClosedMap _
        (((hf'.comp_continuous (f := fun p : {p : (S.stack S').surface | 1 / 2 ≤ p.1.2} =>
          (⟨_, hhigh p.1 p.1.2 p.2⟩ : S'.surface)) ?_).comp (g.compRight g')).isClosed_fiber c)
      exact Continuous.subtype_mk (by fun_prop) _
  -- the two halves hit every component
  have hleft : ∀ c, ∃ p, F p = g.compLeft g' c := fun c => by
    obtain ⟨⟨⟨x, t⟩, hC, h0, h1⟩, rfl⟩ := hsurj c
    have e : (x, 2 * (t / 2) + 0) = (x, t) := Prod.ext rfl (by ring)
    have ht : t / 2 ≤ 1 / 2 := by linarith [show t ≤ 1 from h1]
    refine ⟨⟨(x, t / 2), ((stack_isPieceOn_left S S' _ ht x).1).2 (by rw [e]; exact hC),
      show 0 ≤ t / 2 by linarith [show 0 ≤ t from h0], ht.trans (by norm_num)⟩, ?_⟩
    exact (dif_pos ht).trans (congrArg (g.compLeft g' ∘ f) (Subtype.ext e))
  have hright : ∀ c, ∃ p, F p = g.compRight g' c := fun c => by
    obtain ⟨⟨⟨x, t⟩, hC, h0, h1⟩, rfl⟩ := hsurj' c
    have e : (x, 2 * ((t + 1) / 2) + -1) = (x, t) := Prod.ext rfl (by ring)
    have ht : 1 / 2 ≤ (t + 1) / 2 := by linarith [show 0 ≤ t from h0]
    refine ⟨⟨(x, (t + 1) / 2), ((stack_isPieceOn_right S S' _ ht x).1).2 (by rw [e]; exact hC),
      show 0 ≤ (t + 1) / 2 by linarith, show (t + 1) / 2 ≤ 1 by linarith [show t ≤ 1 from h1]⟩, ?_⟩
    exact (hR _ ht).trans (congrArg (g.compRight g' ∘ f') (Subtype.ext e))
  refine ⟨F, hloc, fun c => ?_, fun p i θ hp => ?_, fun p k θ hp => ?_⟩
  · obtain ⟨v, rfl⟩ := Quot.exists_rep c
    rcases v with i | b | b
    · exact hleft (g.component (.inl i))
    · exact hleft (g.component (.inr b))
    · exact hright (g'.component (.inr b))
  · have h : p.1.2 ≤ 1 / 2 := by rw [hp]; norm_num
    exact (dif_pos h).trans (congrArg (g.compLeft g')
      (hbot ⟨_, hlow p p.2 h⟩ i θ
      (Prod.ext (congrArg Prod.fst hp :)
        (by show 2 * p.1.2 + 0 = 0; rw [congrArg Prod.snd hp]; simp))))
  · have h : 1 / 2 ≤ p.1.2 := by rw [hp]; norm_num
    exact (hR p h).trans (congrArg (g.compRight g')
      (htop' ⟨_, hhigh p p.2 h⟩ k θ
      (Prod.ext (congrArg Prod.fst hp :)
        (by show 2 * p.1.2 + -1 = 1; rw [congrArg Prod.snd hp]; norm_num))))

/-- **A surface that is a product outside a window is labelled by a graph** whose vertices in
the window, the births among them, form one component. -/
theorem isLabelledBy_of_window (S : LinkCobordism L₀ L₁) {g : SaddleGraph (Fin n₀) (Fin n₁)}
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsClosed W) (v : Fin n₀ ⊕ g.born)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ W, (x, t) ∈ S.carrier → x ∈ L₀.carrier)
    (hin : ∀ i θ, L₀ i θ ∈ W → g.component (.inl i) = g.component v)
    (hborn : ∀ b, g.component (.inr b) = g.component v ∧ ∃ p ∈ S.surface, p.1 ∈ W)
    (htop : ∀ j, ∃ θ, (L₁ j θ ∈ W ∧ g.component (g.root j) = g.component v) ∨
      ∃ i, L₁ j θ ∈ range (L₀ i) ∧ g.component (g.root j) = g.component (.inl i)) :
    S.IsLabelledBy g := by
  classical
  let B : Fin n₀ → Set Canon.SpaceTime := fun i => range (L₀ i) ×ˢ Icc (0 : ℝ) 1
  refine isLabelledBy_of_cover
    (fun c => (⋃ i ∈ {i | g.component (.inl i) = c}, B i) ∪ W ×ˢ {_t | g.component v = c})
    (fun c => IsClosed.union ?_ ?_) (fun p hp => ?_) (fun p hp c c' hc hc' => ?_) (fun c => ?_)
    (fun i => ⟨0, .inl (mem_biUnion (x := i) rfl ⟨⟨0, rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)⟩)
    fun j => ?_
  · exact (Set.toFinite _).isClosed_biUnion fun i _ =>
      (L₀.isCompact_range_component i).isClosed.prod
        isClosed_Icc
  · exact hW.prod isClosed_const
  · by_cases hx : p.1 ∈ W
    · exact ⟨g.component v, .inr ⟨hx, rfl⟩⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hout p.2 hp.2 p.1 hx hp.1)
      exact ⟨_, .inl (mem_biUnion (x := i) rfl ⟨hi, hp.2⟩)⟩
  · obtain hc | ⟨hx, rfl⟩ := hc
    · obtain ⟨i, rfl : g.component (.inl i) = c, hi, -⟩ := mem_iUnion₂.1 hc
      obtain ⟨θ, hθ⟩ := hi
      obtain hc' | ⟨hx, rfl⟩ := hc'
      · obtain ⟨i', rfl : g.component (.inl i') = c', ⟨θ', hθ'⟩, -⟩ := mem_iUnion₂.1 hc'
        rw [(L₀.injective (hθ.trans hθ'.symm)).1]
      · exact hin i θ (hθ ▸ hx)
    · obtain hc' | ⟨-, rfl⟩ := hc'
      · obtain ⟨i', rfl : g.component (.inl i') = c', ⟨θ', hθ'⟩, -⟩ := mem_iUnion₂.1 hc'
        exact (hin i' θ' (hθ' ▸ hx)).symm
      · rfl
  · obtain ⟨w, rfl⟩ := Quot.exists_rep c
    rcases w with i | b
    · exact ⟨_, S.bottom_mem_surface i 0,
        .inl (mem_biUnion (x := i) rfl ⟨⟨0, rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)⟩
    · obtain ⟨hb, p, hp, hpW⟩ := hborn b
      exact ⟨p, hp, .inr ⟨hpW, hb.symm⟩⟩
  · obtain ⟨θ, ⟨hθ, hc⟩ | ⟨i, hi, hc⟩⟩ := htop j
    · exact ⟨θ, .inr ⟨hθ, hc.symm⟩⟩
    · exact ⟨θ, .inl (mem_biUnion (x := i) hc.symm ⟨hi, ⟨zero_le_one, le_rfl⟩⟩)⟩

end Knot.LinkCobordism

namespace Knot

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- **A moving family is labelled by the graph of its bijection of components.** -/
theorem IsTrace.isLabelledBy
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n} (h : IsTrace F G E Φ e) :
    E.IsLabelledBy (SaddleGraph.ofMap e.symm) := by
  obtain ⟨hs, h0, h1, hlev⟩ := h
  let g : SaddleGraph (Fin F.n) (Fin G.n) := SaddleGraph.ofMap e.symm
  let ι : g.Component → Fin F.n :=
    Quot.lift (Sum.elim id Empty.elim) fun _ _ h => absurd h (Multiset.notMem_zero _)
  let A : Fin F.n → Set Canon.SpaceTime := fun i =>
    (fun p : ℝ × ℝ => (Φ p.1 i p.2, p.1)) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi))
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (Φ t i θ, t) ∈ A i := fun i t ht θ => by
    obtain ⟨θ', hθ', he⟩ := ((Φ t).periodic i).exists_mem_Ico₀ (by positivity) θ
    exact ⟨(t, θ'), ⟨ht, Ico_subset_Icc_self hθ'⟩, Prod.ext he.symm rfl⟩
  have hι : ∀ c, g.component (.inl (ι c)) = c := fun c => by
    obtain ⟨v | v, rfl⟩ := Quot.exists_rep c
    · rfl
    · exact v.elim
  refine LinkCobordism.isLabelledBy_of_cover (fun c => A (ι c))
    (fun c => ((isCompact_Icc.prod isCompact_Icc).image
      ((hs _).continuous.prodMk continuous_fst)).isClosed)
    (fun p hp => ?_) (fun p _ c c' hc hc' => ?_) (fun c => ?_) (fun i => ⟨0, ?_⟩)
    fun j => ⟨0, ?_⟩
  · obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 ((hlev p.2 hp.2 p.1).1 hp.1)
    refine ⟨g.component (.inl i), ?_⟩
    show p ∈ A i
    exact (show (Φ p.2 i θ, p.2) = p from Prod.ext hθ rfl) ▸ hA i p.2 hp.2 θ
  · obtain ⟨⟨t, θ⟩, -, rfl⟩ := hc
    obtain ⟨⟨t', θ'⟩, -, he⟩ := hc'
    obtain rfl : t' = t := congrArg Prod.snd he
    rw [← hι c, ← hι c', ((Φ t').injective (congrArg Prod.fst he :)).1]
  · exact ⟨(F.link (ι c) 0, 0), E.bottom_mem_surface _ 0, h0 ▸ hA (ι c) 0 ⟨le_rfl, zero_le_one⟩ 0⟩
  · exact h0 ▸ hA i 0 ⟨le_rfl, zero_le_one⟩ 0
  · have := hA (e.symm j) 1 ⟨zero_le_one, le_rfl⟩ 0
    rwa [h1, e.apply_symm_apply] at this

variable {s : MovieStep X Y}

/-- **A birth is labelled by a graph without saddles with one birth**, each upper circle having
the vertex of a lower circle that meets it, or the birth if it leaves the lower link. -/
theorem IsBirthStep.isLabelledBy (h : IsBirthStep F G E s) {g : SaddleGraph (Fin F.n) (Fin G.n)}
    (b : g.born) (hb : ∀ b', b' = b)
    (hinl : ∀ j i, g.root j = .inl i → ∃ θ, G.link j θ ∈ range (F.link i))
    (hinr : ∀ j b', g.root j = .inr b' → ∃ θ, G.link j θ ∉ F.link.carrier) :
    E.IsLabelledBy g := by
  obtain ⟨c, r, z, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := h
  have hav : ∀ i θ, F.link i θ ∉ vertCylinder (closedBall c r) := fun i θ hmem => by
    have := ((hin 0 ⟨le_rfl, zero_le_one⟩ _ hmem).1 (E.bottom_mem_surface i θ).1).2
    linarith [(hρ 0 ⟨le_rfl, zero_le_one⟩).1 hτ0, sq_nonneg ‖Diagram.vertProj (F.link i θ) - c‖]
  refine E.isLabelledBy_of_window (W := vertCylinder (closedBall c r))
    (isClosed_closedBall.preimage Diagram.vertProjL.continuous) (.inr b)
    (fun t ht x hx hC => (hout t ht x hx).1 hC) (fun i θ hmem => absurd hmem (hav i θ))
    (fun b' => ⟨by rw [hb b'], ?_⟩) fun j => ?_
  · obtain ⟨hρ0, hρr⟩ := (hρ 1 ⟨zero_le_one, le_rfl⟩).2 hτ1
    let x : EuclideanSpace ℝ (Fin 3) := !₂[c 0 + √(ρ 1), c 1, z]
    have hx : ‖Diagram.vertProj x - c‖ ^ 2 = ρ 1 := by
      simp [x, Diagram.vertProj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.sq_sqrt hρ0.le]
    have hxW : x ∈ vertCylinder (closedBall c r) := by
      show Diagram.vertProj x ∈ closedBall c r
      rw [mem_closedBall_iff_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, hx]
      exact hρr.le
    exact ⟨(x, 1), ⟨(hin 1 ⟨zero_le_one, le_rfl⟩ x hxW).2 ⟨by simp [x], hx⟩,
      zero_le_one, le_rfl⟩, hxW⟩
  · rcases hj : g.root j with i | b'
    · obtain ⟨θ, hθ⟩ := hinl j i hj
      exact ⟨θ, .inr ⟨i, hθ, rfl⟩⟩
    · obtain ⟨θ, hθ⟩ := hinr j b' hj
      refine ⟨θ, .inl ⟨by_contra fun hn => hθ
        ((hout 1 ⟨zero_le_one, le_rfl⟩ _ hn).1 (E.top_mem_surface j θ).1), by rw [hb b']⟩⟩

/-- A continuous curve on a link runs along one component. -/
theorem exists_forall_mem_range {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {α : Type*}
    [TopologicalSpace α] {K : Set α} (hK : IsPreconnected K) (hne : K.Nonempty)
    {f : α → EuclideanSpace ℝ (Fin 3)} (hf : ContinuousOn f K)
    (hL : ∀ a ∈ K, f a ∈ L.carrier) : ∃ i, ∀ a ∈ K, f a ∈ range (L i) := by
  have := isPreconnected_iff_preconnectedSpace.1 hK
  choose φ hφ using fun a : K => mem_iUnion.1 (hL a a.2)
  have hloc : IsLocallyConstant φ := LinkCobordism.isLocallyConstant_of_isClosed_fiber fun i => by
    have e : φ ⁻¹' {i} = (fun a : K => f a) ⁻¹' range (L i) := by
      refine Set.ext fun a => ⟨fun h => (show φ a = i from h) ▸ hφ a, fun ⟨θ, hθ⟩ => ?_⟩
      obtain ⟨θ', hθ'⟩ := hφ a
      exact (L.injective (hθ'.trans hθ.symm)).1
    exact e ▸ (L.isCompact_range_component i).isClosed.preimage
      hf.domRestrict
  obtain ⟨a₀, ha₀⟩ := hne
  exact ⟨φ ⟨a₀, ha₀⟩, fun a ha =>
    hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨a₀, ha₀⟩ ▸ hφ ⟨a, ha⟩⟩

end Knot

end
