import Canon.Combinatorics.RibbonThreeGraph.VertexProduct
import Canon.Combinatorics.RibbonThreeGraph.Sanity
import Canon.Lemmas.RibbonThreeGraph.ThetaProduct
import Canon.Lemmas.RibbonThreeGraph.TetrahedronGluing
import Canon.Lemmas.RibbonThreeGraph.VertexProductLinear
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for the vertex product of 3-graphs

* Joining: a 3-graph obtained by deleting two vertices and joining the free ends through a
  permutation is determined up to isomorphism; the sign of a way of joining is minus the sign
  of the permutation; joining two planar theta graphs through `σ` gives the graph
  `thetaGluing σ`, whichever vertices are deleted.
* The source's example: the theta graph is a unit for the vertex product. The vertex product
  of the planar theta graph with itself is the planar theta graph, and this element is not
  zero; in particular minus the theta graph is not the vertex product of the theta graph with
  itself.
* Bridges: if a factor has a bridge, the vertex product is zero; the dumbbell has a bridge and
  the planar theta graph has none.
* The circle has no vertex product with any 3-graph.
* The choices: joining is symmetric in the two graphs, so the vertex product is commutative;
  the signed sum over the six ways of joining depends on the two deleted vertices only, not on
  the half-edges from which their free ends are numbered; two 3-graphs have at most one vertex
  product; isomorphic 3-graphs have the same vertex product; for two 3-graphs whose
  isomorphisms with themselves carry one vertex to every other, the signed average at any two
  vertices is the vertex product.
* The unit in general: a 3-graph without a bridge has no loop; joining the theta graph to such
  a 3-graph `G` gives `G` back, or `G` with the cyclic order at one vertex reversed, according
  to the parity of the permutation; so the vertex product of the theta graph and `G`, on
  either side, is `G`. The tetrahedron is an instance, in which the joining keeps three edges
  that are not cut.
* What the definition owes, in general: any two 3-graphs of positive degree have exactly one
  vertex product, so for 3-graphs without a bridge the signed average is the same at every
  choice of the two vertices, also when their symmetries do not move a vertex to every other;
  the vertex product respects the antisymmetry and IHX relations and extends to a bilinear
  product on the space of 3-graphs; and a 3-graph with a bridge is zero in this space.
* Two tetrahedra: joining them at their central vertices gives six prisms over a triangle, of
  degree `3`; the rotations of the tetrahedron carry the central vertex to every vertex, so
  the signed average of the six prisms is the vertex product of the tetrahedron with itself.
-/

namespace RibbonThreeGraph

open FockGoncharov

section Gluing

variable {E₁ E₂ E E' : Type*} [Finite E₁] [Finite E₂] [Finite E] [Finite E']

/-- In a joining, the partner of a half-edge is determined by its image: the alternatives of
the definition exclude each other, since a half-edge at a deleted vertex is not a value. -/
theorem eq_of_edge_alternatives (G₁ : RibbonThreeGraph E₁) (d₁ : E₁ × Bool)
    (G₂ : RibbonThreeGraph E₂) (d₂ : E₂ × Bool) (σ : Equiv.Perm (Fin 3))
    {x y y' : (E₁ × Bool) ⊕ (E₂ × Bool)}
    (hy : ∀ a, y = .inl a → ¬G₁.rot.SameCycle d₁ a)
    (hy2 : ∀ b, y = .inr b → ¬G₂.rot.SameCycle d₂ b)
    (hy' : ∀ a, y' = .inl a → ¬G₁.rot.SameCycle d₁ a)
    (hy2' : ∀ b, y' = .inr b → ¬G₂.rot.SameCycle d₂ b)
    (h : (∃ a, x = .inl a ∧ y = .inl (otherEnd a)) ∨
      (∃ b, x = .inr b ∧ y = .inr (otherEnd b)) ∨
      (∃ i : Fin 3, x = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁)) ∧
        y = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂))) ∨
      ∃ i : Fin 3, x = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂)) ∧
        y = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁)))
    (h' : (∃ a, x = .inl a ∧ y' = .inl (otherEnd a)) ∨
      (∃ b, x = .inr b ∧ y' = .inr (otherEnd b)) ∨
      (∃ i : Fin 3, x = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁)) ∧
        y' = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂))) ∨
      ∃ i : Fin 3, x = .inr (otherEnd ((G₂.rot ^ (σ i : ℕ)) d₂)) ∧
        y' = .inl (otherEnd ((G₁.rot ^ (i : ℕ)) d₁))) : y = y' := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;>
    rcases h' with ⟨a', hx, rfl⟩ | ⟨b', hx, rfl⟩ | ⟨i', hx, rfl⟩ | ⟨i', hx, rfl⟩
  · rw [Sum.inl.inj hx]
  · exact absurd hx (by simp)
  · exfalso
    refine hy _ rfl ?_
    rw [Sum.inl.inj hx, RibbonGraphSanity.otherEnd_otherEnd]
    exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ _
  · exact absurd hx (by simp)
  · exact absurd hx (by simp)
  · rw [Sum.inr.inj hx]
  · exact absurd hx (by simp)
  · exfalso
    refine hy2 _ rfl ?_
    rw [Sum.inr.inj hx, RibbonGraphSanity.otherEnd_otherEnd]
    exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ _
  · exfalso
    refine hy' _ rfl ?_
    rw [← Sum.inl.inj hx, RibbonGraphSanity.otherEnd_otherEnd]
    exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ _
  · exact absurd hx (by simp)
  · rw [TrivalentRibbonGraph.rot_pow_injective _ _ (otherEnd.injective (Sum.inl.inj hx))]
  · exact absurd hx (by simp)
  · exact absurd hx (by simp)
  · exfalso
    refine hy2' _ rfl ?_
    rw [← Sum.inr.inj hx, RibbonGraphSanity.otherEnd_otherEnd]
    exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ _
  · exact absurd hx (by simp)
  · rw [σ.injective
      (TrivalentRibbonGraph.rot_pow_injective _ _ (otherEnd.injective (Sum.inr.inj hx)))]

/-- The 3-graph obtained by deleting two vertices and joining the free ends through a
permutation is determined up to isomorphism. -/
theorem IsVertexGluing.isIso {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) (h' : IsVertexGluing G₁ d₁ G₂ d₂ σ G') :
    G.IsIso G' := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  obtain ⟨g', hg', hl', hr', hrot', hedge'⟩ := h'
  have hrange : ∀ x, x ∈ Set.range g ↔ x ∈ Set.range g' := by
    rintro (a | b)
    · rw [hl, hl']
    · rw [hr, hr']
  have hex : ∀ x : E × Bool, ∃ y : E' × Bool, g' y = g x := fun x => (hrange _).1 ⟨x, rfl⟩
  choose f hf using hex
  have hfinj : Function.Injective f := fun x y hxy => hg (by rw [← hf x, ← hf y, hxy])
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := (hrange _).2 ⟨y, rfl⟩
    exact ⟨x, hg' (by rw [hf, hx])⟩
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, fun d => ?_, fun d => ?_⟩
  · change f (otherEnd d) = otherEnd (f d)
    apply hg'
    rw [hf]
    have h2 := hedge' (f d)
    rw [hf] at h2
    exact eq_of_edge_alternatives G₁ d₁ G₂ d₂ σ
      (fun a ha => (hl a).1 ⟨_, ha⟩) (fun b hb => (hr b).1 ⟨_, hb⟩)
      (fun a ha => (hl' a).1 ⟨_, ha⟩) (fun b hb => (hr' b).1 ⟨_, hb⟩) (hedge d) h2
  · change f (G.rot d) = G'.rot (f d)
    apply hg'
    rw [hf, hrot, hrot', hf]

/-- A 3-graph isomorphic to one obtained by deleting two vertices and joining the free ends is
obtained in the same way. -/
theorem IsVertexGluing.of_isIso {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} {G' : RibbonThreeGraph E'}
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) (hiso : G.IsIso G') :
    IsVertexGluing G₁ d₁ G₂ d₂ σ G' := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  obtain ⟨f, hf, hfrot⟩ := hiso
  have hfs : ∀ d, f.symm (otherEnd d) = otherEnd (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hf, Equiv.apply_symm_apply])
  have hfsrot : ∀ d, f.symm (G'.rot d) = G.rot (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hfrot, Equiv.apply_symm_apply])
  refine ⟨g ∘ f.symm, hg.comp f.symm.injective, fun a => ?_, fun b => ?_, fun d => ?_,
    fun d => ?_⟩
  · rw [← hl a, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · rw [← hr b, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  · rw [Function.comp_apply, Function.comp_apply, hfsrot, hrot]
  · rw [Function.comp_apply, Function.comp_apply, hfs]
    exact hedge (f.symm d)

end Gluing

/-- The sign of a way of joining is minus the sign of the permutation: the source's picture,
in which the free ends of the one graph point down and those of the other point up, turns the
bijections that keep the cyclic orders into the odd permutations of three strands. -/
theorem vertexGluingSign_eq_neg_sign (σ : Equiv.Perm (Fin 3)) :
    vertexGluingSign σ = -((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  unfold vertexGluingSign
  by_cases h : ∃ j : Fin 3, ∀ i, σ i = i + j
  · rw [if_pos h, (exists_forall_apply_eq_add_iff σ).1 h]
    rfl
  · rw [if_neg h]
    have h1 : Equiv.Perm.sign σ ≠ 1 := fun h1 => h ((exists_forall_apply_eq_add_iff σ).2 h1)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
    · exact absurd h2 h1
    · rw [h2]
      rfl

/-- Three of the six ways of joining have the sign `-1` and three have the sign `1`. -/
theorem sum_vertexGluingSign : ∑ σ : Equiv.Perm (Fin 3), vertexGluingSign σ = 0 :=
  sum_perm_fin_three_shift

section Theta

/-- Joining two planar theta graphs through `σ` gives the graph `thetaGluing σ`, whichever
vertices are deleted. -/
theorem isVertexGluing_thetaGluing (d₁ d₂ : Fin 3 × Bool) (σ : Equiv.Perm (Fin 3)) :
    IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁
      (ofFinThree TrivalentRibbonGraph.planarTheta) d₂ σ
      (ofFinThree (TrivalentRibbonGraph.thetaGluing σ)) := by
  refine ⟨TrivalentRibbonGraph.thetaGluingMap d₁ d₂ σ,
    TrivalentRibbonGraph.thetaGluingMap_injective d₁ d₂ σ, fun a => ?_, fun b => ?_,
    TrivalentRibbonGraph.thetaGluingMap_rot d₁ d₂ σ,
    TrivalentRibbonGraph.thetaGluingMap_otherEnd d₁ d₂ σ⟩
  · rw [Set.mem_range, TrivalentRibbonGraph.exists_thetaGluingMap_eq_inl]
    exact (not_congr (TrivalentRibbonGraph.sameCycle_planarTheta_iff d₁ a)).symm
  · rw [Set.mem_range, TrivalentRibbonGraph.exists_thetaGluingMap_eq_inr]
    exact (not_congr (TrivalentRibbonGraph.sameCycle_planarTheta_iff d₂ b)).symm

/-- The planar theta graph has no bridge. -/
theorem not_hasBridge_planarTheta : ¬(ofFinThree TrivalentRibbonGraph.planarTheta).HasBridge :=
  fun ⟨e, he⟩ => he (TrivalentRibbonGraph.planarTheta_no_bridge e)

/-- The signed average over the six ways of joining two planar theta graphs is the class of the
planar theta graph: all six summands, taken with their signs, are equal. -/
theorem sum_vertexGluingSign_smul_mk_thetaGluing (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (1 / 6 : 𝕜) • ∑ σ : Equiv.Perm (Fin 3), (vertexGluingSign σ : 𝕜) •
        Space.mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ)) =
      Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  have hterm : ∀ σ : Equiv.Perm (Fin 3), (vertexGluingSign σ : 𝕜) •
      Space.mk 𝕜 (ofFinThree (TrivalentRibbonGraph.thetaGluing σ)) =
      Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
    intro σ
    rw [Space.mk_thetaGluing, smul_smul]
    unfold vertexGluingSign
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, sum_perm_fin_three_const,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  norm_num

/-- The theta graph is a unit for the vertex product, the source's example: the vertex product
of the planar theta graph with itself is the planar theta graph, for every choice of the two
vertices. -/
theorem isVertexProduct_planarTheta_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (x : Space 𝕜) :
    IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta)
        (ofFinThree TrivalentRibbonGraph.planarTheta) x ↔
      x = Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
  have hnb : ¬((ofFinThree TrivalentRibbonGraph.planarTheta).HasBridge ∨
      (ofFinThree TrivalentRibbonGraph.planarTheta).HasBridge) :=
    fun hb => hb.elim not_hasBridge_planarTheta not_hasBridge_planarTheta
  have hsum : ∀ (d₁ d₂ : Fin 3 × Bool)
      (Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
      (∀ σ, IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁
        (ofFinThree TrivalentRibbonGraph.planarTheta) d₂ σ (Γ σ).2) →
      (1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2 =
        Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) := by
    intro d₁ d₂ Γ hΓ
    rw [← sum_vertexGluingSign_smul_mk_thetaGluing 𝕜]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Space.mk_eq_of_isIso 𝕜 _ _ ((hΓ σ).isIso (isVertexGluing_thetaGluing d₁ d₂ σ))]
  constructor
  · rintro ⟨-, -, -, h⟩
    obtain ⟨⟨d₁, d₂, Γ, hΓ⟩, hall⟩ := h hnb
    rw [hall d₁ d₂ Γ hΓ]
    exact hsum d₁ d₂ Γ hΓ
  · rintro rfl
    refine ⟨?_, ?_, fun hb => (hnb hb).elim,
      fun _ => ⟨⟨(0, false), (0, false),
        fun σ => ⟨3, ofFinThree (TrivalentRibbonGraph.thetaGluing σ)⟩,
        fun σ => isVertexGluing_thetaGluing _ _ σ⟩,
        fun d₁ d₂ Γ hΓ => (hsum d₁ d₂ Γ hΓ).symm⟩⟩
    · rw [degree_of_fin_three]
      exact Nat.one_pos
    · rw [degree_of_fin_three]
      exact Nat.one_pos

/-- The vertex product of the theta graph with itself is not zero. -/
theorem not_isVertexProduct_planarTheta_zero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ¬IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta)
      (ofFinThree TrivalentRibbonGraph.planarTheta) 0 := by
  rw [isVertexProduct_planarTheta_iff]
  exact (Space.mk_planarTheta_ne_zero 𝕜).symm

/-- Minus the theta graph is not the vertex product of the theta graph with itself: the signs of
the six ways of joining are as in the source. -/
theorem not_isVertexProduct_planarTheta_neg (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ¬IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta)
      (ofFinThree TrivalentRibbonGraph.planarTheta)
      (-Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta)) := by
  rw [isVertexProduct_planarTheta_iff]
  intro h
  have h2 : (2 : 𝕜) • Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · exact Space.mk_planarTheta_ne_zero 𝕜 h3

end Theta

section Bridge

variable {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]

/-- The dumbbell has a bridge, its middle edge. -/
theorem hasBridge_dumbbell : (ofFinThree TrivalentRibbonGraph.dumbbell).HasBridge :=
  ⟨1, TrivalentRibbonGraph.dumbbell_bridge⟩

/-- If the first factor has a bridge, the vertex product is zero. -/
theorem isVertexProduct_iff_of_hasBridge_left (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (h : G₁.HasBridge)
    (h₁ : 0 < G₁.degree) (h₂ : 0 < G₂.degree) (x : Space 𝕜) :
    IsVertexProduct 𝕜 G₁ G₂ x ↔ x = 0 :=
  ⟨fun hx => hx.2.2.1 (Or.inl h), fun hx => ⟨h₁, h₂, fun _ => hx, fun hn => (hn (Or.inl h)).elim⟩⟩

/-- If the second factor has a bridge, the vertex product is zero. -/
theorem isVertexProduct_iff_of_hasBridge_right (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (h : G₂.HasBridge)
    (h₁ : 0 < G₁.degree) (h₂ : 0 < G₂.degree) (x : Space 𝕜) :
    IsVertexProduct 𝕜 G₁ G₂ x ↔ x = 0 :=
  ⟨fun hx => hx.2.2.1 (Or.inr h), fun hx => ⟨h₁, h₂, fun _ => hx, fun hn => (hn (Or.inr h)).elim⟩⟩

/-- The vertex product of the dumbbell, which has a bridge, and the theta graph is zero. -/
theorem isVertexProduct_dumbbell_planarTheta_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (x : Space 𝕜) :
    IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.dumbbell)
      (ofFinThree TrivalentRibbonGraph.planarTheta) x ↔ x = 0 :=
  isVertexProduct_iff_of_hasBridge_left 𝕜 _ _ hasBridge_dumbbell
    (by rw [degree_of_fin_three]; exact Nat.one_pos)
    (by rw [degree_of_fin_three]; exact Nat.one_pos) x

/-- The theta graph is not the vertex product of the dumbbell and the theta graph. -/
theorem not_isVertexProduct_dumbbell_planarTheta (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ¬IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.dumbbell)
      (ofFinThree TrivalentRibbonGraph.planarTheta)
      (Space.mk 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta)) := by
  rw [isVertexProduct_dumbbell_planarTheta_iff]
  exact Space.mk_planarTheta_ne_zero 𝕜

end Bridge

section Circle

variable {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]

/-- The circle, the 3-graph without edges, has no vertex product with any 3-graph. -/
theorem not_isVertexProduct_of_isEmpty_left (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [IsEmpty E₁]
    (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (x : Space 𝕜) :
    ¬IsVertexProduct 𝕜 G₁ G₂ x := by
  intro h
  have h0 := (degree_eq_zero_iff G₁).2 inferInstance
  exact absurd h.1 (by rw [h0]; exact lt_irrefl 0)

/-- No 3-graph has a vertex product with the circle. -/
theorem not_isVertexProduct_of_isEmpty_right (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [IsEmpty E₂]
    (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (x : Space 𝕜) :
    ¬IsVertexProduct 𝕜 G₁ G₂ x := by
  intro h
  have h0 := (degree_eq_zero_iff G₂).2 inferInstance
  exact absurd h.2.1 (by rw [h0]; exact lt_irrefl 0)

/-- A vertex product is defined for 3-graphs of positive degree only. -/
theorem IsVertexProduct.degree_pos {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂} {x : Space 𝕜}
    (h : IsVertexProduct 𝕜 G₁ G₂ x) : Nonempty E₁ ∧ Nonempty E₂ := by
  constructor
  · by_contra hE
    rw [not_nonempty_iff] at hE
    exact not_isVertexProduct_of_isEmpty_left 𝕜 G₁ G₂ x h
  · by_contra hE
    rw [not_nonempty_iff] at hE
    exact not_isVertexProduct_of_isEmpty_right 𝕜 G₁ G₂ x h

end Circle

section Symmetry

variable {E₁ E₂ E : Type*} [Finite E₁] [Finite E₂] [Finite E]

/-- Joining is symmetric in the two graphs: joining the free ends of `G₂` to the free ends of
`G₁` through `σ⁻¹` gives the 3-graphs obtained by joining the free ends of `G₁` to the free
ends of `G₂` through `σ`. -/
theorem IsVertexGluing.symm {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) :
    IsVertexGluing G₂ d₂ G₁ d₁ σ⁻¹ G := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  have key : ∀ x y, Sum.swap (g x) = y ↔ g x = Sum.swap y := fun x y =>
    ⟨fun h => by rw [← h, Sum.swap_swap], fun h => by rw [h, Sum.swap_swap]⟩
  refine ⟨Sum.swap ∘ g, Sum.swap_leftInverse.injective.comp hg, fun b => ?_, fun a => ?_,
    fun d => ?_, fun d => ?_⟩
  · rw [← hr b]
    exact exists_congr fun x => key x _
  · rw [← hl a]
    exact exists_congr fun x => key x _
  · rw [Function.comp_apply, Function.comp_apply, hrot]
    cases g d <;> rfl
  · simp only [Function.comp_apply, key, Sum.swap_inl, Sum.swap_inr]
    rcases hedge d with ⟨a, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · exact Or.inr (Or.inl ⟨a, h1, h2⟩)
    · exact Or.inl ⟨b, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr
        ⟨σ i, by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl
        ⟨σ i, h1, by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]; exact h2⟩))

/-- Joining the free ends of `G₁` to those of `G₂` through `σ` and joining the free ends of
`G₂` to those of `G₁` through `σ⁻¹` give the same 3-graphs. -/
theorem isVertexGluing_comm (G₁ : RibbonThreeGraph E₁) (d₁ : E₁ × Bool)
    (G₂ : RibbonThreeGraph E₂) (d₂ : E₂ × Bool) (σ : Equiv.Perm (Fin 3))
    (G : RibbonThreeGraph E) :
    IsVertexGluing G₂ d₂ G₁ d₁ σ⁻¹ G ↔ IsVertexGluing G₁ d₁ G₂ d₂ σ G :=
  ⟨fun h => by simpa using h.symm, fun h => h.symm⟩

/-- The sign of a way of joining does not change when the two graphs are exchanged. -/
theorem vertexGluingSign_inv (σ : Equiv.Perm (Fin 3)) :
    vertexGluingSign σ⁻¹ = vertexGluingSign σ := by
  rw [vertexGluingSign_eq_neg_sign, vertexGluingSign_eq_neg_sign, Equiv.Perm.sign_inv]

/-- The vertex product of `G₁` and `G₂` is the vertex product of `G₂` and `G₁`: the six ways
of joining are the same, with the same signs. -/
theorem IsVertexProduct.symm {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G₁ : RibbonThreeGraph E₁}
    {G₂ : RibbonThreeGraph E₂} {x : Space 𝕜} (h : IsVertexProduct 𝕜 G₁ G₂ x) :
    IsVertexProduct 𝕜 G₂ G₁ x := by
  obtain ⟨h₁, h₂, hb, hn⟩ := h
  refine ⟨h₂, h₁, fun h' => hb h'.symm, fun h' => ?_⟩
  obtain ⟨⟨d₁, d₂, Γ, hΓ⟩, hall⟩ := hn fun h'' => h' h''.symm
  refine ⟨⟨d₂, d₁, fun σ => Γ σ⁻¹, fun σ => (hΓ σ⁻¹).symm⟩, fun d₂' d₁' Γ' hΓ' => ?_⟩
  rw [hall d₁' d₂' (fun σ => Γ' σ⁻¹) fun σ => (isVertexGluing_comm G₁ d₁' G₂ d₂' σ _).1 (hΓ' σ⁻¹)]
  congr 1
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans
    (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))
      fun σ => (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ' σ).2)
  rw [Equiv.inv_apply, vertexGluingSign_inv]

/-- The vertex product is commutative: an element is the vertex product of `G₁` and `G₂`
exactly when it is the vertex product of `G₂` and `G₁`. -/
theorem isVertexProduct_comm (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] (G₁ : RibbonThreeGraph E₁)
    (G₂ : RibbonThreeGraph E₂) (x : Space 𝕜) :
    IsVertexProduct 𝕜 G₁ G₂ x ↔ IsVertexProduct 𝕜 G₂ G₁ x :=
  ⟨IsVertexProduct.symm, IsVertexProduct.symm⟩

end Symmetry

section Independence

variable {E₁ E₂ E : Type*} [Finite E₁] [Finite E₂] [Finite E]

/-- Numbering the three half-edges at a vertex from the next half-edge shifts their numbers by
one. -/
theorem rot_pow_sub_one_rot {F : Type*} (Γ : TrivalentRibbonGraph F) (d : F × Bool)
    (i : Fin 3) : (Γ.rot ^ ((i - 1 : Fin 3) : ℕ)) (Γ.rot d) = (Γ.rot ^ (i : ℕ)) d := by
  fin_cases i
  · exact Γ.rot_rot_rot d
  · rfl
  · rfl

/-- The free ends of the first graph may be numbered from the next half-edge at the deleted
vertex: their numbers shift by one, and the same 3-graph is obtained by joining through the
permutation composed with the cyclic shift. -/
theorem IsVertexGluing.rot_left {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) :
    IsVertexGluing G₁ (G₁.rot d₁) G₂ d₂ (σ * finRotate 3) G := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  have hσ : ∀ i : Fin 3, (σ * finRotate 3) (i - 1) = σ i := fun i => by
    rw [Equiv.Perm.mul_apply, finRotate_apply, sub_add_cancel]
  refine ⟨g, hg, fun a => ?_, hr, hrot, fun d => ?_⟩
  · rw [hl a, Equiv.Perm.sameCycle_apply_left]
  · rcases hedge d with h | h | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i - 1, by rw [rot_pow_sub_one_rot]; exact h1,
        by rw [hσ]; exact h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i - 1, by rw [hσ]; exact h1,
        by rw [rot_pow_sub_one_rot]; exact h2⟩))

/-- The free ends of the first graph may be numbered from any half-edge at the deleted
vertex. -/
theorem IsVertexGluing.rot_pow_left {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) (m : ℕ) :
    IsVertexGluing G₁ ((G₁.rot ^ m) d₁) G₂ d₂ (σ * finRotate 3 ^ m) G := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, ← mul_assoc]
    exact ih.rot_left

/-- The free ends of the second graph may be numbered from any half-edge at the deleted
vertex. -/
theorem IsVertexGluing.rot_pow_right {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) (m : ℕ) :
    IsVertexGluing G₁ d₁ G₂ ((G₂.rot ^ m) d₂) ((finRotate 3 ^ m)⁻¹ * σ) G := by
  have h' := (h.symm.rot_pow_left m).symm
  rwa [mul_inv_rev, inv_inv] at h'

/-- Cyclic shifts of the numbers of the free ends on either side do not change the sign of a
way of joining. -/
theorem vertexGluingSign_shift (σ : Equiv.Perm (Fin 3)) (m n : ℕ) :
    vertexGluingSign ((finRotate 3 ^ n)⁻¹ * (σ * finRotate 3 ^ m)) = vertexGluingSign σ := by
  have h3 : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  rw [vertexGluingSign_eq_neg_sign, vertexGluingSign_eq_neg_sign, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, map_pow, map_pow, h3, one_pow, one_pow, one_mul,
    mul_one]

/-- The signed sum over the six ways of joining depends only on the two deleted vertices and
not on the half-edges from which their free ends are numbered: another half-edge at the same
vertex changes the numbering by a cyclic shift, which permutes the six ways of joining and
keeps their signs. -/
theorem sum_vertexGluingSign_smul_mk_eq_of_sameCycle (𝕜 : Type*) [Field 𝕜]
    {G₁ : RibbonThreeGraph E₁} {d₁ d₁' : E₁ × Bool} {G₂ : RibbonThreeGraph E₂}
    {d₂ d₂' : E₂ × Bool} (h₁ : G₁.rot.SameCycle d₁ d₁') (h₂ : G₂.rot.SameCycle d₂ d₂')
    {Γ Γ' : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)}
    (hΓ : ∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2)
    (hΓ' : ∀ σ, IsVertexGluing G₁ d₁' G₂ d₂' σ (Γ' σ).2) :
    ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2 =
      ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ' σ).2 := by
  obtain ⟨m, -, rfl⟩ := h₁.exists_pow_eq'
  obtain ⟨n, -, rfl⟩ := h₂.exists_pow_eq'
  let φ : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
    (Equiv.mulRight (finRotate 3 ^ m)).trans (Equiv.mulLeft (finRotate 3 ^ n)⁻¹)
  rw [← Equiv.sum_comp φ fun σ => (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ' σ).2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hφ : φ σ = (finRotate 3 ^ n)⁻¹ * (σ * finRotate 3 ^ m) := rfl
  rw [hφ, vertexGluingSign_shift,
    Space.mk_eq_of_isIso 𝕜 _ _ ((((hΓ σ).rot_pow_left m).rot_pow_right n).isIso (hΓ' _))]

/-- Two 3-graphs have at most one vertex product: it does not depend on the two deleted
vertices, nor on the 3-graphs that are taken for the six ways of joining. -/
theorem IsVertexProduct.unique {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G₁ : RibbonThreeGraph E₁}
    {G₂ : RibbonThreeGraph E₂} {x x' : Space 𝕜} (h : IsVertexProduct 𝕜 G₁ G₂ x)
    (h' : IsVertexProduct 𝕜 G₁ G₂ x') : x = x' := by
  by_cases hb : G₁.HasBridge ∨ G₂.HasBridge
  · rw [h.2.2.1 hb, h'.2.2.1 hb]
  · obtain ⟨⟨d₁, d₂, Γ, hΓ⟩, hall⟩ := h.2.2.2 hb
    rw [hall d₁ d₂ Γ hΓ, (h'.2.2.2 hb).2 d₁ d₂ Γ hΓ]

end Independence

section Isomorphism

variable {E₁ E₁' E₂ E₂' E : Type*} [Finite E₁] [Finite E₁'] [Finite E₂] [Finite E₂'] [Finite E]

/-- An isomorphism of the first graph carries a joining to a joining of the same 3-graph, the
deleted vertex being carried along. -/
theorem IsVertexGluing.map_left {G₁ : RibbonThreeGraph E₁} {G₁' : RibbonThreeGraph E₁'}
    {d₁ : E₁ × Bool} {G₂ : RibbonThreeGraph E₂} {d₂ : E₂ × Bool} {σ : Equiv.Perm (Fin 3)}
    {G : RibbonThreeGraph E} (f : E₁ × Bool ≃ E₁' × Bool)
    (hf : ∀ d, f (otherEnd d) = otherEnd (f d)) (hfrot : ∀ d, f (G₁.rot d) = G₁'.rot (f d))
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) : IsVertexGluing G₁' (f d₁) G₂ d₂ σ G := by
  obtain ⟨g, hg, hl, hr, hrot, hedge⟩ := h
  have hpow : ∀ (n : ℕ) (d : E₁ × Bool), f ((G₁.rot ^ n) d) = (G₁'.rot ^ n) (f d) := by
    intro n
    induction n with
    | zero => exact fun d => rfl
    | succ n ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, hfrot, ih, pow_succ', Equiv.Perm.mul_apply]
  have hsame : ∀ a, G₁'.rot.SameCycle (f d₁) (f a) ↔ G₁.rot.SameCycle d₁ a := fun a => by
    rw [RibbonGraphSanity.sameCycle_rot_iff, RibbonGraphSanity.sameCycle_rot_iff, ← hfrot,
      ← hfrot, f.apply_eq_iff_eq, f.apply_eq_iff_eq, f.apply_eq_iff_eq]
  refine ⟨Sum.map f id ∘ g, (Sum.map_injective.2 ⟨f.injective, Function.injective_id⟩).comp hg,
    fun a' => ?_, fun b => ?_, fun d => ?_, fun d => ?_⟩
  · rw [← f.apply_symm_apply a', hsame, ← hl]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [Function.comp_apply] at hx
      rcases hgx : g x with a | b
      · rw [hgx] at hx
        rw [← f.injective (Sum.inl.inj hx)]
      · rw [hgx] at hx
        exact absurd hx (by simp)
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [Function.comp_apply, hx]; rfl⟩
  · rw [← hr]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [Function.comp_apply] at hx
      rcases hgx : g x with a | b'
      · rw [hgx] at hx
        exact absurd hx (by simp)
      · rw [hgx] at hx
        exact congrArg Sum.inr (Sum.inr.inj hx)
    · rintro ⟨x, hx⟩
      exact ⟨x, by rw [Function.comp_apply, hx]; rfl⟩
  · rw [Function.comp_apply, Function.comp_apply, hrot]
    rcases g d with a | b
    · exact congrArg Sum.inl (hfrot a)
    · rfl
  · rw [Function.comp_apply, Function.comp_apply]
    rcases hedge d with ⟨a, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · exact Or.inl ⟨f a, by rw [h1]; rfl, by rw [h2, ← hf]; rfl⟩
    · exact Or.inr (Or.inl ⟨b, by rw [h1]; rfl, by rw [h2]; rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, by rw [h1, ← hpow, ← hf]; rfl, by rw [h2]; rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, by rw [h1]; rfl, by rw [h2, ← hpow, ← hf]; rfl⟩))

/-- A 3-graph isomorphic to a 3-graph with a bridge has a bridge. -/
theorem HasBridge.of_isIso {G : RibbonThreeGraph E₁} {G' : RibbonThreeGraph E₁'}
    (h : G.HasBridge) (hiso : G.IsIso G') : G'.HasBridge := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf, hfrot⟩ := hiso
  have hfs : ∀ d, f.symm (otherEnd d) = otherEnd (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hf, Equiv.apply_symm_apply])
  have hfsrot : ∀ d, f.symm (G'.rot d) = G.rot (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hfrot, Equiv.apply_symm_apply])
  refine ⟨(f (e, false)).1, fun hall => he fun d d' => ?_⟩
  have key : ∀ x y : E₁' × Bool,
      Relation.ReflTransGen
        (fun a b => b = G'.rot a ∨ (b = otherEnd a ∧ a.1 ≠ (f (e, false)).1)) x y →
      Relation.ReflTransGen (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ e))
        (f.symm x) (f.symm y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ?_
      rcases hbc with rfl | ⟨rfl, hne⟩
      · exact Or.inl (hfsrot _)
      · refine Or.inr ⟨hfs _, fun h1 => hne ?_⟩
        rw [← h1, ← fst_apply_eq f hf, f.apply_symm_apply]
  have h2 := key _ _ (hall (f d) (f d'))
  rwa [f.symm_apply_apply, f.symm_apply_apply] at h2

/-- The vertex product of `G₁` and `G₂` depends on `G₁` only up to isomorphism. -/
theorem IsVertexProduct.of_isIso_left {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {G₁ : RibbonThreeGraph E₁} {G₁' : RibbonThreeGraph E₁'} {G₂ : RibbonThreeGraph E₂}
    {x : Space 𝕜} (hiso : G₁.IsIso G₁') (h : IsVertexProduct 𝕜 G₁ G₂ x) :
    IsVertexProduct 𝕜 G₁' G₂ x := by
  obtain ⟨h₁, h₂, hb, hn⟩ := h
  refine ⟨by rw [← hiso.degree_eq]; exact h₁, h₂,
    fun h' => hb (h'.imp_left fun hh => hh.of_isIso hiso.symm), fun h' => ?_⟩
  obtain ⟨⟨d₁, d₂, Γ, hΓ⟩, hall⟩ :=
    hn fun h'' => h' (h''.imp_left fun hh => hh.of_isIso hiso)
  obtain ⟨f, hf, hfrot⟩ := hiso
  have hfs : ∀ d, f.symm (otherEnd d) = otherEnd (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hf, Equiv.apply_symm_apply])
  have hfsrot : ∀ d, f.symm (G₁'.rot d) = G₁.rot (f.symm d) := fun d =>
    (Equiv.symm_apply_eq f).2 (by rw [hfrot, Equiv.apply_symm_apply])
  exact ⟨⟨f d₁, d₂, Γ, fun σ => (hΓ σ).map_left f hf hfrot⟩, fun d₁' d₂' Γ' hΓ' =>
    hall (f.symm d₁') d₂' Γ' fun σ => (hΓ' σ).map_left f.symm hfs hfsrot⟩

/-- The vertex product is defined on isomorphism classes: isomorphic 3-graphs have the same
vertex product. -/
theorem isVertexProduct_congr (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {G₁ : RibbonThreeGraph E₁}
    {G₁' : RibbonThreeGraph E₁'} {G₂ : RibbonThreeGraph E₂} {G₂' : RibbonThreeGraph E₂'}
    (h₁ : G₁.IsIso G₁') (h₂ : G₂.IsIso G₂') (x : Space 𝕜) :
    IsVertexProduct 𝕜 G₁ G₂ x ↔ IsVertexProduct 𝕜 G₁' G₂' x :=
  ⟨fun h => ((h.of_isIso_left h₁).symm.of_isIso_left h₂).symm,
    fun h => ((h.of_isIso_left h₁.symm).symm.of_isIso_left h₂.symm).symm⟩

/-- An isomorphism of the second graph carries a joining to a joining of the same 3-graph, the
deleted vertex being carried along. -/
theorem IsVertexGluing.map_right {G₁ : RibbonThreeGraph E₁} {d₁ : E₁ × Bool}
    {G₂ : RibbonThreeGraph E₂} {G₂' : RibbonThreeGraph E₂'} {d₂ : E₂ × Bool}
    {σ : Equiv.Perm (Fin 3)} {G : RibbonThreeGraph E} (f : E₂ × Bool ≃ E₂' × Bool)
    (hf : ∀ d, f (otherEnd d) = otherEnd (f d)) (hfrot : ∀ d, f (G₂.rot d) = G₂'.rot (f d))
    (h : IsVertexGluing G₁ d₁ G₂ d₂ σ G) : IsVertexGluing G₁ d₁ G₂' (f d₂) σ G := by
  simpa using (h.symm.map_left f hf hfrot).symm

/-- The choice of the two vertices, for 3-graphs with enough symmetries. If every vertex of
`G₁` is the image of the vertex of `d₁` under an isomorphism of `G₁` with itself, and every
vertex of `G₂` is the image of the vertex of `d₂` under an isomorphism of `G₂` with itself,
then the signed average over the six ways of joining at these two vertices is the vertex
product of `G₁` and `G₂`: the signed average is the same at every two vertices. -/
theorem isVertexProduct_of_transitive (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    (hb : ¬(G₁.HasBridge ∨ G₂.HasBridge)) (h₁ : 0 < G₁.degree) (h₂ : 0 < G₂.degree)
    {d₁ : E₁ × Bool} {d₂ : E₂ × Bool}
    (ht₁ : ∀ d, ∃ f : E₁ × Bool ≃ E₁ × Bool, (∀ a, f (otherEnd a) = otherEnd (f a)) ∧
      (∀ a, f (G₁.rot a) = G₁.rot (f a)) ∧ G₁.rot.SameCycle (f d₁) d)
    (ht₂ : ∀ d, ∃ f : E₂ × Bool ≃ E₂ × Bool, (∀ a, f (otherEnd a) = otherEnd (f a)) ∧
      (∀ a, f (G₂.rot a) = G₂.rot (f a)) ∧ G₂.rot.SameCycle (f d₂) d)
    {Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)}
    (hΓ : ∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2) :
    IsVertexProduct 𝕜 G₁ G₂
      ((1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2) := by
  refine ⟨h₁, h₂, fun h => (hb h).elim, fun _ => ⟨⟨d₁, d₂, Γ, hΓ⟩, fun d₁' d₂' Γ' hΓ' => ?_⟩⟩
  obtain ⟨f₁, hf₁, hf₁rot, hs₁⟩ := ht₁ d₁'
  obtain ⟨f₂, hf₂, hf₂rot, hs₂⟩ := ht₂ d₂'
  rw [sum_vertexGluingSign_smul_mk_eq_of_sameCycle 𝕜 hs₁ hs₂
    (fun σ => ((hΓ σ).map_left f₁ hf₁ hf₁rot).map_right f₂ hf₂ hf₂rot) hΓ']

end Isomorphism

section Reverse

variable {F : Type*} [DecidableEq F] (Γ : TrivalentRibbonGraph F)

/-- Reversing the cyclic order at the vertex of `d`: after `d` comes the half-edge that was
before it. -/
theorem reverseAt_rot_self (d : F × Bool) : (Γ.reverseAt d).rot d = Γ.rot (Γ.rot d) := by
  change Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))
    (Γ.rot ((Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))).symm d)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Γ.rot_ne d).symm (Γ.rot_rot_ne d).symm,
    Equiv.swap_apply_left]

/-- Reversing the cyclic order at the vertex of `d`: after the half-edge that was next to `d`
comes `d`. -/
theorem reverseAt_rot_rot (d : F × Bool) : (Γ.reverseAt d).rot (Γ.rot d) = d := by
  change Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))
    (Γ.rot ((Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))).symm (Γ.rot d))) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_left, Γ.rot_rot_rot,
    Equiv.swap_apply_of_ne_of_ne (Γ.rot_ne d).symm (Γ.rot_rot_ne d).symm]

/-- Reversing the cyclic order at the vertex of `d`: after the half-edge that was before `d`
comes the half-edge that was next to `d`. -/
theorem reverseAt_rot_rot_rot (d : F × Bool) :
    (Γ.reverseAt d).rot (Γ.rot (Γ.rot d)) = Γ.rot d := by
  change Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))
    (Γ.rot ((Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))).symm (Γ.rot (Γ.rot d)))) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_right, Equiv.swap_apply_right]

/-- Reversing the cyclic order at the vertex of `d` changes nothing at the other vertices. -/
theorem reverseAt_rot_of_not_sameCycle (d x : F × Bool) (h : ¬Γ.rot.SameCycle d x) :
    (Γ.reverseAt d).rot x = Γ.rot x := by
  rw [RibbonGraphSanity.sameCycle_rot_iff] at h
  have h0 : x ≠ d := fun h' => h (Or.inl h')
  have h1 : x ≠ Γ.rot d := fun h' => h (Or.inr (Or.inl h'))
  have h2 : x ≠ Γ.rot (Γ.rot d) := fun h' => h (Or.inr (Or.inr h'))
  change Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))
    (Γ.rot ((Equiv.swap (Γ.rot d) (Γ.rot (Γ.rot d))).symm x)) = _
  rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne (fun h' => h0 (Γ.rot.injective h'))
      (fun h' => h1 (Γ.rot.injective h'))]

/-- Reversing the cyclic order at a vertex of a connected graph leaves it connected. -/
theorem isConnected_reverseAt (d : F × Bool) (h : Γ.IsConnected) :
    (Γ.reverseAt d).IsConnected := by
  have step : ∀ x y : F × Bool, (y = Γ.rot x ∨ y = otherEnd x) →
      Relation.ReflTransGen (fun a b => b = (Γ.reverseAt d).rot a ∨ b = otherEnd a) x y := by
    have two : ∀ x y : F × Bool, y = (Γ.reverseAt d).rot ((Γ.reverseAt d).rot x) →
        Relation.ReflTransGen (fun a b => b = (Γ.reverseAt d).rot a ∨ b = otherEnd a) x y := by
      rintro x y rfl
      exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (Or.inl rfl)) (Or.inl rfl)
    rintro x y (rfl | rfl)
    · by_cases hx : Γ.rot.SameCycle d x
      · rcases (RibbonGraphSanity.sameCycle_rot_iff Γ d x).1 hx with rfl | rfl | rfl
        · exact two _ _ (by rw [reverseAt_rot_self, reverseAt_rot_rot_rot])
        · exact two _ _ (by rw [reverseAt_rot_rot, reverseAt_rot_self])
        · exact two _ _ (by rw [reverseAt_rot_rot_rot, reverseAt_rot_rot, Γ.rot_rot_rot])
      · exact Relation.ReflTransGen.single
          (Or.inl (reverseAt_rot_of_not_sameCycle Γ d x hx).symm)
    · exact Relation.ReflTransGen.single (Or.inr rfl)
  refine ⟨h.1, fun a b => ?_⟩
  have hab := h.2 a b
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (step _ _ hbc)

end Reverse

section Loop

variable {E : Type*} [Finite E]

/-- A 3-graph without a bridge has no loop: if both half-edges of an edge lay at one vertex, the
edge of the third half-edge at that vertex would be a bridge. -/
theorem not_sameCycle_otherEnd_of_not_hasBridge (G : RibbonThreeGraph E) (hG : ¬G.HasBridge)
    (d : E × Bool) : ¬G.rot.SameCycle d (otherEnd d) := by
  intro hloop
  have hiff := RibbonGraphSanity.sameCycle_rot_iff G.toTrivalentRibbonGraph d
  -- a half-edge `c` at the vertex of the loop other than the two half-edges of the loop
  have key : ∀ c : E × Bool, G.rot.SameCycle d c → c ≠ d → c ≠ otherEnd d → False := by
    intro c hc hcd hcd'
    have h3 : ∀ x : E × Bool, G.rot.SameCycle d x → x = d ∨ x = otherEnd d ∨ x = c := by
      intro x hx
      rcases (hiff x).1 hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases (hiff _).1 hloop with h | h | h
        · exact absurd h (RibbonGraphSanity.otherEnd_ne d)
        · exact Or.inr (Or.inl h.symm)
        · rcases (hiff c).1 hc with h' | h' | h'
          · exact absurd h' hcd
          · exact Or.inr (Or.inr h'.symm)
          · exact absurd (h'.trans h.symm) hcd'
      · rcases (hiff _).1 hloop with h | h | h
        · exact absurd h (RibbonGraphSanity.otherEnd_ne d)
        · rcases (hiff c).1 hc with h' | h' | h'
          · exact absurd h' hcd
          · exact absurd (h'.trans h.symm) hcd'
          · exact Or.inr (Or.inr h'.symm)
        · exact Or.inr (Or.inl h.symm)
    refine hG ⟨c.1, fun hall => ?_⟩
    have inv : ∀ x y : E × Bool,
        Relation.ReflTransGen (fun a b => b = G.rot a ∨ (b = otherEnd a ∧ a.1 ≠ c.1)) x y →
        G.rot.SameCycle d x → G.rot.SameCycle d y := by
      intro x y hxy
      induction hxy with
      | refl => exact id
      | @tail a b _ hab ih =>
        intro hx
        have ha := ih hx
        rcases hab with rfl | ⟨rfl, hne⟩
        · exact Equiv.Perm.sameCycle_apply_right.2 ha
        · rcases h3 a ha with rfl | rfl | rfl
          · exact hloop
          · rw [RibbonGraphSanity.otherEnd_otherEnd]
          · exact absurd rfl hne
    rcases h3 _ (inv c (otherEnd c) (hall c (otherEnd c)) hc) with h | h | h
    · exact hcd' (by rw [← h, RibbonGraphSanity.otherEnd_otherEnd])
    · exact hcd (otherEnd.injective h)
    · exact RibbonGraphSanity.otherEnd_ne c h
  rcases (hiff _).1 hloop with h | h | h
  · exact RibbonGraphSanity.otherEnd_ne d h
  · exact key (G.rot (G.rot d)) ((hiff _).2 (Or.inr (Or.inr rfl)))
      (G.toTrivalentRibbonGraph.rot_rot_ne d) (by rw [h]; exact G.rot_ne (G.rot d))
  · exact key (G.rot d) ((hiff _).2 (Or.inr (Or.inl rfl))) (G.rot_ne d)
      (by rw [h]; exact (G.rot_ne (G.rot d)).symm)

end Loop

section Unit

/-- In the planar theta graph the half-edges that do not lie at the vertex of `d` are the other
half-edges of the three edges at that vertex. -/
theorem not_sameCycle_planarTheta_iff : ∀ d a : Fin 3 × Bool,
    ¬TrivalentRibbonGraph.planarTheta.rot.SameCycle d a ↔
      ∃ i : Fin 3, a = otherEnd ((TrivalentRibbonGraph.planarTheta.rot ^ (i : ℕ)) d) := by
  intro d a
  rw [TrivalentRibbonGraph.sameCycle_planarTheta_iff]
  revert d a
  decide

/-- In the planar theta graph the cyclic order at the second vertex is opposite to the cyclic
order of the same edges at the first vertex. -/
theorem planarTheta_rot_otherEnd_rot_pow : ∀ (d : Fin 3 × Bool) (i : Fin 3),
    TrivalentRibbonGraph.planarTheta.rot
        (otherEnd ((TrivalentRibbonGraph.planarTheta.rot ^ (i : ℕ)) d)) =
      otherEnd ((TrivalentRibbonGraph.planarTheta.rot ^ ((i - 1 : Fin 3) : ℕ)) d) := by
  decide

variable {E : Type*} [Finite E]

/-- Deleting a vertex of the planar theta graph leaves one vertex with three free ends. Joining
them to the free ends of a 3-graph `G` with a vertex without loops deleted puts a vertex back:
the result is a 3-graph `G'` with the half-edges of `G`, whose rotation is that of `G` away from
the deleted vertex and, at that vertex, the cyclic order carried over from the theta graph by
`σ`. -/
theorem isVertexGluing_planarTheta_left (G G' : RibbonThreeGraph E) (d₁ : Fin 3 × Bool)
    (d₂ : E × Bool) (σ : Equiv.Perm (Fin 3))
    (hloop : ∀ j : Fin 3, ¬G.rot.SameCycle d₂ (otherEnd ((G.rot ^ (j : ℕ)) d₂)))
    (h₁ : ∀ j : Fin 3,
      G'.rot ((G.rot ^ (j : ℕ)) d₂) = (G.rot ^ ((σ (σ⁻¹ j - 1) : Fin 3) : ℕ)) d₂)
    (h₂ : ∀ h, ¬G.rot.SameCycle d₂ h → G'.rot h = G.rot h) :
    IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁ G d₂ σ G' := by
  classical
  have hc : ∀ h, G.rot.SameCycle d₂ h ↔ ∃ j : Fin 3, h = (G.rot ^ (j : ℕ)) d₂ := by
    intro h
    constructor
    · intro hh
      rcases (RibbonGraphSanity.sameCycle_rot_iff G.toTrivalentRibbonGraph d₂ h).1 hh
        with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨j, rfl⟩
      exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ _
  let g : E × Bool → (Fin 3 × Bool) ⊕ (E × Bool) := fun h =>
    if hh : ∃ j : Fin 3, h = (G.rot ^ (j : ℕ)) d₂ then
      .inl (otherEnd ((TrivalentRibbonGraph.planarTheta.rot ^ ((σ⁻¹ hh.choose : Fin 3) : ℕ)) d₁))
    else .inr h
  have hg1 : ∀ j : Fin 3, g ((G.rot ^ (j : ℕ)) d₂) =
      .inl (otherEnd ((TrivalentRibbonGraph.planarTheta.rot ^ ((σ⁻¹ j : Fin 3) : ℕ)) d₁)) := by
    intro j
    have hh : ∃ j' : Fin 3, (G.rot ^ (j : ℕ)) d₂ = (G.rot ^ (j' : ℕ)) d₂ := ⟨j, rfl⟩
    simp only [g, dif_pos hh]
    rw [← TrivalentRibbonGraph.rot_pow_injective _ _ hh.choose_spec]
  have hg2 : ∀ h, ¬G.rot.SameCycle d₂ h → g h = .inr h := by
    intro h hh
    simp only [g]
    rw [dif_neg]
    rwa [← hc]
  refine ⟨g, ?_, fun a => ?_, fun b => ?_, fun h => ?_, fun h => ?_⟩
  · intro x y hxy
    by_cases hx : G.rot.SameCycle d₂ x <;> by_cases hy : G.rot.SameCycle d₂ y
    · obtain ⟨j, rfl⟩ := (hc x).1 hx
      obtain ⟨j', rfl⟩ := (hc y).1 hy
      rw [hg1, hg1] at hxy
      rw [σ⁻¹.injective (TrivalentRibbonGraph.rot_pow_injective _ _
        (otherEnd.injective (Sum.inl.inj hxy)))]
    · obtain ⟨j, rfl⟩ := (hc x).1 hx
      rw [hg1, hg2 y hy] at hxy
      exact absurd hxy (by simp)
    · obtain ⟨j', rfl⟩ := (hc y).1 hy
      rw [hg1, hg2 x hx] at hxy
      exact absurd hxy (by simp)
    · rw [hg2 x hx, hg2 y hy] at hxy
      exact Sum.inr.inj hxy
  · change _ ↔ ¬TrivalentRibbonGraph.planarTheta.rot.SameCycle d₁ a
    rw [not_sameCycle_planarTheta_iff]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hxs : G.rot.SameCycle d₂ x
      · obtain ⟨j, rfl⟩ := (hc x).1 hxs
        rw [hg1] at hx
        exact ⟨σ⁻¹ j, (Sum.inl.inj hx).symm⟩
      · rw [hg2 x hxs] at hx
        exact absurd hx (by simp)
    · rintro ⟨i, rfl⟩
      exact ⟨(G.rot ^ ((σ i : Fin 3) : ℕ)) d₂, by
        rw [hg1, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
  · constructor
    · rintro ⟨x, hx⟩
      by_cases hxs : G.rot.SameCycle d₂ x
      · obtain ⟨j, rfl⟩ := (hc x).1 hxs
        rw [hg1] at hx
        exact absurd hx (by simp)
      · rw [hg2 x hxs] at hx
        rw [← Sum.inr.inj hx]
        exact hxs
    · exact fun hb => ⟨b, hg2 b hb⟩
  · by_cases hh : G.rot.SameCycle d₂ h
    · obtain ⟨j, rfl⟩ := (hc h).1 hh
      rw [h₁ j, hg1, hg1]
      change _ = Sum.inl (TrivalentRibbonGraph.planarTheta.rot _)
      rw [planarTheta_rot_otherEnd_rot_pow, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · have hh' : ¬G.rot.SameCycle d₂ (G.rot h) := by
        rwa [Equiv.Perm.sameCycle_apply_right]
      rw [h₂ h hh, hg2 _ hh', hg2 _ hh]
      rfl
  · by_cases hh : G.rot.SameCycle d₂ h
    · obtain ⟨j, rfl⟩ := (hc h).1 hh
      refine Or.inr (Or.inr (Or.inl ⟨σ⁻¹ j, hg1 j, ?_⟩))
      rw [hg2 _ (hloop j), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · by_cases hh' : G.rot.SameCycle d₂ (otherEnd h)
      · obtain ⟨j, hj⟩ := (hc _).1 hh'
        refine Or.inr (Or.inr (Or.inr ⟨σ⁻¹ j, ?_, ?_⟩))
        · rw [hg2 h hh, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← hj,
            RibbonGraphSanity.otherEnd_otherEnd]
        · rw [hj, hg1]
          rfl
      · exact Or.inr (Or.inl ⟨h, hg2 h hh, hg2 _ hh'⟩)

/-- Conjugating the shift by `-1` with an odd permutation of `Fin 3` gives the shift by `1`. -/
theorem perm_fin_three_conj_of_sign_neg : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = -1 →
    ∀ j : Fin 3, σ (σ⁻¹ j - 1) = j + 1 := by
  decide +kernel

/-- An even permutation of `Fin 3` commutes with the shift by `-1`. -/
theorem perm_fin_three_conj_of_sign_one : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
    ∀ j : Fin 3, σ (σ⁻¹ j - 1) = j - 1 := by
  decide +kernel

/-- The free ends at a vertex of a 3-graph without a bridge do not lie at that vertex. -/
theorem not_sameCycle_otherEnd_rot_pow (G : RibbonThreeGraph E) (hG : ¬G.HasBridge)
    (d : E × Bool) (j : Fin 3) : ¬G.rot.SameCycle d (otherEnd ((G.rot ^ (j : ℕ)) d)) :=
  fun h => not_sameCycle_otherEnd_of_not_hasBridge G hG ((G.rot ^ (j : ℕ)) d)
    (Equiv.Perm.sameCycle_pow_left.2 h)

/-- Joining the planar theta graph to a 3-graph `G` without a bridge through an odd permutation
gives `G` back. -/
theorem isVertexGluing_planarTheta_left_of_sign_neg (G : RibbonThreeGraph E) (hG : ¬G.HasBridge)
    (d₁ : Fin 3 × Bool) (d₂ : E × Bool) {σ : Equiv.Perm (Fin 3)}
    (hσ : Equiv.Perm.sign σ = -1) :
    IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁ G d₂ σ G := by
  refine isVertexGluing_planarTheta_left G G d₁ d₂ σ (not_sameCycle_otherEnd_rot_pow G hG d₂)
    (fun j => ?_) (fun _ _ => rfl)
  rw [perm_fin_three_conj_of_sign_neg σ hσ]
  fin_cases j
  · rfl
  · rfl
  · exact G.rot_rot_rot d₂

/-- Joining the planar theta graph to a 3-graph `G` without a bridge through an even
permutation gives `G` with the cyclic order at the deleted vertex reversed. -/
theorem isVertexGluing_planarTheta_left_of_sign_one [DecidableEq E] (G G' : RibbonThreeGraph E)
    (hG : ¬G.HasBridge) (d₁ : Fin 3 × Bool) (d₂ : E × Bool) {σ : Equiv.Perm (Fin 3)}
    (hσ : Equiv.Perm.sign σ = 1)
    (hG' : G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d₂) :
    IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁ G d₂ σ G' := by
  refine isVertexGluing_planarTheta_left G G' d₁ d₂ σ (not_sameCycle_otherEnd_rot_pow G hG d₂)
    (fun j => ?_) (fun h hh => ?_)
  · rw [perm_fin_three_conj_of_sign_one σ hσ, hG']
    fin_cases j
    · exact reverseAt_rot_self _ d₂
    · exact reverseAt_rot_rot _ d₂
    · exact reverseAt_rot_rot_rot _ d₂
  · rw [hG']
    exact reverseAt_rot_of_not_sameCycle _ d₂ h hh

/-- A 3-graph with the cyclic order at one vertex reversed is a 3-graph. -/
theorem exists_toTrivalentRibbonGraph_eq_reverseAt [DecidableEq E] (G : RibbonThreeGraph E)
    (d : E × Bool) :
    ∃ G' : RibbonThreeGraph E,
      G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reverseAt d :=
  ⟨⟨G.toTrivalentRibbonGraph.reverseAt d, fun h =>
    isConnected_reverseAt _ d (G.isConnected_of_nonempty h)⟩, rfl⟩

/-- The theta graph is a unit for the vertex product, the source's example in general: for a
3-graph `G` of positive degree without a bridge, the vertex product of the planar theta graph
and `G` is `G`, whichever vertices are deleted. Joining through an odd permutation gives `G`
back, joining through an even permutation gives `G` with the cyclic order at one vertex
reversed, which is minus `G`; with the signs, all six summands are equal. -/
theorem isVertexProduct_planarTheta_left_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (G : RibbonThreeGraph (Fin n)) (hG : ¬G.HasBridge) (hdeg : 0 < G.degree) (x : Space 𝕜) :
    IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) G x ↔
      x = Space.mk 𝕜 G := by
  have hterm : ∀ (d₁ : Fin 3 × Bool) (d₂ : Fin n × Bool) (σ : Equiv.Perm (Fin 3)) {m : ℕ}
      (H : RibbonThreeGraph (Fin m)),
      IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁ G d₂ σ H →
      (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 H = Space.mk 𝕜 G := by
    intro d₁ d₂ σ m H hH
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · obtain ⟨G', hG'⟩ := exists_toTrivalentRibbonGraph_eq_reverseAt G d₂
      rw [Space.mk_eq_of_isIso 𝕜 _ _
          (hH.isIso (isVertexGluing_planarTheta_left_of_sign_one G G' hG d₁ d₂ hσ hG')),
        vertexGluingSign_eq_neg_sign, hσ,
        eq_neg_of_add_eq_zero_right (Space.mk_add_mk_of_reverseAt 𝕜 G G' d₂ hG')]
      simp
    · rw [Space.mk_eq_of_isIso 𝕜 _ _
          (hH.isIso (isVertexGluing_planarTheta_left_of_sign_neg G hG d₁ d₂ hσ)),
        vertexGluingSign_eq_neg_sign, hσ]
      simp
  have hsum : ∀ (d₁ : Fin 3 × Bool) (d₂ : Fin n × Bool)
      (Γ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
      (∀ σ, IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) d₁ G d₂ σ (Γ σ).2) →
      (1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2 = Space.mk 𝕜 G := by
    intro d₁ d₂ Γ hΓ
    rw [Finset.sum_congr rfl fun σ _ => hterm d₁ d₂ σ _ (hΓ σ), sum_perm_fin_three_const,
      ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
    norm_num
  constructor
  · rintro ⟨-, -, -, h⟩
    obtain ⟨⟨d₁, d₂, Γ, hΓ⟩, hall⟩ := h fun hb => hb.elim not_hasBridge_planarTheta hG
    rw [hall d₁ d₂ Γ hΓ]
    exact hsum d₁ d₂ Γ hΓ
  · rintro rfl
    have hne : Nonempty (Fin n) := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      exact absurd hdeg (by rw [(degree_eq_zero_iff G).2 hE]; exact lt_irrefl 0)
    obtain ⟨e⟩ := hne
    obtain ⟨G', hG'⟩ := exists_toTrivalentRibbonGraph_eq_reverseAt G (e, false)
    have hΓ : ∀ σ : Equiv.Perm (Fin 3),
        IsVertexGluing (ofFinThree TrivalentRibbonGraph.planarTheta) (0, false) G (e, false) σ
          (if Equiv.Perm.sign σ = 1 then (⟨n, G'⟩ : Σ n : ℕ, RibbonThreeGraph (Fin n))
            else ⟨n, G⟩).2 := by
      intro σ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
      · rw [if_pos hσ]
        exact isVertexGluing_planarTheta_left_of_sign_one G G' hG _ _ hσ hG'
      · rw [if_neg (by rw [hσ]; decide)]
        exact isVertexGluing_planarTheta_left_of_sign_neg G hG _ _ hσ
    exact ⟨by rw [degree_of_fin_three]; exact Nat.one_pos, hdeg,
      fun hb => (hb.elim not_hasBridge_planarTheta hG).elim,
      fun _ => ⟨⟨(0, false), (e, false), _, hΓ⟩,
        fun d₁ d₂ Γ hΓ' => (hsum d₁ d₂ Γ hΓ').symm⟩⟩

/-- The theta graph is a unit for the vertex product on the right as well. -/
theorem isVertexProduct_planarTheta_right_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {n : ℕ}
    (G : RibbonThreeGraph (Fin n)) (hG : ¬G.HasBridge) (hdeg : 0 < G.degree) (x : Space 𝕜) :
    IsVertexProduct 𝕜 G (ofFinThree TrivalentRibbonGraph.planarTheta) x ↔
      x = Space.mk 𝕜 G :=
  (isVertexProduct_comm 𝕜 _ _ x).trans (isVertexProduct_planarTheta_left_iff 𝕜 G hG hdeg x)

/-- The tetrahedron has no bridge. -/
theorem not_hasBridge_tetrahedron : ¬tetrahedron.HasBridge := by
  rintro ⟨e, he⟩
  have h : ∀ e : Fin 6, ∃ d₀ : Fin 6 × Bool, ∀ d : Fin 6 × Bool, ∃ i, i < 3 ∧ ∃ k, k < 3 ∧
      ((TrivalentRibbonGraph.tetrahedron.rot ^ i) d₀ = d ∨
        (((TrivalentRibbonGraph.tetrahedron.rot ^ i) d₀).1 ≠ e ∧
          (TrivalentRibbonGraph.tetrahedron.rot ^ k)
            (otherEnd ((TrivalentRibbonGraph.tetrahedron.rot ^ i) d₀)) = d)) := by
    decide +kernel
  obtain ⟨d₀, hd₀⟩ := h e
  refine he (TrivalentRibbonGraph.tetrahedron.reflTransGen_avoiding_of_forall_exists e d₀
    fun d => ?_)
  obtain ⟨i, -, k, -, h⟩ := hd₀ d
  exact ⟨i, k, h⟩

/-- The source's example for a 3-graph with four vertices: the vertex product of the theta
graph and the tetrahedron is the tetrahedron. Here the deleted vertex of the tetrahedron leaves
three edges that are not cut, which the joining keeps. -/
theorem isVertexProduct_planarTheta_tetrahedron_iff (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (x : Space 𝕜) :
    IsVertexProduct 𝕜 (ofFinThree TrivalentRibbonGraph.planarTheta) tetrahedron x ↔
      x = Space.mk 𝕜 tetrahedron :=
  isVertexProduct_planarTheta_left_iff 𝕜 tetrahedron not_hasBridge_tetrahedron
    (by rw [tetrahedron_degree]; exact Nat.two_pos) x

end Unit

section Tetrahedron

/-- The graph obtained from two tetrahedra by deleting the central vertex of each and joining
the free ends through `σ` is a 3-graph: a prism over a triangle, with six vertices. -/
def tetrahedronGluing (σ : Equiv.Perm (Fin 3)) : RibbonThreeGraph (Fin 9) :=
  ⟨TrivalentRibbonGraph.tetrahedronGluing σ,
    fun _ => TrivalentRibbonGraph.tetrahedronGluing_isConnected σ⟩

/-- The vertex product lowers the degree by one: the prisms obtained by joining two tetrahedra,
of degree `2`, have degree `3`. -/
theorem tetrahedronGluing_degree (σ : Equiv.Perm (Fin 3)) : (tetrahedronGluing σ).degree = 3 := by
  have h : Nat.card (tetrahedronGluing σ).Vertex = 6 :=
    TrivalentRibbonGraph.tetrahedronGluing_card_vertex σ
  unfold degree
  rw [h]

/-- Joining two tetrahedra at their central vertices through `σ` gives the prism
`tetrahedronGluing σ`. -/
theorem isVertexGluing_tetrahedronGluing (σ : Equiv.Perm (Fin 3)) :
    IsVertexGluing tetrahedron (0, false) tetrahedron (0, false) σ (tetrahedronGluing σ) := by
  refine ⟨TrivalentRibbonGraph.tetrahedronGluingMap σ,
    TrivalentRibbonGraph.tetrahedronGluingMap_injective σ, fun a => ?_, fun b => ?_,
    TrivalentRibbonGraph.tetrahedronGluingMap_rot σ,
    TrivalentRibbonGraph.tetrahedronGluingMap_otherEnd σ⟩
  · rw [Set.mem_range, TrivalentRibbonGraph.exists_tetrahedronGluingMap_eq_inl]
    exact not_congr (RibbonGraphSanity.sameCycle_rot_iff _ _ a).symm
  · rw [Set.mem_range, TrivalentRibbonGraph.exists_tetrahedronGluingMap_eq_inr]
    exact not_congr (RibbonGraphSanity.sameCycle_rot_iff _ _ b).symm

/-- The rotations of the tetrahedron carry its central vertex to every vertex: every half-edge
lies at the image of the central vertex under an isomorphism of the tetrahedron with itself. -/
theorem exists_equiv_tetrahedron_sameCycle (d : Fin 6 × Bool) :
    ∃ f : Fin 6 × Bool ≃ Fin 6 × Bool, (∀ a, f (otherEnd a) = otherEnd (f a)) ∧
      (∀ a, f (tetrahedron.rot a) = tetrahedron.rot (f a)) ∧
      tetrahedron.rot.SameCycle (f (0, false)) d := by
  obtain ⟨i, -, j, -, k, -, h⟩ := TrivalentRibbonGraph.tetrahedron_exists_turn_flip d
  have hc : ∀ g : Equiv.Perm (Fin 6 × Bool),
      Commute TrivalentRibbonGraph.tetrahedronTurn g →
      Commute TrivalentRibbonGraph.tetrahedronFlip g → ∀ a,
      (TrivalentRibbonGraph.tetrahedronTurn ^ i * TrivalentRibbonGraph.tetrahedronFlip ^ j)
        (g a) =
      g ((TrivalentRibbonGraph.tetrahedronTurn ^ i * TrivalentRibbonGraph.tetrahedronFlip ^ j)
        a) := by
    intro g h1 h2 a
    have h3 := ((h1.pow_left i).mul_left (h2.pow_left j)).eq
    exact congrFun (congrArg DFunLike.coe h3) a
  refine ⟨TrivalentRibbonGraph.tetrahedronTurn ^ i * TrivalentRibbonGraph.tetrahedronFlip ^ j,
    hc otherEnd (Equiv.ext fun a => (TrivalentRibbonGraph.tetrahedronTurn_spec a).1)
      (Equiv.ext fun a => (TrivalentRibbonGraph.tetrahedronFlip_spec a).1),
    hc TrivalentRibbonGraph.tetrahedron.rot
      (Equiv.ext fun a => (TrivalentRibbonGraph.tetrahedronTurn_spec a).2)
      (Equiv.ext fun a => (TrivalentRibbonGraph.tetrahedronFlip_spec a).2), ?_⟩
  rw [← h]
  exact TrivalentRibbonGraph.sameCycle_rot_pow _ _ k

/-- The vertex product of the tetrahedron with itself is the signed average of the six prisms
obtained by joining at the two central vertices: the rotations of the tetrahedron carry the
central vertex to every vertex, so the signed average is the same at every two vertices. -/
theorem isVertexProduct_tetrahedron_tetrahedron (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    IsVertexProduct 𝕜 tetrahedron tetrahedron
      ((1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (tetrahedronGluing σ)) :=
  isVertexProduct_of_transitive 𝕜
    (fun h => h.elim not_hasBridge_tetrahedron not_hasBridge_tetrahedron)
    (by rw [tetrahedron_degree]; exact Nat.two_pos)
    (by rw [tetrahedron_degree]; exact Nat.two_pos)
    exists_equiv_tetrahedron_sameCycle exists_equiv_tetrahedron_sameCycle
    (Γ := fun σ => ⟨9, tetrahedronGluing σ⟩) isVertexGluing_tetrahedronGluing

end Tetrahedron

section Owed

variable (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {E₁ E₂ : Type*} [Finite E₁] [Finite E₂]

/-- Every two 3-graphs of positive degree have exactly one vertex product. -/
theorem exists_unique_vertexProduct (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂)
    (h₁ : 0 < G₁.degree) (h₂ : 0 < G₂.degree) : ∃! x : Space 𝕜, IsVertexProduct 𝕜 G₁ G₂ x :=
  existsUnique_isVertexProduct 𝕜 G₁ G₂ h₁ h₂

/-- For 3-graphs without a bridge the signed average is the same at every two choices of the
deleted vertices. No symmetry of the graphs is assumed. -/
theorem signedAverage_eq_of_not_hasBridge {G₁ : RibbonThreeGraph E₁} {G₂ : RibbonThreeGraph E₂}
    (hb₁ : ¬G₁.HasBridge) (hb₂ : ¬G₂.HasBridge) {d₁ d₁' : E₁ × Bool} {d₂ d₂' : E₂ × Bool}
    {Γ Γ' : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)}
    (h : ∀ σ, IsVertexGluing G₁ d₁ G₂ d₂ σ (Γ σ).2)
    (h' : ∀ σ, IsVertexGluing G₁ d₁' G₂ d₂' σ (Γ' σ).2) :
    (1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ σ).2 =
      (1 / 6 : 𝕜) • ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Γ' σ).2 := by
  have hmk : ∀ (a : E₁ × Bool) (b : E₂ × Bool)
      (Δ : Equiv.Perm (Fin 3) → Σ n : ℕ, RibbonThreeGraph (Fin n)),
      (∀ σ, IsVertexGluing G₁ a G₂ b σ (Δ σ).2) →
      ∑ σ, (vertexGluingSign σ : 𝕜) • Space.mk 𝕜 (Δ σ).2 = signedSum G₁ G₂ a b 𝕜 :=
    fun a b Δ hΔ => Finset.sum_congr rfl fun σ _ => by
      rw [(hΔ σ).mk_eq (G₁.isLoopFreeAt_of_not_hasBridge hb₁ a)
        (G₂.isLoopFreeAt_of_not_hasBridge hb₂ b)]
  rw [hmk _ _ _ h, hmk _ _ _ h', signedSum_eq hb₁ hb₂ d₁ d₁' d₂ d₂']

/-- The vertex product respects the relations of the space of 3-graphs: it is given by a bilinear
product on the space. -/
theorem exists_bilinear_vertexProduct :
    ∃ L : Space 𝕜 →ₗ[𝕜] Space 𝕜 →ₗ[𝕜] Space 𝕜,
      ∀ (n₁ n₂ : ℕ) (G₁ : RibbonThreeGraph (Fin n₁)) (G₂ : RibbonThreeGraph (Fin n₂)),
        0 < G₁.degree → 0 < G₂.degree →
          IsVertexProduct 𝕜 G₁ G₂ (L (Space.mk 𝕜 G₁) (Space.mk 𝕜 G₂)) :=
  exists_bilinear_isVertexProduct 𝕜

/-- Reversing the cyclic order at any vertex of a factor changes the sign of the vertex
product. -/
theorem IsVertexProduct.neg_of_reverseAt {n₁ n₂ : ℕ} {G₁ G₁' : RibbonThreeGraph (Fin n₁)}
    {G₂ : RibbonThreeGraph (Fin n₂)} {x x' : Space 𝕜} (d : Fin n₁ × Bool)
    (hG : G₁'.toTrivalentRibbonGraph = G₁.toTrivalentRibbonGraph.reverseAt d)
    (h : IsVertexProduct 𝕜 G₁ G₂ x) (h' : IsVertexProduct 𝕜 G₁' G₂ x') : x' = -x := by
  rw [h.unique (isVertexProduct_vertexValue h.1 h.2.1),
    h'.unique (isVertexProduct_vertexValue h'.1 h'.2.1)]
  exact eq_neg_of_add_eq_zero_right (vertexValue_reverseAt d hG)

/-- The vertex products with a fixed 3-graph of three 3-graphs related by IHX are related by
IHX. -/
theorem IsVertexProduct.ihx {n₁ n₂ : ℕ} {G H X : RibbonThreeGraph (Fin n₁)}
    {G₂ : RibbonThreeGraph (Fin n₂)} {xG xH xX : Space 𝕜} (d : Fin n₁ × Bool)
    (hd : ¬G.rot.SameCycle d (otherEnd d))
    (hH : H.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxH d)
    (hX : X.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.ihxX d)
    (hG : IsVertexProduct 𝕜 G G₂ xG) (hxH : IsVertexProduct 𝕜 H G₂ xH)
    (hxX : IsVertexProduct 𝕜 X G₂ xX) : xG - xH + xX = 0 := by
  rw [hG.unique (isVertexProduct_vertexValue hG.1 hG.2.1),
    hxH.unique (isVertexProduct_vertexValue hxH.1 hxH.2.1),
    hxX.unique (isVertexProduct_vertexValue hxX.1 hxX.2.1)]
  exact vertexValue_ihx d hd hH hX

/-- A 3-graph with a bridge is zero in the space of 3-graphs, so the value zero given to a
product with such a 3-graph is forced. -/
theorem mk_eq_zero_of_bridge {n : ℕ} (G : RibbonThreeGraph (Fin n)) (hb : G.HasBridge) :
    Space.mk 𝕜 G = 0 :=
  Space.mk_eq_zero_of_hasBridge G hb

end Owed

end RibbonThreeGraph
