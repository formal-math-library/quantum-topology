import Canon.Geometry.Orbifold.Topological
import Canon.Geometry.Orbifold.Basic
import Canon.Lemmas.Brouwer.ChartedDomain
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for topological orbifolds

* The projection `Ũ → X` of a chart is continuous and open, its image is the domain and its
  fibres are the orbits of the group, which are finite.
* A transition lies over an inclusion of domains, its embedding is continuous and injective, the
  order of the source group is at most that of the target group and isotropy groups go into
  isotropy groups; transitions compose, and translating a transition by an element of the target
  group gives exactly the related transitions.
* In an atlas the class of a chart over itself is that of the identity, the classes compose, and
  charts with one domain have groups of one order; the domains cover and are closed under
  intersection.
* The underlying space of an orbifold is locally connected; the rational numbers have no atlas.
* The stabilizers of two points of a chart over one point are conjugate.  A transition is full
  when the elements of the target group that carry a point of the image of the embedding into the
  image come from the source group; a full transition carries stabilizers onto stabilizers.  The
  transitions of an atlas are full.
* A chart is effective when no element of its group other than the identity fixes an open set
  pointwise.  For effective charts the condition that isotropy groups do not depend on the chart
  follows from the other conditions on an atlas, by invariance of domain.  The mirror, the cone
  and the charts with trivial group are effective; a point with a group that is not trivial is
  not.
* An orbifold determines the isotropy groups of its points up to isomorphism.  So the line with a
  group of order two that moves nothing is another orbifold than the line with the trivial group,
  and no atlas has the charts of both.
* Merging is not transitive: the line with the trivial group and the line as the quotient of
  `ℝ ∖ {0}` by a group of order two are one orbifold, though no atlas has the charts of both.
* The half-line `[0, ∞)` is the quotient of the line by a reflection: the chart `mirror`, the
  chart `regular` of `(0, ∞)` with trivial group, the fold between them and the atlas
  `mirrorAtlas` of the two; the isotropy group is of order two at the origin and trivial
  elsewhere, no transition runs from `mirror` to `regular`, and the two translates of the fold are
  distinct but related.
* On a point, an orbifold structure remembers the order of its group: the atlases of the one
  chart with groups of different orders give different orbifolds, and no atlas contains both
  charts; a chart of dimension zero has at most one point in its domain, so that the discrete
  space of two points is not the domain of such a chart.
* Identified transitions into a chart with a commutative group have the same homomorphism; at a
  point with the cyclic group of order three the identity and the inversion are not identified,
  and these are the two classes of transitions of that chart to itself.
* A manifold modelled on `ℝⁿ`, such as the sphere `Sⁿ`, is an orbifold in which every group is
  trivial: its charts are those of all the open partial homeomorphisms to `ℝⁿ`, and any two
  transitions between such charts are identified.  Conversely, in an orbifold with trivial groups
  every point has an open neighbourhood homeomorphic to an open subset of `ℝⁿ`.
* The quotient of `ℝⁿ` by a finite group is a Hausdorff space with a chart, which alone is an
  atlas; for the rotations of order `k` of the plane this is the cone `ℝ²/ℤ_k`, whose stabilizer
  is the whole group at the origin and trivial elsewhere.
* An effective chart `OrbifoldChart` gives a chart here, and an embedding of such charts over
  the identity gives a transition.
-/

namespace TopologicalOrbifoldSanity

open TopologicalOrbifold MulAction TopologicalSpace

universe u

noncomputable section

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-! ### The projection of a chart -/

/-- The projection of a chart takes its values in the domain. -/
theorem proj_mem_domain (c : Chart n X) (x : c.cover) : c.proj x ∈ c.domain :=
  (c.φ.symm _).2

/-- The projection is invariant under the group. -/
theorem proj_smul (c : Chart n X) (γ : c.Γ) (x : c.cover) : c.proj (γ • x) = c.proj x := by
  unfold Chart.proj
  rw [show (Quotient.mk _ (γ • x) : orbitRel.Quotient c.Γ c.cover) = Quotient.mk _ x from
    Quotient.sound ⟨γ, rfl⟩]

/-- Two points have the same image in the underlying space exactly when they lie in one orbit:
the projection identifies the domain with the set of orbits. -/
theorem proj_eq_proj_iff (c : Chart n X) (x y : c.cover) :
    c.proj x = c.proj y ↔ ∃ γ : c.Γ, γ • x = y := by
  constructor
  · intro h
    have h' : (Quotient.mk _ x : orbitRel.Quotient c.Γ c.cover) = Quotient.mk _ y :=
      c.φ.symm.injective (Subtype.ext h)
    obtain ⟨γ, hγ⟩ := Quotient.exact h'
    exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩
  · rintro ⟨γ, rfl⟩
    exact (proj_smul c γ x).symm

/-- The projection of a chart maps onto its domain. -/
theorem range_proj (c : Chart n X) : Set.range c.proj = c.domain := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact proj_mem_domain c x
  · intro hp
    obtain ⟨x, hx⟩ := Quotient.mk_surjective (c.φ ⟨p, hp⟩)
    exact ⟨x, by unfold Chart.proj; rw [hx, Homeomorph.symm_apply_apply]⟩

/-- The projection of a chart is continuous. -/
theorem continuous_proj (c : Chart n X) : Continuous c.proj :=
  continuous_subtype_val.comp (c.φ.symm.continuous.comp continuous_quotient_mk')

/-- The projection of a chart is an open map. -/
theorem isOpenMap_proj (c : Chart n X) : IsOpenMap c.proj :=
  (c.domain.isOpen.isOpenMap_subtype_val.comp c.φ.symm.isOpenMap).comp
    (isOpenMap_quotient_mk'_mul (Γ := c.Γ) (T := c.cover))

/-- The group of a chart is finite. -/
theorem finite_group (c : Chart n X) : Finite c.Γ :=
  c.finite

/-- Every element of the group of a chart acts continuously. -/
theorem continuous_smul (c : Chart n X) (γ : c.Γ) : Continuous fun x : c.cover => γ • x :=
  continuous_const_smul γ

/-- The fibres of the projection of a chart are finite: they are the orbits of a finite group. -/
theorem finite_preimage_proj (c : Chart n X) (p : X) : (c.proj ⁻¹' {p}).Finite := by
  rcases (c.proj ⁻¹' {p}).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact Set.finite_empty
  · have : c.proj ⁻¹' {p} = orbit c.Γ x := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← (hx : c.proj x = p), eq_comm,
        proj_eq_proj_iff]
      rfl
    rw [this]
    exact Set.finite_range _

/-! ### Transitions -/

variable {c d e : Chart n X}

/-- The identity transition of a chart. -/
def Transition.refl (c : Chart n X) : c.Transition c where
  f := MonoidHom.id _
  injective_f := Function.injective_id
  lift := id
  isEmbedding_lift := Topology.IsEmbedding.id
  map_smul _ _ := rfl
  proj_lift _ := rfl

/-- The composite of two transitions. -/
def Transition.comp (s : c.Transition d) (t : d.Transition e) : c.Transition e where
  f := t.f.comp s.f
  injective_f := t.injective_f.comp s.injective_f
  lift := t.lift ∘ s.lift
  isEmbedding_lift := t.isEmbedding_lift.comp s.isEmbedding_lift
  map_smul γ x := by simp only [Function.comp_apply, s.map_smul, t.map_smul, MonoidHom.comp_apply]
  proj_lift x := by rw [Function.comp_apply, t.proj_lift, s.proj_lift]

/-- The transition obtained from `s` by composing the embedding with the action of `γ` and
conjugating the homomorphism by `γ`. -/
def Transition.translate (γ : d.Γ) (s : c.Transition d) : c.Transition d where
  f := (MulAut.conj γ).toMonoidHom.comp s.f
  injective_f := (MulAut.conj γ).injective.comp s.injective_f
  lift x := γ • s.lift x
  isEmbedding_lift := (Homeomorph.smul γ).isEmbedding.comp s.isEmbedding_lift
  map_smul g x := by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, s.map_smul,
      ← mul_smul, inv_mul_cancel_right]
  proj_lift x := by rw [proj_smul, s.proj_lift]

/-- A transition is determined by its homomorphism and its embedding. -/
theorem transition_ext {s t : c.Transition d} (hf : ∀ g, s.f g = t.f g)
    (hl : ∀ x, s.lift x = t.lift x) : s = t := by
  obtain ⟨f, _, l, _, _, _⟩ := s
  obtain ⟨f', _, l', _, _, _⟩ := t
  obtain rfl : f = f' := MonoidHom.ext hf
  obtain rfl : l = l' := funext hl
  rfl

/-- The transitions identified with `s` are its translates by the elements of the group of the
target chart. -/
theorem rel_iff_exists_translate (s t : c.Transition d) :
    Chart.Transition.Rel s t ↔ ∃ γ : d.Γ, t = Transition.translate γ s :=
  ⟨fun ⟨γ, h₁, h₂⟩ => ⟨γ, transition_ext h₂ h₁⟩, fun ⟨γ, h⟩ => h ▸ ⟨γ, fun _ => rfl, fun _ => rfl⟩⟩

/-- Identified transitions have conjugate homomorphisms. -/
theorem rel_exists_conj {s t : c.Transition d} (h : Chart.Transition.Rel s t) :
    ∃ γ : d.Γ, ∀ g, t.f g = γ * s.f g * γ⁻¹ :=
  let ⟨γ, _, h₂⟩ := h
  ⟨γ, h₂⟩

/-- **A commutative group.** Transitions into a chart whose group is commutative that are
identified have the same homomorphism: conjugation in a commutative group changes nothing. -/
theorem rel_f_eq_of_comm {s t : c.Transition d} (hd : ∀ a b : d.Γ, a * b = b * a)
    (h : Chart.Transition.Rel s t) : t.f = s.f := by
  obtain ⟨γ, -, h₂⟩ := h
  ext g
  rw [h₂ g, hd γ, mul_inv_cancel_right]

/-- Identified transitions have embeddings that differ by an element of the group. -/
theorem rel_exists_smul {s t : c.Transition d} (h : Chart.Transition.Rel s t) :
    ∃ γ : d.Γ, ∀ x, t.lift x = γ • s.lift x :=
  let ⟨γ, h₁, _⟩ := h
  ⟨γ, h₁⟩

/-- A transition exists only over an inclusion of the domains. -/
theorem domain_le (s : c.Transition d) : c.domain ≤ d.domain := by
  intro p hp
  rw [← SetLike.mem_coe, ← range_proj] at hp
  obtain ⟨x, rfl⟩ := hp
  rw [← s.proj_lift]
  exact proj_mem_domain d _

/-- The group of the source chart of a transition is at most as large as that of the target. -/
theorem card_le (s : c.Transition d) : Nat.card c.Γ ≤ Nat.card d.Γ :=
  Nat.card_le_card_of_injective s.f s.injective_f

/-- A transition carries the isotropy group of a point into the isotropy group of its image. -/
theorem map_stabilizer_le (s : c.Transition d) (x : c.cover) :
    (stabilizer c.Γ x).map s.f ≤ stabilizer d.Γ (s.lift x) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_stabilizer_iff, ← s.map_smul, show γ • x = x from hγ]

/-- The embedding of a transition is continuous. -/
theorem continuous_lift (s : c.Transition d) : Continuous s.lift :=
  s.isEmbedding_lift.continuous

/-- The embedding of a transition is injective. -/
theorem injective_lift (s : c.Transition d) : Function.Injective s.lift :=
  s.isEmbedding_lift.injective

/-- Composition of transitions respects the identification. -/
theorem rel_comp {s s' : c.Transition d} {t t' : d.Transition e}
    (hs : Chart.Transition.Rel s s') (ht : Chart.Transition.Rel t t') :
    Chart.Transition.Rel (Transition.comp s t) (Transition.comp s' t') := by
  obtain ⟨a, ha₁, ha₂⟩ := hs
  obtain ⟨b, hb₁, hb₂⟩ := ht
  refine ⟨b * t.f a, fun x => ?_, fun g => ?_⟩
  · change t'.lift (s'.lift x) = (b * t.f a) • t.lift (s.lift x)
    rw [ha₁, hb₁, t.map_smul, mul_smul]
  · change t'.f (s'.f g) = b * t.f a * t.f (s.f g) * (b * t.f a)⁻¹
    rw [ha₂, hb₂, map_mul, map_mul, map_inv]
    group

/-- The composite of two classes of transitions. -/
def classComp (σ : Quotient (Chart.Transition.setoid c d))
    (τ : Quotient (Chart.Transition.setoid d e)) : Quotient (Chart.Transition.setoid c e) :=
  Quotient.map₂ Transition.comp (fun _ _ hs _ _ ht => rel_comp hs ht) σ τ

/-- A self-transition of a chart whose square is identified with itself is identified with the
identity: its embedding is onto, since its image is invariant and meets every orbit. -/
theorem rel_refl_of_rel_comp_self (s : c.Transition c)
    (h : Chart.Transition.Rel s (Transition.comp s s)) :
    Chart.Transition.Rel (Transition.refl c) s := by
  obtain ⟨γ, h₁, h₂⟩ := h
  have hsurj : Function.Surjective s.f :=
    (Finite.injective_iff_surjective).1 s.injective_f
  have hlift : Function.Surjective s.lift := by
    intro y
    obtain ⟨δ, hδ⟩ := (proj_eq_proj_iff c (s.lift y) y).1 (s.proj_lift y)
    obtain ⟨ε, rfl⟩ := hsurj δ
    exact ⟨ε • y, by rw [s.map_smul, hδ]⟩
  refine ⟨γ, fun y => ?_, fun g => ?_⟩
  · obtain ⟨x, rfl⟩ := hlift y
    exact h₁ x
  · obtain ⟨g', rfl⟩ := hsurj g
    exact h₂ g'

/-! ### Stabilizers, full transitions and effective charts -/

/-- The stabilizers of two points of a chart over one point of the space are conjugate. -/
theorem exists_stabilizer_eq_map_conj (c : Chart n X) (y z : c.cover) (h : c.proj y = c.proj z) :
    ∃ γ : c.Γ, stabilizer c.Γ z = (stabilizer c.Γ y).map (MulAut.conj γ).toMonoidHom := by
  obtain ⟨γ, rfl⟩ := (proj_eq_proj_iff c y z).1 h
  exact ⟨γ, stabilizer_smul_eq_stabilizer_map_conj γ y⟩

/-- The stabilizers of two points of a chart over one point of the space are isomorphic. -/
theorem nonempty_mulEquiv_stabilizer (c : Chart n X) (y z : c.cover) (h : c.proj y = c.proj z) :
    Nonempty (stabilizer c.Γ y ≃* stabilizer c.Γ z) :=
  c.nonempty_stabilizer_mulEquiv h

/-- A transition is full when the elements of the target group carrying a point of the image of
the embedding to a point of the image all come from the source group. -/
def IsFull (s : c.Transition d) : Prop :=
  ∀ (γ : d.Γ) (x y : c.cover), γ • s.lift x = s.lift y → γ ∈ s.f.range

/-- A full transition carries the stabilizer of a point onto the stabilizer of its image. -/
theorem map_stabilizer_eq_of_isFull (s : c.Transition d) (hs : IsFull s) (x : c.cover) :
    (stabilizer c.Γ x).map s.f = stabilizer d.Γ (s.lift x) := by
  refine le_antisymm (map_stabilizer_le s x) fun γ hγ => ?_
  obtain ⟨g, rfl⟩ := hs γ x x hγ
  refine ⟨g, ?_, rfl⟩
  exact injective_lift s (by rw [s.map_smul]; exact hγ)

/-- Along a full transition the stabilizers of a point and of its image are isomorphic. -/
theorem nonempty_mulEquiv_of_isFull (s : c.Transition d) (hs : IsFull s) (x : c.cover) :
    Nonempty (stabilizer c.Γ x ≃* stabilizer d.Γ (s.lift x)) := by
  rw [← map_stabilizer_eq_of_isFull s hs x]
  exact ⟨(stabilizer c.Γ x).equivMapOfInjective s.f s.injective_f⟩

/-- A transition to a chart whose group is not larger is full: its homomorphism is onto. -/
theorem isFull_of_card_le (s : c.Transition d) (h : Nat.card d.Γ ≤ Nat.card c.Γ) : IsFull s :=
  fun γ _ _ _ => MonoidHom.mem_range.2 ((s.injective_f.bijective_of_nat_card_le h).2 γ)

/-- A chart is effective when no element of its group other than the identity fixes an open
subset of `Ũ` pointwise. -/
def IsEffective (c : Chart n X) : Prop :=
  ∀ γ : c.Γ, γ ≠ 1 → interior {x : c.cover | γ • x = x} = ∅

/-- The set of the points fixed by an element of the group of a chart is closed. -/
theorem isClosed_fixedPoints (c : Chart n X) (γ : c.Γ) : IsClosed {x : c.cover | γ • x = x} :=
  isClosed_eq (continuous_smul c γ) continuous_id

/-- A chart in which the stabilizers are trivial outside a set with empty interior is
effective. -/
theorem isEffective_of_stabilizer_eq_bot (c : Chart n X) (S : Set c.cover) (hS : interior S = ∅)
    (h : ∀ x, x ∉ S → stabilizer c.Γ x = ⊥) : IsEffective c := by
  intro γ hγ
  refine Set.eq_empty_of_subset_empty (hS ▸ interior_mono fun x hx => ?_)
  by_contra hxS
  have hmem : γ ∈ stabilizer c.Γ x := hx
  rw [h x hxS] at hmem
  exact hγ (Subgroup.mem_bot.1 hmem)

/-- A chart with trivial group is effective. -/
theorem isEffective_of_subsingleton (c : Chart n X) [Subsingleton c.Γ] : IsEffective c :=
  fun γ hγ => absurd (Subsingleton.elim γ 1) hγ

/-- A point of a nontrivial real normed space, taken as the full open subset of itself, is not
open: the set of one point has empty interior. -/
theorem interior_singleton_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : (⊤ : Opens E)) : interior ({x} : Set (⊤ : Opens E)) = ∅ := by
  by_contra h
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 h
  obtain rfl : y = x := Set.mem_singleton_iff.1 (interior_subset hy)
  have hopen : IsOpen ({(y : E)} : Set E) := by
    have h1 := (⊤ : Opens E).isOpen.isOpenMap_subtype_val _
      (isOpen_interior (s := ({y} : Set (⊤ : Opens E))))
    have h2 : Subtype.val '' interior ({y} : Set (⊤ : Opens E)) = {(y : E)} :=
      Set.Subset.antisymm
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact congrArg Subtype.val (Set.mem_singleton_iff.1 (interior_subset hz)))
        (by rintro _ rfl; exact ⟨y, hy, rfl⟩)
    convert h1 using 1
    exact h2.symm
  have := Module.punctured_nhds_neBot ℝ E (y : E)
  exact not_isOpen_singleton (y : E) hopen

/-- A finite union of closed sets with empty interior has empty interior. -/
theorem interior_iUnion_eq_empty {α ι : Type*} [TopologicalSpace α] [Finite ι] (F : ι → Set α)
    (hF : ∀ i, IsClosed (F i)) (h : ∀ i, interior (F i) = ∅) : interior (⋃ i, F i) = ∅ := by
  have key : ∀ t : Finset ι, interior (⋃ i ∈ t, F i) = ∅ := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih =>
      rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty (hF i) ih, h i]
  have := Fintype.ofFinite ι
  simpa using key Finset.univ

/-- The embedding of a transition is an open map, by invariance of domain. -/
theorem isOpenMap_lift (s : c.Transition d) : IsOpenMap s.lift :=
  Brouwer.isOpenMap_of_charted (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) rfl
    (continuous_lift s) (injective_lift s)

/-- A transition into an effective chart is full: an element of the target group that carries a
point of the image into the image agrees, near that point, with elements coming from the source
group. -/
theorem isFull_of_isEffective (s : c.Transition d) (hd : IsEffective d) : IsFull s := by
  have hs := isOpenMap_lift s
  intro γ x y hxy
  by_contra hγ
  have hW : IsOpen {a : c.cover | γ • s.lift a ∈ Set.range s.lift} :=
    hs.isOpen_range.preimage ((continuous_smul d γ).comp (continuous_lift s))
  have hsub : s.lift '' {a : c.cover | γ • s.lift a ∈ Set.range s.lift} ⊆
      ⋃ g : c.Γ, {z : d.cover | ((s.f g)⁻¹ * γ) • z = z} := by
    rintro _ ⟨a, ⟨b, hb⟩, rfl⟩
    have hproj : c.proj a = c.proj b := by
      rw [← s.proj_lift a, ← s.proj_lift b, hb, proj_smul]
    obtain ⟨g, rfl⟩ := (proj_eq_proj_iff c a b).1 hproj
    refine Set.mem_iUnion.2 ⟨g, ?_⟩
    change ((s.f g)⁻¹ * γ) • s.lift a = s.lift a
    rw [mul_smul, ← hb, s.map_smul, inv_smul_smul]
  have hint : interior (⋃ g : c.Γ, {z : d.cover | ((s.f g)⁻¹ * γ) • z = z}) = ∅ :=
    interior_iUnion_eq_empty _ (fun g => isClosed_fixedPoints d _) fun g =>
      hd _ fun h => hγ ⟨g, by rw [← mul_one (s.f g), ← h, mul_inv_cancel_left]⟩
  have hmem : s.lift x ∈ interior (⋃ g : c.Γ, {z : d.cover | ((s.f g)⁻¹ * γ) • z = z}) :=
    interior_maximal hsub (hs _ hW) ⟨x, ⟨y, hxy.symm⟩, rfl⟩
  rw [hint] at hmem
  exact hmem

/-- Isotropy groups and full transitions: in a set of charts that is closed under intersection and
has a full transition over every inclusion of domains, two points over one point of the space have
isomorphic stabilizers. -/
theorem isotropy_of_isFull (S : Set (Chart n X))
    (hS : ∀ c ∈ S, ∀ d ∈ S, ∃ e ∈ S, e.domain = c.domain ⊓ d.domain)
    (hf : ∀ c ∈ S, ∀ d ∈ S, c.domain ≤ d.domain → ∃ s : c.Transition d, IsFull s)
    (hc : c ∈ S) (hd : d ∈ S) (y : c.cover) (z : d.cover) (h : c.proj y = d.proj z) :
    Nonempty (stabilizer c.Γ y ≃* stabilizer d.Γ z) := by
  obtain ⟨e, he, hdom⟩ := hS c hc d hd
  obtain ⟨s, hs⟩ := hf e he c hc (hdom ▸ inf_le_left)
  obtain ⟨t, ht⟩ := hf e he d hd (hdom ▸ inf_le_right)
  have hxe : c.proj y ∈ e.domain := hdom ▸ ⟨proj_mem_domain c y, h ▸ proj_mem_domain d z⟩
  obtain ⟨w, hw⟩ : ∃ w : e.cover, e.proj w = c.proj y := (Set.ext_iff.1 (range_proj e) _).2 hxe
  obtain ⟨e₁⟩ := nonempty_mulEquiv_of_isFull s hs w
  obtain ⟨e₂⟩ := nonempty_mulEquiv_of_isFull t ht w
  obtain ⟨e₃⟩ := nonempty_mulEquiv_stabilizer c _ _ ((s.proj_lift w).trans hw)
  obtain ⟨e₄⟩ := nonempty_mulEquiv_stabilizer d _ _ ((t.proj_lift w).trans (hw.trans h))
  exact ⟨e₃.symm.trans (e₁.symm.trans (e₂.trans e₄))⟩

/-- **Effective charts, as in the source**: in a set of effective charts that is closed under
intersection and has a transition over every inclusion of domains, two points over one point of the
space have isomorphic stabilizers.  So for effective charts the condition on the isotropy groups of
an atlas follows from the others. -/
theorem isotropy_of_isEffective (S : Set (Chart n X))
    (hS : ∀ c ∈ S, ∀ d ∈ S, ∃ e ∈ S, e.domain = c.domain ⊓ d.domain)
    (ht : ∀ c ∈ S, ∀ d ∈ S, c.domain ≤ d.domain → Nonempty (c.Transition d))
    (he : ∀ c ∈ S, IsEffective c) (hc : c ∈ S) (hd : d ∈ S) (y : c.cover) (z : d.cover)
    (h : c.proj y = d.proj z) : Nonempty (stabilizer c.Γ y ≃* stabilizer d.Γ z) :=
  isotropy_of_isFull S hS (fun c hc d hd hcd => let ⟨s⟩ := ht c hc d hd hcd
    ⟨s, isFull_of_isEffective s (he d hd)⟩) hc hd y z h

/-! ### Atlases -/

/-- The compatibility over triples, for one choice of representatives, gives it for all. -/
theorem exists_of_rel {s s' : c.Transition d} {t t' : d.Transition e} {r r' : c.Transition e}
    (hs : Chart.Transition.Rel s s') (ht : Chart.Transition.Rel t t')
    (hr : Chart.Transition.Rel r r') (h : Chart.Transition.Rel r (Transition.comp s t)) :
    ∃ γ : e.Γ, (∀ x, t'.lift (s'.lift x) = γ • r'.lift x) ∧
      ∀ g, t'.f (s'.f g) = γ * r'.f g * γ⁻¹ :=
  (hr.symm.trans h).trans (rel_comp hs ht)

/-- Transport of a transition along equalities of charts. -/
def Transition.cast {c c' d d' : Chart n X} (hc : c = c') (hd : d = d') (s : c.Transition d) :
    c'.Transition d' :=
  hc ▸ hd ▸ s

section ofFamily

variable {ι : Type*} (chart : ι → Chart n X) (hinj : Function.Injective chart)
  (rep : ∀ i j, (chart i).domain ≤ (chart j).domain → (chart i).Transition (chart j))

include hinj in
theorem cast_rep_eq (i i' j j' : ι) (hi : chart i' = chart i) (hj : chart j' = chart j)
    (h' : (chart i').domain ≤ (chart j').domain) (h : (chart i).domain ≤ (chart j).domain) :
    (⟦Transition.cast hi hj (rep i' j' h')⟧ : Quotient (Chart.Transition.setoid _ _)) =
      ⟦rep i j h⟧ := by
  obtain rfl := hinj hi
  obtain rfl := hinj hj
  rfl

/-- An atlas from a family of distinct charts indexed by a type, with one full transition chosen
for each inclusion of domains, the choices being compatible over triples up to the action of the
groups. -/
def Atlas.ofFamily (hcover : ∀ x, ∃ i, x ∈ (chart i).domain)
    (hinter : ∀ i j, ∃ k, (chart k).domain = (chart i).domain ⊓ (chart j).domain)
    (hrep : ∀ i j k (hij : (chart i).domain ≤ (chart j).domain)
      (hjk : (chart j).domain ≤ (chart k).domain),
      Chart.Transition.Rel (rep i k (hij.trans hjk)) (Transition.comp (rep i j hij) (rep j k hjk)))
    (hfull : ∀ i j (hij : (chart i).domain ≤ (chart j).domain), IsFull (rep i j hij)) :
    Atlas n X where
  charts := Set.range chart
  exists_mem_domain x := let ⟨i, hi⟩ := hcover x; ⟨chart i, ⟨i, rfl⟩, hi⟩
  exists_domain_eq_inf := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := hinter i j
    exact ⟨_, ⟨k, rfl⟩, hk⟩
  transition c hc d hd h :=
    ⟦Transition.cast hc.choose_spec hd.choose_spec
      (rep hc.choose hd.choose (by rw [hc.choose_spec, hd.choose_spec]; exact h))⟧
  cocycle := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk s t r hs ht hr
    rw [cast_rep_eq chart hinj rep i _ j _ _ _ _ hij] at hs
    rw [cast_rep_eq chart hinj rep j _ k _ _ _ _ hjk] at ht
    rw [cast_rep_eq chart hinj rep i _ k _ _ _ _ (hij.trans hjk)] at hr
    exact exists_of_rel (Quotient.exact hs).symm (Quotient.exact ht).symm
      (Quotient.exact hr).symm (hrep i j k hij hjk)
  isotropy _ hc _ hd := isotropy_of_isFull (Set.range chart)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hinter i j
      exact ⟨_, ⟨k, rfl⟩, hk⟩)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact ⟨rep i j hij, hfull i j hij⟩) hc hd

variable (hcover : ∀ x, ∃ i, x ∈ (chart i).domain)
  (hinter : ∀ i j, ∃ k, (chart k).domain = (chart i).domain ⊓ (chart j).domain)
  (hrep : ∀ i j k (hij : (chart i).domain ≤ (chart j).domain)
    (hjk : (chart j).domain ≤ (chart k).domain),
    Chart.Transition.Rel (rep i k (hij.trans hjk)) (Transition.comp (rep i j hij) (rep j k hjk)))
  (hfull : ∀ i j (hij : (chart i).domain ≤ (chart j).domain), IsFull (rep i j hij))

/-- The charts of the atlas of a family are the members of the family. -/
theorem atlas_charts_ofFamily :
    (Atlas.ofFamily chart hinj rep hcover hinter hrep hfull).charts = Set.range chart :=
  rfl

/-- The class of transitions of the atlas of a family is the class of the chosen transition. -/
theorem atlas_transition_ofFamily (i j : ι) (h : (chart i).domain ≤ (chart j).domain) :
    (Atlas.ofFamily chart hinj rep hcover hinter hrep hfull).transition (chart i) ⟨i, rfl⟩
      (chart j) ⟨j, rfl⟩ h = ⟦rep i j h⟧ :=
  cast_rep_eq chart hinj rep i _ j _ _ _ _ h

end ofFamily

/-- The atlas with a single chart, whose domain is the whole space. -/
def Atlas.single (c : Chart n X) (hc : c.domain = ⊤) : Atlas n X :=
  Atlas.ofFamily (fun _ : Unit => c) (fun _ _ _ => rfl) (fun _ _ _ => Transition.refl c)
    (fun x => ⟨(), hc ▸ trivial⟩) (fun _ _ => ⟨(), (inf_idem _).symm⟩)
    (fun _ _ _ _ _ => ⟨1, fun _ => (one_smul _ _).symm, fun _ => by simp [Transition.comp, Transition.refl]⟩)
    fun _ _ _ => isFull_of_card_le _ le_rfl

theorem atlas_charts_single (c : Chart n X) (hc : c.domain = ⊤) :
    (Atlas.single c hc).charts = {c} :=
  Set.range_const

/-- Every transition class of an atlas has a representative. -/
theorem atlas_exists_transition (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (h : c.domain ≤ d.domain) : ∃ s : c.Transition d, ⟦s⟧ = A.transition c hc d hd h :=
  Quotient.exists_rep _

/-- In an atlas the classes of transitions compose: the class attached to `U_c ⊆ U_e` is the
composite of the classes attached to `U_c ⊆ U_d` and `U_d ⊆ U_e`. -/
theorem atlas_classComp_transition (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (he : e ∈ A.charts) (hcd : c.domain ≤ d.domain) (hde : d.domain ≤ e.domain) :
    classComp (A.transition c hc d hd hcd) (A.transition d hd e he hde) =
      A.transition c hc e he (hcd.trans hde) := by
  obtain ⟨s, hs⟩ := atlas_exists_transition A hc hd hcd
  obtain ⟨t, ht⟩ := atlas_exists_transition A hd he hde
  obtain ⟨r, hr⟩ := atlas_exists_transition A hc he (hcd.trans hde)
  rw [← hs, ← ht, ← hr]
  exact Quotient.sound (Chart.Transition.Rel.symm (A.cocycle c hc d hd e he hcd hde s t r hs ht hr))

/-- In an atlas the class of transitions from a chart to itself is the class of the identity. -/
theorem atlas_transition_self (A : Atlas n X) (hc : c ∈ A.charts) :
    A.transition c hc c hc le_rfl = ⟦Transition.refl c⟧ := by
  obtain ⟨s, hs⟩ := atlas_exists_transition A hc hc le_rfl
  rw [← hs]
  exact Quotient.sound (Chart.Transition.Rel.symm (rel_refl_of_rel_comp_self s
    (A.cocycle c hc c hc c hc le_rfl le_rfl s s s hs hs hs)))

/-- The homomorphisms of the transitions of an atlas compose up to conjugation. -/
theorem atlas_exists_conj (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (he : e ∈ A.charts) (hcd : c.domain ≤ d.domain) (hde : d.domain ≤ e.domain)
    (s : c.Transition d) (t : d.Transition e) (r : c.Transition e)
    (hs : ⟦s⟧ = A.transition c hc d hd hcd) (ht : ⟦t⟧ = A.transition d hd e he hde)
    (hr : ⟦r⟧ = A.transition c hc e he (hcd.trans hde)) :
    ∃ γ : e.Γ, ∀ g, t.f (s.f g) = γ * r.f g * γ⁻¹ :=
  let ⟨γ, _, h⟩ := A.cocycle c hc d hd e he hcd hde s t r hs ht hr
  ⟨γ, h⟩

/-- Two charts of an atlas with the same domain have groups of the same order. -/
theorem atlas_card_eq_of_domain_eq (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (h : c.domain = d.domain) : Nat.card c.Γ = Nat.card d.Γ := by
  obtain ⟨s, -⟩ := atlas_exists_transition A hc hd h.le
  obtain ⟨t, -⟩ := atlas_exists_transition A hd hc h.ge
  exact le_antisymm (card_le s) (card_le t)

/-- The domains of the charts of an atlas cover the space. -/
theorem atlas_iUnion_domain (A : Atlas n X) : ⋃ c ∈ A.charts, (c.domain : Set X) = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
    exact Set.mem_biUnion hc hx

/-- The domains of the charts of an atlas are closed under intersection. -/
theorem atlas_infClosed_domain (A : Atlas n X) : InfClosed (Chart.domain '' A.charts) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
  obtain ⟨e, he, h⟩ := A.exists_domain_eq_inf c hc d hd
  exact ⟨e, he, h⟩

/-- About a point of the overlap of two charts of an atlas there is a chart of the atlas with
transitions to both. -/
theorem atlas_exists_transition_both (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (x : X) (hx : x ∈ c.domain) (hx' : x ∈ d.domain) :
    ∃ e ∈ A.charts, x ∈ e.domain ∧ Nonempty (e.Transition c) ∧ Nonempty (e.Transition d) := by
  obtain ⟨e, he, h⟩ := A.exists_domain_eq_inf c hc d hd
  obtain ⟨s, -⟩ := atlas_exists_transition A he hc (h ▸ inf_le_left)
  obtain ⟨t, -⟩ := atlas_exists_transition A he hd (h ▸ inf_le_right)
  exact ⟨e, he, h ▸ ⟨hx, hx'⟩, ⟨s⟩, ⟨t⟩⟩

/-- **The transitions of an atlas are full**: an element of the target group that carries a point
of the image of the embedding into the image comes from the source group. -/
theorem isFull_of_mem_charts (A : Atlas n X) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    (s : c.Transition d) : IsFull s := by
  intro γ x y hxy
  obtain ⟨g, rfl⟩ := (proj_eq_proj_iff c x y).1 (by
    rw [← s.proj_lift x, ← s.proj_lift y, ← hxy, proj_smul])
  obtain ⟨e⟩ := A.isotropy c hc d hd x (s.lift x) (s.proj_lift x).symm
  have hle := map_stabilizer_le s x
  have heq : (stabilizer c.Γ x).map s.f = stabilizer d.Γ (s.lift x) :=
    Subgroup.eq_of_le_of_card_ge hle (by
      rw [Subgroup.card_map_of_injective s.injective_f, Nat.card_congr e.toEquiv])
  have hγ : (s.f g)⁻¹ * γ ∈ stabilizer d.Γ (s.lift x) := by
    rw [mem_stabilizer_iff, mul_smul, hxy, s.map_smul, inv_smul_smul]
  rw [← heq] at hγ
  obtain ⟨h, -, hh⟩ := hγ
  exact ⟨g * h, by rw [map_mul, hh, mul_inv_cancel_left]⟩

/-! ### The underlying space -/

/-- Inside every neighbourhood of a point of the domain of a chart there is a connected open
neighbourhood of the point: the image of a connected open subset of `Ũ`. -/
theorem exists_isOpen_isConnected_proj (c : Chart n X) (y : c.cover) (W : Set X)
    (hW : W ∈ nhds (c.proj y)) : ∃ V : Set X, V ⊆ W ∧ IsOpen V ∧ c.proj y ∈ V ∧ IsConnected V := by
  have hl : LocallyConnectedSpace c.cover :=
    c.cover.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  obtain ⟨V, hVW, hVo, hyV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 hl y _
    ((continuous_proj c).continuousAt hW)
  exact ⟨c.proj '' V, Set.image_subset_iff.2 hVW, isOpenMap_proj c _ hVo, ⟨y, hyV, rfl⟩,
    hVc.image _ (continuous_proj c).continuousOn⟩

/-- The underlying space of an orbifold is locally connected: every point lies in the domain of
a chart, which is the image of an open subset of `ℝⁿ` under a continuous open map. -/
theorem locallyConnectedSpace_of_atlas (A : Atlas n X) : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x W hW => ?_
  obtain ⟨c, -, hx⟩ := A.exists_mem_domain x
  obtain ⟨y, rfl⟩ : ∃ y, c.proj y = x := (Set.ext_iff.1 (range_proj c) x).2 hx
  exact exists_isOpen_isConnected_proj c y W hW

/-- Not an orbifold: the space of the rational numbers has no atlas, of any dimension.  It is
totally disconnected, so that a locally connected structure would make its points open. -/
theorem isEmpty_atlas_rat (n : ℕ) : IsEmpty (Atlas n ℚ) := by
  refine ⟨fun A => ?_⟩
  have := locallyConnectedSpace_of_atlas A
  have h0 : IsOpen ({0} : Set ℚ) := by
    have h := isOpen_connectedComponent (x := (0 : ℚ))
    rwa [connectedComponent_eq_singleton] at h
  have h1 : (nhdsWithin (0 : ℚ) {0}ᶜ).NeBot := inferInstance
  exact h1.ne ((isOpen_singleton_iff_punctured_nhds (0 : ℚ)).1 h0)

/-! ### Merging -/

theorem isSubatlas_refl (A : Atlas n X) : A.IsSubatlas A :=
  ⟨subset_rfl, fun _ _ _ _ _ => rfl⟩

theorem isSubatlas_trans {A B C : Atlas n X} (h : A.IsSubatlas B) (h' : B.IsSubatlas C) :
    A.IsSubatlas C := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  exact ⟨h₁.trans h₃, fun c hc d hd hcd => (h₄ c (h₁ hc) d (h₁ hd) hcd).trans (h₂ c hc d hd hcd)⟩

/-- An atlas that is part of another can be merged with it. -/
theorem mergeable_of_isSubatlas {A B : Atlas n X} (h : A.IsSubatlas B) : A.Mergeable B :=
  ⟨B, h, isSubatlas_refl B⟩

theorem mergeable_refl (A : Atlas n X) : A.Mergeable A :=
  mergeable_of_isSubatlas (isSubatlas_refl A)

theorem mergeable_symm {A B : Atlas n X} (h : A.Mergeable B) : B.Mergeable A :=
  let ⟨C, h₁, h₂⟩ := h
  ⟨C, h₂, h₁⟩

/-- Charts with the same domain in two atlases that can be merged have groups of the same
order. -/
theorem mergeable_card_eq {A B : Atlas n X} (h : A.Mergeable B) (hc : c ∈ A.charts)
    (hd : d ∈ B.charts) (hcd : c.domain = d.domain) : Nat.card c.Γ = Nat.card d.Γ := by
  obtain ⟨C, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h
  exact atlas_card_eq_of_domain_eq C (h₁ hc) (h₂ hd) hcd

/-- Two atlases with the same charts and the same classes of transitions are equal. -/
theorem atlas_ext {A B : Atlas n X} (h : A.charts = B.charts)
    (h' : ∀ (c : Chart n X) (hc : c ∈ A.charts) (d : Chart n X) (hd : d ∈ A.charts)
      (hcd : c.domain ≤ d.domain),
      B.transition c (h ▸ hc) d (h ▸ hd) hcd = A.transition c hc d hd hcd) : A = B := by
  obtain ⟨S, _, _, τ, _⟩ := A
  obtain ⟨S', _, _, τ', _⟩ := B
  obtain rfl : S = S' := h
  obtain rfl : τ = τ' := by
    funext c hc d hd hcd
    exact (h' c hc d hd hcd).symm
  rfl

/-- Two atlases that are part of each other are equal. -/
theorem isSubatlas_antisymm {A B : Atlas n X} (h : A.IsSubatlas B) (h' : B.IsSubatlas A) :
    A = B := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, -⟩ := h'
  exact atlas_ext (h₁.antisymm h₃) fun c hc d hd hcd => h₂ c hc d hd hcd

section

variable [T2Space X]

/-- Atlases that can be merged give the same orbifold. -/
theorem mk_eq_mk {A B : Atlas n X} (h : A.Mergeable B) :
    TopologicalOrbifold.mk A = TopologicalOrbifold.mk B :=
  Quot.sound h

/-- Two atlases give the same orbifold exactly when they are linked by a chain of mergings. -/
theorem mk_eq_mk_iff {A B : Atlas n X} :
    TopologicalOrbifold.mk A = TopologicalOrbifold.mk B ↔ Relation.EqvGen Atlas.Mergeable A B :=
  Quot.eq

/-- **An orbifold determines its isotropy groups**: when two atlases give the same orbifold, two
points of their charts over one point of the space have isomorphic stabilizers. -/
theorem isotropy_of_mk_eq_mk {A B : Atlas n X}
    (h : TopologicalOrbifold.mk A = TopologicalOrbifold.mk B) (hc : c ∈ A.charts)
    (hd : d ∈ B.charts) (y : c.cover) (z : d.cover) (hyz : c.proj y = d.proj z) :
    Nonempty (stabilizer c.Γ y ≃* stabilizer d.Γ z) := by
  have key : ∀ A B : Atlas n X, Relation.EqvGen Atlas.Mergeable A B → ∀ c ∈ A.charts,
      ∀ d ∈ B.charts, ∀ (y : c.cover) (z : d.cover), c.proj y = d.proj z →
      Nonempty (stabilizer c.Γ y ≃* stabilizer d.Γ z) := by
    intro A B hAB
    induction hAB with
    | rel A B h =>
      obtain ⟨C, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h
      exact fun c hc d hd => C.isotropy c (h₁ hc) d (h₂ hd)
    | refl A => exact A.isotropy
    | symm A B _ ih =>
      intro c hc d hd y z h
      obtain ⟨e⟩ := ih d hd c hc z y h.symm
      exact ⟨e.symm⟩
    | trans A B C _ _ ih₁ ih₂ =>
      intro c hc d hd y z h
      obtain ⟨b, hb, hx⟩ := B.exists_mem_domain (c.proj y)
      obtain ⟨w, hw⟩ : ∃ w, b.proj w = c.proj y := (Set.ext_iff.1 (range_proj b) _).2 hx
      obtain ⟨e₁⟩ := ih₁ c hc b hb y w hw.symm
      obtain ⟨e₂⟩ := ih₂ b hb d hd w z (hw.trans h)
      exact ⟨e₁.trans e₂⟩
  exact key A B (mk_eq_mk_iff.1 h) c hc d hd y z hyz

/-- Every orbifold is given by an atlas. -/
theorem mk_surjective :
    Function.Surjective (TopologicalOrbifold.mk : Atlas n X → TopologicalOrbifold n X) :=
  Quot.mk_surjective

end

/-! ### Charts on a point -/

/-- The trivial action of a group. -/
@[reducible] def trivialAction (Γ α : Type*) [Group Γ] : MulAction Γ α where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The chart of a one-point open set `U` modelled on the point `ℝ⁰` with a finite group `Γ`,
which acts trivially. -/
def Chart.point (U : Opens X) [Unique U] (Γ : Type) [Group Γ] [Finite Γ] : Chart 0 X :=
  letI : MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) := trivialAction _ _
  { domain := U
    Γ := Γ
    cover := ⊤
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := fun _ => ⟦⟨0, trivial⟩⟧
        invFun := fun _ => default
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ x => exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const } }

/-- Not effective: a chart of a one-point open set with a group that is not trivial, which fixes
the whole of `ℝ⁰`. -/
theorem not_isEffective_point (U : Opens X) [Unique U] (Γ : Type) [Group Γ] [Finite Γ]
    [Nontrivial Γ] : ¬ IsEffective (Chart.point U Γ) := by
  intro h
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  have h1 : {x : (Chart.point U Γ).cover | (show (Chart.point U Γ).Γ from γ) • x = x} =
      Set.univ := Set.eq_univ_of_forall fun x => rfl
  have h2 := h γ hγ
  rw [h1, interior_univ] at h2
  exact (Set.univ_eq_empty_iff.1 h2).false ⟨0, trivial⟩

/-- A chart of dimension zero has a domain with at most one point. -/
theorem subsingleton_domain_of_dim_zero (c : Chart 0 X) : Subsingleton c.domain := by
  have h : Subsingleton c.cover := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have h' : Subsingleton (orbitRel.Quotient c.Γ c.cover) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => congrArg _ (Subsingleton.elim x y)⟩
  exact c.φ.injective.subsingleton

/-- Not a chart: the discrete space of two points is not the domain of a chart of dimension
zero. -/
theorem not_exists_chart_domain_eq_top_bool : ¬ ∃ c : Chart 0 Bool, c.domain = ⊤ := by
  rintro ⟨c, hc⟩
  have h := subsingleton_domain_of_dim_zero c
  have h' : (⟨true, hc ▸ trivial⟩ : c.domain) = ⟨false, hc ▸ trivial⟩ := Subsingleton.elim _ _
  exact Bool.noConfusion (congrArg Subtype.val h')

/-- The transition of the chart of a one-point open set with a commutative group to itself
given by the inversion of the group. -/
def Transition.pointInv (U : Opens X) [Unique U] (Γ : Type) [CommGroup Γ] [Finite Γ] :
    (Chart.point U Γ).Transition (Chart.point U Γ) where
  f := (invMonoidHom : Γ →* Γ)
  injective_f := fun _ _ h => inv_injective (G := Γ) h
  lift := id
  isEmbedding_lift := Topology.IsEmbedding.id
  map_smul _ _ := rfl
  proj_lift _ := rfl

/-- Not identified: at a point with the cyclic group of order three, the identity and the
inversion of the group are different classes of transitions. -/
theorem not_rel_refl_pointInv (U : Opens X) [Unique U] :
    ¬ Chart.Transition.Rel (Transition.refl (Chart.point U (Multiplicative (ZMod 3))))
      (Transition.pointInv U (Multiplicative (ZMod 3))) := by
  rintro ⟨γ, -, h⟩
  have h1 : ∀ γ' : Multiplicative (ZMod 3), (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ =
      γ' * Multiplicative.ofAdd (1 : ZMod 3) * γ'⁻¹ → False := by
    intro γ' h1
    rw [mul_comm γ', mul_inv_cancel_right] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  exact h1 γ (h (Multiplicative.ofAdd (1 : ZMod 3)))

/-- A point with the cyclic group of order three has exactly two classes of transitions to
itself, those of the identity and of the inversion: the two automorphisms of the group, which
is commutative. -/
theorem card_transition_point_zmod_three (U : Opens X) [Unique U] :
    Nat.card (Quotient (Chart.Transition.setoid (Chart.point U (Multiplicative (ZMod 3)))
      (Chart.point U (Multiplicative (ZMod 3))))) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨⟦Transition.refl _⟧, ⟦Transition.pointInv U _⟧,
    fun h => not_rel_refl_pointInv U (Quotient.exact h), ?_⟩
  refine Set.eq_univ_of_forall fun q => ?_
  induction q using Quotient.ind with
  | _ s =>
    have hl : ∀ (t : (Chart.point U (Multiplicative (ZMod 3))).Transition
        (Chart.point U (Multiplicative (ZMod 3)))) x, s.lift x = t.lift x :=
      fun t x => Subtype.ext (Subsingleton.elim _ _)
    have key : ∀ f : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3), Function.Injective f →
        (∀ g, f g = g) ∨ ∀ g, f g = g⁻¹ := by
      intro f hf
      have h0 : f (Multiplicative.ofAdd 1) ≠ 1 := fun h =>
        absurd (congrArg Multiplicative.toAdd (hf (h.trans (map_one f).symm))) (by decide)
      have hpow : ∀ g : Multiplicative (ZMod 3), g = 1 ∨ g = Multiplicative.ofAdd 1 ∨
          g = (Multiplicative.ofAdd 1) ^ 2 := by decide
      have h2 : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = (Multiplicative.ofAdd 1)⁻¹ := by decide
      rcases hpow (f (Multiplicative.ofAdd 1)) with h | h | h
      · exact absurd h h0
      · left
        intro g
        rcases hpow g with rfl | rfl | rfl
        · exact map_one f
        · exact h
        · rw [map_pow, h]
      · right
        intro g
        rcases hpow g with rfl | rfl | rfl
        · rw [map_one, inv_one]
        · rw [h, h2]
        · rw [map_pow, h]; decide
    rcases key s.f s.injective_f with h | h
    · left
      exact congrArg _ (transition_ext h (hl _))
    · right
      exact Set.mem_singleton_iff.2 (congrArg _ (transition_ext h (hl _)))

/-! ### The mirror: the half-line as the quotient of the line by a reflection -/

/-- The line `ℝ¹`. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The point of `ℝ¹` with coordinate `t`. -/
abbrev pt (t : ℝ) : Line := EuclideanSpace.single 0 t

theorem continuous_pt : Continuous pt :=
  (Isometry.of_dist_eq fun a b => PiLp.dist_single_same 2 (fun _ : Fin 1 => ℝ) 0 a b).continuous

theorem pt_apply (t : ℝ) : pt t 0 = t := by simp

theorem pt_coord (x : Line) : pt (x 0) = x := by
  ext i; fin_cases i; simp

/-- The action of a group on the whole of `ℝⁿ`, as an action on the full open subset. -/
@[reducible] def topAction (Γ : Type) [Group Γ] (n : ℕ) [MulAction Γ (EuclideanSpace ℝ (Fin n))] :
    MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n))) where
  smul γ x := ⟨γ • (x : EuclideanSpace ℝ (Fin n)), trivial⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

/-- The half-line `[0, ∞)`. -/
abbrev HalfLine : Type := Set.Ici (0 : ℝ)

theorem neg_one_smul_E1 (x : Line) : (-1 : ℤˣ) • x = -x := by
  rw [Units.smul_def]; simp

theorem abs_smul_coord (u : ℤˣ) (x : Line) : |(u • x) 0| = |x 0| := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul_E1, PiLp.neg_apply, abs_neg]

/-- The mirror chart of the half-line: `Ũ = ℝ`, `Γ = {±1}` acting by `x ↦ ±x`, and the
homeomorphism of `[0, ∞)` with `ℝ/{±1}` inverse to the map induced by the absolute value. -/
def mirror : Chart 1 HalfLine :=
  letI : MulAction ℤˣ (⊤ : Opens Line) := topAction ℤˣ 1
  { domain := ⊤
    Γ := ℤˣ
    cover := ⊤
    continuousConstSMul :=
      ⟨fun u => Continuous.subtype_mk ((continuous_const_smul u).comp continuous_subtype_val) _⟩
    φ :=
      { toFun := fun p => ⟦⟨pt p.1.1, trivial⟩⟧
        invFun := Quotient.lift (fun x => ⟨⟨|x.1 0|, Set.mem_Ici.2 (abs_nonneg _)⟩, trivial⟩) (by
          rintro a b ⟨u, rfl⟩
          exact Subtype.ext (Subtype.ext (abs_smul_coord u b.1)))
        left_inv := fun p => Subtype.ext (Subtype.ext (by
          change |pt p.1.1 0| = p.1.1
          rw [pt_apply, abs_of_nonneg p.1.2]))
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ x =>
            apply Quotient.sound
            rcases le_total 0 (x.1 0) with h | h
            · exact ⟨1, Subtype.ext (by
                change (1 : ℤˣ) • x.1 = pt |x.1 0|
                rw [one_smul, abs_of_nonneg h, pt_coord])⟩
            · exact ⟨-1, Subtype.ext (by
                change (-1 : ℤˣ) • x.1 = pt |x.1 0|
                rw [neg_one_smul_E1, abs_of_nonpos h, ← pt_coord (-x.1), PiLp.neg_apply])⟩
        continuous_toFun := continuous_quotient_mk'.comp (Continuous.subtype_mk
          (continuous_pt.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
        continuous_invFun := Continuous.quotient_lift (Continuous.subtype_mk
          (Continuous.subtype_mk (continuous_abs.comp ((by fun_prop : Continuous fun x : Line => x 0).comp
            continuous_subtype_val)) _) _) _ } }

/-- The projection of the mirror chart is the absolute value. -/
theorem mirror_proj (x : mirror.cover) : (mirror.proj x : ℝ) = |x.1 0| :=
  rfl

/-- The group of the mirror chart has two elements. -/
theorem card_mirror : Nat.card mirror.Γ = 2 := by
  change Nat.card ℤˣ = 2
  rw [Nat.card_eq_fintype_card]; rfl

/-- The reflection, the nontrivial element of the group of the mirror chart. -/
def mirrorNeg : mirror.Γ := (-1 : ℤˣ)

/-- The action of the mirror chart: `-1` acts by the reflection `x ↦ -x`. -/
theorem mirrorNeg_smul (x : mirror.cover) : ((mirrorNeg • x : mirror.cover) : Line) = -x.1 :=
  neg_one_smul_E1 x.1

/-- The isotropy group of the mirror chart at the origin is the whole group `{±1}`. -/
theorem stabilizer_mirror_zero : stabilizer mirror.Γ (⟨0, trivial⟩ : mirror.cover) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  exact Subtype.ext (smul_zero (show ℤˣ from u) : (show ℤˣ from u) • (0 : Line) = 0)

/-- The isotropy group of the mirror chart at a point other than the origin is trivial: the
singular locus is `{0}`. -/
theorem stabilizer_mirror_of_ne (x : mirror.cover) (hx : x.1 ≠ 0) :
    stabilizer mirror.Γ x = ⊥ := by
  refine eq_bot_iff.2 fun u hu => ?_
  rcases Int.units_eq_one_or (show ℤˣ from u) with h | h
  · exact Subgroup.mem_bot.2 h
  · exfalso
    have h1 : (mirrorNeg • x : mirror.cover) = x := by
      rw [show mirrorNeg = u from h.symm]; exact hu
    have h2 : -x.1 = x.1 := (mirrorNeg_smul x).symm.trans (congrArg Subtype.val h1)
    have h3 : x.1 0 = 0 := by
      have := congrArg (fun y : Line => y 0) h2
      simp only [PiLp.neg_apply] at this
      linarith
    exact hx (by rw [← pt_coord x.1, h3]; simp)

/-- The mirror chart is effective: the reflection fixes the origin only. -/
theorem isEffective_mirror : IsEffective mirror :=
  isEffective_of_stabilizer_eq_bot mirror {⟨0, trivial⟩} (interior_singleton_top _) fun x hx =>
    stabilizer_mirror_of_ne x fun h => hx (Subtype.ext h)

/-- The open half-line `(0, ∞)` of `ℝ¹`. -/
def posLine : Opens Line :=
  ⟨{x | 0 < x 0}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The open subset `(0, ∞)` of the half-line. -/
def posHalfLine : Opens HalfLine :=
  ⟨{p | 0 < (p : ℝ)}, isOpen_lt continuous_const continuous_subtype_val⟩

/-- The chart of the regular part `(0, ∞)` of the half-line: `Ũ = (0, ∞)` with the trivial
group. -/
def regular : Chart 1 HalfLine :=
  letI : MulAction Unit posLine := trivialAction _ _
  { domain := posHalfLine
    Γ := Unit
    cover := posLine
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := fun p => ⟦⟨pt p.1.1, by change 0 < pt p.1.1 0; rw [pt_apply]; exact p.2⟩⟧
        invFun := Quotient.lift
          (fun x => ⟨⟨x.1 0, Set.mem_Ici.2 (le_of_lt x.2)⟩, x.2⟩) (by
          rintro a b ⟨u, rfl⟩
          rfl)
        left_inv := fun p => Subtype.ext (Subtype.ext (pt_apply _))
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ x => exact congrArg _ (Subtype.ext (pt_coord x.1))
        continuous_toFun := continuous_quotient_mk'.comp (Continuous.subtype_mk
          (continuous_pt.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
        continuous_invFun := Continuous.quotient_lift (Continuous.subtype_mk
          (Continuous.subtype_mk ((by fun_prop : Continuous fun x : Line => x 0).comp
            continuous_subtype_val) _) _) _ } }

/-- The projection of the regular chart is the coordinate. -/
theorem regular_proj (x : regular.cover) : (regular.proj x : ℝ) = x.1 0 :=
  rfl

/-- The chart of the regular part of the half-line is effective. -/
theorem isEffective_regular : IsEffective regular :=
  haveI : Subsingleton regular.Γ := (inferInstance : Subsingleton Unit)
  isEffective_of_subsingleton regular

/-- The fold: the transition from the regular chart to the mirror chart, given by the inclusion
of `(0, ∞)` in `ℝ` and the homomorphism from the trivial group to `{±1}`. -/
def fold : regular.Transition mirror where
  f := 1
  injective_f := fun _ _ _ => rfl
  lift x := ⟨x.1, trivial⟩
  isEmbedding_lift := Topology.IsEmbedding.of_comp
    (Continuous.subtype_mk continuous_subtype_val _) continuous_subtype_val
    Topology.IsEmbedding.subtypeVal
  map_smul _ _ := (one_smul _ _).symm
  proj_lift x := Subtype.ext (abs_of_pos x.2)

/-- The fold is full: the reflection moves every point of `(0, ∞)` out of `(0, ∞)`. -/
theorem isFull_fold : IsFull fold :=
  isFull_of_isEffective fold isEffective_mirror

/-- The two charts of the half-line. -/
def mirrorCharts : Bool → Chart 1 HalfLine
  | true => mirror
  | false => regular

theorem mirror_ne_regular : mirror ≠ regular := by
  intro h
  have h0 : (⟨0, Set.mem_Ici.2 le_rfl⟩ : HalfLine) ∈ regular.domain := by
    rw [← h]; trivial
  exact lt_irrefl (0 : ℝ) h0

theorem not_mirror_domain_le_regular : ¬ mirror.domain ≤ regular.domain := fun h =>
  lt_irrefl (0 : ℝ) (h (show (⟨0, Set.mem_Ici.2 le_rfl⟩ : HalfLine) ∈ mirror.domain from trivial))

/-- The chosen transitions between the two charts of the half-line. -/
def mirrorRep : ∀ i j, (mirrorCharts i).domain ≤ (mirrorCharts j).domain →
    (mirrorCharts i).Transition (mirrorCharts j)
  | true, true, _ => Transition.refl mirror
  | false, false, _ => Transition.refl regular
  | false, true, _ => fold
  | true, false, h => (not_mirror_domain_le_regular h).elim

/-- Two transitions with the same homomorphism and embedding are identified. -/
theorem rel_of_eq {s t : c.Transition d} (hf : ∀ g, s.f g = t.f g)
    (hl : ∀ x, s.lift x = t.lift x) : Chart.Transition.Rel s t :=
  transition_ext hf hl ▸ Chart.Transition.Rel.refl s

/-- The atlas of the half-line with the mirror chart and the chart of the regular part. -/
def mirrorAtlas : Atlas 1 HalfLine :=
  Atlas.ofFamily mirrorCharts
    (by
      intro i j h
      cases i <;> cases j
      · rfl
      · exact (mirror_ne_regular h.symm).elim
      · exact (mirror_ne_regular h).elim
      · rfl)
    mirrorRep (fun x => ⟨true, trivial⟩)
    (by
      intro i j
      cases i <;> cases j
      · exact ⟨false, (inf_idem _).symm⟩
      · exact ⟨false, (inf_top_eq _).symm⟩
      · exact ⟨false, (top_inf_eq _).symm⟩
      · exact ⟨true, (inf_idem _).symm⟩)
    (by
      intro i j k hij hjk
      cases i <;> cases j <;> cases k <;>
        first
        | exact (not_mirror_domain_le_regular hij).elim
        | exact (not_mirror_domain_le_regular hjk).elim
        | exact rel_of_eq (fun _ => rfl) (fun _ => rfl))
    (by
      intro i j hij
      cases i <;> cases j
      · exact isFull_of_card_le _ le_rfl
      · exact isFull_fold
      · exact (not_mirror_domain_le_regular hij).elim
      · exact isFull_of_card_le _ le_rfl)

theorem mirror_mem_mirrorAtlas : mirror ∈ mirrorAtlas.charts :=
  ⟨true, rfl⟩

theorem regular_mem_mirrorAtlas : regular ∈ mirrorAtlas.charts :=
  ⟨false, rfl⟩

/-- In the atlas of the half-line the transition from the regular part to the mirror chart is
the class of the fold. -/
theorem transition_mirrorAtlas (h : regular.domain ≤ mirror.domain) :
    mirrorAtlas.transition regular regular_mem_mirrorAtlas mirror mirror_mem_mirrorAtlas h =
      ⟦fold⟧ :=
  atlas_transition_ofFamily mirrorCharts _ mirrorRep _ _ _ _ false true h

/-- The class of the fold has a second member, the fold followed by the reflection: the
embedding of a transition is fixed only up to the group of the target chart. -/
theorem translate_fold_lift (x : regular.cover) :
    (((Transition.translate mirrorNeg fold).lift x : mirror.cover) : Line) = -x.1 :=
  mirrorNeg_smul _

theorem translate_fold_ne : Transition.translate mirrorNeg fold ≠ fold := by
  intro h
  have hx : (0 : ℝ) < (pt 1) 0 := by rw [pt_apply]; exact one_pos
  have h1 := congrArg (fun s : regular.Transition mirror => ((s.lift ⟨pt 1, hx⟩ : mirror.cover) : Line) 0) h
  simp only [translate_fold_lift] at h1
  change -(pt 1 0) = pt 1 0 at h1
  rw [pt_apply] at h1
  norm_num at h1

theorem translate_fold_rel : Chart.Transition.Rel fold (Transition.translate mirrorNeg fold) :=
  (rel_iff_exists_translate _ _).2 ⟨_, rfl⟩

/-- There is no transition from the mirror chart to the chart of the regular part. -/
theorem isEmpty_transition_mirror_regular : IsEmpty (mirror.Transition regular) :=
  ⟨fun s => not_mirror_domain_le_regular (domain_le s)⟩

/-- A chart whose domain is the whole space forms an atlas that is part of every atlas
containing the chart. -/
theorem isSubatlas_single (A : Atlas n X) (hc : c ∈ A.charts) (h : c.domain = ⊤) :
    (Atlas.single c h).IsSubatlas A := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact hc
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hcd
    exact (atlas_transition_self A hc).trans (atlas_transition_self _ _).symm

/-- An atlas containing a chart whose domain is the whole space gives the same orbifold as the
chart alone. -/
theorem mk_single_eq [T2Space X] (A : Atlas n X) (hc : c ∈ A.charts) (h : c.domain = ⊤) :
    TopologicalOrbifold.mk (Atlas.single c h) = TopologicalOrbifold.mk A :=
  mk_eq_mk (mergeable_of_isSubatlas (isSubatlas_single A hc h))

/-- The mirror orbifold: the half-line `[0, ∞)` as the quotient of the line by the reflection. -/
def mirrorOrbifold : TopologicalOrbifold 1 HalfLine :=
  TopologicalOrbifold.mk (Atlas.single mirror rfl)

/-- The atlas with the chart of the regular part added gives the same orbifold. -/
theorem mk_mirrorAtlas : TopologicalOrbifold.mk mirrorAtlas = mirrorOrbifold :=
  (mk_single_eq mirrorAtlas mirror_mem_mirrorAtlas rfl).symm

/-! ### Orbifolds on a point -/

/-- The transition between two charts of a one-point open set given by an injective homomorphism
of their groups. -/
def Transition.point (U : Opens X) [Unique U] {Γ Γ' : Type} [Group Γ] [Finite Γ] [Group Γ']
    [Finite Γ'] (f : Γ →* Γ') (hf : Function.Injective f) :
    (Chart.point U Γ).Transition (Chart.point U Γ') where
  f := f
  injective_f := hf
  lift := id
  isEmbedding_lift := Topology.IsEmbedding.id
  map_smul _ _ := rfl
  proj_lift _ := rfl

/-- There is no transition to a chart with a smaller group. -/
theorem isEmpty_transition_point (U : Opens X) [Unique U] {Γ Γ' : Type} [Group Γ] [Finite Γ]
    [Group Γ'] [Finite Γ'] (h : Nat.card Γ' < Nat.card Γ) :
    IsEmpty ((Chart.point U Γ).Transition (Chart.point U Γ')) :=
  ⟨fun s => absurd (card_le s) (not_le.2 h)⟩

/-- The whole of a one-point space, as an open subset, has one point. -/
@[reducible] def uniqueTop [Unique X] : Unique (⊤ : Opens X) where
  default := ⟨default, trivial⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

attribute [local instance] uniqueTop

/-- The one-chart atlas of a one-point space with group `Γ`. -/
def Atlas.point (X : Type u) [TopologicalSpace X] [Unique X] (Γ : Type) [Group Γ] [Finite Γ] :
    Atlas 0 X :=
  Atlas.single (Chart.point ⊤ Γ) rfl

/-- The order of the group of a chart of the atlas about the point `x`. -/
def groupOrder (A : Atlas n X) (x : X) : ℕ :=
  Nat.card (A.exists_mem_domain x).choose.Γ

/-- In a one-point space, the order of the group at the point is the same for every chart of an
atlas. -/
theorem groupOrder_eq [Subsingleton X] (A : Atlas n X) (x : X) (hc : c ∈ A.charts)
    (hx : x ∈ c.domain) : groupOrder A x = Nat.card c.Γ := by
  obtain ⟨hd, hx'⟩ := (A.exists_mem_domain x).choose_spec
  refine atlas_card_eq_of_domain_eq A hd hc (Opens.ext (Set.ext fun y => ?_))
  rw [Subsingleton.elim y x]
  exact ⟨fun _ => hx, fun _ => hx'⟩

/-- In a one-point space, merging does not change the order of the group at the point. -/
theorem groupOrder_eq_of_mergeable [Subsingleton X] {A B : Atlas n X} (h : A.Mergeable B)
    (x : X) : groupOrder A x = groupOrder B x := by
  obtain ⟨C, ⟨h₁, -⟩, ⟨h₂, -⟩⟩ := h
  obtain ⟨hc, hx⟩ := (A.exists_mem_domain x).choose_spec
  obtain ⟨hd, hx'⟩ := (B.exists_mem_domain x).choose_spec
  exact (groupOrder_eq C x (h₁ hc) hx).symm.trans (groupOrder_eq C x (h₂ hd) hx')

theorem groupOrder_point (X : Type u) [TopologicalSpace X] [Unique X] (Γ : Type) [Group Γ]
    [Finite Γ] (x : X) : groupOrder (Atlas.point X Γ) x = Nat.card Γ :=
  groupOrder_eq _ x (c := Chart.point ⊤ Γ) ⟨(), rfl⟩ trivial

/-- Point orbifolds with groups of different orders are different: the quotient by merging does
not identify all atlases. -/
theorem card_eq_of_mk_point_eq (X : Type u) [TopologicalSpace X] [Unique X] [T2Space X]
    (Γ Γ' : Type) [Group Γ] [Finite Γ] [Group Γ'] [Finite Γ']
    (h : TopologicalOrbifold.mk (Atlas.point X Γ) = TopologicalOrbifold.mk (Atlas.point X Γ')) :
    Nat.card Γ = Nat.card Γ' := by
  have key : ∀ A B : Atlas 0 X, Relation.EqvGen Atlas.Mergeable A B →
      groupOrder A default = groupOrder B default := by
    intro A B hAB
    induction hAB with
    | rel _ _ h => exact groupOrder_eq_of_mergeable h _
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have := key _ _ (mk_eq_mk_iff.1 h)
  rwa [groupOrder_point, groupOrder_point] at this

/-- No atlas of a one-point space contains two charts about the point with groups of different
orders. -/
theorem card_eq_of_mem_charts [Subsingleton X] (A : Atlas n X) (x : X)
    (hc : c ∈ A.charts) (hd : d ∈ A.charts) (hx : x ∈ c.domain) (hx' : x ∈ d.domain) :
    Nat.card c.Γ = Nat.card d.Γ :=
  (groupOrder_eq A x hc hx).symm.trans (groupOrder_eq A x hd hx')

/-- Not an atlas: on a one-point space, no atlas has among its charts the charts of the point
with the groups `Unit` and `ℤˣ`, whose orders differ. -/
theorem not_exists_atlas_point_mem (X : Type u) [TopologicalSpace X] [Unique X] :
    ¬ ∃ A : Atlas 0 X, Chart.point ⊤ Unit ∈ A.charts ∧ Chart.point ⊤ ℤˣ ∈ A.charts := by
  rintro ⟨A, h₁, h₂⟩
  have h := card_eq_of_mem_charts A default h₁ h₂ trivial trivial
  have h3 : Nat.card (Chart.point (⊤ : Opens X) Unit).Γ = 1 :=
    (Nat.card_unique : Nat.card Unit = 1)
  have h4 : Nat.card (Chart.point (⊤ : Opens X) ℤˣ).Γ = 2 := by
    change Nat.card ℤˣ = 2
    rw [Nat.card_eq_fintype_card]
    rfl
  omega

/-! ### Manifolds -/

/-- In a chart with trivial group the projection is injective. -/
theorem injective_proj_of_subsingleton (c : Chart n X) [Subsingleton c.Γ] :
    Function.Injective c.proj := fun x y h => by
  obtain ⟨γ, rfl⟩ := (proj_eq_proj_iff c x y).1 h
  rw [Subsingleton.elim γ 1, one_smul]

/-- In a chart with trivial group the projection is a homeomorphism of `Ũ` onto the domain. -/
def projHomeomorph (c : Chart n X) [Subsingleton c.Γ] : c.cover ≃ₜ c.domain :=
  (Equiv.ofBijective (fun x : c.cover => c.φ.symm (Quotient.mk _ x))
    ⟨fun x y h => injective_proj_of_subsingleton c (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := (range_proj c).ge p.2
      exact ⟨x, Subtype.ext hx⟩⟩).toHomeomorphOfContinuousOpen
    (c.φ.symm.continuous.comp continuous_quotient_mk')
    (c.φ.symm.isOpenMap.comp (isOpenMap_quotient_mk'_mul (Γ := c.Γ) (T := c.cover)))

/-- The inverse of this homeomorphism is a section of the projection. -/
theorem proj_projHomeomorph_symm (c : Chart n X) [Subsingleton c.Γ] (p : c.domain) :
    c.proj ((projHomeomorph c).symm p) = p :=
  congrArg Subtype.val ((projHomeomorph c).apply_symm_apply p)

/-- Two transitions into a chart with trivial group are identified. -/
theorem rel_of_subsingleton [Subsingleton d.Γ] (s t : c.Transition d) :
    Chart.Transition.Rel s t :=
  ⟨1, fun x => by
    rw [one_smul]
    exact injective_proj_of_subsingleton d ((t.proj_lift x).trans (s.proj_lift x).symm),
    fun _ => Subsingleton.elim _ _⟩

/-- The transition between two charts with trivial groups over an inclusion of their domains. -/
def Transition.ofSubsingleton (c d : Chart n X) [Subsingleton c.Γ] [Subsingleton d.Γ]
    (h : c.domain ≤ d.domain) : c.Transition d where
  f := 1
  injective_f := Function.injective_of_subsingleton _
  lift x := (projHomeomorph d).symm ⟨c.proj x, h (proj_mem_domain c x)⟩
  isEmbedding_lift := (projHomeomorph d).symm.isEmbedding.comp
    (Topology.IsEmbedding.of_comp (Continuous.subtype_mk (continuous_proj c) _)
      continuous_subtype_val
      ((c.domain.isOpen.isOpenEmbedding_subtypeVal.isEmbedding).comp
        (projHomeomorph c).isEmbedding))
  map_smul γ x := by rw [Subsingleton.elim γ 1, one_smul, map_one, one_smul]
  proj_lift x := proj_projHomeomorph_symm d _

/-- The chart with trivial group of an open partial homeomorphism `e` from the space to `ℝⁿ`: its
domain is the source of `e`, the open subset `Ũ` of `ℝⁿ` is the target, and the projection is
the inverse of `e`. -/
def Chart.ofOpenPartialHomeomorph (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) :
    Chart n X :=
  letI : MulAction Unit (⟨e.target, e.open_target⟩ : Opens (EuclideanSpace ℝ (Fin n))) :=
    trivialAction _ _
  { domain := ⟨e.source, e.open_source⟩
    Γ := Unit
    cover := ⟨e.target, e.open_target⟩
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ := e.toHomeomorphSourceTarget.trans
      { toFun := fun x => ⟦x⟧
        invFun := Quotient.lift id (by
          rintro a b ⟨u, rfl⟩
          rfl)
        left_inv := fun _ => rfl
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ x => rfl
        continuous_toFun := continuous_quotient_mk'
        continuous_invFun := Continuous.quotient_lift continuous_id _ } }

/-- The projection of the chart of an open partial homeomorphism is its inverse. -/
theorem ofOpenPartialHomeomorph_proj (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (x : (Chart.ofOpenPartialHomeomorph e).cover) :
    (Chart.ofOpenPartialHomeomorph e).proj x = e.symm x.1 :=
  rfl

/-- A space in which every point lies in the source of an open partial homeomorphism to `ℝⁿ` is
an orbifold: the charts are those of all such homeomorphisms, each with the trivial group. -/
def Atlas.ofLocallyEuclidean
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    Atlas n X where
  charts := Set.range Chart.ofOpenPartialHomeomorph
  exists_mem_domain x := let ⟨e, he⟩ := h x; ⟨_, ⟨e, rfl⟩, he⟩
  exists_domain_eq_inf := by
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
    exact ⟨_, ⟨e.restrOpen e'.source e'.open_source, rfl⟩,
      Opens.ext (e.restrOpen_source e'.source e'.open_source)⟩
  transition c hc d hd hcd :=
    haveI : Subsingleton c.Γ := by
      obtain ⟨e, rfl⟩ := hc
      exact (inferInstance : Subsingleton Unit)
    haveI : Subsingleton d.Γ := by
      obtain ⟨e, rfl⟩ := hd
      exact (inferInstance : Subsingleton Unit)
    Quotient.mk _ (Transition.ofSubsingleton c d hcd)
  cocycle := by
    rintro c - d - _ ⟨e, rfl⟩ - - s t r - - -
    have : Subsingleton (Chart.ofOpenPartialHomeomorph e).Γ := (inferInstance : Subsingleton Unit)
    exact rel_of_subsingleton r (Transition.comp s t)
  isotropy := by
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩ x y -
    have : Subsingleton (Chart.ofOpenPartialHomeomorph e).Γ := (inferInstance : Subsingleton Unit)
    have : Subsingleton (Chart.ofOpenPartialHomeomorph e').Γ := (inferInstance : Subsingleton Unit)
    exact ⟨{
      toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => (one_mul 1).symm }⟩

/-- The groups of the charts of this atlas are trivial. -/
theorem subsingleton_of_mem_ofLocallyEuclidean
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (hc : c ∈ (Atlas.ofLocallyEuclidean h).charts) : Subsingleton c.Γ := by
  obtain ⟨e, rfl⟩ := hc
  exact (inferInstance : Subsingleton Unit)

/-- Conversely, in an orbifold all of whose groups are trivial every point has an open
neighbourhood homeomorphic to an open subset of `ℝⁿ`. -/
theorem exists_homeomorph_of_subsingleton (A : Atlas n X)
    (h : ∀ c ∈ A.charts, Subsingleton c.Γ) (x : X) :
    ∃ (U : Opens X) (V : Opens (EuclideanSpace ℝ (Fin n))), x ∈ U ∧ Nonempty (U ≃ₜ V) := by
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
  have := h c hc
  exact ⟨c.domain, c.cover, hx, ⟨(projHomeomorph c).symm⟩⟩

/-- A manifold modelled on `ℝⁿ` is an orbifold in which every group is trivial, so that `Ũ = U`
up to the charts of the manifold. -/
def Atlas.ofChartedSpace (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Atlas n M :=
  Atlas.ofLocallyEuclidean fun x => ⟨chartAt _ x, mem_chart_source _ x⟩

/-- The charts of a manifold are charts of its orbifold. -/
theorem ofOpenPartialHomeomorph_chartAt_mem (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    Chart.ofOpenPartialHomeomorph (chartAt (EuclideanSpace ℝ (Fin n)) x) ∈
      (Atlas.ofChartedSpace (n := n) M).charts :=
  ⟨_, rfl⟩

/-- The sphere `Sⁿ` as an orbifold. -/
def sphereOrbifold (n : ℕ) :
    TopologicalOrbifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  TopologicalOrbifold.mk (Atlas.ofChartedSpace _)

/-! ### Quotients of `ℝⁿ` by finite groups -/

/-- The chart of the quotient of `ℝⁿ` by a finite group `Γ`: its domain is the whole quotient
`ℝⁿ/Γ` and its homeomorphism is the identity. -/
def Chart.quotient (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ)
    [MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
    [ContinuousConstSMul Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] :
    Chart n (orbitRel.Quotient Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) where
  domain := ⊤
  Γ := Γ
  cover := ⊤
  φ :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }

/-- The quotient of `ℝⁿ` by a finite group, each element of which acts continuously, is an
orbifold: the chart `Chart.quotient` alone is an atlas. -/
def Atlas.quotient (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ)
    [MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
    [ContinuousConstSMul Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] :
    Atlas n (orbitRel.Quotient Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :=
  Atlas.single (Chart.quotient Γ n) rfl

/-- The quotient of `ℝⁿ` by a finite group is a Hausdorff space. -/
theorem t2Space_quotient (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ)
    [MulAction Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))]
    [ContinuousConstSMul Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] :
    T2Space (orbitRel.Quotient Γ (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :=
  have : LocallyCompactSpace (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin n))).isOpen.locallyCompactSpace
  t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The plane as the complex line. -/
def planeEquiv : ℂ ≃ₗᵢ[ℝ] Plane :=
  Complex.orthonormalBasisOneI.repr

/-- The `k`-th roots of unity act on the plane by rotations. -/
@[reducible] def rotationAction (k : ℕ) : MulAction (rootsOfUnity k ℂ) Plane where
  smul ζ v := planeEquiv (((ζ : ℂˣ) : ℂ) * planeEquiv.symm v)
  one_smul v := by
    change planeEquiv ((((1 : rootsOfUnity k ℂ) : ℂˣ) : ℂ) * planeEquiv.symm v) = v
    simp
  mul_smul ζ ξ v := by
    change planeEquiv ((((ζ * ξ : rootsOfUnity k ℂ) : ℂˣ) : ℂ) * planeEquiv.symm v) =
      planeEquiv (((ζ : ℂˣ) : ℂ) * planeEquiv.symm (planeEquiv (((ξ : ℂˣ) : ℂ) * planeEquiv.symm v)))
    simp [mul_assoc]

attribute [local instance] rotationAction

theorem rotation_smul (k : ℕ) (ζ : rootsOfUnity k ℂ) (v : Plane) :
    ζ • v = planeEquiv (((ζ : ℂˣ) : ℂ) * planeEquiv.symm v) :=
  rfl

theorem continuousConstSMul_rotation (k : ℕ) : ContinuousConstSMul (rootsOfUnity k ℂ) Plane :=
  ⟨fun _ => planeEquiv.continuous.comp (continuous_const.mul planeEquiv.symm.continuous)⟩

/-- A rotation fixes the origin. -/
theorem rotation_smul_zero (k : ℕ) (ζ : rootsOfUnity k ℂ) : ζ • (0 : Plane) = 0 := by
  rw [rotation_smul]
  simp

/-- A rotation that fixes a point other than the origin is the identity. -/
theorem eq_one_of_rotation_smul_eq (k : ℕ) (ζ : rootsOfUnity k ℂ) (v : Plane) (hv : v ≠ 0)
    (h : ζ • v = v) : ζ = 1 := by
  rw [rotation_smul] at h
  have h1 : ((ζ : ℂˣ) : ℂ) * planeEquiv.symm v = planeEquiv.symm v := by
    have h0 := congrArg planeEquiv.symm h
    rwa [LinearIsometryEquiv.symm_apply_apply] at h0
  have h2 : planeEquiv.symm v ≠ 0 := by
    simpa using hv
  have h3 : ((ζ : ℂˣ) : ℂ) = 1 := by
    have := mul_right_cancel₀ h2 (h1.trans (one_mul _).symm)
    exact this
  exact Subtype.ext (Units.ext h3)

/-- The rotations act on the plane as the full open subset of itself. -/
@[reducible] def rotationTopAction (k : ℕ) : MulAction (rootsOfUnity k ℂ) (⊤ : Opens Plane) :=
  topAction _ 2

attribute [local instance] rotationTopAction

theorem continuousConstSMul_rotationTop (k : ℕ) :
    ContinuousConstSMul (rootsOfUnity k ℂ) (⊤ : Opens Plane) :=
  ⟨fun ζ => Continuous.subtype_mk
    (((continuousConstSMul_rotation k).continuous_const_smul ζ).comp continuous_subtype_val) _⟩

/-- The underlying space `ℝ²/ℤ_k` of the cone. -/
abbrev ConeSpace (k : ℕ) : Type :=
  orbitRel.Quotient (rootsOfUnity k ℂ) (⊤ : Opens Plane)

/-- The cone `ℝ²/ℤ_k`: the chart of the quotient of the plane by the rotations of order `k`. -/
def cone (k : ℕ) [NeZero k] : Chart 2 (ConeSpace k) :=
  haveI := continuousConstSMul_rotationTop k
  Chart.quotient (rootsOfUnity k ℂ) 2

/-- The projection of the cone chart is the quotient map. -/
theorem cone_proj (k : ℕ) [NeZero k] (v : (cone k).cover) : (cone k).proj v = ⟦v⟧ :=
  rfl

/-- The group of the cone chart has `k` elements. -/
theorem card_cone (k : ℕ) [NeZero k] : Nat.card (cone k).Γ = k := by
  exact Complex.card_rootsOfUnity k

/-- The stabilizer of the origin in the cone chart is the whole group `ℤ_k`. -/
theorem stabilizer_cone_zero (k : ℕ) [NeZero k] :
    stabilizer (cone k).Γ (⟨0, trivial⟩ : (cone k).cover) = ⊤ := by
  refine eq_top_iff.2 fun ζ _ => ?_
  exact Subtype.ext (rotation_smul_zero k ζ)

/-- The stabilizer of a point other than the origin in the cone chart is trivial. -/
theorem stabilizer_cone_of_ne (k : ℕ) [NeZero k] (v : (cone k).cover) (hv : v.1 ≠ 0) :
    stabilizer (cone k).Γ v = ⊥ := by
  refine eq_bot_iff.2 fun ζ hζ => ?_
  exact Subgroup.mem_bot.2 (eq_one_of_rotation_smul_eq k ζ v.1 hv (congrArg Subtype.val hζ))

/-- In the cone chart the stabilizer has order `k` at the origin and order one elsewhere. -/
theorem card_stabilizer_cone (k : ℕ) [NeZero k] (v : (cone k).cover) :
    Nat.card (stabilizer (cone k).Γ v) = if v.1 = 0 then k else 1 := by
  by_cases h : v.1 = 0
  · have hv : v = ⟨0, trivial⟩ := Subtype.ext h
    rw [if_pos h, hv, stabilizer_cone_zero, Subgroup.card_top, card_cone]
  · rw [if_neg h, stabilizer_cone_of_ne k v h, Subgroup.card_bot]

/-- The cone chart is effective: a rotation other than the identity fixes the origin only. -/
theorem isEffective_cone (k : ℕ) [NeZero k] : IsEffective (cone k) :=
  isEffective_of_stabilizer_eq_bot (cone k) {⟨0, trivial⟩} (interior_singleton_top _) fun v hv =>
    stabilizer_cone_of_ne k v fun h => hv (Subtype.ext h)

/-! ### Groups that move nothing -/

/-- The chart of an open subset `W` of `ℝⁿ` with `Ũ = W` and a finite group that moves nothing. -/
def Chart.still (Γ : Type) [Group Γ] [Finite Γ] (W : Opens (EuclideanSpace ℝ (Fin n))) :
    Chart n (EuclideanSpace ℝ (Fin n)) :=
  letI : MulAction Γ W := trivialAction _ _
  { domain := W
    Γ := Γ
    cover := W
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := Quotient.mk _
        invFun := Quotient.lift id (by
          rintro a b ⟨u, rfl⟩
          rfl)
        left_inv := fun _ => rfl
        right_inv := fun q => by
          induction q using Quotient.ind with
          | _ x => rfl
        continuous_toFun := continuous_quotient_mk'
        continuous_invFun := Continuous.quotient_lift continuous_id _ } }

/-- The projection of such a chart is the inclusion. -/
theorem still_proj (Γ : Type) [Group Γ] [Finite Γ] (W : Opens (EuclideanSpace ℝ (Fin n)))
    (x : (Chart.still Γ W).cover) : (Chart.still Γ W).proj x = x.1 :=
  rfl

/-- The stabilizers in such a chart have the order of the group. -/
theorem card_stabilizer_still (Γ : Type) [Group Γ] [Finite Γ]
    (W : Opens (EuclideanSpace ℝ (Fin n))) (x : (Chart.still Γ W).cover) :
    Nat.card (stabilizer (Chart.still Γ W).Γ x) = Nat.card Γ := by
  rw [show stabilizer (Chart.still Γ W).Γ x = ⊤ from eq_top_iff.2 fun _ _ => rfl, Subgroup.card_top]
  rfl

/-- **No atlas has a point with two isotropy groups**: an atlas of `ℝⁿ` does not contain, next to
the chart of an open set with the trivial group, the chart of an overlapping open set with a group
of order two that moves nothing. -/
theorem not_exists_atlas_still {W W' : Opens (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ W) (hx' : x ∈ W') :
    ¬ ∃ A : Atlas n (EuclideanSpace ℝ (Fin n)),
      Chart.still Unit W ∈ A.charts ∧ Chart.still ℤˣ W' ∈ A.charts := by
  rintro ⟨A, h₁, h₂⟩
  obtain ⟨e⟩ := A.isotropy _ h₁ _ h₂ ⟨x, hx⟩ ⟨x, hx'⟩ rfl
  have h := Nat.card_congr e.toEquiv
  rw [card_stabilizer_still, card_stabilizer_still, Nat.card_unique, Nat.card_eq_fintype_card] at h
  exact absurd h (by decide)

/-- The space `ℝⁿ` with a finite group that moves nothing. -/
def stillOrbifold (Γ : Type) [Group Γ] [Finite Γ] (n : ℕ) :
    TopologicalOrbifold n (EuclideanSpace ℝ (Fin n)) :=
  TopologicalOrbifold.mk (Atlas.single (Chart.still Γ ⊤) rfl)

/-- **The line with a symmetry that moves nothing is not the plain line**, and so for `ℝⁿ`. -/
theorem stillOrbifold_ne : stillOrbifold Unit n ≠ stillOrbifold ℤˣ n := by
  intro h
  obtain ⟨e⟩ := isotropy_of_mk_eq_mk h (c := Chart.still Unit ⊤) (d := Chart.still ℤˣ ⊤) ⟨(), rfl⟩
    ⟨(), rfl⟩ ⟨0, trivial⟩ ⟨0, trivial⟩ rfl
  have h := Nat.card_congr e.toEquiv
  rw [card_stabilizer_still, card_stabilizer_still, Nat.card_unique, Nat.card_eq_fintype_card] at h
  exact absurd h (by decide)

/-! ### Merging is not transitive -/

/-- The open subsets of the line other than the whole line. -/
abbrev Part : Type :=
  {W : Opens Line // W ≠ ⊤}

/-- The inclusion of one open subset of the line in another, as a transition. -/
def Transition.still {W W' : Opens Line} (h : W ≤ W') :
    (Chart.still Unit W).Transition (Chart.still Unit W') where
  f := MonoidHom.id _
  injective_f := Function.injective_id
  lift := Set.inclusion h
  isEmbedding_lift := Topology.IsEmbedding.inclusion h
  map_smul _ _ := rfl
  proj_lift _ := rfl

theorem subsingleton_still (W : Opens Line) : Subsingleton (Chart.still Unit W).Γ :=
  (inferInstance : Subsingleton Unit)

theorem still_injective : Function.Injective (Chart.still (n := 1) Unit) := fun _ _ h =>
  congrArg Chart.domain h

/-- Every point of the line lies in an open subset other than the whole line. -/
theorem exists_mem_part (x : Line) : ∃ W : Part, x ∈ W.1 :=
  ⟨⟨⟨{y | y 0 < x 0 + 1}, isOpen_lt (by fun_prop) continuous_const⟩, fun h => by
    have h' : pt (x 0 + 1) ∈ (⊤ : Opens Line) := trivial
    rw [← h] at h'
    exact lt_irrefl (x 0 + 1) (lt_of_eq_of_lt (pt_apply _).symm h')⟩, lt_add_one (x 0)⟩

/-- The intersection of two open subsets other than the whole line. -/
def Part.inf (W W' : Part) : Part :=
  ⟨W.1 ⊓ W'.1, fun h => W.2 (top_le_iff.1 (h.ge.trans inf_le_left))⟩

/-- The line as a manifold, by the charts of its open subsets other than the whole line. -/
def partAtlas : Atlas 1 Line :=
  Atlas.ofFamily (fun W : Part => Chart.still Unit W.1)
    (fun _ _ h => Subtype.ext (still_injective h)) (fun _ _ h => Transition.still h)
    exists_mem_part (fun W W' => ⟨W.inf W', rfl⟩) (fun _ _ _ _ _ => rel_of_eq (fun _ => rfl) fun _ => rfl)
    fun _ _ _ => isFull_of_card_le _ le_rfl

theorem transition_partAtlas (W W' : Part) (h : W.1 ≤ W'.1) :
    partAtlas.transition (Chart.still Unit W.1) ⟨W, rfl⟩ (Chart.still Unit W'.1) ⟨W', rfl⟩ h =
      Quotient.mk _ (Transition.still h) :=
  atlas_transition_ofFamily (fun W : Part => Chart.still Unit W.1) _ _ _ _ _ _ W W' h

section Section

variable (d : Chart 1 Line) (hd : d.domain = ⊤) (σ : Line → d.cover) (hσ : Topology.IsEmbedding σ)
  (hp : ∀ x, d.proj (σ x) = x) (hf : ∀ (γ : d.Γ) (y : d.cover), γ • y = y → γ = 1)

/-- A section of the projection of a chart of the line, as a transition from the chart of an open
subset. -/
def Transition.ofSection (W : Opens Line) : (Chart.still Unit W).Transition d where
  f := 1
  injective_f := fun _ _ _ => rfl
  lift x := σ x.1
  isEmbedding_lift := hσ.comp Topology.IsEmbedding.subtypeVal
  map_smul _ _ := (one_smul _ _).symm
  proj_lift x := hp x.1

/-- The charts of the open subsets other than the whole line, and one chart more. -/
def moreCharts : Option Part → Chart 1 Line
  | none => d
  | some W => Chart.still Unit W.1

include hd in
theorem not_domain_le (W : Part) : ¬ d.domain ≤ W.1 := fun h =>
  W.2 (top_le_iff.1 (hd.ge.trans h))

/-- The transitions between them. -/
def moreRep : ∀ i j, (moreCharts d i).domain ≤ (moreCharts d j).domain →
    (moreCharts d i).Transition (moreCharts d j)
  | none, none, _ => Transition.refl d
  | some W, none, _ => Transition.ofSection d σ hσ hp W.1
  | some _, some _, h => Transition.still h
  | none, some W, h => (not_domain_le d hd W h).elim

/-- A chart of the whole line with a free action and a section lies in an atlas with the charts of
the open subsets other than the whole line. -/
def moreAtlas : Atlas 1 Line :=
  Atlas.ofFamily (moreCharts d)
    (by
      rintro (_ | W) (_ | W') h
      · rfl
      · exact (not_domain_le d hd W' (congrArg Chart.domain h).le).elim
      · exact (not_domain_le d hd W (congrArg Chart.domain h).ge).elim
      · exact congrArg some (Subtype.ext (still_injective h)))
    (moreRep d hd σ hσ hp) (fun x => ⟨none, hd ▸ trivial⟩)
    (by
      rintro (_ | W) (_ | W')
      · exact ⟨none, (inf_idem _).symm⟩
      · exact ⟨some W', by rw [show (moreCharts d none).domain = ⊤ from hd, top_inf_eq]⟩
      · exact ⟨some W, by rw [show (moreCharts d none).domain = ⊤ from hd, inf_top_eq]⟩
      · exact ⟨some (W.inf W'), rfl⟩)
    (by
      rintro (_ | W) (_ | W') (_ | W'') hij hjk
      · exact rel_of_eq (fun _ => rfl) (fun _ => rfl)
      · exact (not_domain_le d hd W'' hjk).elim
      · exact (not_domain_le d hd W' hij).elim
      · exact (not_domain_le d hd W' hij).elim
      · exact rel_of_eq (fun _ => rfl) (fun _ => rfl)
      · exact (not_domain_le d hd W'' hjk).elim
      · exact rel_of_eq (fun _ => rfl) (fun _ => rfl)
      · exact rel_of_eq (fun _ => rfl) (fun _ => rfl))
    (by
      rintro (_ | W) (_ | W') hij
      · exact isFull_of_card_le _ le_rfl
      · exact (not_domain_le d hd W' hij).elim
      · rintro γ x y h
        have hxy : x = y := Subtype.ext (by
          rw [← hp x.1, ← hp y.1]
          exact (proj_smul d γ _).symm.trans (congrArg d.proj h))
        subst hxy
        exact ⟨1, (hf γ _ h).symm⟩
      · exact isFull_of_card_le _ le_rfl)

include hσ hp hf in
/-- So the atlas of such a chart can be merged with the atlas of the open subsets other than the
whole line. -/
theorem mergeable_partAtlas : (Atlas.single d hd).Mergeable partAtlas := by
  refine ⟨moreAtlas d hd σ hσ hp hf,
    isSubatlas_single (moreAtlas d hd σ hσ hp hf) (c := d) ⟨none, rfl⟩ hd, ?_, ?_⟩
  · rintro _ ⟨W, rfl⟩
    exact ⟨some W, rfl⟩
  · rintro _ ⟨W, rfl⟩ _ ⟨W', rfl⟩ h
    exact (atlas_transition_ofFamily (moreCharts d) _ _ _ _ _ _ (some W) (some W') h).trans
      (transition_partAtlas W W' h).symm

end Section

/-- The open subset `ℝ ∖ {0}` of the line. -/
def punctured : Opens Line :=
  ⟨{x | x 0 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const⟩

/-- The reflection acts on `ℝ ∖ {0}`. -/
@[reducible] def puncturedAction : MulAction ℤˣ punctured where
  smul u x := ⟨u • x.1, fun h => x.2 (abs_eq_zero.1 ((abs_smul_coord u x.1).symm.trans
    (abs_eq_zero.2 h)))⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

attribute [local instance] puncturedAction

/-- The map `t ↦ exp t` of the line to `ℝ ∖ {0}`. -/
def expPt (y : Line) : punctured :=
  ⟨pt (Real.exp (y 0)), fun h => Real.exp_ne_zero _ ((pt_apply _).symm.trans h)⟩

theorem continuous_expPt : Continuous expPt :=
  (continuous_pt.comp (Real.continuous_exp.comp (by fun_prop))).subtype_mk _

/-- The map `t ↦ log |t|` of `ℝ ∖ {0}` to the line. -/
def logPt (x : punctured) : Line :=
  pt (Real.log |x.1 0|)

theorem continuous_logPt : Continuous logPt :=
  continuous_pt.comp (Continuous.log (continuous_abs.comp
    ((by fun_prop : Continuous fun x : Line => x 0).comp continuous_subtype_val))
      fun x => abs_ne_zero.2 x.2)

theorem logPt_smul (u : ℤˣ) (x : punctured) : logPt (u • x) = logPt x :=
  congrArg (fun t => pt (Real.log t)) (abs_smul_coord u x.1)

theorem logPt_expPt (y : Line) : logPt (expPt y) = y := by
  change pt (Real.log |pt (Real.exp (y 0)) 0|) = y
  rw [pt_apply, Real.abs_exp, Real.log_exp, pt_coord]

theorem exists_smul_eq_expPt (x : punctured) : ∃ u : ℤˣ, u • x = expPt (logPt x) := by
  have hx : (expPt (logPt x)).1 = pt |x.1 0| := by
    change pt (Real.exp (pt (Real.log |x.1 0|) 0)) = pt |x.1 0|
    rw [pt_apply, Real.exp_log (abs_pos.2 x.2)]
  rcases le_total 0 (x.1 0) with h | h
  · refine ⟨1, Subtype.ext ?_⟩
    rw [hx, one_smul, abs_of_nonneg h, pt_coord]
  · refine ⟨-1, Subtype.ext ?_⟩
    rw [hx, abs_of_nonpos h, ← PiLp.neg_apply, pt_coord]
    exact neg_one_smul_E1 x.1

/-- The line as the quotient of `ℝ ∖ {0}` by the reflection, through the logarithm of the absolute
value: a chart with a free action of a group of order two. -/
def twoSheets : Chart 1 Line where
  domain := ⊤
  Γ := ℤˣ
  cover := punctured
  continuousConstSMul :=
    ⟨fun u => Continuous.subtype_mk ((continuous_const_smul u).comp continuous_subtype_val) _⟩
  φ :=
    { toFun := fun y => Quotient.mk _ (expPt y.1)
      invFun := Quotient.lift (fun x => ⟨logPt x, trivial⟩) (by
        rintro _ b ⟨u, rfl⟩
        exact Subtype.ext (logPt_smul u b))
      left_inv := fun y => Subtype.ext (logPt_expPt y.1)
      right_inv := fun q => by
        induction q using Quotient.ind with
        | _ x => exact Quotient.sound (exists_smul_eq_expPt x)
      continuous_toFun := continuous_quotient_mk'.comp
        (continuous_expPt.comp continuous_subtype_val)
      continuous_invFun := Continuous.quotient_lift (continuous_logPt.subtype_mk _) _ }

/-- The section `t ↦ exp t` of its projection. -/
def sheet (y : Line) : twoSheets.cover :=
  expPt y

theorem proj_sheet (y : Line) : twoSheets.proj (sheet y) = y :=
  logPt_expPt y

theorem isEmbedding_sheet : Topology.IsEmbedding sheet :=
  .of_comp continuous_expPt (continuous_proj twoSheets)
    ((show twoSheets.proj ∘ sheet = id from funext proj_sheet) ▸ Topology.IsEmbedding.id)

theorem twoSheets_free (γ : twoSheets.Γ) (y : twoSheets.cover) (h : γ • y = y) : γ = 1 := by
  rcases Int.units_eq_one_or (show ℤˣ from γ) with hγ | hγ
  · exact hγ
  · have h1 : -y.1 = y.1 := (neg_one_smul_E1 y.1).symm.trans
      (congrArg Subtype.val (show (show twoSheets.Γ from (-1 : ℤˣ)) • y = y from hγ ▸ h))
    have h2 := congrArg (fun z : Line => z 0) h1
    simp only [PiLp.neg_apply] at h2
    exact absurd (by linarith : y.1 0 = 0) y.2

/-- The plain line and the line as the quotient of `ℝ ∖ {0}` are linked by two mergings, so that
they are one orbifold. -/
theorem mk_twoSheets : TopologicalOrbifold.mk (Atlas.single twoSheets rfl) = stillOrbifold Unit 1 :=
  (mk_eq_mk (mergeable_partAtlas twoSheets rfl sheet isEmbedding_sheet proj_sheet
    twoSheets_free)).trans (mk_eq_mk (mergeable_partAtlas (Chart.still Unit ⊤) rfl
      (fun x => ⟨x, trivial⟩) (Homeomorph.Set.univ Line).symm.isEmbedding (fun _ => rfl)
      fun _ _ _ => rfl)).symm

/-- **Merging is not transitive**: the charts of the plain line and of the line as the quotient of
`ℝ ∖ {0}` have one domain and groups of different orders, so that no atlas contains both. -/
theorem not_forall_mergeable_trans :
    ¬ ∀ A B C : Atlas 1 Line, A.Mergeable B → B.Mergeable C → A.Mergeable C := by
  intro h
  have h1 := h _ _ _ (mergeable_partAtlas twoSheets rfl sheet isEmbedding_sheet proj_sheet twoSheets_free)
    (mergeable_symm (mergeable_partAtlas (Chart.still Unit ⊤) rfl (fun x => ⟨x, trivial⟩)
      (Homeomorph.Set.univ Line).symm.isEmbedding (fun _ => rfl) fun _ _ _ => rfl))
  have h2 := mergeable_card_eq h1 (c := twoSheets) (d := Chart.still Unit ⊤) ⟨(), rfl⟩ ⟨(), rfl⟩ rfl
  have h3 : Nat.card ℤˣ = Nat.card Unit := h2
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h3
  exact absurd h3 (by decide)

/-! ### The effective charts `OrbifoldChart` -/

section Effective

variable {P : StructureGroupoid (EuclideanSpace ℝ (Fin n))}

/-- The action of the group of an effective chart `OrbifoldChart` on its open set. -/
@[reducible] def groupAction (c : OrbifoldChart P X) : MulAction c.group c.source where
  smul g x := (g : c.source ≃ₜ c.source) x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- An effective chart `OrbifoldChart` (a finite group of homeomorphisms of an open subset of
`ℝⁿ` whose nontrivial elements fix no open set, with an open continuous map to `X` whose fibres
are the orbits) gives a chart: its domain is the image of the map. -/
def ofOrbifoldChart (c : OrbifoldChart P X) : Chart n X :=
  letI : MulAction c.group c.source := groupAction c
  haveI : Finite c.group := c.finite_group
  haveI : ContinuousConstSMul c.group c.source :=
    ⟨fun g => (g : c.source ≃ₜ c.source).continuous⟩
  let q : orbitRel.Quotient c.group c.source → Set.range c.proj :=
    Quotient.lift (fun x => ⟨c.proj x, x, rfl⟩) (by
      rintro a b ⟨g, rfl⟩
      exact Subtype.ext ((c.proj_eq_proj_iff b (g • b)).2 ⟨g, g.2, rfl⟩).symm)
  have hq : Function.Bijective q := by
    constructor
    · intro a b
      induction a using Quotient.ind with | _ a => ?_
      induction b using Quotient.ind with | _ b => ?_
      intro h
      obtain ⟨g, hg, rfl⟩ := (c.proj_eq_proj_iff a b).1 (congrArg Subtype.val h)
      exact (Quotient.sound ⟨⟨g, hg⟩, rfl⟩ : (⟦(⟨g, hg⟩ : c.group) • a⟧ :
        orbitRel.Quotient c.group c.source) = ⟦a⟧).symm
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟦x⟧, rfl⟩
  have hqc : Continuous q :=
    Continuous.quotient_lift (Continuous.subtype_mk c.continuous_proj _) _
  have hqo : IsOpenMap q := by
    intro V hV
    have : q '' V = Subtype.val ⁻¹' (c.proj '' (Quotient.mk _ ⁻¹' V)) := by
      ext ⟨p, hp⟩
      constructor
      · rintro ⟨a, ha, h⟩
        induction a using Quotient.ind with | _ a => ?_
        exact ⟨a, ha, congrArg Subtype.val h⟩
      · rintro ⟨a, ha, h⟩
        exact ⟨⟦a⟧, ha, Subtype.ext h⟩
    rw [this]
    exact (c.isOpenMap_proj _ (hV.preimage continuous_quotient_mk')).preimage
      continuous_subtype_val
  { domain := ⟨Set.range c.proj, c.isOpenMap_proj.isOpen_range⟩
    Γ := c.group
    cover := c.source
    φ := ((Equiv.ofBijective q hq).toHomeomorphOfContinuousOpen hqc hqo).symm }

/-- The projection of the chart of an effective chart is the map of the effective chart. -/
theorem ofOrbifoldChart_proj (c : OrbifoldChart P X) (x : c.source) :
    (ofOrbifoldChart c).proj x = c.proj x :=
  rfl

/-- The map of a morphism of effective charts over the identity is a topological embedding. -/
theorem isEmbedding_hom {c d : OrbifoldChart P X} (f : c.Hom id d) :
    Topology.IsEmbedding f.toFun := by
  obtain ⟨e, -, hsrc, he⟩ := f.mem
  have h1 : Topology.IsEmbedding (fun x : c.source => e x) := by
    have h2 : (fun x : c.source => e x) = e.source.domRestrict e ∘ Set.inclusion hsrc.ge :=
      rfl
    rw [h2]
    exact e.isOpenEmbedding_restrict.isEmbedding.comp (Topology.IsEmbedding.inclusion _)
  have h3 : (fun x : c.source => e x) = Subtype.val ∘ f.toFun := funext he
  rw [h3] at h1
  exact Topology.IsEmbedding.of_comp
    (continuous_induced_rng.2 h1.continuous) continuous_subtype_val h1

/-- A morphism of effective charts over the identity of `X` gives a transition between the
charts. -/
def ofHom {c d : OrbifoldChart P X} (f : c.Hom id d) :
    (ofOrbifoldChart c).Transition (ofOrbifoldChart d) where
  f := f.hom
  injective_f := by
    refine (injective_iff_map_eq_one f.hom).2 fun g hg => Subtype.ext (Homeomorph.ext fun x => ?_)
    refine (isEmbedding_hom f).injective ?_
    rw [f.map_apply, hg]
    rfl
  lift := f.toFun
  isEmbedding_lift := isEmbedding_hom f
  map_smul g x := f.map_apply g x
  proj_lift x := f.proj_apply x

end Effective

end

end TopologicalOrbifoldSanity
