import Canon.Geometry.Manifold.Bordism.SmoothCobordism
import Canon.Geometry.Manifold.Bordism.Surgery
import Canon.Lemmas.Manifold.BoundaryImmersion
import Canon.Lemmas.Manifold.CylinderEnd

/-!
# Tests for the equivalence of cobordisms

`Manifold.SmoothCobordism.Equivalent` is the equivalence of two cobordisms
`(W; V₀, V₁; h₀, h₁)` and `(W'; V₀', V₁'; h₀', h₁')` from `M₀` to `M₁`.  The tests are:

* the relation is an equivalence relation, and it holds exactly when a diffeomorphism
  `g : W → W'` carries the inverse `h_i⁻¹ : M_i → W` to `h_i'⁻¹ : M_i → W'` for `i = 0, 1`;
* the cylinder cobordisms `M₀ → S × [0, 1] ← M₁` of two diffeomorphisms onto a closed manifold
  `S`: their pieces and identifications, and the change of `S` by a diffeomorphism, which gives
  an equivalent cobordism;
* the cobordism `c_h = (M × [0, 1]; M × {0}, M × {1}; p₀, h₁)` of a diffeomorphism `h : M → M'`:
  `c_h` and `c_h'` are equivalent exactly when `h` and `h'` are pseudo-isotopic;
* a pair that is not equivalent: for two points, the cobordisms of the identity and of the
  swap have the same manifold and the same pieces, but they are not equivalent; for a discrete
  manifold `c_h` and `c_h'` are equivalent only if `h = h'`;
* the boundary: a cobordism between empty manifolds has empty boundary, and the ends of a
  cobordism without boundary are empty;
* the identifications `h₀`, `h₁` are homeomorphisms from the boundary pieces onto `M₀`, `M₁`;
* the pieces `V₀`, `V₁` are closed and the ends `M₀`, `M₁` are compact, so that no cobordism has
  the line as an end; the inverses of `h₀`, `h₁` are smooth, and an identification with a level
  of a cylinder is a smooth map;
* the link with the oriented cobordisms `ClosedOrientedManifold.Cobordism`: forgetting the
  orientations, cobordisms that are diffeomorphic relative to the ends are equivalent.
-/

namespace Manifold

namespace SmoothCobordismSanity

open Set
open scoped Manifold ContDiff unitInterval

universe u

variable {n : ℕ} {M₀ M₁ : Type u} [TopologicalSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₀] [IsManifold (𝓡 n) ∞ M₀] [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]

/-! ### The relation in terms of the inverse identifications -/

/-- For one end: a map `g` carries `V` onto `V'` compatibly with the identifications
`h : V → M` and `h' : V' → M` exactly when it carries the inverse of `h` to the inverse of `h'`. -/
theorem image_eq_and_apply_eq_iff {W W' M : Type*} {V : Set W} {V' : Set W'} (h : V ≃ M)
    (h' : V' ≃ M) (g : W → W') :
    (g '' V = V' ∧ ∀ (x : W) (hx : x ∈ V) (hx' : g x ∈ V'), h' ⟨g x, hx'⟩ = h ⟨x, hx⟩) ↔
      ∀ m, g (h.symm m) = h'.symm m := by
  constructor
  · rintro ⟨hV, hc⟩ m
    have hm : g (h.symm m) ∈ V' := hV ▸ mem_image_of_mem g (h.symm m).2
    have h1 := hc (h.symm m) (h.symm m).2 hm
    rw [Subtype.coe_eta, Equiv.apply_symm_apply] at h1
    rw [(Equiv.symm_apply_eq h').2 h1.symm]
  · intro hg
    refine ⟨?_, fun x hx hx' => ?_⟩
    · ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        have h1 := hg (h ⟨v, hv⟩)
        rw [Equiv.symm_apply_apply] at h1
        rw [h1]
        exact (h'.symm _).2
      · intro hw
        refine ⟨h.symm (h' ⟨w, hw⟩), (h.symm _).2, ?_⟩
        rw [hg, Equiv.symm_apply_apply]
    · have h1 := hg (h ⟨x, hx⟩)
      rw [Equiv.symm_apply_apply] at h1
      have h2 : (⟨g x, hx'⟩ : V') = h'.symm (h ⟨x, hx⟩) := Subtype.ext h1
      rw [h2, Equiv.apply_symm_apply]

/-- Two cobordisms are equivalent exactly when a diffeomorphism `g : W → W'` carries the
parametrisations `h₀⁻¹ : M₀ → W` and `h₁⁻¹ : M₁ → W` of the boundary pieces to those of `W'`. -/
theorem equivalent_iff_exists_apply_symm (c c' : SmoothCobordism n M₀ M₁) :
    c.Equivalent c' ↔ ∃ g : c.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ c'.W,
      (∀ x, g (c.h₀.symm x) = c'.h₀.symm x) ∧ ∀ y, g (c.h₁.symm y) = c'.h₁.symm y :=
  exists_congr fun g => and_congr (image_eq_and_apply_eq_iff c.h₀ c'.h₀ g)
    (image_eq_and_apply_eq_iff c.h₁ c'.h₁ g)

/-- Equivalence of cobordisms from `M₀` to `M₁` is an equivalence relation. -/
theorem equivalent_equivalence :
    Equivalence (SmoothCobordism.Equivalent (n := n) (M₀ := M₀) (M₁ := M₁)) where
  refl c := (equivalent_iff_exists_apply_symm c c).2
    ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩
  symm {c c'} h := by
    obtain ⟨g, h₀, h₁⟩ := (equivalent_iff_exists_apply_symm c c').1 h
    refine (equivalent_iff_exists_apply_symm c' c).2 ⟨g.symm, fun x => ?_, fun y => ?_⟩
    · rw [← h₀ x, g.symm_apply_apply]
    · rw [← h₁ y, g.symm_apply_apply]
  trans {c c' c''} h h' := by
    obtain ⟨g, h₀, h₁⟩ := (equivalent_iff_exists_apply_symm c c').1 h
    obtain ⟨g', h₀', h₁'⟩ := (equivalent_iff_exists_apply_symm c' c'').1 h'
    refine (equivalent_iff_exists_apply_symm c c'').2 ⟨g.trans g', fun x => ?_, fun y => ?_⟩
    · exact (congrArg g' (h₀ x)).trans (h₀' x)
    · exact (congrArg g' (h₁ y)).trans (h₁' y)

/-- Equivalent cobordisms have diffeomorphic manifolds. -/
theorem nonempty_diffeomorph_of_equivalent {c c' : SmoothCobordism n M₀ M₁}
    (h : c.Equivalent c') : Nonempty (c.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ c'.W) :=
  h.elim fun g _ => ⟨g⟩

/-! ### Cobordisms from embeddings, and cylinders -/

/-- The cobordism given by smooth embeddings `i₀ : M₀ → W` and `i₁ : M₁ → W` whose images
are disjoint and make up the boundary of `W`: the pieces `V₀`, `V₁` are the images and the
identifications `h₀`, `h₁` are the inverses of `i₀`, `i₁` on their images. -/
noncomputable def ofEmbeddings (W : Type u) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] [CompactSpace W] [T2Space W] (i₀ : M₀ → W) (i₁ : M₁ → W)
    (hi₀ : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ i₀)
    (hi₁ : IsSmoothEmbedding (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ i₁)
    (hd : Disjoint (range i₀) (range i₁))
    (hu : range i₀ ∪ range i₁ = ((𝓡 n).prod (𝓡∂ 1)).boundary W) :
    SmoothCobordism n M₀ M₁ where
  W := W
  V₀ := range i₀
  V₁ := range i₁
  disjoint := hd
  union_eq_boundary := hu
  h₀ := (Equiv.ofInjective i₀ hi₀.isEmbedding.injective).symm
  h₁ := (Equiv.ofInjective i₁ hi₁.isEmbedding.injective).symm
  isSmoothEmbedding_h₀_symm := hi₀
  isSmoothEmbedding_h₁_symm := hi₁

variable {S S' : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [CompactSpace S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) S'] [IsManifold (𝓡 n) ∞ S'] [CompactSpace S']
  [T2Space S']

/-- The cylinder cobordism `M₀ → S × [0, 1] ← M₁` of diffeomorphisms `a : M₀ → S` and
`b : M₁ → S` onto a closed manifold `S`: the pieces are `S × {0}` and `S × {1}`, identified with
`M₀` by `(a x, 0) ↦ x` and with `M₁` by `(b y, 1) ↦ y`. -/
noncomputable def cylinder (a : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (b : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) :
    SmoothCobordism n M₀ M₁ :=
  ofEmbeddings (S × I) (fun x => (a x, 0)) (fun y => (b y, 1))
    (isSmoothEmbedding_prodMk_end a (Or.inl rfl)) (isSmoothEmbedding_prodMk_end b (Or.inr rfl))
    (by
      rw [range_prodMk_level, range_prodMk_level]
      exact disjoint_left.2 fun p hp hp' => zero_ne_one (hp.2.symm.trans hp'.2))
    (by
      rw [range_prodMk_level, range_prodMk_level, boundary_prod_unitInterval, ← prod_union,
        singleton_union])

/-- The manifold of a cylinder cobordism is `S × [0, 1]`, with pieces `S × {0}` and `S × {1}`. -/
theorem cylinder_pieces (a : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (b : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) :
    (cylinder a b).W = (S × I) ∧ (cylinder a b).V₀ = (univ ×ˢ {0} : Set (S × I)) ∧
      (cylinder a b).V₁ = (univ ×ˢ {1} : Set (S × I)) :=
  ⟨rfl, range_prodMk_level a 0, range_prodMk_level b 1⟩

/-- The identifications of a cylinder cobordism: `h₀ (a x, 0) = x` and `h₁ (b y, 1) = y`. -/
theorem cylinder_identifications (a : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (b : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (x : M₀)
    (y : M₁) (hx : ((a x, 0) : S × I) ∈ (cylinder a b).V₀)
    (hy : ((b y, 1) : S × I) ∈ (cylinder a b).V₁) :
    (cylinder a b).h₀ ⟨(a x, 0), hx⟩ = x ∧ (cylinder a b).h₁ ⟨(b y, 1), hy⟩ = y :=
  ⟨Equiv.ofInjective_symm_apply _ x, Equiv.ofInjective_symm_apply _ y⟩

/-- Two cylinder cobordisms are equivalent exactly when a diffeomorphism of the cylinders
carries the two ends to each other as the identifications prescribe. -/
theorem equivalent_cylinder_iff (a : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (b : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S)
    (a' : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S') (b' : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S') :
    (cylinder a b).Equivalent (cylinder a' b') ↔
      ∃ g : (S × I) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ (S' × I),
        (∀ x, g (a x, 0) = (a' x, 0)) ∧ ∀ y, g (b y, 1) = (b' y, 1) :=
  equivalent_iff_exists_apply_symm (cylinder a b) (cylinder a' b')

/-- Changing the closed manifold `S` of a cylinder cobordism by a diffeomorphism `φ : S → S'`
gives an equivalent cobordism. -/
theorem equivalent_cylinder_trans (a : M₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) (b : M₁ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S)
    (φ : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S') : (cylinder a b).Equivalent (cylinder (a.trans φ) (b.trans φ)) :=
  (equivalent_cylinder_iff a b (a.trans φ) (b.trans φ)).2
    ⟨φ.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞), fun _ => rfl, fun _ => rfl⟩

/-! ### The cobordism of a diffeomorphism -/

variable {M M' : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']

/-- The cobordism `c_h = (M × [0, 1]; M × {0}, M × {1}; p₀, h₁)` from `M` to `M'` of a
diffeomorphism `h : M → M'` of closed manifolds, where `p₀ (x, 0) = x` and `h₁ (x, 1) = h x`: the
cylinder cobordism of the identity of `M` and of the inverse of `h`. -/
noncomputable def mappingCylinder (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') : SmoothCobordism n M M' :=
  cylinder (Diffeomorph.refl (𝓡 n) M ∞) h.symm

/-- The identifications of `c_h` are `p₀ (x, 0) = x` and `h₁ (x, 1) = h x`. -/
theorem mappingCylinder_identifications (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') (x : M)
    (hx₀ : ((x, 0) : M × I) ∈ (mappingCylinder h).V₀)
    (hx₁ : ((x, 1) : M × I) ∈ (mappingCylinder h).V₁) :
    (mappingCylinder h).h₀ ⟨(x, 0), hx₀⟩ = x ∧ (mappingCylinder h).h₁ ⟨(x, 1), hx₁⟩ = h x :=
  ⟨Equiv.ofInjective_symm_apply _ x,
    (Equiv.symm_apply_eq _).2 (Subtype.ext (Prod.ext (h.symm_apply_apply x).symm rfl))⟩

/-- The cobordisms `c_h` and `c_h'` of two diffeomorphisms `h, h' : M → M'` are equivalent
exactly when `h` and `h'` are pseudo-isotopic. -/
theorem equivalent_mappingCylinder_iff_pseudoIsotopic (h h' : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') :
    (mappingCylinder h).Equivalent (mappingCylinder h') ↔ h.PseudoIsotopic h' := by
  rw [mappingCylinder, mappingCylinder, equivalent_cylinder_iff]
  constructor
  · rintro ⟨g, h₀, h₁⟩
    refine ⟨g.symm.trans (h.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞)), fun x => ⟨?_, ?_⟩⟩
    · have h2 : g.symm (x, 0) = (x, 0) :=
        (congrArg g.symm (h₀ x)).symm.trans (g.symm_apply_apply _)
      exact congrArg (Prod.map h id) h2
    · have h3 : g (h.symm (h' x), 1) = (x, 1) :=
        (h₁ (h' x)).trans (Prod.ext (h'.symm_apply_apply x) rfl)
      have h2 : g.symm (x, 1) = (h.symm (h' x), 1) :=
        (congrArg g.symm h3).symm.trans (g.symm_apply_apply _)
      exact (congrArg (Prod.map h id) h2).trans (Prod.ext (h.apply_symm_apply _) rfl)
  · rintro ⟨G, hG⟩
    have key : ∀ p q, (G.trans (h.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞))) p = q →
        (G.trans (h.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞))).symm q = p :=
      fun p q hpq => hpq ▸ Diffeomorph.symm_apply_apply _ p
    refine ⟨(G.trans (h.symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞))).symm, fun x => ?_,
      fun y => ?_⟩
    · exact key _ _ ((congrArg (Prod.map h.symm id) (hG x).1).trans
        (Prod.ext (h.symm_apply_apply _) rfl))
    · exact key _ _ ((congrArg (Prod.map h.symm id) (hG (h'.symm y)).2).trans
        (Prod.ext (congrArg h.symm (h'.apply_symm_apply y)) rfl))

/-- The cobordism of a diffeomorphism is equivalent to itself with the closed manifold changed:
`c_h` is the cylinder cobordism `M → M' × [0, 1] ← M'` of `h` and the identity of `M'`. -/
theorem equivalent_mappingCylinder_cylinder [CompactSpace M'] [T2Space M']
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') :
    (mappingCylinder h).Equivalent (cylinder h (Diffeomorph.refl (𝓡 n) M' ∞)) :=
  (equivalent_cylinder_iff _ _ _ _).2
    ⟨h.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞), fun _ => rfl,
      fun y => Prod.ext (h.apply_symm_apply y) rfl⟩

/-! ### Cobordisms that are not equivalent -/

/-- For a discrete closed manifold (a finite set of points) the cobordisms `c_h` and `c_h'` are
equivalent only if `h = h'`: the identifications of the ends matter. -/
theorem equivalent_mappingCylinder_iff_eq [DiscreteTopology M] (h h' : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') :
    (mappingCylinder h).Equivalent (mappingCylinder h') ↔ h = h' := by
  constructor
  · intro he
    rw [mappingCylinder, mappingCylinder, equivalent_cylinder_iff] at he
    obtain ⟨g, h₀, h₁⟩ := he
    refine Diffeomorph.ext fun x => ?_
    have hc : Continuous fun t : I => (g (x, t)).1 :=
      continuous_fst.comp (g.continuous.comp (Continuous.prodMk_right x))
    have h2 : (g (x, 0)).1 = (g (x, 1)).1 := PreconnectedSpace.constant inferInstance hc
    have h3 : g (x, 1) = (h'.symm (h x), 1) :=
      (congrArg (fun z => g (z, 1)) (h.symm_apply_apply x)).symm.trans (h₁ (h x))
    have h4 : x = h'.symm (h x) :=
      (congrArg Prod.fst (h₀ x)).symm.trans (h2.trans (congrArg Prod.fst h3))
    exact ((congrArg h' h4).trans (h'.apply_symm_apply (h x))).symm
  · rintro rfl
    exact equivalent_equivalence.refl _

/-- The closed `0`-manifold with two points. -/
abbrev TwoPoints : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The diffeomorphism of `TwoPoints` that swaps the two points. -/
noncomputable def swap : TwoPoints ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ TwoPoints :=
  Diffeomorph.sumComm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞ (EuclideanSpace ℝ (Fin 0))

/-- The cobordisms of the identity and of the swap of two points have the same manifold and the
same boundary pieces. -/
theorem mappingCylinder_swap_pieces :
    (mappingCylinder swap).W = (mappingCylinder (Diffeomorph.refl (𝓡 0) TwoPoints ∞)).W ∧
      (mappingCylinder swap).V₀ = (mappingCylinder (Diffeomorph.refl (𝓡 0) TwoPoints ∞)).V₀ ∧
      (mappingCylinder swap).V₁ = (mappingCylinder (Diffeomorph.refl (𝓡 0) TwoPoints ∞)).V₁ :=
  ⟨rfl, rfl, (range_prodMk_level _ 1).trans (range_prodMk_level _ 1).symm⟩

/-- The cobordisms of the identity and of the swap of two points are not equivalent. -/
theorem not_equivalent_mappingCylinder_swap :
    ¬ (mappingCylinder (Diffeomorph.refl (𝓡 0) TwoPoints ∞)).Equivalent (mappingCylinder swap) := by
  have : DiscreteTopology TwoPoints := Finite.instDiscreteTopology
  rw [equivalent_mappingCylinder_iff_eq]
  intro h
  have h1 := congrArg (fun f : TwoPoints ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ TwoPoints => f (Sum.inl 0)) h
  exact Sum.inl_ne_inr h1

/-! ### The boundary -/

/-- A cobordism between empty manifolds has empty boundary: it is a closed manifold. -/
theorem boundary_eq_empty_of_isEmpty [IsEmpty M₀] [IsEmpty M₁] (c : SmoothCobordism n M₀ M₁) :
    ((𝓡 n).prod (𝓡∂ 1)).boundary c.W = ∅ := by
  have h₀ : c.V₀ = ∅ := isEmpty_coe_sort.1 c.h₀.isEmpty
  have h₁ : c.V₁ = ∅ := isEmpty_coe_sort.1 c.h₁.isEmpty
  rw [← c.union_eq_boundary, h₀, h₁, union_empty]

/-- The empty type as a manifold of dimension `0`. -/
local instance chartedSpaceEmpty : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty :=
  ChartedSpace.empty _ _

/-- The manifold of a cobordism from the empty `0`-manifold to itself has empty boundary. -/
theorem boundary_eq_empty_of_empty_ends (c : SmoothCobordism 0 Empty Empty) :
    ((𝓡 0).prod (𝓡∂ 1)).boundary c.W = ∅ :=
  boundary_eq_empty_of_isEmpty c

/-- The ends of a cobordism whose manifold has empty boundary are empty. -/
theorem isEmpty_of_boundary_eq_empty (c : SmoothCobordism n M₀ M₁)
    (h : ((𝓡 n).prod (𝓡∂ 1)).boundary c.W = ∅) : IsEmpty M₀ ∧ IsEmpty M₁ := by
  rw [← c.union_eq_boundary, union_empty_iff] at h
  exact ⟨c.h₀.isEmpty_congr.1 (isEmpty_coe_sort.2 h.1),
    c.h₁.isEmpty_congr.1 (isEmpty_coe_sort.2 h.2)⟩

/-- No point of the manifold of a cobordism is identified with a point of `M₀` and with a point
of `M₁`, and every point identified with one of them lies on the boundary. -/
theorem symm_apply_ne_and_mem_boundary (c : SmoothCobordism n M₀ M₁) (x : M₀) (y : M₁) :
    (c.h₀.symm x : c.W) ≠ c.h₁.symm y ∧ (c.h₀.symm x : c.W) ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary c.W ∧
      (c.h₁.symm y : c.W) ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary c.W :=
  ⟨fun h => disjoint_left.1 c.disjoint (c.h₀.symm x).2 (h ▸ (c.h₁.symm y).2),
    c.union_eq_boundary ▸ Or.inl (c.h₀.symm x).2, c.union_eq_boundary ▸ Or.inr (c.h₁.symm y).2⟩

/-! ### The identifications -/

/-- A bijection from a subset `V` onto `M` whose inverse is a topological embedding of
`M` is a homeomorphism from `V` onto `M`. -/
theorem isHomeomorph_of_isEmbedding_symm {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    {V : Set W} (e : V ≃ M) (he : Topology.IsEmbedding fun x => (e.symm x : W)) :
    IsHomeomorph e := by
  have h1 : Topology.IsEmbedding e.symm :=
    (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).1 he
  obtain ⟨H, hH⟩ := isHomeomorph_iff_exists_homeomorph.1
    (isHomeomorph_iff_isEmbedding_surjective.2 ⟨h1, e.symm.surjective⟩)
  have h2 : ⇑e = ⇑H.symm := funext fun v =>
    (H.symm_apply_eq.2 ((congrFun hH (e v)).trans (e.symm_apply_apply v)).symm).symm
  rw [h2]
  exact H.symm.isHomeomorph

/-- The identifications `h₀` and `h₁` of a cobordism are homeomorphisms from the boundary pieces
onto `M₀` and `M₁`. -/
theorem isHomeomorph_h₀_h₁ (c : SmoothCobordism n M₀ M₁) :
    IsHomeomorph c.h₀ ∧ IsHomeomorph c.h₁ :=
  ⟨isHomeomorph_of_isEmbedding_symm c.h₀ c.isSmoothEmbedding_h₀_symm.isEmbedding,
    isHomeomorph_of_isEmbedding_symm c.h₁ c.isSmoothEmbedding_h₁_symm.isEmbedding⟩

/-- For a cobordism from the circle to itself, the inverse of the identification of the incoming
piece with the circle is a continuous map from the circle to the manifold. -/
theorem continuous_h₀_symm_circle (c : SmoothCobordism 1 Circle Circle) :
    Continuous fun x : Circle => (c.h₀.symm x : c.W) :=
  c.isSmoothEmbedding_h₀_symm.isEmbedding.continuous

/-! ### Compact ends and smooth identifications -/

/-- The inverse identifications `h₀⁻¹ : M₀ → W` and `h₁⁻¹ : M₁ → W` have images `V₀` and
`V₁`. -/
theorem range_h₀_symm_h₁_symm (c : SmoothCobordism n M₀ M₁) :
    range (fun x => (c.h₀.symm x : c.W)) = c.V₀ ∧ range (fun y => (c.h₁.symm y : c.W)) = c.V₁ :=
  ⟨ext fun w => ⟨fun ⟨x, hx⟩ => hx ▸ (c.h₀.symm x).2, fun hw => ⟨c.h₀ ⟨w, hw⟩, by simp⟩⟩,
    ext fun w => ⟨fun ⟨y, hy⟩ => hy ▸ (c.h₁.symm y).2, fun hw => ⟨c.h₁ ⟨w, hw⟩, by simp⟩⟩⟩

/-- The two pieces `V₀` and `V₁` of the boundary of a cobordism are closed subsets of `W`: each
is a union of components of the boundary. -/
theorem isClosed_V₀_V₁ (c : SmoothCobordism n M₀ M₁) : IsClosed c.V₀ ∧ IsClosed c.V₁ := by
  obtain ⟨h₀, h₁⟩ := range_h₀_symm_h₁_symm c
  constructor
  · exact isClosed_of_union_range_eq_boundary c.isSmoothEmbedding_h₁_symm.isImmersion
      (by rw [h₁]; exact c.disjoint) (by rw [h₁]; exact c.union_eq_boundary)
  · exact isClosed_of_union_range_eq_boundary c.isSmoothEmbedding_h₀_symm.isImmersion
      (by rw [h₀]; exact c.disjoint.symm)
      (by rw [h₀, union_comm]; exact c.union_eq_boundary)

/-- The ends of a cobordism are compact: only closed manifolds are joined by a cobordism. -/
theorem compactSpace_ends (c : SmoothCobordism n M₀ M₁) : CompactSpace M₀ ∧ CompactSpace M₁ := by
  obtain ⟨h₀, h₁⟩ := range_h₀_symm_h₁_symm c
  obtain ⟨hc₀, hc₁⟩ := isClosed_V₀_V₁ c
  exact ⟨(Topology.IsClosedEmbedding.mk c.isSmoothEmbedding_h₀_symm.isEmbedding
      (by rw [h₀]; exact hc₀)).compactSpace,
    (Topology.IsClosedEmbedding.mk c.isSmoothEmbedding_h₁_symm.isEmbedding
      (by rw [h₁]; exact hc₁)).compactSpace⟩

/-- A manifold that is not compact is not the incoming end of a cobordism. -/
theorem isEmpty_of_noncompactSpace [NoncompactSpace M₀] : IsEmpty (SmoothCobordism n M₀ M₁) :=
  ⟨fun c => not_compactSpace_iff.2 ‹_› (compactSpace_ends c).1⟩

/-- There is no cobordism from the line to the line: the cylinder `ℝ × [0, 1]` is not compact. -/
theorem isEmpty_smoothCobordism_line :
    IsEmpty (SmoothCobordism 1 (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) :=
  isEmpty_of_noncompactSpace

/-- The inverses `h₀⁻¹ : M₀ → W` and `h₁⁻¹ : M₁ → W` of the identifications of a cobordism are
smooth maps. -/
theorem contMDiff_h₀_symm_h₁_symm (c : SmoothCobordism n M₀ M₁) :
    ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ (fun x => (c.h₀.symm x : c.W)) ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) ∞ (fun y => (c.h₁.symm y : c.W)) :=
  ⟨c.isSmoothEmbedding_h₀_symm.contMDiff, c.isSmoothEmbedding_h₁_symm.contMDiff⟩

/-- If the manifold of a cobordism is, by a diffeomorphism `φ`, a cylinder `N × [0, 1]` on which
the outgoing identification reads `h₁⁻¹ y = (k y, t)`, then `k` is smooth: a homeomorphism `k`
that is not smooth gives no cobordism. -/
theorem contMDiff_of_h₁_symm_eq {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (c : SmoothCobordism n M₀ M₁)
    (φ : c.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ (N × I)) (k : M₁ → N) (t : I)
    (hk : ∀ y, φ (c.h₁.symm y) = (k y, t)) : ContMDiff (𝓡 n) (𝓡 n) ∞ k := by
  have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ fun y => (φ (c.h₁.symm y)).1 :=
    contMDiff_fst.comp (φ.contMDiff.comp c.isSmoothEmbedding_h₁_symm.contMDiff)
  exact h1.congr fun y => by rw [hk y]

/-! ### Oriented cobordisms -/

open ClosedOrientedManifold in
/-- The cobordism underlying an oriented cobordism between closed oriented manifolds: the
boundary pieces are the images of the two inclusions, identified with the ends by the inverses of
the inclusions. -/
noncomputable def ofOriented {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) :
    SmoothCobordism n Y₀ Y₁ :=
  ofEmbeddings W.W W.inclIn W.inclOut W.isSmoothEmbedding_inclIn W.isSmoothEmbedding_inclOut
    W.disjoint_range W.range_union

open ClosedOrientedManifold in
/-- The cobordisms underlying two oriented cobordisms are equivalent exactly when a
diffeomorphism commutes with the inclusions of the ends: the relation
`ClosedOrientedManifold.Cobordism.Diffeomorphic` without its clause on orientations. -/
theorem equivalent_ofOriented_iff {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W W' : Cobordism Y₀ Y₁) :
    (ofOriented W).Equivalent (ofOriented W') ↔
      ∃ φ : W.W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ W'.W,
        φ ∘ W.inclIn = W'.inclIn ∧ φ ∘ W.inclOut = W'.inclOut :=
  (equivalent_iff_exists_apply_symm (ofOriented W) (ofOriented W')).trans
    (exists_congr fun _ => and_congr funext_iff.symm funext_iff.symm)

open ClosedOrientedManifold in
/-- Oriented cobordisms that are diffeomorphic relative to the ends have equivalent underlying
cobordisms. -/
theorem equivalent_ofOriented_of_diffeomorphic {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    {W W' : Cobordism Y₀ Y₁} (h : W.Diffeomorphic W') :
    (ofOriented W).Equivalent (ofOriented W') :=
  (equivalent_ofOriented_iff W W').2 (h.imp fun _ hφ => hφ.2)

end SmoothCobordismSanity

end Manifold
