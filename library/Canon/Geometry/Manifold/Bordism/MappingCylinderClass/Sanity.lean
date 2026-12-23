import Canon.Geometry.Manifold.Bordism.MappingCylinderClass
import Canon.Geometry.Manifold.Bordism.SmoothCobordism.Sanity
import Canon.Geometry.Manifold.Bordism.DisjointUnion

/-!
# Tests for the cobordism of a diffeomorphism

`Manifold.SmoothCobordism.mappingCylinderClass h` is the class `c_h` of a diffeomorphism
`h : M → M'`.  The tests are:

* the class is the equivalence class of the cylinder
  `(M × [0, 1]; M × {0}, M × {1}; p₀, h₁)`, the helper `mappingCylinder h` of the tests of
  `Manifold.SmoothCobordism`: it contains the cylinder, it consists of the cobordisms
  equivalent to it, and any two of its members are equivalent;
* membership in terms of the boundary pieces and the identifications themselves: the
  diffeomorphism from `M × [0, 1]` carries `M × {0}` onto `V₀` and `M × {1}` onto `V₁`, and
  `h₀ (g (x, 0)) = x`, `h₁ (g (x, 1)) = h x`;
* the classes of `h` and `h'` are equal exactly when `h` and `h'` are pseudo-isotopic;
* the identity: every cylinder `S × [0, 1]` with both ends identified with `M` by the same
  diffeomorphism lies in the class of the identity of `M`, and a cylinder with ends identified by
  `a` and `b` lies in the class of `b⁻¹ ∘ a`;
* the twist of `Σ ⊔ Σ'`, and the class of the twist of two circles, which is not the class of
  the identity;
* a manifold that is not compact has empty classes;
* the link with `ClosedOrientedManifold.Cobordism.IsMappingCylinderFun` for oriented cobordisms.
-/

namespace Manifold

namespace MappingCylinderClassSanity

open Set SmoothCobordism SmoothCobordismSanity
open scoped Manifold ContDiff unitInterval

universe u

variable {n : ℕ} {M M' : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']

/-! ### The class of the cylinder -/

/-- A cobordism lies in the class `c_h` exactly when it is equivalent to the cylinder
`(M × [0, 1]; M × {0}, M × {1}; p₀, h₁)`. -/
theorem mem_mappingCylinderClass_iff_equivalent [CompactSpace M] [T2Space M]
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') (c : SmoothCobordism n M M') :
    c ∈ mappingCylinderClass h ↔ (mappingCylinder h).Equivalent c := by
  rw [equivalent_iff_exists_apply_symm]
  refine exists_congr fun g => ⟨fun hg => ⟨fun x => (hg x).1, fun y => ?_⟩,
    fun hg x => ⟨hg.1 x, ?_⟩⟩
  · exact ((hg (h.symm y)).2).trans (congrArg (fun z => (c.h₁.symm z : c.W))
      (h.apply_symm_apply y))
  · exact (congrArg (fun z => g (z, 1)) (h.symm_apply_apply x)).symm.trans (hg.2 (h x))

/-- The cylinder `(M × [0, 1]; M × {0}, M × {1}; p₀, h₁)` lies in the class `c_h`. -/
theorem mappingCylinder_mem_mappingCylinderClass [CompactSpace M] [T2Space M]
    (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') : mappingCylinder h ∈ mappingCylinderClass h :=
  (mem_mappingCylinderClass_iff_equivalent h _).2 (equivalent_equivalence.refl _)

/-- The class `c_h` is a class of the equivalence of cobordisms: given one member, the members
are the cobordisms equivalent to it. -/
theorem mem_mappingCylinderClass_iff_of_mem (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M')
    {c c' : SmoothCobordism n M M'} (hc : c ∈ mappingCylinderClass h) :
    c' ∈ mappingCylinderClass h ↔ c.Equivalent c' := by
  obtain ⟨g, hg⟩ := hc
  rw [equivalent_iff_exists_apply_symm]
  constructor
  · rintro ⟨g', hg'⟩
    refine ⟨g.symm.trans g', fun x => ?_, fun y => ?_⟩
    · have h1 : g.symm (c.h₀.symm x) = (x, 0) :=
        (congrArg g.symm (hg x).1).symm.trans (g.symm_apply_apply _)
      exact (congrArg g' h1).trans (hg' x).1
    · have h2 : g (h.symm y, 1) = c.h₁.symm y :=
        (hg (h.symm y)).2.trans (congrArg (fun z => (c.h₁.symm z : c.W)) (h.apply_symm_apply y))
      have h1 : g.symm (c.h₁.symm y) = (h.symm y, 1) :=
        (congrArg g.symm h2).symm.trans (g.symm_apply_apply _)
      exact (congrArg g' h1).trans (((hg' (h.symm y)).2).trans
        (congrArg (fun z => (c'.h₁.symm z : c'.W)) (h.apply_symm_apply y)))
  · rintro ⟨f, hf₀, hf₁⟩
    exact ⟨g.trans f, fun x => ⟨(congrArg f (hg x).1).trans (hf₀ x),
      (congrArg f (hg x).2).trans (hf₁ (h x))⟩⟩

/-- Membership in `c_h` through the boundary pieces and the identifications `h₀`, `h₁`: a
diffeomorphism `g : M × [0, 1] → W` carries `M × {0}` onto `V₀` and `M × {1}` onto `V₁`, with
`h₀ (g (x, 0)) = x` and `h₁ (g (x, 1)) = h x`. -/
theorem mem_mappingCylinderClass_iff_image (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M')
    (c : SmoothCobordism n M M') :
    c ∈ mappingCylinderClass h ↔
      ∃ g : (M × I) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), (𝓡 n).prod (𝓡∂ 1)⟯ c.W,
        (g '' (univ ×ˢ {0}) = c.V₀ ∧ ∀ (x : M) (hx : g (x, 0) ∈ c.V₀), c.h₀ ⟨g (x, 0), hx⟩ = x) ∧
        (g '' (univ ×ˢ {1}) = c.V₁ ∧
          ∀ (x : M) (hx : g (x, 1) ∈ c.V₁), c.h₁ ⟨g (x, 1), hx⟩ = h x) := by
  refine exists_congr fun g => ⟨fun hg => ⟨⟨?_, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩,
    fun hg x => ⟨?_, ?_⟩⟩
  · ext w
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [show t = 0 from ht, (hg x).1]
      exact (c.h₀.symm x).2
    · intro hw
      refine ⟨(c.h₀ ⟨w, hw⟩, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [(hg _).1, Equiv.symm_apply_apply]
  · exact c.h₀.eq_symm_apply.1 (Subtype.ext (hg x).1)
  · ext w
    constructor
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [show t = 1 from ht, (hg x).2]
      exact (c.h₁.symm (h x)).2
    · intro hw
      refine ⟨(h.symm (c.h₁ ⟨w, hw⟩), 1), ⟨mem_univ _, rfl⟩, ?_⟩
      rw [(hg _).2, h.apply_symm_apply, Equiv.symm_apply_apply]
  · exact c.h₁.eq_symm_apply.1 (Subtype.ext (hg x).2)
  · have hx : g (x, 0) ∈ c.V₀ := hg.1.1 ▸ mem_image_of_mem g ⟨mem_univ _, rfl⟩
    exact congrArg Subtype.val (c.h₀.eq_symm_apply.2 (hg.1.2 x hx))
  · have hx : g (x, 1) ∈ c.V₁ := hg.2.1 ▸ mem_image_of_mem g ⟨mem_univ _, rfl⟩
    exact congrArg Subtype.val (c.h₁.eq_symm_apply.2 (hg.2.2 x hx))

/-! ### Pseudo-isotopy -/

/-- The classes `c_h` and `c_h'` of two diffeomorphisms `h, h' : M → M'` of closed manifolds are
equal exactly when `h` and `h'` are pseudo-isotopic. -/
theorem mappingCylinderClass_eq_iff_pseudoIsotopic [CompactSpace M] [T2Space M]
    (h h' : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M') :
    mappingCylinderClass h = mappingCylinderClass h' ↔ h.PseudoIsotopic h' := by
  rw [← equivalent_mappingCylinder_iff_pseudoIsotopic]
  constructor
  · intro he
    exact (mem_mappingCylinderClass_iff_equivalent h _).1
      (he ▸ mappingCylinder_mem_mappingCylinderClass h')
  · intro he
    ext c
    rw [mem_mappingCylinderClass_iff_equivalent, mem_mappingCylinderClass_iff_equivalent]
    exact ⟨fun hc => equivalent_equivalence.trans (equivalent_equivalence.symm he) hc,
      fun hc => equivalent_equivalence.trans he hc⟩

/-! ### Cylinders and the identity -/

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [CompactSpace S] [T2Space S]

/-- The cylinder cobordism `M → S × [0, 1] ← M'` of diffeomorphisms `a : M → S` and
`b : M' → S` lies in the class of the diffeomorphism `b⁻¹ ∘ a : M → M'`. -/
theorem cylinder_mem_mappingCylinderClass (a : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S)
    (b : M' ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) : cylinder a b ∈ mappingCylinderClass (a.trans b.symm) :=
  ⟨a.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞), fun x => ⟨rfl,
    Prod.ext (b.apply_symm_apply (a x)).symm rfl⟩⟩

/-- A product cylinder `S × [0, 1]` whose two ends are identified with `M` by the same
diffeomorphism lies in the class of the identity of `M`. -/
theorem cylinder_self_mem_mappingCylinderClass_refl (a : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) :
    cylinder a a ∈ mappingCylinderClass (Diffeomorph.refl (𝓡 n) M ∞) :=
  ⟨a.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞), fun _ => ⟨rfl, rfl⟩⟩

/-- The product cylinder over the circle, with both ends identified with the circle by the
identity, lies in the class of the identity of the circle. -/
theorem cylinder_circle_mem_mappingCylinderClass_refl :
    cylinder (Diffeomorph.refl (𝓡 1) Circle ∞) (Diffeomorph.refl (𝓡 1) Circle ∞) ∈
      mappingCylinderClass (Diffeomorph.refl (𝓡 1) Circle ∞) :=
  cylinder_self_mem_mappingCylinderClass_refl _

/-! ### The twist -/

/-- In a cylinder over a disjoint union, a path from the level `0` to the level `1` that
is the image of a vertical segment stays in one summand. -/
theorem isLeft_eq_of_continuous {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (f : I → (A ⊕ B) × X) (hf : Continuous f) :
    (f 0).1.isLeft = (f 1).1.isLeft := by
  have hc : Continuous fun t : I => (f t).1.isLeft :=
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : A ⊕ B → Bool)).comp (continuous_fst.comp hf)
  exact PreconnectedSpace.constant inferInstance hc

/-- The twist of `M ⊔ M'`: the cylinder over `M' ⊔ M` whose end at `0` is identified with
`M ⊔ M'` by the swap of the two summands, and whose end at `1` is identified with `M' ⊔ M` by
the identity, lies in the class of the twist diffeomorphism `M ⊔ M' → M' ⊔ M`. -/
theorem cylinder_sumComm_mem_mappingCylinderClass [CompactSpace M] [T2Space M] [CompactSpace M']
    [T2Space M'] :
    cylinder (Diffeomorph.sumComm (𝓡 n) M ∞ M') (Diffeomorph.refl (𝓡 n) (M' ⊕ M) ∞) ∈
      mappingCylinderClass (Diffeomorph.sumComm (𝓡 n) M ∞ M') :=
  ⟨(Diffeomorph.sumComm (𝓡 n) M ∞ M').prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞),
    fun _ => ⟨rfl, rfl⟩⟩

/-- The cylinder of the twist of `M ⊔ M`, for `M` not empty, does not lie in the class of the
identity of `M ⊔ M`. -/
theorem mappingCylinder_sumComm_notMem [CompactSpace M] [T2Space M] [Nonempty M] :
    mappingCylinder (Diffeomorph.sumComm (𝓡 n) M ∞ M) ∉
      mappingCylinderClass (Diffeomorph.refl (𝓡 n) (M ⊕ M) ∞) := by
  rintro ⟨g, hg⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 := isLeft_eq_of_continuous (fun t : I => g (Sum.inl m, t))
    (g.continuous.comp (Continuous.prodMk_right (Sum.inl m)))
  simp only [(hg (Sum.inl m)).1, (hg (Sum.inl m)).2] at h1
  exact Bool.noConfusion h1

/-- The class of the twist of two circles is not the class of the identity. -/
theorem mappingCylinderClass_sumComm_circle_ne :
    mappingCylinderClass (Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle) ≠
      mappingCylinderClass (Diffeomorph.refl (𝓡 1) (Circle ⊕ Circle) ∞) :=
  fun h => mappingCylinder_sumComm_notMem
    (h ▸ mappingCylinder_mem_mappingCylinderClass (Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle))

/-- The twist of two circles is not pseudo-isotopic to the identity. -/
theorem not_pseudoIsotopic_sumComm_circle :
    ¬ (Diffeomorph.sumComm (𝓡 1) Circle ∞ Circle).PseudoIsotopic
      (Diffeomorph.refl (𝓡 1) (Circle ⊕ Circle) ∞) :=
  fun h => mappingCylinderClass_sumComm_circle_ne
    ((mappingCylinderClass_eq_iff_pseudoIsotopic _ _).2 h)

/-! ### Manifolds that are not compact -/

/-- For a manifold `M` that is not compact the class `c_h` is empty: no cobordism has a manifold
diffeomorphic to `M × [0, 1]`. -/
theorem mappingCylinderClass_eq_empty_of_not_compactSpace (h : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ M')
    (hM : ¬ CompactSpace M) : mappingCylinderClass h = ∅ := by
  refine eq_empty_of_forall_notMem fun c hc => hM ?_
  obtain ⟨g, -⟩ := hc
  have h1 : CompactSpace (M × I) := g.toHomeomorph.symm.compactSpace
  refine ⟨?_⟩
  have h2 : IsCompact (Prod.fst '' (univ : Set (M × I))) := isCompact_univ.image continuous_fst
  rwa [image_univ, range_eq_univ.2 Prod.fst_surjective] at h2

/-- The classes of the diffeomorphisms of the line are empty. -/
theorem mappingCylinderClass_line_eq_empty
    (h : EuclideanSpace ℝ (Fin 1) ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ EuclideanSpace ℝ (Fin 1)) :
    mappingCylinderClass h = ∅ :=
  mappingCylinderClass_eq_empty_of_not_compactSpace h fun _ =>
    (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 1))).noncompact_univ isCompact_univ

/-! ### Oriented cobordisms -/

open ClosedOrientedManifold in
/-- An oriented cobordism is a cylinder of the diffeomorphism `φ` in the sense of
`ClosedOrientedManifold.Cobordism.IsMappingCylinderFun` exactly when the cobordism underlying
it lies in the class `c_φ`. -/
theorem isMappingCylinderFun_iff_mem {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁)
    (φ : Y₀ ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Y₁) :
    W.IsMappingCylinderFun φ ↔ ofOriented W ∈ mappingCylinderClass φ :=
  exists_congr fun _ => forall_and.symm

end MappingCylinderClassSanity

end Manifold
