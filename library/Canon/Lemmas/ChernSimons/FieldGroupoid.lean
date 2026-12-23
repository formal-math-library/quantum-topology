/-
Composition and inversion of maps of fields.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.ChernSimons.FieldDecomposition
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# Maps and isomorphisms of fields

The isomorphisms of fields compose and are inverted, a map of fields is an isomorphism exactly
when its base map is onto, and the bundles of the parts of a disjoint union fill the bundle of
the union.

## Main definitions

* `ChernSimons.SurfaceField.Iso.refl`, `ChernSimons.SurfaceField.Iso.trans`,
  `ChernSimons.SurfaceField.Iso.toHom`, and their analogues for `ThreeManifoldField`.

## Main results

* `ChernSimons.SurfaceField.Iso.exists_inverse`, `ChernSimons.SurfaceField.Hom.exists_iso_iff`
* `ChernSimons.SurfaceField.IsUnion.bijective_map`
* `ChernSimons.ThreeManifoldField.Iso.exists_inverse`,
  `ChernSimons.ThreeManifoldField.Hom.exists_iso_iff`
* `ChernSimons.ThreeManifoldField.bijective_map_of_isCompl`
-/

open Bundle MulOpposite Set Manifold Function
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {G : Type} [TopologicalSpace G] [Group G]
  {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  {Y' : Type} [TopologicalSpace Y'] {Q' : PrincipalBundle.{0} G Y'}
  {Y'' : Type} [TopologicalSpace Y''] {Q'' : PrincipalBundle.{0} G Y''}
  {ψ : Q'.E → Q.E} {φ : Q''.E → Q.E} {b : Y' → Y} {c : Y'' → Y}

/-- An equivariant map over an injective map of the bases is injective. -/
theorem injective_of_proj (hψ : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    (hb : ∀ p, Q.proj (ψ p) = b (Q'.proj p)) (hinj : Injective b) : Injective ψ := fun p p' h =>
  eq_of_map_eq hψ (hinj ((hb p).symm.trans ((congrArg Q.proj h).trans (hb p')))) h

/-- Every point over the image of the map of the bases is in the image of an equivariant map. -/
theorem mem_range_of_proj (hψ : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    (hb : ∀ p, Q.proj (ψ p) = b (Q'.proj p)) {q : Q.E} (hq : Q.proj q ∈ range b) :
    q ∈ range ψ := by
  obtain ⟨y, hy⟩ := hq
  obtain ⟨p, rfl⟩ := Q'.surjective_proj y
  obtain ⟨g, hg⟩ := Q.exists_smul_eq ((hb p).trans hy)
  exact ⟨op g • p, (hψ g p).trans hg⟩

/-- Two equivariant maps over injective maps of the bases with complementary images are
together a bijection of the total spaces. -/
theorem bijective_sumElim_of_proj (hψ : ∀ (g : G) p, ψ (op g • p) = op g • ψ p)
    (hb : ∀ p, Q.proj (ψ p) = b (Q'.proj p)) (hbi : Injective b)
    (hφ : ∀ (g : G) p, φ (op g • p) = op g • φ p)
    (hc : ∀ p, Q.proj (φ p) = c (Q''.proj p)) (hci : Injective c)
    (h : IsCompl (range b) (range c)) : Bijective (Sum.elim ψ φ) := by
  refine ⟨(injective_of_proj hψ hb hbi).sumElim (injective_of_proj hφ hc hci) fun p p' hp => ?_,
    fun q => ?_⟩
  · exact Set.disjoint_left.1 h.disjoint ⟨_, (hb p).symm⟩
      ⟨_, (hc p').symm.trans (congrArg Q.proj hp.symm)⟩
  · rcases h.codisjoint.top_le (mem_univ (Q.proj q)) with hq | hq
    · obtain ⟨p, hp⟩ := mem_range_of_proj hψ hb hq
      exact ⟨.inl p, hp⟩
    · obtain ⟨p, hp⟩ := mem_range_of_proj hφ hc hq
      exact ⟨.inr p, hp⟩

end PrincipalBundle

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace SurfaceField

variable {S S' S'' S₁ S₂ : SurfaceField I G}

/-- The identity isomorphism of a field. -/
def Iso.refl (S : SurfaceField I G) : Iso S S where
  base := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  preserves := Orientation.Preserves.id _
  map := id
  mem_connectionMaps := ⟨contMDiff_id, fun _ _ => rfl, fun q => by
    rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _⟩
  proj_map _ := rfl

/-- The composite of two isomorphisms of fields. -/
def Iso.trans (h : Iso S'' S') (k : Iso S' S) : Iso S'' S where
  base := h.base.trans k.base
  preserves := k.preserves.comp h.preserves (k.base.mdifferentiable (by simp))
    (h.base.mdifferentiable (by simp))
  map := k.map ∘ h.map
  mem_connectionMaps :=
    PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
  proj_map q := (k.proj_map _).trans (congrArg k.base (h.proj_map q))

/-- The map of fields underlying an isomorphism. -/
def Iso.toHom (h : Iso S' S) : Hom S' S where
  base := h.base
  contMDiff_base := h.base.contMDiff
  injective_base := h.base.injective
  preserves := h.preserves
  map := h.map
  mem_connectionMaps := h.mem_connectionMaps
  proj_map := h.proj_map

/-- Every isomorphism of fields has an inverse. -/
theorem Iso.exists_inverse (h : Iso S' S) :
    ∃ k : Iso S S', k.base = h.base.symm ∧ (∀ q, k.map (h.map q) = q) ∧
      ∀ q, h.map (k.map q) = q := by
  obtain ⟨χ, hχ, hχg, hχψ, hψχ⟩ := S.isSmooth.exists_inverse S'.isSmooth
    h.mem_connectionMaps.1 h.mem_connectionMaps.2.1 h.base h.proj_map
  refine ⟨{ base := h.base.symm
            preserves := h.preserves.of_inverse h.base.apply_symm_apply
              (h.base.mdifferentiable (by simp)) (h.base.symm.mdifferentiable (by simp))
            map := χ
            mem_connectionMaps := ⟨hχ, hχg, fun q => ?_⟩
            proj_map := fun q => ?_ }, rfl, hχψ, hψχ⟩
  · rw [← h.mem_connectionMaps.2.2 (χ q)]
    exact PrincipalBundle.comp_mfderiv_inverse (h.mem_connectionMaps.1.mdifferentiable (by simp))
      (hχ.mdifferentiable (by simp)) hψχ S.connection q
  · exact h.base.injective ((h.proj_map (χ q)).symm.trans
      ((congrArg _ (hψχ q)).trans (h.base.apply_symm_apply _).symm))

/-- The map of bundles of a map of fields is injective. -/
theorem Hom.injective_map (h : Hom S' S) : Injective h.map :=
  PrincipalBundle.injective_of_proj h.mem_connectionMaps.2.1 h.proj_map h.injective_base

/-- A map of fields is an isomorphism exactly when its map of surfaces is onto. -/
theorem Hom.exists_iso_iff (h : Hom S' S) :
    (∃ k : Iso S' S, ⇑k.base = h.base ∧ k.map = h.map) ↔ Surjective h.base := by
  refine ⟨fun ⟨k, hk, _⟩ => hk ▸ k.base.surjective, fun hs => ?_⟩
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h.base := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2))
      (.of_forall fun _ => h.contMDiff_base.contMDiffAt) (h.preserves x).bijective_mfderiv
  exact ⟨{ base := hd.diffeomorphOfBijective ⟨h.injective_base, hs⟩
           preserves := h.preserves
           map := h.map
           mem_connectionMaps := h.mem_connectionMaps
           proj_map := h.proj_map }, rfl, rfl⟩

/-- The bundles of the parts of a disjoint union fill the bundle of the union. -/
theorem IsUnion.bijective_map {h₁ : Hom S₁ S} {h₂ : Hom S₂ S} (h : IsUnion h₁ h₂) :
    Bijective (Sum.elim h₁.map h₂.map) :=
  PrincipalBundle.bijective_sumElim_of_proj h₁.mem_connectionMaps.2.1 h₁.proj_map
    h₁.injective_base h₂.mem_connectionMaps.2.1 h₂.proj_map h₂.injective_base h

end SurfaceField

namespace ThreeManifoldField

variable {W W' W'' W₁ W₂ : ThreeManifoldField I G}

/-- The identity isomorphism of a field. -/
def Iso.refl (W : ThreeManifoldField I G) : Iso W W where
  base := Diffeomorph.refl (𝓡∂ 3) W.carrier ∞
  preserves := Orientation.Preserves.id _
  map := id
  mem_connectionMaps := ⟨contMDiff_id, fun _ _ => rfl, fun q => by
    rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _⟩
  proj_map _ := rfl
  boundary := SurfaceField.Iso.refl W.boundary
  incl_boundary := rfl
  restriction_boundary := rfl

/-- The composite of two isomorphisms of fields. -/
def Iso.trans (h : Iso W'' W') (k : Iso W' W) : Iso W'' W where
  base := h.base.trans k.base
  preserves := k.preserves.comp h.preserves (k.base.mdifferentiable (by simp))
    (h.base.mdifferentiable (by simp))
  map := k.map ∘ h.map
  mem_connectionMaps :=
    PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
  proj_map q := (k.proj_map _).trans (congrArg k.base (h.proj_map q))
  boundary := h.boundary.trans k.boundary
  incl_boundary := funext fun y => (congrFun k.incl_boundary (h.boundary.base y)).trans
    (congrArg k.base (congrFun h.incl_boundary y))
  restriction_boundary := funext fun q => (congrFun k.restriction_boundary (h.boundary.map q)).trans
    (congrArg k.map (congrFun h.restriction_boundary q))

/-- The map of fields underlying an isomorphism. -/
def Iso.toHom (h : Iso W' W) : Hom W' W where
  base := h.base
  contMDiff_base := h.base.contMDiff
  injective_base := h.base.injective
  preserves := h.preserves
  map := h.map
  mem_connectionMaps := h.mem_connectionMaps
  proj_map := h.proj_map
  boundary := h.boundary.toHom
  incl_boundary := h.incl_boundary
  restriction_boundary := h.restriction_boundary

/-- Every isomorphism of fields has an inverse. -/
theorem Iso.exists_inverse (h : Iso W' W) :
    ∃ k : Iso W W', k.base = h.base.symm ∧ (∀ q, k.map (h.map q) = q) ∧
      ∀ q, h.map (k.map q) = q := by
  obtain ⟨χ, hχ, hχg, hχψ, hψχ⟩ := W.isSmooth.exists_inverse W'.isSmooth
    h.mem_connectionMaps.1 h.mem_connectionMaps.2.1 h.base h.proj_map
  obtain ⟨kb, hkb, -, hkb'⟩ := h.boundary.exists_inverse
  refine ⟨{ base := h.base.symm
            preserves := h.preserves.of_inverse h.base.apply_symm_apply
              (h.base.mdifferentiable (by simp)) (h.base.symm.mdifferentiable (by simp))
            map := χ
            mem_connectionMaps := ⟨hχ, hχg, fun q => ?_⟩
            proj_map := fun q => ?_
            boundary := kb
            incl_boundary := funext fun y => ?_
            restriction_boundary := funext fun q => ?_ }, rfl, hχψ, hψχ⟩
  · rw [← h.mem_connectionMaps.2.2 (χ q)]
    exact PrincipalBundle.comp_mfderiv_inverse (h.mem_connectionMaps.1.mdifferentiable (by simp))
      (hχ.mdifferentiable (by simp)) hψχ W.connection q
  · exact h.base.injective ((h.proj_map (χ q)).symm.trans
      ((congrArg _ (hψχ q)).trans (h.base.apply_symm_apply _).symm))
  · refine h.base.injective ((congrFun h.incl_boundary (kb.base y)).symm.trans
      (.trans ?_ (h.base.apply_symm_apply (W.incl y)).symm))
    rw [hkb, comp_apply, h.boundary.base.apply_symm_apply]
  · apply PrincipalBundle.injective_of_proj h.mem_connectionMaps.2.1 h.proj_map h.base.injective
    rw [comp_apply, comp_apply, hψχ]
    exact (congrFun h.restriction_boundary (kb.map q)).symm.trans
      (congrArg W.restriction (hkb' q))

/-- The map of bundles of a map of fields is injective. -/
theorem Hom.injective_map (h : Hom W' W) : Injective h.map :=
  PrincipalBundle.injective_of_proj h.mem_connectionMaps.2.1 h.proj_map h.injective_base

/-- A map of fields over a map onto the manifold is over a map onto the boundary. -/
theorem Hom.surjective_boundary_base (h : Hom W' W) (hs : Surjective h.base) :
    Surjective h.boundary.base := fun y => by
  have hd := h.preserves.isLocalDiffeomorph_halfSpace h.contMDiff_base
    fun _ => h.base_mem_boundary
  have hy : W.incl y ∈ h.base '' (𝓡∂ 3).boundary W'.carrier := by
    rw [hd.image_boundary (by simp) hs, ← W.isBoundary.2.2.1]
    exact mem_range_self y
  rw [← W'.isBoundary.2.2.1] at hy
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hy
  exact ⟨x, W.isBoundary.2.1.injective ((congrFun h.incl_boundary x).trans hx)⟩

/-- A map of fields is an isomorphism exactly when its map of manifolds is onto. -/
theorem Hom.exists_iso_iff (h : Hom W' W) :
    (∃ k : Iso W' W, ⇑k.base = h.base ∧ k.map = h.map) ↔ Surjective h.base := by
  refine ⟨fun ⟨k, hk, _⟩ => hk ▸ k.base.surjective, fun hs => ?_⟩
  obtain ⟨kb, hkb, hkb'⟩ := h.boundary.exists_iso_iff.2 (h.surjective_boundary_base hs)
  exact ⟨{ base := (h.preserves.isLocalDiffeomorph_halfSpace h.contMDiff_base
             fun _ => h.base_mem_boundary).diffeomorphOfBijective ⟨h.injective_base, hs⟩
           preserves := h.preserves
           map := h.map
           mem_connectionMaps := h.mem_connectionMaps
           proj_map := h.proj_map
           boundary := kb
           incl_boundary := (congrArg (W.incl ∘ ·) hkb).trans h.incl_boundary
           restriction_boundary :=
               (congrArg (W.restriction ∘ ·) hkb').trans h.restriction_boundary },
    rfl, rfl⟩

/-- The bundles of the parts of a disjoint union fill the bundle of the union. -/
theorem bijective_map_of_isCompl {h₁ : Hom W₁ W} {h₂ : Hom W₂ W}
    (h : IsCompl (range h₁.base) (range h₂.base)) : Bijective (Sum.elim h₁.map h₂.map) :=
  PrincipalBundle.bijective_sumElim_of_proj h₁.mem_connectionMaps.2.1 h₁.proj_map
    h₁.injective_base h₂.mem_connectionMaps.2.1 h₂.proj_map h₂.injective_base h

end ThreeManifoldField

end ChernSimons
