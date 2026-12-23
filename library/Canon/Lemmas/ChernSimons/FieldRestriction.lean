/-
Maps of fields: composition, the induced map over the boundary, and reversal.
-/
import Canon.Lemmas.ChernSimons.ConnectionPullback
import Canon.Lemmas.ChernSimons.FieldGroupoid
import Canon.Lemmas.Manifold.BoundaryLift
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer

/-!
# The map induced over the boundary

Maps of fields compose.  A bundle map over an orientation preserving diffeomorphism of
three-manifolds that pulls the connection back restricts in one way to the boundary fields, so it
is an isomorphism of fields, and this isomorphism is determined by it.

## Main results

* `ChernSimons.SurfaceField.Hom.comp`, `ChernSimons.ThreeManifoldField.Hom.comp`
* `ChernSimons.SurfaceField.Iso.reverse_bijective`
* `ChernSimons.ThreeManifoldField.exists_lift`: maps into the boundary field.
* `ChernSimons.ThreeManifoldField.existsUnique_iso_of_map`: the induced map over the boundary.
-/

open Bundle MulOpposite Set Manifold Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

namespace SurfaceField

variable {S S' S'' : SurfaceField I G}

/-- The composite of two maps of fields on surfaces. -/
def Hom.comp (k : Hom S' S) (h : Hom S'' S') : Hom S'' S where
  base := k.base ∘ h.base
  contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
  injective_base := k.injective_base.comp h.injective_base
  preserves := k.preserves.comp h.preserves (k.contMDiff_base.mdifferentiable (by simp))
    (h.contMDiff_base.mdifferentiable (by simp))
  map := k.map ∘ h.map
  mem_connectionMaps :=
    PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
  proj_map q := (k.proj_map _).trans (congrArg k.base (h.proj_map q))

/-- An isomorphism of fields is determined by its two maps. -/
theorem Iso.ext' {h k : Iso S' S} (hb : h.base = k.base) (hm : h.map = k.map) : h = k := by
  cases h
  cases k
  cases hb
  cases hm
  rfl

/-- Every isomorphism of two reversed fields is the reversal of exactly one isomorphism. -/
theorem Iso.reverse_bijective : Bijective (Iso.reverse : Iso S' S → Iso S'.reverse S.reverse) := by
  refine ⟨fun h k e => Iso.ext' (congrArg (fun m : Iso S'.reverse S.reverse => m.base) e)
    (congrArg (fun m : Iso S'.reverse S.reverse => m.map) e), fun k => ⟨⟨k.base, ?_, k.map,
      k.mem_connectionMaps, k.proj_map⟩, Iso.ext' rfl rfl⟩⟩
  exact Orientation.preserves_neg_neg_iff.1 k.preserves

end SurfaceField

namespace ThreeManifoldField

variable {W W' W'' : ThreeManifoldField I G}

/-- The composite of two maps of fields on three-manifolds. -/
def Hom.comp (k : Hom W' W) (h : Hom W'' W') : Hom W'' W where
  base := k.base ∘ h.base
  contMDiff_base := k.contMDiff_base.comp h.contMDiff_base
  injective_base := k.injective_base.comp h.injective_base
  preserves := k.preserves.comp h.preserves (k.contMDiff_base.mdifferentiable (by simp))
    (h.contMDiff_base.mdifferentiable (by simp))
  map := k.map ∘ h.map
  mem_connectionMaps :=
    PrincipalBundle.comp_mem_connectionMaps k.mem_connectionMaps h.mem_connectionMaps
  proj_map q := (k.proj_map _).trans (congrArg k.base (h.proj_map q))
  boundary := k.boundary.comp h.boundary
  incl_boundary := funext fun y => (congrFun k.incl_boundary (h.boundary.base y)).trans
    (congrArg k.base (congrFun h.incl_boundary y))
  restriction_boundary := funext fun q =>
    (congrFun k.restriction_boundary (h.boundary.map q)).trans
      (congrArg k.map (congrFun h.restriction_boundary q))

/-- The map that places the boundary bundle in the bundle is injective. -/
theorem injective_restriction (W : ThreeManifoldField I G) : Injective W.restriction :=
  PrincipalBundle.injective_of_proj W.mem_connectionMaps.2.1 W.proj_restriction
    W.isBoundary.2.1.injective

/-- A bundle map into `W` over a map into the boundary factors through a bundle map into the
boundary field, which pulls the boundary connection back to the same form. -/
theorem exists_lift {S : SurfaceField I G} {b : S.surface.carrier → W.boundary.surface.carrier}
    (hb : ContMDiff (𝓡 2) (𝓡 2) ∞ b) {ψ : S.bundle.E → W.bundle.E}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps W.connection S.connection)
    (hp : ∀ q, W.bundle.proj (ψ q) = W.incl (b (S.bundle.proj q))) :
    ∃ β : S.bundle.E → W.boundary.bundle.E,
      β ∈ PrincipalBundle.connectionMaps W.boundary.connection S.connection ∧
        (∀ q, W.boundary.bundle.proj (β q) = b (S.bundle.proj q)) ∧
        W.restriction ∘ β = ψ :=
  PrincipalBundle.exists_lift_connectionMaps W.isSmooth W.boundary.isSmooth S.isSmooth
    W.mem_connectionMaps W.proj_restriction hψ hb hp

/-- A bundle map over an orientation preserving diffeomorphism that pulls the connection back
is an isomorphism of fields in exactly one way: the map over the boundary is induced. -/
theorem existsUnique_iso_of_map (f : W'.carrier ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ W.carrier)
    (hf : W'.orientation.Preserves W.orientation f) {φ : W'.bundle.E → W.bundle.E}
    (hφ : φ ∈ PrincipalBundle.connectionMaps W.connection W'.connection)
    (hp : ∀ p, W.bundle.proj (φ p) = f (W'.bundle.proj p)) :
    ∃! k : Iso W' W, ⇑k.base = f ∧ k.map = φ := by
  have hmem : ∀ x, f (W'.incl x) ∈ range W.incl := fun x => by
    rw [W.isBoundary.2.2.1, ← f.isLocalDiffeomorph.image_boundary (by simp) f.surjective,
      ← W'.isBoundary.2.2.1]
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  choose b hb using hmem
  have hcomp : W.incl ∘ b = f ∘ W'.incl := funext hb
  have hbs : ContMDiff (𝓡 2) (𝓡 2) ∞ b :=
    W.isBoundary.contMDiff_of_comp W.contMDiff_incl
      (hcomp ▸ f.contMDiff.comp W'.contMDiff_incl)
  obtain ⟨β, hβ, hβp, hβr⟩ := W.exists_lift hbs (ψ := φ ∘ W'.restriction)
    (PrincipalBundle.comp_mem_connectionMaps hφ W'.mem_connectionMaps)
    fun q => (hp _).trans ((congrArg f (W'.proj_restriction q)).trans (hb _).symm)
  let bh : SurfaceField.Hom W'.boundary W.boundary :=
    { base := b
      contMDiff_base := hbs
      injective_base := fun x y e => W'.isBoundary.2.1.injective <| f.injective <|
        (hb x).symm.trans ((congrArg W.incl e).trans (hb y))
      preserves := fun x => W'.isBoundary.preservesAt_of_comp_eventuallyEq W.isBoundary
        (f.mdifferentiable (by simp) _) (hf _) (hbs.mdifferentiableAt (by simp))
        (Eventually.of_forall (congrFun hcomp.symm))
      map := β
      mem_connectionMaps := hβ
      proj_map := hβp }
  let h : Hom W' W :=
    { base := f
      contMDiff_base := f.contMDiff
      injective_base := f.injective
      preserves := hf
      map := φ
      mem_connectionMaps := hφ
      proj_map := hp
      boundary := bh
      incl_boundary := hcomp
      restriction_boundary := hβr }
  obtain ⟨k, hkb, hkm⟩ := h.exists_iso_iff.2 f.surjective
  refine ⟨k, ⟨hkb, hkm⟩, fun l hl => ?_⟩
  rcases l with ⟨lb, lo, lm, lc, lp, lbd, li, lr⟩
  rcases k with ⟨kb, ko, km, kc, kp, kbd, ki, kr⟩
  obtain rfl : lb = kb := DFunLike.coe_injective (hl.1.trans hkb.symm)
  obtain rfl : lm = km := hl.2.trans hkm.symm
  have hbd : lbd.base = kbd.base :=
    DFunLike.coe_injective (W.isBoundary.2.1.injective.comp_left (li.trans ki.symm))
  obtain rfl : lbd = kbd :=
    SurfaceField.Iso.ext' hbd (W.injective_restriction.comp_left (lr.trans kr.symm))
  rfl

end ThreeManifoldField

end ChernSimons
