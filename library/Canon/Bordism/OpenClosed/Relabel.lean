/-
Relabelling the ends of open-closed cobordisms, and the cobordism attached to a diffeomorphism.
-/
import Canon.Bordism.OpenClosed.Cylinder
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Relabelling

The ends of an open-closed cobordism are parametrised by its source and its target; an
orientation-preserving diffeomorphism of one-manifolds changes the parametrisation of an end.

## Main definitions

* `OpenClosedBordism.relabelIn W f hf`, `OpenClosedBordism.relabelOut W g hg`: the cobordism with
  the source read through `f`, the target read through `g`.
* `OpenClosedBordism.ofDiffeo f hf`: the cylinder with the target read through `f`.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace OpenClosedBordism

variable {X X' Y Y' : CompactOrientedCurve}

/-- Reparametrising the end of a collar keeps it a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_prodMap {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    {c : EuclideanHalfSpace 1 × X.carrier → W}
    (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c)
    (e : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) :
    IsLocalDiffeomorph quarterPlane quarterPlane ∞ (c ∘ Prod.map _root_.id e) := fun p =>
  (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph p).comp
    _ _ (hc _)

/-- Reparametrising the end of a collar by an orientation-preserving diffeomorphism keeps it
orientation preserving. -/
theorem preserves_comp_prodMap {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) W]
    [IsManifold quarterPlane ∞ W] {o : Manifold.Orientation quarterPlane W}
    {c : EuclideanHalfSpace 1 × X.carrier → W}
    (hc : IsLocalDiffeomorph quarterPlane quarterPlane ∞ c)
    (hco : (BordismB.halfLine.prod X.orientation).Preserves o c)
    {e : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier}
    (he : X'.orientation.Preserves X.orientation e) :
    (BordismB.halfLine.prod X'.orientation).Preserves o (c ∘ Prod.map _root_.id e) := fun p =>
  (hco _).comp
    (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id BordismB.halfLine)
      he mdifferentiable_id (e.mdifferentiable (by simp)) p)
    ((hc _).mdifferentiableAt (by simp))
    ((((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph
      p).mdifferentiableAt (by simp))

/-- Reparametrising the end of a collar does not change its range. -/
theorem range_comp_prodMap {W : Type*} (c : EuclideanHalfSpace 1 × X.carrier → W)
    (e : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) :
    range (c ∘ Prod.map _root_.id e) = range c :=
  (surjective_id.prodMap e.surjective).range_comp c

/-- A diffeomorphism of one-manifolds takes boundary points to boundary points. -/
theorem symm_mem_boundary (e : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) {x : X.carrier}
    (hx : x ∈ (𝓡∂ 1).boundary X.carrier) : e.symm x ∈ (𝓡∂ 1).boundary X'.carrier := by
  rw [← e.symm.preimage_boundary (n := ∞) (by simp)] at hx
  exact hx

/-- The cobordism `W` from `X` to `Y` as a cobordism from `X'` to `Y` through an
orientation-preserving diffeomorphism `f : X' ≃ X`. -/
def relabelIn (W : OpenClosedBordism X Y) (f : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier)
    (hf : X'.orientation.Preserves X.orientation f) : OpenClosedBordism X' Y where
  carrier := W.carrier
  orientation := W.orientation
  inEnd := W.inEnd ∘ f
  outEnd := W.outEnd
  exists_collars :=
    ⟨W.inCollar ∘ Prod.map _root_.id f, W.outCollar,
      ⟨isLocalDiffeomorph_comp_prodMap W.isLocalDiffeomorph_inCollar f,
        W.injective_inCollar.comp (injective_id.prodMap f.injective),
        preserves_comp_prodMap W.isLocalDiffeomorph_inCollar W.preserves_inCollar hf,
        fun x => W.inCollar_zero (f x)⟩,
      ⟨W.isLocalDiffeomorph_outCollar, W.injective_outCollar, W.reverses_outCollar,
        W.outCollar_zero⟩,
      (range_comp_prodMap W.inCollar f).symm ▸ W.disjoint_range⟩
  corner_mem w hw := (W.corner_mem w hw).imp
    (fun ⟨x, hx, hxw⟩ => ⟨f.symm x, symm_mem_boundary f hx, by simpa using hxw⟩) fun h => h

/-- The cobordism `W` from `X` to `Y` as a cobordism from `X` to `Y'` through an
orientation-preserving diffeomorphism `g : Y ≃ Y'`. -/
def relabelOut (W : OpenClosedBordism X Y) (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier)
    (hg : Y.orientation.Preserves Y'.orientation g) : OpenClosedBordism X Y' where
  carrier := W.carrier
  orientation := W.orientation
  inEnd := W.inEnd
  outEnd := W.outEnd ∘ g.symm
  exists_collars :=
    ⟨W.inCollar, W.outCollar ∘ Prod.map _root_.id g.symm,
      ⟨W.isLocalDiffeomorph_inCollar, W.injective_inCollar, W.preserves_inCollar,
        W.inCollar_zero⟩,
      ⟨isLocalDiffeomorph_comp_prodMap W.isLocalDiffeomorph_outCollar g.symm,
        W.injective_outCollar.comp (injective_id.prodMap g.symm.injective),
        preserves_comp_prodMap W.isLocalDiffeomorph_outCollar W.reverses_outCollar
          hg.diffeomorph_symm,
        fun y => W.outCollar_zero (g.symm y)⟩,
      (range_comp_prodMap W.outCollar g.symm).symm ▸ W.disjoint_range⟩
  corner_mem w hw := (W.corner_mem w hw).imp (fun h => h)
    fun ⟨y, hy, hyw⟩ => ⟨g y, symm_mem_boundary g.symm hy, by simpa using hyw⟩

/-- The cobordism attached to an orientation-preserving diffeomorphism `f : X ≃ Y`: the cylinder
over `X` with its outgoing end read through `f`. -/
def ofDiffeo (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) : OpenClosedBordism X Y :=
  (cylinder X).relabelOut f hf

/-- The incoming end of a relabelled cobordism. -/
theorem relabelIn_inEnd (W : OpenClosedBordism X Y) (f : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier)
    (hf : X'.orientation.Preserves X.orientation f) (x : X'.carrier) :
    (W.relabelIn f hf).inEnd x = W.inEnd (f x) := rfl

/-- The outgoing end of a relabelled cobordism. -/
theorem relabelOut_outEnd (W : OpenClosedBordism X Y)
    (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier) (hg : Y.orientation.Preserves Y'.orientation g)
    (y : Y'.carrier) : (W.relabelOut g hg).outEnd y = W.outEnd (g.symm y) := rfl

end OpenClosedBordism
