/-
The map of boundary-fixing homeomorphism groups induced by a gluing.
-/
import Canon.ChainFactorization.HomeoRelBoundary

/-!
# Gluing homeomorphisms that fix the boundary

A gluing of `X` into `W` carries a homeomorphism of `X` fixing the boundary to one of `W`, and
this is continuous in the compact-open topologies.

## Main definitions

* `ChainFactorization.homeoRelBoundary.glue g`: the map of these groups induced by a gluing.

## Main results

* `ChainFactorization.homeoRelBoundary.continuous_glue`: it is continuous.
-/

open Set Topology BlobComplex

noncomputable section

namespace ChainFactorization.homeoRelBoundary

variable {n : ℕ} {X W : Manifold (n + 1)}

/-- An element respects the identifications of a gluing. -/
theorem proj_apply_eq (g : Gluing X W) (f : homeoRelBoundary X) (x y : X)
    (h : g.proj x = g.proj y) : g.proj (f x) = g.proj (f y) := by
  rcases (g.proj_eq_iff x y).1 h with rfl | ⟨p, hp⟩
  · rfl
  · have hx : x ∈ X.boundarySet ∧ y ∈ X.boundarySet := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨(g.fst p).2, (g.snd p).2⟩, ⟨(g.snd p).2, (g.fst p).2⟩]
    show g.proj (f.1 x) = g.proj (f.1 y)
    rw [f.2 x hx.1, f.2 y hx.2, h]

/-- The map of the glued manifold under an element. -/
def glueFun (g : Gluing X W) (f : homeoRelBoundary X) (w : W) : W :=
  g.proj (f (Function.surjInv g.proj_surjective w))

/-- The map of the glued manifold covers the element. -/
theorem glueFun_proj (g : Gluing X W) (f : homeoRelBoundary X) (x : X) :
    glueFun g f (g.proj x) = g.proj (f x) :=
  proj_apply_eq g f _ _ (Function.surjInv_eq g.proj_surjective _)

/-- The map of the glued manifold is continuous. -/
theorem continuous_glueFun (g : Gluing X W) (f : homeoRelBoundary X) :
    Continuous (glueFun g f) := by
  have hq : IsQuotientMap g.proj :=
    (g.proj.continuous.isClosedMap).isQuotientMap g.proj.continuous g.proj_surjective
  refine hq.continuous_iff.2 ?_
  rw [funext (glueFun_proj g f) (f := glueFun g f ∘ g.proj) (g := fun x => g.proj (f x))]
  exact g.proj.continuous.comp f.1.continuous

/-- The homeomorphism of the glued manifold. -/
def glueHomeomorph (g : Gluing X W) (f : homeoRelBoundary X) : W ≃ₜ W where
  toFun := glueFun g f
  invFun := glueFun g f⁻¹
  left_inv w := by
    obtain ⟨x, rfl⟩ := g.proj_surjective w
    rw [glueFun_proj, glueFun_proj]
    exact congrArg g.proj (f.1.symm_apply_apply x)
  right_inv w := by
    obtain ⟨x, rfl⟩ := g.proj_surjective w
    rw [glueFun_proj, glueFun_proj]
    exact congrArg g.proj (f.1.apply_symm_apply x)
  continuous_toFun := continuous_glueFun g f
  continuous_invFun := continuous_glueFun g f⁻¹

/-- The glued homeomorphism fixes the boundary. -/
private theorem glueHomeomorph_fixed (g : Gluing X W) (f : homeoRelBoundary X) (w : W)
    (hw : w ∈ W.boundarySet) : glueHomeomorph g f w = w := by
  obtain ⟨x, rfl⟩ := g.proj_surjective w
  exact (glueFun_proj g f x).trans
    (congrArg g.proj (f.2 x (not_not.1 fun hx => g.proj_notMem_boundary hx hw)))

/-- The map `Homeo_∂(X) → Homeo_∂(W)` induced by a **gluing** of `X` into `W`: the glued
homeomorphism is the one that the identification map intertwines with the given one.

See more: morrison-walker-blob-complex p.40 -/
def glue (g : Gluing X W) (f : homeoRelBoundary X) : homeoRelBoundary W :=
  ⟨glueHomeomorph g f, glueHomeomorph_fixed g f⟩

/-- The map induced by a gluing is continuous. -/
theorem continuous_glue (g : Gluing X W) : Continuous (glue g) := by
  refine isInducing_toContinuousMap.continuous_iff.2 ?_
  have hpre : IsInducing fun h : C(W, W) => h.comp g.proj := by
    refine ⟨le_antisymm ((ContinuousMap.continuous_precomp g.proj).le_induced) ?_⟩
    rw [ContinuousMap.compactOpen_eq (X := W)]
    refine le_generateFrom ?_
    rintro _ ⟨K, hK, U, hU, rfl⟩
    refine isOpen_induced_iff.2 ⟨{h : C(X, W) | MapsTo h (g.proj ⁻¹' K) U},
      ContinuousMap.isOpen_setOfPred_mapsTo ((hK.isClosed.preimage g.proj.continuous).isCompact) hU,
      ?_⟩
    ext h
    refine ⟨fun H w hw => ?_, fun H x hx => H hx⟩
    obtain ⟨x, rfl⟩ := g.proj_surjective w
    exact H (show x ∈ g.proj ⁻¹' K from hw)
  refine hpre.continuous_iff.2 ?_
  have e : ((fun h : C(W, W) => h.comp g.proj) ∘ toContinuousMap ∘ glue g) =
      fun f => g.proj.comp (toContinuousMap f) :=
    funext fun f => ContinuousMap.ext fun x => glueFun_proj g f x
  rw [e]
  exact (ContinuousMap.continuous_postcomp g.proj).comp isInducing_toContinuousMap.continuous

end ChainFactorization.homeoRelBoundary

end
