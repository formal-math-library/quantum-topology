import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.ClosedPiece

/-!
# Local systems along subsets

Inverse images of local systems along subsets are local systems along subsets, and so are the
images under embeddings.

## Main results

* `ComplementaryLemmas.isLocalSystemOn_pullback`
* `ComplementaryLemmas.isLocalSystemOn_image`
-/

universe u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal MicrolocalSheaf
  Topology

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X Y : TopCat.{u}} {F : X.Sheaf (ModuleCat.{u} k)} {S : Set X}

/-- A sheaf is a local system along `S` if its restriction to `S` is the inverse image of the
restriction of a local system along some subset. -/
theorem isLocalSystemOn_of_pullback_iso {G : Y.Sheaf (ModuleCat.{u} k)} {T : Set Y}
    (g : TopCat.of S ⟶ TopCat.of T)
    (e : (pullback (ModuleCat.{u} k) g).obj (G.restrictSubset T) ≅ F.restrictSubset S)
    (h : G.IsLocalSystemOn T) : F.IsLocalSystemOn S := by
  refine ⟨(TopCat.Sheaf.locallyConstant _ k).prop_of_iso e (isLocallyConstant_pullback g h.1),
    fun x ↦ ?_⟩
  have := h.2 (g x)
  let a : (G.restrictSubset T).presheaf.stalk (g x) ≅
      (moduleStalk k x).obj ((pullback (ModuleCat.{u} k) g).obj (G.restrictSubset T)) :=
    ((pullbackStalkIso g x).app (G.restrictSubset T)).symm
  exact Module.Finite.equiv (a ≪≫ (moduleStalk k x).mapIso e).toLinearEquiv

/-- Being a local system along a subset does not change under isomorphism of sheaves. -/
theorem isLocalSystemOn_of_iso {G : X.Sheaf (ModuleCat.{u} k)} (e : F ≅ G)
    (h : F.IsLocalSystemOn S) : G.IsLocalSystemOn S := by
  let e' : F.restrictSubset S ≅ G.restrictSubset S :=
    (pullback (ModuleCat.{u} k) (subspaceInclusion S)).mapIso e
  refine ⟨(TopCat.Sheaf.locallyConstant _ k).prop_of_iso e' h.1, fun x ↦ ?_⟩
  have : Module.Finite k ((moduleStalk k x).obj (F.restrictSubset S)) := h.2 x
  exact Module.Finite.equiv ((moduleStalk k x).mapIso e').toLinearEquiv

/-- The inverse image of a local system along `S` is a local system along every subset which is
mapped to `S`. -/
theorem isLocalSystemOn_pullback (f : Y ⟶ X) {T : Set Y} (h : Set.MapsTo f T S)
    (hF : F.IsLocalSystemOn S) :
    ((pullback (ModuleCat.{u} k) f).obj F).IsLocalSystemOn T :=
  let g : TopCat.of T ⟶ TopCat.of S := TopCat.ofHom ⟨h.restrict, f.hom.continuous.restrict h⟩
  isLocalSystemOn_of_pullback_iso g ((pullbackCompIso k g (subspaceInclusion S)).app F ≪≫
    ((pullbackCompIso k (subspaceInclusion T) f).app F).symm) hF

/-- A local system along a subset is a local system along all smaller subsets. -/
theorem isLocalSystemOn_mono {T : Set X} (h : T ⊆ S) (hF : F.IsLocalSystemOn S) :
    F.IsLocalSystemOn T :=
  let g : TopCat.of T ⟶ TopCat.of S :=
    TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
  isLocalSystemOn_of_pullback_iso g ((pullbackCompIso k g (subspaceInclusion S)).app F) hF

/-- Let `i` be an embedding. A sheaf whose inverse image under `i` is a local system along `T` is a
local system along the image of `T`. -/
theorem isLocalSystemOn_image {i : Y ⟶ X} (hi : IsEmbedding i) {T : Set Y}
    (h : ((pullback (ModuleCat.{u} k) i).obj F).IsLocalSystemOn T) :
    F.IsLocalSystemOn (i '' T) := by
  let g₀ (x : i '' T) : T := ⟨x.2.choose, x.2.choose_spec.1⟩
  have hg (x : i '' T) : i (g₀ x) = x := x.2.choose_spec.2
  have hc : Continuous g₀ := (hi.comp IsEmbedding.subtypeVal).isInducing.continuous_iff.2
    (continuous_subtype_val.congr fun x ↦ (hg x).symm)
  let g : TopCat.of (i '' T) ⟶ TopCat.of T := TopCat.ofHom ⟨g₀, hc⟩
  have e : (g ≫ subspaceInclusion T) ≫ i = subspaceInclusion (i '' T) := by
    ext x
    exact hg x
  exact isLocalSystemOn_of_pullback_iso g
    ((pullbackCompIso k g (subspaceInclusion T)).app _ ≪≫
      (pullbackCompIso k (g ≫ subspaceInclusion T) i).app F ≪≫
        eqToIso (congrArg (fun f ↦ (pullback (ModuleCat.{u} k) f).obj F) e)) h

/-- A sheaf is a local system along every subset on which its stalks are zero. -/
theorem isLocalSystemOn_of_isZero_stalk (h : ∀ x ∈ S, IsZero (F.presheaf.stalk x)) :
    F.IsLocalSystemOn S := by
  have h₀ (x : S) : IsZero ((F.restrictSubset S).presheaf.stalk x) :=
    (h x x.2).of_iso (stalkRestrictSubsetIso F x)
  refine ⟨TopCat.Sheaf.isLocallyConstant_of_isZero
    (isZero_of_isSupportedIn_empty fun x _ ↦ h₀ x), fun x ↦ ?_⟩
  have := ModuleCat.subsingleton_of_isZero (h₀ x)
  infer_instance

end ComplementaryLemmas
