/-
The image of the embedding of the empty surface under a map from surfaces to `LFPOp k`.
-/
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Canon.Lemmas.PrOperad.LFP

/-!
# The image of the embedding of the empty surface in the locally finitely presentable categories

Let `𝔽` be a map from the ∞-category of surfaces to `PrTensor.LFPOp k`.

* `FactorizationHomology.SendsEmptyTo.isLocallyFinitelyPresentable`: the category of the object
  to which `𝔽` sends the empty surface in a surface is locally finitely presentable.
* `FactorizationHomology.exists_functor_obj_iso_of_sendsEmptyTo_LFPOp`: when `𝔽` is symmetric
  monoidal, the object of `S` is the image of the unit object of the unit category of the
  locally finitely presentable categories, the value of `𝔽` on an empty surface, under the
  functor that `𝔽` gives on the embedding of this empty surface in `S`.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k] {s : Bool}
  {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})}

/-- The category of the object to which a map to `LFPOp k` sends the empty surface in a surface
is locally finitely presentable. -/
theorem SendsEmptyTo.isLocallyFinitelyPresentable {S : Surface.{w+1} s} {M : Pr.{w, w, w+1} k}
    {O : M.carrier} (h : SendsEmptyTo (𝔽 ≫ (LFPOp.{w} k).ι) S M O) :
    IsLocallyFinitelyPresentable.{w} M.carrier :=
  (PrOp.pt_mem_LFPOp_iff M).1 (h.app_pt ▸ (𝔽.app _ (Mfld2Op.pt S)).2)

/-- Let `𝔽` be a symmetric monoidal functor to the locally finitely presentable categories that
sends the embedding of the empty surface in `S` to the object `O` of `M`.  Then there are a
locally finitely presentable category `V` with an object `u` whose edge from the empty family
is a coCartesian edge of `LFPOp k`, so that `V` is a unit of the locally finitely presentable
categories and `u` is its unit object, an empty surface `E` and a cocontinuous linear functor
`G` from `V` to `M` such that `𝔽` sends the embedding of `E` in `S` to `G`, and `G` sends `u`
to an object isomorphic to `O`. -/
theorem exists_functor_obj_iso_of_sendsEmptyTo_LFPOp
    (h𝔽 : IsSymMonFunctor (Mfld2Op.{w+1} s).2 ((LFPOp.{w} k).ι ≫ PrOp.proj k) 𝔽)
    {S : Surface.{w+1} s} {M : Pr.{w, w, w+1} k} {O : M.carrier}
    (hO : SendsEmptyTo (𝔽 ≫ (LFPOp.{w} k).ι) S M O) :
    ∃ (V : Pr.{w, w, w+1} k) (u : V.carrier) (E : Surface.{w+1} s) (_ : IsEmpty E)
      (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : V.carrier ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      (∃ hu : PrOp.edge (PrOp.Fam.Hom.ofObj u) ∈ (LFPOp.{w} k).obj (op ⦋1⦌),
        IsCoCartesianEdge ((LFPOp.{w} k).ι ≫ PrOp.proj k)
          (⟨_, hu⟩ : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌)) ∧
        (𝔽 ≫ (LFPOp.{w} k).ι).app _ (OperadicNerve.edge g) =
          PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
        Nonempty (G.obj u ≅ O) := by
  have h₁ : (𝔽 ≫ (LFPOp.{w} k).ι) ≫ PrOp.proj k = (Mfld2Op.{w+1} s).2 :=
    (Category.assoc _ _ _).trans h𝔽.1
  obtain ⟨V, u, hu⟩ := exists_sendsEmptyTo h₁ (emptySurface.{w} s)
  have h' := h𝔽.2 _ (isCoCartesianEdge_edge_ofEmpty_emptySurface.{w} s)
  set e₀ := 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
    (OperadicNerve.Fam.singleObj _ _ (emptySurface.{w} s))))
  have hu₁ : e₀.1 = PrOp.edge (PrOp.Fam.Hom.ofObj u) := hu
  have hmem : PrOp.edge (PrOp.Fam.Hom.ofObj u) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) := hu₁ ▸ e₀.2
  have he : e₀ = (⟨_, hmem⟩ : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌) := Subtype.ext hu₁
  rw [he] at h'
  obtain ⟨g, G, hG, hg, e⟩ :=
    exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty h₁ inferInstance hu hO
  exact ⟨V, u, emptySurface.{w} s, inferInstance, g, G, hG, ⟨_, h'⟩, hg, e⟩

end FactorizationHomology
