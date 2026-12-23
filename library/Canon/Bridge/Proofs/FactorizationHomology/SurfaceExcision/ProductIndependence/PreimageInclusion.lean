/-
The algebras of preimages of intervals along an embedding.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.PreimageAutomorphism
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.UnionInvertible
import Canon.Lemmas.Surface.BoundaryCount

/-!
# Preimages of intervals along an embedding

An embedding `g : N ⟶ M` maps the preimage of an interval under `p ∘ g` into its preimage under
`p`, naturally in the interval.  So a symmetric monoidal functor that inverts these restrictions
of `g` takes the two preimage algebras to equivalent ones.  For the inclusion of the interior the
restrictions are embeddings whose images contain the interior of their targets.

## Main results

* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_comp_preimage_hom`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_preimage_interior`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {G : (Mfld2Op.{u} s).1 ⟶ V}

/-- If a symmetric monoidal functor on surfaces inverts the restrictions of an embedding
`g : N ⟶ M` to the preimages of the members of the families in the image of `K`, the preimage
algebras of `p ∘ g` and of `p` have equivalent composites with `K` in its values. -/
theorem areNaturallyEquivalentOver_comp_preimage_hom [IsSymmetricMonoidal q]
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G) {M N : Surface.{u} s} (g : N ⟶ M)
    {J J' : Set ℝ} (K : IntervalOp.Fam.{u} J' ⥤ IntervalOp.Fam.{u} J)
    (p : C(M, ℝ)) (p' : C(N, ℝ)) (hp : ∀ x, p x ∈ J) (hp' : ∀ x, p' x ∈ J)
    (h : ∀ x, p' x = p (Surface.Hom.toContinuousMap g x))
    (hinv : ∀ (X : IntervalOp.Fam.{u} J') (i : Fin (K.obj X).card)
      (a : N.restrict (N.preimageOpens p' hp' ((K.obj X).down.2 i)) ⟶
        M.restrict (M.preimageOpens p hp ((K.obj X).down.2 i))),
      a ≫ M.ofRestrict _ = N.ofRestrict _ ≫ g →
        IsInvertibleEdge (SSet.Edge.mk' (G.app _ (OperadicNerve.edge (singleHom a))))) :
    AreNaturallyEquivalentOver q (nerveMap K ≫ (preimage N J p' hp').1.1 ≫ G)
      (nerveMap K ≫ (preimage M J p hp).1.1 ≫ G) := by
  let S := fun X : IntervalOp.Fam.{u} J => N.preimageFam p' hp' X
  let T := fun X : IntervalOp.Fam.{u} J => M.preimageFam p hp X
  have hsub : ∀ (X : IntervalOp.Fam.{u} J) (i : Fin X.card),
      range (Surface.Hom.toContinuousMap
          (N.ofRestrict (N.preimageOpens p' hp' (X.down.2 i)) ≫ g)) ⊆
        range (Surface.Hom.toContinuousMap
          (M.ofRestrict (M.preimageOpens p hp (X.down.2 i)))) := by
    rintro X i _ ⟨y, rfl⟩
    have hx : Surface.Hom.toContinuousMap g y.1 ∈ M.preimageOpens p hp (X.down.2 i) := by
      show p _ ∈ X.mem i
      rw [← h]
      exact y.2
    refine ⟨⟨_, hx⟩, ?_⟩
    rw [Surface.Hom.toContinuousMap_comp]
    exact (Surface.toContinuousMap_ofRestrict M _ ⟨_, hx⟩).trans
      (congrArg (Surface.Hom.toContinuousMap g) (Surface.toContinuousMap_ofRestrict N _ y)).symm
  choose a ha using fun X i => Surface.exists_comp_eq_of_range_subset _ _ (hsub X i)
  let hom : ∀ X, S X ⟶ T X := fun X =>
    ⟨fun i => Sum.inr ⟨i, a X i⟩, OperadicNerve.Fam.isHom_diagonal
      (fun i => a X i) fun i => Surface.injective_forget_map _⟩
  refine areNaturallyEquivalentOver_comp_of_natTrans_preimage hG.1 N M K p' hp' p hp
    { app := hom, naturality := fun X Y f => ?_ } (fun X i => rfl) fun X =>
      isInvertibleEdge_map_diagonal hG (a (K.obj X)) fun i =>
        hinv X i (a (K.obj X) i) (ha (K.obj X) i)
  · refine Subtype.ext (funext fun i => ?_)
    change OperadicNerve.Fam.compComponent (N.preimageComponent p' hp' f i) (hom Y).1 =
      OperadicNerve.Fam.compComponent ((hom X).1 i)
        (fun j => M.preimageComponent p hp f j)
    dsimp only [hom, OperadicNerve.Fam.compComponent, Sum.elim_inr]
    rcases hi : f.down.1 i with _ | j
    · rw [N.preimageComponent_of_eq_none p' hp' f hi, M.preimageComponent_of_eq_none p hp f hi]
      rfl
    · rw [N.preimageComponent_of_eq_some p' hp' f hi, M.preimageComponent_of_eq_some p hp f hi]
      refine congrArg Sum.inr (congrArg (Sigma.mk j) ?_)
      have := Surface.mono_of_hom (M.ofRestrict (M.preimageOpens p hp (Y.down.2 j)))
      rw [← cancel_mono (M.ofRestrict (M.preimageOpens p hp (Y.down.2 j)))]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun k => N.homOfLE _ ≫ k) (ha Y j)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ g) (N.homOfLE_ofRestrict _))).trans ?_
      exact (ha X i).symm.trans ((congrArg (fun k => a X i ≫ k)
        (M.homOfLE_ofRestrict _)).symm.trans (Category.assoc _ _ _).symm)

/-- If a symmetric monoidal functor on surfaces inverts the embeddings whose images contain the
interior, the preimage algebra of `p` is equivalent in its values to that of the restriction of
`p` to the interior. -/
theorem areNaturallyEquivalentOver_preimage_interior [IsSymmetricMonoidal q]
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hint : ∀ {A B : Surface.{u} s} (a : A ⟶ B),
      B.corners.interior B ⊆ range (Surface.Hom.toContinuousMap a) →
        IsInvertibleEdge (SSet.Edge.mk' (G.app _ (OperadicNerve.edge (singleHom a)))))
    (M : Surface.{u} s) (O : TopologicalSpace.Opens M) (hO : M.corners.interior M ⊆ O)
    {J : Set ℝ} (p : C(M, ℝ)) (p' : C(M.restrict O, ℝ)) (hp : ∀ x, p x ∈ J)
    (hp' : ∀ x, p' x ∈ J) (h : ∀ x : M.restrict O, p' x = p x.1) :
    AreNaturallyEquivalentOver q ((preimage (M.restrict O) J p' hp').1.1 ≫ G)
      ((preimage M J p hp).1.1 ≫ G) := by
  refine areNaturallyEquivalentOver_comp_preimage_hom hG (M.ofRestrict O) (𝟭 _) p p' hp hp'
    (fun x => (h x).trans (congrArg p (Surface.toContinuousMap_ofRestrict M O x).symm))
    fun X i a ha => hint a fun y hy => ?_
  let U := M.preimageOpens p hp (X.down.2 i)
  let U' := (M.restrict O).preimageOpens p' hp' (X.down.2 i)
  have hy1 : (y : U).1 ∈ O :=
    hO ((M.corners.isInteriorPoint_iff_isInteriorPoint_val).1 hy)
  have hy' : (⟨(y : U).1, hy1⟩ : M.restrict O) ∈ (U' : Set (M.restrict O)) := by
    show p' ⟨(y : U).1, hy1⟩ ∈ X.mem i
    exact (congrArg (fun t => t ∈ X.mem i) (h ⟨(y : U).1, hy1⟩)).mpr (y : U).2
  refine ⟨⟨⟨(y : U).1, hy1⟩, hy'⟩, Subtype.ext ?_⟩
  have := congrArg (fun k : (M.restrict O).restrict U' ⟶ M =>
    Surface.Hom.toContinuousMap k ⟨⟨(y : U).1, hy1⟩, hy'⟩) ha
  simp only [Surface.Hom.toContinuousMap_comp] at this
  exact ((Surface.toContinuousMap_ofRestrict M U _).symm.trans this).trans
    ((congrArg (Surface.Hom.toContinuousMap (M.ofRestrict O))
      (Surface.toContinuousMap_ofRestrict (M.restrict O) U' _)).trans
        (Surface.toContinuousMap_ofRestrict M O _))

end Mfld2Op

end FactorizationHomology

end
