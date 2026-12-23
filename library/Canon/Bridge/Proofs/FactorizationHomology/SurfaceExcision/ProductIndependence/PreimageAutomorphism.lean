/-
The algebras of preimages of intervals are invariant under automorphisms of the surface.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.CollarReparam
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Preimages of intervals along an automorphism

A morphism from a surface onto a surface is an isomorphism.  If `φ` is a morphism from `M` onto
itself, it maps the preimage of an interval under `p ∘ φ` onto its preimage under `p`, naturally
in the interval, so every functor on surfaces takes the two preimage algebras to equivalent ones.

## Main results

* `FactorizationHomology.Surface.exists_iso_of_range_eq`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_comp_of_natTrans_preimage`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_of_natTrans_preimage`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_of_natIso_preimage`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_preimage_comp`
-/

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- Two morphisms into a surface with the same image have isomorphic sources over it. -/
theorem exists_iso_of_range_eq {A B M : Surface.{u} s} (f : A ⟶ M) (g : B ⟶ M)
    (h : range (Hom.toContinuousMap f) = range (Hom.toContinuousMap g)) :
    ∃ a : A ≅ B, a.hom ≫ g = f := by
  obtain ⟨a, ha⟩ := exists_comp_eq_of_range_subset g f h.subset
  obtain ⟨b, hb⟩ := exists_comp_eq_of_range_subset f g h.symm.subset
  have := mono_of_hom f
  have := mono_of_hom g
  exact ⟨⟨a, b, by rw [← cancel_mono f, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono g, Category.assoc, ha, hb, Category.id_comp]⟩, ha⟩

end Surface

namespace Mfld2Op

variable {s : Bool}

/-- A natural transformation between two preimage functors that keeps the indices and whose
components at the families in the image of `K` a functor on surfaces inverts gives equivalent
maps in its values after `K`. -/
theorem areNaturallyEquivalentOver_comp_of_natTrans_preimage {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} [SSet.InnerFibration q]
    {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : G ≫ q = (Mfld2Op.{u} s).2)
    (M M' : Surface.{u} s) {J J' : Set ℝ} (K : IntervalOp.Fam.{u} J' ⥤ IntervalOp.Fam.{u} J)
    (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J) (p' : C(M', ℝ)) (hp' : ∀ x, p' x ∈ J)
    (α : preimage.functor M p hp ⟶ preimage.functor M' p' hp')
    (hα : ∀ (X : IntervalOp.Fam.{u} J) (i : Fin X.card),
      OperadicNerve.Fam.Hom.index (α.app X) i = some i)
    (hinv : ∀ X : IntervalOp.Fam.{u} J',
      IsInvertibleEdge (SSet.Edge.mk' (G.app _ (OperadicNerve.edge (α.app (K.obj X)))))) :
    AreNaturallyEquivalentOver q (nerveMap K ≫ (preimage M J p hp).1.1 ≫ G)
      (nerveMap K ≫ (preimage M' J p' hp').1.1 ≫ G) := by
  let β := Functor.whiskerLeft K α
  have hidx : transformationFunctor β ⋙ OperadicNerve.Fam.indexFunctor _ _ =
      CategoryTheory.Prod.snd (Fin 2) (IntervalOp.Fam.{u} J') ⋙
        K ⋙ IntervalOp.Fam.index.{u} J := by
    refine Functor.hext ?_ ?_
    · rintro ⟨i, X⟩
      fin_cases i <;> rfl
    · rintro ⟨i, X⟩ ⟨i', X'⟩ ⟨l, φ⟩
      fin_cases i <;> fin_cases i'
      · refine heq_of_eq ?_
        change OperadicNerve.Fam.Hom.index (𝟙 _ ≫ M.preimageHom p hp (K.map φ)) =
          (K.map φ).down.1
        rw [Category.id_comp]
        exact funext fun k => Surface.index_preimageHom _ _ _ (K.map φ) k
      · refine heq_of_eq (funext fun k => ?_)
        change OperadicNerve.Fam.Hom.index
          (α.app (K.obj X) ≫ M'.preimageHom p' hp' (K.map φ)) k = (K.map φ).down.1 k
        refine (OperadicNerve.Fam.Hom.index_comp _ _ k).trans ?_
        refine (congrArg (fun o => Option.bind o _) (hα (K.obj X) k)).trans ?_
        exact Surface.index_preimageHom M' p' hp' (K.map φ) k
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom l) (by decide)
      · refine heq_of_eq ?_
        change OperadicNerve.Fam.Hom.index (𝟙 _ ≫ M'.preimageHom p' hp' (K.map φ)) =
          (K.map φ).down.1
        rw [Category.id_comp]
        exact funext fun k => Surface.index_preimageHom _ _ _ _ k
  refine areNaturallyEquivalentOver_of_transformation
    (nerveHomotopy β ≫ Mfld2Op.ofNerve s ≫ G) ?_ ?_ ?_ ?_
  · exact congrArg (fun t => t ≫ Mfld2Op.ofNerve s ≫ G) (ι₀_nerveHomotopy β)
  · exact congrArg (fun t => t ≫ Mfld2Op.ofNerve s ≫ G) (ι₁_nerveHomotopy β)
  · refine (congrArg (fun t => nerveHomotopy β ≫ Mfld2Op.ofNerve s ≫ t) hG).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => fst _ Δ[1] ≫ t)
      ((congrArg (fun t => nerveMap K ≫ (preimage M J p hp).1.1 ≫ t) hG).trans
        (congrArg (fun t => nerveMap K ≫ t) (preimage M J p hp).1.2.1.1))).symm
    ext d x
    refine (Mfld2Op.proj_ofNerve s d _).trans ?_
    exact congrArg (fun F => ((SimplexCategory.toCat.map
      (SSet.stdSimplex.objEquiv x.2)).toFunctor.prod'
        (show ComposableArrows (IntervalOp.Fam.{u} J') d.unop.len from x.1)) ⋙ F) hidx
  · intro k
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    refine isInvertibleEdge_of_edge_eq ?_ (hinv X)
    exact congrArg (fun e => G.app _ ((Mfld2Op.ofNerve s).app _ e))
      (component_nerveHomotopy β X).symm

/-- A natural transformation between two preimage functors that keeps the indices and whose
components a functor on surfaces inverts gives equivalent algebras in its values. -/
theorem areNaturallyEquivalentOver_of_natTrans_preimage {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} [SSet.InnerFibration q]
    {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : G ≫ q = (Mfld2Op.{u} s).2)
    (M M' : Surface.{u} s) {J : Set ℝ} (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J) (p' : C(M', ℝ))
    (hp' : ∀ x, p' x ∈ J) (α : preimage.functor M p hp ⟶ preimage.functor M' p' hp')
    (hα : ∀ (X : IntervalOp.Fam.{u} J) (i : Fin X.card),
      OperadicNerve.Fam.Hom.index (α.app X) i = some i)
    (hinv : ∀ X : IntervalOp.Fam.{u} J,
      IsInvertibleEdge (SSet.Edge.mk' (G.app _ (OperadicNerve.edge (α.app X))))) :
    AreNaturallyEquivalentOver q ((preimage M J p hp).1.1 ≫ G)
      ((preimage M' J p' hp').1.1 ≫ G) :=
  areNaturallyEquivalentOver_comp_of_natTrans_preimage hG M M' (𝟭 _) p hp p' hp' α hα hinv

/-- A natural isomorphism between two preimage functors that keeps the indices gives equivalent
algebras in the values of every functor on surfaces. -/
theorem areNaturallyEquivalentOver_of_natIso_preimage {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [SSet.InnerFibration q] {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : G ≫ q = (Mfld2Op.{u} s).2) (M M' : Surface.{u} s)
    {J : Set ℝ} (p : C(M, ℝ)) (hp : ∀ x, p x ∈ J) (p' : C(M', ℝ)) (hp' : ∀ x, p' x ∈ J)
    (α : preimage.functor M p hp ≅ preimage.functor M' p' hp')
    (hα : ∀ (X : IntervalOp.Fam.{u} J) (i : Fin X.card),
      OperadicNerve.Fam.Hom.index (α.hom.app X) i = some i) :
    AreNaturallyEquivalentOver q ((preimage M J p hp).1.1 ≫ G)
      ((preimage M' J p' hp').1.1 ≫ G) :=
  areNaturallyEquivalentOver_of_natTrans_preimage hG M M' p hp p' hp' α.hom hα fun X =>
    isInvertibleEdge_of_edge_eq
      (f := (nerve.edgeMk (α.hom.app X)).map (Mfld2Op.ofNerve s ≫ G)) rfl
      ((isInvertibleEdge_edgeMk_of_isIso (α.hom.app X)).map _)

/-- If `φ` maps the surface `M` onto itself, the preimages of intervals under `p` and under
`p ∘ φ` give equivalent algebras in the values of every functor on surfaces. -/
theorem areNaturallyEquivalentOver_preimage_comp {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [SSet.InnerFibration q] {G : (Mfld2Op.{u} s).1 ⟶ V} (hG : G ≫ q = (Mfld2Op.{u} s).2) (M : Surface.{u} s)
    (φ : M ⟶ M) (hφ : Function.Surjective (Surface.Hom.toContinuousMap φ)) {J : Set ℝ}
    (p p' : C(M, ℝ)) (hp : ∀ x, p x ∈ J) (hp' : ∀ x, p' x ∈ J)
    (h : ∀ x, p' x = p (Surface.Hom.toContinuousMap φ x)) :
    AreNaturallyEquivalentOver q ((preimage M J p' hp').1.1 ≫ G)
      ((preimage M J p hp).1.1 ≫ G) := by
  let S := fun X : IntervalOp.Fam.{u} J => M.preimageFam p' hp' X
  let T := fun X : IntervalOp.Fam.{u} J => M.preimageFam p hp X
  have himg : ∀ (X : IntervalOp.Fam.{u} J) (i : Fin X.card),
      range (Surface.Hom.toContinuousMap
          (M.ofRestrict (M.preimageOpens p' hp' (X.down.2 i)) ≫ φ)) =
        range (Surface.Hom.toContinuousMap (M.ofRestrict (M.preimageOpens p hp (X.down.2 i)))) := by
    intro X i
    ext x
    constructor
    · rintro ⟨y, hy⟩
      rw [Surface.Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at hy
      replace hy := (congrArg (Surface.Hom.toContinuousMap φ)
        (Surface.toContinuousMap_ofRestrict M _ y)).symm.trans hy
      have hx : x ∈ M.preimageOpens p hp (X.down.2 i) := by
        show p x ∈ X.mem i
        rw [← hy, ← h]
        exact y.2
      exact ⟨⟨x, hx⟩, Surface.toContinuousMap_ofRestrict M _ ⟨x, hx⟩⟩
    · rintro ⟨y, hy⟩
      replace hy := (Surface.toContinuousMap_ofRestrict M _ y).symm.trans hy
      obtain ⟨z, hz⟩ := hφ x
      have hz' : z ∈ M.preimageOpens p' hp' (X.down.2 i) := by
        show p' z ∈ X.mem i
        rw [h, hz, ← hy]
        exact y.2
      refine ⟨⟨z, hz'⟩, ?_⟩
      rw [Surface.Hom.toContinuousMap_comp]
      exact (congrArg (Surface.Hom.toContinuousMap φ)
        (Surface.toContinuousMap_ofRestrict M _ ⟨z, hz'⟩)).trans hz
  choose a ha using fun X i => Surface.exists_iso_of_range_eq _ _ (himg X i)
  let hom : ∀ X, S X ⟶ T X := fun X =>
    ⟨fun i => Sum.inr ⟨i, (a X i).hom⟩, OperadicNerve.Fam.isHom_diagonal
      (fun i => (a X i).hom) fun i => Surface.injective_forget_map _⟩
  let inv : ∀ X, T X ⟶ S X := fun X =>
    ⟨fun i => Sum.inr ⟨i, (a X i).inv⟩, OperadicNerve.Fam.isHom_diagonal
      (fun i => (a X i).inv) fun i => Surface.injective_forget_map _⟩
  refine areNaturallyEquivalentOver_of_natIso_preimage hG M M p' hp' p hp
    (NatIso.ofComponents (fun X => ⟨hom X, inv X, ?_, ?_⟩) fun {X Y} f => ?_) fun X i => rfl
  · exact Subtype.ext (funext fun i => congrArg Sum.inr
      (congrArg (Sigma.mk i) (a X i).hom_inv_id))
  · exact Subtype.ext (funext fun i => congrArg Sum.inr
      (congrArg (Sigma.mk i) (a X i).inv_hom_id))
  · refine Subtype.ext (funext fun i => ?_)
    change OperadicNerve.Fam.compComponent (M.preimageComponent p' hp' f i) (hom Y).1 =
      OperadicNerve.Fam.compComponent ((hom X).1 i)
        (fun j => M.preimageComponent p hp f j)
    dsimp only [hom, OperadicNerve.Fam.compComponent, Sum.elim_inr]
    rcases hi : f.down.1 i with _ | j
    · rw [M.preimageComponent_of_eq_none p' hp' f hi, M.preimageComponent_of_eq_none p hp f hi]
      rfl
    · rw [M.preimageComponent_of_eq_some p' hp' f hi, M.preimageComponent_of_eq_some p hp f hi]
      refine congrArg Sum.inr (congrArg (Sigma.mk j) ?_)
      have := Surface.mono_of_hom (M.ofRestrict (M.preimageOpens p hp (Y.down.2 j)))
      rw [← cancel_mono (M.ofRestrict (M.preimageOpens p hp (Y.down.2 j)))]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun k => M.homOfLE _ ≫ k) (ha Y j)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (fun k => k ≫ φ) (M.homOfLE_ofRestrict _))).trans ?_
      exact (ha X i).symm.trans ((congrArg (fun k => (a X i).hom ≫ k)
        (M.homOfLE_ofRestrict _)).symm.trans (Category.assoc _ _ _).symm)

end Mfld2Op

end FactorizationHomology

end
