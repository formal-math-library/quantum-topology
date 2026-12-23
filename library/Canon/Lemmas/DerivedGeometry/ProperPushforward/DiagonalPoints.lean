import Canon.Lemmas.DerivedGeometry.AffineMorphism.DiagonalPushout
import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor

/-!
# The diagonal over a point at an affine open

Let `X` lie over a point and `D` be the diagonal of the self fibre product.  At an affine open
`Spec R` of `X` the diagonal is cut out by the multiplication `φ : R ⊗ R ⟶ R`: over a strongly
initial point of the replacement of `D` under the image of the open lies the pushout of `φ` along
itself.  With `DiagonalAffine` this is the affine diagonal step of the computation of the
dualising sheaf by Verdier's method.

## Main results

* `DerivedGeometry.Prestack.trivialFibrations_dgPairs`: pairs of dg points over a point.
* `DerivedGeometry.Prestack.exists_diagonal_pairPoint`: the pair point of an affine open.
* `DerivedGeometry.Prestack.exists_multiplication_pushouts`: the squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- The pairs of dg points of the self fibre product. -/
def dgPairs (f : X ⟶ Y) : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶
    Limits.pullback (dgPoints.algebra X) (dgPoints.algebra X) :=
  Limits.pullback.lift (dgPointsMap (fibreProduct.fst f f)) (dgPointsMap (fibreProduct.snd f f))
    (by rw [dgPointsMap_algebra, dgPointsMap_algebra])

/-- Over a point, dg points of the self fibre product are trivially fibred over pairs. -/
theorem trivialFibrations_dgPairs (hY : InfinityCat.IsEquivalence Y.proj) (f : X ⟶ Y) :
    SSet.trivialFibrations (dgPairs f) := by
  let tX := (dgPoints X).ι ≫ fst _ _
  let tT := (dgPoints (fibreProduct f f)).ι ≫ fst _ _
  let π := Limits.pullback.fst (imagesOfPair f.hom f.hom) (VerticalPath.ends Y.obj.hom)
  have hX := isPullback_dgPoints X
  let M : Limits.pullback (dgPoints.algebra X) (dgPoints.algebra X) ⟶
      Limits.pullback X.proj X.proj :=
    Limits.pullback.map _ _ _ _ tX tX (toAnimated k) hX.w.symm hX.w.symm
  have hbot : IsPullback M (Limits.pullback.fst _ _ ≫ dgPoints.algebra X)
      (Limits.pullback.fst X.proj X.proj ≫ X.proj) (toAnimated k) :=
    (isPullback_fst_map hX).flip.paste_vert hX
  have hfst : dgPairs f ≫ Limits.pullback.fst _ _ = dgPointsMap (fibreProduct.fst f f) :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : dgPairs f ≫ Limits.pullback.snd _ _ = dgPointsMap (fibreProduct.snd f f) :=
    Limits.pullback.lift_snd _ _ _
  have hout : IsPullback tT
      (dgPairs f ≫ Limits.pullback.fst _ _ ≫ dgPoints.algebra X)
      (π ≫ Limits.pullback.fst X.proj X.proj ≫ X.proj) (toAnimated k) := by
    rw [reassoc_of% hfst, dgPointsMap_algebra]
    exact isPullback_dgPoints (fibreProduct f f)
  refine trivialFibrations_of_isPullback (IsPullback.of_bot hout ?_ hbot)
    (trivialFibrations_pairs hY f)
  refine Limits.pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((isPullback_dgPointsMap (fibreProduct.fst f f)).w.trans
      ((congrArg (· ≫ tX) hfst).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (dgPairs f ≫ ·) (Limits.pullback.lift_fst _ _ _).symm).trans
          (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((isPullback_dgPointsMap (fibreProduct.snd f f)).w.trans
      ((congrArg (· ≫ tX) hsnd).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (dgPairs f ≫ ·) (Limits.pullback.lift_snd _ _ _).symm).trans
          (Category.assoc _ _ _).symm))))

variable [Algebra ℚ k] {f : X ⟶ Y}

/-- **The pair of two copies of an affine open over a point**: a dg point `zz` of the self fibre
product over the coproduct `R ⊗ R`, with an edge over the multiplication to the image of the
diagonal, initial among the pairs of points of the open, and at it a strongly initial vertex of
the slice of the replacement of the diagonal. -/
theorem exists_diagonal_pairPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (D : X ⟶ fibreProduct f f)
    (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : (tensorSemifree R R).1 ⟶ R.1)
      (zz : (dgPoints (fibreProduct f f) : SSet.{u + 1}) _⦋0⦌)
      (c : SSet.Edge zz ((dgPointsMap D).app _ y)),
      (dgPoints.algebra X).app _ y = algebraVertex R ∧
      (dgPoints.algebra (fibreProduct f f)).app _ zz = algebraVertex (tensorSemifree R R) ∧
      (dgPoints.algebra (fibreProduct f f)).app _ c.edge = (algebraEdge φ).edge ∧
      Nonempty (Edge.CompStruct
        (algebraEdge (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorLeft R.1 R.1))
        (algebraEdge φ) (Edge.id _)) ∧
      Nonempty (Edge.CompStruct
        (algebraEdge (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorRight R.1 R.1))
        (algebraEdge φ) (Edge.id _)) ∧
      (∃ x : SSet.Edge y ((dgPointsMap (fibreProduct.fst f f)).app _ zz),
        ∀ l : R.1 ⟶ (tensorSemifree R R).1,
          (dgPoints.algebra X).app _ x.edge = (algebraEdge (S := tensorSemifree R R) l).edge →
            Truncated.HomotopyCategory.homMk
                (algebraEdge (R := R) (S := tensorSemifree R R) l).toTruncated =
              Truncated.HomotopyCategory.homMk (algebraEdge (R := R) (S := tensorSemifree R R)
                (CommDGAlgCat.tensorLeft R.1 R.1)).toTruncated) ∧
      (∃ x : SSet.Edge y ((dgPointsMap (fibreProduct.snd f f)).app _ zz),
        ∀ l : R.1 ⟶ (tensorSemifree R R).1,
          (dgPoints.algebra X).app _ x.edge = (algebraEdge (S := tensorSemifree R R) l).edge →
            Truncated.HomotopyCategory.homMk
                (algebraEdge (R := R) (S := tensorSemifree R R) l).toTruncated =
              Truncated.HomotopyCategory.homMk (algebraEdge (R := R) (S := tensorSemifree R R)
                (CommDGAlgCat.tensorRight R.1 R.1)).toTruncated) ∧
      (∀ t, Nonempty (SSet.Edge y ((dgPointsMap (fibreProduct.fst f f)).app _ t)) →
        Nonempty (SSet.Edge y ((dgPointsMap (fibreProduct.snd f f)).app _ t)) →
          Nonempty (SSet.Edge zz t)) ∧
      (∀ t t' (e : SSet.Edge zz t) (e' : SSet.Edge t t') (e'' : SSet.Edge zz t'),
        Nonempty (Edge.CompStruct e e' e'')) ∧
      (∀ t t' (e : SSet.Edge y t) (e' : SSet.Edge t t') (e'' : SSet.Edge y t'),
        Nonempty (Edge.CompStruct e e' e'')) ∧
      ∃ w : (Limits.pullback (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const zz :
            Δ[0] ⟶ (dgPoints (fibreProduct f f) : SSet.{u + 1})))) _⦋0⦌,
        IsStronglyInitial w ∧
        (Limits.pullback.fst (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const zz : Δ[0] ⟶ _))).app _ w =
            (dgPointsMap (pathReplacement.incl D)).app _ y ∧
        (slicePointEdge ((Limits.pullback.snd (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const zz : Δ[0] ⟶ _))).app _ w)).edge = c.edge := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj from (dgPoints.algebra X).app _ y).obj ⟨⟨0⟩⟩
  have hR : (dgPoints.algebra X).app _ y = algebraVertex R := CoherentNerve.eq_vertexOf_obj _
  -- the open and its initial dg point
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  have hup : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P := fun _ _ e h => hP.mem_of_edge e h
  let U := subprestack X hup
  let j := subprestackMap X hup
  have := mono_dgPointsMap_subprestackMap X hup
  have hj := leftFibrations_dgPointsMap_subprestackMap X hup
  have hl : (SSet.const ⟨y.1.1, hmem⟩ : Δ[0] ⟶ U.points) ≫ Hom.points j =
      SSet.const y ≫ (dgPoints X).ι ≫ fst _ _ := by
    exact (SSet.const_comp _ _).trans (SSet.const_comp _ _).symm
  let o := SSet.yonedaEquiv ((isPullback_dgPointsMap j).lift _ _ hl)
  have hoy : (dgPointsMap j).app _ o = y := by
    rw [← SSet.yonedaEquiv_comp, IsPullback.lift_snd, SSet.yonedaEquiv_const]
  have ho : IsStronglyInitial o := by
    refine (isEquivalence_dgPoints_fst hT U).isStronglyInitial_of_app ?_
    rw [← SSet.yonedaEquiv_comp, IsPullback.lift_fst]
    exact (congrArg IsStronglyInitial (SSet.yonedaEquiv_const _)).mpr hinit
  -- the coproduct
  obtain ⟨w₀, hw₀, hw₁, hw₂⟩ := CoherentNerve.exists_isStronglyInitial_binaryCoproduct_edges
    (algebraMapHom (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorLeft R.1 R.1))
    (algebraMapHom (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorRight R.1 R.1))
    (bijective_sComp_tensor R R)
  have hD : dgPointsMap D ≫ dgPairs f = Limits.pullback.diagonal (dgPoints.algebra X) := by
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [dgPairs, Category.assoc, Limits.pullback.lift_fst, ← dgPointsMap_comp, hD₁,
        dgPointsMap_id, Limits.pullback.diagonal_fst]
    · rw [dgPairs, Category.assoc, Limits.pullback.lift_snd, ← dgPointsMap_comp, hD₂,
        dgPointsMap_id, Limits.pullback.diagonal_snd]
  have hi : InfinityCat.IsEquivalence (dgPointsMap (pathReplacement.incl D)) := by
    have : Quasicategory (dgPoints X : SSet.{u + 1}) :=
      quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra X)
    have : Quasicategory (dgPoints (pathReplacement D) : SSet.{u + 1}) :=
      quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra _)
    refine InfinityCat.IsEquivalence.of_comp_right
      (InfinityCat.isEquivalence_of_trivialFibration
        (dgPointsMap (fibreProduct.snd (𝟙 _) D)) fun n =>
          trivialFibrations_of_isPullback (isPullback_dgPointsMap (fibreProduct.snd (𝟙 _) D))
            (pathFibreProduct.trivialFibrations_snd_id D.hom (fibreProduct f f).property) _
            (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [← dgPointsMap_comp, pathReplacement.incl_snd, dgPointsMap_id]
    exact isEquivalence_identity _
  obtain ⟨m, σ, hm, hv, ⟨h₁, h₂⟩, ⟨x₁, g₁, hx₁⟩, ⟨x₂, g₂, hx₂⟩, hmap, htri, cw, hcw, hcw₁, hσ⟩ :=
    exists_diagonal_pair (leftFibrations_dgPointsAlgebra X) hj ho
      ((congrArg ((dgPoints.algebra X).app _) hoy).trans hR) _ _ hw₀ hw₁ hw₂
      (trivialFibrations_dgPairs hY f) hD hi (pathReplacement.leftFibrations_dgPoints D)
      (by rw [← dgPointsMap_comp, pathReplacement.incl_proj])
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((σ.map _).ofEq hm hv)
  rw [← hoy]
  have hfst : dgPairs f ≫ Limits.pullback.fst _ _ = dgPointsMap (fibreProduct.fst f f) :=
    Limits.pullback.lift_fst _ _ _
  have hsnd : dgPairs f ≫ Limits.pullback.snd _ _ = dgPointsMap (fibreProduct.snd f f) :=
    Limits.pullback.lift_snd _ _ _
  have halg : dgPairs f ≫ Limits.pullback.fst _ _ ≫ dgPoints.algebra X =
      dgPoints.algebra (fibreProduct f f) := by
    rw [dgPairs, Limits.pullback.lift_fst_assoc, dgPointsMap_algebra]
  refine ⟨R, φ, m, σ, (congrArg ((dgPoints.algebra X).app _) hoy).trans hR,
    (congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶
      DGAlgebra k => ψ.app _ m) halg).symm.trans hm,
    (congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶
      DGAlgebra k => ψ.app _ σ.edge) halg).symm.trans hφ.symm,
    h₁.map fun t => Edge.CompStruct.mk t.simplex t.d₂ (t.d₀.trans hφ.symm) t.d₁,
    h₂.map fun t => Edge.CompStruct.mk t.simplex t.d₂ (t.d₀.trans hφ.symm) t.d₁,
    ⟨x₁.ofEq rfl (congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶
      (dgPoints X : SSet.{u + 1}) => ψ.app _ m) hfst), fun l hl => ?_⟩,
    ⟨x₂.ofEq rfl (congrArg (fun ψ : (dgPoints (fibreProduct f f) : SSet.{u + 1}) ⟶
      (dgPoints X : SSet.{u + 1}) => ψ.app _ m) hsnd), fun l hl => ?_⟩,
    fun t e₁ e₂ => hmap t ?_ ?_, htri,
    fun t t' e e' e'' => nonempty_compStruct_of_open hj ho e e' e'', cw, hcw, hcw₁, hσ⟩
  · exact (congrArg (fun e : SSet.Edge _ _ => Truncated.HomotopyCategory.homMk e.toTruncated)
      (SSet.Edge.ext hl.symm)).trans hx₁
  · exact (congrArg (fun e : SSet.Edge _ _ => Truncated.HomotopyCategory.homMk e.toTruncated)
      (SSet.Edge.ext hl.symm)).trans hx₂
  · rwa [hfst]
  · rwa [hsnd]

/-- **The diagonal over a point at an affine open is cut out by the multiplication.** -/
theorem exists_multiplication_pushouts (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hY : InfinityCat.IsEquivalence Y.proj) (D : X ⟶ fibreProduct f f)
    (hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X) (hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : (tensorSemifree R R).1 ⟶ R.1),
      (dgPoints.algebra X).app _ y = algebraVertex R ∧
      Nonempty (Edge.CompStruct
        (algebraEdge (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorLeft R.1 R.1))
        (algebraEdge φ) (Edge.id _)) ∧
      Nonempty (Edge.CompStruct
        (algebraEdge (R := R) (S := tensorSemifree R R) (CommDGAlgCat.tensorRight R.1 R.1))
        (algebraEdge φ) (Edge.id _)) ∧
      ∀ w : (Limits.pullback (dgPointsMap (pathReplacement.proj D))
          (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) :
            Δ[0] ⟶ (dgPoints (fibreProduct f f) : SSet.{u + 1})))) _⦋0⦌,
        IsStronglyInitial w → ∃ s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⟶ DGAlgebra k,
          IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
            s.app _ (unitSquareEdge 0 0 1 0).edge = (algebraEdge φ).edge ∧
            s.app _ (unitSquareEdge 0 0 0 1).edge = (algebraEdge φ).edge ∧
            s.app _ (unitSquareEdge 1 0 1 1).edge =
              (dgPoints.algebra (fibreProduct f f)).app _ (slicePointEdge
                ((Limits.pullback.snd (dgPointsMap (pathReplacement.proj D))
                  (altSlice.forget (SSet.const ((dgPointsMap D).app _ y) : Δ[0] ⟶ _))).app _
                    w)).edge := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints (fibreProduct f f) : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (leftFibrations_dgPointsAlgebra _)
  obtain ⟨R, φ, zz, c, hR, -, hφ, h₁, h₂, -, -, -, -, -, cw, hcw, -, hσ⟩ :=
    exists_diagonal_pairPoint hT hY D hD₁ hD₂ y hy
  refine ⟨R, φ, hR, h₁, h₂, fun w hw => ?_⟩
  obtain ⟨s, hs, hs₁, hs₂, hs₃⟩ := exists_isPushoutSquare_of_initial_slices
    (leftFibrations_dgPointsAlgebra (fibreProduct f f))
    (pathReplacement.leftFibrations_dgPoints D) hcw c hσ hw
  exact ⟨s, hs, hs₁.trans hφ, hs₂.trans hφ, hs₃⟩

end DerivedGeometry.Prestack
