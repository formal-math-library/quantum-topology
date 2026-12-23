import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteCoproduct
import Canon.Lemmas.DerivedGeometry.EtaleLift.PathClasses
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.Postnikov.ZeroHomology
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginCoordinates.SmoothIndecomposables

/-!
# Backward lifts of points corepresented by smooth algebras

Let `H` be a smooth algebra over a field of characteristic zero and `f` a map of connective dg
algebras that is bijective on `H₀`, for instance a step of a Postnikov tower or the bottom of one
of its squares.  The tests of positive degree of the resolution of `H` are null, so every map from
it to the target of `f` factors through the source up to homotopy.  So in a left fibration with a
strongly initial point over `H`, for instance `Spec H`, every point over the animated algebra of the
target is the end of an edge over that of `f`.

## Main results

* `SSet.leftFibrations.exists_edge_over_of_factor`: lifts from factorisations of arrows.
* `DerivedGeometry.exists_map_class_eq`: maps out of the resolution factor up to homotopy.
* `DerivedGeometry.exists_edge_over_of_isStronglyInitial`: the backward lifts.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat CommDGAlgCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- A point of a left fibration with strongly initial point `i` is the end of an edge over `γ` as
soon as every arrow from the image of `i` to the end of `γ` factors through `γ`. -/
theorem leftFibrations.exists_edge_over_of_factor (hq : leftFibrations q) {i : X _⦋0⦌}
    (hi : IsStronglyInitial i) {a b c : B _⦋0⦌} (ha : q.app _ i = a) (γ : Edge b c)
    (h : ∀ α : Edge a c, ∃ β : Edge a b, Nonempty (Edge.CompStruct β γ α)) (y : X _⦋0⦌)
    (hy : q.app _ y = c) : ∃ (x : X _⦋0⦌) (e : Edge x y), q.app _ e.edge = γ.edge := by
  subst ha hy
  obtain ⟨d⟩ := hi.nonempty_edge y
  obtain ⟨β, ⟨s⟩⟩ := h (d.map q)
  obtain ⟨e₀, he₀, he⟩ := hq.exists_lift_edge i β.edge β.src_eq
  obtain rfl : q.app _ (X.δ 0 e₀) = b :=
    (δ_naturality_apply q 0 e₀).trans ((congrArg (B.δ 0) he).trans β.tgt_eq)
  let e₁ : Edge i (X.δ 0 e₀) := Edge.mk e₀ he₀ rfl
  obtain rfl : e₁.map q = β := Edge.ext he
  obtain ⟨e, he', -⟩ := hq.exists_comparison e₁ d s
  exact ⟨_, e, he'⟩

end SSet

namespace DerivedGeometry

open CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section

variable {k : Type u} [Field k] [CharZero k] (H : Type u) [CommRing H] [Algebra k H]
  [Algebra.Smooth k H]

/-- **Maps out of the resolution of a smooth algebra factor through maps bijective on `H₀`.** -/
theorem exists_map_class_eq {P P' : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥)
    (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    (φ : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P') :
    ∃ v : semifreeResolution (ofAlgebra k H) ⟶ semifreeResolution P,
      classOfHom (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P')
          (v ≫ resolutionMap f)) =
        classOfHom
          (homOfMap (X := resolvedAlgebra (ofAlgebra k H)) (Y := resolvedAlgebra P') φ) := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree
    (isSemifree_semifreeResolution (ofAlgebra k H))
  obtain ⟨GS⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution P)
  obtain ⟨GS'⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution P')
  have hneg := eq_zero_of_isSemifree_of_neg (isSemifree_groundAlgebra k)
  let E := Factorization.extension (fromGround (ofAlgebra k H))
  let u := resolutionMap f
  have hnull : ∀ j : ℕ, 1 ≤ j → NullTests E.incl GA.classZero j := fun j hj =>
    nullTests_of_isFlatMap_of_smooth GA (isSemifree_groundAlgebra k) (isFlatMap_resolution_incl H)
      (smooth_mapZeroHomology_resolution_incl H) hj
  have hbij : RingHom.RespectsIso (fun f => Function.Bijective f) :=
    ⟨fun _ i h => i.bijective.comp h, fun _ i h => h.comp i.bijective⟩
  let e := AlgEquiv.ofBijective (mapZeroHomology u)
    ((mapZeroHomology_iff_homologyZeroMap hbij u).2
      (bijective_homologyZeroMap_resolutionMap hP' hP hf))
  let ψ := e.symm.toAlgHom.comp (mapZeroHomology φ)
  obtain ⟨v, hv, hvψ⟩ := exists_lift_zeroHomology (E := E) GA GS hneg
    (fromGround (semifreeResolution P)) ψ
    (AlgHom.ext fun t => by
      obtain ⟨c, rfl⟩ := bijective_algebraMap_zeroHomology_groundAlgebra.2 t
      rw [AlgHom.commutes, AlgHom.commutes])
    fun j hj => hnull j (le_trans one_le_two hj)
  have h₀ : mapZeroHomology (v ≫ u) = mapZeroHomology φ := by
    refine zeroHomology_hom_ext fun c => Eq.trans (b := mapZeroHomology u
      (mapZeroHomology v (CommDGAlgCat.toZeroHomology _ c))) rfl ?_
    rw [hvψ]
    exact e.apply_symm_apply _
  obtain ⟨K, -, hK₀, hK₁⟩ := exists_homotopy_of_zeroHomology_eq (E := E) GA GS' hneg (v ≫ u) φ
    (groundAlgebra_hom_ext _ _) h₀ hnull
  exact ⟨v, classOfHom_eq_of_path (X := resolvedAlgebra (ofAlgebra k H))
    (Z := resolvedAlgebra P') K hK₀ hK₁⟩

/-- **Backward lifts of points corepresented by a smooth algebra.** In a left fibration with a
strongly initial point over a smooth algebra, every point over the target of a map bijective on
`H₀` is the end of an edge over that map. -/
theorem exists_edge_over_of_isStronglyInitial (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : SSet.{u + 1}} {q : X ⟶ animatedAlgebras k} (hq : SSet.leftFibrations q) {i : X _⦋0⦌}
    (hi : IsStronglyInitial i)
    (ha : q.app _ i = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k H)))
    {P P' : CommDGAlgCat.{u} k} (hP : ∀ i < 0, P.obj.deg i = ⊥)
    (hP' : ∀ i < 0, P'.obj.deg i = ⊥) {f : P ⟶ P'} (hf : Function.Bijective (homologyZeroMap f))
    (y : X _⦋0⦌) (hy : q.app _ y = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P'))) :
    ∃ (x : X _⦋0⦌) (e : SSet.Edge x y),
      q.app _ e.edge = ((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
        (resolutionMap f)).map (toAnimated k)).edge := by
  have := animatedAlgebras.quasicategory k
  refine hq.exists_edge_over_of_factor hi ha _ (fun α => ?_) y hy
  obtain ⟨η⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).nonempty_iso_hoFunctor
  let X := resolvedAlgebra (ofAlgebra k H)
  let χ : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1}))
      ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (CommAlgCat.of k H))) ≅
      modelled X :=
    (η.app (HomotopyCategory.mk (nerveEquiv.symm (CommAlgCat.of k H)))).symm ≪≫
      eqToIso (mk_resolvedPoints_toAnimated (CommAlgCat.of k H))
  obtain ⟨φ, hφ⟩ := exists_modelledMap_eq hT (X := X) (Y := resolvedAlgebra P')
    (χ.inv ≫ HomotopyCategory.homMk α.toTruncated)
  obtain ⟨v, hv⟩ := exists_map_class_eq H hP hP' hf φ
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq
    (χ.hom ≫ modelledMap (X := X) (Y := resolvedAlgebra P) v)
  refine ⟨β, (TwoCells.nonempty_compStruct_iff β _ α).2 ?_⟩
  have hγ : HomotopyCategory.homMk ((algebraEdge (R := resolvedAlgebra P)
      (S := resolvedAlgebra P') (resolutionMap f)).map (toAnimated k)).toTruncated =
      modelledMap (X := resolvedAlgebra P) (Y := resolvedAlgebra P') (resolutionMap f) := rfl
  refine ((congrArg (· ≫ _) hβ).trans (congrArg (_ ≫ ·) hγ)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have h₁ : modelledMap (X := X) (Y := resolvedAlgebra P) v ≫
      modelledMap (X := resolvedAlgebra P) (Y := resolvedAlgebra P') (resolutionMap f) =
      modelledMap (X := X) (Y := resolvedAlgebra P') (v ≫ resolutionMap f) :=
    (modelledMap_comp (X := X) (Y := resolvedAlgebra P) (Z := resolvedAlgebra P') v
      (resolutionMap f)).symm
  have h₂ : modelledMap (X := X) (Y := resolvedAlgebra P') (v ≫ resolutionMap f) =
      modelledMap (X := X) (Y := resolvedAlgebra P') φ :=
    congrArg (hoToAnimated k).map hv
  refine (congrArg (χ.hom ≫ ·) ((h₁.trans h₂).trans hφ)).trans ?_
  exact χ.hom_inv_id_assoc _

end

end DerivedGeometry

end
