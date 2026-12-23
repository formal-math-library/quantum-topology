import Canon.Lemmas.InfinityCat.EvaluationEquivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Maps to a mapping object are families

Over a quasicategory `S` the maps from `T` to the mapping object of `N` and `V` are, up to homotopy,
the maps from `T ×_S N` to `V`; and they are the maps from `A` if `V` is local along a map from `A`
to `T ×_S N`.

## Main definitions

* `InfinityCat.mappingFibration.familyClass κ f`: the class of the family of `f` along `κ`.

## Main results

* `InfinityCat.mappingFibration.familyClass_surjective_and_eq_iff`: maps are classes of families.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}} [Quasicategory S] {T N V A : Over S}

/-- Maps to a left fibration are in one component if and only if they are homotopic. -/
theorem π₀_mk_vertexOfMap_eq_iff (hV : leftFibrations V.hom) {f g : T ⟶ V} :
    π₀.mk (vertexOfMap f.left (Over.w f)) = π₀.mk (vertexOfMap g.left (Over.w g)) ↔
      AreNaturallyEquivalentOver V.hom f.left g.left := by
  have := hV.kanComplex_mapOver T.hom
  have hv : ∀ f : T ⟶ V, mapOverVertex (vertexOfMap f.left (Over.w f)) = f.left := fun f => by
    simp only [mapOverVertex, lift_fst_assoc, Category.id_comp]
  constructor
  · intro h
    obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
    obtain ⟨K, hK, h₀, h₁⟩ := exists_homotopy_of_mapOverEdge e
    exact areNaturallyEquivalentOver_of_overHomotopy hV K (h₀.trans (hv f)) (h₁.trans (hv g)) hK
  · rintro ⟨-, H, h₀, h₁, hH, -⟩
    exact π₀_mk_eq_of_homotopy H (hH.trans (congrArg (fst _ _ ≫ ·) (Over.w f)))
      (h₀.trans (hv f).symm) (h₁.trans (hv g).symm)

namespace mappingFibration

variable (κ : A ⟶ Over.mk (pullback.snd T.hom N.hom ≫ N.hom))

/-- The class of the family of a map to the mapping object, restricted along `κ`. -/
abbrev familyClass (f : T ⟶ mappingFibration N V) : π₀ (mapOver A.hom V.hom) :=
  π₀.mk (vertexOfMap (κ ≫ uncurry f).left (Over.w _))

variable {κ}

/-- **Maps to the mapping object are, up to homotopy, their families**, restricted along a map
along which `V` is local. -/
theorem familyClass_surjective_and_eq_iff (hT : leftFibrations T.hom) (hV : leftFibrations V.hom)
    (hκ : IsLocalAlong κ V) :
    Function.Surjective (familyClass (V := V) κ) ∧ ∀ f g : T ⟶ mappingFibration N V,
      familyClass κ f = familyClass κ g ↔
        AreNaturallyEquivalentOver (mappingFibration N V).hom f.left g.left := by
  have := hV.kanComplex_mapOver A.hom
  have := hV.kanComplex_mapOver (pullback.snd T.hom N.hom ≫ N.hom)
  have := hV.kanComplex_mapOver (Over.mk (pullback.snd T.hom N.hom ≫ N.hom)).hom
  have hb := ((isHomotopyEquivalence_evaluationMap_eval (N := N) T hT hV).isWeakEquivalence.comp
    ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        ((isLocalAlong_iff_isEquivalence_precomp κ V).1 hκ))).bijective_mapπ₀
  have hf : ∀ f : T ⟶ mappingFibration N V, mapπ₀ (evaluationMap (evalMap N V) (evalMap_hom N V) T ≫
      mapOver.precomp κ.left (Over.w κ) V.hom) (π₀.mk (vertexOfMap f.left (Over.w f))) =
        familyClass κ f := fun f => by
    rw [mapπ₀_mk]
    refine congrArg π₀.mk (Subtype.ext ?_)
    let v : (Δ[0] : SSet.{u}) ⟶ mapOver T.hom (mappingFibration N V).hom :=
      SSet.yonedaEquiv.symm (vertexOfMap f.left (Over.w f))
    have hp : (pullback T.hom N.hom ◁ v) ≫ evaluationPair T = fst _ _ ≫ pullback.lift
        (pullback.fst T.hom N.hom ≫ f.left) (pullback.snd T.hom N.hom)
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Over.w f)).trans pullback.condition)) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, evaluationPair_fst,
          whisker_exchange_assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev, whiskerRight_fst_assoc]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, evaluationPair_snd,
          whiskerLeft_fst_assoc]
    change (κ.left ▷ _) ≫ (pullback T.hom N.hom ◁ v) ≫ evaluationPair T ≫ evalMap N V =
      fst _ _ ≫ (κ ≫ uncurry f).left
    rw [reassoc_of% hp]
    exact whiskerRight_fst_assoc _ _ _
  refine ⟨fun x => ?_, fun f g => ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 x
    obtain ⟨v, rfl⟩ := π₀.mk_surjective y
    refine ⟨Over.homMk (mapOverVertex v) (mapOverVertex_comp v), ?_⟩
    rw [← hf]
    exact congrArg (fun w => mapπ₀ _ (π₀.mk w)) (vertexOfMap_mapOverVertex v _)
  · rw [← hf, ← hf, hb.1.eq_iff, π₀_mk_vertexOfMap_eq_iff (leftFibrations_hom hV)]

omit [Quasicategory S] in
/-- The class of a composite is the restriction of the class. -/
theorem precomp_familyClass {T' A' : Over S} {κ' : A' ⟶ Over.mk (pullback.snd T'.hom N.hom ≫ N.hom)}
    (g : T' ⟶ T) (a : A' ⟶ A) (h₁ : κ'.left ≫ pullback.fst _ _ ≫ g.left = a.left ≫ κ.left ≫
      pullback.fst _ _) (h₂ : κ'.left ≫ pullback.snd _ _ = a.left ≫ κ.left ≫ pullback.snd _ _)
    (f : T ⟶ mappingFibration N V) :
    mapπ₀ (mapOver.precomp a.left (Over.w a) V.hom) (familyClass κ f) =
      familyClass κ' (g ≫ f) := by
  rw [mapπ₀_mk]
  refine congrArg π₀.mk (Subtype.ext ?_)
  change (a.left ▷ Δ[0]) ≫ fst _ _ ≫ (κ ≫ uncurry f).left = fst _ _ ≫ (κ' ≫ uncurry (g ≫ f)).left
  rw [whiskerRight_fst_assoc]
  refine congrArg (fst _ _ ≫ ·) ?_
  simp only [uncurry, Over.comp_left, Over.homMk_left, ← Category.assoc]
  refine congrArg (· ≫ (eval N V).left) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ f.left) (((Category.assoc _ _ _).trans h₁).trans
      (Category.assoc _ _ _).symm).symm
  · simp only [Category.assoc, pullback.lift_snd]
    exact h₂.symm

end mappingFibration

end InfinityCat

end
