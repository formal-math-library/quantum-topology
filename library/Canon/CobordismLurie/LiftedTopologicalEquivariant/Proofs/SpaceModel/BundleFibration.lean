import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Maps
import Canon.CobordismLurie.LiftedTopologicalEquivariant.Proofs.SpaceModel.Torsor
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.RestrictionFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift

/-!
# The singular complexes of a principal bundle in a larger universe are Kan fibrations

The extended singular complex of a principal bundle is a torsor, hence a Kan fibration; as
restriction to standard simplices is a trivial fibration, so is the singular complex on standard
simplices; and both stay Kan fibrations in a larger universe.

## Main results

* `CobordismLurie.SpaceModel.fibration_extL_proj`: the lifted extended singular complex.
* `CobordismLurie.SpaceModel.fibration_sing_proj`: the singular complex of the lifted bundle.
-/

universe w u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra Limits HigherCat HigherBord

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLurie.SpaceModel

/-- A Kan fibration of small simplicial sets stays one in a larger universe. -/
theorem fibration_liftSSet_map {K L : SSet.{0}} (f : K ⟶ L) [Fibration f] :
    Fibration (liftSSet.map.{w} f) := by
  have hf := (SSet.modelCategoryQuillen.fibration_iff f).1 inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  have hk : SSet.modelCategoryQuillen.J.{0} (Λ[n + 1, k] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι := by
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
    exact ⟨n, ⟨k⟩⟩
  have := hf _ hk
  have := SSet.hasLiftingProperty_uliftFunctor_map.{w} (Λ[n + 1, k].ι) f
  change HasLiftingProperty _ (SSet.uliftFunctor.{w, 0}.map f)
  exact HasLiftingProperty.of_arrow_iso_left (SSet.hornUliftArrowIso k) _

/-- A map is a Kan fibration when it is covered by one along two trivial fibrations. -/
theorem fibration_of_cover {E E' B B' : SSet.{u}} {f : E ⟶ B} {f' : E' ⟶ B'} (a : E ⟶ E')
    (b : B ⟶ B') (w : f ≫ b = a ≫ f')
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
    (hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b) [Fibration f] : Fibration f' := by
  have hf := (SSet.modelCategoryQuillen.fibration_iff f).1 inferInstance
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  have := hf i hi
  have : Mono i := by
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    infer_instance
  refine ⟨fun {p q} sq => ?_⟩
  have := ha (⊥ : A.Subcomplex).ι (inferInstanceAs (Mono _))
  have sq₁ : CommSq (SSet.Subcomplex.isInitialBot.to E) (⊥ : A.Subcomplex).ι a p :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  have := hb i (inferInstanceAs (Mono i))
  have sq₂ : CommSq (sq₁.lift ≫ f) i b q :=
    ⟨by rw [Category.assoc, w, ← Category.assoc, sq₁.fac_right, sq.w]⟩
  have sq₃ : CommSq sq₁.lift i f sq₂.lift := ⟨sq₂.fac_left.symm⟩
  refine ⟨⟨⟨sq₃.lift ≫ a, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, sq₃.fac_left, sq₁.fac_right]
  · rw [Category.assoc, ← w, ← Category.assoc, sq₃.fac_right, sq₂.fac_right]

/-- A map to a small space is a map to the lifted space. -/
def continuousMapULift {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] :
    C(Z, X) ≃ C(Z, ULift.{w} X) where
  toFun σ := ⟨fun z => ULift.up (σ z), continuous_uliftUp.comp σ.continuous⟩
  invFun σ := ⟨fun z => (σ z).down, continuous_uliftDown.comp σ.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A lifted singular simplex of a small space is a singular simplex of the lifted space. -/
def singULiftIso (X : Type) [TopologicalSpace X] :
    liftSSet.{w} (TopCat.toSSet.obj (TopCat.of X)) ≅ sing (ULift.{w} X) :=
  NatIso.ofComponents
    (fun c => Equiv.toIso
      (Equiv.ulift.trans (((TopCat.of X).toSSetObjEquiv c).trans
        (continuousMapULift.{w}.trans ((TopCat.of (ULift.{w} X)).toSSetObjEquiv c).symm))))
    fun _ => rfl

variable {G P X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P]
  [MulAction G P] [ContinuousSMul G P] [TopologicalSpace X] {π : P → X}

/-- The lifted extended singular complex of a principal bundle is a Kan fibration. -/
theorem fibration_extL_proj (h : IsPrincipalBundle G π) :
    Fibration (projL.{w} h) :=
  have := Torsor.fibration_extSing (π := ⟨π, h.continuous⟩) h
  fibration_liftSSet_map _

/-- The singular complex on standard simplices of a principal bundle is a Kan fibration. -/
theorem fibration_toSSet_proj (h : IsPrincipalBundle G π) :
    Fibration (TopCat.toSSet.map
      (TopCat.ofHom (⟨π, h.continuous⟩ : C(P, X)))) :=
  have := Torsor.fibration_extSing (π := ⟨π, h.continuous⟩) h
  fibration_of_cover (f := extSing.map ⟨π, h.continuous⟩) (extSing.toSing P) (extSing.toSing X) rfl
    (TopEq.rlp_monomorphisms_toSing P) (TopEq.rlp_monomorphisms_toSing X)

/-- The singular complex of a lifted principal bundle is a Kan fibration. -/
theorem fibration_sing_proj (h : IsPrincipalBundle G π) :
    Fibration (singProj.{w} h) := by
  have := fibration_toSSet_proj h
  have hf := (SSet.modelCategoryQuillen.fibration_iff _).1
    (fibration_liftSSet_map.{w} (TopCat.toSSet.map (TopCat.ofHom (⟨π, h.continuous⟩ : C(P, X)))))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk' _ _ (singULiftIso P) (singULiftIso X) rfl)).1 hf

end CobordismLurie.SpaceModel
