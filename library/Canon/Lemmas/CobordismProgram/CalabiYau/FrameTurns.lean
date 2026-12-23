import Canon.Bordism.Higher.ForgetFraming
import Canon.Lemmas.CobordismProgram.CalabiYau.TurningDisc
import Canon.Lemmas.HigherCat.CoherentEvalEdge

/-!
# Turned discs over every frame

A round disc over a point with the trivial plane bundle is carried along an orthonormal frame of
any plane bundle to a round disc over the base point of the frame.  So at every frame the disc
turns by half a turn along an edge of round discs with different ends, and a coherent family over
the round discs has values at the two ends in one path component.

## Main definitions

* `CobordismProgram.pushDisc x b`: the round discs over a frame.

## Main results

* `CobordismProgram.exists_turned_discs`: two different discs at a frame joined by a turn, the
  first with a cut circle.
* `CobordismProgram.π₀_mk_evalAt_eq_of_edge`: values at joined vertices lie in one component.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CobordismProgram

section Edge

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{0}}

/-- The values of a coherent transformation at the two ends of an edge lie in one component. -/
theorem π₀_mk_evalAt_eq_of_edge (G : D ⥤ SSet.{0}) (d : D) (σ : F.obj d _⦋1⦌)
    (φ : (coherentNat F G) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt (G := G) d
        ((F.obj d).map (SimplexCategory.δ (1 : Fin 2)).op σ)).app _ φ) =
      SSet.π₀.mk ((coherentNat.evalAt (G := G) d
        ((F.obj d).map (SimplexCategory.δ (0 : Fin 2)).op σ)).app _ φ) := by
  let g : Δ[1] ⟶ G.obj d :=
    lift (SSet.const φ) (𝟙 Δ[1]) ≫ coherentNat.evalAlong d (SSet.yonedaEquiv.symm σ)
  have key : ∀ v : (Δ[1] : SSet.{0}) _⦋0⦌, g.app _ v =
      (coherentNat.evalAt (G := G) d ((SSet.yonedaEquiv.symm σ).app _ v)).app _ φ := fun v => by
    rw [← coherentNat.lift_const_evalAlong d (SSet.yonedaEquiv.symm σ) v]
    exact congrArg (fun t => (coherentNat.evalAlong d (SSet.yonedaEquiv.symm σ)).app _ t)
      (Prod.ext (const_app_vertex φ v) (const_app_vertex v φ).symm)
  have key' : ∀ f : ⦋0⦌ ⟶ ⦋1⦌,
      (G.obj d).map f.op (g.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (coherentNat.evalAt (G := G) d ((F.obj d).map f.op σ)).app _ φ := fun f => by
    refine (NatTrans.naturality_apply g f.op _).symm.trans ((key _).trans ?_)
    refine congrArg (fun t => (coherentNat.evalAt (G := G) d t).app _ φ) ?_
    exact (NatTrans.naturality_apply (SSet.yonedaEquiv.symm σ) f.op _).trans
      (congrArg ((F.obj d).map f.op) (SSet.yonedaEquiv.apply_symm_apply σ))
  exact SSet.π₀.sound (SSet.Edge.mk (g.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
    (key' (SimplexCategory.δ 1)) (key' (SimplexCategory.δ 0)))

end Edge

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x))

/-- Following the structures along a frame keeps the noncompact part. -/
theorem isNoncompactTuple_frameMap {m l : ℕ} {k : Fin 2 → ℕ}
    {p : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 2 m k l} (hp : IsNoncompactTuple p) :
    IsNoncompactTuple (p.postcomp (fun q => frameMap x b q.2) (isFibrewiseIso_frameMap x b l)) := by
  simpa only [IsNoncompactTuple, ReachesSource, cellFibre, StableStrTuple.postcomp,
    GraphInf.support_image_post] using hp

/-- A round disc over a point carried along a frame. -/
def pushDisc {L : SimplexCategoryᵒᵖ}
    (σ : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).obj L) :
    (roundDiscs E : SSet.{0}).obj L :=
  ⟨⟨σ.1.1.postcomp (fun q => frameMap x b q.2) (isFibrewiseIso_frameMap x b _),
      isNoncompactTuple_frameMap x b σ.1.2⟩, σ.2.1, fun s => by
    obtain ⟨v, c, y, a₀, hv, hc, ha, h⟩ := σ.2.2 s
    refine ⟨v, c, x, fun i => b.repr.symm (a₀ i), hv, hc,
      ha.comp_linearIsometry b.repr.symm.toLinearIsometry, fun z hz => ⟨?_, ?_⟩⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨w, a, hw, rfl⟩ := (h z₀ hz).1 hz₀
      refine ⟨w, a, hw, ?_⟩
      simp [GraphInf.post, roundPoint, frameMap, map_add, map_smul]
    · rintro ⟨w, a, hw, rfl⟩
      refine ⟨roundPoint _ v c y a₀ s w a, (h _ rfl).2 ⟨w, a, hw, rfl⟩, ?_⟩
      simp [GraphInf.post, roundPoint, frameMap, map_add, map_smul]⟩

/-- Carrying along a frame commutes with the simplicial maps. -/
theorem pushDisc_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).obj L) :
    (roundDiscs E : SSet.{0}).map f (pushDisc x b σ) =
      pushDisc x b
        ((roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map f σ) :=
  Subtype.ext (Subtype.ext (StableStrTuple.postcomp_spatial (isFibrewiseIso_frameMap x b _)
    f.unop.toOrderHom σ.1.1))

/-- Carrying along a frame forgets nothing. -/
theorem pushDisc_injective {L : SimplexCategoryᵒᵖ} :
    Function.Injective (pushDisc (L := L) x b) := by
  intro σ τ h
  refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
  have h' := congrArg (fun q : (roundDiscs E : SSet.{0}).obj L => q.1.1.1) h
  refine Prod.ext (congrArg Prod.fst h' :) (funext fun β => ?_)
  refine Set.image_injective.2 (fun z z' e => ?_) (congrFun (congrArg Prod.snd h') β)
  refine Prod.ext (congrArg Prod.fst e :) ?_
  have h2 := congrArg Prod.snd e
  simp only [GraphInf.post, frameMap, TotalSpace.mk_inj] at h2
  exact TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq (b.repr.symm.injective h2))

/-- Carried along a frame, the model disc over the point is the model disc at that frame. -/
theorem pushDisc_pointDisc : pushDisc x b pointDisc = modelDisc x b := by
  refine Subtype.ext
    (Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => Set.ext fun z => ?_))))
  refine Iff.trans ⟨?_, ?_⟩ (mem_discTuple_iff x b β z).symm
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨s, w, a, hw, rfl⟩ := (mem_discTuple_iff _ _ β z₀).1 hz₀
    exact ⟨s, w, a, hw, by simp [GraphInf.post, roundPoint, frameMap, map_add, map_smul]⟩
  · rintro ⟨s, w, a, hw, rfl⟩
    let e : OrthonormalBasis (Fin 2) ℝ
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)) PUnit.unit) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    refine ⟨roundPoint (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) coordPair ![1, 0]
      PUnit.unit e s w a, (mem_discTuple_iff PUnit.unit e β _).2 ⟨s, w, a, hw, rfl⟩, ?_⟩
    simp [e, GraphInf.post, roundPoint, frameMap, map_add, map_smul]

/-- The turning disc starts at the model disc over the point. -/
theorem turningDisc_start :
    (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
      (SimplexCategory.δ (1 : Fin 2)).op turningDisc = pointDisc := by
  have hs : ∀ s : ExtSimplex 0,
      (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom s).1 1 = 0 := fun s => by
    simp [ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter,
      show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = (0 : Fin 2) from rfl]
  have hγ : halfTurn.comp ⟨ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom,
      ExtSimplex.continuous_map _⟩ = ContinuousMap.const (ExtSimplex 0) 1 := by
    ext s i j
    fin_cases i <;> fin_cases j <;> simp [halfTurn, turnMatrix, hs]
  have hc : (roundDiscs (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) : SSet.{0}).map
      (SimplexCategory.δ (1 : Fin 2)).op constantDisc = pointDisc := by
    rw [constantDisc, ← Functor.map_comp_apply, ← op_comp,
      show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ by decide,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  refine Subtype.ext (Subtype.ext ((StableStrTuple.rotate_spatial halfTurn
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom constantDisc.1.1).trans ?_))
  rw [hγ, StableStrTuple.rotate_one]
  exact congrArg (fun q : (roundDiscs _ : SSet.{0}) _⦋0⦌ => q.1.1) hc

/-- At every frame some edge of round discs joins the model disc to another disc. -/
theorem exists_turned_discs :
    ∃ σ : (roundDiscs E : SSet.{0}) _⦋1⦌,
      (roundDiscs E : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op σ = modelDisc x b ∧
        (roundDiscs E : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op σ ≠ modelDisc x b := by
  refine ⟨pushDisc x b turningDisc, ?_, ?_⟩
  · rw [pushDisc_map, turningDisc_start, pushDisc_pointDisc]
  · rw [pushDisc_map, ← pushDisc_pointDisc, ← turningDisc_start]
    exact (pushDisc_injective x b).ne turningDisc_ends_ne.symm

end CobordismProgram
