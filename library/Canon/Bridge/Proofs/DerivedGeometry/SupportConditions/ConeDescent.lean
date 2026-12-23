import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ConeLocalArrows
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SemiLevels
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.CoproductFaithfullyFlat

/-!
# Arrows of sections descend along the levels of an atlas

On a quasi-smooth stack with an atlas by one affine, let a cone of smooth points over the
semisimplices have as base the coproducts of its apex with the levels of the atlas.  The leg to
the level `0` is faithfully flat and disjoint sets of vertices give pushouts of homology rings, so
arrows between coCartesian sections of the fibrewise Ind-completion of the supported coherent
modules are local along the base of the cone.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 9.2.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_sectionArrows_of_atlasLevels`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open CategoryTheory.Limits (pushout)
open SSet (edgeClass)
open DerivedGeometry.tuplePower
open InfinityCat.ConeIndex (start finish base leg toCone)

attribute [local instance 10] uliftCategory

noncomputable section

namespace SemiSimplexCategory

/-- The first vertex stays first under a face that does not miss it. -/
theorem firstVertex_semiFace_succ (n : ℕ) (i : Fin (n + 1)) :
    firstVertex n ≫ semiFace i.succ = firstVertex (n + 1) := by
  refine hom_ext (DFunLike.ext _ _ fun k => ?_)
  simp only [homEquiv_comp, semiFace, firstVertex, Equiv.apply_symm_apply]
  exact Fin.succ_succAbove_zero i

/-- The face missing the vertex `1` of an edge is its first vertex. -/
theorem semiFace_one : semiFace (1 : Fin 2) = firstVertex 1 := by
  refine hom_ext (DFunLike.ext _ _ fun k => ?_)
  obtain rfl := Subsingleton.elim (α := Fin 1) k 0
  simp only [semiFace, firstVertex, Equiv.apply_symm_apply]
  rfl

/-- The semisimplicial identity at the vertex `0`. -/
theorem semiFace_zero_comp_succ (n : ℕ) (i : Fin (n + 2)) :
    semiFace (0 : Fin (n + 2)) ≫ semiFace i.succ =
      semiFace i ≫ semiFace (0 : Fin (n + 1 + 2)) := by
  refine hom_ext (DFunLike.ext _ _ fun k => ?_)
  simp only [homEquiv_comp, semiFace, Equiv.apply_symm_apply]
  show i.succ.succAbove ((0 : Fin (n + 2)).succAbove k) =
    (0 : Fin (n + 3)).succAbove (i.succAbove k)
  rw [Fin.zero_succAbove, Fin.zero_succAbove, Fin.succ_succAbove_succ]

end SemiSimplexCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **Arrows of sections descend along the levels of an atlas.** -/
theorem isLocalAlong_sectionArrows_of_atlasLevels (hY : IsQuasiSmoothStack Y)
    (hN : IsConicalSupportCondition Y N) {y₀ : Y.points _⦋0⦌}
    (hy : IsSmoothAtlas Y fun _ : PUnit.{u + 2} => y₀)
    {c₀ : ∀ S : Index, ((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).obj
      (op S.1)) _⦋0⦌} (hc : ∀ S, IsStronglyInitial (c₀ S))
    (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
    (hL : ∀ S : SmallIndex.{u}, L.app (op ⦋0⦌) (nerveEquiv.symm S) =
      ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ (c₀ (AsSmall.down.obj S)))
    (hl : ∀ {S T : SmallIndex.{u}} (φ : S ⟶ T),
      ∃ l : Edge (c₀ (AsSmall.down.obj S))
          (((tuplePower (altSlice.forget (SSet.const y₀ : Δ[0] ⟶ Y.points))).map
            (AsSmall.down.map φ).hom.op).app _ (c₀ (AsSmall.down.obj T))),
        L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
          ((tuplePower.image _).app (op (AsSmall.down.obj S).1)).app _ l.edge)
    (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
    (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
      (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y))
    (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
    (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z)
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (c : cylinderCone (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
      (smoothPoints Y : SSet.{u + 1}))
    (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
    (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base _ ≫ c)
    (δ : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = semiLevels.{u} ≫ j)
    (δ₁ : ι₁ ≫ δ = cylinderCone.base _ ≫ c)
    (hcop : ∀ (x : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) _⦋0⦌)
      (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (p₁ : hoObj ((smoothPoints Y).ι.app _
        ((SSet.const l : (nerve (ULift.{u + 1} SemiSimplexCategory) : SSet.{u + 1}) ⟶
          (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
      (p₂ : hoObj ((smoothPoints Y).ι.app _ ((semiLevels.{u} ≫ j).app _ x)) ⟶ hoObj z),
      ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base _ ≫ c).app _ x)) ⟶ hoObj z,
        edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map
            (smoothPoints Y).ι) ≫ t = p₁ ∧
          edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂)
    (A A' : (smoothPoints Y : SSet.{u + 1}) ⟶ Z) (hA : A ≫ q = 𝟙 _) (hA' : A' ≫ q = 𝟙 _)
    (hAc : ∀ e, IsCoCartesianEdge q (A.app _ e)) (hA'c : ∀ e, IsCoCartesianEdge q (A'.app _ e)) :
    IsLocalAlong (Over.homMk (cylinderCone.base _) rfl :
        Over.mk (cylinderCone.base _ ≫ c) ⟶ Over.mk c)
      (Over.mk (sectionArrows.proj q A A')) := by
  have hn := noetherian_isCoherent_smoothPoints hY
  have := quasicategory_smoothPoints Y
  let B := ULift.{u + 1} SemiSimplexCategory
  let Δ' : SemiSimplexCategory ⥤ B := ULift.equivalence.functor
  let v : ∀ n : ℕ, Δ'.obj ⦋0⦌ₛ ⟶ Δ'.obj ⦋n⦌ₛ := fun n =>
    Δ'.map (SemiSimplexCategory.firstVertex n)
  refine isLocalAlong_sectionArrows_of_cone hN (fun y => (hn y).1) (fun y => (hn y).2.2)
    (fun _ _ f φ hφ => tangentClassMap_bijective_of_smoothPoints Y
      (finiteType_zeroHomology_smoothPoints hY.2.1) hY.isQuasiSmoothAlgebra f φ hφ) hi Δ'
    (fun b => ⟨b.down.len, rfl⟩) (fun n d => ?_) v
    (fun n i => (Δ'.map_comp _ _).symm.trans
      (congrArg Δ'.map (SemiSimplexCategory.firstVertex_semiFace_succ (n + 1) i)))
    (congrArg Δ'.map SemiSimplexCategory.semiFace_one)
    (fun n i => (Δ'.map_comp _ _).symm.trans
      ((congrArg Δ'.map (SemiSimplexCategory.semiFace_zero_comp_succ n i)).trans
        (Δ'.map_comp _ _)))
    (fun n φ₁ φ₂ ψ₁ ψ₂ hφ₁ hφ₂ hψ₁ hψ₂ => ?_) (fun φ hφ => ?_) A A' hA hA' hAc hA'c
  · exact Finite.of_injective (fun θ => ⇑(SemiSimplexCategory.homEquiv (θ : ⦋n⦌ₛ ⟶ d.down)))
      fun θ θ' h => SemiSimplexCategory.homEquiv.injective (DFunLike.coe_injective h)
  · -- the leg to the first vertex, moved to the apex over the `n`-th level
    let cD := toCone B ≫ c
    have h₀ : cD.app (op ⦋1⦌) (nerve.edgeMk (ConeIndex.startHom (v n))).edge =
        (smoothPoints Y : SSet.{u + 1}).σ 0
          (cD.app (op ⦋0⦌) (nerveEquiv.symm (start (Δ'.obj ⦋0⦌ₛ)))) :=
      (congrArg (c.app (op ⦋1⦌)) (ConeIndex.toCone_startHom (v n))).trans
        (σ_naturality_apply c 0 _)
    have hv : cD.app (op ⦋0⦌) (nerveEquiv.symm (start (Δ'.obj ⦋0⦌ₛ))) =
        cD.app (op ⦋0⦌) (nerveEquiv.symm (start (Δ'.obj ⦋n⦌ₛ))) :=
      ((congrArg _ h₀).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)).symm.trans
        ((nerve.edgeMk (ConeIndex.startHom (v n))).map cD).tgt_eq
    let f₂ := ((nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋n⦌ₛ)))).map cD).ofEq hv.symm rfl
    obtain ⟨χ, hχ⟩ : ∃ χ : (levelAlgebra cD (start (Δ'.obj ⦋0⦌ₛ))).1 ⟶
        (levelAlgebra cD (finish (Δ'.obj ⦋n⦌ₛ))).1,
        (algebraEdge χ).edge = (smoothPoints.algebra Y).app _ f₂.edge := by
      obtain ⟨χ, hχ⟩ := exists_algebraEdge_eq ((f₂.map (smoothPoints.algebra Y)).ofEq
        (algebraVertex_algebraOf _).symm (algebraVertex_algebraOf _).symm)
      exact ⟨χ, hχ⟩
    rw [zeroHomologyMap_of_compStruct_degenerate
      (e₁ := (nerve.edgeMk (ConeIndex.startHom (v n))).map cD)
      (e₂ := (nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋n⦌ₛ)))).map cD)
      (e₃ := (nerve.edgeMk (leg (v n))).map cD)
      ((((nerve.nonempty_compStruct_iff _ _ _).2 (ConeIndex.startHom_comp_leg (v n))).some).map cD)
      h₀ f₂ rfl hφ₂ hχ]
    refine isPushout_zeroHomology_of_cone hc L hL hl
      (e := semiIndex ⋙ wideSubcategoryInclusion injectiveMaps.{u})
      (ι := semiLevels.{u} ≫ nerveMap (wideSubcategoryInclusion injectiveMaps.{u}))
      (fun b => ComposableArrows.ext₀ rfl)
      (fun θ => ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      (j := semiLevels.{u} ≫ j) ?_ γ₀ γ₁ δ δ₀ δ₁ hcop (isEquivalence_toAnimated k)
      (v (n + 1)) (Δ'.map (SemiSimplexCategory.semiFace (0 : Fin (n + 2))))
      ?_ ?_ ?_ ?_
      ((nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋0⦌ₛ)))).map cD) f₂
      ((nerve.edgeMk (base (v (n + 1)))).map cD)
      ((nerve.edgeMk (base (Δ'.map (SemiSimplexCategory.semiFace (0 : Fin (n + 2)))))).map cD)
      (ConeIndex.toCone_leg c γ₀ γ₁ _) (ConeIndex.toCone_leg c γ₀ γ₁ _)
      (congrArg (c.app (op ⦋1⦌)) (ConeIndex.toCone_base _))
      (congrArg (c.app (op ⦋1⦌)) (ConeIndex.toCone_base _)) hφ₁ hχ hψ₁ hψ₂
    · exact hj.comp_left semiLevels
    · intro (t : Fin (n + 2))
      induction t using Fin.cases with
      | zero => exact Or.inl ⟨(0 : Fin 1), rfl⟩
      | succ t => exact Or.inr ⟨t, rfl⟩
    · exact fun s s' _ => Subsingleton.elim (α := Fin 1) s s'
    · exact fun s s' h => Fin.succ_injective _ h
    · exact fun s s' h => (Fin.succ_ne_zero s').symm h
  · -- the leg to the level `0`
    have := quasicategory_dgPoints Y
    let f := (nerve.edgeMk (leg (𝟙 (Δ'.obj ⦋0⦌ₛ)))).map (toCone B ≫ c)
    let x := nerveEquiv.symm (Δ'.obj ⦋0⦌ₛ)
    let g := MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x
    let d := (MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι
    have hfg : f.edge = g.edge := ConeIndex.toCone_leg c γ₀ γ₁ (Δ'.obj ⦋0⦌ₛ)
    have hb₀ := f.tgt_eq.symm.trans ((congrArg _ hfg).trans g.tgt_eq)
    let d' := d.ofEq
      (congrArg (fun z => (smoothPoints Y).ι.app (op ⦋0⦌) (j.app (op ⦋0⦌) z))
        (semiLevels_app_vertex (Δ'.obj ⦋0⦌ₛ)))
      (congrArg ((smoothPoints Y).ι.app (op ⦋0⦌)) hb₀.symm)
    refine faithfullyFlat_zeroHomologyMap_of_coproduct (isEquivalence_toAnimated k)
      (isJointlySurjective_levels hy hc hL hj (FintypeCat.ofSimplex.obj ⦋0⦌)) f d'
      (fun z p p' => ?_) φ hφ
    exact (InfinityCat.existsUnique_of_edge_eq (g.map (smoothPoints Y).ι) d
      (f.map (smoothPoints Y).ι) d' (congrArg ((smoothPoints Y).ι.app (op ⦋1⦌)) hfg.symm) rfl
      (hcop x) z p p').exists

end DerivedGeometry.Prestack

end
