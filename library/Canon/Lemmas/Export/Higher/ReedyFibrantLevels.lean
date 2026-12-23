import Canon.Lemmas.Export.Higher.ReedyFibrantExamples
import Canon.Lemmas.HigherCat.PowerRestriction

/-!
# The levels of Reedy fibrant simplicial spaces and the powers of a space

Lifts of an anodyne map `A ⟶ B` along the matching maps of a simplicial space `X` are lifts of the
boundary inclusions along the restriction from the simplicial set of maps `B ⟶ X_n` to that of maps
`A ⟶ X_n`.  So this restriction is a trivial fibration if `X` is Reedy fibrant, and the levels of
`X` are Kan complexes.  The simplicial space `K ^ (n + 1)` of the powers of a simplicial set `K` is
determined by its level zero, and is Reedy fibrant if and only if `K` is a Kan complex.

## Main results

* `Export.IsReedyFibrant.kanComplex`
* `Export.isReedyFibrant_cechNerveTerminalFrom_iff`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen SSet.DiscreteBisimplicial

namespace Export

variable {X : SimplicialObject SSet.{u}} {A B : SSet.{u}} {n : ℕ}

/-- A lift along a matching map is a lift of the boundary inclusion. -/
theorem hasLiftingProperty_whiskerLeft_coyoneda (i : A ⟶ B)
    [h : HasLiftingProperty i (stdSimplexRestriction X (SSet.boundary.{0} n).ι)] :
    HasLiftingProperty (SSet.boundary.{u} n).ι
      (Functor.whiskerLeft X (coyoneda.map i.op) : (X ⋙ coyoneda.obj (op B) : SSet.{u}) ⟶ _) := by
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  -- the simplices of the boundary in the two universes
  let up {j} (x : (∂Δ[n] : SSet.{0}).obj j) : (∂Δ[n] : SSet.{u}).obj j :=
    ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩
  let T : B ⟶ (∂Δ[n] : SSet.{0}).weightedLimObjObj X :=
    ((∂Δ[n] : SSet.{0}).isLimitWeightedLimCone X).lift (fun j x => t.app j (up x))
      (fun j j' x f => (ConcreteCategory.congr_hom (t.naturality f) (up x)).symm)
  have hT {j} (x : (∂Δ[n] : SSet.{0}).obj j) : T ≫ (∂Δ[n] : SSet.{0}).weightedLimObjObjπ X x =
      t.app j (up x) := Functor.isLimitWeightedLimCone_fac _ _ _ _ x
  have sq' : CommSq (b : A ⟶ X _⦋n⦌) i (stdSimplexRestriction X (SSet.boundary.{0} n).ι) T := by
    refine ⟨Functor.weightedLimObjObj.hom_ext fun {j} x => ?_⟩
    rw [Category.assoc, Category.assoc, hT, stdSimplexRestriction_π]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w j) (up x)).symm
  refine ⟨⟨⟨SSet.yonedaEquiv.symm sq'.lift, ?_, ?_⟩⟩⟩
  · ext j x
    let x' : (∂Δ[n] : SSet.{0}).obj j :=
      ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩
    have := congrArg (· ≫ (∂Δ[n] : SSet.{0}).weightedLimObjObjπ X x') sq'.fac_right
    simp only [Category.assoc] at this
    rw [hT, stdSimplexRestriction_π] at this
    exact this
  · rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm sq'.fac_left

/-- Every level of a Reedy fibrant simplicial space is a Kan complex. -/
theorem IsReedyFibrant.kanComplex (hX : IsReedyFibrant X) (n : ℕ) : SSet.KanComplex (X _⦋n⦌) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro A B j hj
  let p : (X ⋙ coyoneda.obj (op B) : SSet.{u}) ⟶ X ⋙ coyoneda.obj (op A) :=
    Functor.whiskerLeft X (coyoneda.map j.op)
  have h (m : ℕ) : HasLiftingProperty (SSet.boundary.{u} m).ι p := by
    obtain ⟨_, _, h⟩ := hX _ (boundary_ι_mem_I.{0} m)
    have := (weightedLimFlipObjMap_stdSimplex_iff X J.{u}.rlp _).1 h j hj
    exact hasLiftingProperty_whiskerLeft_coyoneda j
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    exact h m
  refine ⟨fun {t _} _ => ?_⟩
  have := hp (initial.to (Δ[n] : SSet.{u})) (.infer_property _)
  have sq : CommSq (initial.to _) (initial.to (Δ[n] : SSet.{u})) p (SSet.yonedaEquiv.symm t) :=
    ⟨initial.hom_ext _ _⟩
  refine ⟨⟨⟨SSet.yonedaEquiv sq.lift, ?_, by subsingleton⟩⟩⟩
  exact SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans
    ((congrArg (· ≫ _) (SSet.yonedaEquiv.symm_apply_apply _)).trans sq.fac_right))

/-- The simplicial space of the powers of a Kan complex is Reedy fibrant. -/
theorem isReedyFibrant_cechNerveTerminalFrom (K : SSet.{u}) [SSet.KanComplex K] :
    IsReedyFibrant (cechNerveTerminalFrom K) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨inferInstance, hasWeightedLimit_stdSimplex _ _,
    (weightedLimFlipObjMap_stdSimplex_iff _ J.{u}.rlp _).2 ?_⟩
  rcases n with _ | n
  · refine fun A B j hj => ⟨fun {t b} sq => ?_⟩
    have (f : A ⟶ K) : ∃ g : B ⟶ K, j ≫ g = f := by
      have := (fibration_iff _).1 ((isFibrant_iff K).1 inferInstance) j hj
      have sq : CommSq f j (terminal.from K) (terminal.from B) := ⟨by simp⟩
      exact ⟨sq.lift, sq.fac_left⟩
    choose g hg using this
    exact ⟨⟨⟨powerLift fun i => g (t ≫ powerπ K i), power_hom_ext fun a => by simp [hg],
      Functor.weightedLimObjObj.hom_ext fun x ↦ ((isEmpty_boundary_zero _).false x).elim⟩⟩⟩
  · have := isIso_stdSimplexRestriction_power K (SSet.boundary.{0} (n + 1)).ι
      (bijective_boundary_ι_app_zero n)
    exact J.{u}.rlp.of_isIso _

/-- The simplicial space of the powers of `K` is Reedy fibrant if and only if `K` is a Kan
complex. -/
theorem isReedyFibrant_cechNerveTerminalFrom_iff (K : SSet.{u}) :
    IsReedyFibrant (cechNerveTerminalFrom K) ↔ SSet.KanComplex K := by
  refine ⟨fun h => ?_, fun _ => isReedyFibrant_cechNerveTerminalFrom K⟩
  have := h.kanComplex 0
  let i : K ≅ (cechNerveTerminalFrom K) _⦋0⦌ :=
    { hom := powerLift fun _ => 𝟙 K
      inv := powerπ K 0
      hom_inv_id := powerLift_π _ _ _
      inv_hom_id := power_hom_ext fun a => by
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
        simp }
  have : IsIso i.hom := i.isIso_hom
  exact isFibrant_of_fibration i.hom

end Export
