import Canon.Lemmas.ComplementaryLemmas.NCategory.DiscreteLevels
import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.HigherCat.ChaoticNerve
import Canon.Lemmas.FurtherNotions.MappingSpace.Ends
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.LoopTransport
import Canon.FurtherTheorems.NormalTangles.Proofs.ConstantTarget
import Canon.FurtherTheorems.NormalTangles.Proofs.SectionPaths
import Canon.TangleGeneral.Values.Proofs.FibrewiseContractible

/-!
# Fibrations whose sections are cocycles of the degree of the fibre

Let a Kan fibration over a connected Kan complex have the cocycles of some degree on a point, with
values in a finite group, as fibre. If its space of sections is of the same type, then a section is
its value at a vertex: in degree zero because a section that is zero at one vertex is unique and
the group is finite, and in higher degree because the loops of sections are sections of a fibration
of one degree less.

## Main results

* `FurtherTheorems.NormalTangles.isWeakEquivalence_sectionEval_of_cocycleSpace`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open SSet (cocycleSpace)
open TangleGeneral.Glued

noncomputable section

namespace FurtherTheorems.NormalTangles

section Cocycles

variable (A : Type) [AddCommGroup A]

/-- The cocycles of positive degree on a point are homotopic. -/
theorem subsingleton_π₀_cocycleSpace (r : ℕ) :
    Subsingleton (SSet.π₀ (cocycleSpace A (r + 1))) := by
  have : PathConnectedSpace (SSet.toTop.obj (cocycleSpace A (r + 1))) :=
    FoundationalLemmas.EilenbergMacLaneSpectrum.pathConnectedSpace_succ A r
  refine ⟨fun a b => ?_⟩
  induction a with | _ v
  induction b with | _ w
  rw [← SSet.toTopToπ₀_toTopVertex, ← SSet.toTopToπ₀_toTopVertex]
  exact PreconnectedSpace.constant inferInstance
    (Y := TopCat.discrete.obj (SSet.π₀ (cocycleSpace A (r + 1))))
    (SSet.toTopToπ₀ (cocycleSpace A (r + 1))).hom.continuous

/-- The cocycles of degree zero with values in a finite group have finitely many components. -/
theorem finite_π₀_cocycleSpace [Finite A] : Finite (SSet.π₀ (cocycleSpace A 0)) :=
  .of_injective _ ((π₀DiscreteEquiv A).injective.comp
    (isWeakEquivalence_of_isIso (cocycleSpace.zeroIso A).hom).bijective_mapπ₀.1)

variable {A} {X : SSet.{0}} [SSet.KanComplex X]

/-- The loops in the cocycles of positive degree are the cocycles of one degree less. -/
theorem exists_isWeakEquivalence_loops_of_cocycleSpace {r : ℕ}
    (h : ∃ w : cocycleSpace A (r + 1) ⟶ X, HigherCat.IsWeakEquivalence w) (x : Δ[0] ⟶ X) :
    ∃ w : cocycleSpace A r ⟶ hoPullback x x, HigherCat.IsWeakEquivalence w := by
  obtain ⟨w, hw⟩ := h
  have := cocycleSpace.kanComplex A (r + 1)
  have := kanComplex_stdSimplex_zero.{0}
  have := subsingleton_π₀_cocycleSpace A r
  have : Subsingleton (SSet.π₀ X) := hw.bijective_mapπ₀.2.subsingleton
  let z : Δ[0] ⟶ cocycleSpace A (r + 1) := SSet.const (zeroCocycle A (r + 1))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X (Subsingleton.elim
    (SSet.π₀.mk (SSet.yonedaEquiv (z ≫ w))) (SSet.π₀.mk (SSet.yonedaEquiv x)))
  obtain ⟨γ, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  rw [const_yonedaEquiv] at h₀ h₁
  obtain ⟨φ, hφ⟩ := StableMappingClass.exists_isWeakEquivalence_loops_of_edge γ h₀ h₁
  obtain ⟨u, hu, -⟩ := exists_isWeakEquivalence_paths A r
  have hp : HigherCat.IsWeakEquivalence (pathsMap w z z) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) hw _ _
  exact ⟨_, hu.comp (hp.comp hφ)⟩

/-- A space of paths in the cocycles of degree zero is empty or contractible. -/
theorem isWeakEquivalence_toUnit_paths_of_cocycleSpace
    (h : ∃ w : cocycleSpace A 0 ⟶ X, HigherCat.IsWeakEquivalence w) {x y : Δ[0] ⟶ X}
    (t : Δ[0] ⟶ hoPullback x y) : HigherCat.IsWeakEquivalence (toUnit (hoPullback x y)) := by
  obtain ⟨w, hw⟩ := h
  have := cocycleSpace.kanComplex A 0
  have := kanComplex_stdSimplex_zero.{0}
  obtain ⟨g, hg⟩ := hw.exists_isWeakEquivalence_symm
  have hp : HigherCat.IsWeakEquivalence (pathsMap g x y) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) hg _ _
  have hc : HasConstantPaths (cocycleSpace A 0) :=
    ComplementaryLemmas.NCategory.hasConstantPaths_of_iso (cocycleSpace.zeroIso A)
      (hasConstantPaths_discrete A)
  have : IsIso (toUnit (hoPullback (x ≫ g) (y ≫ g))) :=
    ⟨SSet.const (X := 𝟙_ SSet.{0}) (SSet.yonedaEquiv (t ≫ pathsMap g x y)),
      hoPullback.hom_ext_of_hasConstantPaths hc (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
      toUnit_unique _ _⟩
  exact (isWeakEquivalence_toUnit_iff hp).2 (isWeakEquivalence_of_isIso _)

end Cocycles

variable {A : Type} [AddCommGroup A] [Finite A] {B : SSet.{0}} [SSet.KanComplex B]
  [Subsingleton (SSet.π₀ B)] (x : B _⦋0⦌)

/-- **Sections are their values at a vertex**, if both the sections and the fibre are the cocycles
of one degree with values in a finite group, and the base is connected. -/
theorem isWeakEquivalence_sectionEval_of_cocycleSpace (r : ℕ) : ∀ {V : SSet.{0}} (ε : V ⟶ B)
    [Fibration ε], (∃ w : cocycleSpace A r ⟶ sectionSpace ε, HigherCat.IsWeakEquivalence w) →
    (∃ w : cocycleSpace A r ⟶ pullback ε (SSet.const (X := Δ[0]) x),
      HigherCat.IsWeakEquivalence w) → HigherCat.IsWeakEquivalence (sectionEval ε x) := by
  have := kanComplex_stdSimplex_zero.{0}
  induction r with
  | zero =>
    intro V ε _ hs hf
    have := kanComplex_sectionSpace ε
    have := SSet.kanComplex_pullback (f := ε) (g := SSet.const (X := Δ[0]) x)
    -- sections whose values are joined by a path are joined by a unique path
    have key (g₀ g₁ : Δ[0] ⟶ sectionSpace ε)
        (t : Δ[0] ⟶ hoPullback (g₀ ≫ sectionEval ε x) (g₁ ≫ sectionEval ε x)) :
        HigherCat.IsWeakEquivalence (pathsMap (sectionEval ε x) g₀ g₁) := by
      obtain ⟨W, π, _, -, ⟨u, hu⟩, hW⟩ := exists_fibration_paths ε x g₀ g₁
      have hx := (isWeakEquivalence_toUnit_iff hu).1
        (isWeakEquivalence_toUnit_paths_of_cocycleSpace hf t)
      have hπ : HigherCat.IsWeakEquivalence π :=
        TangleGeneral.isWeakEquivalence_of_contractible_fibres π fun y =>
          ⟨x, Subsingleton.elim _ _, hx⟩
      refine hW (.of_comp_right hx ?_)
      rw [toUnit_unique (sectionEval π x ≫ toUnit _) (toUnit _)]
      exact isWeakEquivalence_toUnit_sectionSpace π hπ
    obtain ⟨w, hw⟩ := id hs
    obtain ⟨v, hv⟩ := id hf
    have := finite_π₀_cocycleSpace A
    have : Finite (SSet.π₀ (sectionSpace ε)) := .of_surjective _ hw.bijective_mapπ₀.2
    have hinj : Function.Injective (SSet.mapπ₀ (sectionEval ε x)) := by
      intro a b hab
      induction a with | _ a
      induction b with | _ b
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hab
      obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ hab
      obtain ⟨γ, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
      let t : Δ[0] ⟶ hoPullback (SSet.const a ≫ sectionEval ε x) (SSet.const b ≫ sectionEval ε x) :=
        hoPullback.mk (𝟙 _) (𝟙 _) γ (by rw [h₀, SSet.const_comp, Category.id_comp])
          (by rw [h₁, SSet.const_comp, Category.id_comp])
      obtain ⟨c, -⟩ := (key _ _ t).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv t))
      induction c with | _ c
      simpa only [SSet.yonedaEquiv_const] using π₀_mk_eq_of_hoPullback c
    exact isWeakEquivalence_of_bijective_mapπ₀_of_loops _ ⟨hinj,
      (Finite.injective_iff_surjective_of_equiv
        ((Equiv.ofBijective _ hw.bijective_mapπ₀).symm.trans
          (Equiv.ofBijective _ hv.bijective_mapπ₀))).1 hinj⟩
      fun g => key g g (hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl)
  | succ r ih =>
    intro V ε _ hs hf
    have := kanComplex_sectionSpace ε
    have := SSet.kanComplex_pullback (f := ε) (g := SSet.const (X := Δ[0]) x)
    have := subsingleton_π₀_cocycleSpace A r
    obtain ⟨w, hw⟩ := id hs
    obtain ⟨v, hv⟩ := id hf
    have : Subsingleton (SSet.π₀ (sectionSpace ε)) := hw.bijective_mapπ₀.2.subsingleton
    have : Subsingleton (SSet.π₀ (pullback ε (SSet.const (X := Δ[0]) x))) :=
      hv.bijective_mapπ₀.2.subsingleton
    let g : Δ[0] ⟶ sectionSpace ε := SSet.const (zeroCocycle A (r + 1)) ≫ w
    obtain ⟨W, π, _, ⟨u, hu⟩, ⟨u', hu'⟩, hW⟩ := exists_fibration_paths ε x g g
    obtain ⟨z, hz⟩ := exists_isWeakEquivalence_loops_of_cocycleSpace hs g
    obtain ⟨z', hz'⟩ := exists_isWeakEquivalence_loops_of_cocycleSpace hf (g ≫ sectionEval ε x)
    exact isWeakEquivalence_of_connected_of_loops _
      (hW (ih π ⟨_, hz.comp hu⟩ ⟨_, hz'.comp hu'⟩))

end FurtherTheorems.NormalTangles
