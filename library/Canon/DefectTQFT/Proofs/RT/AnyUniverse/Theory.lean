/-
The Reshetikhin–Turaev theory of a modular category in any universe.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.ClosedValues
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Descent
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.Lemmas.DefectTQFT.RT.SpareModel

/-!
# The Reshetikhin–Turaev theory in any universe

A modular category has a small model with spare copies.  The theory of the model, read on triples,
descends to the category: for finitely many colours at a time the triples have a section which is
injective on the colours of the model.

## Main results

* `DefectTQFT.RT.existsUnique_isGraphPartValue`: a connected closed cobordism has one invariant.
* `DefectTQFT.RT.exists_rtTheory_of_isModular`: the theory, with finite-dimensional spaces.
* `DefectTQFT.RT.finite_obj_of_isModular`: every theory has finite-dimensional spaces.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.ClosedInvariant RibbonGraphB Set TopologicalSpace
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsStrictOnObjects)

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k]

section Model

variable {K : Type (v + 1)} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K] [RigidCategory K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] {F : K ⥤ C} [F.Braided] [F.Additive] [F.Linear k]
  [F.IsEquivalence] {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 C ≅ 𝟭 C} {D : k}
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  (h : TensorCat.PreservesTwist F θ θ')

include hθ hD h

/-- **A connected closed cobordism has one invariant**, in whatever universe the colours live. -/
theorem existsUnique_isGraphPartValue (X : ClosedGraphCobordism C)
    [ConnectedSpace X.toBordismB.carrier] : ∃! z, IsGraphPartValue θ' D X ⊤ z := by
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  obtain ⟨N, hN⟩ := Recolour.exists_lift R₂ IsoGraph.surjective_snd
    (S := DecoratedSurface.empty) (T := DecoratedSurface.empty) (Recolour.marks_empty _)
    (Recolour.marks_empty _) rfl rfl X
  obtain ⟨ψ, hψ, hfig, -⟩ := hN
  have hNc : ConnectedSpace N.toBordismB.carrier :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  have : ConnectedSpace
      (Recolour.cobordism R₂ N (Recolour.marks_empty _) (Recolour.marks_empty _)).toBordismB.carrier :=
    hNc
  have htop : (⊤ : Opens N.toBordismB.carrier) ∈ components
      (Recolour.cobordism R₂ N (Recolour.marks_empty _) (Recolour.marks_empty _)) :=
    ⟨isClosed_univ, isConnected_univ⟩
  have hiff : ∀ z : k, IsGraphPartValue θ' D
      (Recolour.cobordism R₂ N (Recolour.marks_empty _) (Recolour.marks_empty _)) ⊤ z ↔
        IsGraphPartValue θ' D X ⊤ z := fun z => by
    have hr : range ψ = univ := ψ.surjective.range_eq
    exact isGraphPartValue_iff_of_image ψ.isLocalDiffeomorph ψ.injective hψ.1
      (by rw [hr, BordismFigure.part_univ]; exact hfig.symm) htop
      (image_univ.trans hr).symm z
  have key : ∀ z, IsGraphPartValue θ' D X ⊤ z →
      graphPartValue θ D (Recolour.cobordism (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _)) ⊤ = z := fun z hz =>
    graphPartValue_fst_eq hθ hD h N isClosed_univ isConnected_univ ((hiff z).2 hz)
  obtain ⟨z, hz⟩ := exists_isGraphPartValue_snd hθ hD h N (U := ⊤) isClosed_univ isConnected_univ
  exact ⟨z, (hiff z).1 hz, fun z' hz' => (key z' hz').symm.trans (key z ((hiff z).1 hz))⟩

/-- **The theory of a small model gives one of the category**, if every finite set of objects
of the category has objects of the model over it, distinct on the set. -/
theorem exists_rtTheory_of_model
    (hsec : ∀ T : Set C, T.Finite → ∃ s : C → K, (∀ c, Nonempty (F.obj (s c) ≅ c)) ∧ T.InjOn s) :
    ∃ Z : RTTheory k θ' D, (∀ S, Module.Finite k (Z.obj S)) ∧
      ∃ X : ClosedGraphCobordism C, ConnectedSpace X.toBordismB.carrier ∧
        Z.unit.hom ≫ Z.map X ≫ Z.unit.inv ≠ 0 := by
  classical
  obtain ⟨Z, hfin⟩ := exists_rtTheory hθ hD
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  have hcongr : ∀ X X' : ClosedGraphCobordism C, X.IsDiffeomorphic X' →
      componentProduct (D / TensorCat.gaussSum k θ' (-1)) (graphPartValue θ' D) X =
        componentProduct (D / TensorCat.gaussSum k θ' (-1)) (graphPartValue θ' D) X' :=
    fun X X' hXX' => componentProduct_congr isNaturalValue_graphPartValue hXX'
  have hlev : ∀ T₀ : Set C, T₀.Finite → ∃ σ, Recolour.IsLevel IsoGraph.snd
      (fun {S T} => Recolour.pullMap R₁ Z.map (S := S) (T := T))
      (Recolour.pullε (G := IsoGraph.fst) Z.unit) σ T₀ := by
    intro T₀ hT₀
    obtain ⟨s, hs, hinj⟩ := hsec T₀ hT₀
    let σ : C → IsoGraph F := fun c => ⟨s c, c, (hs c).some⟩
    let τ : K → IsoGraph F := fun X =>
      if hX : ∃ c ∈ T₀, s c = X then σ hX.choose else IsoGraph.of F X
    have hτ : ∀ X, IsoGraph.fst.obj (τ X) = X := fun X => by
      by_cases hX : ∃ c ∈ T₀, s c = X
      · exact (congrArg (fun Y : IsoGraph F => Y.left) (dif_pos hX)).trans hX.choose_spec.2
      · exact congrArg (fun Y : IsoGraph F => Y.left) (dif_neg hX)
    have hτσ : ∀ S : DecoratedSurface (IsoGraph F),
        Recolour.IsLifted IsoGraph.snd σ T₀ S →
          ∀ p ∈ S.marks, p.colour = τ (IsoGraph.fst.obj p.colour) := fun S hS p hp => by
      obtain ⟨hc, hT⟩ := hS p hp
      have hl : s p.colour.right = p.colour.left :=
        (congrArg (fun Y : IsoGraph F => Y.left) hc).symm
      have hX : ∃ c ∈ T₀, s c = p.colour.left := ⟨_, hT, hl⟩
      have e : hX.choose = p.colour.right :=
        hinj hX.choose_spec.1 hT (hX.choose_spec.2.trans hl.symm)
      show p.colour = if hX : ∃ c ∈ T₀, s c = p.colour.left then σ hX.choose else _
      rw [dif_pos hX]
      exact hc.trans (congrArg σ e).symm
    exact ⟨σ, fun _ => rfl,
      fun S hS => Recolour.span_pullMap_eq_top R₁ Z.isGraphTQFT.1 Z.isGraphTQFT.2.1 hτ (hτσ S hS),
      fun S hS => Recolour.eq_zero_of_forall_pullMap R₁ Z.isGraphTQFT.1 Z.isGraphTQFT.2.1 hτ
        (hτσ S hS)⟩
  obtain ⟨obj', map', μ', ε', hfun, hspan, hsep, hval', hiso⟩ := Recolour.exists_descent
    (G := IsoGraph.snd) R₂ (Recolour.isGraphFunctor R₁ Z.isGraphTQFT.1) hcongr
    (fun N => closedValue_fst_eq_componentProduct_snd hθ hD h Z N) hlev
  refine ⟨⟨obj', map', μ', ε', SkeinStructure.IsGraphTQFT.intro_weightless hfun hspan hsep
    fun X hX => ?_⟩, fun S => ?_, ?_⟩
  · obtain ⟨T, hT, hiff⟩ := exists_connected_graphPartValue (θ := θ') (D := D) X
    obtain ⟨z, hz, huniq⟩ := existsUnique_isGraphPartValue hθ hD h X
    refine ⟨T, hT, ⟨z, (hiff z).2 hz⟩, fun z' hz' => ?_⟩
    have e : graphPartValue θ' D X ⊤ = z' := by
      have hex : ∃ z, IsGraphPartValue θ' D X ⊤ z := ⟨z, hz⟩
      exact (dif_pos hex).trans
        ((huniq _ hex.choose_spec).trans (huniq z' ((hiff z').1 hz')).symm)
    rw [hval' X, componentProduct_connected, e]
    rfl
  · obtain ⟨R, ⟨e⟩⟩ := hiso S
    have := hfin (Recolour.surface IsoGraph.fst R)
    exact Module.Finite.equiv e.toLinearEquiv.symm
  · obtain ⟨Y, hY, hY0⟩ := exists_connected_map_ne_zero hθ hD Z
    obtain ⟨W, hW⟩ := Recolour.exists_lift R₁ (fun c => ⟨IsoGraph.of F c, rfl⟩)
      (S := DecoratedSurface.empty) (T := DecoratedSurface.empty) (Recolour.marks_empty _)
      (Recolour.marks_empty _) rfl rfl Y
    obtain ⟨ψ, -⟩ := id hW
    refine ⟨Recolour.cobordism R₂ W (Recolour.marks_empty _) (Recolour.marks_empty _),
      ψ.symm.surjective.connectedSpace ψ.symm.continuous, fun h0 => hY0 ?_⟩
    refine Eq.trans ?_ ((hval' _).symm.trans h0)
    refine Eq.trans ?_ (closedValue_fst_eq_componentProduct_snd hθ hD h Z W)
    exact (congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv)
      (Z.isGraphTQFT.1.map_congr _ _ hW).symm).trans
      (Recolour.pullε_pullMap R₁ Z.map Z.unit W).symm

end Model

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The theory exists in any universe**, with finite-dimensional spaces and a connected closed
cobordism whose number is not zero. -/
theorem exists_rtTheory_of_isModular (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) :
    ∃ Z : RTTheory k θ D, (∀ S, Module.Finite k (Z.obj S)) ∧
      ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
        ConnectedSpace X.toBordismB.carrier ∧ Z.unit.hom ≫ Z.map X ≫ Z.unit.inv ≠ 0 := by
  obtain ⟨K, iK, iP, iL, iM, iPA, iLA, iB, iR, θK, F, iF, hA, hL, hE, hp, hK, hsec⟩ :=
    TensorCat.exists_spare_modular_model hθ
  have : TensorCat.IsFusion k C := hθ.1.1
  obtain ⟨r⟩ := this.toIsMultifusion.toIsMultitensor.rigid
  let _ : RigidCategory C :=
    { toRightRigidCategory := inferInstance, toLeftRigidCategory := r.toLeftRigidCategory }
  exact exists_rtTheory_of_model hK (hD.trans (TensorCat.premodularDim_map k F hp)) hp hsec

/-- **Every theory has finite-dimensional spaces.** -/
theorem finite_obj_of_isModular (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (S : DecoratedSurface C) :
    Module.Finite k (Z.obj S) := by
  obtain ⟨Z₀, hfin, hne⟩ := exists_rtTheory_of_isModular hθ hD
  obtain ⟨Φ, -⟩ := exists_monoidalIso_of_connected Z₀.isGraphTQFT.1 Z.isGraphTQFT.1
    Z₀.isGraphTQFT.2.1 Z.isGraphTQFT.2.1 (fun X hX => by
      obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z₀.isGraphTQFT.2.2 X hX
      obtain ⟨T', hT', -, hval'⟩ := Z.isGraphTQFT.2.2 X hX
      obtain rfl : T' = T := InManifold.ext_figure (Eq.trans hT' hT.symm)
      exact (hval z hz).trans (hval' z hz).symm) hne
  have := hfin S
  exact Module.Finite.equiv (Φ S).toLinearEquiv

end DefectTQFT.RT

end
