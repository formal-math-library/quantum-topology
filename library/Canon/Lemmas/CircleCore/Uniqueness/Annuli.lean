/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Arrows
import Canon.Lemmas.CircleCore.Fillings.Annulus
import Canon.Lemmas.CircleCore.Fillings.TwoHomMap
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates

/-!
# The category of states below an annulus

States below a chain of surfaces form an injectively fibrant Segal space, and hence a category. For
an annulus it is equivalent to that of states on the bounding circle.

## Main results

* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_fillings_of_hasUnitSides`
* `AdditionalLemmas.CircleCore.isSegalSpace_fillings`
* `AdditionalLemmas.CircleCore.isEquivalence_face_zero`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open AdditionalLemmas.Discs (Chain)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Unit

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

/-- The only cell of the unit without steps in the other directions. -/
theorem eq_unitObj {j} {x : ((grids R).obj j).Obj} (hx : x ∈ (unitCells R j _).obj _) :
    x = unitObj h₀ j := by
  obtain ⟨y, rfl⟩ := hx
  exact congrArg (objMap ((grids R).map (SegalGamma.unitHom j.1 ×ₘ 𝟙 j.2))) (grids_zero_ext h₀ _ _)

/-- Strict functors keep chains whose sides are the unit. -/
theorem hasUnitSides_gridsHom {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (f : A ⟶ R)
    {a : ℕ} {z : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (hz : ∀ i : Fin 2, objMap (gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) z ∈
      (unitCells A _ _).obj _) : HasUnitSides h₀ (objMap ((gridsHom f).app _) z) := fun i => by
  refine eq_unitObj h₀ (Set.mem_of_eq_of_mem ?_ (unitCells_le_gridsHom f _ _ _ (hz i)))
  exact (congrArg (fun t => objMap t z) ((gridsHom f).naturality
    (𝟙 m ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 (op ⦋a⦌)))).symm

/-- Chains without steps are closed curves. -/
theorem exists_curve_eq {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} (hs : HasUnitSides h₀ s) :
    ∃ c : (loopCells R m).Obj, curve c.1 = s := by
  let K := (consFunctor n).obj (⦋0⦌, zeroIndex n)
  let ψ : zeroIndex (n + 1) ⟶ K := Fin.cases (𝟙 _) fun _ => 𝟙 _
  have h : toZero K ≫ ψ = 𝟙 K := funext (Fin.cases (SimplexCategory.isTerminalZero.hom_ext _ _)
    fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
  let X := (R.obj m).curry _⦋1⦌
  have h' : X.map ψ.op ≫ X.map (toZero K).op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, h, op_id, X.map_id]
  exact ⟨((loopCells R m).map ψ.op).app _ (loopObj h₀ hs),
    congrArg (fun t => t.app (op ⦋0⦌) s) h'⟩

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : ∀ m, IsNFoldSegal (R.obj m))

include hR hS in
/-- **States below a chain of surfaces form an injectively fibrant diagram.** -/
theorem isInjectivelyFibrant_fillings_of_hasUnitSides {a : ℕ}
    {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : HasUnitSides h₀ s) :
    IsInjectivelyFibrant (Fillings s) := by
  induction a with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_curve_eq h₀ hs
    exact isInjectivelyFibrant_fillings (fun K L => (h₀ K L).elim fun _ => inferInstance)
      (h₀ _ _).some.default hR c
  | succ a ih =>
    intro A B i _ hi q
    obtain ⟨w, hw⟩ := ih (hs.map h₀ (𝟙 m) (SimplexCategory.δ (Fin.last (a + 1)))) i hi
      (q ≫ fillingsFace (Fin.last (a + 1)) rfl)
    have sq : CommSq q i (fillingsFace (Fin.last (a + 1)) rfl) w := ⟨hw.symm⟩
    have := rlp_fillingsFace_last h₀ hR (fun m => (hS m).1) hs rfl i ‹Mono i›
    exact ⟨sq.lift, sq.fac_left⟩

end Unit

section Three

/-- A space that is levelwise weakly equivalent to a Segal space is one. -/
theorem isSegalSpace_of_isWeakEquivalence {X Y : NUpleSimplicialSpace.{u} 1} (p : X ⟶ Y)
    (hp : ∀ k, IsWeakEquivalence (p.app k)) (hX : IsInjectivelyFibrant X)
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (hS : IsSegalSpace Y.zeroSlice) :
    IsSegalSpace X.zeroSlice :=
  (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerRight (curryMap p) ((evaluation _ _).obj (op (zeroIndex 0)))) (fun _ => hp _)
    (fun _ => kanComplex_obj hX _) fun _ => hY _).2 hS

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m : SegalGamma}
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
  (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : ∀ m, IsNFoldSegal (R.obj m))

include hR hS in
/-- States on a closed curve form a Segal space. -/
theorem isSegalSpace_fillings {s : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj}
    (hs : HasUnitSides h₀ s) : IsSegalSpace (Fillings s).zeroSlice := by
  have hF := isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR hS hs
  obtain ⟨c, rfl⟩ := exists_curve_eq h₀ hs
  exact isSegalSpace_of_isWeakEquivalence _
    (isWeakEquivalence_toTwoHom (fun K L => (h₀ K L).elim fun _ => inferInstance)
      (h₀ _ _).some.default hR c) hF
    (kanComplex_homSpace_obj (kanComplex_homSpace_obj
      (kanComplex_obj (isInjectivelyFibrant_obj hR m)) _ _) _ _)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (((hS m).homSpace _ _).homSpace _ _))

section Value

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f : A ⟶ R)

/-- Structure maps of grids and strict functors commute. -/
theorem objMap_gridsHom_comm {j j' : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (φ : j ⟶ j') (z : ((grids A).obj j).Obj) :
    objMap ((gridsHom f).app j') (objMap ((grids A).map φ) z) =
      objMap ((grids R).map φ) (objMap ((gridsHom f).app j) z) :=
  congrArg (fun t => objMap t z) ((gridsHom f).naturality φ)

variable {z : ((grids A).obj (m, op ⦋1⦌, op ⦋1⦌)).Obj} {c : ((grids A).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj}
  (h : objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.δ 0)) z = c)
  (hz : ∀ i : Fin 2, objMap (gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)) z ∈
    (unitCells A _ _).obj _)
  (γ : SSet.Edge z (objMap (gridsMap (𝟙 m) (𝟙 _) (SimplexCategory.σ 0)) c))
  (hγ : ∀ i : Fin 2, ((gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)).app _).app _ γ.edge ∈
    (unitCells A _ _).obj _)

include h₀ hR hS hz hγ in
/-- **An annulus does not change the states**, up to weak equivalence. -/
theorem isWeakEquivalence_face_zero (k : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Fill.face f 0 h).app k) := by
  let F := ((gridsHom f).app (m, op ⦋1⦌, op ⦋1⦌)).app (op (zeroIndex 1))
  have hs := hasUnitSides_gridsHom h₀ f hz
  have hc : HasUnitSides h₀ (objMap ((gridsHom f).app _) c) := by
    rw [← h, objMap_gridsHom_comm]
    exact hs.map h₀ (𝟙 m) (SimplexCategory.δ (0 : Fin 2))
  refine isWeakEquivalence_fillingsFace_zero h₀ hR (hS _) hs hc _ (SSet.Edge.mk (F.app _ γ.edge)
    (γ.map F).src_eq ((γ.map F).tgt_eq.trans (objMap_gridsHom_comm f _ c))) (fun i => ?_) k
  refine Set.mem_of_eq_of_mem ?_ (unitCells_le_gridsHom f _ _ _ (hγ i))
  exact (congrArg (fun t => (t.app (op (zeroIndex 1))).app _ γ.edge) ((gridsHom f).naturality
    (𝟙 m ×ₘ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op ×ₘ 𝟙 (op ⦋1⦌)))).symm

include h₀ hR hS hz hγ in
/-- An annulus gives an equivalence of categories of states. -/
theorem isEquivalence_face_zero : (hoCat.map (Fill.face f 0 h)).IsEquivalence := by
  have hs := hasUnitSides_gridsHom h₀ f hz
  have hc : HasUnitSides h₀ (objMap ((gridsHom f).app _) c) := by
    rw [← h, objMap_gridsHom_comm]
    exact hs.map h₀ (𝟙 m) (SimplexCategory.δ (0 : Fin 2))
  exact isEquivalence_hoCat_map_of_target _ (isWeakEquivalence_face_zero h₀ hR hS f h hz γ hγ)
    (kanComplex_obj (isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR hS hs))
    (kanComplex_obj (isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR hS hc))
    (isSegalSpace_fillings h₀ hR hS hc)

include h₀ hR hS hz hγ in
/-- **Morphisms of states on the bounding circle come from the other end of an annulus**, with given
ends. -/
theorem exists_chain_face_zero {x y : (Fill f z).Obj}
    (φ : hoCat.mk (objMap (Fill.face f 0 h) x) ⟶ hoCat.mk (objMap (Fill.face f 0 h) y)) :
    ∃ t : Chain (Fill f z) 1, t.vertex 0 = x ∧ t.vertex 1 = y ∧
      HEq (t.map (Fill.face f 0 h)).hom φ := by
  have hs := hasUnitSides_gridsHom h₀ f hz
  have hc : HasUnitSides h₀ (objMap ((gridsHom f).app _) c) := by
    rw [← h, objMap_gridsHom_comm]
    exact hs.map h₀ (𝟙 m) (SimplexCategory.δ (0 : Fin 2))
  have hF := isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR hS hs
  let G := hoCat.map (Fill.face f 0 h)
  have : G.IsEquivalence := isEquivalence_face_zero h₀ hR hS f h hz γ hγ
  obtain ⟨ψ, rfl⟩ := G.map_surjective (X := hoCat.mk x) (Y := hoCat.mk y) φ
  obtain ⟨t, rfl, rfl, ht⟩ := exists_hom_eq hF
    (isSegalSpace_of_isWeakEquivalence _ (isWeakEquivalence_face_zero h₀ hR hS f h hz γ hγ) hF
      (kanComplex_obj (isInjectivelyFibrant_fillings_of_hasUnitSides h₀ hR hS hc))
      (isSegalSpace_fillings h₀ hR hS hc)) ψ
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at ht
  subst ht
  exact ⟨t, rfl, rfl, (conj_eqToHom_iff_heq' _ (G.map t.hom) _ _).1 (chain_hom_map _ t)⟩

end Value

end Three

end AdditionalLemmas.CircleCore

end
