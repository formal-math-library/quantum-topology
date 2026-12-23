import Canon.HigherFusion.Condensation.Envelope
import Canon.HigherFusion.Condensation.Proofs.Truncation.SpanAction
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.TripleFirst
import Canon.Lemmas.HigherCat.TripleSpace

/-!
# The completion of an n-category is an n-category

Let `z` be a condensate of `x` in a complete (n+1)-fold Segal space. Over a fixed witness of the
composite `u : z ⟶ z` of the two arrows of the condensation, the composable triples express the
composition with `u` as one that passes through the arrows at `x`. If those are n-categories,
so are therefore the arrows at `z`. Hence an (n+1)-fold complete Segal space of condensates of an
(n+1)-category, under a fully faithful map, is an (n+1)-category.

## Main results

* `HigherFusion.Condensation.isTruncatedMap_id_homSpace_of_condenses_source`
* `HigherFusion.Condensation.isTruncatedMap_id_homSpace_of_condenses_target`
* `HigherFusion.Condensation.isNCategory_of_condensatesExhaust`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

section Fibre

variable {B Q T : SSet.{u}}

/-- The homotopy fibre of a product over a point of its first factor is weakly equivalent to its
second factor. -/
theorem isWeakEquivalence_hoPullback_fst_comp_snd (b : Δ[0] ⟶ B) :
    IsWeakEquivalence (hoPullback.fst (fst B Q) b ≫ snd B Q) := by
  let P := hoPullback (𝟙 B) b
  let φ : hoPullback (fst B Q) b ⟶ P ⊗ Q :=
    lift (hoPullback.map (fst B Q) (𝟙 _) (𝟙 _) (by simp) (by simp))
      (hoPullback.fst _ _ ≫ snd B Q)
  let ψ : P ⊗ Q ⟶ hoPullback (fst B Q) b :=
    hoPullback.mk (lift (fst P Q ≫ hoPullback.fst _ _) (snd P Q)) (fst P Q ≫ hoPullback.snd _ _)
      (fst P Q ≫ hoPullback.path _ _)
      ((lift_fst _ _).trans ((congrArg (fst P Q ≫ ·) ((Category.comp_id _).symm.trans
        (hoPullback.condition₀ _ _))).trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (fst P Q ≫ ·)
        (hoPullback.condition₁ _ _)).trans (Category.assoc _ _ _).symm))
  have : IsIso φ := by
    refine ⟨ψ, ?_, ?_⟩
    · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [φ, ψ, P]
      · simp [φ, ψ, P]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ <;>
          simp [φ, ψ, P]
      · simp [φ, ψ, P]
  have hP : IsWeakEquivalence (snd P Q) := by
    have : IsIso (snd (Δ[0] : SSet.{u}) Q) :=
      ⟨lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        lift_snd _ _⟩
    rw [← whiskerRight_snd (hoPullback.snd (𝟙 B) b) Q]
    exact (IsWeakEquivalence.tensor_right Q (isWeakEquivalence_hoPullback_snd_of_isIso _ _)).comp
      (isWeakEquivalence_of_isIso _)
  have e : φ ≫ snd P Q = hoPullback.fst (fst B Q) b ≫ snd B Q := lift_snd _ _
  rw [← e]
  exact (isWeakEquivalence_of_isIso φ).comp hP

/-- If `f` and `q` together are a weak equivalence, `q` is one on each homotopy fibre of `f`. -/
theorem isWeakEquivalence_hoPullback_fst_comp [SSet.KanComplex B] [SSet.KanComplex Q]
    [SSet.KanComplex T] {f : T ⟶ B} {q : T ⟶ Q} (h : IsWeakEquivalence (lift f q))
    (b : Δ[0] ⟶ B) : IsWeakEquivalence (hoPullback.fst f b ≫ q) := by
  have := kanComplex_tensor B Q
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hm := isWeakEquivalence_hoPullback_map (f' := f) (g' := b) (f := fst B Q) (g := b) h
    (isWeakEquivalence_id _) (by simp) (by simp)
  have e : hoPullback.map (f := f) (g := b) (f' := fst B Q) (g' := b) (lift f q) (𝟙 _) (𝟙 _)
      (by simp) (by simp) ≫ hoPullback.fst (fst B Q) b ≫ snd B Q = hoPullback.fst f b ≫ q := by
    simp
  rw [← e]
  exact hm.comp (isWeakEquivalence_hoPullback_fst_comp_snd b)

end Fibre

section Point

variable {n : ℕ} {B : NUpleSimplicialSpace.{u} n}

/-- The map from the point at an object. -/
noncomputable abbrev pointMap (b : B.Obj) : (Functor.const _).obj Δ[0] ⟶ B := toObj _ b

/-- The point of the homotopy fibre of the identity over an object. -/
noncomputable def fibrePoint (b : B.Obj) :
    NUpleSimplicialSpace.Obj (hoPullbackFunctor (𝟙 B) (pointMap b)) :=
  objMap (hoPullbackFunctor.lift (a := pointMap b) (b := 𝟙 _) (f := 𝟙 B) (g := pointMap b)
    (by simp)) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The point of the homotopy fibre lies over the object. -/
theorem objMap_fst_fibrePoint (b : B.Obj) :
    objMap (hoPullbackFunctor.fst _ _) (fibrePoint b) = b := by
  have e : hoPullbackFunctor.lift (a := pointMap b) (b := 𝟙 _) (f := 𝟙 B) (g := pointMap b)
      (by simp) ≫ hoPullbackFunctor.fst _ _ = pointMap b := by
    ext K : 2
    dsimp [hoPullbackFunctor.lift, hoPullbackFunctor.fst]
    erw [hoPullback.lift_fst]
  refine Eq.trans ?_ (objMap_toObj (C := (Functor.const _).obj Δ[0]) b
    (SSet.stdSimplex.obj₀Equiv.symm 0))
  exact congrArg (fun m => objMap m (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) e

/-- The projection of the homotopy fibre of the identity to the point. -/
noncomputable def fibreToPoint (b : B.Obj) :
    hoPullbackFunctor (𝟙 B) (pointMap b) ⟶ (Functor.const _).obj Δ[0] where
  app _ := hoPullback.snd _ _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The homotopy fibre of the identity over an object is levelwise contractible. -/
theorem isWeakEquivalence_fibreToPoint_app (b : B.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((fibreToPoint b).app K) :=
  have : IsIso ((𝟙 B : _ ⟶ _).app K) := inferInstance
  isWeakEquivalence_hoPullback_snd_of_isIso _ _

/-- The levels of a homotopy fibre over an object are Kan complexes. -/
theorem kanComplex_fibre_obj {T : NUpleSimplicialSpace.{u} n} (f : T ⟶ B) (b : B.Obj)
    (kT : ∀ K, SSet.KanComplex (T.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((hoPullbackFunctor f (pointMap b)).obj K) :=
  have := kT K
  have := kB K
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    (kanComplex_stdSimplex_zero : SSet.KanComplex (Δ[0] : SSet.{u}))
  kanComplex_hoPullback _ _

end Point

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The levels of the spaces of composable triples are Kan complexes. -/
theorem kanComplex_tripleSpace_obj (hX : ∀ K, SSet.KanComplex (X.obj K)) (x y z w : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((X.tripleSpace x y z w).obj K) :=
  have : SSet.KanComplex ((X.curry _⦋3⦌).obj K) := hX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := hX _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K)
    ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K)
      ((X.curry _⦋0⦌).obj K ⊗ ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K))
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    (kanComplex_stdSimplex_zero : SSet.KanComplex (Δ[0] : SSet.{u}))
  kanComplex_hoPullback _ _

/-- A triple of arrows is determined by its first face and its last edge. -/
theorem isWeakEquivalence_face₃_third_app (hX : IsNFoldSegal X) (x y z w : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (X.tripleFace₃ x y z w)
      (X.tripleFace₀ x y z w ≫ X.compSecond y z w)).app K) := by
  have := kanComplex_homSpace_obj hX.kanComplex_level x y K
  have := kanComplex_homSpace_obj hX.kanComplex_level y z K
  have := kanComplex_homSpace_obj hX.kanComplex_level z w K
  have := kanComplex_homSpace_tensor hX y z w K
  have := kanComplex_compSpace_obj hX.kanComplex_level y z w K
  have := kanComplex_compSpace_obj hX.kanComplex_level x y z K
  have h₁ : IsWeakEquivalence ((lift (X.tripleFace₃ x y z w ≫ X.compFirst x y z)
      (X.tripleFace₀ x y z w) ≫ (X.homSpace x y ◁ X.compEdges y z w)).app K) :=
    (isWeakEquivalence_face₀_first_app hX x y z w K).comp
      (IsWeakEquivalence.tensor_left _ (isWeakEquivalence_compEdges_app hX y z w K))
  have h₂ : IsWeakEquivalence (((X.compEdges x y z ▷ X.homSpace z w) ≫ (α_ _ _ _).hom).app K) :=
    (IsWeakEquivalence.tensor_right _ (isWeakEquivalence_compEdges_app hX x y z K)).comp
      (isWeakEquivalence_of_isIso (α_ ((X.homSpace x y).obj K) ((X.homSpace y z).obj K)
        ((X.homSpace z w).obj K)).hom)
  refine h₂.of_comp_right ?_
  rw [← NatTrans.comp_app]
  have e : lift (X.tripleFace₃ x y z w) (X.tripleFace₀ x y z w ≫ X.compSecond y z w) ≫
      (X.compEdges x y z ▷ X.homSpace z w) ≫ (α_ _ _ _).hom =
        lift (X.tripleFace₃ x y z w ≫ X.compFirst x y z) (X.tripleFace₀ x y z w) ≫
          (X.homSpace x y ◁ X.compEdges y z w) := by
    ext : 1
    · simp [compEdges]
    · ext : 1
      · simp [compEdges, tripleFace_second]
      · simp [compEdges]
  rw [e]
  exact h₁

/-- The degenerate arrow at an object itself is its identity. -/
theorem objMap_nearIdHom_fibrePoint (z : X.Obj) :
    objMap (nearIdHom X z) (objMap (hoPullbackFunctor.lift (a := X.objPoint z) (b := 𝟙 _)
      (f := 𝟙 (X.curry _⦋0⦌)) (g := X.objPoint z) (by simp))
      (SSet.stdSimplex.obj₀Equiv.symm 0)) = X.idHom z := by
  have e : (hoPullbackFunctor.lift (a := X.objPoint z) (b := 𝟙 _) (f := 𝟙 (X.curry _⦋0⦌))
      (g := X.objPoint z) (by simp)).app (op (zeroIndex n)) ≫
        (nearIdHom X z).app (op (zeroIndex n)) = SSet.yonedaEquiv.symm (X.idHom z) := by
    refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply _).symm
    dsimp only [nearIdHom, hoPullbackFunctor.map, hoPullbackFunctor.lift]
    erw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ rfl (Category.comp_id _)
  have key : ∀ {A : SSet.{u}} (φ : Δ[0] ⟶ A) (v : (Δ[0] : SSet.{u}) _⦋0⦌),
      φ.app (op ⦋0⦌) v = SSet.yonedaEquiv φ := fun φ v => congrArg (φ.app _) (point_obj_ext _ _)
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) e).trans
    ((key _ _).trans (SSet.yonedaEquiv.apply_symm_apply _))

variable (hX : IsNFoldSegal X) {x z : X.Obj} (t : (X.compSpace z x z).Obj)
  (c : Condenses (X.homSpace z z) (objMap (X.compComposite z x z) t) (X.idHom z))

include hX c

/-- If `z` is a condensate of `x` and the arrows from `x` to `w` are truncated, so are those from
`z` to `w`. -/
theorem isTruncatedMap_id_homSpace_of_condenses_source (w : X.Obj)
    (h : IsTruncatedMap (𝟙 (X.homSpace x w))) : IsTruncatedMap (𝟙 (X.homSpace z w)) := by
  have kX := hX.kanComplex_level
  have kB := kanComplex_compSpace_obj kX z x z
  let f := X.tripleFace₃ z x z w
  let E := hoPullbackFunctor f (pointMap t)
  let s : E ⟶ hoPullbackFunctor (𝟙 _) (pointMap t) :=
    hoPullbackFunctor.map f (𝟙 _) (𝟙 _) (by simp) (by simp)
  let q : E ⟶ X.homSpace z w :=
    hoPullbackFunctor.fst _ _ ≫ X.tripleFace₀ z x z w ≫ X.compSecond x z w
  have hq : ∀ K, IsWeakEquivalence (q.app K) := fun K =>
    have := kB K
    have := kanComplex_homSpace_obj kX z w K
    have := kanComplex_tripleSpace_obj kX z x z w K
    isWeakEquivalence_hoPullback_fst_comp (B := (X.compSpace z x z).obj K)
      (Q := (X.homSpace z w).obj K) (isWeakEquivalence_face₃_third_app hX z x z w K) _
  have hs : s ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ ≫ f := by
    ext K : 2
    dsimp [s, hoPullbackFunctor.map, hoPullbackFunctor.fst]
    erw [hoPullback.map_fst]
    rfl
  have kE := kanComplex_fibre_obj f t (kanComplex_tripleSpace_obj kX z x z w) kB
  let d := hoPullbackFunctor.fst f (pointMap t) ≫ X.tripleFace₂ z x z w
  -- through the arrows at `x`
  have hd : IsTruncatedMap (d ≫ X.compEdges z x w) := by
    have e₁ : d ≫ X.compFirst z x w =
        s ≫ (hoPullbackFunctor.fst _ _ ≫ X.compFirst z x z) := by
      rw [← Category.assoc s, hs, Category.assoc, Category.assoc, tripleFace_first]
    rw [compEdges, comp_lift, e₁]
    have h₂ : IsTruncatedMap (d ≫ X.compSecond z x w) := by
      simpa using h.precomp (d ≫ X.compSecond z x w)
    exact (h₂.lift_of_contractible s _ (kanComplex_fibre_obj _ _ kB kB)
      (kanComplex_homSpace_obj kX _ _) (fibreToPoint t)
      (isWeakEquivalence_fibreToPoint_app t)).1
  have hd' := (hd.of_postcomp (kanComplex_compSpace_obj kX z x w)
    (kanComplex_homSpace_tensor hX z x w) (isWeakEquivalence_compEdges_app hX z x w)).postcomp
    (X.compComposite z x w)
  refine isTruncatedMap_id_of_span (hX.homSpace z z) (hX.homSpace z w) (hX.homSpace z w)
    (kanComplex_homSpace_obj kX z z) (kanComplex_homSpace_obj kX z w)
    (kanComplex_homSpace_obj kX z w) kE (X.compEdges z z w)
    (isWeakEquivalence_compEdges_app hX z z w) (X.compComposite z z w)
    (kanComplex_fibre_obj _ _ kB kB) (fibreToPoint t)
    (isWeakEquivalence_fibreToPoint_app t)
    (hoPullbackFunctor.fst _ _ ≫ X.compComposite z x z) (fibrePoint t)
    (hoPullbackFunctor.fst _ _ ≫ X.tripleFace₁ z x z w) s q hq ?_ ?_
    (nearObjToPoint X z) (isWeakEquivalence_nearObjToPoint_app z) (nearIdHom X z)
    (objMap (hoPullbackFunctor.lift (a := X.objPoint z) (b := 𝟙 _) (f := 𝟙 (X.curry _⦋0⦌))
      (g := X.objPoint z) (by simp)) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (degenerateLeft X z w) (homSource X z w) (𝟙 _)
    (fun K => isWeakEquivalence_id _) ?_ (fun K => ?_) ?_
  · rw [compEdges, comp_lift, ← Category.assoc s, hs]
    simp [q, f, tripleFace_left, tripleFace_third]
  · rw [Category.assoc, tripleFace_total]
    simpa [d] using hd'
  · rw [compEdges, comp_lift, degenerateLeft_comp_compFirst, degenerateLeft_comp_compSecond]
  · rw [degenerateLeft_comp_compComposite]
    exact isWeakEquivalence_id _
  · rw [objMap_nearIdHom_fibrePoint]
    have e : objMap (hoPullbackFunctor.fst _ _ ≫ X.compComposite z x z) (fibrePoint t) =
        objMap (X.compComposite z x z) t :=
      congrArg (objMap (X.compComposite z x z)) (objMap_fst_fibrePoint t)
    rwa [e]

/-- If `z` is a condensate of `x` and the arrows from `w` to `x` are truncated, so are those from
`w` to `z`. -/
theorem isTruncatedMap_id_homSpace_of_condenses_target (w : X.Obj)
    (h : IsTruncatedMap (𝟙 (X.homSpace w x))) : IsTruncatedMap (𝟙 (X.homSpace w z)) := by
  have kX := hX.kanComplex_level
  have kB := kanComplex_compSpace_obj kX z x z
  let f := X.tripleFace₀ w z x z
  let E := hoPullbackFunctor f (pointMap t)
  let s : E ⟶ hoPullbackFunctor (𝟙 _) (pointMap t) :=
    hoPullbackFunctor.map f (𝟙 _) (𝟙 _) (by simp) (by simp)
  let q : E ⟶ X.homSpace w z :=
    hoPullbackFunctor.fst _ _ ≫ X.tripleFace₃ w z x z ≫ X.compFirst w z x
  have hq : ∀ K, IsWeakEquivalence (q.app K) := fun K => by
    have := kB K
    have := kanComplex_homSpace_obj kX w z K
    have := kanComplex_tripleSpace_obj kX w z x z K
    refine isWeakEquivalence_hoPullback_fst_comp (B := (X.compSpace z x z).obj K)
      (Q := (X.homSpace w z).obj K) ?_ _
    have hw := (isWeakEquivalence_face₀_first_app hX w z x z K).comp
      (isWeakEquivalence_of_isIso ((β_ (X.homSpace w z) (X.compSpace z x z)).hom.app K))
    rw [← NatTrans.comp_app] at hw
    rwa [show lift _ _ ≫ (β_ (X.homSpace w z) (X.compSpace z x z)).hom =
      lift (X.tripleFace₀ w z x z) (X.tripleFace₃ w z x z ≫ X.compFirst w z x) by
        ext : 1 <;> simp] at hw
  have hs : s ≫ hoPullbackFunctor.fst _ _ = hoPullbackFunctor.fst _ _ ≫ f := by
    ext K : 2
    dsimp [s, hoPullbackFunctor.map, hoPullbackFunctor.fst]
    erw [hoPullback.map_fst]
    rfl
  have kE := kanComplex_fibre_obj f t (kanComplex_tripleSpace_obj kX w z x z) kB
  let d := hoPullbackFunctor.fst f (pointMap t) ≫ X.tripleFace₁ w z x z
  -- through the arrows at `x`
  have hd : IsTruncatedMap (d ≫ X.compEdges w x z) := by
    have e₂ : d ≫ X.compSecond w x z =
        s ≫ (hoPullbackFunctor.fst _ _ ≫ X.compSecond z x z) := by
      rw [← Category.assoc s, hs, Category.assoc, Category.assoc, tripleFace_third]
    rw [compEdges, comp_lift, e₂]
    have h₁ : IsTruncatedMap (d ≫ X.compFirst w x z) := by
      simpa using h.precomp (d ≫ X.compFirst w x z)
    exact (h₁.lift_of_contractible s _ (kanComplex_fibre_obj _ _ kB kB)
      (kanComplex_homSpace_obj kX _ _) (fibreToPoint t)
      (isWeakEquivalence_fibreToPoint_app t)).2
  have hd' := (hd.of_postcomp (kanComplex_compSpace_obj kX w x z)
    (kanComplex_homSpace_tensor hX w x z) (isWeakEquivalence_compEdges_app hX w x z)).postcomp
    (X.compComposite w x z)
  refine isTruncatedMap_id_of_span (hX.homSpace z z) (hX.homSpace w z) (hX.homSpace w z)
    (kanComplex_homSpace_obj kX z z) (kanComplex_homSpace_obj kX w z)
    (kanComplex_homSpace_obj kX w z) kE (lift (X.compSecond w z z) (X.compFirst w z z))
    (fun K => ?_) (X.compComposite w z z)
    (kanComplex_fibre_obj _ _ kB kB) (fibreToPoint t)
    (isWeakEquivalence_fibreToPoint_app t)
    (hoPullbackFunctor.fst _ _ ≫ X.compComposite z x z) (fibrePoint t)
    (hoPullbackFunctor.fst _ _ ≫ X.tripleFace₂ w z x z) s q hq ?_ ?_
    (nearObjToPoint X z) (isWeakEquivalence_nearObjToPoint_app z) (nearIdHom X z)
    (objMap (hoPullbackFunctor.lift (a := X.objPoint z) (b := 𝟙 _) (f := 𝟙 (X.curry _⦋0⦌))
      (g := X.objPoint z) (by simp)) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (degenerateRight X w z) (homTarget X w z) (𝟙 _)
    (fun K => isWeakEquivalence_id _) ?_ (fun K => ?_) ?_
  · have hw := (isWeakEquivalence_compEdges_app hX w z z K).comp
      (isWeakEquivalence_of_isIso ((β_ (X.homSpace w z) (X.homSpace z z)).hom.app K))
    rw [← NatTrans.comp_app] at hw
    rwa [show X.compEdges w z z ≫ (β_ (X.homSpace w z) (X.homSpace z z)).hom =
      lift (X.compSecond w z z) (X.compFirst w z z) by
        ext : 1 <;> simp [compEdges]] at hw
  · rw [comp_lift, ← Category.assoc s, hs]
    simp [q, f, tripleFace_right, tripleFace_first]
  · rw [Category.assoc, ← tripleFace_total]
    simpa [d] using hd'
  · rw [comp_lift, degenerateRight_comp_compFirst, degenerateRight_comp_compSecond]
  · rw [degenerateRight_comp_compComposite]
    exact isWeakEquivalence_id _
  · rw [objMap_nearIdHom_fibrePoint]
    have e : objMap (hoPullbackFunctor.fst _ _ ≫ X.compComposite z x z) (fibrePoint t) =
        objMap (X.compComposite z x z) t :=
      congrArg (objMap (X.compComposite z x z)) (objMap_fst_fibrePoint t)
    rwa [e]

omit hX c

/-- **The completion of an n-category is an n-category.** A complete (n+1)-fold Segal space of
condensates of an (n+1)-category, under a fully faithful map, is an (n+1)-category. -/
theorem isNCategory_of_condensatesExhaust {C K : NUpleSimplicialSpace.{u} (n + 1)} (f : C ⟶ K)
    (hC : IsNCategory C) (hK : IsCompleteNFoldSegal K) (hf : IsFullyFaithful f)
    (he : CondensatesExhaust f) : IsNCategory K := by
  have hC' : IsCompleteNFoldSegal C := hC.1
  have h₀ : ∀ x x' : C.Obj, IsTruncatedMap (𝟙 (K.homSpace (objMap f x) (objMap f x'))) := by
    intro x x'
    have hc := isCompleteNFoldSegal_homSpace hC' x x'
    have hk := isCompleteNFoldSegal_homSpace hK (objMap f x) (objMap f x')
    exact isTruncatedMap_id_map_of_levelwise (homSpaceMap f x x')
      (kanComplex_homSpace_obj hC'.1.kanComplex_level _ _)
      (kanComplex_homSpace_obj hK.1.kanComplex_level _ _)
      ((hf x x').isWeakEquivalence_app_of_isCompleteNFoldSegal hc hk)
      ((isTruncatedMap_id_iff_isNCategory hc).2 (hC.2 x x'))
  refine ⟨hK, fun z z' => ?_⟩
  obtain ⟨x, ⟨t, c⟩⟩ := he z
  obtain ⟨x', ⟨t', c'⟩⟩ := he z'
  refine (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hK z z')).1 ?_
  exact isTruncatedMap_id_homSpace_of_condenses_source hK.1 t ⟨c⟩ z'
    (isTruncatedMap_id_homSpace_of_condenses_target hK.1 t' ⟨c'⟩ (objMap f x) (h₀ x x'))

end HigherFusion.Condensation
