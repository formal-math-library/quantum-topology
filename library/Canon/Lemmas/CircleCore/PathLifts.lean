import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherFusion.Pants.FibrantLifts
import Canon.Lemmas.HigherFusion.Pants.PointedRetract
import Canon.Lemmas.HigherFusion.Pants.TrivialFibrations
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Paths in injectively fibrant diagrams

Paths in an injectively fibrant diagram of simplicial sets lift along levelwise trivial
cofibrations, with given ends. Hence a map `k : X ⟶ Y` of such diagrams that is a levelwise weak
equivalence has an injectively fibrant diagram of points of `X` with a path from their image, and
both of its projections, to `X` and to `Y`, are trivial fibrations.

## Main definitions

* `AdditionalLemmas.CircleCore.pathDiagram X`, `AdditionalLemmas.CircleCore.pathEnd X i`
* `AdditionalLemmas.CircleCore.pathsFrom k`, `AdditionalLemmas.CircleCore.pathsFromEnd k`

## Main results

* `AdditionalLemmas.CircleCore.exists_path_lift`
* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_pathsFrom`
* `AdditionalLemmas.CircleCore.rlp_pathsFrom_fst`, `AdditionalLemmas.CircleCore.rlp_pathsFromEnd`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat
open Published3 (IsInjectivelyFibrant)
open HigherFusion (subdiagram subdiagramι)

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The union of the two halves of a product includes by a weak equivalence when the second factor
does. -/
theorem isWeakEquivalence_unionProd {X Y : SSet.{u}} (S : X.Subcomplex) {T : Y.Subcomplex}
    (hT : IsWeakEquivalence T.ι) : IsWeakEquivalence (S.unionProd T).ι := by
  refine .of_comp_right (isWeakEquivalence_of_isIso (β_ X Y).hom) ?_
  have e : (S.unionProd T).ι ≫ (β_ X Y).hom =
      (SSet.Subcomplex.unionProd.symmIso S T).hom ≫ (T.unionProd S).ι := rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (hT.unionProd_ι S)

section Paths

variable {J : Type} [SmallCategory J] {X Y A B : J ⥤ SSet.{u}}

/-- The diagram of the paths in the spaces of a diagram. -/
abbrev pathDiagram (X : J ⥤ SSet.{u}) : J ⥤ SSet.{u} := X ⋙ ihom Δ[1]

/-- The ends of the paths in a diagram. -/
def pathEnd (X : J ⥤ SSet.{u}) (k : Fin 2) : pathDiagram X ⟶ X where
  app j := pathSpace.ev (X.obj j) k
  naturality _ _ a := pathSpace.map_ev (X.map a) k

/-- **Paths in an injectively fibrant diagram lift** along levelwise trivial cofibrations, with
given ends. -/
theorem exists_path_lift (hX : IsInjectivelyFibrant X) (i : A ⟶ B) [Mono i]
    (hi : ∀ j, IsWeakEquivalence (i.app j)) (s : A ⟶ pathDiagram X) (v : Fin 2 → (B ⟶ X))
    (hv : ∀ k, s ≫ pathEnd X k = i ≫ v k) :
    ∃ w : B ⟶ pathDiagram X, i ≫ w = s ∧ ∀ k, w ≫ pathEnd X k = v k := by
  let C : J ⥤ SSet.{u} := B ⋙ tensorLeft Δ[1]
  let E : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let T (j : J) : (B.obj j).Subcomplex := SSet.Subcomplex.range (i.app j)
  let S (j : J) : (C.obj j).Subcomplex := E.unionProd (T j)
  have hT ⦃j k : J⦄ (a : j ⟶ k) : T j ≤ (T k).preimage (B.map a) := by
    rintro n _ ⟨c, rfl⟩
    exact ⟨(A.map a).app n c, ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) n) c⟩
  have hS ⦃j k : J⦄ (a : j ⟶ k) : S j ≤ (S k).preimage (C.map a) := by
    rintro n ⟨t, b⟩ h
    exact ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 h).elim
      (fun h => (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (.inl (hT a _ h)))
      fun h => (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (.inr h)
  let r (j : J) : (T j : SSet.{u}) ⟶ A.obj j := inv (SSet.Subcomplex.toRange (i.app j))
  have hr (j : J) : r j ≫ i.app j = (T j).ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  let m ⦃j k : J⦄ (a : j ⟶ k) : (T j : SSet.{u}) ⟶ T k :=
    SSet.Subcomplex.homOfLE (hT a) ≫ (T k).fromPreimage (B.map a)
  have hm ⦃j k : J⦄ (a : j ⟶ k) : m a ≫ r k = r j ≫ A.map a := by
    rw [← cancel_mono (i.app k), Category.assoc, Category.assoc (r j), hr, i.naturality,
      ← Category.assoc, hr]
    rfl
  have hs (j : J) (k : Fin 2) : pathSpace.incl (T j) k ≫ Δ[1] ◁ r j ≫ uncurry (s.app j) =
      (T j).ι ≫ (v k).app j := by
    rw [← uncurry_natural_left, ← pathSpace.comp_ev, ← hr j, Category.assoc, Category.assoc]
    exact congrArg (r j ≫ ·) (NatTrans.congr_app (hv k) j)
  let t (j : J) : (S j : SSet.{u}) ⟶ X.obj j := (SSet.Subcomplex.unionProd.isPushout E (T j)).desc
    (Δ[1] ◁ r j ≫ uncurry (s.app j)) (boundaryOneTensorDesc ((v 0).app j) ((v 1).app j)) (by
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, hs, hs])
  have ht₁ (j : J) : SSet.Subcomplex.unionProd.ι₁ E (T j) ≫ t j = Δ[1] ◁ r j ≫ uncurry (s.app j) :=
    (SSet.Subcomplex.unionProd.isPushout E (T j)).inl_desc _ _ _
  have ht₂ (j : J) : SSet.Subcomplex.unionProd.ι₂ E (T j) ≫ t j =
      boundaryOneTensorDesc ((v 0).app j) ((v 1).app j) :=
    (SSet.Subcomplex.unionProd.isPushout E (T j)).inr_desc _ _ _
  let t' : subdiagram hS ⟶ X :=
    { app := t
      naturality j k a := (SSet.Subcomplex.unionProd.isPushout E (T j)).hom_ext
        ((congrArg (Δ[1] ◁ m a ≫ ·) (ht₁ k)).trans (Eq.trans (by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hm, ← uncurry_natural_left,
            ← uncurry_natural_left, Category.assoc, s.naturality, ← Category.assoc]
          exact uncurry_natural_right _ _) (congrArg (· ≫ X.map a) (ht₁ j)).symm))
        ((congrArg ((E : SSet.{u}) ◁ B.map a ≫ ·) (ht₂ k)).trans (Eq.trans (by
          rw [whiskerLeft_boundaryOneTensorDesc, (v 0).naturality, (v 1).naturality]
          ext n x
          exact (apply_ite ((X.map a).app n) _ _ _).symm) (congrArg (· ≫ X.map a) (ht₂ j)).symm)) }
  have : Mono (subdiagramι hS) :=
    have (j : J) : Mono ((subdiagramι hS).app j) := inferInstanceAs (Mono (S j).ι)
    NatTrans.mono_of_mono_app _
  have hTι (j : J) : IsWeakEquivalence (T j).ι :=
    .of_comp_left (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (i.app j))) (hi j)
  obtain ⟨w, hw⟩ := hX (subdiagramι hS) (fun j => isWeakEquivalence_unionProd E (hTι j)) t'
  have hwj (j : J) : (S j).ι ≫ w.app j = t j := NatTrans.congr_app hw j
  have hw₁ (j : J) : Δ[1] ◁ (T j).ι ≫ w.app j = Δ[1] ◁ r j ≫ uncurry (s.app j) := by
    rw [← ht₁, ← hwj]
    rfl
  have hw₂ (j : J) : E.ι ▷ B.obj j ≫ w.app j =
      boundaryOneTensorDesc ((v 0).app j) ((v 1).app j) := by
    rw [← ht₂, ← hwj]
    rfl
  refine ⟨{ app j := curry (w.app j)
            naturality j k a := ?_ }, ?_, fun k => ?_⟩
  · refine uncurry_injective ?_
    change uncurry (B.map a ≫ curry (w.app k)) =
      uncurry (curry (w.app j) ≫ (ihom Δ[1]).map (X.map a))
    rw [uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry]
    exact w.naturality a
  · ext j : 2
    refine uncurry_injective ?_
    change uncurry (i.app j ≫ curry (w.app j)) = _
    rw [uncurry_natural_left, uncurry_curry]
    have e : i.app j = SSet.Subcomplex.toRange (i.app j) ≫ (T j).ι := rfl
    rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc, hw₁, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · ext j : 2
    refine (pathSpace.comp_ev (curry (w.app j)) k).trans ?_
    rw [uncurry_curry]
    have h := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (hw₂ j)
    fin_cases k
    exacts [h.1, h.2]

/-- The spaces of an injectively fibrant diagram are Kan complexes. -/
theorem kanComplex_obj (hX : IsInjectivelyFibrant X) (j : J) : SSet.KanComplex (X.obj j) :=
  (isFibrant_iff _).2 (HigherFusion.Pants.fibration_of_faces hX (terminal.from _)
    (c := fun e : PEmpty.{1} => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim)
    (fun _ => terminal.hom_ext _ _) fun {e} => e.elim)

variable {k : X ⟶ Y}

/-- The diagram of the points of `X` with a path from their images under `k`. -/
abbrev pathsFrom (k : X ⟶ Y) : J ⥤ SSet.{u} := pullback k (pathEnd Y 0)

/-- The end of the path. -/
abbrev pathsFromEnd (k : X ⟶ Y) : pathsFrom k ⟶ Y := pullback.snd k (pathEnd Y 0) ≫ pathEnd Y 1

/-- These points lift along levelwise trivial cofibrations, with given ends. -/
theorem exists_pathsFrom_lift (hY : IsInjectivelyFibrant Y) (i : A ⟶ B) [Mono i]
    (hi : ∀ j, IsWeakEquivalence (i.app j)) (s : A ⟶ pathsFrom k) (x : B ⟶ X) (y : B ⟶ Y)
    (hx : s ≫ pullback.fst _ _ = i ≫ x) (hy : s ≫ pathsFromEnd k = i ≫ y) :
    ∃ w : B ⟶ pathsFrom k, i ≫ w = s ∧ w ≫ pullback.fst _ _ = x ∧ w ≫ pathsFromEnd k = y := by
  obtain ⟨w, hw, hw'⟩ := exists_path_lift hY i hi (s ≫ pullback.snd _ _) ![x ≫ k, y] fun e => by
    fin_cases e
    · simp [← pullback.condition, reassoc_of% hx]
    · simpa using hy
  have h₀ : w ≫ pathEnd Y 0 = x ≫ k := hw' 0
  refine ⟨pullback.lift x w h₀.symm, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, hx]
  · rw [Category.assoc, pullback.lift_snd, hw]
  · rw [pullback.lift_snd_assoc]
    exact hw' 1

/-- They form an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_pathsFrom (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y) :
    IsInjectivelyFibrant (pathsFrom k) := fun _ _ i _ hi s => by
  obtain ⟨x, hx⟩ := hX i hi (s ≫ pullback.fst _ _)
  obtain ⟨y, hy⟩ := hY i hi (s ≫ pathsFromEnd k)
  obtain ⟨w, hw, -, -⟩ := exists_pathsFrom_lift hY i hi s x y hx.symm hy.symm
  exact ⟨w, hw⟩

/-- Forgetting the path is a weak equivalence. -/
theorem isWeakEquivalence_pathsFrom_fst (hY : IsInjectivelyFibrant Y) (j : J) :
    IsWeakEquivalence ((pullback.fst k (pathEnd Y 0)).app j) := by
  have := kanComplex_obj hY j
  have := kanComplex_pathSpace (Y.obj j)
  have : Fibration (pathSpace.ev (Y.obj j) 0) := by
    have := fibration_lift_pathSpace_ev (Y.obj j)
    have := fibration_fst (Y.obj j) (Y.obj j)
    rw [← lift_fst (pathSpace.ev (Y.obj j) 0) (pathSpace.ev (Y.obj j) 1)]
    infer_instance
  have h := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (isWeakEquivalence_pathSpace_ev (Y.obj j) 0)
  exact isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback k (pathEnd Y 0)).map ((evaluation J SSet.{u}).obj j)).flip h)

/-- Forgetting the path is a trivial fibration. -/
theorem rlp_pathsFrom_fst (hY : IsInjectivelyFibrant Y) :
    (MorphismProperty.monomorphisms (J ⥤ SSet.{u})).rlp (pullback.fst k (pathEnd Y 0)) :=
  HigherFusion.Pants.rlp_monomorphisms_of_isWeakEquivalence _ (isWeakEquivalence_pathsFrom_fst hY)
    fun i _ hi => ⟨fun {s x} sq => by
      obtain ⟨y, hy⟩ := hY i hi (s ≫ pathsFromEnd k)
      obtain ⟨w, hw, hw', -⟩ := exists_pathsFrom_lift hY i hi s x y sq.w hy.symm
      exact ⟨⟨w, hw, hw'⟩⟩⟩

/-- The end of the path is a trivial fibration when `k` is a weak equivalence. -/
theorem rlp_pathsFromEnd (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y)
    (hk : ∀ j, IsWeakEquivalence (k.app j)) :
    (MorphismProperty.monomorphisms (J ⥤ SSet.{u})).rlp (pathsFromEnd k) := by
  refine HigherFusion.Pants.rlp_monomorphisms_of_isWeakEquivalence _ (fun j => ?_)
    fun i _ hi => ⟨fun {s y} sq => ?_⟩
  · have h : IsWeakEquivalence ((pullback.snd k (pathEnd Y 0)).app j) := by
      refine .of_comp_right (isWeakEquivalence_pathSpace_ev (Y.obj j) 0) ?_
      have e : (pullback.fst k (pathEnd Y 0)).app j ≫ k.app j =
        (pullback.snd k (pathEnd Y 0)).app j ≫ pathSpace.ev (Y.obj j) 0 :=
          NatTrans.congr_app pullback.condition j
      rw [← e]
      exact (isWeakEquivalence_pathsFrom_fst hY j).comp (hk j)
    exact h.comp (isWeakEquivalence_pathSpace_ev (Y.obj j) 1)
  · obtain ⟨x, hx⟩ := hX i hi (s ≫ pullback.fst _ _)
    obtain ⟨w, hw, -, hw'⟩ := exists_pathsFrom_lift hY i hi s x y hx.symm sq.w
    exact ⟨⟨w, hw, hw'⟩⟩

end Paths

end AdditionalLemmas.CircleCore

end
