import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.Witnesses.UnitFunctor
import Canon.Lemmas.FurtherTheory.KernelTransform.RelativeRightAdjoint
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport

/-!
# Right adjoints that do not preserve products

A functor of factorization categories whose right adjoint over the morphisms that join disjoint sets
does not preserve products has no factorization right adjoint.  This happens for the unit functor of
a system of commutative monoids in which a product of elements over disjoint sets can be one.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.isCoCartesianEdge_of_hasFactorizationRightAdjoint`
* `ComplementaryLemmas.not_hasFactorizationRightAdjoint_unitFunctor` and
  `ComplementaryLemmas.not_hasFactorizationRightAdjoint_signs`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.LaxFactorizationCategory

open OrderedDiagram

variable {P : Type} {V : PresentableBase.{0, 0}}
variable {C C' : LaxFactorizationCategory P V}

/-- **A factorization right adjoint is unique:** if a functor has one, every right adjoint over the
morphisms that join disjoint sets preserves products. -/
theorem isCoCartesianEdge_of_hasFactorizationRightAdjoint {Φ : LaxUnitalFunctor C C'}
    (h : Φ.HasFactorizationRightAdjoint) {R : (C'.unions : SSet.{0}) ⟶ C.unions}
    (hR : IsRelativeLeftAdjoint (C := ⟨C.unions, inferInstance⟩) (D := ⟨C'.unions, inferInstance⟩)
      (C.unions.ι ≫ C.proj) (C'.unions.ι ≫ C'.proj) (ObjectProperty.homMk R)
      (ObjectProperty.homMk Φ.toFactorizationFunctor.toMap))
    (e : (C'.unions : SSet.{0}) _⦋1⦌) (he : IsCoCartesianEdge C'.proj e.1) :
    IsCoCartesianEdge C.proj (R.app _ e).1 := by
  obtain ⟨Ψ, hΨ⟩ := h
  have h₁ : InnerFibration (C.unions.ι ≫ C.proj) := innerFibration_of_quasicategory_nerve _
  have h₂ : InnerFibration (C'.unions.ι ≫ C'.proj) := innerFibration_of_quasicategory_nerve _
  have key := (FurtherTheory.areNaturallyEquivalentOver_of_isRelativeLeftAdjoint hR hΨ).comp_of_comm
    (q := C.proj) C.unions.ι (𝟙 _) (Category.comp_id _).symm
  exact (key.isCoCartesianEdge_app_iff C.isCoCartesianFibration_proj e).2 (Ψ.isCoCartesianEdge e he)

variable {H H' : PointFamily P ⥤ TypeProd}
  (hC : C.toPresentable = setsMap H ≫ PowerSets.map)
  (hC' : C'.toPresentable = setsMap H' ≫ PowerSets.map)
  (v : LaxMap (H ⋙ subsetsOrder) (H' ⋙ subsetsOrder))

/-- The families of subsets of an object of the part. -/
theorem unionsToOrdered_app {d : SimplexCategoryᵒᵖ} (e : (C.unions : SSet.{0}).obj d) :
    (unionsToOrdered hC).app d e = (C.totalIso hC).hom.app d e.1 :=
  rfl

/-- The faces and degeneracies of a morphism that joins disjoint sets do so. -/
theorem isUnionEdge_map {S T : PointFamily P} {f : S ⟶ T} (hf : PointFamily.Hom.IsUnion f)
    (a : ⦋1⦌ ⟶ ⦋1⦌) : PointFamily.IsUnionEdge ((nerve (PointFamily P)).map a.op
      (ComposableArrows.mk₁ f : (nerve (PointFamily P)) _⦋1⦌)) := by
  have h : ∀ i j : Fin 2, ∀ h : i ≤ j,
      PointFamily.Hom.IsUnion ((ComposableArrows.mk₁ f).map (homOfLE h)) := by
    intro i j hij
    obtain rfl | ⟨rfl, rfl⟩ : i = j ∨ i = 0 ∧ j = 1 := by
      revert i j
      decide
    · exact (congrArg PointFamily.Hom.IsUnion ((ComposableArrows.mk₁ f).map_id i)).mpr
        (PointFamily.isUnion_id _)
    · exact hf
  exact h _ _ (a.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))

/-- Morphisms of families of subsets that join disjoint sets come from the part. -/
theorem exists_totalIso_eq {x y : OrderedElements (H ⋙ subsetsOrder)} (g : x ⟶ y)
    (hg : PointFamily.Hom.IsUnion g.1) : ∃ e : (C.unions : SSet.{0}) _⦋1⦌,
      (C.totalIso hC).hom.app _ e.1 = ComposableArrows.mk₁ g := by
  have hi := Iso.inv_hom_id_app_apply (C.totalIso hC) (op ⦋1⦌)
    (ComposableArrows.mk₁ g : (nerve (OrderedElements (H ⋙ subsetsOrder))) _⦋1⦌)
  refine ⟨⟨(C.totalIso hC).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ g), fun a => ?_⟩, hi⟩
  have h : C.proj.app (op ⦋1⦌) ((C.totalIso hC).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (ComposableArrows.mk₁ g.1 : (nerve (PointFamily P)) _⦋1⦌) := by
    rw [← C.totalIso_π hC]
    exact (congrArg ((nerveMap (OrderedElements.π _)).app (op ⦋1⦌)) hi).trans (nerveMap_app_mk₁ _ g)
  exact (congrArg PointFamily.IsUnionEdge ((NatTrans.naturality_apply C.proj a.op _).trans
    (congrArg ((nerve (PointFamily P)).map a.op) h))).mpr (isUnionEdge_map hg a)

/-- A lax map that gives a functor that preserves products is natural at the morphisms that join
disjoint sets. -/
theorem map_eq_of_isCoCartesianEdge (hv : ∀ e : (C.unions : SSet.{0}) _⦋1⦌,
      IsCoCartesianEdge C.proj e.1 → IsCoCartesianEdge C'.proj
        ((restrictUnions (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v)).app _ e).1)
    {S T : PointFamily P} (f : S ⟶ T) (hf : PointFamily.Hom.IsUnion f)
    (s : (H ⋙ subsetsOrder).obj S) :
    (H' ⋙ subsetsOrder).map f (v.app S s) = v.app T ((H ⋙ subsetsOrder).map f s) := by
  let g : (⟨S, s⟩ : OrderedElements (H ⋙ subsetsOrder)) ⟶ ⟨T, (H ⋙ subsetsOrder).map f s⟩ :=
    ⟨f, le_rfl⟩
  obtain ⟨e, he⟩ := exists_totalIso_eq hC g hf
  have h₁ : IsCoCartesianEdge C.proj e.1 := by
    rw [← C.isCoCartesianEdge_totalIso_iff hC, he]
    exact (OrderedElements.isCoCartesianEdge_iff _ g).2 rfl
  have h₂ := hv e h₁
  rw [← C'.isCoCartesianEdge_totalIso_iff hC'] at h₂
  have h₃ : (unionsToOrdered hC').app _
      ((restrictUnions (ofLaxMap hC hC' v) (ofLaxMap_proj hC hC' v)).app _ e) =
        (nerveMap v.functor).app _ ((unionsToOrdered hC).app _ e) := by
    rw [← NatTrans.comp_app_apply, restrictUnions_ofLaxMap, NatTrans.comp_app_apply]
  rw [unionsToOrdered_app, unionsToOrdered_app, he, nerveMap_app_mk₁] at h₃
  rw [h₃] at h₂
  exact (OrderedElements.isCoCartesianEdge_iff _ _).1 h₂

end ComplementaryLemmas.LaxFactorizationCategory

namespace ComplementaryLemmas

variable {P : Type}

/-- **A unit functor without a factorization right adjoint:** there is none if an element over a set
that is not a value of the unit functor has an inverse over a disjoint set. -/
theorem not_hasFactorizationRightAdjoint_unitFunctor (A : Finset P ⥤ CommMonCat.{0})
    {S : Fin 2 → Finset P} {U : Finset P} (hU : ∀ i, S i ⊆ U) (h : Disjoint (S 0) (S 1))
    (hS : ∀ p ∈ U, ∃ i, p ∈ S i) {a : A.obj (S 0)} {b : A.obj (S 1)}
    (ha : a ∉ Set.range (unitHom A (S 0)))
    (hab : (A.map (homOfLE (hU 0))).hom a * (A.map (homOfLE (hU 1))).hom b = 1) :
    ¬ (unitFunctor A).HasFactorizationRightAdjoint := fun hΦ => by
  let t : ∀ i, Set (A.obj (S i)) := fun i =>
    match i with
    | 0 => {a}
    | 1 => {b}
  have key := LaxFactorizationCategory.map_eq_of_isCoCartesianEdge (toPresentable_ofMonoids A)
    (toPresentable_vect A) (unitPreimages A)
    (LaxFactorizationCategory.isCoCartesianEdge_of_hasFactorizationRightAdjoint hΦ
      (isRelativeLeftAdjoint_unitRightAdjoint A)) (PointFamily.join hU h) (fun j p hp =>
        let ⟨i, hi⟩ := hS p hp
        ⟨i, congrArg some (Subsingleton.elim (α := Fin 1) 0 j), hi⟩) t
  have h₁ : (1 : A.obj ∅) ∈ (show Set (A.obj ∅) from (unitPreimages A).app (PointFamily.single U)
      ((monoidFamilies A ⋙ subsetsOrder).map (PointFamily.join hU h) t) (0 : Fin 1)) :=
    (mem_map_join A hU h t _).2 ⟨a, rfl, b, rfl, hab.trans (map_one (unitHom A U)).symm⟩
  rw [← key] at h₁
  obtain ⟨x, hx, -⟩ := h₁
  exact ha ⟨x (0 : Fin 2) rfl, hx (0 : Fin 2) rfl⟩

/-- The signs over the nonempty sets. -/
def signs (P : Type) : Finset P ⥤ CommMonCat.{0} :=
  monoidOn ℤˣ Finset.Nonempty fun _ _ _ h _ hS _ => hS.mono h

/-- **The unit functor of the subsets of the signs has no factorization right adjoint** if there are
two points: the product of two sets without the sign one can contain it. -/
theorem not_hasFactorizationRightAdjoint_signs {p q : P} (h : p ≠ q) :
    ¬ (unitFunctor (signs P)).HasFactorizationRightAdjoint := by
  classical
  have hU : ∀ i : Fin 2, ![{p}, {q}] i ⊆ ({p, q} : Finset P) :=
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  refine not_hasFactorizationRightAdjoint_unitFunctor (signs P) hU (Finset.disjoint_singleton.2 h)
    (fun r hr => ?_) (a := fun _ => -1) (b := fun _ => -1) ?_ ?_
  · rcases Finset.mem_insert.1 hr with rfl | hr
    · exact ⟨0, Finset.mem_singleton_self r⟩
    · exact ⟨1, hr⟩
  · rintro ⟨x, hx⟩
    have h₁ := congrFun hx ⟨Finset.singleton_nonempty p⟩
    exact absurd ((dif_neg Finset.not_nonempty_empty).symm.trans h₁) (by decide : (1 : ℤˣ) ≠ -1)
  · refine (congrArg₂ (· * ·) (monoidOn_map _ _ _ _ (Finset.singleton_nonempty p) _)
      (monoidOn_map _ _ _ _ (Finset.singleton_nonempty q) _)).trans ?_
    exact funext fun _ => Int.units_mul_self _

end ComplementaryLemmas

end
