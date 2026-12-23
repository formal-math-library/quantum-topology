/-
Symmetric monoidal functors invert morphisms of families that they invert on each member.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SingleMemberEdges
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.FamilyTransformations

/-!
# Morphisms of families inverted member by member

A symmetric monoidal functor on families inverts a morphism of families that keeps the indices
as soon as it inverts its part at each member, since invertibility in the fibre over a finite
pointed set is checked along the projections to one point.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_app_memberwise`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
open ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C : Type 1} [Category.{0} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {U : C ⥤ Type} (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))

/-- The image of a triangle of morphisms. -/
theorem exists_triangle_app {V : SSet.{1}} (F : OperadicNerve U hC ⟶ V) {X Y Z : Fam U hC}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ t : V _⦋2⦌, V.δ 2 t = F.app _ (edge f) ∧ V.δ 0 t = F.app _ (edge g) ∧
      V.δ 1 t = F.app _ (edge (f ≫ g)) := by
  let φ := CoherentNerve.ofNerve (Fam U hC) ≫ F
  exact ⟨φ.app _ (ComposableArrows.mk₂ f g),
    (δ_naturality_apply φ 2 _).symm.trans (congrArg (φ.app _) (nerve.δ₂_mk₂_eq f g)),
    (δ_naturality_apply φ 0 _).symm.trans (congrArg (φ.app _) (nerve.δ₀_mk₂_eq f g)),
    (δ_naturality_apply φ 1 _).symm.trans
      (congrArg (φ.app _) (nerve.δ₁_mk₂_eq f g))⟩

/-- A morphism keeping the indices, followed by the projection to a member. -/
theorem memberwise_comp_memberHom {m : ℕ} {S T : Fin m → C} (g : ∀ j, S j ⟶ T j) (i : Fin m) :
    memberwise (hC := hC) (Y := Fam.ofFn U hC T) hinj g ≫ Fam.memberHom (Fam.ofFn U hC T) i =
      Fam.memberHom (Fam.ofFn U hC S) i ≫
        singleHom U hinj (X := (S i : Objects hC)) (Y := (T i : Objects hC)) (g i) := by
  let X := Fam.ofFn U hC S
  let Y := Fam.ofFn U hC T
  let u := singleHom (hC := hC) U hinj (X := (S i : Objects hC)) (Y := (T i : Objects hC)) (g i)
  refine Subtype.ext (funext fun k => ?_)
  change Fam.compComponent (X := X) (Y := Y) (Sum.inr ⟨k, g k⟩) (Fam.memberHom Y i).1 =
    Fam.compComponent ((Fam.memberHom X i).1 k) u.1
  by_cases hk : k = i
  · subst hk
    refine (Fam.compComponent_inr_of_eq_inr (X := X) (Y := Y) (Z := Fam.singleObj U hC (T k))
      (i := k) (j := k) (G := (Fam.memberHom Y k).1) (m := 0) (g := 𝟙 (T k)) (g k)
      (Fam.memberHom_apply_self Y k)).trans (Eq.trans ?_
      ((congrArg (fun c => Fam.compComponent c u.1) (Fam.memberHom_apply_self X k)).trans
        (Fam.compComponent_inr_of_eq_inr (X := X) (Y := Fam.singleObj U hC (S k))
          (Z := Fam.singleObj U hC (T k)) (j := 0) (G := u.1) (m := 0) (g := g k) (𝟙 (S k))
          rfl)).symm)
    exact congrArg (fun v => (Sum.inr ⟨0, v⟩ : Fam.Component X (Fam.singleObj U hC (T k)) k))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (Fam.compComponent_inr_of_eq_inl (X := X) (Y := Y) (j := k) (g k)
      (Fam.memberHom_apply_of_ne Y hk)).trans
      (congrArg (fun c => Fam.compComponent c u.1) (Fam.memberHom_apply_of_ne X hk)).symm

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [hq : IsSymmetricMonoidal q]
  {F : OperadicNerve U hC ⟶ V}

/-- **A symmetric monoidal functor inverts a morphism of families that it inverts on each
member.** -/
theorem isInvertibleEdge_app_memberwise (hm : IsSymMonFunctor (proj U hC) q F) {m : ℕ}
    {S T : Fin m → C} (g : ∀ j, S j ⟶ T j)
    (h : ∀ j, IsEquivalenceEdge_o (Edge.mk' (F.app _ (singleEdge (hC := hC) U hinj (g j))))) :
    V.IsInvertibleEdge
      (F.app _ (edge (memberwise (hC := hC) (Y := Fam.ofFn U hC T) hinj g))) := by
  let q' : V ⟶ nerve FinPtd.{1} := q
  have hin : InnerFibration q' := hq.isCoCartesianFibration.1
  have : InnerFibration q := hin
  have : Quasicategory V := quasicategory_of_innerFibration q'
  let X := Fam.ofFn U hC S
  let Y := Fam.ofFn U hC T
  let f : X ⟶ Y := memberwise (Y := Y) hinj g
  have hover : q.app _ (F.app _ (edge f)) = NFin.σ 0 (NFin.pt m) :=
    (congrArg (fun φ : OperadicNerve U hC ⟶ NFin.{1} => φ.app _ (edge f)) hm.1).trans
      ((proj_app_edge_of_index f rfl fun _ => rfl).trans (nerve.σ₀_mk₀_eq _).symm)
  have hmem : F.app _ (edge f) ∈ (fibre q (NFin.pt m)).obj _ :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hover.symm⟩
  let L := Edge.mk' (X := (fibre q (NFin.pt m) : SSet.{1})) ⟨_, hmem⟩
  have hmemb : ∀ (W : Fam U hC) (j : Fin W.1),
      IsCoCartesianEdge q (F.app _ (edge (Fam.memberHom W j))) := fun W j =>
    hm.2 _ (CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor U hC)
      (Fam.isConstantOnEdges_indexFunctor U hC) (proj U hC) (fun _ _ => rfl) _
      (Fam.isStrictlyCoCartesian_memberHom _ _))
  refine ((isInvertibleEdge_iff_edge _).1
    ((isInvertibleEdge_of_forall_rho L fun i => ?_).map (fibre q (NFin.pt m)).ι) :)
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_app F f (Fam.memberHom Y i)
  obtain ⟨t', h₂', h₀', h₁'⟩ := exists_triangle_app F (Fam.memberHom X i)
    (singleHom U hinj (X := (S i : Objects hC)) (Y := (T i : Objects hC)) (g i))
  refine ⟨t, h₂, h₀.symm ▸ hmemb Y i, ?_, ?_⟩
  · rw [h₀]
    exact (congrArg (fun φ : OperadicNerve U hC ⟶ NFin.{1} => φ.app _ (edge (Fam.memberHom Y i)))
      hm.1).trans (proj_app_memberHom Y rfl i)
  · rw [h₁, memberwise_comp_memberHom, ← h₁']
    refine IsCoCartesianEdge.comp_triangle (q := q') hin t' (h₂'.symm ▸ hmemb X i) ?_
    rw [h₀', ← singleEdge_eq_edge]
    exact isCoCartesianEdge_of_isInvertibleEdge (p := q') hin (Edge.mk' _) (h i)

end FieldTheoryResults.DefectTriple

end
