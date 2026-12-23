/-
A map out of an operadic nerve is symmetric monoidal when it inverts pushes in sections.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OperadicNervePush

/-!
# Symmetric monoidal maps out of operadic nerves

Every morphism of families factors, up to homotopy, as a push along its index map followed by a
morphism over the identity.  So a map over finite pointed sets out of an operadic nerve with
disjoint unions carries coCartesian edges to coCartesian edges as soon as the section that it
gives inverts the pushes.

## Main results

* `HomologyTheories.isSymMonFunctor_of_push`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve
open InfinityCat.Rectification
open Canon (SegalGamma)
open Canon.RelativeExtension (PartialSection baseChain)

namespace HomologyTheories

noncomputable section

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {Φ : PartialSection (proj U hC ≫ toSegalNerve) (FinPtd.ofSegal.{u + 1} ⋙ straighten q)
    fun {_} _ ↦ True}

/-- In an operadic nerve with disjoint unions, a map over finite pointed sets whose section
inverts the pushes of families is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_push (hq : IsSymmetricMonoidal q)
    (hempty : ∃ S₀ : C, IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion U A B S inl inr)
    {g : OperadicNerve U hC ⟶ elements q}
    (hgq : (g ≫ elementsToTotal q) ≫ q = proj U hC)
    (hg : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (g ≫ elementsToRelativeNerve q) (Φ.toMap ≫ (segalReindexIso (straighten q)).hom))
    (hpush : ∀ (X : Fam U hC) (l : ℕ) (α : Fin X.1 → Option (Fin l)) (Y : Fin l → C)
      (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
      (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j)
        (inc j)) (c : SegalGamma)
      (k : (baseChain (proj U hC ≫ toSegalNerve)
        (edge (Fam.pushHom X α Y inc hY))).obj (Fin.last 1) ⟶ c),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.val c
        (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) (edge (Fam.pushHom X α Y inc hY)) k)
          trivial))) :
    IsSymMonFunctor (proj U hC) q (g ≫ elementsToTotal q) := by
  have hin := hq.isCoCartesianFibration.1
  have := hin
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  have hfib : IsCoCartesianFibration (proj U hC) := isCoCartesianFibration_proj U hC hempty hsum
  refine ⟨hgq, fun e he => ?_⟩
  obtain ⟨X, Z, f, rfl⟩ := exists_edge_eq e
  let α := Fam.Hom.index f
  choose Y inc _ hY using fun j : Fin Z.1 => InfinityCat.exists_isDisjointUnion
    (U := U) hC (fun _ => True)
    (let ⟨S₀, h, hu⟩ := hempty; ⟨S₀, trivial, h, hu⟩)
    (fun A B _ _ => let ⟨S, inl, inr, h⟩ := hsum A B
      ⟨S, inl, inr, trivial, h⟩) {i : Fin X.1 // α i = some j} (fun i => X.2 i) fun _ => trivial
  obtain ⟨y, -, hyβ, hy⟩ := Fam.exists_pushHom_comp_eq X α Y inc hY (T := PUnit.{u + 1})
    (fun _ => f) continuous_const some fun _ i => (Option.bind_fun_some (α i)).symm
  let t := triangle (Fam.pushHom X α Y inc hY) (y PUnit.unit)
    ((Path.refl f).cast rfl (hy PUnit.unit))
  have ht₂ : (OperadicNerve U hC).δ 2 t = edge (Fam.pushHom X α Y inc hY) :=
    δ_two_triangle _ _ _
  have ht₁ : (OperadicNerve U hC).δ 1 t = edge f := δ_one_triangle _ _ _
  have ht₀ : (OperadicNerve U hC).δ 0 t = edge (y PUnit.unit) := δ_zero_triangle _ _ _
  have hy₀ : IsCoCartesianEdge (proj U hC) ((OperadicNerve U hC).δ 0 t) :=
    IsCoCartesianEdge.of_triangle hfib.1 t
      (ht₂.symm ▸ isCoCartesianEdge_edge_pushHom X α Y inc hY) (ht₁.symm ▸ he)
  rw [ht₀] at hy₀
  have : SSet.Quasicategory (OperadicNerve U hC) := OperadicNerve.quasicategory U hC
  have hy₁ : IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (edge (y PUnit.unit))) := by
    refine isCoCartesianEdge_of_isEquivalenceEdge hin (SSet.isEquivalenceEdge_mk'_app
      (hy₀.isEquivalenceEdge hfib.1 (v := NFin.pt Z.1) ?_) _)
    refine (proj_app_edge _).trans (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (hyβ PUnit.unit).trans rfl
  have hp := isCoCartesianEdge_of_isEquivalenceEdge_val hq hg
    (edge (Fam.pushHom X α Y inc hY)) fun c k => hpush X Z.1 α Y inc hY c k
  let F := g ≫ elementsToTotal q
  have h := IsCoCartesianEdge.comp_triangle hin (F.app _ t)
    ((congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 2 t).symm.trans
      (congrArg (F.app _) ht₂))).mpr hp)
    ((congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 0 t).symm.trans
      (congrArg (F.app _) ht₀))).mpr hy₁)
  exact (congrArg (IsCoCartesianEdge q) ((SSet.δ_naturality_apply F 1 t).symm.trans
    (congrArg (F.app _) ht₁))).mp h

end

end HomologyTheories
