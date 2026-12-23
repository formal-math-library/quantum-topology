import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.InfinityCat.SymmetricMonoidalCoCartesianCriterion

/-!
# Factorization algebras keep disjoint unions

A factorization algebra sends a morphism of families of opens, in which every member of the target
is the disjoint union of the members sent to it, to a coCartesian edge.

## Main result

* `Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions`
-/

universe u

open CategoryTheory SSet Simplicial TopologicalSpace Opposite InfinityCat FactorizationHomology

noncomputable section

namespace Checks.FactorizationUnions

variable {X : Type u} [TopologicalSpace X] {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : nerve (OpenFam X) ⟶ C.total}

/-- The disjoint union of some members of a family: forget the others, then take the union. -/
theorem isCoCartesianEdge_app_single (hA : IsFactorizationAlgebra C A) {U : OpenFam X}
    {W : Opens X} (α : Fin U.card → Option (Fin 1))
    (hα : OpenFam.IsHom U (OpenFam.single.obj W) α)
    (hW : ∀ x ∈ W, ∃ a, α a = some 0 ∧ x ∈ U.mem a) :
    IsCoCartesianEdge C.proj (A.app (op ⦋1⦌) (ComposableArrows.mk₁
      (⟨α, hα⟩ : U ⟶ OpenFam.single.obj W))) := by
  let S := {a : Fin U.card // α a = some 0}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let U' : OpenFam X := ⟨Fintype.card S, fun i => U.mem (e.symm i).1⟩
  have hU' : Pairwise fun a a' => Disjoint (U'.mem a : Set X) (U'.mem a') := fun a a' hne =>
    hα.2 _ _ (0 : Fin 1) (e.symm a).2 (e.symm a').2 fun h => hne (e.symm.injective (Subtype.ext h))
  have hr : ∀ a b, (if h : α a = some 0 then some (e ⟨a, h⟩) else none) = some b →
      a = (e.symm b).1 := fun a b h => by
    split_ifs at h with h'
    rw [← Option.some_injective _ h, e.symm_apply_apply]
  let r : U ⟶ U' := ⟨fun a => if h : α a = some 0 then some (e ⟨a, h⟩) else none,
    fun a b h => le_of_eq (congrArg U.mem (hr a b h)),
    fun a a' b h h' hne => absurd ((hr a b h).trans (hr a' b h').symm) hne⟩
  have hrs : ∀ b, r.1 (e.symm b).1 = some b := fun b =>
    (dif_pos (e.symm b).2).trans (congrArg some (e.apply_symm_apply b))
  obtain rfl : W = ⨆ i, U'.mem i := by
    refine le_antisymm (fun x hx => ?_) (iSup_le fun i => hα.1 _ (0 : Fin 1) (e.symm i).2)
    obtain ⟨a, ha, hxa⟩ := hW x hx
    refine Opens.mem_iSup.2 ⟨e ⟨a, ha⟩, ?_⟩
    change x ∈ U.mem (e.symm (e ⟨a, ha⟩)).1
    rwa [e.symm_apply_apply]
  have hin : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  let t : C.total _⦋2⦌ := A.app (op ⦋2⦌) (ComposableArrows.mk₂ r (U'.toUnion hU'))
  have h₁ : C.total.δ 1 t = A.app (op ⦋1⦌) (ComposableArrows.mk₁
      (⟨α, hα⟩ : U ⟶ OpenFam.single.obj (⨆ i, U'.mem i))) := by
    refine (δ_naturality_apply A (n := 1) 1 _).symm.trans (congrArg (A.app _)
      ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
        (Subtype.ext (funext fun a => ?_)))))
    change (if h : α a = some 0 then some (e ⟨a, h⟩) else none).bind (fun _ => some 0) = α a
    split_ifs with h
    · exact h.symm
    · rcases hb : α a with _ | b
      · rfl
      · exact absurd (hb.trans (congrArg some (Subsingleton.elim b 0))) h
  rw [← h₁]
  refine IsCoCartesianEdge.comp_triangle (q := (C.proj : C.total ⟶ nerve FinPtd.{u})) hin t ?_ ?_
  · rw [show C.total.δ 2 t = A.app (op ⦋1⦌) (ComposableArrows.mk₁ r) from
      (δ_naturality_apply A (n := 1) 2 _).symm.trans (congrArg (A.app _) (nerve.δ₂_mk₂_eq _ _))]
    exact (hA.1.2 _ (OpenFam.isInertEdgeOver_of_keeps r (fun b => ⟨(e.symm b).1, hrs b,
      fun a ha => hr a b ha⟩) fun a b h => congrArg U.mem (hr a b h).symm)).2
  · rw [show C.total.δ 0 t = A.app (op ⦋1⦌) (ComposableArrows.mk₁ (U'.toUnion hU')) from
      (δ_naturality_apply A (n := 1) 0 _).symm.trans (congrArg (A.app _) (nerve.δ₀_mk₂_eq _ _))]
    exact hA.2.1 U' hU'

/-- **Factorization algebras keep disjoint unions.**  A morphism of families of opens, each member
of whose target is the union of the members sent to it, goes to a coCartesian edge. -/
theorem isCoCartesianEdge_app_of_unions (hA : IsFactorizationAlgebra C A) {U V : OpenFam X}
    (f : U ⟶ V) (hf : ∀ b, ∀ x ∈ V.mem b, ∃ a, f.1 a = some b ∧ x ∈ U.mem a) :
    IsCoCartesianEdge C.proj (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  refine C.isSymmetricMonoidal.isCoCartesianEdge_of_rho ((nerve.edgeMk f).map A) (n := V.card)
    ?_ fun i => ⟨_, (nerve.edgeMk (OpenFam.toMember V i)).map A,
      (nerve.edgeMk (f ≫ OpenFam.toMember V i)).map A,
      (hA.1.2 _ (OpenFam.isInertEdgeOver_toMember V i)).2, ?_,
      ((nerve.nonempty_compStruct_iff _ _ _).2 rfl).map fun s => s.map A, ?_⟩
  · exact (proj_app_app hA.1.1 _).trans (ComposableArrows.ext₀ rfl)
  · exact (proj_app_app hA.1.1 _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine isCoCartesianEdge_app_single hA (f ≫ OpenFam.toMember V i).1 (f ≫ OpenFam.toMember V i).2
      fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := hf i x hx
    refine ⟨a, ?_, hxa⟩
    change (f.1 a).bind (FinPtd.rho.{u} V.card i) = some 0
    rw [ha]
    exact (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

end Checks.FactorizationUnions
