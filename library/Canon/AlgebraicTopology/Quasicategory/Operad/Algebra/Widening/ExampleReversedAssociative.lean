import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.ReversedAssociativeExample

def vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem vertexOfHom_mem_inertPreservingFunctors {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop} (F : A ⟶ C) (hF : F ≫ q = f)
    (h : ∀ e, IA e → IC (F.app _ e)) :
    vertexOfHom F hF ∈ (edgePreservingFunctors f q IA IC).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex (vertexOfHom F hF) ≤ edgePreservingFunctors f q IA IC := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa [toHom_vertexOfHom] using h
  exact hle _ (Subcomplex.mem_ofSimplex_obj _)

theorem isCocartesianEdge_of_involution {C X : SSet.{u}} {q : C ⟶ X} (φ : C ⟶ C)
    (hφφ : φ ≫ φ = 𝟙 C) (hφq : φ ≫ q = q) {e : C _⦋1⦌} (he : IsCocartesianEdge q e) :
    IsCocartesianEdge q (φ.app _ e) := by
  intro n σ τ hσ sq
  have sq' : CommSq (σ ≫ φ) Λ[n + 2, 0].ι q τ :=
    ⟨by rw [Category.assoc, hφq]; exact sq.w⟩
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (he n (σ ≫ φ) τ
    (by rw [NatTrans.comp_app_apply, hσ, ← NatTrans.comp_app_apply, hφφ]; rfl) sq').exists_lift
  exact ⟨⟨⟨l ≫ φ, by rw [← Category.assoc, hl₁, Category.assoc, hφφ, Category.comp_id],
    by rw [Category.assoc, hφq, hl₂]⟩⟩⟩

theorem assReverse_comp_assProj : assReverse.{u} ≫ assProj.{u} = assProj.{u} := rfl

theorem assReverse_comp_assReverse : assReverse.{u} ≫ assReverse.{u} = 𝟙 assNerve.{u} := by
  have hF : Ass.reverse ⋙ Ass.reverse = 𝟭 Assoc :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => Ass.Hom.ext rfl (funext fun k => by
      show (f.fibre k).reverse.reverse = ([k].flatMap f.fibre).flatMap fun j => [j]
      rw [List.reverse_reverse]
      exact ((List.flatMap_singleton' _).trans (List.flatMap_singleton _ _)).symm)
  change uliftFunctor.map (nerveMap Ass.reverse) ≫ uliftFunctor.map (nerveMap Ass.reverse) = 𝟙 _
  rw [← CategoryTheory.Functor.map_comp]
  have hn : nerveMap Ass.reverse ≫ nerveMap Ass.reverse = nerveMap (Ass.reverse ⋙ Ass.reverse) :=
    rfl
  rw [hn, hF]
  exact CategoryTheory.Functor.map_id _ _

def tautological : (operadAlgebras assProj.{u} assProj.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (𝟙 _) (Category.id_comp _),
    vertexOfHom_mem_inertPreservingFunctors (𝟙 _) (Category.id_comp _) fun _ he => he⟩

def reversed : (operadAlgebras assProj.{u} assProj.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom assReverse assReverse_comp_assProj,
    vertexOfHom_mem_inertPreservingFunctors assReverse assReverse_comp_assProj fun e he =>
      ⟨by
        rw [← NatTrans.comp_app_apply, assReverse_comp_assProj]
        exact he.1,
      isCocartesianEdge_of_involution _ assReverse_comp_assReverse assReverse_comp_assProj
        he.2⟩⟩

theorem toHom_reversed : relativeFunctorSpace.toHom (reversed.{u}).1 = assReverse.{u} :=
  toHom_vertexOfHom assReverse assReverse_comp_assProj

theorem reversed_mul :
    (relativeFunctorSpace.toHom (reversed.{u}).1).app _
        (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) =
      assEdge (Ass.ofOrdering (m := 2) [1, 0] (by decide)) := by
  rw [toHom_reversed]
  refine congrArg ULift.up ((nerveMap_app_mk₁ Ass.reverse _).trans (congrArg _ ?_))
  exact Ass.Hom.ext (by
    show FinPointed.ofPartial _ = FinPointed.ofPartial _
    congr 1
    funext i
    fin_cases i <;> decide) rfl

theorem tautological_mul :
    (relativeFunctorSpace.toHom (tautological.{u}).1).app _
        (assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide))) =
      assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) := by
  rw [tautological, toHom_vertexOfHom]
  rfl

theorem assEdge_mul_ne_rev :
    assEdge.{u} (Ass.ofOrdering (m := 2) [1, 0] (by decide)) ≠
      assEdge (Ass.ofOrdering (m := 2) [0, 1] (by decide)) := by
  intro h
  have h1 := CategoryTheory.Functor.congr_hom (congrArg ULift.down h)
    (homOfLE (Fin.zero_le (1 : Fin 2)))
  have h2 : ([1, 0] : List (Fin 2)) = [0, 1] := congrArg (fun g : Ass.Hom 2 1 => g.fibre 0) h1
  exact absurd h2 (by decide)

theorem reversed_val_ne_tautological_val : (reversed.{u}).1 ≠ (tautological.{u}).1 := by
  intro h
  have hm := reversed_mul.{u}
  rw [h, tautological_mul] at hm
  exact assEdge_mul_ne_rev hm.symm

theorem reversed_ne_tautological : reversed.{u} ≠ tautological.{u} :=
  fun h => reversed_val_ne_tautological_val (congrArg Subtype.val h)

end SSet.ReversedAssociativeExample
