import Canon.Bridge.Proofs.FactorizationHomology.Finality.FullPart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal

/-!
# Maps of full parts

A map of simplicial sets restricts to the full parts on vertices it preserves. Equivalence edges
of a full part are those of the whole, so the restriction is essentially surjective if the image
meets every class of equivalent vertices, and it is an equivalence on spaces of maps where the
map is one.

## Main definitions

* `SSet.fullPartMap`

## Main results

* `SSet.isEssentiallySurjective_fullPartMap`
* `SSet.isHomEquivalence_fullPartMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace SSet

variable {X Z : SSet.{u}} (f : X ⟶ Z) {P : X _⦋0⦌ → Prop} {Q : Z _⦋0⦌ → Prop}
  (hPQ : ∀ a, P a → Q (f.app _ a))

/-- The restriction of a map to full parts. -/
def fullPartMap : (X.fullSubcomplex_o P : SSet.{u}) ⟶ Z.fullSubcomplex_o Q :=
  Subcomplex.lift ((X.fullSubcomplex_o P).ι ≫ f) (by
    rintro m - ⟨σ, rfl⟩ i
    exact (congrArg Q (NatTrans.naturality_apply f _ σ.1)).mp (hPQ _ (σ.2 i)))

theorem mem_fullSubcomplex_two {W : SSet.{u}} {R : W _⦋0⦌ → Prop} (s : W _⦋2⦌)
    (h₀ : W.δ 0 s ∈ (W.fullSubcomplex_o R).obj (op ⦋1⦌))
    (h₂ : W.δ 2 s ∈ (W.fullSubcomplex_o R).obj (op ⦋1⦌)) :
    s ∈ (W.fullSubcomplex_o R).obj (op ⦋2⦌) := fun k ↦ by
  have key : ∀ (j : Fin 3) (i : Fin 2), W.δ j s ∈ (W.fullSubcomplex_o R).obj (op ⦋1⦌) →
      (SimplexCategory.δ j).toOrderHom i = k →
        R (W.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op s) := by
    rintro j i hj rfl
    have h : R (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (W.δ j s)) := hj i
    rwa [show W.δ j s = W.map (SimplexCategory.δ j).op s from rfl, ← Functor.map_comp_apply,
      ← op_comp, SimplexCategory.const_comp] at h
  fin_cases k
  · exact key 2 0 h₂ rfl
  · exact key 0 0 h₀ rfl
  · exact key 0 1 h₀ rfl

/-- An edge of a full part which is an equivalence in the whole is one in the part. -/
theorem isEquivalenceEdge_fullSubcomplex {W : SSet.{u}} {R : W _⦋0⦌ → Prop}
    {x y : (W.fullSubcomplex_o R : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : IsEquivalenceEdge_o (e.map (W.fullSubcomplex_o R).ι)) : IsEquivalenceEdge_o e := by
  obtain ⟨J⟩ := h
  have hinv : J.inv.edge ∈ (W.fullSubcomplex_o R).obj (op ⦋1⦌) := fun i ↦ by
    fin_cases i
    · refine (congrArg R ?_).mpr (prop_of_mem_fullSubcomplex y.2)
      refine Eq.trans (congrArg (fun φ ↦ W.map (Quiver.Hom.op φ) J.inv.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
          ext i; fin_cases i; rfl)) J.inv.src_eq
    · refine (congrArg R ?_).mpr (prop_of_mem_fullSubcomplex x.2)
      refine Eq.trans (congrArg (fun φ ↦ W.map (Quiver.Hom.op φ) J.inv.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i; rfl)) J.inv.tgt_eq
  have he : e.edge.1 ∈ (W.fullSubcomplex_o R).obj (op ⦋1⦌) := e.edge.2
  let inv : Edge y x := Edge.mk (⟨J.inv.edge, hinv⟩ : (W.fullSubcomplex_o R : SSet.{u}) _⦋1⦌)
    (Subtype.ext J.inv.src_eq) (Subtype.ext J.inv.tgt_eq)
  refine ⟨{ inv := inv, homInvId := ?_, invHomId := ?_ }⟩
  · exact Edge.CompStruct.mk ⟨J.homInvId.simplex, mem_fullSubcomplex_two _
      (J.homInvId.d₀.symm ▸ hinv) (J.homInvId.d₂.symm ▸ he)⟩
      (Subtype.ext J.homInvId.d₂) (Subtype.ext J.homInvId.d₀) (Subtype.ext J.homInvId.d₁)
  · exact Edge.CompStruct.mk ⟨J.invHomId.simplex, mem_fullSubcomplex_two _
      (J.invHomId.d₀.symm ▸ he) (J.invHomId.d₂.symm ▸ hinv)⟩
      (Subtype.ext J.invHomId.d₂) (Subtype.ext J.invHomId.d₀) (Subtype.ext J.invHomId.d₁)

/-- The restriction to full parts meets every class if the map does so on these vertices. -/
theorem isEssentiallySurjective_fullPartMap
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge q (f.app _ a)), P a ∧ IsEquivalenceEdge_o e) :
    IsEssentiallySurjective (fullPartMap f hPQ) := by
  intro q
  obtain ⟨a, e, ha, he⟩ := hs q.1 (prop_of_mem_fullSubcomplex q.2)
  have hmem : e.edge ∈ (Z.fullSubcomplex_o Q).obj (op ⦋1⦌) := fun i ↦ by
    fin_cases i
    · refine (congrArg Q ?_).mpr (prop_of_mem_fullSubcomplex q.2)
      refine Eq.trans (congrArg (fun φ ↦ Z.map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
          ext i; fin_cases i; rfl)) e.src_eq
    · refine (congrArg Q ?_).mpr (hPQ a ha)
      refine Eq.trans (congrArg (fun φ ↦ Z.map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i; rfl)) e.tgt_eq
  let b : (X.fullSubcomplex_o P : SSet.{u}) _⦋0⦌ := ⟨a, mem_fullSubcomplex_of_prop ha⟩
  let e' : Edge q ((fullPartMap f hPQ).app _ b) :=
    Edge.mk (⟨e.edge, hmem⟩ : (Z.fullSubcomplex_o Q : SSet.{u}) _⦋1⦌)
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  exact ⟨b, e', isEquivalenceEdge_fullSubcomplex e' (isEquivalenceEdge_of_edge_eq rfl he)⟩

/-- Equal vertices give the same fibre. -/
theorem isIso_homOfLE_vertexFibre {B E : SSet.{u}} (q : E ⟶ B) {x y : (Δ[0] : SSet.{u}) ⟶ B}
    (h : x = y) :
    IsIso (Subcomplex.homOfLE (le_of_eq (congrArg (vertexFibre q) h))) :=
  ⟨Subcomplex.homOfLE (le_of_eq (congrArg (vertexFibre q) h.symm)), rfl, rfl⟩

/-- The restriction to full parts is an equivalence on spaces of maps where the map is one. -/
theorem isHomEquivalence_fullPartMap
    (hf : ∀ (a : (Δ[0] : SSet.{u}) ⟶ X) (b : X _⦋0⦌), P (yonedaEquiv a) → P b →
      Canon.IsWeakEquivalence (fibreMap f a b)) :
    IsHomEquivalence (fullPartMap f hPQ) := by
  intro x y
  let ι := (X.fullSubcomplex_o P).ι
  let ι' := (Z.fullSubcomplex_o Q).ι
  let g := fullPartMap f hPQ
  have e : (x ≫ g) ≫ ι' = (x ≫ ι) ≫ f := rfl
  let k := Subcomplex.homOfLE
    (le_of_eq (congrArg (vertexFibre (overVertex.forget (ι'.app _ (g.app _ y)))) e))
  have hk : IsIso k := isIso_homOfLE_vertexFibre _ e
  have w : fibreMap g x y ≫ fibreMap ι' (x ≫ g) (g.app _ y) ≫ k =
      fibreMap ι x y ≫ fibreMap f (x ≫ ι) (ι.app _ y) :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl
  have h₁ : Canon.IsWeakEquivalence (fibreMap ι' (x ≫ g) (g.app _ y) ≫ k) :=
    (isHomEquivalence_fullSubcomplex_ι Q _ _).comp (Canon.IsWeakEquivalence.of_isIso k)
  refine (Canon.IsWeakEquivalence.comp_iff_left h₁).1 ?_
  refine (congrArg Canon.IsWeakEquivalence w).mpr ?_
  refine (isHomEquivalence_fullSubcomplex_ι P x y).comp
    (hf (x ≫ ι) _ ?_ (prop_of_mem_fullSubcomplex y.2))
  exact prop_of_mem_fullSubcomplex (yonedaEquiv x).2

end SSet
