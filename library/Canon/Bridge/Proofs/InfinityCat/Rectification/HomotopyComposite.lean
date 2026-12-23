/-
Composing homotopies relative to a simplicial subset.
-/
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeHorn
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# Composites of homotopies relative to a simplicial subset

In a quasicategory two invertible homotopies which follow each other, the first constant on a
simplicial subset, compose to one which agrees with the second there.

## Main results

* `SSet.exists_relativeComposite`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

open InfinityCat

variable {X B : SSet.{u}}

/-- A cylinder with invertible edge over a vertex carries every edge over it to an equivalence. -/
theorem isEquivalenceEdge_cylinder {h : B ⊗ Δ[1] ⟶ X} {b : B _⦋0⦌}
    (hb : IsEquivalenceEdge_o (Edge.mk' (h.app _ (B.σ 0 b, stdSimplex.objMk₁ 1))))
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' (h.app _ (B.σ 0 b, t))) := by
  obtain ⟨j, rfl⟩ := stdSimplex.objMk₁_surjective t
  have hdeg : ∀ c : Fin 2, (stdSimplex.objMk₁ j : (Δ[1] : SSet.{u}) _⦋1⦌) =
      (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm c) →
        IsEquivalenceEdge_o (Edge.mk' (h.app _ (B.σ 0 b, stdSimplex.objMk₁ j))) := fun c e => by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_σ (h.app (op ⦋0⦌)
        ((b, stdSimplex.obj₀Equiv.symm c) : (B ⊗ Δ[1] : SSet.{u}).obj (op ⦋0⦌))))
    exact ((congrArg (fun t => h.app _ (B.σ 0 b, t)) e).trans
      (NatTrans.naturality_apply h _
        ((b, stdSimplex.obj₀Equiv.symm c) : (B ⊗ Δ[1] : SSet.{u}).obj (op ⦋0⦌)))).symm
  fin_cases j
  · exact hdeg 1 (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  · exact hb
  · exact hdeg 0 (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)

/-- Two invertible homotopies which follow each other, the first constant on a simplicial subset,
compose to one which agrees with the second there. -/
theorem exists_relativeComposite [Quasicategory X] (A : B.Subcomplex) (F L : B ⊗ Δ[1] ⟶ X)
    (h : ι₁ ≫ F = ι₀ ≫ L)
    (hF : A.ι ▷ _ ≫ F = fst _ _ ≫ A.ι ≫ ι₀ ≫ L)
    (hF' : ∀ b : B _⦋0⦌,
      IsEquivalenceEdge_o (Edge.mk' (F.app _ (B.σ 0 b, stdSimplex.objMk₁ 1))))
    (hL' : ∀ b : B _⦋0⦌,
      IsEquivalenceEdge_o (Edge.mk' (L.app _ (B.σ 0 b, stdSimplex.objMk₁ 1)))) :
    ∃ K : Homotopy (ι₀ ≫ F) (ι₁ ≫ L), K.IsInvertible ∧ A.ι ▷ _ ≫ K.h = A.ι ▷ _ ≫ L := by
  let W : SSet.{u} := B ⊗ Δ[2]
  let P : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 2}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let Q : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 0}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let R : W.Subcomplex := A.preimage (fst _ _)
  let s₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
  let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 1)
  obtain ⟨G, hGP, hGQ⟩ := exists_glue P Q (P ⊔ Q) le_rfl (P.ι ≫ B ◁ s₁ ≫ F) (Q.ι ≫ B ◁ s₀ ≫ L)
    (fun d z hP hQ => by
      have hv : ∀ l, stdSimplex.asOrderHom z.2 l = 1 := fun l => by
        have h₂ := hP l
        have h₀ := hQ l
        generalize stdSimplex.asOrderHom z.2 l = w at h₀ h₂
        fin_cases w <;> simp_all
      have e₁ : s₁.app d z.2 = stdSimplex.const 1 1 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (1 : Fin 2)) (hv l)
      have e₀ : s₀.app d z.2 = stdSimplex.const 1 0 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (0 : Fin 2)) (hv l)
      show F.app d (z.1, s₁.app d z.2) = L.app d (z.1, s₀.app d z.2)
      rw [e₁, e₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z.1)
  have hΛ : ∀ d (z : W.obj d), z.2 ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj d →
      z ∈ (P ⊔ Q).obj d := fun d z hz => by
    obtain ⟨c, hc, hc'⟩ : ∃ c, c ≠ (1 : Fin 3) ∧ ∀ l, stdSimplex.asOrderHom z.2 l ≠ c := by
      by_contra hne
      push Not at hne
      refine hz (Set.eq_univ_of_forall fun c => ?_)
      rcases eq_or_ne c 1 with rfl | hc
      · exact Or.inr rfl
      · exact Or.inl (hne c hc)
    fin_cases c
    · exact Or.inr hc'
    · exact absurd rfl hc
    · exact Or.inl hc'
  obtain ⟨f, hfPQ, hfR⟩ := exists_glue (P ⊔ Q) R
    (A.unionProd (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)) (by
      rintro d z (⟨-, hz⟩ | ⟨hz, -⟩)
      · exact Or.inl (hΛ d z hz)
      · exact Or.inr hz)
    G (R.ι ≫ B ◁ s₀ ≫ L) (fun d z hPQ hR => by
      rcases hPQ with hP | hQ
      · refine (hGP d z _ hP).trans ?_
        show F.app d (z.1, s₁.app d z.2) = L.app d (z.1, s₀.app d z.2)
        have e₀ : s₀.app d z.2 = stdSimplex.const 1 0 d := stdSimplex.ext _ _ fun l => by
          have h₂ := hP l
          show Fin.predAbove (0 : Fin 2) (stdSimplex.asOrderHom z.2 l) = 0
          generalize stdSimplex.asOrderHom z.2 l = w at h₂
          fin_cases w
          · rfl
          · rfl
          · exact absurd rfl h₂
        rw [e₀]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF d)
          ((⟨z.1, hR⟩, s₁.app d z.2) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
      · exact (hGQ d z _ hQ).trans rfl)
  have hf : IsVerticallyInvertible f := fun b e hbe => by
    rcases hbe with hb | hb
    · rcases hΛ _ _ hb.2 with hP | hQ
      · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
          ((hfPQ _ _ _ (Or.inl hP)).trans (hGP _ _ _ hP)).symm
          (isEquivalenceEdge_cylinder (hF' b) (s₁.app _ e))
      · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
          ((hfPQ _ _ _ (Or.inr hQ)).trans (hGQ _ _ _ hQ)).symm
          (isEquivalenceEdge_cylinder (hL' b) (s₀.app _ e))
    · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hfR _ _ _ hb.1).symm
        (isEquivalenceEdge_cylinder (hL' b) (s₀.app _ e))
  obtain ⟨H, hH, hHe⟩ := exists_extension_horn hasEquivalenceHornFillers A (1 : Fin 3) f hf
  let d₁ : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.map (SimplexCategory.δ 1)
  have hval : ∀ d (z : W.obj d) (hz), H.app d z = f.app d ⟨z, hz⟩ := fun d z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨z, hz⟩
  refine ⟨Homotopy.ofCylinder (B ◁ d₁ ≫ H) ?_ ?_, fun b => ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hP : ((x, d₁.app d (stdSimplex.const 1 0 d)) : W.obj d) ∈ P.obj d :=
      fun _ => show Fin.succAbove (1 : Fin 3) (0 : Fin 2) ≠ 2 by decide
    refine ((hval d _ (Or.inl ⟨trivial, ?_⟩)).trans
      ((hfPQ d _ _ (Or.inl hP)).trans (hGP d _ _ hP))).trans ?_
    · exact fun hs => absurd (Set.eq_univ_iff_forall.1 hs 2)
        (by rintro (⟨l, hl⟩ | hl) <;> first | exact hP l hl | simp at hl)
    · exact congrArg (F.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hQ : ((x, d₁.app d (stdSimplex.const 1 1 d)) : W.obj d) ∈ Q.obj d :=
      fun _ => show Fin.succAbove (1 : Fin 3) (1 : Fin 2) ≠ 0 by decide
    refine ((hval d _ (Or.inl ⟨trivial, ?_⟩)).trans
      ((hfPQ d _ _ (Or.inr hQ)).trans (hGQ d _ _ hQ))).trans ?_
    · exact fun hs => absurd (Set.eq_univ_iff_forall.1 hs 0)
        (by rintro (⟨l, hl⟩ | hl) <;> first | exact hQ l hl | simp at hl)
    · exact congrArg (L.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (hHe b (d₁.app _ (stdSimplex.objMk₁ 1)))
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    refine ((hval d (z.1.1, d₁.app d z.2) (Or.inr ⟨z.1.2, trivial⟩)).trans
      (hfR d _ _ z.1.2)).trans ?_
    refine congrArg (L.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
    show Fin.predAbove (0 : Fin 2) (Fin.succAbove (1 : Fin 3) (stdSimplex.asOrderHom z.2 l)) =
      stdSimplex.asOrderHom z.2 l
    generalize stdSimplex.asOrderHom z.2 l = w
    fin_cases w <;> rfl

end SSet
