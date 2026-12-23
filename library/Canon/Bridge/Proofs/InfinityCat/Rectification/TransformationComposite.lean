/-
Composites of transformations over the nerve of a category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Composites of transformations over the nerve of a category

Two transformations into a quasicategory over the nerve of a category, one starting where the
other ends and both constant over the nerve, have a composite that is constant over it as well:
an inner horn of transformations fills, and a triangle of a nerve is determined by two of its
sides.  The composite is invertible at a vertex at which both are.

## Main results

* `InfinityCat.exists_composite_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

variable {B X : SSet.{u}} [Quasicategory X] {C : Type u} [Category.{0} C] {π : X ⟶ nerve C}

omit [Quasicategory X] in
/-- A simplex of `Δ[2]` on the horn at the middle vertex avoids the first or the last vertex. -/
theorem avoids_of_mem_horn₂₁ {d : SimplexCategoryᵒᵖ} {z : (Δ[2] : SSet.{u}).obj d}
    (hz : z ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj d) :
    (∀ l, stdSimplex.asOrderHom z l ≠ 2) ∨ ∀ l, stdSimplex.asOrderHom z l ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨l₂, hl₂⟩, l₀, hl₀⟩ := hne
  refine hz (Set.eq_univ_of_forall fun c => ?_)
  fin_cases c
  · exact Or.inl ⟨l₀, hl₀⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨l₂, hl₂⟩

/-- Transformations over the nerve of a category that follow each other have a composite over it,
invertible at the vertices at which both are. -/
theorem exists_composite_transformation {f : B ⟶ X} (H K : B ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = f)
    (h : ι₁ ≫ H = ι₀ ≫ K) (hH : H ≫ π = fst _ _ ≫ f ≫ π) (hK : K ≫ π = fst _ _ ≫ f ≫ π) :
    ∃ L : B ⊗ Δ[1] ⟶ X, ι₀ ≫ L = f ∧ ι₁ ≫ L = ι₁ ≫ K ∧ L ≫ π = fst _ _ ≫ f ≫ π ∧
      ∀ v, IsEquivalenceEdge_o (Edge.mk' (track H v)) →
        IsEquivalenceEdge_o (Edge.mk' (track K v)) →
          IsEquivalenceEdge_o (Edge.mk' (track L v)) := by
  let W : SSet.{u} := B ⊗ Δ[2]
  let P : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 2}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let Q : W.Subcomplex :=
    { obj := fun _ => {z | ∀ l, stdSimplex.asOrderHom z.2 l ≠ 0}
      map := fun g _ hz l => hz (g.unop.toOrderHom l) }
  let s₀ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 0)
  let s₁ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.σ 1)
  obtain ⟨φ, hφP, hφQ⟩ := exists_glue P Q
    ((⊥ : B.Subcomplex).unionProd (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)) (by
      rintro d z (⟨-, hz⟩ | ⟨hz, -⟩)
      · exact avoids_of_mem_horn₂₁ hz
      · exact hz.elim)
    (P.ι ≫ B ◁ s₁ ≫ H) (Q.ι ≫ B ◁ s₀ ≫ K) (fun d z hP hQ => by
      have hv : ∀ l, stdSimplex.asOrderHom z.2 l = 1 := fun l => by
        have h₂ := hP l
        have h₁ := hQ l
        generalize stdSimplex.asOrderHom z.2 l = w at h₁ h₂
        fin_cases w <;> simp_all
      have e₁ : s₁.app d z.2 = stdSimplex.const 1 1 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (1 : Fin 2)) (hv l)
      have e₀ : s₀.app d z.2 = stdSimplex.const 1 0 d :=
        stdSimplex.ext _ _ fun l => congrArg (Fin.predAbove (0 : Fin 2)) (hv l)
      show H.app d (z.1, s₁.app d z.2) = K.app d (z.1, s₀.app d z.2)
      rw [e₁, e₀]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) z.1)
  obtain ⟨G, hG⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι
    (⊥ : B.Subcomplex) (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι (by decide) (by decide))) φ
  have hval : ∀ d (z : W.obj d) (hz), G.app d z = φ.app d ⟨z, hz⟩ := fun d z hz =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨z, hz⟩
  have hΛ : ∀ (a : Fin 3), a ≠ 1 → ∀ d (z : W.obj d),
      (∀ l, stdSimplex.asOrderHom z.2 l ≠ a) → z ∈ ((⊥ : B.Subcomplex).unionProd
        (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex)).obj d :=
    fun a ha d z hz => Or.inl ⟨trivial, fun hs => by
      rcases Set.eq_univ_iff_forall.1 hs a with ⟨l, hl⟩ | hl
      · exact hz l hl
      · exact ha hl⟩
  have hside₂ : B ◁ SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ G = H := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hz : ((x.1, (SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3))).app d x.2) : W.obj d) ∈
        P.obj d := fun l => Fin.succAbove_ne 2 _
    refine ((hval d _ (hΛ 2 (by decide) d (x.1, _) hz)).trans (hφP d _ _ hz)).trans ?_
    exact congrArg (H.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (show ∀ a : Fin 2, (1 : Fin 2).predAbove ((2 : Fin 3).succAbove a) = a by decide) _))
  have hside₀ : B ◁ SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ G = K := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hz : ((x.1, (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3))).app d x.2) : W.obj d) ∈
        Q.obj d := fun l => Fin.succAbove_ne 0 _
    refine ((hval d _ (hΛ 0 (by decide) d (x.1, _) hz)).trans (hφQ d _ _ hz)).trans ?_
    exact congrArg (K.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (show ∀ a : Fin 2, (0 : Fin 2).predAbove ((0 : Fin 3).succAbove a) = a by decide) _))
  let L := B ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ G
  refine ⟨L, ?_, ?_, ?_, fun v hHv hKv => ?_⟩
  · rw [← h₀, ← hside₂]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · rw [← hside₀]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (G.app d) (Prod.ext rfl (stdSimplex.ext _ _ fun _ => rfl))
  · show (B ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ G) ≫ π = _
    rw [Category.assoc]
    refine nerve_third_side (i := 1) (c := 2) (by decide) (by decide) (by decide) (by decide)
      (G ≫ π) (f ≫ π) ?_ ?_
    · rw [← Category.assoc, hside₀, hK]
    · rw [← Category.assoc, hside₂, hH]
  let T : X _⦋2⦌ := G.app (op ⦋2⦌) (B.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op v,
    stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hT₂ : X.δ 2 T = track H v := (δ_triangle G v 2).trans (by rw [hside₂])
  have hT₀ : X.δ 0 T = track K v := (δ_triangle G v 0).trans (by rw [hside₀])
  have hT₁ : X.δ 1 T = track L v := δ_triangle G v 1
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) hT₁
    ((Canon.isEquivalenceEdge_triangle T
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) hT₀.symm hKv)).1
      (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) hT₂.symm hHv))

end

end InfinityCat
