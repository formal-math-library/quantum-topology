import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract

/-!
# Weak equivalences on unions of components

A property of vertices which the two ends of every edge share cuts out a union of components, and
a weak equivalence restricts to one between such parts, as a retract of it.

## Main results

* `Canon.IsWeakEquivalence.fromPreimage_fullSubcomplex`
-/

open CategoryTheory Simplicial Opposite

namespace SSet

variable {B : SSet.{0}} {R : B _⦋0⦌ → Prop}

/-- The vertices of one simplex share a property which the ends of every edge share. -/
theorem iff_vertices_of_edge (hR : ∀ {a b : B _⦋0⦌} (_ : Edge a b), R a ↔ R b)
    {m : SimplexCategoryᵒᵖ} (σ : B.obj m) (i j : Fin (m.unop.len + 1)) :
    R (B.map (SimplexCategory.const ⦋0⦌ m.unop i).op σ) ↔
      R (B.map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) := by
  have key : ∀ (a b : Fin (m.unop.len + 1)), a ≤ b →
      (R (B.map (SimplexCategory.const ⦋0⦌ m.unop a).op σ) ↔
        R (B.map (SimplexCategory.const ⦋0⦌ m.unop b).op σ)) := by
    intro a b h
    let φ : ⦋1⦌ ⟶ m.unop := SimplexCategory.mkOfLe a b h
    have ha : SimplexCategory.δ (1 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ m.unop a := by
      ext k
      fin_cases k
      rfl
    have hb : SimplexCategory.δ (0 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ m.unop b := by
      ext k
      fin_cases k
      rfl
    refine hR (Edge.mk (B.map φ.op σ) ?_ ?_)
    · show B.map (SimplexCategory.δ (1 : Fin 2)).op _ = _
      rw [← Functor.map_comp_apply, ← op_comp, ha]
    · show B.map (SimplexCategory.δ (0 : Fin 2)).op _ = _
      rw [← Functor.map_comp_apply, ← op_comp, hb]
  rcases le_total i j with h | h
  exacts [key i j h, (key j i h).symm]

/-- A simplex of a union of components is one with its first vertex there. -/
theorem mem_fullSubcomplex_iff_zero (hR : ∀ {a b : B _⦋0⦌} (_ : Edge a b), R a ↔ R b)
    {m : SimplexCategoryᵒᵖ} (σ : B.obj m) :
    σ ∈ (B.fullSubcomplex_o R).obj m ↔ R (B.map (SimplexCategory.const ⦋0⦌ m.unop 0).op σ) :=
  ⟨fun h ↦ h 0, fun h i ↦ (iff_vertices_of_edge hR σ 0 i).1 h⟩

/-- A simplex lies in a union of components with any one of its restrictions. -/
theorem mem_fullSubcomplex_map_iff (hR : ∀ {a b : B _⦋0⦌} (_ : Edge a b), R a ↔ R b)
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (σ : B.obj m) :
    B.map g σ ∈ (B.fullSubcomplex_o R).obj m' ↔ σ ∈ (B.fullSubcomplex_o R).obj m := by
  refine ⟨fun h ↦ ?_, fun h ↦ (B.fullSubcomplex_o R).map g h⟩
  rw [mem_fullSubcomplex_iff_zero hR]
  have h₀ := h 0
  rw [← Functor.map_comp_apply, show g ≫ (SimplexCategory.const ⦋0⦌ m'.unop 0).op =
    (SimplexCategory.const ⦋0⦌ m.unop (g.unop.toOrderHom 0)).op from
      Quiver.Hom.unop_inj (SimplexCategory.const_comp _ _ _)] at h₀
  exact (iff_vertices_of_edge hR σ (g.unop.toOrderHom 0) 0).1 h₀

end SSet

namespace Canon.IsWeakEquivalence

variable {E B : SSet.{0}} {g : E ⟶ B} {R : B _⦋0⦌ → Prop}

open Classical in
/-- The simplices outside a union of components sent to a vertex in it. -/
private noncomputable def componentRetraction (hR : ∀ {a b : B _⦋0⦌} (_ : SSet.Edge a b), R a ↔ R b)
    (h : E ⟶ B) (e : E _⦋0⦌) (he : h.app _ e ∈ (B.fullSubcomplex_o R).obj (op ⦋0⦌)) :
    E ⟶ ((B.fullSubcomplex_o R).preimage h : SSet.{0}) where
  app m := ↾fun σ ↦ ⟨if h.app m σ ∈ (B.fullSubcomplex_o R).obj m then σ
      else E.map (SimplexCategory.const m.unop ⦋0⦌ 0).op e, by
    split_ifs with hσ
    · exact hσ
    · show h.app m (E.map _ e) ∈ (B.fullSubcomplex_o R).obj m
      rw [NatTrans.naturality_apply]
      exact (B.fullSubcomplex_o R).map _ he⟩
  naturality m m' u := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext <| by
    have hiff : h.app m' (E.map u σ) ∈ (B.fullSubcomplex_o R).obj m' ↔
        h.app m σ ∈ (B.fullSubcomplex_o R).obj m := by
      rw [NatTrans.naturality_apply h u σ]
      exact SSet.mem_fullSubcomplex_map_iff hR u _
    show (if h.app m' (E.map u σ) ∈ (B.fullSubcomplex_o R).obj m' then E.map u σ else _) =
      E.map u (if h.app m σ ∈ (B.fullSubcomplex_o R).obj m then σ else _)
    by_cases hσ : h.app m σ ∈ (B.fullSubcomplex_o R).obj m
    · rw [if_pos hσ, if_pos (hiff.2 hσ)]
    · rw [if_neg hσ, if_neg (mt hiff.1 hσ), ← Functor.map_comp_apply]
      exact congrArg (fun φ ↦ E.map φ e) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A weak equivalence restricts to one between unions of components. -/
theorem fromPreimage_fullSubcomplex (hg : IsWeakEquivalence g)
    (hR : ∀ {a b : B _⦋0⦌} (_ : SSet.Edge a b), R a ↔ R b) :
    IsWeakEquivalence ((B.fullSubcomplex_o R).fromPreimage g) := by
  classical
  by_cases hne : ∃ b, R b
  · obtain ⟨b, hb⟩ := hne
    obtain ⟨c, hc⟩ := hg.bijective_mapπ₀.2 (SSet.π₀.mk b)
    obtain ⟨e, rfl⟩ := c.mk_surjective
    have he : R (g.app _ e) := by
      let d : SSet.π₀ B → Prop := SSet.π₀.lift R fun _ _ s ↦ propext (hR s)
      rw [SSet.mapπ₀_mk] at hc
      exact ((congrArg d hc).trans (SSet.π₀.lift_mk _ _ _)).symm.trans (SSet.π₀.lift_mk _ _ _) ▸ hb
    have hmem : g.app _ e ∈ (B.fullSubcomplex_o R).obj (op ⦋0⦌) := fun i ↦ by
      rw [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌).unop i = 𝟙 _ from
        SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]
      exact he
    refine of_retract (g' := g) ⟨Arrow.homMk ((B.fullSubcomplex_o R).preimage g).ι
      (B.fullSubcomplex_o R).ι rfl, Arrow.homMk (componentRetraction hR g e hmem)
        (componentRetraction hR (𝟙 B) (g.app _ e) hmem) ?_, ?_⟩ hg
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
      show g.app m (if g.app m σ ∈ (B.fullSubcomplex_o R).obj m then σ else _) =
        if g.app m σ ∈ (B.fullSubcomplex_o R).obj m then g.app m σ else _
      by_cases hσ : g.app m σ ∈ (B.fullSubcomplex_o R).obj m
      · rw [if_pos hσ, if_pos hσ]
      · rw [if_neg hσ, if_neg hσ]
        exact NatTrans.naturality_apply g _ e
    · refine Arrow.hom_ext _ _ ?_ ?_ <;>
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
      · exact if_pos σ.2
      · exact if_pos σ.2
  · have : IsIso ((B.fullSubcomplex_o R).fromPreimage g) := by
      have : ∀ m, IsIso (((B.fullSubcomplex_o R).fromPreimage g).app m) := fun m ↦
        (isIso_iff_bijective _).2 ⟨fun x ↦ absurd ⟨_, x.2 0⟩ hne,
          fun x ↦ absurd ⟨_, x.2 0⟩ hne⟩
      exact NatIso.isIso_of_isIso_app _
    exact of_isIso _

end Canon.IsWeakEquivalence
