import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Maps of sheaves that are given locally

A homomorphism from a presheaf of abelian groups to a sheaf is determined by, and can be constructed
from, some of its values: it is enough that these are unique, additive, stable under restriction,
and exist locally (`ComplementaryLemmas.exists_hom_of_forall_exists`).
-/

universe w v u

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {P : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {F : Sheaf J AddCommGrpCat.{w}}
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- Let `T V` be groups of pairs of sections over `V` of a presheaf `P` and of a sheaf `F`, stable
under restriction. If the second member of such a pair is determined by the first, and if locally
every section of `P` is the first member of a pair, then the pairs are values of a homomorphism
`P ⟶ F`. -/
theorem exists_hom_of_forall_exists
    (T : ∀ V : C, AddSubgroup (P.obj (op V) × F.obj.obj (op V)))
    (hres : ∀ ⦃V V' : C⦄ (f : V' ⟶ V) (r : P.obj (op V)) (s : F.obj.obj (op V)),
      (r, s) ∈ T V → (P.map f.op r, F.obj.map f.op s) ∈ T V')
    (h0 : ∀ (V : C) (s : F.obj.obj (op V)), (0, s) ∈ T V → s = 0)
    (hloc : ∀ (V : C) (r : P.obj (op V)), ∃ R ∈ J V, ∀ (V' : C) (f : V' ⟶ V), R f →
      ∃ s, (P.map f.op r, s) ∈ T V') :
    ∃ t : P ⟶ F.obj, ∀ (V : C) (r : P.obj (op V)) (s : F.obj.obj (op V)), (r, s) ∈ T V →
      t.app (op V) r = s := by
  have hF {V : C} {R : Sieve V} (hR : R ∈ J V) :
      Presieve.IsSheafFor (F.obj ⋙ forget AddCommGrpCat) R.arrows :=
    (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose J (forget AddCommGrpCat.{w})).obj F).2 _ hR
  have huniq {V : C} {r : P.obj (op V)} {s s' : F.obj.obj (op V)} (h : (r, s) ∈ T V)
      (h' : (r, s') ∈ T V) : s = s' := by
    have := (T V).sub_mem h h'
    rw [Prod.mk_sub_mk, sub_self] at this
    exact sub_eq_zero.1 (h0 V _ this)
  let S (V : C) (r : P.obj (op V)) (s : F.obj.obj (op V)) : Sieve V :=
    { arrows V' f := (P.map f.op r, F.obj.map f.op s) ∈ T V'
      downward_closed := by
        intro V' V'' f hf g
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact hres g _ _ hf }
  have key (V : C) (r : P.obj (op V)) : ∃ s, S V r s ∈ J V := by
    obtain ⟨R, hR, h⟩ := hloc V r
    choose x hx using h
    obtain ⟨s, hs, -⟩ := hF hR (fun V' f hf ↦ x V' f hf)
      fun V₁ V₂ V' g₁ g₂ f₁ f₂ h₁ h₂ h ↦ by
        have h3 := hres g₁ _ _ (hx _ f₁ h₁)
        have h4 := hres g₂ _ _ (hx _ f₂ h₂)
        rw [← Functor.map_comp_apply, ← op_comp] at h3 h4
        rw [h] at h3
        exact huniq h3 h4
    refine ⟨s, J.superset_covering (fun V' f hf ↦ ?_) hR⟩
    change (P.map f.op r, F.obj.map f.op s) ∈ T V'
    rw [show F.obj.map f.op s = x V' f hf from hs f hf]
    exact hx V' f hf
  have hS {V : C} {r : P.obj (op V)} {s s' : F.obj.obj (op V)} (h : S V r s ∈ J V)
      (h' : S V r s' ∈ J V) : s = s' :=
    (hF (J.intersection_covering h h')).isSeparatedFor.ext fun V' f hf ↦ huniq hf.1 hf.2
  choose t ht using key
  refine ⟨{ app V := AddCommGrpCat.ofHom (AddMonoidHom.mk' (t V.unop) fun r r' ↦ ?_)
            naturality V V' f := ?_ }, fun V r s h ↦ ?_⟩
  · refine hS (ht _ _) (J.superset_covering (fun V' f hf ↦ ?_)
      (J.intersection_covering (ht _ r) (ht _ r')))
    have := (T V').add_mem hf.1 hf.2
    rw [Prod.mk_add_mk, ← map_add, ← map_add] at this
    exact this
  · ext r
    refine hS (ht _ _) (J.superset_covering (fun V'' g hg ↦ ?_) (J.pullback_stable f.unop (ht _ r)))
    have h : (P.map (g ≫ f.unop).op r, F.obj.map (g ≫ f.unop).op (t _ r)) ∈ T V'' := hg
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply] at h
    exact h
  · refine hS (ht V r) (J.superset_covering (fun V' f _ ↦ hres f _ _ h) (J.top_mem V))

end ComplementaryLemmas
