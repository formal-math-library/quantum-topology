import Canon.CategoryTheory.Enriched.Tensoring
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Limits.Shapes.Products

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.TensoringCheck

open Limits Opposite

/-- A cocone over the constant diagram at `t` has the same leg at two objects of `Kᵒᵖ`
that a zigzag of `K` joins. -/
theorem cocone_app_eq_of_zigzag {C : Type u₁} [Category.{v₁} C] {K : Type u₂} [Category.{v₂} K]
    {t : C} (s : Cocone ((Functor.const Kᵒᵖ).obj t)) {k k' : K} (h : Zigzag k k') :
    s.ι.app (op k) = s.ι.app (op k') := by
  induction h with
  | refl => rfl
  | tail _ hz ih =>
    refine ih.trans ?_
    rcases hz with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact (Category.id_comp _).symm.trans (s.w f.op)
    · exact ((Category.id_comp _).symm.trans (s.w f.op)).symm

/-- The cocone over the constant diagram at `t` with apex `∐_{π₀K} t`, whose leg at an
object is the coprojection of its connected component. -/
noncomputable def sigmaCocone {C : Type u₁} [Category.{v₁} C] (K : Type u₂) [Category.{v₂} K]
    (t : C) [HasCoproduct fun _ : ConnectedComponents K => t] :
    Cocone ((Functor.const Kᵒᵖ).obj t) where
  pt := ∐ fun _ : ConnectedComponents K => t
  ι :=
    { app := fun k =>
        Limits.Sigma.ι (fun _ : ConnectedComponents K => t) (ConnectedComponents.mk k.unop)
      naturality := fun _ _ f =>
        (Category.id_comp _).trans
          ((congrArg (Limits.Sigma.ι (fun _ : ConnectedComponents K => t))
            (Quotient.sound (Zigzag.of_hom f.unop))).trans (Category.comp_id _).symm) }

/-- `sigmaCocone K t` is a colimit cocone. -/
noncomputable def isColimitSigmaCocone {C : Type u₁} [Category.{v₁} C] (K : Type u₂)
    [Category.{v₂} K] (t : C) [HasCoproduct fun _ : ConnectedComponents K => t] :
    IsColimit (sigmaCocone K t) where
  desc s := Limits.Sigma.desc fun c : ConnectedComponents K => s.ι.app (op (Quotient.out c))
  fac s k := by
    change Limits.Sigma.ι _ _ ≫ Limits.Sigma.desc _ = _
    rw [Limits.Sigma.ι_desc]
    exact cocone_app_eq_of_zigzag s
      (Quotient.exact (Quotient.out_eq (ConnectedComponents.mk k.unop)))
  uniq s m hm := by
    refine Limits.Sigma.hom_ext _ _ fun c => ?_
    rw [Limits.Sigma.ι_desc]
    exact (congrArg (fun d => Limits.Sigma.ι (fun _ : ConnectedComponents K => t) d ≫ m)
      (Quotient.out_eq c).symm).trans (hm (op (Quotient.out c)))

/-- The due: the colimit over `Kᵒᵖ` of the constant diagram at `t` is the coproduct of copies
of `t` over the connected components of `K`, `constColimit K t ≅ ∐_{π₀K} t`. -/
theorem nonempty_constColimit_iso_sigma {C : Type u₁} [Category.{v₁} C] (K : Type u₂)
    [Category.{v₂} K] (t : C) [HasColimit ((Functor.const Kᵒᵖ).obj t)]
    [HasCoproduct fun _ : ConnectedComponents K => t] :
    Nonempty (constColimit K t ≅ ∐ fun _ : ConnectedComponents K => t) :=
  ⟨colimit.isoColimitCocone ⟨_, isColimitSigmaCocone K t⟩⟩

end CategoryTheory.TensoringCheck
