import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.PointedSpaces

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

/-- The ∞-category of spaces `S = N_Δ(Kan)` as an object of `QCat`: the simplicial set
`SSet.kanComplexNerve` together with the theorem that it is a quasi-category.

See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
abbrev kanComplexNerve.qcat : QCat.{u + 1} :=
  ⟨kanComplexNerve.{u}, kanComplexNerve_isQuasicategory.{u}⟩

/-- Reversing the order of the vertices of the simplices of `Δ[m]` twice is the identity: the
isomorphism `Δ[m]ᵒᵖ ≅ Δ[m]` read backwards is an involution on simplices.

See more: ours (auxiliary: opposites of simplicial sets, used for `T_M`).
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem stdSimplex.opIso_inv_app_involutive {m : ℕ} (d : SimplexCategoryᵒᵖ)
    (x : (Δ[m] : SSet.{u}).obj d) :
    (stdSimplex.opIso.{u} ⦋m⦌).inv.app d ((stdSimplex.opIso.{u} ⦋m⦌).inv.app d x) = x := by
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ k => ?_
  refine SSet.stdSimplex.ext _ _ (fun j => ?_)
  change SSet.opObjEquiv.{u} (stdSimplex.opObjEquiv.{u, u}.symm
    (SSet.opObjEquiv.{u} (stdSimplex.opObjEquiv.{u, u}.symm x))) j = x j
  rw [stdSimplex.opObjEquiv_opObjEquiv_symm_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  simp

/-- The opposite `Xᵒᵖ` of a quasi-category `X` is a quasi-category: an inner horn `Λ[n, i]` in
`Xᵒᵖ` is an inner horn `Λ[n, n - i]` in `X`, and a filler there is a filler here.

See more: ours (auxiliary: opposites of simplicial sets, used for `T_M`).
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem quasicategory_op (X : SSet.{u}) [X.Quasicategory] : X.op.Quasicategory where
  hornFilling' n i σ₀ h0 hn := by
    have h0' : 0 < i.rev := by
      rw [Fin.lt_def] at hn ⊢
      simp only [Fin.val_rev, Fin.val_zero, Fin.val_last] at hn ⊢
      omega
    have hn' : i.rev < Fin.last (n + 2) := by
      rw [Fin.lt_def] at h0 ⊢
      simp only [Fin.val_rev, Fin.val_zero, Fin.val_last] at h0 ⊢
      omega
    have mem : ∀ (d : SimplexCategoryᵒᵖ) (y : (Δ[n + 2] : SSet.{u}).obj d),
        y ∈ (Λ[n + 2, i.rev]).obj d →
          (stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d y ∈ (Λ[n + 2, i]).op.obj d := by
      intro d y hy
      rw [← op_horn] at hy
      exact hy
    let j : (Λ[n + 2, i.rev] : SSet.{u}) ⟶ opFunctor.obj (Λ[n + 2, i] : SSet.{u}) :=
      { app d := TypeCat.ofHom fun y =>
          ⟨(stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d y.1, mem d y.1 y.2⟩
        naturality d e f := by
          ext y
          apply Subtype.ext
          have h := ConcreteCategory.congr_hom
            ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.naturality f) y.1
          change (stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app e ((Δ[n + 2] : SSet.{u}).map f y.1) =
            (Δ[n + 2] : SSet.{u}).op.map f ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d y.1)
          exact h }
    let τ₀ : (Λ[n + 2, i.rev] : SSet.{u}) ⟶ X :=
      j ≫ opFunctor.map σ₀ ≫ (opFunctorCompOpFunctorIso.app X).hom
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling' τ₀ h0' hn'
    refine ⟨(stdSimplex.opIso.{u} ⦋n + 2⦌).inv ≫ opFunctor.map τ, ?_⟩
    ext d x
    have hx : (stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d x.1 ∈ (Λ[n + 2, i.rev]).obj d := by
      rw [← op_horn]
      show (stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d
        ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d x.1) ∈ (Λ[n + 2, i]).obj d
      rw [stdSimplex.opIso_inv_app_involutive]
      exact x.2
    have key := ConcreteCategory.congr_hom (congr_app hτ d) ⟨_, hx⟩
    have hx' : (stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d
        ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d x.1) ∈ (Λ[n + 2, i]).obj d := mem d _ hx
    have hxx : (⟨_, hx'⟩ : (Λ[n + 2, i] : SSet.{u}).obj d) = x :=
      Subtype.ext (stdSimplex.opIso_inv_app_involutive d x.1)
    change σ₀.app d x = τ.app d ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d x.1)
    change σ₀.app d ⟨_, hx'⟩ = τ.app d ((stdSimplex.opIso.{u} ⦋n + 2⦌).inv.app d x.1) at key
    rw [hxx] at key
    exact key

/-- The theory `T_M = (Mod_M^ff(S))ᵒᵖ` of a monadic functor is a quasi-category (for any `S` with
a point): a full sub-simplicial set of the quasi-category `Mod_M(S)`, then its opposite. One of the
conditions for `T_M` to be an algebraic theory; finite products and the powers of `F(pt)` are
not proved here.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem MonadicFunctor.theory_quasicategory {S : QCat.{u}} (M : MonadicFunctor S)
    (pt : S.obj _⦋0⦌) : (M.theory pt).Quasicategory :=
  haveI := M.modules.property
  haveI := fullSubcomplex_isQuasicategory (X := M.modules.obj) (M.IsFiniteFree pt)
  quasicategory_op _

namespace MonadicFunctor

variable (M : MonadicFunctor kanComplexNerve.qcat.{u})

/-- The inclusion `T_M ⟶ Mod_M(S)ᵒᵖ`: the opposite of the inclusion of the full subcategory of
finite free modules (free on finite coproducts of the point).

See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
abbrev theoryIncl : M.theory kanComplexNerve.point ⟶ M.modules.obj.op :=
  opFunctor.map (fullSubcomplex M.modules.obj (M.IsFiniteFree kanComplexNerve.point)).ι

/-- The functor `Mod_M(S) ⟶ Fun(T_M, S)`, `x ↦ Map(-, x)` on the finite free modules: the Yoneda
embedding `Y` of `Mod_M(S)` restricted to the full subcategory `Mod_M^ff(S)`. The Yoneda embedding
is a parameter (the library has it as a structure with laws and no inhabitant), so the print's
⸢canonical⸣ holds only up to the choice of `Y`. The codomain is all of `Fun(T_M, S)`: that the
values are models (keep finite products) is not proved here.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
def restrictedYoneda (Y : YonedaEmbedding.{u} M.modules.obj) :
    M.modules.obj ⟶ (ihom (M.theory kanComplexNerve.point)).obj kanComplexNerve.{u} :=
  Y.yo ≫ (pre M.theoryIncl).app kanComplexNerve.{u}

/-- `R : Mod_M(S) ⟶ Mod_{T_M}(S)` is the canonical functor of the print, the restriction of the
Yoneda embedding `Y` to `Mod_M^ff(S)`: followed by the inclusion of the models into `Fun(T_M, S)`
it is `restrictedYoneda M Y`. Such an `R` exists exactly when the restricted Yoneda functor lands
in the models (not proved here), and it is then unique.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
def IsRestrictedYoneda (Y : YonedaEmbedding.{u} M.modules.obj)
    (R : M.modules.obj ⟶ (models (M.theory kanComplexNerve.point) kanComplexNerve.{u} :
      SSet.{u + 1})) : Prop :=
  R ≫ (models (M.theory kanComplexNerve.point) kanComplexNerve.{u}).ι = M.restrictedYoneda Y

/-- Evaluating the restricted Yoneda functor at a vertex `t` of `T_M` is evaluating the Yoneda
embedding at the finite free module `t`: `R(x)(t) = Y(x)(t)`.

See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix B, unnumbered, prose after Proposition B.4, pdf p. 24.
Catalogue: ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem restrictedYoneda_evalAt (Y : YonedaEmbedding.{u} M.modules.obj)
    (t : (M.theory kanComplexNerve.point) _⦋0⦌) :
    M.restrictedYoneda Y ≫ evalAt kanComplexNerve.{u} t =
      Y.yo ≫ evalAt kanComplexNerve.{u} (M.theoryIncl.app _ t) := by
  have h : (pre M.theoryIncl).app kanComplexNerve.{u} ≫ lift (const t) (𝟙 _) =
      lift (const t) (𝟙 _) ≫ (_ ◁ (pre M.theoryIncl).app kanComplexNerve.{u}) := by
    ext : 1 <;> simp
  simp only [restrictedYoneda, evalAt, Category.assoc]
  rw [reassoc_of% h, id_tensor_pre_app_comp_ev]
  congr 1

/-- The comparison functor `R : Mod_M(S) ⟶ Mod_{T_M}(S)` of a monad `M` on the ∞-category of
spaces, for the Yoneda embedding `Y` of `Mod_M(S)`: a functor into the models of `T_M` that is,
as a functor into `Fun(T_M, S)`, the Yoneda embedding followed by restriction to the finite free
modules. There is at most one, and one exists exactly when every `Map(-, A)` so restricted is a
model.

This falls short of the source, where `R` is one canonical functor. Here the Yoneda embedding `Y` is
an argument, because the library constructs none of this form for the modules over a monad, and it
is not proved that every `Map(-, A)` so restricted is a model. So `R` is described but not
constructed, and the type may be empty.

See more: gepner-groth-nikolaus-universality p.24 -/
structure Comparison (Y : YonedaEmbedding.{u} M.modules.obj) where
  /-- The functor `R`. -/
  toFun : M.modules.obj ⟶ (models (M.theory kanComplexNerve.point) kanComplexNerve.{u} :
    SSet.{u + 1})
  /-- `R` is the restricted Yoneda embedding. -/
  isRestrictedYoneda : M.IsRestrictedYoneda Y toFun

/-- `M` is *algebraic*: for some Yoneda embedding of `Mod_M(S)`, the comparison functor `R` is an
equivalence of ∞-categories. -/
def IsAlgebraic : Prop :=
  ∃ (Y : YonedaEmbedding.{u} M.modules.obj) (R : M.Comparison Y),
    IsCategoricalEquivalence R.toFun

end MonadicFunctor

end SSet
