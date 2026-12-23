import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal

/-!
# Families of algebras and modules over a product of ∞-operads

For a map `q : C ⟶ E × S` the simplicial set over `S` of the maps to the fibres of `C` that lie over
a given map to `E`, its part of the maps that preserve inert edges, and the modules over an algebra
that these give when `q` is the pullback of a map to a third ∞-operad.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C E E' Ek L LM P RM S Y : SSet.{u}}

/-- The edge `f` of `C` comes from an edge of the fibre over the vertex `s` of `S` that is inert
there. -/
def IsInertInFibre (q : C ⟶ E ⊗ S) (pE : E ⟶ finPointedNerve.{u}) (s : S _⦋0⦌) (f : C _⦋1⦌) :
    Prop :=
  ∃ f' : (fiber (q ≫ snd E S) s) _⦋1⦌,
    (pullback.fst (q ≫ snd E S) (const (X := Δ[0]) s)).app _ f' = f ∧
      IsInertOver (pullback.fst _ _ ≫ q ≫ fst E S ≫ pE) f'

/-- The simplicial set over `S` whose vertices over `s` are the maps `P ⟶ C` that lie over `π` and
over the vertex `s`. -/
abbrev familyFunctorSpace (π : P ⟶ E) (q : C ⟶ E ⊗ S) : SSet.{u} :=
  pullback ((ihom P).map q) (curry (π ⊗ₘ 𝟙 S))

/-- The part of `familyFunctorSpace π q` that is spanned by the maps which send the edges in `IP` to
inert edges of the fibre. -/
def familyAlgebras (π : P ⟶ E) (IP : P _⦋1⦌ → Prop) (q : C ⟶ E ⊗ S)
    (pE : E ⟶ finPointedNerve.{u}) : (familyFunctorSpace π q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e, IP e →
    IsInertInFibre q pE ((pullback.snd _ _ : familyFunctorSpace π q ⟶ S).app _ v)
      ((homOfVertex ((pullback.fst _ _ : familyFunctorSpace π q ⟶ (ihom P).obj C).app _ v)).app _ e)

/-- The families of maps on the base change of `e` along `cut` that send each edge with inert image
under `φ` to an inert edge of the fibre. -/
abbrev algSq (cut : deltaOpNerve.{u} ⟶ assNerve.{u}) (e : E ⟶ assNerve.{u})
    (φ : assocSq cut e ⟶ LM) (pLM : LM ⟶ finPointedNerve.{u}) (q : C ⟶ E ⊗ S)
    (pE : E ⟶ finPointedNerve.{u}) : (familyFunctorSpace (pullback.snd cut e) q).Subcomplex :=
  familyAlgebras (pullback.snd cut e) (IsInertVia φ pLM) q pE

/-- The projection of the slice `lmSq m r e x` to `E`. -/
def lmSq.toE (m : deltaOpNerve.{u} ⊗ Δ[1] ⟶ RM) (r : RM ⟶ assNerve.{u}) (e : E ⟶ assNerve.{u})
    (x : {x : (pullback m (pullback.fst r e)) _⦋0⦌ //
      (pullback.fst m (pullback.fst r e)).app _ x = lmSqInitialVertex}) : lmSq m r e x ⟶ E :=
  underSlice.proj x.1 ≫ pullback.snd _ _ ≫ pullback.snd r e

/-- The families of maps on the slice `lmSq m r e x` that send each edge with inert image under `φ`
to an inert edge of the fibre. -/
abbrev rmodSq (m : deltaOpNerve.{u} ⊗ Δ[1] ⟶ RM) (r : RM ⟶ assNerve.{u}) (e : E ⟶ assNerve.{u})
    (x : {x : (pullback m (pullback.fst r e)) _⦋0⦌ //
      (pullback.fst m (pullback.fst r e)).app _ x = lmSqInitialVertex})
    (φ : lmSq m r e x ⟶ LM) (pLM : LM ⟶ finPointedNerve.{u}) (q : C ⟶ E ⊗ S)
    (pE : E ⟶ finPointedNerve.{u}) : (familyFunctorSpace (lmSq.toE m r e x) q).Subcomplex :=
  familyAlgebras (lmSq.toE m r e x) (IsInertVia φ pLM) q pE

/-- The map from `P × E'` to the pullback of `q` along `box` that a section `A` of `q` gives,
restricted along `π` and `box`. -/
def ekAlgebraSection (π : P ⟶ E) (q : C ⟶ Ek) (pEk : Ek ⟶ finPointedNerve.{u})
    (box : E ⊗ E' ⟶ Ek)
    (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) : P ⊗ E' ⟶ pullback q box :=
  pullback.lift ((π ⊗ₘ 𝟙 E') ≫ box ≫ relativeFunctorSpace.toHom A.1) (π ⊗ₘ 𝟙 E') (by
    have hc := congrArg (fun φ => yonedaEquiv.symm A.1 ≫ φ) (pullback.condition
      (f := (ihom Ek).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst Ek Δ[0] ≫ 𝟙 Ek)))))
    simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
    have hA : relativeFunctorSpace.toHom A.1 ≫ q = 𝟙 Ek := by
      rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
        SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
        uncurry_curry, lift_fst_assoc, Category.id_comp]
    simp only [Category.assoc, hA, Category.comp_id])

/-- The pairs of a point of `E'` and a map on `L` over it, which sends the edges in `IL` to inert
edges, such that the restriction of the map along `j` is the one that the section `A` gives. -/
def rmodSqOver (π : P ⟶ E) (πL : L ⟶ E) (IL : L _⦋1⦌ → Prop) (j : P ⟶ L) (q : C ⟶ Ek)
    (pEk : Ek ⟶ finPointedNerve.{u}) (pE : E ⟶ finPointedNerve.{u}) (box : E ⊗ E' ⟶ Ek)
    (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) : SSet.{u} :=
  pullback (lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E'))
    (lift ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫ (pre j).app _)
      ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _))

/-- The map that sends a point of `L` and one of `E'` to the image under `box` of the arrow of `E`
that the homotopy `h` gives. -/
def ekModuleArrow (h : L ⊗ Δ[1] ⟶ E) (box : E ⊗ E' ⟶ Ek) : L ⊗ E' ⟶ (ihom Δ[1]).obj Ek :=
  curry ((α_ Δ[1] L E').inv ≫ ((β_ Δ[1] L).hom ▷ E') ≫ (h ▷ E') ≫ box)

end SSet
