/-
Vertical composites of centered bimodules of families of vector spaces.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.Centered
import Canon.Lemmas.BraidedDualizability.FamilyDual.PullbackComposite
import Canon.PrTensor.CenteredComposite

/-!
# Vertical composites of centered bimodules of families

* `FamilyDual.famCenteredComposite`: the composite of two centered bimodules of families along
  index maps, over the algebra in the middle, consists of the families indexed by their fibre
  product.
* `FamilyDual.famCentered_id`: along identity maps they are the regular ones.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor
open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {S T K K' K'' I J P : Type u}

attribute [local instance] famPreadditive famLinear

/-- Along identity maps the centered bimodule of families is the regular one. -/
theorem famCentered_id (f : K → S) (g : K → T) :
    famCentered (k := k) f g f g id id (fun _ => rfl) (fun _ => rfl) =
      CenteredBimod.regular (famAlg f g) := by
  have h : (famCentered (k := k) f g f g id id (fun _ => rfl) (fun _ => rfl)).centering =
      (CenteredBimod.regular (famAlg f g)).centering := funext fun p => funext fun m =>
    Iso.ext (funext fun j => centeringAt_rfl p.1 p.2 (f j) (g j) (m j))
  unfold famCentered CenteredBimod.regular at *
  congr 1

/-- The composite of the centered bimodules along `(a, b)` and `(q, c)` for injective `q` is the
centered bimodule of families indexed by the fibre product. -/
noncomputable def famCenteredComposite {f : K → S} {g : K → T} {f' : K' → S} {g' : K' → T}
    {f'' : K'' → S} {g'' : K'' → T} {a : I → K} {b : I → K'} {q : J → K'} {c : J → K''}
    (hf : ∀ i, f (a i) = f' (b i)) (hg : ∀ i, g (a i) = g' (b i))
    (hf' : ∀ j, f' (q j) = f'' (c j)) (hg' : ∀ j, g' (q j) = g'' (c j))
    {α : P → I} {β : P → J} (hsq : ∀ p, b (α p) = q (β p)) (hα : Function.Injective α)
    (hq : Function.Injective q) (hcart : ∀ i j, b i = q j → ∃ p, α p = i) :
    CenteredBimod.Composite (famCentered (k := k) f g f' g' a b hf hg)
      (famCentered f' g' f'' g'' q c hf' hg')
      (famCentered f g f'' g'' (a ∘ α) (c ∘ β)
        (fun p => (hf (α p)).trans ((congrArg f' (hsq p)).trans (hf' (β p))))
        (fun p => (hg (α p)).trans ((congrArg g' (hsq p)).trans (hg' (β p))))) :=
  CenteredBimod.Composite.ofCenteringEq (famComposite a c hsq hα hq hcart)
    fun r x y => funext fun p => by
      change (centeringAt r.1 r.2
            ((hf (α p)).trans ((congrArg f' (hsq p)).trans (hf' (β p))))
            ((hg (α p)).trans ((congrArg g' (hsq p)).trans (hg' (β p))))
            (x (α p) ⊗ y (β p))).hom =
        (α_ (r.1 (f (a (α p))) ⊗ r.2 (g (a (α p)))) (x (α p)) (y (β p))).inv ≫
          (centeringAt r.1 r.2 (hf (α p)) (hg (α p)) (x (α p))).hom ▷ y (β p) ≫
            (balancingAt (x (α p)) (fun i => r.1 (f' i) ⊗ r.2 (g' i)) (hsq p) (y (β p))).hom ≫
              x (α p) ◁ (centeringAt r.1 r.2 (hf' (β p)) (hg' (β p)) (y (β p))).hom ≫
                (α_ (x (α p)) (y (β p)) (r.1 (f'' (c (β p))) ⊗ r.2 (g'' (c (β p))))).inv
      generalize hsq p = e, hf (α p) = e₁, hg (α p) = e₂, hf' (β p) = e₃, hg' (β p) = e₄
      generalize b (α p) = t at e e₁ e₂
      subst e
      generalize f (a (α p)) = s, g (a (α p)) = s', f'' (c (β p)) = v, g'' (c (β p)) = v'
        at e₁ e₂ e₃ e₄
      subst e₁ e₂ e₃ e₄
      simp only [centeringAt_rfl, balancingAt, eqToIso_refl, whiskerRightIso_refl,
        whiskerLeftIso_refl, Iso.trans_refl]
      exact BraidedCategory.braiding_tensor_right_hom _ _ _

end BraidedDualizability.FamilyDual
