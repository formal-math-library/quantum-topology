/-
Linear functions on the morphisms of Wehrli's category of embedded decorated cobordisms.
-/
import Canon.Khovanov.Mutation.Embedded

/-!
# Linear functions on the morphisms of Wehrli's category

The morphisms from `O` to `O'` in `EmbeddedCobEll P` are given by generators and relations: a
function of decorated cobordisms that respects isotopy and the sphere, dot and neck-cutting
relations extends to one linear function of morphisms.

## Main results

* `ComparisonTheorems.WehrliEmbedded.EmbeddedCobEll.existsUnique_linearMap`: the linear function.
-/

open Set CategoryTheory FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded.EmbeddedCobEll

variable {P : Set ℂ} {O O' : EmbeddedCobEll P} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Linear functions of morphisms that agree on decorated cobordisms are equal. -/
theorem linearMap_ext {f g : (O ⟶ O') →ₗ[ZMod 2] V} (h : ∀ X, f (homMk X) = g (homMk X)) :
    f = g := by
  ext x
  induction mem_span_homMk x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    exact h X
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- **The morphisms are given by generators and relations.**  A function of decorated cobordisms
that respects isotopy and the three relations extends uniquely to a linear function of morphisms. -/
theorem existsUnique_linearMap (v : DecoratedCobordism P O.curve O'.curve → V)
    (isotopy : ∀ X Y, X.Isotopic Y → v X = v Y)
    (hS : ∀ e X, IsBall e → X.LooksLike e sphere ∅ → v X = 0)
    (hD : ∀ e X Y p, IsBall e → X.LooksLike e sphere {p} → Y.LooksLike e ∅ ∅ → X.AgreeOff Y e →
      v X = v Y)
    (hN : ∀ e X Y Z p q, IsBall e → 0 < p.2 → q.2 < 0 → X.LooksLike e neck ∅ →
      Y.LooksLike e caps {p} → Z.LooksLike e caps {q} → X.AgreeOff Y e → X.AgreeOff Z e →
      v X = v Y + v Z) :
    ∃! f : (O ⟶ O') →ₗ[ZMod 2] V, ∀ X, f (homMk X) = v X := by
  -- the function on formal combinations
  let L : (O.as ⟶ O'.as) →ₗ[ZMod 2] V :=
    Finsupp.linearCombination (ZMod 2) (Quotient.lift v isotopy : IsotopyClass O.as O'.as → V)
  have hL : ∀ X : DecoratedCobordism P O.curve O'.curve, L (freeMk X) = v X := fun X =>
    (Finsupp.linearCombination_single (ZMod 2) (1 : ZMod 2) _).trans (one_smul _ _)
  have hker : ∀ x ∈ Submodule.span (ZMod 2) (localGen O.as O'.as), L x = 0 := by
    intro x hx
    refine (Submodule.span_le (p := LinearMap.ker L)).2 ?_ hx
    rintro x ⟨e, he, ⟨X, h, rfl⟩ | ⟨X, Y, p, h, h', ho, rfl⟩ |
      ⟨X, Y, Z, p, q, hp, hq, h, h₁, h₂, ho₁, ho₂, rfl⟩⟩ <;> rw [SetLike.mem_coe, LinearMap.mem_ker]
    · exact (hL X).trans (hS e X he h)
    · exact (L.map_sub _ _).trans
        (sub_eq_zero.2 ((hL X).trans ((hD e X Y p he h h' ho).trans (hL Y).symm)))
    · exact (L.map_sub _ _).trans (sub_eq_zero.2 ((hL X).trans
        ((hN e X Y Z p q he hp hq h h₁ h₂ ho₁ ho₂).trans
          ((L.map_add _ _).trans (congrArg₂ (· + ·) (hL Y) (hL Z))).symm)))
  -- it passes to the quotient
  let F := CategoryTheory.Quotient.functor (localRel P)
  have hF : ∀ x y : O.as ⟶ O'.as, F.map x = F.map y → L x = L y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]
    exact hker _ ((CategoryTheory.Quotient.functor_map_eq_iff (localRel P) x y).1 h)
  have hs : ∀ f : O ⟶ O', ∃ x : O.as ⟶ O'.as, F.map x = f := F.map_surjective
  choose s hs using hs
  refine ⟨⟨⟨fun f => L (s f), fun f g => ?_⟩, fun c f => ?_⟩, fun X => ?_, fun g hg => linearMap_ext
    fun X => (hg X).trans ?_⟩
  · rw [← map_add]
    refine hF _ _ ?_
    rw [hs, F.map_add, hs, hs]
    rfl
  · rw [RingHom.id_apply, ← map_smul]
    refine hF _ _ ?_
    rw [hs]
    exact congrArg (c • ·) (hs f).symm
  · exact (hF _ _ (hs (homMk X))).trans (hL X)
  · exact ((hF _ _ (hs (homMk X))).trans (hL X)).symm

end ComparisonTheorems.WehrliEmbedded.EmbeddedCobEll
