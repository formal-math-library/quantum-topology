/-
Isomorphisms of defects over two fixed nets are natural isomorphisms.
-/
import Canon.Lemmas.ConformalNet.DefectFunctor
import Canon.Lemmas.ConformalNet.HomLinear

/-!
# Isomorphisms of defects as natural isomorphisms

A defect with its two nets is a functor on bicoloured segments. The isomorphisms of two defects over
the same two nets are the natural isomorphisms of these functors by homomorphisms that are the
identity on the white and on the black segments
(`ConformalNet.BicolouredNet.existsUnique_iso_iff`).
-/

open CategoryTheory VonNeumannAlgebra

noncomputable section

namespace ConformalNet.BicolouredNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D E : BicolouredNet A B}

/-- **Isomorphisms of defects over two fixed nets are natural isomorphisms.** Let `τ` be a natural
transformation of the functors `D` and `E` on bicoloured segments that is the identity on the white
and on the black ones. It comes from an isomorphism of defects, and then from just one, if and only
if it is a natural isomorphism and its components are homomorphisms. -/
theorem existsUnique_iso_iff {τ : D.functor ⟶ E.functor}
    (hA : ∀ K, τ.app (.white K) = 𝟙 (⟨A.alg K⟩ : OperatorAlgebra))
    (hB : ∀ K, τ.app (.black K) = 𝟙 (⟨B.alg K⟩ : OperatorAlgebra)) :
    (∃! α : BicolouredNet.Iso D E, ∀ I, (τ.app (.both I)).1 = homLinear (α.hom I)) ↔
      IsIso τ ∧ ∀ I, IsOrientedHom True (τ.app (.both I)).1 := by
  constructor
  · rintro ⟨α, hα, -⟩
    refine ⟨?_, fun I => hα I ▸ isOrientedHom_homLinear _⟩
    have h (X) : IsIso (τ.app X) := by
      match X with
      | .white K => exact hA K ▸ IsIso.id _
      | .black K => exact hB K ▸ IsIso.id _
      | .both I =>
        obtain ⟨σ, h1, h2⟩ := (α.hom I).exists_inverse (α.bijective I)
        refine ⟨⟨homLinear σ, True, isOrientedHom_homLinear σ⟩, Subtype.ext ?_, Subtype.ext ?_⟩
        · refine LinearMap.ext fun x => ?_
          exact (congrArg (homLinear σ) (LinearMap.congr_fun (hα I) x)).trans
            (congrArg (fun f => f x) h1)
        · refine LinearMap.ext fun x => ?_
          exact (LinearMap.congr_fun (hα I) (σ x)).trans (congrArg (fun f => f x) h2)
    exact NatIso.isIso_of_isIso_app τ
  · rintro ⟨hτ, h⟩
    have key {X Y : ColouredSegment} (g : X ⟶ Y) (x) :=
      congrArg (fun ψ => ψ.1 x) (τ.naturality g)
    have hb (I) : Function.Bijective (τ.app (.both I)).1 :=
      Function.bijective_iff_has_inverse.2 ⟨(inv (τ.app (.both I))).1,
        fun x => congrArg (fun ψ => ψ.1 x) (IsIso.hom_inv_id (τ.app (.both I))),
        fun x => congrArg (fun ψ => ψ.1 x) (IsIso.inv_hom_id (τ.app (.both I)))⟩
    refine ⟨⟨fun I => (h I).toNormalStarAlgHom trivial, hb,
      fun {I J} f x => key (ColouredSegment.bothEquiv.symm f) x,
      fun {K I} g x => (key (ColouredSegment.whiteEquiv.symm g) x).trans ?_,
      fun {K I} g x => (key (ColouredSegment.blackEquiv.symm g) x).trans ?_⟩, fun _ => rfl, ?_⟩
    · exact congrArg (E.white g) (congrArg (fun ψ => ψ.1 x) (hA K))
    · exact congrArg (E.black g) (congrArg (fun ψ => ψ.1 x) (hB K))
    · rintro ⟨f, _, _, _, _⟩ hf
      obtain rfl : f = fun I => (h I).toNormalStarAlgHom trivial :=
        funext fun I => NormalStarAlgHom.ext fun x => (LinearMap.congr_fun (hf I) x).symm
      rfl

end ConformalNet.BicolouredNet

end
