/-
Vacuum sectors of constant defects.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Dual.CirclePairs
import Canon.Lemmas.ConformalNet.Dual.Constant

/-!
# Vacuum sectors of constant defects

A standard form of an algebra is a vacuum sector of its constant defect: every interval around the
upper point acts from the left, every one around the lower point from the right.

## Main results

* `ConformalNet.BicolouredNet.exists_constant_vacuum`: this sector.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BicolouredNet

/-- A constant defect whose algebra has a standard form has a vacuum sector. -/
theorem exists_constant_vacuum {M : VonNeumannAlgCat.{0}} {G : BicolouredNet Net.trivial
    Net.trivial}
    {θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements} {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}
    (hθ' : ∀ I, IsOrientedHom (I.positive = true) (θ' I)) (h₁ : ∀ I x, θ' I (θ I x) = x)
    (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, G.map f (θ I x) = θ J x)
    (S : StandardForm M.alg) : ∃ H : Sector G G, H.IsVacuum := by
  have hm : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x :=
    fun {I J} f x => by
      refine (congrArg (fun w => θ' J (G.map f w)) (h₂ I x).symm).trans ?_
      exact (congrArg (θ' J) (hmap f _)).trans (h₁ J _)
  have hlow : ∀ {I : BiInterval}, I.IsLower → ¬ I.positive = true := fun {I} h e =>
    Bool.false_ne_true (h.1.symm.trans e)
  let up : ∀ I : BiInterval, I.IsUpper →
      ((G.alg I).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)) := fun I h =>
    compHom S.rep (θ' I) (hθ' I) h.1
  let low : ∀ I : BiInterval, I.IsLower →
      ((G.alg I).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)) := fun I h =>
    { toFun := fun x => (S.right (θ' I x)).unop
      map_one' := by rw [(hθ' I).map_one, map_one, MulOpposite.unop_one]
      map_mul' := fun x y => by
        rw [(hθ' I).map_mul_rev (hlow h), map_mul, MulOpposite.unop_mul]
      map_zero' := by rw [map_zero, map_zero, MulOpposite.unop_zero]
      map_add' := fun x y => by rw [map_add, map_add, MulOpposite.unop_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          (hθ' I).map_one, map_smul, map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
      map_star' := fun x => by rw [(hθ' I).map_star, map_star, MulOpposite.unop_star] }
  let H : Sector G G :=
    { space := S.space
      white := fun _ _ => ScalarBimodule.act S.space
      black := fun _ _ => ScalarBimodule.act S.space
      upper := up
      lower := low
      white_normal := fun _ _ => ScalarBimodule.isNormalMap_act _
      black_normal := fun _ _ => ScalarBimodule.isNormalMap_act _
      upper_normal := fun I h =>
        isNormalMap_comp (φ := fun x => θ' I x) (π := fun z => S.rep z) (hθ' I).normal S.rep_normal
      lower_normal := fun I h =>
        isNormalMap_comp (φ := fun x => θ' I x) (π := fun z => (S.right z).unop) (hθ' I).normal
          S.right_normal
      white_incl := fun _ _ _ _ _ => rfl
      black_incl := fun _ _ _ _ _ => rfl
      upper_incl := fun _ _ _ _ x => congrArg S.rep (hm _ x)
      lower_incl := fun _ _ _ _ x => congrArg (fun w => (S.right w).unop) (hm _ x)
      upper_white := fun _ hI _ x => rep_scalar (up _ hI) (G.white _) (G.white_oriented _).map_one x
      upper_black := fun _ hI _ x => rep_scalar (up _ hI) (G.black _) (G.black_oriented _).map_one x
      lower_white := fun _ hI _ x =>
        rep_scalar (low _ hI) (G.white _) (G.white_oriented _).map_one x
      lower_black := fun _ hI _ x =>
        rep_scalar (low _ hI) (G.black _) (G.black_oriented _).map_one x
      white_white_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      black_black_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      white_black_comm := fun _ _ x _ => (commute_scalarAct x _).eq
      white_upper_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      black_upper_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      white_lower_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      black_lower_comm := fun _ _ _ x _ => (commute_scalarAct x _).eq
      upper_lower_comm := fun _ _ _ _ _ _ => S.toBimodule.left_right_comm _ _ }
  let e := (hθ' BiInterval.standard).toNormalStarAlgHom rfl
  have he : Function.Bijective e.toStarAlgHom :=
    ⟨Function.LeftInverse.injective (g := θ _) (h₂ _),
      Function.RightInverse.surjective (g := θ _) (h₁ _)⟩
  exact ⟨H, S.pullback e he, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun y v =>
    congrArg (fun w => (S.right w).unop v) (hm BiInterval.standard.flip y).symm⟩

end BicolouredNet

end ConformalNet
