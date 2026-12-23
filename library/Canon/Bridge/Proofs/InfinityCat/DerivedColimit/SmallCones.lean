import Canon.Bridge.Proofs.InfinityCat.FilteredCones
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Through

/-!
# Cones on small simplicial subsets of a filtered quasicategory

A simplicial subset with fewer than `κ` non-degenerate simplices of a `κ`-filtered quasicategory
has a cone on the join with a point: a natural family of simplices one dimension higher with one
common last vertex (Lurie, *Higher topos theory*, Proposition 4.2.1.2).

## Main results

* `InfinityCat.exists_cone_of_isCardinalFiltered`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon.RelativeJoin InfinityCat.FilteredHomology InfinityCat.DGNerve

namespace InfinityCat

/-- **Small simplicial subsets of a filtered quasicategory are bases of cones.** -/
theorem exists_cone_of_isCardinalFiltered {κ : Cardinal.{w}} {K : SSet.{u}}
    (hK : IsCardinalFiltered.{w} κ K) (L : K.Subcomplex)
    (hL : Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, (L : SSet.{u}).nonDegenerate n)) <
      Cardinal.lift.{u} κ) :
    ∃ (k : K _⦋0⦌) (cone : ∀ a, L.obj (op ⦋a⦌) → K _⦋a + 1⦌),
      (∀ a x, K.δ (Fin.last (a + 1)) (cone a x) = x.1) ∧
      (∀ a x, K.map (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ (Fin.last (a + 1))).op (cone a x) = k) ∧
      ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (x : L.obj (op ⦋a⦌)),
        cone b ⟨K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op x.1,
            L.map (U := op ⦋a⦌) (V := op ⦋b⦌) (SimplexCategory.mkHom f).op x.2⟩ =
          K.map (X := op ⦋a + 1⦌) (Y := op ⦋b + 1⦌)
            (SimplexCategory.mkHom (extendLast f)).op (cone a x) := by
  have : Quasicategory K := hK.1
  obtain ⟨e⟩ := hK.2 L L.ι hL
  have hempty : ∀ (a : SimplexCategoryᵒᵖ), IsEmpty ((∂Δ[0] : SSet.{u}).obj a) := fun a =>
    ⟨fun z => z.2 fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  let s : (∂Δ[0] : SSet.{u}) ⟶ slimSlice L.ι :=
    { app := fun a => ↾fun z => ((hempty a).false z).elim
      naturality := fun a _ _ => ConcreteCategory.hom_ext _ _ fun z => ((hempty a).false z).elim }
  obtain ⟨x, -, -, -⟩ := slimSlice.exists_lift s (coconeSpaceCylinder (yonedaEquiv.symm e))
    (yonedaEquiv.symm e ≫ Limits.pullback.snd _ _) (ι₀_coconeSpaceCylinder _)
    (ι₁_coconeSpaceCylinder _)
    (SSet.hom_ext fun a => ConcreteCategory.hom_ext _ _ fun z => ((hempty a).false z).elim)
  refine ⟨slimSlice.apex x, fun a z => (slimSlice.family x).app (op ⦋a⦌) z,
    fun a z => ?_, fun a z => ?_, fun {a b} f z => ?_⟩
  · refine Eq.trans ?_ (slimSlice.family_left x (op ⦋a⦌) z)
    exact congrArg (fun f => K.map f.op ((slimSlice.family x).app (op ⦋a⦌) z))
      (leftIncl_zero a).symm
  · refine Eq.trans ?_ (slimSlice.family_right x (op ⦋a⦌) z)
    have h : (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ (Fin.last (a + 1)) : ⦋0⦌ ⟶ ⦋a + 1⦌) =
        rightIncl 0 ⦋a⦌ :=
      Canon.RelativeJoin.hom_ext fun i => Fin.ext (by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl)
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋a + 1⦌ =>
      K.map f.op ((slimSlice.family x).app (op ⦋a⦌) z)) h
  · refine Eq.trans (NatTrans.naturality_apply (slimSlice.family x)
      (SimplexCategory.mkHom f).op z) ?_
    refine congrArg (fun g => K.map g.op ((slimSlice.family x).app (op ⦋a⦌) z))
      (Canon.RelativeJoin.hom_ext fun i => ?_)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := b) (n := 0) i
    · exact (joinFun_left _ i).trans
        (extendLast_castSucc f i).symm
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact (joinFun_right _ _).trans (extendLast_last f).symm

end InfinityCat
