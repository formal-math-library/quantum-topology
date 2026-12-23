import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Admissible
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras

/-!
# The levels of a smooth point over a discrete algebra are discrete

Adding a member to a tuple of a smooth point is a smooth base change, and smooth maps keep
homotopy in positive degrees zero.

## Main results

* `DerivedGeometry.Prestack.isTruncated_of_isStronglyInitial_edge`: initial vertices.
* `DerivedGeometry.Prestack.isTruncated_tuple`: the levels.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial altSlice)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- Initial vertices have equivalent algebras: one is discrete if the other is. -/
theorem isTruncated_of_isStronglyInitial_edge {P : SSet.{u + 1}} (G : P ⟶ Y.points)
    {c d : P _⦋0⦌} (hc : IsStronglyInitial c) (hd : IsStronglyInitial d)
    (h : animatedAlgebras.IsTruncated 0 ((G ≫ Y.proj).app _ c)) :
    animatedAlgebras.IsTruncated 0 ((G ≫ Y.proj).app _ d) := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  exact isTruncated_of_isFlat _ (animatedAlgebras.isSmooth_of_isInvertibleEdge _
    ((hc.isInvertibleEdge hd e).map (G ≫ Y.proj))).1 h

/-- **The levels of a smooth point over a discrete algebra are discrete.** -/
theorem isTruncated_tuple {y₀ : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y₀)
    (h₀ : animatedAlgebras.IsTruncated 0 (Y.proj.app _ y₀)) (S : FintypeCat.{0}) [Nonempty S]
    (c : ((Y.pointPowers y₀).obj (op S)) _⦋0⦌) (hc : IsStronglyInitial c) :
    animatedAlgebras.IsTruncated 0
      (((tuplePower.image _).app (op S) ≫ Y.proj).app _ c) := by
  classical
  have := Y.quasicategory_points
  let f := altSlice.forget (const y₀ : Δ[0] ⟶ Y.points)
  have hf : leftFibrations f := InfinityCat.altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := Y.points) y₀
  induction hn : Nat.card S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain hS | hS := isEmpty_or_nonempty (tuplePower.others s)
    · have : Subsingleton S := ⟨fun a b => by
        have h : ∀ a : S, a = s := fun a => by
          by_contra ha
          exact hS.elim ⟨a, ha⟩
        rw [h a, h b]⟩
      have := tuplePower.isIso_member (f := f) s
      have hm : IsStronglyInitial ((tuplePower.member f s).app _ c) :=
        (InfinityCat.isStronglyInitial_app_iff_of_isIso (tuplePower.member f s) c).2 hc
      rw [← tuplePower.member_comp f s]
      exact isTruncated_of_isStronglyInitial_edge f hid hm
        ((congrArg (animatedAlgebras.IsTruncated 0) (congrArg (Y.proj.app (op ⦋0⦌))
          (SSet.yonedaEquiv_const y₀))).mpr h₀)
    · obtain ⟨d, hd⟩ := Y.exists_isStronglyInitial_tuple hy
        ⟨tuplePower.others s, inferInstance⟩
      have hcard : Nat.card (tuplePower.others s) < n :=
        hn ▸ Finite.card_subtype_lt (p := fun a => a ≠ s) (x := s) (by simp)
      have hdt := ih _ hcard (tuplePower.others s) d hd rfl
      obtain ⟨v, hv, hve⟩ := exists_smooth_baseChange (p := f) (π :=
          (tuplePower.image f).app (op (tuplePower.others s))) hf hid
        ((congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const y₀)).mpr hy)
        (tuplePower.leftFibrations_image hf _) hd
      obtain ⟨e⟩ := hd.nonempty_edge _
      have hvt := isTruncated_of_isFlat ((e.map _).map Y.proj) (hve e).1 hdt
      let i := (tuplePower.isPullback_member f s).flip.isoPullback
      have hw : IsStronglyInitial (i.hom.app _ c) :=
        (InfinityCat.isStronglyInitial_app_iff_of_isIso i.hom c).2 hc
      have h := isTruncated_of_isStronglyInitial_edge
        (Limits.pullback.fst ((tuplePower.image f).app (op (tuplePower.others s))) f ≫
          (tuplePower.image f).app (op (tuplePower.others s))) hv hw hvt
      have e' : i.hom ≫ Limits.pullback.fst _ _ ≫
          (tuplePower.image f).app (op (tuplePower.others s)) =
          (tuplePower.image f).app (op S) := by
        rw [← Category.assoc, IsPullback.isoPullback_hom_fst]
        exact (tuplePower.image f).naturality (tuplePower.othersHom s).op |>.trans
          (Category.comp_id _)
      rw [← e']
      exact h

end DerivedGeometry.Prestack
