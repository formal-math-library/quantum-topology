import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionDual

/-!
# Left adjoints and dual words

If a functor commutes with two adjoint pairs compatibly with their units and has a left adjoint,
the mate of the comparison for the left members of the pairs is invertible.  For a dual pair of
words this says that the left adjoint of a functor over `𝒜` commutes with the action of the word
that acts as a left adjoint.

## Main results

* `CategoryTheory.Adjunction.isIso_homEquiv_symm_of_adjunctions`: the mate is invertible.
* `CategoryTheory.SegalAction.DualPair.isIso_leftMate`: the comparison for a dual pair is
  invertible.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Adjunction

variable {M : Type u₁} [Category.{v₁} M] {N : Type u₂} [Category.{v₂} N]
  {P Q : M ⥤ M} {P' Q' : N ⥤ N} {F : M ⥤ N} {L : N ⥤ M}

/-- If `F` commutes with two adjoint pairs compatibly with their units, then the mate of the
comparison for the left adjoints along `L ⊣ F` is invertible. -/
theorem isIso_homEquiv_symm_of_adjunctions (adjM : P ⊣ Q) (adjN : P' ⊣ Q') (adj : L ⊣ F)
    (cP : P ⋙ F ≅ F ⋙ P') (cQ : Q ⋙ F ≅ F ⋙ Q')
    (h : ∀ m, F.map (adjM.unit.app m) ≫ cQ.hom.app (P.obj m) ≫ Q'.map (cP.hom.app m) =
      adjN.unit.app (F.obj m)) (n : N) :
    IsIso ((adj.homEquiv (P'.obj n) (P.obj (L.obj n))).symm
      (P'.map (adj.unit.app n) ≫ cP.inv.app (L.obj n))) := by
  have hcounit : ∀ z, cP.inv.app (Q.obj z) ≫ F.map (adjM.counit.app z) =
      P'.map (cQ.hom.app z) ≫ adjN.counit.app (F.obj z) := by
    intro z
    refine (adjN.homEquiv _ _).injective ?_
    rw [adjN.homEquiv_unit, adjN.homEquiv_naturality_left, adjN.homEquiv_unit]
    refine Eq.trans ?_ ((congrArg (cQ.hom.app z ≫ ·)
      (adjN.right_triangle_components (F.obj z))).trans (Category.comp_id _)).symm
    erw [← h (Q.obj z)]
    have e := cQ.hom.naturality (adjM.counit.app z)
    have e' := congrArg F.map (adjM.right_triangle_components z)
    dsimp at e e'
    simp only [Q'.map_comp, Category.assoc]
    erw [← Q'.map_comp_assoc, cP.hom_inv_id_app, Q'.map_id, Category.id_comp, ← e,
      ← F.map_comp_assoc, e', F.map_id, Category.id_comp]
  suffices key : ∀ z (g : L.obj n ⟶ Q.obj z),
      (adj.homEquiv (P'.obj n) (P.obj (L.obj n))).symm
            (P'.map (adj.unit.app n) ≫ cP.inv.app (L.obj n)) ≫
          (adjM.homEquiv (L.obj n) z).symm g =
        (adj.homEquiv (P'.obj n) z).symm ((adjN.homEquiv n (F.obj z)).symm
          (adj.homEquiv n (Q.obj z) g ≫ cQ.hom.app z)) by
    let δ := (adj.homEquiv (P'.obj n) (P.obj (L.obj n))).symm
      (P'.map (adj.unit.app n) ≫ cP.inv.app (L.obj n))
    have hbij : ∀ z, Function.Bijective fun f : P.obj (L.obj n) ⟶ z => δ ≫ f := by
      intro z
      have e : (fun f : P.obj (L.obj n) ⟶ z => δ ≫ f) =
          fun f => (adj.homEquiv (P'.obj n) z).symm ((adjN.homEquiv n (F.obj z)).symm
            ((cQ.app z).homToEquiv (adj.homEquiv n (Q.obj z)
              (adjM.homEquiv (L.obj n) z f)))) := by
        funext f
        conv_lhs => rw [← (adjM.homEquiv (L.obj n) z).symm_apply_apply f]
        exact key z _
      rw [e]
      exact ((adjM.homEquiv (L.obj n) z).trans ((adj.homEquiv n (Q.obj z)).trans
        ((cQ.app z).homToEquiv.trans ((adjN.homEquiv n (F.obj z)).symm.trans
          (adj.homEquiv (P'.obj n) z).symm)))).bijective
    obtain ⟨i, hi⟩ := (hbij (L.obj (P'.obj n))).2 (𝟙 _)
    exact ⟨i, hi, (hbij _).1 ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ δ) hi).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))⟩
  intro z g
  refine (adj.homEquiv (P'.obj n) z).injective ?_
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    adjM.homEquiv_counit, adjN.homEquiv_counit, adj.homEquiv_unit]
  have e := cP.inv.naturality g
  dsimp at e
  simp only [F.map_comp, P'.map_comp, Category.assoc, ← reassoc_of% e]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (hcounit z))

end Adjunction

namespace SegalAction.DualPair

open CategoryTheory.Functor Category

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {A B : Word q o T} (D : DualPair q o T A B)
  (hr : IsTensored q r o T) (hr' : IsTensored q r' o T) (F : LinearHom q r r')

/-- The left adjoint of a functor over `𝒜` commutes with the action of a word that acts as a
left adjoint of another. -/
theorem isIso_leftMate {L : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o} (adj : L ⊣ F.fibreFunctor)
    (adjM : act hr B ⊣ act hr A) (hM : adjM.unit = D.unit hr)
    (adjN : act hr' B ⊣ act hr' A) (hN : adjN.unit = D.unit hr') (n : (r' ⋙ q).Fiber o) :
    IsIso ((adj.homEquiv ((act hr' B).obj n) ((act hr B).obj (L.obj n))).symm
      ((act hr' B).map (adj.unit.app n) ≫ (F.compIso hr hr' B).inv.app (L.obj n))) :=
  Adjunction.isIso_homEquiv_symm_of_adjunctions adjM adjN adj (F.compIso hr hr' B)
    (F.compIso hr hr' A) (fun m => by rw [hM, hN]; exact D.map_unitApp hr hr' F m) n

end SegalAction.DualPair

end CategoryTheory
