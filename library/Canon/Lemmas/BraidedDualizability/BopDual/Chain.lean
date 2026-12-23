/-
Every zigzag frame carries a chain.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Central
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Middle

/-!
# Chains on zigzag frames

For a frame `A ⟶ X ⟶ A` presented on `A × A`, the functor `(i, j) ↦ m (K i ⊗ L j)` through a
product of the braiding reverse with itself is monoidal, crossed over `X`, the identity on the
outer left factor and has the central structure of the regular algebra of `A`.

* `BraidedDualizability.BrDual.exists_zigzagChain`: every zigzag frame carries a chain.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

attribute [local instance] sectLMonoidal sectRMonoidal sectLCompMonoidal sectRCompMonoidal
  regularPairMonoidal

namespace BrDual

variable {k : Type u} [Field k] {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}

/-- A monoidal functor of pairs with a crossed middle isomorphism, the identity on the outer
left factor and the central structure of the regular algebra makes a chain. -/
theorem nonempty_zigzagChain_of_functor (fr : ZigzagFrame A X I J)
    (F : I.carrier × J.carrier ⥤ A.carrier) [F.Monoidal]
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (σ : firstLeg (I.right : X.carrier ⥤ Center I.carrier) F ≅ secondLeg J.left F)
    (hσ : IsCrossed F σ)
    (s : (Prod.sectL A.carrier (𝟙_ A.carrier) ⋙ fr.first) ⋙
      Prod.sectL I.carrier (𝟙_ J.carrier) ⋙ F ≅ 𝟭 A.carrier)
    (c : ((I.left ⋙ Center.forget I.carrier).prod (J.right ⋙ Center.forget J.carrier)) ⋙ F ≅
      regularPair A ⋙ Center.forget A.carrier) (hc : NatTrans.IsMonoidal c.hom)
    (hb : ∀ (p : A.carrier × A.carrier) (i : I.carrier) (j : J.carrier),
      (c.hom.app p ▷ F.obj (i, j)) ≫ (((regularPair A).obj p).2.β (F.obj (i, j))).hom =
      μ F ((I.left.obj p.1).1, (J.right.obj p.2).1) (i, j) ≫
        F.map (Prod.mkHom ((I.left.obj p.1).2.β i).hom ((J.right.obj p.2).2.β j).hom) ≫
          δ F (i, j) ((I.left.obj p.1).1, (J.right.obj p.2).1) ≫
            (F.obj (i, j) ◁ c.hom.app p)) :
    Nonempty (ZigzagChain fr) := by
  have h : Functor.uncurry.obj (Functor.curry.obj F) = F :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y f => by simp [← F.map_comp])
  revert hF
  generalize Functor.curry.obj F = P at h ⊢
  intro hF
  subst h
  exact ⟨{ functor := P, monoidal := inferInstance, isCocontinuousBilinear := hF,
           middleIso := σ, middleIso_isCrossed := hσ, slotIso := s,
           centralIso := c, centralIso_isMonoidal := hc, centralIso_halfBraiding := hb }⟩

/-- Every zigzag frame carries a chain. -/
theorem exists_zigzagChain (fr : ZigzagFrame A X I J) : Nonempty (ZigzagChain fr) := by
  obtain ⟨e⟩ := Chain.nonempty_extensions fr
  obtain ⟨σ, hσ⟩ := e.exists_middleIso
  refine nonempty_zigzagChain_of_functor fr e.compose e.isCocontinuousBilinear_compose σ hσ
    e.slotIso e.centralIso e.centralIso_isMonoidal fun p c d => ?_
  have h := e.crossesSquare_centralIso p.1 p.2 c d
  unfold Chain.CrossesSquare Chain.conjMap at h
  rw [id_tensorHom, tensorHom_id] at h
  exact h.symm.trans ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _)))

end BrDual

end BraidedDualizability
