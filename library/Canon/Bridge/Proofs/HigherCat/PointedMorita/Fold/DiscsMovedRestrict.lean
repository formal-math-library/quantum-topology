import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldReverse
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsMove
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRestrict
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRows

/-!
# An algebra over negated discs read over reversed simplices

Negating the coordinates of the discs and reversing all simplices carries grids to grids. So when
an algebra over little discs restricts to an iterated algebra, the negated algebra, read through
grids over the reversed multi-simplices and renumbered, is equivalent to that iterated algebra.

## Main definitions

* `Canon.SegalGamma.revEdgesIso`

## Main results

* `Canon.RectilinearFamily.isGrid_moveCentre_neg_relabel`
* `Canon.DiscAlgebra.isEquivalentTo_moved_reversed`
* `Canon.DiscAlgebra.exists_isEquivalentTo_reversed`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace SegalGamma

/-- Reversing all edges, as an isomorphism of the finite pointed sets of the tuples of edges. -/
noncomputable def revEdgesIso (n : ℕ) :
    (MultiSimplex.revAll n).op ⋙ ofSimplices n ≅ ofSimplices n :=
  NatIso.ofComponents (fun v ↦
    { hom := (revEdges n).app v
      inv := ⟨fun β ↦ some ((revTuple v.unop).symm β)⟩
      hom_inv_id := Hom.ext (funext fun β ↦ congrArg some ((revTuple v.unop).symm_apply_apply β))
      inv_hom_id := Hom.ext (funext fun β ↦ congrArg some ((revTuple v.unop).apply_symm_apply β)) })
    fun f ↦ (revEdges n).naturality f

end SegalGamma

namespace RectilinearFamily

variable {n : ℕ} {a b : (MultiSimplex n)ᵒᵖ} {f : a ⟶ b}
  {φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj a)
    ((SegalGamma.ofSimplices n).obj b) 0}

/-- A grid, renumbered by reversing all edges and with its centres negated, is a grid. -/
theorem isGrid_moveCentre_neg_relabel (h : φ.IsGrid f) :
    ((φ.relabel ((SegalGamma.revEdgesIso n).app a) ((SegalGamma.revEdgesIso n).app b).symm)
      ).moveCentre (LinearIsometryEquiv.neg ℝ) |>.IsGrid ((MultiSimplex.revAll n).op.map f) := by
  let ψ := φ.relabel ((SegalGamma.revEdgesIso n).app a) ((SegalGamma.revEdgesIso n).app b).symm
  have hmap : ψ.map = (SegalGamma.ofSimplices n).map ((MultiSimplex.revAll n).op.map f) := by
    show ((SegalGamma.revEdgesIso n).app a).hom ≫ φ.map ≫ _ = _
    rw [h.map_eq]
    exact (NatIso.naturality_2 (SegalGamma.revEdgesIso n) f)
  have hval : ∀ β s, ψ.centre β s = φ.centre (SegalGamma.revTuple a.unop β) s ∧
      ψ.radius β s = φ.radius (SegalGamma.revTuple a.unop β) s := fun β s ↦
    relabel_apply _ _ φ β _ rfl s
  have hsym : ∀ {v : MultiSimplex n} (β : Fin (∏ i, ((MultiSimplex.revAll n).obj v i).len)) i,
      (finPiFinEquiv.symm (SegalGamma.revTuple v β) i : ℕ) =
        (v i).len - ((finPiFinEquiv.symm β i : ℕ) + 1) := fun β i ↦ by
    rw [SegalGamma.symm_revTuple, Fin.val_rev]
    rfl
  have hdef : ∀ β, ψ.map.toFun β ≠ none →
      φ.map.toFun (SegalGamma.revTuple a.unop β) ≠ none := fun β hβ e ↦ hβ (by
    show (φ.map.toFun (SegalGamma.revTuple a.unop β)).bind _ = none
    erw [e]
    rfl)
  have htarget : ∀ β γ, ψ.map.toFun β = some γ →
      φ.map.toFun (SegalGamma.revTuple a.unop β) =
        some (SegalGamma.revTuple b.unop γ) := fun β γ hβ ↦ by
    obtain ⟨δ, hδ⟩ := Option.ne_none_iff_exists'.1 (hdef β (by simp [hβ]))
    have e : ψ.map.toFun β = some ((SegalGamma.revTuple b.unop).symm δ) := by
      show (φ.map.toFun (SegalGamma.revTuple a.unop β)).bind _ = _
      erw [hδ]
      rfl
    exact hδ.trans (congrArg some (((SegalGamma.revTuple b.unop).apply_symm_apply δ).symm.trans
      (congrArg (SegalGamma.revTuple b.unop) (Option.some.inj (hβ.symm.trans e)).symm)))
  refine ⟨hmap, fun β β' s hβ hβ' ↦ ?_, fun β β' i s hβ hβ' e ↦ ?_,
    fun β β' γ γ' i s hβ hβ' e hlt ↦ ?_⟩
  · show ψ.radius β s = ψ.radius β' s
    rw [(hval β s).2, (hval β' s).2]
    exact h.radius_eq _ _ s (hdef β hβ) (hdef β' hβ')
  · show (-ψ.centre β s) i = (-ψ.centre β' s) i
    rw [(hval β s).1, (hval β' s).1, PiLp.neg_apply, PiLp.neg_apply]
    refine congrArg Neg.neg (h.centre_eq _ _ i s (hdef β hβ) (hdef β' hβ') (Fin.ext ?_))
    exact (hsym β i).trans ((congrArg (fun x : Fin _ ↦ (a.unop i).len - ((x : ℕ) + 1)) e).trans
      (hsym β' i).symm)
  · show (-ψ.centre β s) i + 2 * ψ.radius β s ≤ (-ψ.centre β' s) i
    rw [(hval β s).1, (hval β' s).1, (hval β s).2, PiLp.neg_apply, PiLp.neg_apply]
    have hc := h.spaced _ _ _ _ i s (htarget β' γ' hβ') (htarget β γ hβ)
      (Fin.ext ((hsym γ' i).trans
        ((congrArg (fun x : Fin _ ↦ (b.unop i).len - ((x : ℕ) + 1)) e.symm).trans
          (hsym γ i).symm)))
      (Fin.lt_def.2 (by
        have h₁ : (finPiFinEquiv.symm β i : ℕ) < finPiFinEquiv.symm β' i := hlt
        have h₂ : (finPiFinEquiv.symm β' i : ℕ) < (a.unop i).len := (finPiFinEquiv.symm β' i).isLt
        refine lt_of_eq_of_lt (hsym β' i) (lt_of_lt_of_eq ?_ (hsym β i).symm)
        exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h₁ 1) h₂)
          (Nat.add_lt_add_right h₁ 1)))
    rw [h.radius_eq _ _ s (hdef β' (ne_of_eq_of_ne hβ' (Option.some_ne_none γ')))
      (hdef β (ne_of_eq_of_ne hβ (Option.some_ne_none γ)))] at hc
    linarith

end RectilinearFamily

namespace LittleDiscs

theorem moveMap_neg_moveMap_neg (n : ℕ) {m : SimplexCategoryᵒᵖ} (σ : (nerve n).obj m) :
    (moveMap (LinearIsometryEquiv.neg ℝ)).app m
      ((moveMap (LinearIsometryEquiv.neg ℝ)).app m σ) = σ := by
  show (σ.comp SSet.{0} (moveFunctor _)).comp SSet.{0} (moveFunctor _) = σ
  obtain ⟨obj, map, _, _⟩ := σ
  simp only [EnrichedFunctor.comp, EnrichedFunctor.mk.injEq]
  refine ⟨rfl, heq_of_eq (funext fun x ↦ funext fun y ↦ ?_)⟩
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  show RectilinearFamily.moveCentre _ (RectilinearFamily.moveCentre _ ((map x y).app l p)) = _
  exact (RectilinearFamily.moveCentre_moveCentre _ _ _).trans (RectilinearFamily.ext rfl
    (funext fun _ ↦ ContinuousMap.ext fun _ ↦ neg_neg _) rfl)

end LittleDiscs

namespace DiscAlgebra

open LittleDiscs

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
  {A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}

/-- **An algebra over negated discs, read through grids over reversed multi-simplices and
renumbered, is the iterated algebra to which the algebra restricts.** -/
theorem isEquivalentTo_moved_reversed
    (s : CategoryTheory.nerve (MultiSimplex n)ᵒᵖ ⟶ ((DiscRule.grid n).part : SSet.{0}))
    (hs : s ≫ (DiscRule.grid n).partBase = nerveMap (MultiSimplex.revAll n).op)
    (a : NerveSection (nerveMap ((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n)) S.diagram)
    (ha : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ).obj m),
      a.app x ≍ (D.moved (LinearIsometryEquiv.neg ℝ)).toSection.app
        ((s ≫ (DiscRule.grid n).partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    (NerveSection.pushAlong (K := 𝟭 SegalGamma)
      (G := (MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n) a
      (SegalGamma.revEdgesIso n).hom).IsEquivalentTo fun {m} x ↦
        (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) x) := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometryEquiv.neg ℝ
  let M := (DiscRule.grid n).move L
  let R := M.comap (MultiSimplex.revAll n).op
    (Iso.refl ((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n))
  have hrefl : ∀ {x y : (MultiSimplex n)ᵒᵖ} (φ : RectilinearFamily n
      (((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n).obj x)
      (((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n).obj y) 0),
      φ.relabel (((Iso.refl ((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n)).app x).symm)
        ((Iso.refl ((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n)).app y) = φ :=
    fun φ ↦ RectilinearFamily.relabel_refl φ
  let j := M.partMap R (MultiSimplex.revAll n).op (fun _ ↦ rfl) fun f φ ψ e h ↦ by
    obtain rfl := eq_of_heq e
    exact hrefl φ ▸ h
  obtain ⟨t, ht⟩ := R.exists_lift (𝟙 (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ))
  obtain ⟨a₁, ha₁⟩ := D.exists_ruleSection _ t ht
  obtain ⟨s₀, hs₀⟩ := (DiscRule.grid n).exists_lift
    (𝟙 (CategoryTheory.nerve (MultiSimplex n)ᵒᵖ))
  obtain ⟨a₀, ha₀⟩ := D.exists_ruleSection _ s₀ hs₀
  have ht' : (t ≫ j ≫ (DiscRule.grid n).partMove L) ≫ (DiscRule.grid n).partBase =
      nerveMap (MultiSimplex.revAll n).op :=
    (congrArg (· ≫ nerveMap (MultiSimplex.revAll n).op) ht).trans (Category.id_comp _)
  have h₁ : a.IsEquivalentTo a₁.app :=
    (D.moved L).isEquivalentTo_of_lifts (R := DiscRule.grid n)
      (b := nerveMap (MultiSimplex.revAll n).op) s (t ≫ j ≫ (DiscRule.grid n).partMove L) hs ht'
      a a₁ ha fun {m} x ↦ ((D.moved_app L _).trans
        ((NerveSection.app_congr_heq D.toSection (moveMap_neg_moveMap_neg n _)).trans
          (ha₁ x).symm)).symm
  have h₂ := D.isEquivalentTo_pushAlong_of_lifts (R := R) (SegalGamma.revEdgesIso n) t ht
    (DiscRule.grid n) (fun f φ h ↦ (congrArg (M.Allowed _) (hrefl _)).mpr
      (RectilinearFamily.isGrid_moveCentre_neg_relabel (h : φ.IsGrid f)))
    s₀ hs₀ a₁ a₀ ha₁ ha₀
  refine NerveSection.IsEquivalentTo.trans S.isQuasicategory
    (t := NerveSection.pushAlong (K := 𝟭 SegalGamma)
      (G := (MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n) a₁
      (SegalGamma.revEdgesIso n).hom) (h₁.pushAlong (K := 𝟭 SegalGamma)
        (G₀ := (MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n) _) ?_
  exact NerveSection.IsEquivalentTo.trans S.isQuasicategory (t := a₀) h₂
    (D.isEquivalentTo_of_restrictsTo_grid s₀ hs₀ a₀ ha₀ hA)

/-- **The iterated algebras to which an algebra and its negation restrict are reversals of each
other**: the one read over reversed multi-simplices and renumbered is equivalent to the other. -/
theorem exists_isEquivalentTo_reversed {A' : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))}
    (hA : D.RestrictsTo A) (hA' : (D.moved (LinearIsometryEquiv.neg ℝ)).RestrictsTo A') :
    ∃ a : NerveSection (nerveMap ((MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n)) S.diagram,
      (a.IsEquivalentTo fun {m} x ↦ (S.diagram.map (SegalGamma.oneSmash _)).app m
        (A'.1.app (m := m) ((nerveMap (MultiSimplex.revAll n).op).app m x))) ∧
      (NerveSection.pushAlong (K := 𝟭 SegalGamma)
        (G := (MultiSimplex.revAll n).op ⋙ SegalGamma.ofSimplices n) a
        (SegalGamma.revEdgesIso n).hom).IsEquivalentTo fun {m} x ↦
          (S.diagram.map (SegalGamma.oneSmash _)).app m (A.1.app (m := m) x) := by
  obtain ⟨s, hs⟩ := (DiscRule.grid n).exists_lift (nerveMap (MultiSimplex.revAll n).op)
  obtain ⟨a, ha⟩ := (D.moved (LinearIsometryEquiv.neg ℝ)).exists_ruleSection
    (nerveMap (MultiSimplex.revAll n).op) s hs
  exact ⟨a, (D.moved (LinearIsometryEquiv.neg ℝ)).isEquivalentTo_of_restrictsTo_grid s hs a ha hA',
    D.isEquivalentTo_moved_reversed s hs a ha hA⟩

end DiscAlgebra

end Canon
