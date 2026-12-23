import Canon.CategoryTheory.Presentable.DGCategory.Compact.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.CategoryTheory.Presentable.DGCategory.Sanity

/-!
# Tests for the exact linear functors of DG categories

A pair `(F, η)` is a vertex of `SSet.DGCatCont.funct` exactly if `F` is exact and `η` is invertible
and respects associativity and units over the compact objects. The identity functor is one. A
continuous linear functor becomes one when its linearity is restricted to the compact objects. Two
comparisons that make the same functor linear agree at the unit, so the identity functor with a
comparison such as `-1` is not linear.
-/

namespace AdditionalLemmas.DGConventionsSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet functorComparisons DGCategorySanity

universe w u

variable {V : SSet.{u}} {μ : MonoidalData V} {D C : DGCatCont.{w, u} V μ}

variable (D C) in
/-- The comparisons of `F (v d)` with `v (F d)` for compact `v`. -/
abbrev CompactComparison (F : D.carrier ⟶ C.carrier) : Type u :=
  Homotopy (((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act) ≫ F)
    ((compactObjects.{w} V : SSet.{u}) ◁ F ≫ (compactObjects.{w} V).ι ▷ C.carrier ≫ C.action.act)

/-- A pair of a functor and a comparison lies in `funct` iff the functor is exact and the comparison
is invertible and respects associativity and units. -/
theorem mk_mem_funct_iff {F : D.carrier ⟶ C.carrier} (H : CompactComparison D C F) :
    mk F H ∈ (DGCatCont.funct D C).obj (op ⦋0⦌) ↔ IsExact F ∧
      Nonempty (comparison (mk F H)).InvStruct ∧
        IsLinearOn (compactObjects.{w} V) D.action C.action H := by
  have key (G : D.carrier ⟶ C.carrier) (hG : G = F) :
      (∃ η : CompactComparison D C G, SSet.yonedaEquiv (curry η.h) = SSet.yonedaEquiv (curry H.h) ∧
        IsLinearOn (compactObjects.{w} V) D.action C.action η) ↔
        IsLinearOn (compactObjects.{w} V) D.action C.action H := by
    subst hG
    refine ⟨fun ⟨η, h, hη⟩ => ?_, fun h => ⟨H, rfl, h⟩⟩
    have : η = H := by
      have := curry_injective (SSet.yonedaEquiv.injective h)
      cases η
      cases H
      congr
    exact this ▸ hη
  refine mem_fullSubcomplex.trans (and_congr (iff_of_eq (congrArg IsExact (functor_mk F H)))
    (and_congr_right' ?_))
  rw [edge_comparison_mk]
  exact key _ (functor_mk F H)

section Identity

/-- The identity functor with the constant comparison is an exact linear functor. -/
theorem mk_id_mem_funct (D : DGCatCont.{w, u} V μ) :
    mk (𝟙 D.carrier) (constComparison ((compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act)) ∈
      (DGCatCont.funct D D).obj (op ⦋0⦌) := by
  let a := (compactObjects.{w} V).ι ▷ D.carrier ≫ D.action.act
  have e (p) : (constComparison a).component p = Edge.id (a.app _ p) :=
    Edge.ext (edge_component_of_const _ rfl p)
  have h₁ (p) : edgeClass ((constComparison a).component p) = 𝟙 _ :=
    (congrArg edgeClass (e p)).trans (Truncated.HomotopyCategory.homMk_id _)
  have h₂ (x : V _⦋0⦌) (p) : mapClass D.action.act (.id x) ((constComparison a).component p) = 𝟙 _ :=
    (congrArg (mapClass D.action.act (.id x)) (e p)).trans
      ((congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.map_id _ _)).trans
        (Truncated.HomotopyCategory.homMk_id _))
  refine (mk_mem_funct_iff _).2 ⟨CompactSanity.isExact_id _, ⟨(Edge.InvStruct.invStructId
    (SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ a)))).ofEq (Eq.trans ?_
      (edge_comparison_mk _ _).symm)⟩, fun x y hx hy hxy m => ?_, fun m h => ?_⟩
  · change ((ihom ((compactObjects.{w} V : SSet.{u}) ⊗ D.carrier)).obj D.carrier).σ 0 _ =
      SSet.yonedaEquiv (curry (fst _ _ ≫ a))
    rw [← stdSimplex.yonedaEquiv_σ_comp, ← curry_natural_left, whiskerLeft_fst_assoc]
  · exact (congrArg (_ ≫ ·) ((congrArg₂ (· ≫ ·) (h₁ (⟨x, hx⟩, D.action.act.app _ (y, m)))
      (h₂ x (⟨y, hy⟩, m))).trans (Category.id_comp _))).trans ((Category.comp_id _).trans
        ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (h₁ (⟨_, hxy⟩, m)).symm)))
  · exact (congrArg (· ≫ _) (h₁ _)).trans (Category.id_comp _)

end Identity

section Restrict

/-- The restriction to the compact objects of a comparison over all of `V`. -/
noncomputable def restrict {F : D.carrier ⟶ C.carrier}
    (H : Homotopy (D.action.act ≫ F) (V ◁ F ≫ C.action.act)) : CompactComparison D C F where
  h := ((compactObjects.{w} V).ι ▷ D.carrier) ▷ Δ[1] ≫ H.h
  h₀ := (congrArg ((compactObjects.{w} V).ι ▷ D.carrier ≫ ·) H.h₀).trans (Category.assoc _ _ _).symm
  h₁ := (congrArg ((compactObjects.{w} V).ι ▷ D.carrier ≫ ·) H.h₁).trans
    (whisker_exchange_assoc _ _ _).symm
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- A continuous linear functor is an exact linear functor, with its linearity restricted to the
compact objects. -/
theorem mk_restrict_mem_funct {F : D.carrier ⟶ C.carrier}
    {H : Homotopy (D.action.act ≫ F) (V ◁ F ≫ C.action.act)}
    (h : ∃ x ∈ (DGCatCont.functCont D C).obj (op ⦋0⦌), x.1 = mk F H) :
    mk F (restrict H) ∈ (DGCatCont.funct D C).obj (op ⦋0⦌) := by
  obtain ⟨hF, ⟨I⟩, hH⟩ := (exists_mem_linearFunctors_iff _ _ _ _).1 h
  refine (mk_mem_funct_iff _).2 ⟨hF.1, ⟨(I.map
    ((pre ((compactObjects.{w} V).ι ▷ D.carrier)).app C.carrier)).ofEq ?_⟩, ?_, ?_⟩
  · exact (congrArg (((pre ((compactObjects.{w} V).ι ▷ D.carrier)).app C.carrier).app (op ⦋1⦌))
      (edge_comparison_mk F H)).trans ((congrArg SSet.yonedaEquiv (curry_pre_app _ _)).trans
        (edge_comparison_mk F (restrict H)).symm)
  · exact fun x y _ _ _ m => hH.associativity x y m
  · exact fun m _ => hH.unit m

end Restrict

/-- Two comparisons that make the same functor linear agree at the unit. So the identity functor
with the comparison `-1` is not linear. -/
theorem edgeClass_component_unit_eq {F : D.carrier ⟶ C.carrier} {H H' : CompactComparison D C F}
    (hH : mk F H ∈ (DGCatCont.funct D C).obj (op ⦋0⦌))
    (hH' : mk F H' ∈ (DGCatCont.funct D C).obj (op ⦋0⦌)) (m : D.carrier _⦋0⦌)
    (h : (const μ.unit : D.carrier ⟶ V).app (op ⦋0⦌) m ∈ (compactObjects.{w} V).obj (op ⦋0⦌)) :
    edgeClass (H.component (⟨_, h⟩, m)) = edgeClass (H'.component (⟨_, h⟩, m)) := by
  obtain ⟨I⟩ := C.action.invertible.2 (F.app (op ⦋0⦌) m)
  have hI := (edgeClass_comp I.homInvId).trans (Truncated.HomotopyCategory.homMk_id _)
  have key := congrArg (· ≫ edgeClass I.inv) ((((mk_mem_funct_iff H).1 hH).2.2.unit m h).trans
    (((mk_mem_funct_iff H').1 hH').2.2.unit m h).symm)
  have e (K : CompactComparison D C F) : (edgeClass (K.component (⟨_, h⟩, m)) ≫ edgeClass
      (C.action.unitor.component (F.app (op ⦋0⦌) m))) ≫ edgeClass I.inv =
        edgeClass (K.component (⟨_, h⟩, m)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hI).trans (Category.comp_id _))
  exact (e H).symm.trans (key.trans (e H'))

end AdditionalLemmas.DGConventionsSanity
