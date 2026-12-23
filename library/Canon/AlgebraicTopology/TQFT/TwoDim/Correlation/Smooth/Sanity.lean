import Canon.AlgebraicTopology.TQFT.TwoDim.Correlation.Smooth
import Canon.AlgebraicTopology.TQFT.TwoDim.Correlation
import Canon.Lemmas.Bordism.GeneratorShapes

noncomputable section

universe u

open CategoryTheory MonoidalCategory ClosedOrientedManifold
open CategoryTheory.MonoidalCategory.ConnectedSurface

namespace CorrelationSanity

/-- The uncoloured object with sequence `l`. -/
abbrev obj (l : List (Fin 2)) : OpenClosedObject Unit := OpenClosedObject.ofSeq l.get

end CorrelationSanity

open CorrelationSanity

namespace OpenClosedCobordismCategory

open OpenClosedObject OpenClosedGenerator

variable {C : OpenClosedCobordismCategory.{u, 0} Unit}

/-- Admits: any composite `μ_A ∘ Δ_A` of realisers of the open generators is an open window (the
predicate is not empty and asks for nothing beyond the two realisers).
Catalogue: qt-def-open-window. -/
theorem isOpenWindow_comp {d : Hom.{u} (obj [1]) (obj [1, 1])}
    {m : Hom.{u} (obj [1, 1]) (obj [1])} (hd : comulOpen.IsRealisedBy d)
    (hm : mulOpen.IsRealisedBy m) : C.IsOpenWindow (C.comp d m) :=
  ⟨d, m, hd, hm, rfl⟩

/-- Characterisation: an open window is cut along two intervals (its middle object is purely open
of length `2`), where the Cardy composite `ı ∘ ı*` is cut along one circle.
Catalogue: qt-def-open-window. -/
theorem IsOpenWindow.exists_factor_two_intervals {f : Hom.{u} (obj [1]) (obj [1])}
    (hf : C.IsOpenWindow f) :
    ∃ (y : OpenClosedObject Unit) (d : Hom.{u} (obj [1]) y) (m : Hom.{u} y (obj [1])),
      C.comp d m = f ∧ (∀ j, y.seq j = 1) ∧ y.length = 2 := by
  obtain ⟨d, m, -, -, rfl⟩ := hf
  refine ⟨obj [1, 1], d, m, rfl, ?_, rfl⟩
  decide

/-- Characterisation: the hole of an open window is bounded by an arc of `∂₁` of the `Δ_A` factor
from the end of its left output (position `1`) to the start of its right output (position `2`),
and an arc of the `μ_A` factor from the end of its right input (position `1`) to the start of its
left input (position `0`).
Catalogue: qt-def-open-window. -/
theorem IsOpenWindow.exists_window_arcs {f : Hom.{u} (obj [1]) (obj [1])}
    (hf : C.IsOpenWindow f) :
    ∃ (d : Hom.{u} (obj [1]) (obj [1, 1])) (m : Hom.{u} (obj [1, 1]) (obj [1])), C.comp d m = f ∧
      (∃ P : HomRep.{u} (obj [1]) (obj [1, 1]), Quot.mk _ P = d ∧ ∃ a b : P.cob.faces.face 1,
        (∃ hq, P.chart ⟨(obj [1]).intervalPoint 1 1, hq⟩ = a) ∧
        (∃ hq, P.chart ⟨(obj [1]).intervalPoint 2 0, hq⟩ = b) ∧
        ConnectedComponents.mk a = ConnectedComponents.mk b) ∧
      ∃ Q : HomRep.{u} (obj [1, 1]) (obj [1]), Quot.mk _ Q = m ∧ ∃ a b : Q.cob.faces.face 1,
        (∃ hq, Q.chart ⟨(obj [1, 1]).intervalPoint 1 1, hq⟩ = a) ∧
        (∃ hq, Q.chart ⟨(obj [1, 1]).intervalPoint 0 0, hq⟩ = b) ∧
        ConnectedComponents.mk a = ConnectedComponents.mk b := by
  obtain ⟨d, m, ⟨P, hP, -, hσ⟩, ⟨Q, hQ, -, hτ⟩, rfl⟩ := hf
  obtain ⟨a, b, ha, hb, hab, -⟩ := hσ ⟨⟨1, by decide⟩, by decide⟩
  obtain ⟨a', b', ha', hb', hab', -⟩ := hτ ⟨⟨1, by decide⟩, by decide⟩
  exact ⟨d, m, rfl, ⟨P, hP, a, b, ha, hb, hab⟩, Q, hQ, a', b', ha', hb', hab'⟩

/-- Characterisation: both factors of an open window are connected (the two intervals of the cut
join the same two pieces, which is what opens a hole rather than splitting off a component).
Catalogue: qt-def-open-window. -/
theorem IsOpenWindow.exists_connected_factors {f : Hom.{u} (obj [1]) (obj [1])}
    (hf : C.IsOpenWindow f) :
    ∃ (d : Hom.{u} (obj [1]) (obj [1, 1])) (m : Hom.{u} (obj [1, 1]) (obj [1])),
      C.comp d m = f ∧
      (∃ P : HomRep.{u} (obj [1]) (obj [1, 1]), Quot.mk _ P = d ∧ ConnectedSpace P.cob.carrier) ∧
      ∃ Q : HomRep.{u} (obj [1, 1]) (obj [1]), Quot.mk _ Q = m ∧ ConnectedSpace Q.cob.carrier := by
  obtain ⟨d, m, hd, hm, rfl⟩ := hf
  obtain ⟨P, hP, hPc⟩ := hd.exists_connectedSpace
  obtain ⟨Q, hQ, hQc⟩ := hm.exists_connectedSpace
  exact ⟨d, m, rfl, ⟨P, hP, hPc⟩, Q, hQ, hQc⟩

end OpenClosedCobordismCategory

namespace ClosedOrientedManifold.DisjointUnionMonoidal

variable {C : OrientedBordismCategory.{u} 1} {S : DisjointUnionMonoidal C} (X : S.Cob)

/-- Joint proposition of the split, degenerate case: `f` is the normal form of the sphere
(`m = n = 0`, genus `0`) over SOME elementary generators exactly when it is a birth `M01`
followed by a death `M10`.
Catalogue: qt-con-normal-form-decomposition-of-a-cobordism-in-2cob. -/
theorem exists_isNormalForm_zero_zero_zero_iff (mul : X ⊗ X ⟶ X) (comul : X ⟶ X ⊗ X)
    (f : circles X 0 ⟶ circles X 0) :
    (∃ (u : 𝟙_ S.Cob ⟶ X) (e : X ⟶ 𝟙_ S.Cob), IsElementaryClass 0 1 u ∧
        IsElementaryClass 1 0 e ∧ IsNormalForm mul comul u e 0 0 0 f) ↔
      ∃ (u : 𝟙_ S.Cob ⟶ X) (e : X ⟶ 𝟙_ S.Cob),
        (∃ W : Cobordism (𝟙_ S.Cob) X, W.IsElementary 0 1 ∧ W.toClass = u) ∧
        (∃ W : Cobordism X (𝟙_ S.Cob), W.IsElementary 1 0 ∧ W.toClass = e) ∧ f = u ≫ e := by
  constructor
  · rintro ⟨u, e, hu, he, a, b, c, ha, hb, hc, rfl⟩
    change a = u at ha
    change b = 𝟙 X at hb
    change c = e at hc
    rw [ha, hb, hc]
    exact ⟨u, e, hu, he, congrArg (u ≫ ·) (Category.id_comp e)⟩
  · rintro ⟨u, e, hu, he, rfl⟩
    exact ⟨u, e, hu, he, u, 𝟙 X, e, rfl, rfl, rfl,
      (congrArg (u ≫ ·) (Category.id_comp e)).symm⟩

/-- Characterisation: `f` is the normal form of the torus with
one in- and one out-boundary (`m = n = 1`, genus `1`) over SOME elementary generators exactly
when it is a comultiplication `M12` followed by a multiplication `M21`, between the unitors.
Catalogue: qt-con-normal-form-decomposition-of-a-cobordism-in-2cob. -/
theorem exists_isNormalForm_one_one_one_iff (birth : 𝟙_ S.Cob ⟶ X) (death : X ⟶ 𝟙_ S.Cob)
    (f : circles X 1 ⟶ circles X 1) :
    (∃ (μ : X ⊗ X ⟶ X) (δ : X ⟶ X ⊗ X), IsElementaryClass 2 1 μ ∧ IsElementaryClass 1 2 δ ∧
        IsNormalForm μ δ birth death 1 1 1 f) ↔
      ∃ (δ : X ⟶ X ⊗ X) (μ : X ⊗ X ⟶ X),
        (∃ W : Cobordism X (X ⊗ X : S.Cob), W.IsElementary 1 2 ∧ W.toClass = δ) ∧
        (∃ W : Cobordism (X ⊗ X : S.Cob) X, W.IsElementary 2 1 ∧ W.toClass = μ) ∧
        f = (λ_ X).hom ≫ δ ≫ μ ≫ (λ_ X).inv := by
  constructor
  · rintro ⟨μ, δ, hμ, hδ, a, b, c, ha, ⟨h, hh, hb⟩, hc, rfl⟩
    change a = (λ_ X).hom at ha
    change h = 𝟙 X at hh
    change c = (λ_ X).inv at hc
    rw [ha, hb, hh, hc]
    exact ⟨δ, μ, hδ, hμ, congrArg ((λ_ X).hom ≫ ·)
      (show (𝟙 X ≫ δ ≫ μ) ≫ (λ_ X).inv = δ ≫ μ ≫ (λ_ X).inv by
        rw [Category.id_comp, Category.assoc])⟩
  · rintro ⟨δ, μ, hδ, hμ, rfl⟩
    exact ⟨μ, δ, hμ, hδ, (λ_ X).hom, δ ≫ μ, (λ_ X).inv, rfl, ⟨𝟙 X, rfl,
      (Category.id_comp _).symm⟩, rfl,
      congrArg ((λ_ X).hom ≫ ·) (Category.assoc δ μ (λ_ X).inv).symm⟩

end ClosedOrientedManifold.DisjointUnionMonoidal
