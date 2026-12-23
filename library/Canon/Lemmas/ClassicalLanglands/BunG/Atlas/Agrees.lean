/-
Maps of families over possibly different maps of the parameters.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps

/-!
# Agreement of maps of families

Maps of families over a priori different maps of the parameters agree when these maps and the
three components are equal.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.Agrees`: the relation.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_agrees_factor`,
  `ClassicalLanglands.BunG.TwoChartTorsor.Hom.agrees_of_comp`: unique factorisation.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor.Hom

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
  [Algebra k R''] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {T'' : TwoChartTorsor H C R''} {f f' f'' : R →ₐ[k] R'} {n : ℕ} {c : Fin n → Fin n → H}

/-- Two maps of families are equal, as maps over their maps of parameters. -/
def Agrees (h : Hom f T T') (h' : Hom f' T T') : Prop :=
  f = f' ∧ h.map₀ = h'.map₀ ∧ h.map₁ = h'.map₁ ∧ h.map = h'.map

theorem Agrees.symm {h : Hom f T T'} {h' : Hom f' T T'} (e : h.Agrees h') : h'.Agrees h :=
  ⟨e.1.symm, e.2.1.symm, e.2.2.1.symm, e.2.2.2.symm⟩

theorem Agrees.trans {h : Hom f T T'} {h' : Hom f' T T'} {h'' : Hom f'' T T'}
    (e : h.Agrees h') (e' : h'.Agrees h'') : h.Agrees h'' :=
  ⟨e.1.trans e'.1, e.2.1.trans e'.2.1, e.2.2.1.trans e'.2.2.1, e.2.2.2.trans e'.2.2.2⟩

theorem Agrees.mapPair_eq {h : Hom f T T'} {h' : Hom f' T T'} (e : h.Agrees h')
    (x : T.P₀.rows c × T.P₁.rows c) : h.mapPair x = h'.mapPair x :=
  mapPair_congr (Prod.ext e.2.1 (Prod.ext e.2.2.1 e.2.2.2)) x

theorem agrees_rfl (h : Hom f T T') : h.Agrees h :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Agrees.comp_left {h : Hom f T T'} {h' : Hom f' T T'} (e : h.Agrees h')
    {g : R' →ₐ[k] R''} (a : Hom g T' T'') : (a.comp h).Agrees (a.comp h') :=
  ⟨congrArg g.comp e.1, congrArg a.map₀.comp e.2.1, congrArg a.map₁.comp e.2.2.1,
    congrArg a.map.comp e.2.2.2⟩

theorem Agrees.comp_right {g g' : R' →ₐ[k] R''} {a : Hom g T' T''} {a' : Hom g' T' T''}
    (e : a.Agrees a') (h : Hom f T T') : (a.comp h).Agrees (a'.comp h) :=
  ⟨congrArg (·.comp f) e.1, congrArg (·.comp h.map₀) e.2.1, congrArg (·.comp h.map₁) e.2.2.1,
    congrArg (·.comp h.map) e.2.2.2⟩

/-- A map factors through a map over the first factor of its map of parameters. -/
theorem exists_agrees_factor (h : Hom f T T') {χ : R' →ₐ[k] R''} {χ' : R →ₐ[k] R''}
    (hχ : χ.comp f = χ') (g : Hom χ' T T'') : ∃ e : Hom χ T' T'', (e.comp h).Agrees g := by
  obtain ⟨e, he⟩ := h.exists_factor hχ.symm g
  exact ⟨e, hχ, congrArg (·.1) he, congrArg (·.2.1) he, congrArg (·.2.2) he⟩

/-- Maps out of the target of a map over one map of parameters agree if their composites with it
do. -/
theorem agrees_of_comp (h : Hom f T T') {χ χ' : R' →ₐ[k] R''} {e : Hom χ T' T''}
    {e' : Hom χ' T' T''} (hχ : χ = χ') (he : (e.comp h).Agrees (e'.comp h)) : e.Agrees e' := by
  subst hχ
  obtain rfl := (h.existsUnique_factor (fun _ ↦ rfl) (e'.comp h)).unique
    (y₁ := e) (y₂ := e') he.2 ⟨rfl, rfl, rfl⟩
  exact agrees_rfl e

end ClassicalLanglands.BunG.TwoChartTorsor.Hom
