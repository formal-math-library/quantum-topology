/-
Spectral objects of homotopy groups of diagrams of coordinate-free spectra.
-/
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.AlgebraicTopology.Spectrum.HomotopySpectralObject.Fibre

/-!
# Spectral objects of homotopy groups

The maps `T(i) ⟶ T(j)` of a diagram `T` of spectra have homotopy fibres. Their homotopy groups,
with the exact sequences of composable maps, form a spectral object. A filtration or a tower of
spectra gets its spectral sequence from it.

## Main definitions

* `ComplementaryLemmas.HomotopySpectralObject T`: a spectral object with the groups
  `H^n(i ⟶ j) ≅ π_{-n} F(T(i) ⟶ T(j))`, whose connecting homomorphisms are their boundary maps.
* `ComplementaryLemmas.filtrationCore`: the recipe for the homological spectral sequence of an increasing
  filtration.

## Implementation notes

A coordinate-free spectrum `X` over a universe `U` has based spaces `X(V)` for `V ⊂ U`, and
`π_k X = π_{k + dim V} X(V)`. Only `π_m` with `m ≥ 2` is used here, because it is abelian. Over a
universe of infinite dimension this reaches every degree. Over a universe of finite dimension the
spectral object is left free in the degrees `n > dim U - 2`. The isomorphisms at different levels
`V` need not be compatible: those of a single level fix the groups and the connecting homomorphisms
in all degrees that it reaches.
-/

universe u v w w'

open CategoryTheory ComposableArrows Module Topology.Homotopy unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {A : CoordinateFree.IndexingSet U} {ι : Type w} [Category.{w'} ι]
  (T : ι ⥤ CoordinateFree.Spectrum.{u, v} A)

/-- A *spectral object of homotopy groups* of a diagram `T` of spectra: a spectral object with
`H^n(i ⟶ j) ≅ π_{-n} F(T(i) ⟶ T(j))`, where `F` is the homotopy fibre, and with the boundary maps of
these groups as connecting homomorphisms `H^n(j ⟶ k) ⟶ H^{n+1}(i ⟶ j)`. For a filtration of spectra
it determines all pages and differentials of the spectral sequence.

See more: lurie-ha p.49
Convention: spectra over a universe in place of a stable category, any category in place of the integers, homotopy fibres in place of cofibres, so that degrees shift by one; over a universe of finite dimension the groups of degree `n > dim U - 2` are free. -/
structure HomotopySpectralObject where
  /-- The spectral object. -/
  obj : Abelian.SpectralObject (ModuleCat.{v} ℤ) ι
  /-- `H^n(i ⟶ j) ≅ π_{-n} F(T(i) ⟶ T(j))`, the group on the right computed at the level `V`, as
  `π_{dim V - n}` of the homotopy fibre of `T(i)(V) ⟶ T(j)(V)`. -/
  iso (n : ℤ) (V : A) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n) :
    obj.H n ≅ fibreHomotopy T V d
  /-- The connecting homomorphism is the boundary map. It sends the class of a cube in the homotopy
  fibre of `T(j) ⟶ T(k)`, whose first component is a cube in `T(j)`, to the class of the family of
  paths that this cube makes in the homotopy fibre of `T(i) ⟶ T(j)`. -/
  δ_class {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n : ℤ) (V : A) (d : ℕ)
    (hd : (d : ℤ) + 3 = finrank ℝ V.1 - n)
    (γ : Ω^ (Fin (d + 3)) (levelFibre T V g).right (levelFibre T V g).pt) :
    (iso (n + 1) V d (by omega)).hom.app (mk₁ f) (obj.δ f g n (n + 1) rfl
      ((iso n V (d + 1) (by push_cast; omega)).inv.app (mk₁ g) (fibreClass γ))) =
        fibreClass (fibreBoundary _ _ γ)

/-- The recipe for the homological spectral sequence of an increasing filtration, from page `1` on,
out of a spectral object indexed by the integers: `E^r_{p,q}` is `E^{1-p-q}` of
`p - r ≤ p - 1 ≤ p ≤ p + r - 1`. -/
def filtrationCore : Abelian.SpectralObject.SpectralSequenceDataCore ℤ
    HomologicalSpectralSequence.shape 1 where
  deg pq := 1 - pq.1 - pq.2
  i₀ r pq _ := pq.1 - r
  i₁ pq := pq.1 - 1
  i₂ pq := pq.1
  i₃ r pq _ := pq.1 + r - 1
  le₀₁ r pq hr := by omega
  le₁₂ pq := by omega
  le₂₃ r pq hr := by omega
  hc := by rintro r pq _ rfl _; dsimp only [Prod.fst_add, Prod.snd_add]; omega
  hc₀₂ := by rintro r pq _ rfl _; dsimp only [Prod.fst_add]; omega
  hc₁₃ := by rintro r pq _ rfl _; dsimp only [Prod.fst_add]; omega
  antitone_i₀ r r' pq hr hrr' := by omega
  monotone_i₃ r r' pq hr hrr' := by omega
  i₀_prev := by rintro r _ pq _ rfl rfl _; dsimp only [Prod.fst_add]; omega
  i₃_next := by rintro r _ pq _ rfl rfl _; dsimp only [Prod.fst_add]; omega

instance {C : Type*} [Category C] [Abelian C] (E : Abelian.SpectralObject C ℤ) :
    E.HasSpectralSequence filtrationCore where
  isZero_H_obj_mk₁_i₀_le _ _ _ h := (h _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq h := (h (pq - (-r, r - 1)) (sub_add_cancel _ _)).elim

instance (E : Abelian.SpectralObject (ModuleCat.{v} ℤ) ℤᵒᵈ) :
    E.HasSpectralSequence Tower.towerCore where
  isZero_H_obj_mk₁_i₀_le _ _ _ h := (h _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq h := (h (pq - (r, 1 - r)) (sub_add_cancel _ _)).elim

end ComplementaryLemmas
