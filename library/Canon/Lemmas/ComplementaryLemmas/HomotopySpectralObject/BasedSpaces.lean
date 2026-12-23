import Canon.Lemmas.ComplementaryLemmas.HomotopySpectralObject.CompositeSequence
import Canon.Lemmas.StableHomotopy.BasedSetModel

/-!
# Spectral objects of diagrams of based spaces

Over the universe `ℝ⁰` a spectrum is a based space. Every diagram `T` of based spaces has a spectral
object of homotopy groups: `H^n(i ⟶ j)` is the group `π_{-n}` of the homotopy fibre of
`T(i) ⟶ T(j)` for `n ≤ -2`, the cokernel of `π_2 T(i) → π_2 T(j)` for `n = -1`, and zero for
`n ≥ 0`.
-/

universe v v' u'

open CategoryTheory ComposableArrows Module

noncomputable section

namespace ComplementaryLemmas

/-- A sequence of two linear maps that is exact elementwise is exact. -/
theorem moduleCat_mk₂_exact {M N P : ModuleCat.{v} ℤ} (φ : M ⟶ N) (ψ : N ⟶ P)
    (h : Function.Exact φ ψ) : (mk₂ φ ψ).Exact :=
  ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (ShortComplex.mk φ ψ
    (ModuleCat.hom_ext (LinearMap.ext h.apply_apply_eq_zero)))).2 h).exact_toComposableArrows

section Diagram

variable {ι : Type u'} [Category.{v'} ι] (T : ι ⥤ PointedTopCat.{v})

/-- The groups `H^n(i ⟶ j)` of a diagram of based spaces. -/
def diagramGroup : ℤ → (ComposableArrows ι 1 ⥤ ModuleCat.{v} ℤ)
  | .ofNat _ => (Functor.const _).obj (ModuleCat.of ℤ PUnit)
  | .negSucc d => Tower.toArrow ι ⋙ T.mapArrow ⋙ arrowGroup d

/-- The connecting homomorphisms `H^n(j ⟶ k) → H^{n+1}(i ⟶ j)` of a diagram of based spaces. -/
def diagramConnecting : ∀ n₀ n₁ : ℤ, n₀ + 1 = n₁ →
    (functorArrows ι 1 2 2 ⋙ diagramGroup T n₀ ⟶ functorArrows ι 0 1 2 ⋙ diagramGroup T n₁)
  | .negSucc (d + 1), _, rfl =>
    { app D := pairConnecting (T.map (D.map' 0 1)) (T.map (D.map' 1 2)) d
      naturality D D' φ := (pairConnecting_naturality d
        (T.mapArrow.map ((Tower.toArrow ι).map ((functorArrows ι 0 1 2).map φ)))
        (T.mapArrow.map ((Tower.toArrow ι).map ((functorArrows ι 1 2 2).map φ))) rfl :) }
  | .negSucc 0, _, rfl => 0
  | .ofNat _, _, rfl => 0

/-- The spectral object of a diagram of based spaces. -/
def diagramSpectralObject : Abelian.SpectralObject (ModuleCat.{v} ℤ) ι where
  H := diagramGroup T
  δ' := diagramConnecting T
  exact₁' := by
    rintro (n | _ | d) _ rfl D
    · exact moduleCat_mk₂_exact _ _ fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · exact moduleCat_mk₂_exact _ _ fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · exact moduleCat_mk₂_exact _ _ (exact_pairConnecting_map (Tower.arrowMap₁ T D)
        (Tower.arrowMap₁_left T D) rfl d)
  exact₂' := by
    rintro (n | d) D
    · exact moduleCat_mk₂_exact _ _ fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · exact moduleCat_mk₂_exact _ _ (exact_arrowGroup_map (Tower.arrowMap₁ T D)
        (Tower.arrowMap₂ T D) (Tower.arrowMap₁_left T D) rfl rfl (Tower.arrowMap₂_right T D) d)
  exact₃' := by
    rintro (n | _ | d) _ rfl D
    · exact moduleCat_mk₂_exact _ _ fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    · exact moduleCat_mk₂_exact _ _ fun u => ⟨fun _ =>
        arrowGroup_zero_map_surjective (Tower.arrowMap₂ T D) (Tower.arrowMap₂_right T D) u,
        fun _ => rfl⟩
    · exact moduleCat_mk₂_exact _ _ (exact_pairConnecting (Tower.arrowMap₁ T D)
        (Tower.arrowMap₂ T D) (Tower.arrowMap₁_left T D) rfl rfl (Tower.arrowMap₂_right T D) d)

end Diagram

open BasedSetModel CoordinateFree

variable {ι : Type u'} [Category.{v'} ι] (T : ι ⥤ Spectrum.{0, 0} univR0)

/-- The universe `ℝ⁰` has no dimension, so the groups in degree `n = -d - 2` are the homotopy groups
`π_{d+2}`. -/
theorem diagramGroup_eq (n : ℤ) (V : univR0) (d : ℕ) (hd : (d : ℤ) + 2 = finrank ℝ V.1 - n) :
    diagramGroup (T ⋙ levelSpace V0) n = fibreHomotopy T V d := by
  obtain rfl : V = V0 := Subsingleton.elim _ _
  obtain rfl : n = .negSucc (d + 1) := by
    have h : finrank ℝ V0.1 = 0 := finrank_bot ℝ R0
    omega
  rfl

end ComplementaryLemmas
