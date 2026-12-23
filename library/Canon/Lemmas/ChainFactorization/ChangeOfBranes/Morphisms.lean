/-
Morphisms of open field theories with different sets of branes.
-/
import Canon.ChainFactorization.ChangeOfBranes
import Canon.Lemmas.ChainFactorization.ConstantTheory

/-!
# Morphisms of field theories over maps of branes

A morphism of open theories from `(Λ, Φ)` to `(Λ', Φ')` is a map `f : Λ → Λ'` with a morphism of
field theories on `O^d_Λ` from `Φ` to the restriction of `Φ'` along `f`. For example, the theory
with the ground field as every value is its own restriction along each map of branes.

* `ChainFactorization.nonempty_openTCFTOverBranes_hom_equiv`: the morphisms.
* `ChainFactorization.nonempty_iso_restrictTheory_constantOpenTheory`: the example.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory

/-- **The morphisms from `(Λ, Φ)` to `(Λ', Φ')`** are the maps `f : Λ → Λ'` with a morphism of field
theories from `Φ` to the restriction of `Φ'` along `f`. -/
theorem nonempty_openTCFTOverBranes_hom_equiv {K : Type u} [Field K] [CharZero K] {d : ℤ}
    (Φ Ψ : OpenTCFTOverBranes K d) :
    Nonempty ((Φ ⟶ Ψ) ≃ Σ f : Φ.branes → Ψ.branes,
      (Φ.theory ⟶ (restrictTheory (Open.mapBranes f) (Open.isHSplit_mapBranes f)).obj Ψ.theory)) :=
  ⟨{ toFun := fun g => ⟨OpenTCFTOverBranes.Hom.map g,
       ObjectProperty.homMk (OpenTCFTOverBranes.Hom.hom g)⟩
     invFun := fun p => ⟨p.1, p.2.hom⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

variable (K : Type u) [Field K] [CharZero K] {L L' : Type u} (f : L → L')

/-- Changing the branes does not change the number of points of a chain. -/
theorem pointChainCount_mapChains {α β : OpenClosedBoundary L} (x : SurfaceChains K 0 α β) :
    pointChainCount K _ _ (mapChains f K 0 x) = pointChainCount K α β x := by
  refine DFunLike.congr_fun (f := pointChainCount K _ _ ∘ₗ mapChains f K 0)
    (g := pointChainCount K α β) (surfaceChains_ext fun l hl => ?_) x
  rw [LinearMap.comp_apply, mapChains_chainClass f hl, pointChainCount_chainClass (hl.mapBranes f),
    pointChainCount_chainClass hl, pointWeight, pointWeight, CellList.degree_mapBranes]

/-- The theory with the ground field as every value is its restriction along every map of
branes. -/
theorem nonempty_iso_restrictTheory_constantOpenTheory :
    Nonempty (constantOpenTheory K L ≅
      (restrictTheory (Open.mapBranes f) (Open.isHSplit_mapBranes f)).obj
        (constantOpenTheory K L')) := by
  let u : (constantOpenTheory K L).obj ⟶
      (restrict (Open.mapBranes f)).obj (constantOpenTheory K L').obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun {X Y} a x => by
        show pointChainCount K _ _ a.hom • x = pointChainCount K _ _ (mapChains f K 0 a.hom) • x
        rw [pointChainCount_mapChains]
      app_μ := fun {X Y} (x : K) (y : K) => by
        show x * y =
          pointChainCount K _ _ (surfaceRelabel K 0
            (BoundaryIso.unionMapBranes f X.obj.boundary Y.obj.boundary)) • (x * y)
        rw [relabel_count, one_smul] }
  let v : (restrict (Open.mapBranes f)).obj (constantOpenTheory K L').obj ⟶
      (constantOpenTheory K L).obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun a x => (u.app_act a x).symm
      app_μ := fun x y => (u.app_μ x y).symm }
  exact ⟨ObjectProperty.isoMk _ ⟨u, v, rfl, rfl⟩⟩

end ChainFactorization
