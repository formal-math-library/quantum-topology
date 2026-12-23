import Canon.Lemmas.EtaleDuality.BaseChange
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Maps of complexes that vanish near a point

Let `K` and `M` be complexes of étale sheaves on `X`. The maps from `K` to `M` over étale schemes
over `X` form a presheaf. We say that they vanish near a point `x` if the stalk of this presheaf at
`x` is zero.

## Main definitions

* `EtaleDuality.EtaleComplex.VanishNear x K M`: the maps from `K` to `M` vanish near `x`.

## Main results

* The complexes `K`, whose maps to all shifts of `M` vanish near `x`, form a triangulated
  subcategory, and so do the complexes `M` for a fixed `K`.
-/

universe u

open CategoryTheory AlgebraicGeometry Pretriangulated Limits ZeroObject

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {X : Scheme.{u}}

/-- The maps from `K` to `M` vanish near the point `x`: every map from `K` to `M` over an étale
neighbourhood of `x` is zero over a smaller étale neighbourhood. -/
def VanishNear (x : X) (K M : EtaleComplex κ X) : Prop :=
  ∀ ⦃V : Scheme.{u}⦄ (v : V ⟶ X) [Etale v] (y : V), v y = x →
    ∀ g : (pull κ v).obj K ⟶ (pull κ v).obj M, ∃ (W : Scheme.{u}) (w : W ⟶ V) (_ : Etale w) (z : W),
      w z = y ∧ (pull κ w).map g = 0

variable {x : X} {K K' M M' : EtaleComplex κ X}

theorem VanishNear.of_iso_left (e : K ≅ K') (h : VanishNear x K M) : VanishNear x K' M :=
  fun _ v _ y hy g ↦ by
    obtain ⟨W, w, hw, z, hz, h⟩ := h v y hy ((pull κ v).map e.hom ≫ g)
    rw [Functor.map_comp] at h
    exact ⟨W, w, hw, z, hz, zero_of_epi_comp _ h⟩

theorem VanishNear.of_iso_right (e : M ≅ M') (h : VanishNear x K M) : VanishNear x K M' :=
  fun _ v _ y hy g ↦ by
    obtain ⟨W, w, hw, z, hz, h⟩ := h v y hy (g ≫ (pull κ v).map e.inv)
    rw [Functor.map_comp] at h
    exact ⟨W, w, hw, z, hz, zero_of_comp_mono _ h⟩

/-- A map between inverse images along an étale neighbourhood, on an étale neighbourhood of this. -/
theorem VanishNear.exists_pull_map_eq_zero (h : VanishNear x K M) {V W : Scheme.{u}} {v : V ⟶ X}
    [Etale v] {w : W ⟶ V} [Etale w] {y : W} (hy : v (w y) = x)
    (g : (pull κ w).obj ((pull κ v).obj K) ⟶ (pull κ w).obj ((pull κ v).obj M)) :
    ∃ (W' : Scheme.{u}) (w' : W' ⟶ W) (_ : Etale w') (z : W'),
      w' z = y ∧ (pull κ w').map g = 0 := by
  let e := pullComp (κ := κ) (rfl : w ≫ v = _)
  obtain ⟨W', w', hw', z, hz, h⟩ := h (w ≫ v) y hy (e.hom.app K ≫ g ≫ e.inv.app M)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ⟨W', w', hw', z, hz, zero_of_comp_mono _ (zero_of_epi_comp _ h)⟩

/-- Zero on an étale neighbourhood of an étale neighbourhood. -/
theorem exists_pull_map_eq_zero_of_pull {V W : Scheme.{u}} {K M : EtaleComplex κ V} {g : K ⟶ M}
    {w : W ⟶ V} [Etale w] {y : V} {y' : W} (hy : w y' = y)
    (h : ∃ (W' : Scheme.{u}) (w' : W' ⟶ W) (_ : Etale w') (z : W'), w' z = y' ∧
      (pull κ w').map ((pull κ w).map g) = 0) :
    ∃ (W : Scheme.{u}) (w : W ⟶ V) (_ : Etale w) (z : W), w z = y ∧ (pull κ w).map g = 0 := by
  obtain ⟨W', w', hw', z, hz, h⟩ := h
  refine ⟨W', w' ≫ w, inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hy], ?_⟩
  refine zero_of_comp_mono ((pullComp rfl).hom.app M) ?_
  rw [NatTrans.naturality]
  exact (congrArg _ h).trans comp_zero

theorem VanishNear.of_triangle_left {T : Triangle (EtaleComplex κ X)} (hT : T ∈ distTriang _)
    (h₁ : VanishNear x T.obj₁ M) (h₃ : VanishNear x T.obj₃ M) : VanishNear x T.obj₂ M :=
  fun V v _ y hy g ↦ by
    obtain ⟨W, w, hw, z, hz, h⟩ := h₁ v y hy ((pull κ v).map T.mor₁ ≫ g)
    rw [Functor.map_comp] at h
    obtain ⟨g', hg⟩ : ∃ g', (pull κ w).map g = (pull κ w).map ((pull κ v).map T.mor₂) ≫ g' :=
      Triangle.yoneda_exact₂ _ ((pull κ v ⋙ pull κ w).map_distinguished _ hT) _ h
    obtain ⟨W', w', hw', z', hz', h'⟩ := h₃.exists_pull_map_eq_zero (v := v) (w := w) (y := z)
      (by rw [hz, hy]) g'
    refine exists_pull_map_eq_zero_of_pull hz ⟨W', w', hw', z', hz', ?_⟩
    rw [hg, Functor.map_comp, h', comp_zero]

theorem VanishNear.of_triangle_right {T : Triangle (EtaleComplex κ X)} (hT : T ∈ distTriang _)
    (h₁ : VanishNear x K T.obj₁) (h₃ : VanishNear x K T.obj₃) : VanishNear x K T.obj₂ :=
  fun V v _ y hy g ↦ by
    obtain ⟨W, w, hw, z, hz, h⟩ := h₃ v y hy (g ≫ (pull κ v).map T.mor₂)
    rw [Functor.map_comp] at h
    obtain ⟨g', hg⟩ : ∃ g', (pull κ w).map g = g' ≫ (pull κ w).map ((pull κ v).map T.mor₁) :=
      Triangle.coyoneda_exact₂ _ ((pull κ v ⋙ pull κ w).map_distinguished _ hT) _ h
    obtain ⟨W', w', hw', z', hz', h'⟩ := h₁.exists_pull_map_eq_zero (v := v) (w := w) (y := z)
      (by rw [hz, hy]) g'
    refine exists_pull_map_eq_zero_of_pull hz ⟨W', w', hw', z', hz', ?_⟩
    rw [hg, Functor.map_comp, h', zero_comp]

theorem VanishNear.shift (h : VanishNear x K M) (a : ℤ) : VanishNear x (K⟦a⟧) (M⟦a⟧) :=
  fun V v _ y hy g ↦ by
    let e := (pull κ v).commShiftIso a
    obtain ⟨g', hg⟩ := (shiftFunctor (EtaleComplex κ V) a).map_surjective
      (e.inv.app K ≫ g ≫ e.hom.app M)
    obtain ⟨W, w, hw, z, hz, h⟩ := h v y hy g'
    refine ⟨W, w, hw, z, hz, ?_⟩
    have h' : (pull κ w).map (e.inv.app K ≫ g ≫ e.hom.app M) = 0 := by
      refine zero_of_comp_mono (((pull κ w).commShiftIso a).hom.app _) ?_
      rw [← hg]
      exact (((pull κ w).commShiftIso a).hom.naturality g').trans
        ((congrArg (_ ≫ (shiftFunctor _ a).map ·) h).trans (by rw [Functor.map_zero, comp_zero]))
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact zero_of_comp_mono _ (zero_of_epi_comp _ h')

theorem vanishNear_of_isZero_left (hK : IsZero K) : VanishNear x K M := fun V v _ y _ _ ↦
  ⟨V, 𝟙 V, inferInstance, y, rfl,
    ((pull κ (𝟙 V)).map_isZero ((pull κ v).map_isZero hK)).eq_of_src _ _⟩

theorem vanishNear_of_isZero_right (hM : IsZero M) : VanishNear x K M := fun V v _ y _ _ ↦
  ⟨V, 𝟙 V, inferInstance, y, rfl,
    ((pull κ (𝟙 V)).map_isZero ((pull κ v).map_isZero hM)).eq_of_tgt _ _⟩

/-- The complexes whose maps to all shifts of `M` vanish near `x`. -/
def leftOrthogonal (x : X) (M : EtaleComplex κ X) : ObjectProperty (EtaleComplex κ X) :=
  fun K ↦ ∀ n : ℤ, VanishNear x K (M⟦n⟧)

/-- The complexes, such that the maps from `K` to all their shifts vanish near `x`. -/
def rightOrthogonal (x : X) (K : EtaleComplex κ X) : ObjectProperty (EtaleComplex κ X) :=
  fun M ↦ ∀ n : ℤ, VanishNear x K (M⟦n⟧)

instance : (leftOrthogonal x M).IsClosedUnderIsomorphisms where
  of_iso e h n := (h n).of_iso_left e

instance : (rightOrthogonal x K).IsClosedUnderIsomorphisms where
  of_iso e h n := (h n).of_iso_right ((shiftFunctor _ n).mapIso e)

instance : (leftOrthogonal x M).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ ↦ vanishNear_of_isZero_left (isZero_zero _)⟩
  isStableUnderShiftBy a := ⟨fun K h n ↦
    ((h (n - a)).shift a).of_iso_right ((shiftFunctorAdd' _ (n - a) a n (by lia)).symm.app M)⟩
  ext₂' T hT h₁ h₃ := ⟨_, fun n ↦ .of_triangle_left hT (h₁ n) (h₃ n), ⟨.refl _⟩⟩

instance : (rightOrthogonal x K).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n ↦
    vanishNear_of_isZero_right ((shiftFunctor _ n).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy a := ⟨fun M h n ↦
    (h (a + n)).of_iso_right ((shiftFunctorAdd _ a n).app M)⟩
  ext₂' T hT h₁ h₃ := ⟨_, fun n ↦
    (VanishNear.of_triangle_right (Triangle.shift_distinguished T hT n) (h₁ n) (h₃ n)), ⟨.refl _⟩⟩

end EtaleDuality.EtaleComplex
