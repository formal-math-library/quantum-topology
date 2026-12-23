/-
Prefactorization algebras in differentiable cochain complexes, by sheaves with a flat connection.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.DifferentiableSpace.Morphisms

/-!
# Prefactorization algebras in differentiable cochain complexes

The values of a prefactorization algebra over `ℝ[[ħ]]` with linear forms on them have sheaves of
smooth maps from manifolds.  The algebra is one in differentiable cochain complexes exactly when its
values are differentiable modules and its differentials, extension maps and products are maps of
these sheaves, and bilinear ones.

## Main results

* `FurtherNotions.PrefactorizationAlgebra.isDifferentiable_iff_exists_hom`: **prefactorization algebras
  in the differentiable cochain complexes of Costello and Gwilliam**.
-/

open Set DifferentiableSpace
open TopologicalSpace (Opens)

universe u

namespace FurtherNotions.PrefactorizationAlgebra

/-- **Prefactorization algebras in differentiable cochain complexes** are those whose values are
differentiable `ℝ[[ħ]]`-modules and whose differentials, extension maps and products are linear and
bilinear maps of differentiable vector spaces, that is of the sheaves of smooth maps to the
values. -/
theorem isDifferentiable_iff_exists_hom {X : Type*} [TopologicalSpace X]
    (F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) X) [inst : ∀ U p, Module ℝ ((F.obj U).X p)]
    [∀ U p, IsScalarTower ℝ (PowerSeries ℝ) ((F.obj U).X p)]
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) : IsDifferentiable F probe ↔
      (∀ (U : Opens X) (p : ℤ),
        BVTheory.IsDifferentiableSeriesModule (fun φ : probe U p => φ.1) univ) ∧
      ∃ l : ∀ (U : Opens X) (p : ℤ), probe U p → Module.Dual ℝ ((F.obj U).X p),
        (∀ U p φ x, l U p φ x = φ.1 x) ∧
        (∀ U p, ∃ G : smoothMaps (l U p) ⟶ smoothMaps (l U (p + 1)), ∀ M s t,
          value (onSections G M s) t = (F.obj U).d p (p + 1) (value s t)) ∧
        (∀ (U W : Opens X) (h : U ≤ W) (p : ℤ), ∃ G : smoothMaps (l U p) ⟶ smoothMaps (l W p),
          ∀ M s t, value (onSections G M s) t = (F.extend h).f p (value s t)) ∧
        ∀ (U V W : Opens X) (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (p q r : ℤ)
          (hr : p + q = r) (M : SmallSmoothManifoldCat),
          ∃ g : Sections (smoothMaps (l U p)) M →ₗ[Functions M]
            Sections (smoothMaps (l V q)) M →ₗ[Functions M] Sections (smoothMaps (l W r)) M,
            ∀ s s' t, value (g s s') t = F.mul hU hV h hr (value s t) (value s' t) := by
  have hr (U : Opens X) (p : ℤ) (r : ℝ) (x : (F.obj U).X p) :
      r • x = algebraMap ℝ (PowerSeries ℝ) r • x := (algebraMap_smul (PowerSeries ℝ) r x).symm
  -- the real numbers act as constant series
  have hmod (U : Opens X) (p : ℤ) :
      @BVTheory.IsDifferentiableSeriesModule (probe U p) ((F.obj U).X p) _
        (Module.compHom _ (algebraMap ℝ (PowerSeries ℝ))) _ Subtype.val univ ↔
      BVTheory.IsDifferentiableSeriesModule (fun φ : probe U p => φ.1) univ := by
    rw [show inst U p = Module.compHom _ (algebraMap ℝ (PowerSeries ℝ)) from
      Module.ext' _ _ fun r x => hr U p r x]
  have linear (h : ∀ (U : Opens X) (p : ℤ), IsConvenientOn (fun φ : probe U p => φ.1) univ)
      {l : ∀ (U : Opens X) (p : ℤ), probe U p → Module.Dual ℝ ((F.obj U).X p)}
      (hl : ∀ U p φ x, l U p φ x = φ.1 x) {U W : Opens X} {p q : ℤ}
      (f : (F.obj U).X p →ₗ[PowerSeries ℝ] (F.obj W).X q) :
      IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe W q => φ.1) univ f ↔
        ∃ G : smoothMaps (l U p) ⟶ smoothMaps (l W q), ∀ M s t,
          value (onSections G M s) t = f (value s t) := by
    have e (U : Opens X) (p : ℤ) : (fun φ : probe U p => φ.1) = fun φ x => l U p φ x :=
      funext fun φ => funext fun x => (hl U p φ x).symm
    rw [e, e]
    exact isScalarlyBoundedMap_iff_exists_hom (e U p ▸ h U p)
      { toFun := f
        map_add' := map_add f
        map_smul' r x := by rw [hr, map_smul, RingHom.id_apply, hr] }
  have bilinear (h : ∀ (U : Opens X) (p : ℤ), IsConvenientOn (fun φ : probe U p => φ.1) univ)
      {l : ∀ (U : Opens X) (p : ℤ), probe U p → Module.Dual ℝ ((F.obj U).X p)}
      (hl : ∀ U p φ x, l U p φ x = φ.1 x) {U V W : Opens X} {p q r : ℤ}
      (f : (F.obj U).X p →ₗ[PowerSeries ℝ] (F.obj V).X q →ₗ[PowerSeries ℝ] (F.obj W).X r) :
      (∀ A, IsScalarlyBounded (fun φ : probe U p => φ.1) A →
        ∀ B, IsScalarlyBounded (fun φ : probe V q => φ.1) B →
          IsScalarlyBounded (fun φ : probe W r => φ.1) (image2 (fun a b => f a b) A B)) ↔
        ∀ M : SmallSmoothManifoldCat, ∃ g : Sections (smoothMaps (l U p)) M →ₗ[Functions M]
          Sections (smoothMaps (l V q)) M →ₗ[Functions M] Sections (smoothMaps (l W r)) M,
            ∀ s s' t, value (g s s') t = f (value s t) (value s' t) := by
    have e (U : Opens X) (p : ℤ) : (fun φ : probe U p => φ.1) = fun φ x => l U p φ x :=
      funext fun φ => funext fun x => (hl U p φ x).symm
    rw [e, e, e]
    exact isScalarlyBounded_image2_iff_exists (e U p ▸ h U p) (e V q ▸ h V q)
      (LinearMap.mk₂ ℝ (fun a b => f a b) (fun a a' b => by rw [map_add, LinearMap.add_apply])
        (fun c a b => by rw [hr, hr, map_smul, LinearMap.smul_apply])
        (fun a b b' => map_add _ b b') fun c a b => by rw [hr, hr, map_smul])
  constructor
  · intro h
    have h' (U p) := (hmod U p).1 (h.isDifferentiableSeriesModule U p)
    have hF (U p) := (h' U p).toIsConvenientOn
    let l (U : Opens X) (p : ℤ) (φ : probe U p) : Module.Dual ℝ ((F.obj U).X p) :=
      { toFun := φ.1
        map_add' x y := (hF U p).map_add φ x trivial y trivial
        map_smul' c x := (hF U p).map_smul φ c x trivial }
    have hl (U p φ x) : l U p φ x = φ.1 x := rfl
    exact ⟨h', l, hl,
      fun U p => (linear hF hl ((F.obj U).d p (p + 1)).hom).1 (h.isScalarlyBoundedMap_d U p),
      fun U W hUW p => (linear hF hl ((F.extend hUW).f p).hom).1
        (h.isScalarlyBoundedMap_extend hUW p),
      fun U V W hU hV hd p q r hr => (bilinear hF hl (F.mul hU hV hd hr)).1 fun A hA B hB =>
        h.isScalarlyBounded_mul hU hV hd hr A B hA hB⟩
  · rintro ⟨h, l, hl, hd, he, hm⟩
    have hF (U p) := (h U p).toIsConvenientOn
    exact ⟨fun U p => (hmod U p).2 (h U p),
      fun U p => (linear hF hl ((F.obj U).d p (p + 1)).hom).2 (hd U p),
      fun hUW p => (linear hF hl ((F.extend hUW).f p).hom).2 (he _ _ hUW p),
      fun hU hV hd _ _ _ hr A B hA hB =>
        (bilinear hF hl (F.mul hU hV hd hr)).2 (hm _ _ _ hU hV hd _ _ _ hr) A hA B hB⟩

end FurtherNotions.PrefactorizationAlgebra
