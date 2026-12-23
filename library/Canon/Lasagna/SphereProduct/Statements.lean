/-
Skein lasagna modules of the product of two 2-spheres: statements.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Knot.Framing
import Canon.Knot.Standard
import Canon.Lasagna.CablingDirectedSystem
import Canon.Lasagna.HandleCoordinates
import Canon.Lasagna.KhovanovTheory
import Canon.Manifold.Orientation.Prod
import Canon.StatementNotions.CabledColimit
import Mathlib.Algebra.Colimit.Module

/-!
# The skein lasagna module of `S² × S²`

The theorem of Sullivan and Zhang that the `gl₂` skein lasagna module of `S² × S²` vanishes in
characteristic zero, the two-handle formula of Manolescu and Neithalath for `gl₂` on which it
rests, and the nullity of the cabling system of the 0-framed Hopf link.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

namespace Lasagna

/-- **The `gl₂` skein lasagna module of `S² × S²` vanishes.**  Over a field `k` of characteristic
zero there is a lasagna algebra of functorial `gl₂` Khovanov–Rozansky homology.  For each such `K`
and each orientation of `S² × S²`, the one of the product among them: `H₂(S² × S²; ℤ) ≅ ℤ²`, the
part of every class and every bidegree of `S₀(S² × S²)` is zero, and so is the whole module.

Catalogue: qt-thm-w-vanishing-of-the-gl-2-khovanov-skein-lasagna-mod

First proved or stated (we believe): Sullivan, Zhang (2024), Kirby belts, categorified projectors, and the skein lasagna module of S² × S²; Ren, Willis (2024), Khovanov homology and exotic 4-manifolds.
See more: sullivan-zhang-kirby-belts-categorified p.5
Convention: `S²` is the unit sphere of `ℝ³`; `KhR₂` enters as any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`, one of which exists; the boundary link is empty. -/
theorem skeinModule_sphereProduct_eq_zero (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, FoamCat.IsFoamKhRAlgebra A) ∧
    Nonempty (Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
      (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
      (∀ α p, SkeinModule.classPiece o K.1 α ⊓
        SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty _ _) p = ⊥) ∧
      Subsingleton (SkeinModule K.1 o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
  sorry

/-- **The two-handle formula for `gl₂`.**  Over a field `k` of characteristic zero there is a
lasagna algebra of `gl₂` Khovanov–Rozansky homology.  For each such algebra `K` and each link framed
by a tube `T`, two kinds of maps relate the homologies of the cables of the link.

* Every permutation of the parallels of a cable, for each component by itself and whatever their
  directions, acts by exactly one map in each bidegree.
* The dotted annuli that add a pair of parallels of opposite directions to a component act by
  exactly one map in each bidegree.  It keeps the bidegree if each cable is shifted down by its
  number of parallels.

There is a 2-handlebody of the framed link.  For each such 2-handlebody `W`: `H₂(W; ℤ) ≅ ℤⁿ` by the
coordinates `κ` of the handle cores, and for every `α` there is an isomorphism of the colimit of the
homologies of the cables of class `α` under these maps with `S₀(W; α)`.  It keeps the shifted
bidegrees, and takes a class of a cable to the filling by parallel cores with that label.

Catalogue: qt-thm-w-two-handlebody-formula-for-the-gl-2-khovanov-ske

First proved or stated (we believe): Manolescu, Neithalath (2020), Skein lasagna modules for 2-handlebodies; Hogancamp, Rose, Wedrich (2022), A Kirby color for Khovanov homology.
See more: sullivan-zhang-kirby-belts-categorified p.25
Convention: the framed oriented link is given by a tube, whose parallels are its framing; the homology of the homotopy colimit is written as the colimit of the homologies, `CabledColimit`; `k⁺` counts the copies directed like the component. -/
theorem skeinModule_classPiece_cabledKhovanov (k : Type) [Field k] [CharZero k] :
    (∃ A : Theory.{0} k 2, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A}) {n : ℕ}
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (T : Knot.Tube L),
      (∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))),
        ∃! f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d),
          StatementNotions.IsStrandPermutation K T σ f) ∧
      (∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n),
        ∃! φ : ∀ d : ℤ × ℤ, K.1.space (cable T c) d →ₗ[k]
            K.1.space (cable T (c.1 + Pi.single i 1, c.2 + Pi.single i 1)) (d + (0, 2)),
          StatementNotions.IsPairInsertion K T i φ) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin n → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
        (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
        IsHandleMaps o T g η →
        ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
          IsHandleCoordinates o g η T κ ∧
          ∀ α : Fin n → ℤ,
            ∃ e : StatementNotions.CabledColimit K T α ≃ₗ[k]
                SkeinModule.classPiece o K.1 (κ.symm α),
              (∀ p : ℤ × ℤ,
                (StatementNotions.CabledColimit.gradedPiece K T α p).map
                    ((SkeinModule.classPiece o K.1 (κ.symm α)).subtype.comp e.toLinearMap) =
                  SkeinModule.classPiece o K.1 (κ.symm α) ⊓
                    SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
              ∀ (c : (Fin n → ℕ) × (Fin n → ℕ)) (hc : ∀ i, (c.1 i : ℤ) - c.2 i = α i) (d : ℤ × ℤ)
                (v : K.1.space (cable T c) d)
                (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T c)),
                IsCoreFilling g η T F →
                  (e (StatementNotions.CabledColimit.mk c hc d v) : SkeinModule K.1 o _) =
                    SkeinModule.mk ⟨1, fun _ => cable T c, F, fun _ => d, fun _ => v⟩ :=
  sorry

/-- **The cabling directed system of the 0-framed Hopf link is null.**  There are a lasagna algebra
of rational `gl₂` Khovanov–Rozansky homology, a 0-framed tube of the Hopf link and an orientation of
`S² × S²`.  Take any such orientation, any oriented link `L` equivalent to the Hopf link without
regard to orientations and any 0-framed tube of it.

* The 4-ball with a 2-handle along each component of `L` is embedded in `S² × S²` as the complement
  of an open ball, and the cores of the two handles give coordinates `H₂(S² × S²; ℤ) ≅ ℤ²`.

Take any such algebra, and for each cable `L(k⁺, k⁻)` the parabolic subgroup: the permutations of
its parallels that keep components and directions.

* Each of these permutations acts by exactly one map.
* For each `α ∈ ℤ²` there is exactly one cabling directed system: the classes of the cables with
  `k⁺ - k⁻ = α` that the parabolic subgroups fix, the quantum degree being lowered by the number of
  parallels, and the maps of the dotted annuli.
* Every class of every cable is killed by one of its arrows, so the colimit vanishes.
* In each bidegree this colimit is isomorphic to the part of class `α` of the skein lasagna module
  of `S² × S²`, for every identification `H₂(S² × S²; ℤ) ≅ ℤ²`, so also for the one by the cores.

Catalogue: qt-thm-w-null-directed-system-for-the-cabled-0-framed-hop

First proved or stated (we believe): Sullivan, Zhang (2024), Kirby belts, categorified projectors, and the skein lasagna module of S² × S²; Ren, Willis (2024), Khovanov homology and exotic 4-manifolds.
See more: sullivan-zhang-kirby-belts-categorified p.5
Convention: the pairs `(k⁺, k⁻) = (α + r, r)` stand for their indices `r`; `KhR₂` enters as any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`, one of which exists; the boundary link is empty. -/
theorem hopfLink_cablingSystem_null :
    (∃ A : Theory.{0} ℚ 2, FoamCat.IsFoamKhRAlgebra A) ∧
    (∃ T : Knot.Tube Knot.hopfLink.toSphere, T.IsZeroFramed) ∧
    Nonempty (Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    ∀ (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
      L.UnorientedEquivalent Knot.hopfLink.toSphere → ∀ T : Knot.Tube L, T.IsZeroFramed →
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
          (o' : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
          (η : Fin 2 → ℂ × ℂ → W)
          (κ' : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin 2 → ℤ))
          (ι : C(W, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (b : Ball o)
          (κ : (singularHomologyB ℤ 2).obj (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₗ[ℤ] (Fin 2 → ℤ)),
        IsHandleCoordinates o' g η T κ' ∧ ContMDiff (𝓡∂ 4) ((𝓡 2).prod (𝓡 2)) ∞ ι ∧
        Function.Injective ι ∧ o'.Preserves o ι ∧ Set.range ι = (b.toFun '' ball 0 1)ᶜ ∧
        ∀ x, κ ((singularHomologyB ℤ 2).map (TopCat.ofHom ι) x) = κ' x) ∧
      ∀ K : {A : Theory.{0} ℚ 2 // FoamCat.IsFoamKhRAlgebra A},
        (∀ c, ∀ σ ∈ parabolicSubgroup c, ∃! f, StatementNotions.IsStrandPermutation K T σ f) ∧
        ∀ α : Fin 2 → ℤ, (∃! φ, IsCablingDirectedSystem K T parabolicSubgroup α φ) ∧
          ∀ φ, IsCablingDirectedSystem K T parabolicSubgroup α φ →
            (∀ (c : {c : (Fin 2 → ℕ) × (Fin 2 → ℕ) // ∀ i, (c.1 i : ℤ) - c.2 i = α i})
              (v : ⨁ p, symmetrizedKhR K T c.1 (parabolicSubgroup c.1)
                (p + (0, ∑ i, ((c.1.1 i : ℤ) + c.1.2 i)))), ∃ c' h, ∀ p, φ p c c' h (v p) = 0) ∧
            ∀ p, Subsingleton (Module.DirectLimit _ (φ p)) ∧
              ∀ κ : (singularHomologyB ℤ 2).obj (TopCat.of
                  (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
                    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₗ[ℤ] (Fin 2 → ℤ),
                Nonempty (Module.DirectLimit _ (φ p) ≃ₗ[ℚ]
                  ↥(SkeinModule.classPiece o K.1 (κ.symm α) ⊓
                    SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty _ _) p)) :=
  sorry

end Lasagna
