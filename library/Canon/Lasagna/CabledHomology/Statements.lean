/-
Skein lasagna modules of 2-handlebodies as cabled Khovanov–Rozansky homology: statements.
-/
import Canon.Lasagna.HandleCoordinates
import Canon.FurtherNotions.BraidMap
import Canon.FurtherNotions.CableClass

/-!
# The two-handle formula

The theorem of Manolescu and Neithalath: the summand of the `gl_N` skein lasagna module of a
2-handlebody at a homology class is the cabled homology at that class, and the whole module is
their direct sum, by the map that puts a class of a cable at the centre of parallel cores.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology FurtherNotions

namespace Lasagna

/-- **The homology-class summands as colimits of cables.**  For `N ≥ 2` there is a lasagna algebra
of functorial `gl_N` Khovanov–Rozansky homology over `ℂ`.  For each such `K` and each link framed by
a tube `T`:
* the group `∏ᵢ (S_{k⁺ i} × S_{k⁻ i})` acts on the homology of each cable `L(k⁺, k⁻)` through the
  cobordisms that braid equally directed parallels, and the annuli with `N - 1` dots born along the
  components exist;
* there is a 2-handlebody of `T`, and for every such `W` the module `S₀(W)` is the direct sum of
  the subspaces `S₀(W; α)` spanned by the fillings of class `α`, and `H₂(W; ℤ) ≅ ℤᵐ` by the
  coordinates `κ` of the handle cores;
* for every `α` the summand `S₀(W; α)` is isomorphic, with its bigrading, to the colimit of the
  cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α`, each moved by `(1 - N)(|k⁺| + |k⁻|)` in quantum degree.

Catalogue: qt-thm-w-manolescuneithalath-homology-class-summands-of-t

First proved or stated (we believe): Manolescu, Neithalath (2020), Skein lasagna modules for 2-handlebodies.
See more: sullivan-zhang-kirby-belts-categorified p.25
See more: hrw-kirby-color-khovanov p.71
Convention: `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`, one existing; the parallels of a tube give the framing; the core of the `i`-th handle goes to `eᵢ`. -/
theorem skeinModule_classPiece_cabledHomology {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ (K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A}) {m : ℕ}
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∃! ρ, IsParallelAction K T k ρ) ∧
        ∀ i, ∃ (E : Diagram (fun b : Option Unit => b.elim (β := OrientedFramedLink (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) roundUnknot fun _ => cable T k)
            (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)))
          (x : K.1.space roundUnknot (0, (N : ℤ) - 1)), K.1.IsDot x ∧ E.IsDottedAnnulus T i) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      (iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        ∀ α : Fin m → ℤ, ∃ e : (⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule.classPiece o K.1 (κ.symm α),
          ∀ p y, (e y).1 ∈ SkeinModule.gradedPiece K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W) p ↔
            y ∈ LinearMap.range (DirectSum.lof ℂ (ℤ × ℤ) (fun q => cableColimit K T ∅ α q) p) :=
  sorry

/-- **Symmetric-group identifications and the cabled description of the whole module.**  For
`N ≥ 2` there is a lasagna algebra of functorial `gl_N` Khovanov–Rozansky homology over `ℂ`.  For
each such `K` the module of every compact oriented 4-manifold with empty boundary link is the
direct sum of the parts of the homology classes, and for each link framed by a tube `T`:
* every permutation of equally directed parallels of a cable is that of a geometric braid; the group
  `∏ᵢ (S_{k⁺ i} × S_{k⁻ i})` acts on the homology of the cable, and the cobordism `S¹ × b` of every
  geometric braid `b` that keeps the directions acts by the permutation of `b`; the annuli with
  `N - 1` dots born along the components exist;
* there is a 2-handlebody of `T`, and for every such `W` the coordinates `κ` of the handle cores
  identify `H₂(W; ℤ)` with `ℤᵐ`, and there are fillings by parallel cores of all multiplicities;
* the direct sum over `α ∈ ℤᵐ` of the colimits of the cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α` is
  isomorphic to `S₀(W)`, the summand at `α` going onto `S₀(W; α)` and the class of
  `v ∈ KhR_N(L(k⁺, k⁻))` to every filling by parallel cores with one input ball labelled `v`.

Catalogue: qt-thm-w-symmetric-group-identifications-in-the-cabled-kh

First proved or stated (we believe): Manolescu, Neithalath (2020), Skein lasagna modules for 2-handlebodies; Grigsby, Licata, Wehrli (2018), Annular Khovanov homology and knotted Schur–Weyl representations [symmetric-group action for N=2]; Gorsky, Wedrich (2019), Evaluations of annular Khovanov–Rozansky homology [all N, strands of one direction].
See more: sullivan-zhang-kirby-belts-categorified p.25
See more: hrw-kirby-color-khovanov p.71
Convention: `KhR_N` is any lasagna algebra with `FoamCat.IsFoamKhRAlgebra`, one existing; the parallels of a tube give the framing. -/
theorem skeinModule_equiv_cabledHomology {N : ℕ} (hN : 2 ≤ N) :
    (∃ A : Theory.{0} ℂ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ K : {A : Theory.{0} ℂ N // FoamCat.IsFoamKhRAlgebra A},
    (∀ (V : Type) [TopologicalSpace V] [T2Space V] [CompactSpace V]
      [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V]
      (o : Manifold.Orientation (𝓡∂ 4) V),
      iSupIndep (SkeinModule.classPiece o K.1) ∧ ⨆ α, SkeinModule.classPiece o K.1 α = ⊤) ∧
    ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L),
      (∀ k, (∀ σ : ∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i)),
          ∃ b : CableBraid k, ∀ i, b.perm i = σ i) ∧
        (∃! ρ, IsParallelAction K T k ρ ∧ ∀ b : CableBraid k, IsBraidMap K T b (ρ b.perm)) ∧
        ∀ i, ∃ (E : Diagram (fun b : Option Unit => b.elim (β := OrientedFramedLink (𝓡 3)
              (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) roundUnknot fun _ => cable T k)
            (cable T (k.1 + Pi.single i 1, k.2 + Pi.single i 1)))
          (x : K.1.space roundUnknot (0, (N : ℤ) - 1)), K.1.IsDot x ∧ E.IsDottedAnnulus T i) ∧
      (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
        (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
        (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W),
      IsHandleMaps o T g η →
      ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
        IsHandleCoordinates o g η T κ ∧
        (∀ k, ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k),
          IsCoreFilling g η T F) ∧
        ∃ Ψ : (⨁ α : Fin m → ℤ, ⨁ p, cableColimit K T ∅ α p) ≃ₗ[ℂ]
            SkeinModule K.1 o (OrientedFramedLink.empty (𝓡∂ 4) W),
          (∀ α, LinearMap.range (Ψ.toLinearMap.comp (DirectSum.lof ℂ (Fin m → ℤ)
              (fun β => ⨁ p, cableColimit K T ∅ β p) α)) =
            SkeinModule.classPiece o K.1 (κ.symm α)) ∧
          ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
            (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : K.1.space (cable T k) d)
            (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
            IsCoreFilling g η T F →
              Ψ (DirectSum.lof ℂ (Fin m → ℤ) (fun β => ⨁ p, cableColimit K T ∅ β p) α
                  (cableColimit.mk K T k (by simp) (fun i _ => hk i) d v)) =
                SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ :=
  sorry

end Lasagna
