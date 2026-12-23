/-
The kernels of elementary tangles and their convolution: the statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Scan
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.AlgebraicGeometry.CautisKamnitzer.TwistKernels
import Canon.AlgebraicGeometry.EquivariantSheaf.Triangulated
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Kernels of tangle diagrams and their convolution

The kernels of caps, cups and crossings lie in the bounded derived categories of equivariant
coherent sheaves, and so do their convolutions.  Convolution is associative, and the transform of
the kernel of a diagram is the composite of the transforms of the kernels of its pieces.
-/

open CategoryTheory AlgebraicGeometry FurtherTheory EquivariantSheaf

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer).** The torus has the weights `2 j` and `2 j - 2` on the `j`-th
vectors of the two blocks, and the twist `{k}` raises weights by `k`.  The type of a crossing does
not change when both strands are reversed, and convolution of kernels is associative.  For the
kernel `G` of a cap there are kernels `G^L` and `G^R` with adjoint functors, and cones of the
morphisms `𝒪_Δ ⟶ G * G^L` and `G * G^R ⟶ 𝒪_Δ` inducing unit and counit.  So the four types of
crossings have kernels `T(1) = Cone{-1}`, `T(2) = Cone[-1]{1}`, `T(3) = T(1)[-2]{3}` and
`T(4) = T(2)[2]{-3}`.

For any such `T` every oriented diagram `D` has a kernel `K`, which gives an exact functor `Φ`.  The
kernels of a single cap, cup or crossing are the given ones and that of straight strands is `𝒪_Δ`;
for one diagram below another `K` is the convolution of their kernels and `Φ` the composite of their
functors.

Catalogue: qt-thm-w-cautiskamnitzer-kernels-for-elementary-tangles-a
Convention: `Y` is indexed by the number of points, which may be odd, and `N` bounds it on every line of the diagram; places count from zero.
First proved or stated (we believe): Cautis–Kamnitzer (2007), Knot homology via derived categories of coherent sheaves I. -/
theorem kernels_boundedCoherent_and_composition (N : ℕ) :
    let s : ℤ := -1
    let w : Fin 2 → ℤ := ![2, 0]
    let Y (a : {n // n ≤ N}) := chartDiagram a.2 (-2 * s) w
    let Kernel (a b : {n // n ≤ N}) : Type 1 := BoundedDerived ((Y a).prod (Y b))
    let Φ {a b : {n // n ≤ N}} (P : Kernel a b) : BoundedDerived (Y a) ⥤ BoundedDerived (Y b) :=
      transform P
    let τ (k : ℤ) {a b : {n // n ≤ N}} : Kernel a b ⥤ Kernel a b := twist (s * k)
    let AreCrossings (T : Fin 4 → ∀ {a b : {n // n ≤ N}} {k : ℕ},
        a.1 = k + 2 → b.1 = k + 2 → Fin (k + 1) → Kernel a b) : Prop :=
      ∀ (k : ℕ) (hk : k ≤ N) (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)),
        let G := TangleKernel.capKernel s w hk hk₂ rfl i
        let T (l : Fin 4) : Kernel ⟨k + 2, hk₂⟩ ⟨k + 2, hk₂⟩ := T l rfl rfl i
        (∃ C, IsUnitCone G C ∧ Nonempty (T 0 ≅ (τ (-1)).obj C)) ∧
        (∃ C, IsCounitCone G C ∧ Nonempty (T 1 ≅ (τ 1).obj (C⟦(-1 : ℤ)⟧))) ∧
        Nonempty (T 2 ≅ (τ 3).obj ((T 0)⟦(-2 : ℤ)⟧)) ∧
        Nonempty (T 3 ≅ (τ (-3)).obj ((T 1)⟦(2 : ℤ)⟧))
    (∀ x y o : Bool, crossingType (!x) (!y) o = crossingType x y o) ∧
    (∀ (a b c e : {n // n ≤ N}) (P : Kernel a b) (Q : Kernel b c) (R : Kernel c e),
      Nonempty (R * (Q * P) ≅ R * Q * P)) ∧
    (∃ T, AreCrossings T) ∧
    ∀ T, AreCrossings T →
      ∃ K : ∀ {u v : List Bool}, TangleDiagram u v → ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
          Kernel ⟨v.length, hv⟩ ⟨u.length, hu⟩,
        (∀ (u v : List Bool) (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N),
          (∀ h i, D.scan = [(.inl true, u.length, i.1)] →
            Nonempty (K D hv hu ≅ TangleKernel.capKernel s w hv hu h i)) ∧
          (∀ h i, D.scan = [(.inl false, v.length, i.1)] →
            Nonempty (K D hv hu ≅ TangleKernel.cupKernel s w hv hu h i)) ∧
          (∀ l k h h' (i : Fin (k + 1)), D.scan = [(.inr l, k + 2, i.1)] →
            Nonempty (K D hv hu ≅ T l h h' i)) ∧
          ∃ _ : (Φ (K D hv hu)).CommShift ℤ, (Φ (K D hv hu)).IsTriangulated) ∧
        (∀ (u : List Bool) (D : TangleDiagram u u) (hu : u.length ≤ N), D.scan = [] →
          Nonempty (K D hu hu ≅ TangleKernel.diagonalKernel s w hu)) ∧
        ∀ (u m v : List Bool) (D : TangleDiagram u m) (D' : TangleDiagram m v) (hv : v.length ≤ N)
            (hm : m.length ≤ N) (hu : u.length ≤ N), (D.stack D').width ≤ N →
          Nonempty (K (D.stack D') hv hu ≅ K D hm hu * K D' hv hm) ∧
          Nonempty (Φ (K (D.stack D') hv hu) ≅ Φ (K D' hv hm) ⋙ Φ (K D hm hu)) :=
  sorry

end CautisKamnitzer
