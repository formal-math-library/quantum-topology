import Canon.Geometry.Manifold.Bordism.Local.Cut

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

namespace FEmb

variable (X : S.FEmb d)

/-- The functions `h, h' : ℜ(M) → ℝ` are fiberwise transversal at `x`: every pair
`(w, w') ∈ ℝ²` is `(dh_x v, dh'_x v)` for a `v` tangent to the fibre of `ℜ(p)` at `x`
(`dℜ(p)_x v = 0`). At a common zero of two height functions this says that the two cut
hypersurfaces meet transversally inside the fibre.
See more: Grady–Pavlov, Extended field theories are local, Definition 6.6.3.
Catalogue: qt-def-transversally-compatible-cuts. -/
def IsFiberwiseTransversalAt (h h' : X.redTotal → ℝ) (x : X.redTotal) : Prop :=
  ∀ w w' : ℝ, ∃ v : TangentSpace (𝓡 X.redTotal.dim) x,
    mfderiv (𝓡 X.redTotal.dim) (𝓡 X.redBase.dim) X.redProj x v = 0 ∧
      mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h x v = w ∧
      mfderiv (𝓡 X.redTotal.dim) 𝓘(ℝ, ℝ) h' x v = w'

variable {X}

/-- The cuts `C` and `C'` agree on the set `A`: `C_< ∩ A = C'_< ∩ A`, `C_= ∩ A = C'_= ∩ A`
and `C_> ∩ A = C'_> ∩ A`. All three parts are compared, not only the hypersurfaces `C_=`,
which do not see the side of the cut: a cut and its reversal have the same `C_=` but do not
agree on any neighbourhood of a point of `C_=`. Agreement on `A` passes to every subset of `A`,
so it is a condition on the germ of the pair along `A` once `A` is open.
See more: Grady–Pavlov, Extended field theories are local, Definition 6.6.3.
Catalogue: qt-def-transversally-compatible-cuts. -/
def Cut.EqOn (C C' : X.Cut) (A : Set X.redTotal) : Prop :=
  C.lt ∩ A = C'.lt ∩ A ∧ C.eq ∩ A = C'.eq ∩ A ∧ C.gt ∩ A = C'.gt ∩ A

/-- The cuts `C` and `C'` have the same germ at `b ∈ ℜ(U)`: they agree on `ℜ(p)⁻¹(B)` for some
neighbourhood `B` of `b`. Germs of cuts at `b` are the classes of this relation; a cut is a
representative of its germ, and a smaller representative is its restriction over a smaller `B`.
See more: Grady–Pavlov, Extended field theories are local, Definition 6.6.3.
Catalogue: qt-def-transversally-compatible-cuts. -/
def Cut.GermEqAt (C C' : X.Cut) (b : X.redBase) : Prop :=
  ∃ B ∈ 𝓝 b, C.EqOn C' (X.redProj ⁻¹' B)

/-- The cuts `C` and `C'` of `p : M → U` are transversally compatible at `b ∈ ℜ(U)` (as germs
at `b`): over some neighbourhood `B` of `b` there are opens `N'` and `O` of `ℜ(M)` covering
`ℜ(p)⁻¹(B)` such that `C` and `C'` agree on `O` (so `C = C'` near the complement of `N'`),
and, for some height functions `h` of `C` and `h'` of `C'`, at every common zero of `h` and
`h'` in `N' ∩ ℜ(p)⁻¹(B)` the cuts meet fiberwise transversally. Stated for every object of
`FEmb_d`, not only for the object `N → V × L` of Notation 6.5.1.
See more: Grady–Pavlov, Extended field theories are local, Definition 6.6.3.
Catalogue: qt-def-transversally-compatible-cuts. -/
def Cut.IsTransversallyCompatibleAt (C C' : X.Cut) (b : X.redBase) : Prop :=
  ∃ B ∈ 𝓝 b, ∃ N' O : Set X.redTotal, IsOpen N' ∧ IsOpen O ∧ X.redProj ⁻¹' B ⊆ N' ∪ O ∧
    C.EqOn C' O ∧ ∃ h h' : X.redTotal → ℝ, X.IsHeightFunctionFor h C.lt C.eq C.gt ∧
      X.IsHeightFunctionFor h' C'.lt C'.eq C'.gt ∧
      ∀ x ∈ N' ∩ X.redProj ⁻¹' B, h x = 0 → h' x = 0 → X.IsFiberwiseTransversalAt h h' x

end FEmb

end StructuredManifoldSite
