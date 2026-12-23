import Canon.AlgebraicGeometry.Curve.Genus
import Canon.AlgebraicGeometry.Surface.Minimal

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X C : Scheme.{u}}

/-- `π : X ⟶ C` is an elliptic fibration of the nice surface `X` over the nice curve
`c : C ⟶ Spec k` (`k` algebraically closed): over a nonempty open `U ⊆ C`, so all but finitely
many fibres, the fibre `X_y` is a smooth integral curve over `κ(y)` of arithmetic genus
`dim_κ(y) H¹(X_y, 𝒪) = 1`.

Original citation: Poonen, Rational Points on Varieties, §9.3.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, Corollary 5.2,
Definition 5.3.
Catalogue: nt-def-elliptic-surface. -/
def IsEllipticFibration [IsAlgClosed k] (π : X ⟶ C) (c : C ⟶ Spec (.of k)) : Prop :=
  (π ≫ c).IsNice ∧ topologicalKrullDim X = 2 ∧ c.IsNice ∧ topologicalKrullDim C = 1 ∧
    ∃ U : C.Opens, (U : Set C).Nonempty ∧ ∀ y ∈ U,
      letI : (π.fiber y).Over (Spec (.of (C.residueField y))) := ⟨π.fiberToSpecResidueField y⟩
      Smooth (π.fiberToSpecResidueField y) ∧ IsIntegral (π.fiber y) ∧
        topologicalKrullDim (π.fiber y) = 1 ∧
        Scheme.arithmeticGenus (C.residueField y) (π.fiber y) = 1

/-- `π : X ⟶ C` is a quasi-elliptic fibration of the nice surface `X` over the nice curve
`c : C ⟶ Spec k` (`k` algebraically closed of characteristic `2` or `3`): over a nonempty open
`U ⊆ C` the fibre `X_y` is a singular (not smooth over `κ(y)`) integral curve of arithmetic genus
`dim_κ(y) H¹(X_y, 𝒪) = 1`.

Original citation: Poonen, Rational Points on Varieties, §9.3.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, Corollary 5.2,
Definition 5.3.
Catalogue: nt-def-quasi-elliptic-surface. -/
def IsQuasiEllipticFibration [IsAlgClosed k] (π : X ⟶ C) (c : C ⟶ Spec (.of k)) : Prop :=
  (ringChar k = 2 ∨ ringChar k = 3) ∧ (π ≫ c).IsNice ∧ topologicalKrullDim X = 2 ∧ c.IsNice ∧
    topologicalKrullDim C = 1 ∧ ∃ U : C.Opens, (U : Set C).Nonempty ∧ ∀ y ∈ U,
      letI : (π.fiber y).Over (Spec (.of (C.residueField y))) := ⟨π.fiberToSpecResidueField y⟩
      ¬ Smooth (π.fiberToSpecResidueField y) ∧ IsIntegral (π.fiber y) ∧
        topologicalKrullDim (π.fiber y) = 1 ∧
        Scheme.arithmeticGenus (C.residueField y) (π.fiber y) = 1

/-- A `k`-scheme `f : X ⟶ Spec k` (`k` algebraically closed) is an elliptic surface: it is a nice
surface fibred by some `π : X ⟶ C` over a nice curve `c : C ⟶ Spec k`, with `π ≫ c = f`, such
that all but finitely many fibres are smooth curves of genus `1` (an elliptic fibration).

Original citation: Poonen, Rational Points on Varieties, §9.3.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, Corollary 5.2,
Definition 5.3.
Catalogue: nt-def-elliptic-surface. -/
def IsEllipticSurface [IsAlgClosed k] (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)) (π : X ⟶ C), π ≫ c = f ∧ π.IsEllipticFibration c

/-- A `k`-scheme `f : X ⟶ Spec k` (`k` algebraically closed of characteristic `2` or `3`) is a
quasi-elliptic surface: it is a nice surface fibred by some `π : X ⟶ C` over a nice curve
`c : C ⟶ Spec k`, with `π ≫ c = f`, into singular curves of arithmetic genus `1` (a quasi-elliptic
fibration).

Original citation: Poonen, Rational Points on Varieties, §9.3.2.3.
See more: Liedtke, Algebraic surfaces in positive characteristic, arXiv:0912.4291, Corollary 5.2,
Definition 5.3.
Catalogue: nt-def-quasi-elliptic-surface. -/
def IsQuasiEllipticSurface [IsAlgClosed k] (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)) (π : X ⟶ C), π ≫ c = f ∧
    π.IsQuasiEllipticFibration c

end AlgebraicGeometry.Scheme.Hom
