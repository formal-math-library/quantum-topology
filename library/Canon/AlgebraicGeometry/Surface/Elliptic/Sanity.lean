import Canon.AlgebraicGeometry.Surface.Elliptic
import Mathlib.RingTheory.KrullDimension.Field

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X C : Scheme.{u}}

/-- The base of a nice `k`-scheme is integral (geometrically integral over the point `Spec k`). -/
theorem isIntegral_of_isNice (c : C ⟶ Spec (.of k)) (hc : c.IsNice) : IsIntegral C := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact GeometricallyIntegral.isIntegral_of_subsingleton c

/-- A nonempty open of an integral scheme contains its generic point. -/
theorem genericPoint_mem_of_nonempty [IsIntegral C] (U : C.Opens) (hU : (U : Set C).Nonempty) :
    genericPoint C ∈ U :=
  ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using hU)

/-- The one-point space `Spec k` has Krull dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]

/-- A nice `k`-scheme is nonempty. -/
theorem nonempty_of_isNice (f : X ⟶ Spec (.of k)) (hf : f.IsNice) : Nonempty X := by
  obtain ⟨x, -⟩ := f.surjective (IsLocalRing.closedPoint k)
  exact ⟨x⟩

variable [IsAlgClosed k]

/-- The generic fibre of an elliptic fibration is smooth over the function field `k(C)` and has
arithmetic genus `1`. -/
theorem IsEllipticFibration.genericFiber [IsIntegral C] {π : X ⟶ C} {c : C ⟶ Spec (.of k)}
    (h : π.IsEllipticFibration c) :
    letI : (π.fiber (genericPoint C)).Over (Spec (.of (C.residueField (genericPoint C)))) :=
      ⟨π.fiberToSpecResidueField _⟩
    Smooth (π.fiberToSpecResidueField (genericPoint C)) ∧
      Scheme.arithmeticGenus (C.residueField (genericPoint C)) (π.fiber (genericPoint C)) = 1 := by
  obtain ⟨-, -, -, -, U, hU, hfib⟩ := h
  obtain ⟨h₁, -, -, h₄⟩ := hfib _ (genericPoint_mem_of_nonempty U hU)
  exact ⟨h₁, h₄⟩

/-- The generic fibre of a quasi-elliptic fibration is not smooth over `k(C)` and has arithmetic
genus `1`. -/
theorem IsQuasiEllipticFibration.genericFiber [IsIntegral C] {π : X ⟶ C}
    {c : C ⟶ Spec (.of k)} (h : π.IsQuasiEllipticFibration c) :
    letI : (π.fiber (genericPoint C)).Over (Spec (.of (C.residueField (genericPoint C)))) :=
      ⟨π.fiberToSpecResidueField _⟩
    ¬ Smooth (π.fiberToSpecResidueField (genericPoint C)) ∧
      Scheme.arithmeticGenus (C.residueField (genericPoint C)) (π.fiber (genericPoint C)) = 1 := by
  obtain ⟨-, -, -, -, -, U, hU, hfib⟩ := h
  obtain ⟨h₁, -, -, h₄⟩ := hfib _ (genericPoint_mem_of_nonempty U hU)
  exact ⟨h₁, h₄⟩

/-- No fibration is both elliptic and quasi-elliptic: both control the generic fibre, which is
smooth for the one and singular for the other. -/
theorem IsEllipticFibration.not_isQuasiEllipticFibration {π : X ⟶ C} {c : C ⟶ Spec (.of k)}
    (h : π.IsEllipticFibration c) : ¬ π.IsQuasiEllipticFibration c := by
  intro h'
  have := isIntegral_of_isNice c h.2.2.1
  exact (h'.genericFiber).1 h.genericFiber.1

/-- The identity of the point `Spec k` is not an elliptic fibration: the point is not a surface. -/
theorem not_isEllipticFibration_id_spec_field :
    ¬ IsEllipticFibration (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := by
  rintro ⟨-, h, -⟩
  rw [topologicalKrullDim_spec_field] at h
  exact absurd h (by decide)

/-- Over `AlgebraicClosure ℚ`, of characteristic `0`, there is no quasi-elliptic fibration. -/
theorem not_isQuasiEllipticFibration_algebraicClosure_rat {X C : Scheme.{0}} (π : X ⟶ C)
    (c : C ⟶ Spec (.of (AlgebraicClosure ℚ))) : ¬ π.IsQuasiEllipticFibration c := by
  rintro ⟨hchar, -⟩
  rw [ringChar.eq_zero] at hchar
  omega

/-- An elliptic surface `f : X ⟶ Spec k` is nice: its fibration `π ≫ c` is `f` itself. -/
theorem IsEllipticSurface.isNice {f : X ⟶ Spec (.of k)} (h : IsEllipticSurface f) : f.IsNice := by
  obtain ⟨C, c, π, rfl, h⟩ := h
  exact h.1

/-- A quasi-elliptic surface `f : X ⟶ Spec k` is nice: its fibration `π ≫ c` is `f` itself. -/
theorem IsQuasiEllipticSurface.isNice {f : X ⟶ Spec (.of k)} (h : IsQuasiEllipticSurface f) :
    f.IsNice := by
  obtain ⟨C, c, π, rfl, h⟩ := h
  exact h.2.1

/-- The empty scheme is not an elliptic surface. -/
theorem not_isEllipticSurface_of_isEmpty [IsEmpty X] (f : X ⟶ Spec (.of k)) :
    ¬ IsEllipticSurface f := by
  rintro ⟨C, c, π, -, h⟩
  exact (nonempty_of_isNice _ h.1).elim isEmptyElim

/-- Over `AlgebraicClosure ℚ`, of characteristic `0`, no scheme is a quasi-elliptic surface. -/
theorem not_isQuasiEllipticSurface_algebraicClosure_rat {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (AlgebraicClosure ℚ))) : ¬ IsQuasiEllipticSurface f := by
  rintro ⟨C, c, π, -, h⟩
  exact not_isQuasiEllipticFibration_algebraicClosure_rat π c h

end AlgebraicGeometry.Scheme.Hom

