import Canon.CobordismLow.DimensionOne.Sanity
import Canon.CobordismLurie.AdjointCells
import Canon.HigherCat.Adjoints.Sanity
import Canon.Lemmas.CobordismLurie.AdjointCells.Delooping
import Canon.Lemmas.CobordismLurie.AdjointCells.LineExample
import Canon.Lemmas.CobordismLurie.AdjointCells.MonoidExample
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags

/-!
# Tests of adjoints given by cells

Having both adjoints at every 1-morphism is `HigherCat.AdmitsAdjoints 1`. In the double nerve of
a preordered monoid, a complete 2-fold Segal space when the order is antisymmetric and `1` is the
only unit, adjoints are read in the monoid: among the unbounded monotone self-maps of the natural
numbers every map has a left adjoint and the successor has no right adjoint, and with the order of
these maps reversed the successor has a right adjoint and no left adjoint.  Among the lines
graded by a monoid, where 2-morphisms are not determined by their ends, a unit and a counit exist
for any two lines and the adjoints of a line are its inverses: the triangle identities count.
In the delooping of all vector spaces, where the zero space with zero maps satisfies one of the
two identities with every space, a space has adjoints exactly when it is finite-dimensional.
-/

namespace CobordismLurie.AdjointCells

namespace Tests

universe u

open CategoryTheory Simplicial Opposite HigherCat

/-- Every 1-morphism has both adjoints exactly when adjoints for 1-morphisms are admitted. -/
theorem admitsAdjoints_iff {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) :
    AdmitsAdjoints 1 X ↔
      ∀ f : OneMorphism X, HasLeftAdjointCell X f ∧ HasRightAdjointCell X f :=
  Iff.rfl

/-- The left one of an adjoint pair has a right adjoint, the right one a left adjoint. -/
theorem of_isAdjointPair {N : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)} {l r : OneMorphism X}
    (h : AdmitsAdjoints.IsAdjointPair (X.cells 1) l r) :
    HasLeftAdjointCell X r ∧ HasRightAdjointCell X l :=
  ⟨⟨l, h⟩, r, h⟩

/-- The identity 1-morphism of an object has both adjoints. -/
theorem identity_hasAdjointCells {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1))
    (x : (((X.cells 1) _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    HasLeftAdjointCell X (degenerateSimplex (X.cells 1) 1 x) ∧
      HasRightAdjointCell X (degenerateSimplex (X.cells 1) 1 x) :=
  (of_isAdjointPair (isAdjointPair_degenerateSimplex x))

section Monoid

variable {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M]

/-- A left adjoint of `x` is a `y` with `1 ≤ y * x` and `x * y ≤ 1`. -/
theorem hasLeftAdjointCell_iff (x : M) :
    HasLeftAdjointCell (MonoidExample.space M) (MonoidExample.arrow x) ↔
      ∃ y, 1 ≤ y * x ∧ x * y ≤ 1 := by
  refine ⟨fun ⟨l, hl⟩ => ⟨MonoidExample.val l, ?_⟩, fun ⟨y, hy⟩ => ⟨MonoidExample.arrow y, ?_⟩⟩
  · simpa [MonoidExample.val_arrow] using (MonoidExample.isAdjointPair_iff _ _).1 hl
  · exact (MonoidExample.isAdjointPair_iff _ _).2 (by simpa [MonoidExample.val_arrow] using hy)

/-- A right adjoint of `x` is a `y` with `1 ≤ x * y` and `y * x ≤ 1`. -/
theorem hasRightAdjointCell_iff (x : M) :
    HasRightAdjointCell (MonoidExample.space M) (MonoidExample.arrow x) ↔
      ∃ y, 1 ≤ x * y ∧ y * x ≤ 1 := by
  refine ⟨fun ⟨r, hr⟩ => ⟨MonoidExample.val r, ?_⟩, fun ⟨y, hy⟩ => ⟨MonoidExample.arrow y, ?_⟩⟩
  · simpa [MonoidExample.val_arrow] using (MonoidExample.isAdjointPair_iff _ _).1 hr
  · exact (MonoidExample.isAdjointPair_iff _ _).2 (by simpa [MonoidExample.val_arrow] using hy)

end Monoid

/-- Among the unbounded monotone self-maps of the natural numbers every map has a left
adjoint. -/
theorem forall_hasLeftAdjointCell :
    ∀ f : OneMorphism (MonoidExample.space UnboundedEnd),
      HasLeftAdjointCell (MonoidExample.space UnboundedEnd) f :=
  MonoidExample.exists_left

/-- Among them the successor has no right adjoint. -/
theorem exists_not_hasRightAdjointCell :
    ∃ f : OneMorphism (MonoidExample.space UnboundedEnd),
      ¬ HasRightAdjointCell (MonoidExample.space UnboundedEnd) f :=
  ⟨_, MonoidExample.not_exists_right_succ⟩

/-- For an unbounded monotone map of the natural numbers a left adjoint is a lower adjoint of a
Galois connection, a right adjoint an upper one. -/
theorem galoisConnection_iff (x : UnboundedEnd) :
    (HasLeftAdjointCell (MonoidExample.space UnboundedEnd) (MonoidExample.arrow x) ↔
        ∃ l : UnboundedEnd, GaloisConnection l.toOrderHom x.toOrderHom) ∧
      (HasRightAdjointCell (MonoidExample.space UnboundedEnd) (MonoidExample.arrow x) ↔
        ∃ u : UnboundedEnd, GaloisConnection x.toOrderHom u.toOrderHom) :=
  ⟨(hasLeftAdjointCell_iff x).trans
      (exists_congr fun l => (UnboundedEnd.galoisConnection_iff l x).symm),
    (hasRightAdjointCell_iff x).trans
      (exists_congr fun u => (UnboundedEnd.galoisConnection_iff x u).symm)⟩

/-- These maps form a complete 2-fold Segal space in which some 1-morphism has a left adjoint
and no right adjoint. -/
theorem exists_left_not_right :
    IsCompleteNFoldSegal (MonoidExample.space UnboundedEnd) ∧
      ∃ f : OneMorphism (MonoidExample.space UnboundedEnd),
        HasLeftAdjointCell (MonoidExample.space UnboundedEnd) f ∧
          ¬ HasRightAdjointCell (MonoidExample.space UnboundedEnd) f :=
  ⟨isInftyNCategory_ofBisimplicial_monoidNerve UnboundedEnd (fun _ _ => UnboundedEnd.eq_of_le_of_le)
      (fun _ => UnboundedEnd.eq_one_of_isUnit),
    _, MonoidExample.exists_left _, MonoidExample.not_exists_right_succ⟩

/-- With the order of the same maps reversed the 2-morphisms turn round: in this complete 2-fold
Segal space the successor has a right adjoint and no left adjoint. -/
theorem exists_right_not_left :
    IsCompleteNFoldSegal (MonoidExample.space UnboundedEndᵒᵈ) ∧
      ∃ f : OneMorphism (MonoidExample.space UnboundedEndᵒᵈ),
        HasRightAdjointCell (MonoidExample.space UnboundedEndᵒᵈ) f ∧
          ¬ HasLeftAdjointCell (MonoidExample.space UnboundedEndᵒᵈ) f := by
  obtain ⟨y, hy⟩ := UnboundedEnd.exists_left_adjoint UnboundedEnd.succ
  refine ⟨isInftyNCategory_ofBisimplicial_monoidNerve UnboundedEndᵒᵈ
    (fun _ _ h h' => UnboundedEnd.eq_of_le_of_le h' h) (fun _ h => UnboundedEnd.eq_one_of_isUnit h),
    MonoidExample.arrow (OrderDual.toDual UnboundedEnd.succ),
    (hasRightAdjointCell_iff _).2 ⟨OrderDual.toDual y, hy.2, hy.1⟩, fun h => ?_⟩
  obtain ⟨z, h₁, h₂⟩ := (hasLeftAdjointCell_iff _).1 h
  exact UnboundedEnd.not_exists_right_adjoint_succ ⟨OrderDual.ofDual z, h₂, h₁⟩

/-- In the ordered group of integers every 1-morphism has both adjoints. -/
theorem int_hasAdjointCells (x : Multiplicative ℤ) :
    HasLeftAdjointCell (MonoidExample.space (Multiplicative ℤ)) (MonoidExample.arrow x) ∧
      HasRightAdjointCell (MonoidExample.space (Multiplicative ℤ)) (MonoidExample.arrow x) :=
  ⟨(hasLeftAdjointCell_iff x).2 ⟨x⁻¹, by simp, by simp⟩,
    (hasRightAdjointCell_iff x).2 ⟨x⁻¹, by simp, by simp⟩⟩

/-- In the ordered monoid of natural numbers, a complete 2-fold Segal space, `1` has neither. -/
theorem nat_one_hasNoAdjointCell :
    IsCompleteNFoldSegal (MonoidExample.space (Multiplicative ℕ)) ∧
      ¬ HasLeftAdjointCell (MonoidExample.space (Multiplicative ℕ))
          (MonoidExample.arrow (Multiplicative.ofAdd 1)) ∧
        ¬ HasRightAdjointCell (MonoidExample.space (Multiplicative ℕ))
          (MonoidExample.arrow (Multiplicative.ofAdd 1)) := by
  refine ⟨isInftyNCategory_ofBisimplicial_monoidNerve (Multiplicative ℕ) (fun _ _ => le_antisymm)
    (fun a ha => ha.eq_one), fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, -, hy⟩ := (hasLeftAdjointCell_iff _).1 h
    exact absurd (show 1 + y.toAdd ≤ 0 from hy) (by omega)
  · obtain ⟨y, -, hy⟩ := (hasRightAdjointCell_iff _).1 h
    exact absurd (show y.toAdd + 1 ≤ 0 from hy) (by omega)

section Lines

variable {A : Type u} [Monoid A]

/-- Among the lines graded by a monoid the line of degree `x` has a left adjoint exactly when
`x` is invertible, and has a right adjoint exactly when it is. -/
theorem hasAdjointCells_line_iff (x : A) :
    (HasLeftAdjointCell (LineExample.space A) (LineExample.arrow x) ↔ IsUnit x) ∧
      (HasRightAdjointCell (LineExample.space A) (LineExample.arrow x) ↔ IsUnit x) := by
  refine ⟨⟨fun ⟨l, hl⟩ => ?_, fun hx => ?_⟩, ⟨fun ⟨r, hr⟩ => ?_, fun hx => ?_⟩⟩
  · have h := (LineExample.isAdjointPair_iff _ _).1 hl
    rw [LineExample.val_arrow] at h
    exact isUnit_iff_exists.2 ⟨_, h.2, h.1⟩
  · obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.1 hx
    refine ⟨LineExample.arrow y, (LineExample.isAdjointPair_iff _ _).2 ?_⟩
    rw [LineExample.val_arrow, LineExample.val_arrow]
    exact ⟨hyx, hxy⟩
  · have h := (LineExample.isAdjointPair_iff _ _).1 hr
    rw [LineExample.val_arrow] at h
    exact isUnit_iff_exists.2 ⟨_, h.1, h.2⟩
  · obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.1 hx
    refine ⟨LineExample.arrow y, (LineExample.isAdjointPair_iff _ _).2 ?_⟩
    rw [LineExample.val_arrow, LineExample.val_arrow]
    exact ⟨hxy, hyx⟩

/-- For any two lines there are 2-morphisms with the ends of a unit and of a counit. -/
theorem exists_unit_counit_line (x y : A) :
    ∃ ω : (((LineExample.space A).cells 1 _⦋4⦌) _⦋0⦌) _⦋0⦌,
      edgeOf ((LineExample.space A).cells 1) ω 1 2 = LineExample.arrow x ∧
        edgeOf ((LineExample.space A).cells 1) ω 2 3 = LineExample.arrow y ∧
        (∃ η : HoArrow ((LineExample.space A).cells 1 _⦋1⦌),
          η.src = edgeOf ((LineExample.space A).cells 1) ω 1 1 ∧
            η.tgt = edgeOf ((LineExample.space A).cells 1) ω 1 3) ∧
        ∃ ε : HoArrow ((LineExample.space A).cells 1 _⦋1⦌),
          ε.src = edgeOf ((LineExample.space A).cells 1) ω 0 2 ∧
            ε.tgt = edgeOf ((LineExample.space A).cells 1) ω 2 2 :=
  LineExample.exists_unit_counit x y

/-- A unit and a counit without the triangle identities give no adjoint: among the lines graded
by the natural numbers they exist for the line of degree `1` and any line, and that line has
neither adjoint. -/
theorem nat_line_hasNoAdjointCell :
    ¬ HasLeftAdjointCell (LineExample.space (Multiplicative ℕ))
        (LineExample.arrow (Multiplicative.ofAdd 1)) ∧
      ¬ HasRightAdjointCell (LineExample.space (Multiplicative ℕ))
        (LineExample.arrow (Multiplicative.ofAdd 1)) := by
  have h : ¬ IsUnit (Multiplicative.ofAdd 1 : Multiplicative ℕ) := fun h =>
    absurd (congrArg Multiplicative.toAdd h.eq_one : (1 : ℕ) = 0) Nat.one_ne_zero
  exact ⟨fun h' => h ((hasAdjointCells_line_iff _).1.1 h'),
    fun h' => h ((hasAdjointCells_line_iff _).2.1 h')⟩

/-- Among the lines graded by the integers every 1-morphism has both adjoints. -/
theorem int_line_hasAdjointCells (f : OneMorphism (LineExample.space (Multiplicative ℤ))) :
    HasLeftAdjointCell (LineExample.space (Multiplicative ℤ)) f ∧
      HasRightAdjointCell (LineExample.space (Multiplicative ℤ)) f := by
  rw [← LineExample.arrow_val f]
  exact ⟨(hasAdjointCells_line_iff _).1.2 (Group.isUnit _),
    (hasAdjointCells_line_iff _).2.2 (Group.isUnit _)⟩

end Lines

/-- An invertible element of a preordered monoid gives a 1-morphism with both adjoints. -/
theorem hasAdjointCells_of_isUnit {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M]
    [MulRightMono M] {x : M} (hx : IsUnit x) :
    HasLeftAdjointCell (MonoidExample.space M) (MonoidExample.arrow x) ∧
      HasRightAdjointCell (MonoidExample.space M) (MonoidExample.arrow x) := by
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.1 hx
  exact ⟨(hasLeftAdjointCell_iff x).2 ⟨y, hyx.ge, hxy.le⟩,
    (hasRightAdjointCell_iff x).2 ⟨y, hxy.ge, hyx.le⟩⟩

section Vect

variable (K : Type u) [Field K]

/-- In the delooping of the vector spaces, where the tensor product composes 1-morphisms and
linear maps are the 2-morphisms, a space has a left adjoint exactly when it is finite-dimensional,
and has a right adjoint exactly when it is: both triangle identities are needed, as zero maps
satisfy one of them with the zero space. -/
theorem hasAdjointCells_vect_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    (HasLeftAdjointCell (deloopingSpace (vectGamma K)) (deloopingArrow (vectGamma K) x) ↔
        Module.Finite K (vectGamma.space K x)) ∧
      (HasRightAdjointCell (deloopingSpace (vectGamma K)) (deloopingArrow (vectGamma K) x) ↔
        Module.Finite K (vectGamma.space K x)) :=
  ⟨(DeloopingAdjoints.exists_left_iff (isSymmetricMonoidal_vectGamma K) x).trans
      (CobordismLow.isDualizable_vectGamma_iff K x),
    (DeloopingAdjoints.exists_right_iff (isSymmetricMonoidal_vectGamma K) x).trans
      (CobordismLow.isDualizable_vectGamma_iff K x)⟩

/-- The space of polynomials has neither adjoint and the plane has both. -/
theorem polynomial_hasNoAdjointCell :
    (¬ HasLeftAdjointCell (deloopingSpace (vectGamma K))
        (deloopingArrow (vectGamma K) (vectGamma.object K (ModuleCat.of K (Polynomial K)))) ∧
      ¬ HasRightAdjointCell (deloopingSpace (vectGamma K))
        (deloopingArrow (vectGamma K) (vectGamma.object K (ModuleCat.of K (Polynomial K))))) ∧
    HasLeftAdjointCell (deloopingSpace (vectGamma K))
        (deloopingArrow (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin 2 → K)))) ∧
      HasRightAdjointCell (deloopingSpace (vectGamma K))
        (deloopingArrow (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin 2 → K)))) :=
  ⟨⟨fun h => CobordismLow.not_isDualizable_vectGamma_object_polynomial K
      ((DeloopingAdjoints.exists_left_iff (isSymmetricMonoidal_vectGamma K) _).1 h),
    fun h => CobordismLow.not_isDualizable_vectGamma_object_polynomial K
      ((DeloopingAdjoints.exists_right_iff (isSymmetricMonoidal_vectGamma K) _).1 h)⟩,
    (DeloopingAdjoints.exists_left_iff (isSymmetricMonoidal_vectGamma K) _).2
      (CobordismLow.isDualizable_vectGamma_object_pi K 2),
    (DeloopingAdjoints.exists_right_iff (isSymmetricMonoidal_vectGamma K) _).2
      (CobordismLow.isDualizable_vectGamma_object_pi K 2)⟩

end Vect

end Tests

end CobordismLurie.AdjointCells
