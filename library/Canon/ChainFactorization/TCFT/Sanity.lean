/-
Tests for open and open–closed topological conformal field theories.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.ChainFactorization.ChangeOfBranes
import Canon.ChainFactorization.TCFT
import Canon.ChainFactorization.CalabiYau.Extended.Sanity
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenIntervals
import Canon.Lemmas.ChainFactorization.ClosedSector.SeveralCircles
import Canon.Lemmas.ChainFactorization.ConstantTheory
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointFunctor
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension
import Canon.Lemmas.ChainFactorization.EmptyTheory
import Canon.Lemmas.ChainFactorization.EmptyTheoryCoefficients
import Canon.Lemmas.ChainFactorization.OnePointThickening
import Canon.Lemmas.ChainFactorization.OpenPresentation.CalabiYauTheory
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Units
import Canon.Lemmas.FurtherTheory.Costello.AlgebraModule
import Canon.Lemmas.FurtherTheory.Costello.UnitLaw

/-!
# Tests for open and open–closed theories

* circles have no open boundaries and add up under disjoint union, they are all the types without
  open boundaries and one circle is indecomposable; the empty type is neutral and the only
  idempotent;
* an open–closed theory restricts to an open one;
* the homology of an open theory at several intervals is the tensor product of those at the single
  ones, unless the theory is acyclic everywhere, as the zero functor is; an open theory whose value
  at the empty type is not acyclic has the homology of the ground field there;
* the homology at several circles of an open–closed theory is the tensor power of that at one;
* in every open theory a unit is neutral for the discs with two incoming intervals and kills the
  larger discs, as the relations between cells say;
* the functor of the commutative algebra `ℚ × ℚ` is no theory, open or open–closed, and theories of
  both kinds are split up to homology only;
* the theory of the category without morphisms is an example; without comparison maps it is none;
  in dimension zero a theory can be nonzero everywhere, and in dimension one the cohomology of a
  circle gives one with classes of degree `-1` at the intervals;
* in dimension zero and characteristic zero some open–closed theory has classes at every open
  boundary type, and the library's functors out of `OC^d_Λ` are linked to ours.
-/

noncomputable section

namespace ChainFactorization.TCFTTests

universe u

open CategoryTheory DGSymmetricMonoidalCategory
open scoped TensorProduct

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- An h-split dg functor `OC^d_Λ → B`, an open–closed theory with values in `B`, followed by an
h-split module on `B` is one of the open–closed theories defined here. -/
theorem exists_theory_restrict_openClosedTCFT {B : Type u} [Category.{u} B] [Preadditive B]
    [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
    (Ψ : CategoryTheory.OpenClosedTCFT K B (fun L : Type u => OpenClosed K d L))
    (M : LeftModule.{u, u, u, u} K B) (hM : IsHSplit M) :
    ∃ Φ : OpenClosedTCFT K d Ψ.Λ,
      Φ.functor = (restrict Ψ.toDGSymmetricMonoidalFunctor).obj M :=
  ⟨⟨_, IsHSplit.restrict Ψ.isHSplit hM⟩, rfl⟩

/-- Likewise for an h-split dg functor `O^d_Λ → B`. -/
theorem exists_theory_restrict_openTCFT {B : Type u} [Category.{u} B] [Preadditive B]
    [Linear K B] [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
    (Ψ : CategoryTheory.OpenTCFT K B (fun L : Type u => Open K d L))
    (M : LeftModule.{u, u, u, u} K B) (hM : IsHSplit M) :
    ∃ Φ : OpenTCFT K d Ψ.Λ, Φ.functor = (restrict Ψ.toDGSymmetricMonoidalFunctor).obj M :=
  ⟨⟨_, IsHSplit.restrict Ψ.isHSplit hM⟩, rfl⟩

/-- Conversely the identity of `OC^d_Λ` is such a functor, and composing a theory defined here with
it changes no value. -/
theorem openClosedTCFT_id_value :
    ∃ Ψ : CategoryTheory.OpenClosedTCFT K (OpenClosed K d L) (fun _ : Type u => OpenClosed K d L),
      ∀ (Φ : OpenClosedTCFT K d L) (X : OpenClosed K d L),
        ((restrict Ψ.toDGSymmetricMonoidalFunctor).obj Φ.functor).obj X = Φ.functor.obj X :=
  ⟨⟨L, DGSymmetricMonoidalFunctor.id K _, fun X Y => by
    show IsIso ((CategoryTheory.Quotient.functor
      (ChainDGCategory.zeroBoundaryRel (OpenClosed K d L))).map
      (𝟙 (⟨tensorObj X Y⟩ : ChainDGCategory.ZeroCycleCategory (OpenClosed K d L))))
    rw [CategoryTheory.Functor.map_id]; infer_instance⟩, fun _ _ => rfl⟩

omit [Field K] [CharZero K] in
/-- The circles have no open boundary, and are `C` closed ones. -/
theorem closedCircles_boundary (C : ℕ) :
    (closedCircles K d L C).boundary.numClosed = C ∧ (closedCircles K d L C).boundary.numOpen = 0 :=
  ⟨rfl, rfl⟩

/-- Disjoint union adds the numbers of circles. -/
theorem tensorObj_closedCircles (m n : ℕ) :
    tensorObj (R := K) (closedCircles K d L m) (closedCircles K d L n) =
      closedCircles K d L (m + n) := by
  refine congrArg (fun b => (⟨b⟩ : OpenClosed K d L)) ?_
  show (⟨m + n, 0 + 0, _, _⟩ : OpenClosedBoundary L) = ⟨m + n, 0, _, _⟩
  exact congrArg₂ (fun s t => (⟨m + n, 0, s, t⟩ : OpenClosedBoundary L))
    (funext fun i => i.elim0) (funext fun i => i.elim0)

/-- Circles are not open, the empty type is. -/
theorem hasNoClosed_circles (C : ℕ) :
    OpenClosed.hasNoClosed K d L (emptyOpen K d L).obj ∧
      ¬ OpenClosed.hasNoClosed K d L (closedCircles K d L (C + 1)) :=
  ⟨(emptyOpen K d L).property, Nat.succ_ne_zero C⟩

/-- The empty type has no boundaries at all and is the union of itself with itself. -/
theorem emptyOpen_boundary :
    (emptyOpen K d L).obj.boundary.numClosed = 0 ∧ (emptyOpen K d L).obj.boundary.numOpen = 0 ∧
      (tensorObj (R := K) (emptyOpen K d L) (emptyOpen K d L)).obj = (emptyOpen K d L).obj :=
  ⟨rfl, rfl, tensorObj_closedCircles K d L 0 0⟩

omit [Field K] [CharZero K] in
/-- The types without open boundaries are exactly the unions of circles. -/
theorem exists_closedCircles_iff (X : OpenClosed K d L) :
    (∃ C, closedCircles K d L C = X) ↔ X.boundary.numOpen = 0 := by
  refine ⟨fun ⟨C, e⟩ => e ▸ rfl, fun h => ⟨X.boundary.numClosed, ?_⟩⟩
  obtain ⟨⟨c, o, s, t⟩⟩ := X
  obtain rfl : o = 0 := h
  rw [funext fun i : Fin 0 => (i.elim0 : s i = Fin.elim0 i),
    funext fun i : Fin 0 => (i.elim0 : t i = Fin.elim0 i)]
  rfl

/-- One circle is indecomposable: in a union that is one circle, one of the two parts is empty. -/
theorem closedCircles_one_indecomposable (X Y : OpenClosed K d L)
    (h : tensorObj (R := K) X Y = closedCircles K d L 1) :
    (X.boundary.numClosed = 0 ∧ X.boundary.numOpen = 0) ∨
      (Y.boundary.numClosed = 0 ∧ Y.boundary.numOpen = 0) := by
  have hc : X.boundary.numClosed + Y.boundary.numClosed = 1 :=
    congrArg (fun Z => Z.boundary.numClosed) h
  have ho : X.boundary.numOpen + Y.boundary.numOpen = 0 :=
    congrArg (fun Z => Z.boundary.numOpen) h
  omega

/-- The empty type is the only open type that is its own union with itself. -/
theorem eq_emptyOpen_iff (X : Open K d L) :
    X = emptyOpen K d L ↔ (tensorObj (R := K) X X).obj = X.obj := by
  refine ⟨fun h => by rw [h]; exact tensorObj_closedCircles K d L 0 0, fun h => ?_⟩
  have ho : X.obj.boundary.numOpen + X.obj.boundary.numOpen = X.obj.boundary.numOpen :=
    congrArg (fun Z => Z.boundary.numOpen) h
  obtain ⟨C, hC⟩ := (exists_closedCircles_iff K d L X.obj).2 (by omega)
  obtain ⟨Y, hY⟩ := X
  obtain rfl : closedCircles K d L C = Y := hC
  obtain rfl : C = 0 := hY
  rfl

/-- An open–closed theory restricts to an open one. -/
theorem exists_openTCFT_restrict (Ψ : OpenClosedTCFT K d L) :
    ∃ Φ : OpenTCFT K d L, Φ.functor = (restrict (openInclusion K d L)).obj Ψ.functor :=
  ⟨(restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj Ψ, rfl⟩

/-- The grading of the zero module. -/
@[implicit_reducible] def zeroDecomposition :
    DirectSum.Decomposition (fun _ : ℤ => (⊤ : Submodule K (Fin 0 → K))) where
  decompose' := fun _ => 0
  left_inv := fun _ => Subsingleton.elim (α := (Fin 0 → K)) _ _
  right_inv := fun _ => DFinsupp.ext fun _ =>
    Subsingleton.elim (α := (⊤ : Submodule K (Fin 0 → K))) _ _

section Zero

variable (B : Type u) [Category.{u} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
  [DGSymmetricMonoidalCategory K B]

/-- The functor that is zero at every object. -/
def zeroFunctor : LeftModule.{u, u, u, u} K B where
  obj _ := ModuleCat.of K (Fin 0 → K)
  deg _ _ := ⊤
  decomposition _ := zeroDecomposition K
  d _ := 0
  d_mem _ := trivial
  d_d _ := rfl
  act := 0
  act_mem _ _ := trivial
  d_act _ _ := Subsingleton.elim (α := (Fin 0 → K)) _ _
  act_id _ := Subsingleton.elim (α := (Fin 0 → K)) _ _
  act_comp _ _ _ := Subsingleton.elim (α := (Fin 0 → K)) _ _
  μ _ _ := 0
  μ_mem _ _ := trivial
  d_μ _ _ := Subsingleton.elim (α := (Fin 0 → K)) _ _
  μ_act := by
    intros
    exact Subsingleton.elim (α := (Fin 0 → K)) _ _
  μ_assoc _ _ _ := Subsingleton.elim (α := (Fin 0 → K)) _ _
  μ_braiding _ _ := Subsingleton.elim (α := (Fin 0 → K)) _ _

/-- The zero functor is h-split. -/
theorem isHSplit_zeroFunctor : IsHSplit (zeroFunctor K B) := fun a a' => by
  refine ⟨TensorProduct.ext' fun x y => Subsingleton.elim (α := (Fin 0 → K)) _ _,
    fun x _ _ => ⟨0, ?_⟩,
    fun z _ => ⟨0, map_zero _, ⟨0, Subsingleton.elim (α := (Fin 0 → K)) _ _⟩⟩⟩
  have hz : Subsingleton ((zeroFunctor K B).obj a ⊗[K] (zeroFunctor K B).obj a') :=
    inferInstanceAs (Subsingleton ((Fin 0 → K) ⊗[K] (Fin 0 → K)))
  exact Subsingleton.elim _ _

/-- The zero functor is acyclic at every object. -/
theorem exactAt_zeroFunctor (X : B) : (valueComplex (zeroFunctor K B) X).ExactAt 0 :=
  ShortComplex.exact_of_isZero_X₂ _ (@ModuleCat.isZero_of_subsingleton K _ _
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := (Fin 0 → K)) _ _)⟩)

end Zero

/-- The zero functor is an open theory, acyclic at the empty type: a theory need not send the
empty type to the ground field. -/
theorem exists_openTCFT_acyclic_empty :
    ∃ Φ : OpenTCFT K d L, (valueComplex Φ.functor (emptyOpen K d L)).ExactAt 0 :=
  ⟨⟨zeroFunctor K _, isHSplit_zeroFunctor K _⟩, exactAt_zeroFunctor K _ _⟩

/-- It is an open–closed theory too, acyclic at the empty type. -/
theorem exists_openClosedTCFT_acyclic_empty :
    ∃ Φ : OpenClosedTCFT K d L, (valueComplex Φ.functor (closedCircles K d L 0)).ExactAt 0 :=
  ⟨⟨zeroFunctor K _, isHSplit_zeroFunctor K _⟩, exactAt_zeroFunctor K _ _⟩

/-- A theory that is not acyclic at the empty type has the homology of the ground field there. -/
theorem hasUnitHomology_of_not_acyclic (Φ : OpenTCFT K d L)
    (h : ¬ (valueComplex Φ.functor (emptyOpen K d L)).ExactAt 0) :
    HasUnitHomology Φ.functor (emptyOpen K d L) :=
  ClosedSector.exists_generator_of_not_exactAt Φ.property
    (ClosedSector.braiding_emptyOpen K d L) h

/-- **Several intervals.** The homology of an open theory at any number of intervals is the tensor
product of its homologies at the single intervals, unless all its values are acyclic. -/
theorem acyclic_or_homology_intervals (Φ : OpenTCFT K d L) :
    (∀ X, LinearMap.ker (Φ.functor.d X) = LinearMap.range (Φ.functor.d X)) ∨
      ∀ (α : List (L × L)) (n : ℤ),
        Nonempty ((valueComplex Φ.functor (TheoryCalabiYau.openObject α)).homology n ≅
          (α.foldr (fun p V => HomologicalComplex.tensorObj
            (homologyComplex (valueComplex Φ.functor (TheoryCalabiYau.openObject [p]))) V)
              (HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ))).X n) :=
  (FurtherTheory.Costello.openTCFT_acyclic_or_hasUnitHomology Φ).imp
    (fun h X => le_antisymm (h X) (LinearMap.range_le_ker_iff.2 (LinearMap.ext fun _ =>
      Φ.functor.d_d _)))
    fun h => ClosedSector.nonempty_homology_openObject_iso h

open TheoryCalabiYau in
/-- The small discs that gluing leaves at nodes act in every open theory as the relations between
cells say: a unit that enters a disc with two incoming intervals acts as the identity, and one that
enters a larger disc acts as zero. -/
theorem openTCFT_unit_laws (Φ : OpenTCFT K d L) (a b : L) :
    (∀ h x, Φ.functor.act (joinHom (.unit b) (.mult [a, b, b] (by simp)) [(a, b)] [] h) x = x) ∧
    (∀ h x, Φ.functor.act (joinHom (.unit a) (.mult [a, a, b] (by simp)) [] [(a, b)] h) x = x) ∧
    ∀ (M : List L) (hM : 4 ≤ M.length) (P R : List (L × L)) (h : (P ++ [(a, a)]) ++ R = arcs M),
      Φ.functor.act (joinHom (.unit a) (.mult M (by omega)) P R h) = 0 :=
  ⟨fun h x => (congrArg (Φ.functor.act · x) (joinHom_unit_right a b h)).trans (Φ.functor.act_id x),
    fun h x => (congrArg (Φ.functor.act · x) (joinHom_unit_left a b h)).trans (Φ.functor.act_id x),
    fun M hM P R h =>
      (congrArg Φ.functor.act (joinHom_unit_higher a M hM P R h)).trans (map_zero _)⟩

/-- Being h-split is an exact condition: of two functors with a quasi-isomorphism between them, one
is a theory if the other is. -/
theorem exists_openTCFT_iff_of_quasiIso {M N : LeftModule.{u, u, u, u} K (Open K d L)} (φ : M ⟶ N)
    (hφ : quasiIso φ) :
    (∃ Φ : OpenTCFT K d L, Φ.functor = M) ↔ ∃ Φ : OpenTCFT K d L, Φ.functor = N :=
  ⟨fun ⟨Φ, h⟩ => ⟨⟨N, DerivedExtension.isHSplit_of_quasiIso' hφ (h ▸ Φ.property)⟩, rfl⟩,
    fun ⟨Φ, h⟩ => ⟨⟨M, DerivedExtension.isHSplit_of_quasiIso hφ (h ▸ Φ.property)⟩, rfl⟩⟩

/-- The morphisms of theories with the branes `Λ` are those morphisms of theories with any branes
that keep the branes. -/
theorem nonempty_fibre_equiv (Φ Ψ : OpenTCFT K d L) :
    Nonempty ({g : (⟨L, Φ⟩ : OpenTCFTOverBranes K d) ⟶ ⟨L, Ψ⟩ // g.map = id} ≃ (Φ ⟶ Ψ)) := by
  let u : Ψ.obj ⟶ (restrict (Open.mapBranes (id : L → L))).obj Ψ.obj :=
    (𝟙 (⟨L, Ψ⟩ : OpenTCFTOverBranes K d) : OpenTCFTOverBranes.Hom _ _).hom
  let v : (restrict (Open.mapBranes (id : L → L))).obj Ψ.obj ⟶ Ψ.obj :=
    { app := fun _ => LinearMap.id
      app_mem := fun h => h
      d_app := fun _ => rfl
      app_act := fun a x => (u.app_act a x).symm
      app_μ := fun x y => (u.app_μ x y).symm }
  refine ⟨Equiv.symm
    { toFun := fun φ => ⟨⟨id, φ.hom ≫ u⟩, rfl⟩
      invFun := fun g => ObjectProperty.homMk
        ((g.2 ▸ g.1.hom : Φ.obj ⟶ (restrict (Open.mapBranes (id : L → L))).obj Ψ.obj) ≫ v)
      left_inv := fun φ => rfl
      right_inv := ?_ }⟩
  rintro ⟨⟨m, h⟩, rfl : m = id⟩
  rfl

/-- Over a field the homology of an open–closed theory at `C + 1` circles is the tensor power of
its homology at one circle. -/
theorem homology_closedCircles (Ψ : OpenClosedTCFT K d L) (C : ℕ) (n : ℤ) :
    Nonempty ((valueComplex Ψ.functor (closedCircles K d L (C + 1))).homology n ≅
      (chainTensorPower
        (homologyComplex (valueComplex Ψ.functor (closedCircles K d L 1))) (C + 1)).X n) := by
  have h₁ : ClosedSector.HasHomology Ψ.functor.toComplexFamily (closedCircles K d L 1)
      (homologyComplex (valueComplex Ψ.functor (closedCircles K d L 1))).X :=
    (ClosedSector.hasHomology_homology _ _).congr fun m =>
      (ClosedSector.nonempty_valueComplex_homology_iso _ m).map fun i => i.symm
  exact (ClosedSector.value_iso_chainTensorPower Ψ.property (c := closedCircles K d L)
    (ClosedSector.closedIso_of_boundaryIso (BoundaryIso.refl _))
    ClosedSector.closedIso_tensorObj_closedCircles h₁ (C + 1)
    fun h => absurd h (Nat.succ_ne_zero C)).1 n

/-- An example of an open–closed theory, for every dimension and set of branes: the theory of the
category without morphisms, the ground field at the empty boundary type and zero at every other. -/
theorem exists_openClosedTCFT :
    ∃ Φ : OpenClosedTCFT K d L,
      Nontrivial (Φ.functor.obj ((openInclusion K d L).obj (emptyOpen K d L))) ∧
      ∀ X : OpenClosed K d L, ¬ (X.boundary.numClosed = 0 ∧ X.boundary.numOpen = 0) →
        Subsingleton (Φ.functor.obj X) :=
  ⟨⟨EmptyTheory.functor K d L, EmptyTheory.isHSplit_functor K d L⟩,
    ⟨⟨⟨1, EmptyTheory.mem_values_of ⟨rfl, rfl⟩ _⟩, ⟨0, Submodule.zero_mem _⟩,
      fun h => one_ne_zero (α := K) (congrArg Subtype.val h)⟩⟩,
    fun _ h => ⟨fun x y => Subtype.ext ((EmptyTheory.eq_zero_of_not h x).trans
      (EmptyTheory.eq_zero_of_not h y).symm)⟩⟩

/-- An example of an open theory, by restriction: the ground field at the empty boundary type and
zero at every sum of intervals. -/
theorem exists_openTCFT :
    ∃ Φ : OpenTCFT K d L, Nontrivial (Φ.functor.obj (emptyOpen K d L)) ∧
      ∀ X : Open K d L, X.obj.boundary.numOpen ≠ 0 → Subsingleton (Φ.functor.obj X) := by
  obtain ⟨Ψ, h₁, h₂⟩ := exists_openClosedTCFT K d L
  exact ⟨(restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj Ψ, h₁,
    fun X hX => h₂ _ fun h => hX h.2⟩

/-- In dimension zero an open theory can be nonzero at every boundary type: the ground field at
each, as for the Frobenius algebra `K`. -/
theorem exists_openTCFT_nowhere_zero :
    ∃ Φ : OpenTCFT K 0 L, ∀ X : Open K 0 L, Nontrivial (Φ.functor.obj X) :=
  ⟨constantOpenTheory K L, fun _ => inferInstanceAs (Nontrivial K)⟩

/-- There is an open–closed theory of dimension zero that vanishes at no open boundary type: the
derived extension of the theory of the ground field has a class that is no boundary at each. -/
theorem exists_openClosedTCFT_nowhere_zero_open :
    ∃ Ψ : OpenClosedTCFT K 0 L, ∀ X : Open K 0 L,
      ∃ y : Ψ.functor.obj ((openInclusion K 0 L).obj X),
        Ψ.functor.d _ y = 0 ∧
          y ∉ LinearMap.range (Ψ.functor.d ((openInclusion K 0 L).obj X)) := by
  obtain ⟨⟨P, p, E, η, h⟩, hall⟩ :=
    DerivedExtension.exists_isHomotopyInitial_openInclusion (constantOpenTheory K L)
  obtain ⟨-, hE, hp, hη, -⟩ := hall P p E η h
  refine ⟨⟨E, hE⟩, fun X => ?_⟩
  obtain ⟨pd, -, ps⟩ := hp X
  obtain ⟨ηd, ηi, -⟩ := hη X
  obtain ⟨x, hx, w, hw⟩ := ps (1 : K) rfl
  have h1 : p.app X x = (1 : K) := (sub_eq_zero.1 hw.symm).symm
  refine ⟨η.app X x, ((LinearMap.congr_fun ηd x).symm.trans ?_), fun hy => ?_⟩
  · exact (congrArg (η.app X) hx).trans (map_zero _)
  · obtain ⟨v, rfl⟩ := ηi x hx hy
    exact one_ne_zero (α := K) (h1.symm.trans (LinearMap.congr_fun pd v))

/-- The functor of that example with all comparison maps zero. -/
def noComparison : LeftModule.{u, u, u, u} K (Open K d L) :=
  { (restrict (openInclusion K d L)).obj (EmptyTheory.functor K d L) with
    μ := fun _ _ => 0
    μ_mem := fun _ _ => Submodule.zero_mem _
    d_μ := fun _ _ => by simp
    μ_act := fun _ _ _ _ => by simp
    μ_assoc := fun _ _ _ => by simp
    μ_braiding := fun _ _ => by simp }

/-- Unital without being h-split is not enough: it is no open theory. -/
theorem noComparison_no_theory :
    HasUnitHomology (noComparison K d L) (emptyOpen K d L) ∧
      ¬ ∃ Φ : OpenTCFT K d L, Φ.functor = noComparison K d L := by
  refine ⟨EmptyTheory.hasUnitHomology_functor K d L, fun ⟨Φ, e⟩ => ?_⟩
  obtain ⟨-, -, hsurj⟩ := (e ▸ Φ.property : IsHSplit (noComparison K d L)) (emptyOpen K d L)
    (emptyOpen K d L)
  obtain ⟨x, -, y, hy⟩ := hsurj (⟨1, EmptyTheory.mem_values_of (EmptyTheory.isBare_tensorObj.2
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) 1⟩) rfl
  have hy' : (0 : K) = 1 - 0 := congrArg Subtype.val hy
  exact zero_ne_one (hy'.trans (sub_zero 1))

/-- The same on all boundary types. -/
def noComparisonOpenClosed : LeftModule.{u, u, u, u} K (OpenClosed K d L) :=
  { EmptyTheory.functor K d L with
    μ := fun _ _ => 0
    μ_mem := fun _ _ => Submodule.zero_mem _
    d_μ := fun _ _ => by simp
    μ_act := fun _ _ _ _ => by simp
    μ_assoc := fun _ _ _ => by simp
    μ_braiding := fun _ _ => by simp }

/-- It is no open–closed theory either. -/
theorem noComparisonOpenClosed_no_theory :
    HasUnitHomology (noComparisonOpenClosed K d L)
        ((openInclusion K d L).obj (emptyOpen K d L)) ∧
      ¬ ∃ Φ : OpenClosedTCFT K d L, Φ.functor = noComparisonOpenClosed K d L := by
  refine ⟨EmptyTheory.hasUnitHomology_functor K d L, fun ⟨Φ, e⟩ => ?_⟩
  obtain ⟨-, -, hsurj⟩ := (e ▸ Φ.property : IsHSplit (noComparisonOpenClosed K d L))
    (closedCircles K d L 0) (closedCircles K d L 0)
  obtain ⟨x, -, y, hy⟩ := hsurj (⟨1, EmptyTheory.mem_values_of (EmptyTheory.isBare_tensorObj.2
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) 1⟩) rfl
  have hy' : (0 : K) = 1 - 0 := congrArg Subtype.val hy
  exact zero_ne_one (hy'.trans (sub_zero 1))

/-- The empty type is neutral for disjoint union. -/
theorem emptyOpen_neutral (X : OpenClosed K d L) :
    Nonempty (tensorObj (R := K) ((openInclusion K d L).obj (emptyOpen K d L)) X ≅ X) :=
  ⟨OpenClosed.relabelIso
    { closed := finCongr (Nat.zero_add _)
      intervals := finCongr (Nat.zero_add _)
      src_eq := fun o => by
        induction o using Fin.addCases with
        | left i => exact i.elim0
        | right i =>
          exact (congrArg X.boundary.src (Fin.ext (Nat.zero_add _))).trans
            (Fin.append_right (Fin.elim0 : Fin 0 → L) X.boundary.src i).symm
      tgt_eq := fun o => by
        induction o using Fin.addCases with
        | left i => exact i.elim0
        | right i =>
          exact (congrArg X.boundary.tgt (Fin.ext (Nat.zero_add _))).trans
            (Fin.append_right (Fin.elim0 : Fin 0 → L) X.boundary.tgt i).symm }⟩

section PointCount

/-- A commutative algebra is a symmetric monoidal functor on `O^0_Λ`, the multiplication being the
comparison map.  That of `ℚ × ℚ` is no theory: the multiplication is not injective. -/
theorem prodAlgebra_no_openTCFT (L : Type) :
    ¬ ∃ Φ : OpenTCFT ℚ 0 L,
      Φ.functor = (restrict (pointFunctor L)).obj (OnePoint.ofAlgebra (ℚ × ℚ)) := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  obtain ⟨-, hi, -⟩ := hM (emptyOpen ℚ 0 L) (emptyOpen ℚ 0 L)
  have hd : tensorD ((restrict (pointFunctor L)).obj
      (OnePoint.ofAlgebra (ℚ × ℚ))).toComplexFamily ((restrict (pointFunctor L)).obj
      (OnePoint.ofAlgebra (ℚ × ℚ))).toComplexFamily (emptyOpen ℚ 0 L) (emptyOpen ℚ 0 L) = 0 := by
    show TensorProduct.map 0 LinearMap.id + TensorProduct.map _ 0 = 0
    rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  rw [hd] at hi
  obtain ⟨y, hy⟩ := hi (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) rfl ⟨0, by
    show (0 : ℚ × ℚ) = (1 : ℚ) • (((1, 0) : ℚ × ℚ) * (0, 1))
    ext <;> simp⟩
  have hy : (0 : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = ((1, 0) : ℚ × ℚ) ⊗ₜ ((0, 1) : ℚ × ℚ) := hy
  have k := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.snd ℚ ℚ ℚ))) hy
  simp at k

/-- A theory is split up to homology only: at the empty boundary type the comparison map of some
open theory is not bijective. -/
theorem exists_openTCFT_not_split (L : Type) :
    ∃ Φ : OpenTCFT ℚ 0 L, ¬ Function.Bijective
      (Φ.functor.μ (emptyOpen ℚ 0 L) (emptyOpen ℚ 0 L)) := by
  refine ⟨⟨(restrict (pointFunctor L)).obj OnePoint.thick,
    IsHSplit.restrict (isHSplit_pointFunctor L) OnePoint.isHSplit_thick⟩, fun h => ?_⟩
  have key : OnePoint.tripleMul ((0, 0, 1) : OnePoint.Triple) ((0, 0, 1) : OnePoint.Triple) =
      0 := by
    ext <;> simp [OnePoint.tripleMul]
  have h0 : (((0, 0, 1) : OnePoint.Triple) ⊗ₜ[ℚ] ((0, 0, 1) : OnePoint.Triple)) = 0 := by
    refine h.1 (Eq.trans ?_ (map_zero _).symm)
    show (1 : ℚ) • OnePoint.tripleMul ((0, 0, 1) : OnePoint.Triple)
      ((0, 0, 1) : OnePoint.Triple) = 0
    rw [key, smul_zero]
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
    ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))))) h0
  simp at h1

/-- An open–closed theory is split up to homology only as well, in every dimension: the ground
field, thickened by a contractible ideal, at the empty boundary type. -/
theorem exists_openClosedTCFT_not_split (d : ℤ) (L : Type) :
    ∃ Φ : OpenClosedTCFT ℚ d L, ¬ Function.Bijective
      (Φ.functor.μ (closedCircles ℚ d L 0) (closedCircles ℚ d L 0)) := by
  refine ⟨⟨EmptyTheory.withValues OnePoint.thick d L, EmptyTheory.isHSplit_withValues_thick⟩,
    fun h => ?_⟩
  let e : EmptyTheory.valuesIn OnePoint.thick (closedCircles ℚ d L 0) :=
    ⟨((0, 0, 1) : OnePoint.Triple), .inl ⟨rfl, rfl⟩⟩
  have key : OnePoint.tripleMul ((0, 0, 1) : OnePoint.Triple) ((0, 0, 1) : OnePoint.Triple) =
      0 := by
    ext <;> simp [OnePoint.tripleMul]
  have h0 : e ⊗ₜ[ℚ] e = 0 := h.1 ((Subtype.ext key).trans (map_zero _).symm)
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    ((LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)) ∘ₗ
      (EmptyTheory.valuesIn OnePoint.thick (closedCircles ℚ d L 0)).subtype)
    ((LinearMap.snd ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ (ℚ × ℚ)) ∘ₗ
      (EmptyTheory.valuesIn OnePoint.thick (closedCircles ℚ d L 0)).subtype))) h0
  exact one_ne_zero (α := ℚ) ((mul_one (1 : ℚ)).symm.trans (h1.trans (map_zero _)))

/-- The commutative algebra `ℚ × ℚ` at the empty boundary type gives no open–closed theory. -/
theorem prodAlgebra_no_openClosedTCFT (d : ℤ) (L : Type) :
    ¬ ∃ Φ : OpenClosedTCFT ℚ d L,
      Φ.functor = EmptyTheory.withValues (OnePoint.ofAlgebra (ℚ × ℚ)) d L := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  obtain ⟨-, hi, -⟩ := hM (closedCircles ℚ d L 0) (closedCircles ℚ d L 0)
  let V := EmptyTheory.valuesIn (OnePoint.ofAlgebra (ℚ × ℚ)) (closedCircles ℚ d L 0)
  let e₁ : V := ⟨((1, 0) : ℚ × ℚ), .inl ⟨rfl, rfl⟩⟩
  let e₂ : V := ⟨((0, 1) : ℚ × ℚ), .inl ⟨rfl, rfl⟩⟩
  have h0 : (EmptyTheory.withValues (OnePoint.ofAlgebra (ℚ × ℚ)) d L).d (closedCircles ℚ d L 0) =
      0 := LinearMap.ext fun x => Subtype.ext rfl
  have hd : tensorD (EmptyTheory.withValues (OnePoint.ofAlgebra (ℚ × ℚ)) d L).toComplexFamily
      (EmptyTheory.withValues (OnePoint.ofAlgebra (ℚ × ℚ)) d L).toComplexFamily
      (closedCircles ℚ d L 0) (closedCircles ℚ d L 0) = 0 := by
    rw [tensorD, h0, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  rw [hd] at hi
  obtain ⟨y, hy⟩ := hi (e₁ ⊗ₜ[ℚ] e₂) rfl ⟨0, Subtype.ext
    (by ext <;> simp : (0 : ℚ × ℚ) = ((1, 0) : ℚ × ℚ) * (0, 1))⟩
  have k := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (LinearMap.fst ℚ ℚ ℚ ∘ₗ V.subtype) (LinearMap.snd ℚ ℚ ℚ ∘ₗ V.subtype))) hy
  exact zero_ne_one (α := ℚ) ((map_zero _).symm.trans (k.trans (mul_one (1 : ℚ))))

end PointCount

section Circle

open CategoryTheory ChainDGCategory CircleCohomology ExtendedSanity

variable (K : Type u) [Field K] [CharZero K] {L : Type u}

/-- A sequence of intervals as an open boundary type. -/
def intervalsType (d : ℤ) (α : List (L × L)) : Open K d L := ⟨⟨openBoundary α⟩, rfl⟩

omit [CharZero K] in
/-- Relabelling along an equality kills nothing. -/
private theorem perm_ofEq_ne_zero {α β : List (L × L)} (h : α = β)
    {x : (circle K L).obj α} (hx : x ≠ 0) : (circle K L).perm (IntervalPerm.ofEq h) x ≠ 0 := by
  subst h
  rwa [(circle K L).perm_ofEq_self]

omit [CharZero K] in
/-- The cell pairing two intervals takes the generator at the first to a class that is no zero. -/
private theorem valueChains_pairing_ne_zero (a b : L) :
    valueChains (circle K L) rfl rfl
        (chainClass K 1 ((Disc.pairing a b).cellBeside []))
        ((circle K L).perm
          (IntervalPerm.ofEq (openIntervals_openBoundary ([] ++ (Disc.pairing a b).source)).symm)
          (ExteriorAlgebra.ι K (gen K [(a, b), (b, a)] 0))) ≠ 0 := by
  erw [valueChains_cellBeside]
  erw [circle_pairing K a b]
  rw [show (Disc.pairing a b).weight = 1 from rfl, one_smul]
  exact perm_ofEq_ne_zero K _ (one_ne_zero (α := Value K ([] : List (L × L))))

/-- In dimension one there is an open theory, that of the cohomology of a circle, with a cycle of
degree `-1` at every interval, so neither zero nor the ground field there; the disc pairing two
intervals, of degree one, does not act by zero on the classes of degree `-1`. -/
theorem exists_openTCFT_dim_one :
    ∃ Φ : OpenTCFT K 1 L, ∀ a b : L,
      (∃ x : Φ.functor.obj (intervalsType K 1 [(a, b)]),
        x ∈ Φ.functor.deg (intervalsType K 1 [(a, b)]) (-1) ∧ x ≠ 0 ∧ Φ.functor.d _ x = 0) ∧
      ∃ φ : intervalsType K 1 [(a, b), (b, a)] ⟶ intervalsType K 1 [],
        φ ∈ homDeg (R := K) _ _ 1 ∧
          ∃ x ∈ Φ.functor.deg (intervalsType K 1 [(a, b), (b, a)]) (-1), Φ.functor.act φ x ≠ 0 := by
  refine ⟨(calabiYauToOpenTCFT K 1 L).obj (circle K L), fun a b => ⟨?_, ?_⟩⟩
  · have h := openIntervals_openBoundary [(a, b)]
    show ∃ x : (circle K L).obj (openIntervals (openBoundary [(a, b)])), _ ∧ _ ∧ _
    exact ⟨(circle K L).perm (IntervalPerm.ofEq h.symm) (ExteriorAlgebra.ι K (gen K [(a, b)] 0)),
      (circle K L).perm_mem _ (circle_gen_mem K (a, b)),
      perm_ofEq_ne_zero K _ (circle_gen_ne_zero (K := K) (a, b)), rfl⟩
  · refine ⟨(fullHom (R := K) _ _ _).symm (chainClass K 1 ((Disc.pairing a b).cellBeside [])),
      ?_, ?_⟩
    · have e : ((Disc.pairing a b).cellBeside []).degree 1 = 1 :=
        (Disc.degree_cellBeside [] _ 1).trans rfl
      have h := chainClass_mem (K := K) (d := 1) ((Disc.pairing a b).cellBeside [])
      rw [e] at h
      exact h
    · exact ⟨_, (circle K L).perm_mem _ (mem_degree_of_mem (k := 1) (by
          show _ ∈ LinearMap.range (ExteriorAlgebra.ι K) ^ 1
          rw [pow_one]; exact ⟨_, rfl⟩)), valueChains_pairing_ne_zero K a b⟩

end Circle

end ChainFactorization.TCFTTests

end
