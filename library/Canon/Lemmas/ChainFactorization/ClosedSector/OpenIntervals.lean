/-
The homology of open field theories at several intervals.
-/
import Canon.ChainFactorization.OpenCategory.Discs
import Canon.ChainFactorization.TCFT
import Canon.ChainFactorization.TensorPower
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology

/-!
# Open field theories at several intervals

Over a field the homology of a field theory at a tensor product of two objects is the tensor
product of its homologies at the two objects. An object of `O^d_Λ` is the disjoint union of its
intervals, so the homology of an open theory at any object is determined by the homology at single
intervals.

* `ChainFactorization.ClosedSector.nonempty_homology_tensorObj_iso`: the homology at a tensor
  product.
* `ChainFactorization.ClosedSector.eq_foldr_tensorObj`: every object of `O^d_Λ` is the union of its
  intervals.
* `ChainFactorization.ClosedSector.nonempty_homology_cons_iso`,
  `ChainFactorization.ClosedSector.nonempty_homology_openObject_iso`: the homology of an open theory
  at several intervals.
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory DGSymmetricMonoidalCategory
open TheoryCalabiYau (openObject)

section FieldTheory

variable {K : Type u} [Field K] [CharZero K]
  {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B] {E : LeftModule.{u, u, u, u} K B}

/-- The value at `a` has the homology of its chain complex. -/
theorem hasHomology_valueComplex (a : B) :
    HasHomology E.toComplexFamily a (homologyComplex (valueComplex E a)).X :=
  (hasHomology_homology _ a).congr fun n =>
    (nonempty_valueComplex_homology_iso a n).map fun i => i.symm

/-- **The homology of a field theory at a tensor product** is the tensor product of its
homologies. -/
theorem nonempty_homology_tensorObj_iso (hE : IsHSplit E) (a b : B) (n : ℤ) :
    Nonempty ((valueComplex E (tensorObj a b)).homology n ≅ (HomologicalComplex.tensorObj
      (homologyComplex (valueComplex E a)) (homologyComplex (valueComplex E b))).X n) :=
  (nonempty_valueComplex_homology_iso _ n).elim fun i =>
    (((hasHomology_valueComplex a).pairing (hasHomology_valueComplex b)
      (fun hx hy => E.μ_mem hx hy) (hE a b)).nonempty_homology_iso n).map fun j => i ≪≫ j

end FieldTheory

section Union

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The union of two sequences of intervals is their concatenation. -/
theorem tensorObj_openObject (α β : List (L × L)) :
    tensorObj (openObject α : Open K d L) (openObject β) = openObject (α ++ β) :=
  ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
    (OpenClosed.boundary_eq (appendIso α β) (fun _ => rfl) fun _ => rfl))

end Union

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The sequence without intervals is the empty boundary type. -/
theorem openObject_nil : (openObject [] : Open K d L) = emptyOpen K d L :=
  ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
    (congrArg₂ (OpenClosedBoundary.mk 0 0) (funext fun i => i.elim0) (funext fun i => i.elim0)))

/-- A sequence of intervals is the union of its intervals. -/
theorem openObject_eq_foldr (α : List (L × L)) :
    (openObject α : Open K d L) =
      (α.map fun p => (openObject [p] : Open K d L)).foldr tensorObj (emptyOpen K d L) := by
  induction α with
  | nil => exact openObject_nil
  | cons p α ih => rw [List.map_cons, List.foldr_cons, ← ih, tensorObj_openObject]; rfl

/-- An object of `O^d_Λ` is the sequence of its intervals. -/
theorem openObject_ofFn (X : Open K d L) :
    openObject (List.ofFn fun i => (X.obj.boundary.src i, X.obj.boundary.tgt i)) = X := by
  let α := List.ofFn fun i => (X.obj.boundary.src i, X.obj.boundary.tgt i)
  let e : BoundaryIso (openBoundary α) X.obj.boundary :=
    { closed := finCongr X.property.symm
      intervals := finCongr List.length_ofFn
      src_eq := fun o => congrArg Prod.fst (List.get_ofFn _ o).symm
      tgt_eq := fun o => congrArg Prod.snd (List.get_ofFn _ o).symm }
  exact ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
    (OpenClosed.boundary_eq e (fun _ => rfl) fun _ => rfl))

/-- **Every object of `O^d_Λ` is the union of its intervals.** -/
theorem eq_foldr_tensorObj (X : Open K d L) :
    X = (List.ofFn fun i => (openObject [(X.obj.boundary.src i, X.obj.boundary.tgt i)] :
      Open K d L)).foldr tensorObj (emptyOpen K d L) := by
  conv_lhs => rw [← openObject_ofFn X, openObject_eq_foldr, List.map_ofFn]
  rfl

variable {Φ : OpenTCFT K d L}

/-- The homology of an open theory at an interval beside others is the tensor product of those at
the interval and at the others. -/
theorem nonempty_homology_cons_iso (p : L × L) (α : List (L × L)) (n : ℤ) :
    Nonempty ((valueComplex Φ.functor (openObject (p :: α))).homology n ≅
      (HomologicalComplex.tensorObj (homologyComplex (valueComplex Φ.functor (openObject [p])))
        (homologyComplex (valueComplex Φ.functor (openObject α)))).X n) :=
  tensorObj_openObject (K := K) (d := d) [p] α ▸
    nonempty_homology_tensorObj_iso Φ.property (openObject [p]) (openObject α) n

/-- Let an open theory have the homology of the ground field at the empty boundary type. Its value
at several intervals has the tensor product of the homologies at the single ones. -/
theorem hasHomology_openObject (hu : HasUnitHomology Φ.functor (emptyOpen K d L)) :
    ∀ α : List (L × L), HasHomology Φ.functor.toComplexFamily (openObject α)
      (α.foldr (fun p V => HomologicalComplex.tensorObj
        (homologyComplex (valueComplex Φ.functor (openObject [p]))) V)
          (HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ))).X
  | [] => by
    obtain ⟨x, hx, h⟩ := hu
    rw [openObject_nil]
    exact hasHomology_tensorUnit hx h
  | p :: α => by
    rw [← List.singleton_append, ← tensorObj_openObject]
    exact (hasHomology_valueComplex (openObject [p])).pairing (hasHomology_openObject hu α)
      (fun hx hy => Φ.functor.μ_mem hx hy) (Φ.property (openObject [p]) (openObject α))

/-- **The homology of an open theory at several intervals** is the tensor product of the homologies
at the single ones, if it is the ground field at the empty boundary type. -/
theorem nonempty_homology_openObject_iso (hu : HasUnitHomology Φ.functor (emptyOpen K d L))
    (α : List (L × L)) (n : ℤ) :
    Nonempty ((valueComplex Φ.functor (openObject α)).homology n ≅
      (α.foldr (fun p V => HomologicalComplex.tensorObj
        (homologyComplex (valueComplex Φ.functor (openObject [p]))) V)
          (HomologicalComplex.tensorUnit (ModuleCat.{u} K) (ComplexShape.down ℤ))).X n) :=
  (nonempty_valueComplex_homology_iso _ n).elim fun i =>
    ((hasHomology_openObject hu α).nonempty_homology_iso n).map fun j => i ≪≫ j

end ChainFactorization.ClosedSector
