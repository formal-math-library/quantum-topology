import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

/-!
# Weak equivalences of spectra level by level

A map of spectra is a weak equivalence when each of its levels is bijective on path components and
on all homotopy groups at all base points. So weak equivalences satisfy two out of three, contain
the isomorphisms and are closed under retracts.
-/

universe u v

open CategoryTheory DeltaGeneratedQuillen

namespace ComplementaryLemmas.SpectrumEquivalence

open CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- On the zeroth homotopy set at `x` a map does what it does on path components. -/
theorem pi0EquivZerothHomotopy_piMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (a : HomotopyGroup (Fin 0) X x) :
    HomotopyGroup.pi0EquivZerothHomotopy (piMap f (x := x) rfl 0 a) =
      pi0Map f (HomotopyGroup.pi0EquivZerothHomotopy a) := by
  induction a using Quotient.inductionOn'
  rfl

/-- A continuous map of nonempty spaces that is bijective on all homotopy sets at all base points
is bijective on path components. -/
theorem isPiBijective_of_forall_piMap {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {f : C(X, Y)}
    (h : ∀ (n : ℕ) (x : X), Function.Bijective (piMap f (x := x) rfl n)) : IsPiBijective f := by
  refine ⟨?_, h⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have e : pi0Map f = HomotopyGroup.pi0EquivZerothHomotopy ∘ piMap f (x := x) rfl 0 ∘
      HomotopyGroup.pi0EquivZerothHomotopy.symm := by
    funext a
    obtain ⟨a, rfl⟩ := (HomotopyGroup.pi0EquivZerothHomotopy (x := x)).surjective a
    simp [pi0EquivZerothHomotopy_piMap]
  rw [e]
  exact (Equiv.bijective _).comp ((h 0 x).comp (Equiv.bijective _))

/-- A map of spectra is a weak equivalence when each level is bijective on path components and on
all homotopy groups. -/
theorem isWeakEquivalence_iff {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) :
    Spectrum.IsWeakEquivalence f ↔ ∀ V, IsPiBijective (f.hom.map V) :=
  ⟨fun h V => have : Nonempty (X.obj.space V) := ⟨X.obj.base V⟩
    isPiBijective_of_forall_piMap fun n x => h V n x, fun h V n x => (h V).2 n x⟩

/-- Composites of weak equivalences are weak equivalences. -/
theorem IsWeakEquivalence.comp {X Y Z : Spectrum.{u, v} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Spectrum.IsWeakEquivalence f) (hg : Spectrum.IsWeakEquivalence g) :
    Spectrum.IsWeakEquivalence (f ≫ g) :=
  (isWeakEquivalence_iff _).2 fun V =>
    isPiBijective_comp ((isWeakEquivalence_iff f).1 hf V) ((isWeakEquivalence_iff g).1 hg V)

/-- If `g` and `g ∘ f` are weak equivalences, so is `f`. -/
theorem IsWeakEquivalence.of_postcomp {X Y Z : Spectrum.{u, v} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : Spectrum.IsWeakEquivalence g) (h : Spectrum.IsWeakEquivalence (f ≫ g)) :
    Spectrum.IsWeakEquivalence f :=
  (isWeakEquivalence_iff _).2 fun V =>
    isPiBijective_of_postcomp ((isWeakEquivalence_iff g).1 hg V) ((isWeakEquivalence_iff _).1 h V)

/-- If `f` and `g ∘ f` are weak equivalences, so is `g`. -/
theorem IsWeakEquivalence.of_precomp {X Y Z : Spectrum.{u, v} A} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Spectrum.IsWeakEquivalence f) (h : Spectrum.IsWeakEquivalence (f ≫ g)) :
    Spectrum.IsWeakEquivalence g :=
  (isWeakEquivalence_iff _).2 fun V =>
    isPiBijective_of_precomp ((isWeakEquivalence_iff f).1 hf V) ((isWeakEquivalence_iff _).1 h V)

/-- The identity is a weak equivalence. -/
theorem isWeakEquivalence_id (X : Spectrum.{u, v} A) : Spectrum.IsWeakEquivalence (𝟙 X) :=
  fun _ n x => (congrArg Function.Bijective (piMap_id x rfl n)).mpr Function.bijective_id

/-- A retract of a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_retract {X Y X' Y' : Spectrum.{u, v} A} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : RetractArrow f g) (hg : Spectrum.IsWeakEquivalence g) : Spectrum.IsWeakEquivalence f := by
  intro V n x
  have key : ∀ {P Q : Spectrum.{u, v} A} {a b : P ⟶ Q}, a = b → a.hom.map V = b.hom.map V :=
    fun e => by rw [e]
  exact bijective_piMap_of_retract (g := g.hom.map V) (h.i.left.hom.map V) (h.r.left.hom.map V)
    (h.i.right.hom.map V) (h.r.right.hom.map V) (key h.retract_left) (key h.retract_right)
    (key h.i_w) (key h.r_w) x n (hg V n _)

/-- An isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_of_isIso {X Y : Spectrum.{u, v} A} (f : X ⟶ Y) [IsIso f] :
    Spectrum.IsWeakEquivalence f :=
  isWeakEquivalence_of_retract
    { i := Arrow.homMk (𝟙 X) (inv f)
      r := Arrow.homMk (𝟙 X) f } (isWeakEquivalence_id X)

/-- The target of a weak equivalence has trivial homotopy groups at all points of all levels as
soon as the source has. -/
theorem subsingleton_homotopyGroup_of_isWeakEquivalence {X Y : Spectrum.{u, v} A} {f : X ⟶ Y}
    (hf : Spectrum.IsWeakEquivalence f)
    (hX : ∀ (V : A) (k : ℕ) (x : X.obj.space V),
      Subsingleton (HomotopyGroup (Fin k) (X.obj.space V) x))
    (V : A) (k : ℕ) (y : Y.obj.space V) :
    Subsingleton (HomotopyGroup (Fin k) (Y.obj.space V) y) := by
  obtain ⟨x, hx⟩ := ((isWeakEquivalence_iff f).1 hf V).1.2 (ZerothHomotopy.mk y)
  induction x using ZerothHomotopy.rec with
  | mk x => ?_
  obtain ⟨γ⟩ : Joined (f.hom.map V x) y :=
    Quotient.exact (s := pathSetoid _) (a := f.hom.map V x) (b := y) hx
  have h₁ : Subsingleton (HomotopyGroup (Fin k) (Y.obj.space V) (f.hom.map V x)) :=
    have := hX V k x
    (hf V k x).2.subsingleton
  exact (transportEquiv γ k).subsingleton

end ComplementaryLemmas.SpectrumEquivalence
