/-
Based cobordisms with a height and the laws of maps assigned to their handle classes.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Manifold.Morse

/-!
# Pieces of based cobordisms and maps of handle classes

A piece is a based cobordism with a height.  The indices of the critical points fall into the
three classes `{0, 1}`, `{2}` and `{3, 4}`; an ordered height has them below `1/3`, between and
above `2/3`, so it cuts a cobordism into a piece of each class.  `PieceMaps` collects what is asked
of maps of pieces of one class so that the composite of the three maps depends on the based
cobordism alone: they see heights only up to homotopy within the class, turn cuts within a class
into composites, agree on pieces without critical points, cancel births and can be exchanged.

## Main definitions

* `FloerAnalysis.Piece`, `Piece.HasIndices`, `Piece.IsOrdered`;
* `FloerAnalysis.Piece.IsIso`, `Piece.AreHomotopicIn`, `Piece.IsBirth`, `Piece.IsCut`;
* `FloerAnalysis.PieceMaps`: the laws.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

/-- A based cobordism with a real function. -/
structure Piece (X X' : BasedThreeManifold) where
  /-- The based cobordism. -/
  cob : BasedCobordism X X'
  /-- The function. -/
  fn : cob.bordism.carrier → ℝ

namespace Piece

variable {X X' X'' Y Y' : BasedThreeManifold}

/-- The function is a height: smooth, with values in the unit interval, zero exactly at the
incoming and one exactly at the outgoing end, and with all critical points interior and
non-degenerate. -/
structure IsHeight (P : Piece X X') : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ P.fn
  /-- The values lie in the unit interval. -/
  mem_Icc : ∀ x, P.fn x ∈ Icc (0 : ℝ) 1
  /-- Zero is taken at the incoming end. -/
  eq_zero_iff : ∀ x, P.fn x = 0 ↔ x ∈ range P.cob.bordism.inEnd
  /-- One is taken at the outgoing end. -/
  eq_one_iff : ∀ x, P.fn x = 1 ↔ x ∈ range P.cob.bordism.outEnd
  /-- The critical points are interior. -/
  isInteriorPoint : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → (𝓡∂ 4).IsInteriorPoint x
  /-- The critical points are non-degenerate. -/
  nondegenerate : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x →
    IsNondegenerateCriticalPointB (𝓡∂ 4) P.fn x

/-- The function is a height whose critical points all have their index in `s`. -/
def HasIndices (P : Piece X X') (s : Set ℕ) : Prop :=
  P.IsHeight ∧ ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → morseIndexB (𝓡∂ 4) P.fn x ∈ s

/-- The three classes of the index. -/
def block : Fin 3 → Set ℕ := ![{0, 1}, {2}, {3, 4}]

/-- The height has the critical values of index at most one below `1/3`, those of index two
between `1/3` and `2/3` and the others above `2/3`. -/
def IsOrdered (P : Piece X X') : Prop :=
  P.IsHeight ∧ ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x →
    (morseIndexB (𝓡∂ 4) P.fn x ≤ 1 → P.fn x < 1 / 3) ∧
    (morseIndexB (𝓡∂ 4) P.fn x = 2 → 1 / 3 < P.fn x ∧ P.fn x < 2 / 3) ∧
    (3 ≤ morseIndexB (𝓡∂ 4) P.fn x → 2 / 3 < P.fn x)

/-- A diffeomorphism of the pieces which extends the based diffeomorphisms `d` and `d'` of the
ends, carries the one function to the other and the class of the one arc to that of the other. -/
def IsIso (P : Piece X X') (P' : Piece Y Y') (d : BasedDiffeomorphism X Y)
    (d' : BasedDiffeomorphism X' Y') : Prop :=
  ∃ ψ : P.cob.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ P'.cob.bordism.carrier,
    P.cob.bordism.orientation.Preserves P'.cob.bordism.orientation ψ ∧
      (∀ x, ψ (P.cob.bordism.inEnd x) = P'.cob.bordism.inEnd (d x)) ∧
      (∀ y, ψ (P.cob.bordism.outEnd y) = P'.cob.bordism.outEnd (d' y)) ∧
      (∀ x, P'.fn (ψ x) = P.fn x) ∧
      ((⟨ψ, ψ.continuous⟩ : C(P.cob.bordism.carrier, P'.cob.bordism.carrier)).comp
        P.cob.arc.toContinuousMap).HomotopicRel P'.cob.arc.toContinuousMap {0, 1}

/-- Two functions on one based cobordism are joined by a smooth family of heights with the indices
in `s`. -/
def AreHomotopicIn (W : BasedCobordism X X') (s : Set ℕ) (f g : W.bordism.carrier → ℝ) : Prop :=
  ∃ H : ℝ → W.bordism.carrier → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) ∧ H 0 = f ∧ H 1 = g ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasIndices ⟨W, H t⟩ s

open HandleCalculus.BirthModel in
/-- In a chart in the interior `g` is `f` with a birth of indices `j` and `j + 1` inserted. -/
def IsBirth (W : BasedCobordism X X') (f g : W.bordism.carrier → ℝ) (j : ℕ) : Prop :=
  ∃ (a c : ℝ) (ψ : OpenPartialHomeomorph W.bordism.carrier (Space 3)),
    j ≤ 3 ∧ 0 < a ∧ ψ.source ⊆ (𝓡∂ 4).interior W.bordism.carrier ∧
      ContMDiffOn (𝓡∂ 4) (𝓡 4) ∞ ψ ψ.source ∧ ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ ψ.symm ψ.target ∧
      Metric.closedBall 0 128 ⊆ ψ.target ∧
      (∀ x ∈ ψ.source, f x = a * flat (Canon.morseSign j) (ψ x) + c) ∧
      (∀ x ∈ ψ.source, g x = a * height (Canon.morseSign j) 0 (ψ x) + c) ∧
      ∀ x ∉ ψ.source, g x = f x

/-- The piece `P` is *cut* into `Q₁` and `Q₂` at the value `v`: these are embedded onto the two
sides of the level with their functions increasingly reparametrised, the middle ends agree and
the arcs follow one another in the class of that of `P`. -/
def IsCut (P : Piece X X'') (Q₁ : Piece X X') (Q₂ : Piece X' X'') (v : ℝ) : Prop :=
  ∃ (j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier)
    (j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier) (φ₁ φ₂ : ℝ → ℝ)
    (a : Path (P.cob.bordism.inEnd X.basepoint) (j₁ (Q₁.cob.bordism.outEnd X'.basepoint)))
    (b : Path (j₁ (Q₁.cob.bordism.outEnd X'.basepoint)) (P.cob.bordism.outEnd X''.basepoint)),
    (ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ ∧ Injective j₁ ∧
      ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x)) ∧
    (ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ ∧ Injective j₂ ∧
      ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ x)) ∧
    (Q₁.cob.bordism.orientation.Preserves P.cob.bordism.orientation j₁ ∧
      Q₂.cob.bordism.orientation.Preserves P.cob.bordism.orientation j₂) ∧
    (range j₁ = {x | P.fn x ≤ v} ∧ range j₂ = {x | v ≤ P.fn x}) ∧
    ((∀ x, j₁ (Q₁.cob.bordism.inEnd x) = P.cob.bordism.inEnd x) ∧
      (∀ y, j₂ (Q₂.cob.bordism.outEnd y) = P.cob.bordism.outEnd y) ∧
      ∀ z, j₁ (Q₁.cob.bordism.outEnd z) = j₂ (Q₂.cob.bordism.inEnd z)) ∧
    (ContDiff ℝ ∞ φ₁ ∧ (∀ t, 0 < deriv φ₁ t) ∧ ∀ x, P.fn (j₁ x) = φ₁ (Q₁.fn x)) ∧
    (ContDiff ℝ ∞ φ₂ ∧ (∀ t, 0 < deriv φ₂ t) ∧ ∀ x, P.fn (j₂ x) = φ₂ (Q₂.fn x)) ∧
    (∀ t, a t = j₁ (Q₁.cob.arc t)) ∧ (∀ t, b t = j₂ (Q₂.cob.arc t)) ∧
    (a.trans b).Homotopic P.cob.arc

end Piece

open Piece

variable (R : Type*) [Semiring R] (M : BasedThreeManifold → Type*)
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)]

/-- Maps for the pieces of the three classes of the index with the laws which make the composite
along an ordered height an invariant of the based cobordism: they are natural, invariant under
homotopy and births within the class, multiplicative for cuts within the class, equal on pieces
without critical points and the identity on products; a cancelling pair of adjacent classes gives
the map of the piece without it, and pieces in the wrong order can be exchanged. -/
structure PieceMaps where
  /-- The map of a piece read in a class. -/
  map {X X' : BasedThreeManifold} : Fin 3 → Piece X X' → M X →ₗ[R] M X'
  /-- The map of a based diffeomorphism. -/
  push {X X' : BasedThreeManifold} : BasedDiffeomorphism X X' → M X →ₗ[R] M X'
  /-- The identity is carried to the identity. -/
  push_id {X : BasedThreeManifold} (d : BasedDiffeomorphism X X) :
    (∀ x, d x = x) → push d = LinearMap.id
  /-- Naturality. -/
  map_iso {X X' Y Y' : BasedThreeManifold} (k : Fin 3) (P : Piece X X') (P' : Piece Y Y')
    (d : BasedDiffeomorphism X Y) (d' : BasedDiffeomorphism X' Y') :
    P.IsIso P' d d' → P.HasIndices (block k) →
      (push d').comp (map k P) = (map k P').comp (push d)
  /-- Homotopy within the class. -/
  map_homotopy {X X' : BasedThreeManifold} (k : Fin 3) (W : BasedCobordism X X')
    (f g : W.bordism.carrier → ℝ) :
    AreHomotopicIn W (block k) f g → map k ⟨W, f⟩ = map k ⟨W, g⟩
  /-- A birth within the class. -/
  map_birth {X X' : BasedThreeManifold} (k : Fin 3) (W : BasedCobordism X X')
    (f g : W.bordism.carrier → ℝ) (j : ℕ) :
    Piece.HasIndices ⟨W, f⟩ (block k) → Piece.HasIndices ⟨W, g⟩ (block k) →
      Piece.IsBirth W f g j → map k ⟨W, f⟩ = map k ⟨W, g⟩
  /-- A cut within the class. -/
  map_cut {X X' X'' : BasedThreeManifold} (k : Fin 3) (P : Piece X X'') (Q₁ : Piece X X')
    (Q₂ : Piece X' X'') (v : ℝ) :
    P.HasIndices (block k) → Q₁.HasIndices (block k) → Q₂.HasIndices (block k) →
      P.IsCut Q₁ Q₂ v → map k P = (map k Q₂).comp (map k Q₁)
  /-- Without critical points the class does not matter. -/
  map_of_noCritical {X X' : BasedThreeManifold} (k l : Fin 3) (P : Piece X X') :
    P.HasIndices ∅ → map k P = map l P
  /-- The product with the coordinate of the interval. -/
  map_product (X : BasedThreeManifold) (k : Fin 3)
    (f : (BasedCobordism.product X).bordism.carrier → ℝ) :
    (∀ p : Icc (0 : ℝ) 1 × X.carrier, f p = p.1) →
      map k ⟨BasedCobordism.product X, f⟩ = LinearMap.id
  /-- A cancelling pair of adjacent classes. -/
  map_cancel {X X' X'' : BasedThreeManifold} (k : Fin 2) (W : BasedCobordism X X'')
    (f g : W.bordism.carrier → ℝ) (Q₁ : Piece X X') (Q₂ : Piece X' X'') (v : ℝ) :
    Piece.HasIndices ⟨W, f⟩ ∅ → Piece.IsBirth W f g (k + 1) → Piece.IsCut ⟨W, g⟩ Q₁ Q₂ v →
      Q₁.HasIndices {(k : ℕ) + 1} → Q₂.HasIndices {(k : ℕ) + 2} →
        (map k.succ Q₂).comp (map k.castSucc Q₁) = map 0 ⟨W, f⟩
  /-- Pieces without extrema in the wrong order can be exchanged. -/
  exists_swap {X X' X'' : BasedThreeManifold} (k l : Fin 3) (P : Piece X X'')
    (Q₁ : Piece X X') (Q₂ : Piece X' X'') (v : ℝ) :
    l < k → P.IsHeight → P.IsCut Q₁ Q₂ v → Q₁.HasIndices {(k : ℕ) + 1} →
      Q₂.HasIndices {(l : ℕ) + 1} →
        ∃ (g : P.cob.bordism.carrier → ℝ) (Y : BasedThreeManifold) (Q₁' : Piece X Y)
          (Q₂' : Piece Y X'') (v' : ℝ), Piece.IsHeight ⟨P.cob, g⟩ ∧
          Piece.IsCut ⟨P.cob, g⟩ Q₁' Q₂' v' ∧ Q₁'.HasIndices {(l : ℕ) + 1} ∧
          Q₂'.HasIndices {(k : ℕ) + 1} ∧
          (map k Q₂').comp (map l Q₁') = (map l Q₂).comp (map k Q₁)

end FloerAnalysis
