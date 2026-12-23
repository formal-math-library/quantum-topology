/-
Maps to a sphere with a lower-dimensional image have signature zero.
-/
import Canon.Lemmas.ComplementaryLemmas.FibreSignature.LowerDimensional
import Canon.Lemmas.SimplicialComplex.PointManifold

/-!
# Maps with empty fibres

An empty fibre is an oriented rational homology manifold of every dimension, and its signature is
zero.  Hence the signature of a map to `Σʳ` with a lower-dimensional image, such as a constant map
when `r ≥ 1`, is zero (`ComplementaryLemmas.signature_eq_zero_of_isLowerDimensional_range`).
-/

open AlgebraicTopology Geometry

namespace ComplementaryLemmas

section Empty

/-- A quadratic form on the zero space has no positive squares. -/
theorem sigPos_eq_zero_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℝ M] [Subsingleton M]
    (Q : QuadraticForm ℝ M) : sigPos Q = 0 :=
  Nat.le_zero.1 ((sigPos_le_finrank Q).trans_eq Module.finrank_zero_of_subsingleton)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : SimplicialComplex ℝ E}
  [LinearOrder L.vertices]

/-- The signature of an empty complex is zero. -/
theorem complexSignature_eq_zero (hL : L.space = ∅) {p : ℕ} (o : L.CycleOrientation (p + p)) :
    complexSignature o = 0 := by
  have hempty : IsEmpty (L.abstractComplex.Simplex p) := by
    refine ⟨fun t => ?_⟩
    have := SimplicialComplex.vertices_subset_space (t.vertex 0).2
    exact (hL.subset this).elim
  have : Subsingleton (Published2.SimplicialCohomology.cocycles L.abstractComplex ℝ ℝ p) := by
    have : Subsingleton ((L.abstractComplex.simplicialChainComplex ℝ).X p) :=
      inferInstanceAs (Subsingleton (L.abstractComplex.Simplex p →₀ ℝ))
    exact ⟨fun a b => Subtype.ext (LinearMap.ext fun c => by
      rw [Subsingleton.elim c 0, map_zero, map_zero])⟩
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (sigPos_eq_zero_of_subsingleton _)
    (sigPos_eq_zero_of_subsingleton _)

end Empty

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r i : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices] {F : FibreSignature K r i} {y : Fin (r + 2) → ℝ}

/-- An empty fibre is an oriented fibre. -/
theorem nonempty_orientedFibre_of_notMem_range (hy : ∀ x, (F.toFun x : Fin (r + 2) → ℝ) ≠ y) :
    Nonempty (F.OrientedFibre y) := by
  let L : SimplicialComplex ℝ E := SimplicialComplex.ofPoints ∅
  have hL : L.space = ∅ := SimplicialComplex.space_ofPoints ∅
  have hvert : IsEmpty L.vertices := ⟨fun v => (hL.subset
    (SimplicialComplex.vertices_subset_space v.2)).elim⟩
  have hsimp : ∀ n, IsEmpty (L.abstractComplex.Simplex n) := fun n => ⟨fun t => by
    have hpos : 0 < t.vertices.card := by rw [t.card_eq]; exact Nat.succ_pos n
    exact hvert.elim (Finset.card_pos.1 hpos).choose⟩
  obtain ⟨lo, -⟩ := exists_wellFoundedLT L.vertices
  have hfin : L.faces.Finite := (SimplicialComplex.finite_faces_ofPoints_iff ∅).2 Set.finite_empty
  refine ⟨{ complex := L, order := lo, space_eq := ?_, isManifold := ?_,
            orientation := ⟨hfin, fun _ => 1, ?_⟩, isInduced := fun t => (hsimp _).elim t }⟩
  · rw [hL]
    symm
    exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem hy)
  · exact ⟨SimplicialComplex.isLocallyFinite_of_finite hfin, fun x hx => (hL.subset hx).elim⟩
  · have : L.signedSum (2 * i + 2 * i) (fun _ => 1) = 0 := by
      have := hsimp (2 * i + 2 * i)
      exact Subsingleton.elim _ _
    rw [this]
    exact map_zero _

/-- An oriented fibre that is empty has the signature zero. -/
theorem signature_orientedFibre_eq_zero (hy : ∀ x, (F.toFun x : Fin (r + 2) → ℝ) ≠ y)
    (L : F.OrientedFibre y) : L.signature = 0 := by
  let := L.order
  refine complexSignature_eq_zero ?_ L.orientation
  rw [L.space_eq]
  exact Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem hy)

/-- A map to `Σʳ` with a lower-dimensional image has the signature zero. -/
theorem signature_eq_zero_of_isLowerDimensional_range
    (h : IsLowerDimensional r (Set.range fun x => (F.toFun x : Fin (r + 2) → ℝ))) :
    F.signature = 0 := by
  refine signature_eq_of_isCommonSignature (isLowerDimensional_mono h ?_)
  rintro y ⟨-, hne⟩
  by_contra hcon
  have hy : ∀ x, (F.toFun x : Fin (r + 2) → ℝ) ≠ y := fun x hx => hcon ⟨x, hx⟩
  exact hne ⟨nonempty_orientedFibre_of_notMem_range hy, signature_orientedFibre_eq_zero hy⟩

/-- A constant map to `Σʳ` has the signature zero, for `r ≥ 1`. -/
theorem signature_eq_zero_of_forall_eq (hr : r ≠ 0) {q : (simplexSphereComplex r).space}
    (h : ∀ x, F.toFun x = q) : F.signature = 0 := by
  refine signature_eq_zero_of_isLowerDimensional_range ⟨{{(q : Fin (r + 2) → ℝ)}}, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht, Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.2 hr
  · rintro _ ⟨x, rfl⟩
    simp [h x]

end ComplementaryLemmas
