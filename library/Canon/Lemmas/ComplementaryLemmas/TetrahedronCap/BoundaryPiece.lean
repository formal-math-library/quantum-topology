/-
Affine embeddings of a union of facets into the boundary of another one.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.Facets

/-!
# Affine embeddings into the boundary

* `isotopicIn_segment`: two simplices of one boundary simplex are isotopic if the maps between
  them on the segments are injective.
* `isBoundaryPiece_of_segment`: an affine embedding into the boundary that moves every simplex so
  to a simplex of the boundary.
-/

open Set Geometry Geometry.SimplicialComplex
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

variable {m : ℕ}

instance (A : Finset (Fin (m + 3))) : CompactSpace (facets A).space :=
  isCompact_iff_compactSpace.1
    (isCompact_space_of_finite_faces (piece A).isCombinatorialManifoldWithBoundary.1)

/-- The coordinates of a combination of unit vectors with different indices. -/
theorem sum_smul_unit_apply {N k : ℕ} {f : Fin k → Fin N} (hf : Function.Injective f)
    (x : Fin k → ℝ) (i : Fin k) :
    (∑ j, x j • unit (f j)) (f i) = x i := by
  simp [Pi.single_apply, hf.eq_iff]

/-- The other coordinates of a combination of unit vectors are zero. -/
theorem sum_smul_unit_apply_of_notMem {N k : ℕ} {f : Fin k → Fin N} {l : Fin N}
    (hl : l ∉ range f) (x : Fin k → ℝ) : (∑ j, x j • unit (f j)) l = 0 := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun j _ => by rw [if_neg fun h => hl ⟨j, h.symm⟩, mul_zero]

/-- The coordinates of a combination of unit vectors add up to the sum of the coefficients. -/
theorem sum_sum_smul_unit {N k : ℕ} (f : Fin k → Fin N) (x : Fin k → ℝ) :
    ∑ l, (∑ j, x j • unit (f j)) l = ∑ j, x j := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp

/-- The vertices of a face span a simplex in the union of facets. -/
theorem exists_flat {B : Finset (Fin (m + 3))} {n : ℕ} {f : Fin (n + 1) → Fin (m + 3)}
    (hf : Function.Injective f) {k : Fin (m + 3)} (hk : k ∈ B) (hkf : k ∉ range f) :
    ∃ c : C(stdSimplex ℝ (Fin (n + 1)), (facets B).space),
      ∀ x, (c x).1 = ∑ i, x.1 i • unit (f i) := by
  have hmem : ∀ x : stdSimplex ℝ (Fin (n + 1)), ∑ i, x.1 i • unit (f i) ∈ (facets B).space := by
    refine fun x => (mem_space_facets _).2 ⟨fun l => ?_, (sum_sum_smul_unit f _).trans x.2.2, k, hk,
      sum_smul_unit_apply_of_notMem hkf _⟩
    by_cases hl : l ∈ range f
    · obtain ⟨i, rfl⟩ := hl
      exact (x.2.1 i).trans_eq (sum_smul_unit_apply hf _ i).symm
    · exact (sum_smul_unit_apply_of_notMem hl _).ge
  exact ⟨⟨fun x => ⟨_, hmem x⟩, Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) hmem⟩, fun _ => rfl⟩

/-- Two embedded simplices in one face of the boundary are isotopic in the boundary if the maps
that divide the segments between them in a fixed ratio are injective. -/
theorem isotopicIn_segment {B : Finset (Fin (m + 3))} {n : ℕ}
    (c c' : C(stdSimplex ℝ (Fin (n + 1)), (facets B).space)) {k l : Fin (m + 3)} (hk : k ∈ B)
    (hl : l ∉ B) (hc : ∀ x, (c x).1 k = 0 ∧ (c x).1 l = 0)
    (hc' : ∀ x, (c' x).1 k = 0 ∧ (c' x).1 l = 0)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
      (1 - t) • (c x).1 + t • (c' x).1 = (1 - t) • (c y).1 + t • (c' y).1 → x = y) :
    IsotopicThroughSimplexEmbeddingsIn (piece B).boundarySet c c' := by
  have hmem : ∀ p : unitInterval × stdSimplex ℝ (Fin (n + 1)),
      (1 - (p.1 : ℝ)) • (c p.2).1 + (p.1 : ℝ) • (c' p.2).1 ∈ (facets B).space := fun p => by
    obtain ⟨h0, h1, -⟩ := (mem_space_facets _).1 (c p.2).2
    obtain ⟨h0', h1', -⟩ := (mem_space_facets _).1 (c' p.2).2
    refine (mem_space_facets _).2 ⟨fun i => ?_, ?_, k, hk, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (h0 i)) (mul_nonneg p.1.2.1 (h0' i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h1']
    · simp [(hc p.2).1, (hc' p.2).1]
  have hcont : Continuous fun p : unitInterval × stdSimplex ℝ (Fin (n + 1)) =>
      (⟨_, hmem p⟩ : (facets B).space) := by fun_prop
  refine ⟨⟨_, hcont⟩, fun t => ?_, fun p => ?_, fun x => ?_, fun x => ?_⟩
  · exact ((hcont.comp (Continuous.prodMk_right t)).isClosedEmbedding fun x y h =>
      hinj t t.2 x y (congrArg Subtype.val h)).isEmbedding
  · exact (mem_boundarySet_piece _).2 ⟨l, hl, by simp [(hc p.2).2, (hc' p.2).2]⟩
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)

/-- An affine embedding into the boundary is a boundary piece of sign `ε` if every simplex moves
along segments in the boundary to a simplex, by a change of indices of the right sign. -/
theorem isBoundaryPiece_of_segment {A : Finset (Fin (m + 3))} {B : Finset (Fin (m + 1 + 3))}
    {ε : ℤˣ} (j : C((facets A).space, (facets B).space))
    (g : EuclideanSpace ℝ (Fin (m + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 3)))
    (hg : ∀ x, (j x).1 = g x.1) (hj : Function.Injective j)
    (H : ∀ π : Equiv.Perm (Fin (m + 3)), π 0 ∈ A → ∃ τ : Equiv.Perm (Fin (m + 1 + 3)),
      τ 0 ∈ B ∧ τ 1 ∉ B ∧ Equiv.Perm.sign τ = ε * Equiv.Perm.sign π ∧
      ∀ x, x.1 (π 0) = 0 → (j x).1 (τ 0) = 0 ∧ (j x).1 (τ 1) = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, y.1 (π 0) = 0 →
          (∀ i : Fin (m + 2), (1 - t) * (j x).1 (τ i.succ.succ) + t * x.1 (π i.succ) =
            (1 - t) * (j y).1 (τ i.succ.succ) + t * y.1 (π i.succ)) → x = y) :
    (piece A).IsBoundaryPiece (orientation A) (piece B) (orientation B) ε j := by
  have hfin := (piece A).isCombinatorialManifoldWithBoundary.1
  refine ⟨(j.continuous.isClosedEmbedding hj).isEmbedding,
    ⟨hfin, facets A, hfin, rfl, fun s _ => ⟨g, fun x _ => hg x⟩⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨-, -, k, hk, hxk⟩ := (mem_space_facets _).1 x.2
    obtain ⟨τ, -, h1, -, hτ⟩ := H (Equiv.swap 0 k) (by rwa [Equiv.swap_apply_left])
    exact (mem_boundarySet_piece _).2 ⟨τ 1, h1, (hτ x (by rwa [Equiv.swap_apply_left])).2.1⟩
  · rintro c ⟨v, hv, hc⟩
    obtain ⟨π, hπ, hs, rfl⟩ := (toFun_orientation_eq_iff v 1).1 hv
    obtain ⟨τ, h0, h1, hτs, hτ⟩ := H π hπ
    have hπi : Function.Injective fun i : Fin (m + 2) => π i.succ :=
      π.injective.comp (Fin.succ_injective _)
    have hcx : ∀ x, (c x).1 = ∑ i, x.1 i • unit (π i.succ) := hc
    have hcπ : ∀ x i, (c x).1 (π i.succ) = x.1 i := fun x i => by
      rw [hcx]
      exact sum_smul_unit_apply hπi _ i
    have hc0 : ∀ x, (c x).1 (π 0) = 0 := fun x => by
      rw [hcx]
      exact sum_smul_unit_apply_of_notMem (fun ⟨i, hi⟩ => Fin.succ_ne_zero i (π.injective hi)) _
    let f : Fin (m + 2) → Fin (m + 1 + 3) := fun i => τ i.succ.succ
    have hf : Function.Injective f :=
      τ.injective.comp ((Fin.succ_injective _).comp (Fin.succ_injective _))
    have hf0 : τ 0 ∉ range f := fun ⟨i, hi⟩ => Fin.succ_ne_zero i.succ (τ.injective hi)
    have hf1 : τ 1 ∉ range f := fun ⟨i, hi⟩ =>
      Fin.succ_ne_zero i (Fin.succ_injective _ (τ.injective hi))
    obtain ⟨c', hc'⟩ := exists_flat hf h0 hf0
    refine ⟨unit (τ 1), fun i => unit (f i), (toFun_orientation_eq_iff _ ε).2 ⟨τ, h0, ?_, ?_⟩,
      mem_faces_boundary_facets.2 ⟨Finset.univ.image f, Finset.univ_nonempty.image f,
        ⟨τ 0, h0, by simpa using hf0⟩, ⟨τ 1, h1, by simpa using hf1⟩, Finset.image_image⟩, c',
      hc', .single (isotopicIn_segment _ c' h0 h1 (fun x => ?_) (fun x => ?_) ?_)⟩
    · rw [hτs, hs, mul_one]
    · exact funext fun i => Fin.cases rfl (fun i => rfl) i
    · exact ⟨(hτ (c x) (hc0 x)).1, (hτ (c x) (hc0 x)).2.1⟩
    · rw [hc']
      exact ⟨sum_smul_unit_apply_of_notMem hf0 _, sum_smul_unit_apply_of_notMem hf1 _⟩
    · intro t ht x y hxy
      have h := (hτ (c x) (hc0 x)).2.2 t ht (c y) (hc0 y) fun i => by
        have h := congrFun (congrArg WithLp.ofLp hxy) (f i)
        have e : ∀ x : stdSimplex ℝ (Fin (m + 2)), (c' x).1 (f i) = x.1 i := fun x => by
          rw [hc']
          exact sum_smul_unit_apply hf _ i
        simpa [e, hcπ] using h
      exact Subtype.ext (funext fun i => by rw [← hcπ, ← hcπ, h])

end ComplementaryLemmas.TetrahedronCap
