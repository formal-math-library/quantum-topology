/-
Fans at the vertices of triangulated surfaces.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.StarChart
import Canon.Lemmas.DefectTQFT.SmoothSphere.Fan
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Fan

/-!
# Fans of increasing angles

The neighbours of a vertex of a triangulated surface, carried to points of increasing angle with
gaps less than a half turn, are a fan.

## Main result

* `DefectTQFT.StratifiedComplex.isFan_of_isFanLog`
-/

open Set Topology Manifold3
open DefectTQFT.RTDefect (exists_support_subset)
open FurtherNotions.RTDefect

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))
  {z : ℕ → ℂ}

/-- The linear extension on a triangle at `v`. -/
theorem fanMap_eq (h0 : z v = 0) {x : S.Space} {i : ℕ}
    (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)}) :
    S.fanMap z x = x.1 (C.vertex i) * z (C.vertex i) +
      x.1 (C.vertex (i + 1)) * z (C.vertex (i + 1)) := by
  have hf := (mem_facesOf.1 (triangle_mem_facesOf C i)).1
  rw [fanMap, ← Finset.sum_subset (subset_vertexFinset hf) fun w _ hw => by
    rw [eq_zero_of_support_subset x hx hw, Complex.ofReal_zero, zero_mul],
    Finset.sum_insert, Finset.sum_pair (C.vertex_ne_succ i), h0, mul_zero, zero_add]
  simp [ne_vertex C]

theorem exists_subset {x : S.Space} (hx : 0 < x.1 v) :
    ∃ i : ℕ, S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)} := by
  rcases exists_support_subset C hx with h | ⟨i, -, h, -⟩
  · exact ⟨0, h.le.trans (by simp)⟩
  · exact ⟨i, h⟩

/-- The coordinates of a point of a triangle at `v`, except the one at `v`. -/
theorem apply_eq_single {x : S.Space} {i : ℕ}
    (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)}) {w : ℕ} (hw : w ≠ v) :
    x.1 w = (x.1 (C.vertex i) • (Pi.single (C.vertex i) 1 : ℕ → ℝ) +
      x.1 (C.vertex (i + 1)) • (Pi.single (C.vertex (i + 1)) 1 : ℕ → ℝ)) w := by
  have hne := C.vertex_ne_succ i
  by_cases h1 : w = C.vertex i
  · subst h1
    simp [hne]
  by_cases h2 : w = C.vertex (i + 1)
  · subst h2
    simp [hne.symm]
  rw [eq_zero_of_support_subset x hx (by simp [hw, h1, h2])]
  simp [h1, h2]

variable {ℓ : ℤ → ℂ} (hℓ : IsFanLog C.size ℓ) (h0 : z v = 0)
  (hz : ∀ i : ℕ, z (C.vertex i) = Complex.exp (ℓ i))

include hℓ h0 hz in
theorem injOn_fanMap : InjOn (S.fanMap z) {x | 0 < x.1 v} := by
  intro x hx y hy h
  obtain ⟨i, hi⟩ := exists_subset C hx
  obtain ⟨j, hj⟩ := exists_subset C hy
  have he := h
  rw [fanMap_eq C h0 hi, fanMap_eq C h0 hj, hz, hz, hz, hz] at he
  push_cast at he
  have hF (k : ℕ) : C.vertex (((k : ℤ) % (C.size : ℤ)).toNat) = C.vertex k := by
    rw [← Int.natCast_mod, Int.toNat_natCast, C.periodic.map_mod_nat]
  have key := hℓ.eq_of_combination (x.2.1 _) (x.2.1 _) (y.2.1 _) (y.2.1 _) he
    (F := fun k : ℤ => (Pi.single (C.vertex (k % C.size).toNat) 1 : ℕ → ℝ))
    fun k m => by simp
  have hF' (k : ℕ) : C.vertex (((k : ℤ) + 1) % (C.size : ℤ)).toNat = C.vertex (k + 1) := by
    exact_mod_cast hF (k + 1)
  simp only [hF, hF'] at key
  have hw (w : ℕ) (hw : w ≠ v) : x.1 w = y.1 w := by
    rw [apply_eq_single C hi hw, key, ← apply_eq_single C hj hw]
  refine Subtype.ext (funext fun w => ?_)
  rcases eq_or_ne w v with rfl | h'
  · have hv : w ∈ S.vertexFinset := subset_vertexFinset x.2.2.2.1 ((ne_zero_iff_mem_support x w).1
      (ne_of_gt hx))
    have h1 := x.2.2.2.2
    rw [← y.2.2.2.2, ← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv,
      Finset.sum_congr rfl fun u hu => hw u (Finset.ne_of_mem_erase hu)] at h1
    exact add_right_cancel h1
  · exact hw w h'

include hℓ h0 hz in
/-- **Fans of increasing angles**: the neighbours of a vertex, carried to points of increasing angle
with gaps less than a half turn, are a fan. -/
theorem isFan_of_isFanLog
    (hS : ∀ x : S.Space, ∃ φ : OpenPartialHomeomorph S.Space (EuclideanSpace ℝ (Fin 2)),
      x ∈ φ.source) : S.IsFan v z where
  apply_self := h0
  isOpenEmbedding := by
    have hopen : IsOpen {x : S.Space | 0 < x.1 v} :=
      isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
    have hc : Continuous fun x : {x : S.Space // 0 < x.1 v} => S.fanMap z x.1 :=
      continuous_finsetSum _ fun w _ => (Complex.continuous_ofReal.comp ((continuous_apply w).comp
        (continuous_subtype_val.comp continuous_subtype_val))).mul continuous_const
    have hinj : Function.Injective fun x : {x : S.Space // 0 < x.1 v} => S.fanMap z x.1 :=
      fun x y h => Subtype.ext (injOn_fanMap C hℓ h0 hz x.2 y.2 h)
    refine .of_continuous_injective_isOpenMap hc hinj
      (TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 2) (fun x => ?_) (fun y =>
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩) hc hinj)
    obtain ⟨φ, hφ⟩ := hS x
    have : Nonempty ↥{x : S.Space | 0 < x.1 v} := ⟨x⟩
    exact ⟨(hopen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans φ,
      trivial, hφ⟩
  orient_mul_im_pos a b hab ht := by
    obtain ⟨i, -, h | h⟩ := (C.isSome_label {a, b}).1
      (Option.isSome_iff_exists.2 ⟨_, ht.choose_spec.1⟩)
    · exact absurd (congrArg Finset.card h) (by simp [hab.ne])
    have him (i : ℕ) : 0 < (starRingEnd ℂ (z (C.vertex i)) * z (C.vertex (i + 1))).im := by
      have hg := hℓ.gap_mem i
      rw [hz, hz, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_im]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · simpa [add_comm] using hg.1
      · rw [Complex.sub_im] at hg
        rw [Complex.add_im, Complex.conj_im, Nat.cast_succ]
        linarith [hg.2]
    rw [h, C.orient_edge]
    have h' := congrArg (fun s : Finset ℕ => (s : Set ℕ)) h
    simp only [Finset.coe_pair, Set.pair_eq_pair_iff] at h'
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [hab] using him i
    · have h1 := him i
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1 ⊢
      simp only [hab.not_gt, if_false, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith

end DefectTQFT.StratifiedComplex
