/-
Acyclicity of a cochain complex of dimension three from its ends.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarPrimitives
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Value
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TriangulationExactness
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Acyclic local systems on a closed pseudomanifold of dimension three

Let the cochain complex of a local system of orthogonal matrices on a complex of dimension three
be exact in the degrees zero and one and let the numbers of faces have alternating sum zero.  If
also the top coboundary is onto, the complex is exact in every degree, so the Laplacians are
invertible.  The top coboundary is onto as soon as the complex is a pseudomanifold with connected
stars and a fundamental cycle: a cochain killed by the transpose, twisted by the signs of the
cycle, is carried to one parallel value on each face, which is a cocycle of degree zero.

## Main results

* `Gauge.IsReidemeisterTorsion.isExact_of_euler`: exactness and invertible Laplacians from the
  ends of the complex.
* `Gauge.IsReidemeisterTorsion.eq_zero_of_transpose_coboundary_mulVec_eq_zero`: duality at the top.
-/

namespace Gauge

open Matrix Canon

namespace IsReidemeisterTorsion

variable {N r : ℕ} {F : Finset (Finset (Fin N))}
  {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}

/-- A local system on a complex of dimension three with vanishing Euler characteristic whose
cochains are exact in the degrees zero and one and whose top coboundary is onto is exact in
every degree and has invertible Laplacians. -/
theorem isExact_of_euler
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (h0 : ∀ w, coboundary F g 1 0 *ᵥ w = 0 → w = 0)
    (h1 : ∀ w, coboundary F g 2 1 *ᵥ w = 0 → ∃ b, coboundary F g 1 0 *ᵥ b = w)
    (h3 : ∀ u, (coboundary F g 3 2)ᵀ *ᵥ u = 0 → u = 0)
    (h4 : ∀ q, IsEmpty (Face F (q + 4)))
    (hχ : Fintype.card (Face F 0) + Fintype.card (Face F 2) =
      Fintype.card (Face F 1) + Fintype.card (Face F 3)) :
    (∀ q, (laplacian F g q).det ≠ 0) ∧
      ∀ q w, coboundary F g (q + 2) (q + 1) *ᵥ w = 0 →
        ∃ b, coboundary F g (q + 1) q *ᵥ b = w := by
  have hexact : ∀ q w, coboundary F g (q + 2) (q + 1) *ᵥ w = 0 →
      ∃ b, coboundary F g (q + 1) q *ᵥ b = w := by
    have h32 : (coboundary F g 3 2).mulVecLin.range = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      show (coboundary F g 3 2).rank = _
      rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj,
        Module.finrank_fintype_fun_eq_card]
      exact (injective_iff_map_eq_zero _).2 fun u hu => h3 u hu
    have hk21 : (coboundary F g 2 1).mulVecLin.ker = (coboundary F g 1 0).mulVecLin.range := by
      refine le_antisymm (fun w hw => ?_) ?_
      · obtain ⟨b, hb⟩ := h1 w hw
        exact ⟨b, hb⟩
      · rintro _ ⟨b, rfl⟩
        show coboundary F g 2 1 *ᵥ (coboundary F g 1 0 *ᵥ b) = 0
        rw [mulVec_mulVec, hd 0, zero_mulVec]
    have hle : (coboundary F g 2 1).mulVecLin.range ≤ (coboundary F g 3 2).mulVecLin.ker := by
      rintro _ ⟨b, rfl⟩
      show coboundary F g 3 2 *ᵥ (coboundary F g 2 1 *ᵥ b) = 0
      rw [mulVec_mulVec, hd 1, zero_mulVec]
    have hr0 := LinearMap.finrank_range_of_inj (f := (coboundary F g 1 0).mulVecLin)
      ((injective_iff_map_eq_zero _).2 fun w hw => h0 w hw)
    have hr1 := LinearMap.finrank_range_add_finrank_ker (coboundary F g 2 1).mulVecLin
    have hr2 := LinearMap.finrank_range_add_finrank_ker (coboundary F g 3 2).mulVecLin
    rw [hk21, hr0] at hr1
    rw [h32, finrank_top] at hr2
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hr1 hr2
    have hk32 : (coboundary F g 2 1).mulVecLin.range = (coboundary F g 3 2).mulVecLin.ker := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      nlinarith
    intro q w hw
    rcases q with _ | _ | _ | q
    · exact h1 w hw
    · have hw' : w ∈ (coboundary F g 3 2).mulVecLin.ker := hw
      rw [← hk32] at hw'
      exact hw'
    · have hw' : w ∈ (coboundary F g 3 2).mulVecLin.range := h32 ▸ Submodule.mem_top
      exact hw'
    · refine ⟨0, funext fun a => ?_⟩
      exact (h4 q).elim a.1
  refine ⟨fun q hdet => ?_, hexact⟩
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hquad : (coboundary F g (q + 1) q *ᵥ w) ⬝ᵥ (coboundary F g (q + 1) q *ᵥ w) +
      ((coboundary F g q (q - 1))ᵀ *ᵥ w) ⬝ᵥ ((coboundary F g q (q - 1))ᵀ *ᵥ w) = 0 := by
    have h := congrArg (w ⬝ᵥ ·) hw
    simp only [laplacian, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_zero] at h
    rw [dotProduct_mulVec w (coboundary F g (q + 1) q)ᵀ, vecMul_transpose,
      dotProduct_mulVec w (coboundary F g q (q - 1)), ← mulVec_transpose] at h
    exact h
  have hnn : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ), 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨hd0, hdt⟩ := (add_eq_zero_iff_of_nonneg (hnn _) (hnn _)).1 hquad
  rw [dotProduct_self_eq_zero] at hd0 hdt
  refine hw0 ?_
  rcases q with _ | q
  · exact h0 w hd0
  · obtain ⟨b, rfl⟩ := hexact q w hd0
    refine dotProduct_self_eq_zero.1 ?_
    change (coboundary F g (q + 1) q)ᵀ *ᵥ (coboundary F g (q + 1) q *ᵥ b) = 0 at hdt
    rw [dotProduct_mulVec, ← mulVec_transpose, hdt, zero_dotProduct]

/-- **Duality at the top.**  On a pseudomanifold with connected stars and a cycle of signs on the
tetrahedra a cochain of top degree killed by the transposed coboundary of an orthogonal local
system vanishes, if the local system has no cocycle of degree zero. -/
theorem eq_zero_of_transpose_coboundary_mulVec_eq_zero
    (hmul : ∀ s ∈ F, ∀ s' ∈ F, ∀ s'' ∈ F, s ⊆ s' → s' ⊆ s'' → g s' s'' * g s s' = g s s'')
    (horth : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → (g s s')ᵀ * g s s' = 1)
    (hS : IsSphereLinked (Subtype.val : {s // s ∈ F} → Finset (Fin N)) fun s => s.1.card - 1)
    {o : {s // s ∈ F} → ℤ} (ho : ∀ a : {s // s ∈ F}, ∑ t, simplexIncidence a.1 t.1 * o t = 0)
    (hou : ∀ t, t.1.card - 1 = 3 → IsUnit (o t))
    (h0 : ∀ w, coboundary F g 1 0 *ᵥ w = 0 → w = 0) {u : Face F 3 × Fin r → ℝ}
    (hu : (coboundary F g 3 2)ᵀ *ᵥ u = 0) : u = 0 := by
  classical
  let tet : ∀ t : {s // s ∈ F}, t.1.card - 1 = 3 → Face F 3 := fun t ht =>
    ⟨t.1, t.2, by have := hS.card_face t; omega⟩
  -- the parallel value of a tetrahedron at one of its faces
  let val : (t : {s // s ∈ F}) → (t.1.card - 1 = 3) → Finset (Fin N) → Fin r → ℝ := fun t ht s =>
    (g s t.1)ᵀ *ᵥ fun i => (o t : ℝ) * u (tet t ht, i)
  have htri : ∀ (a : {s // s ∈ F}), a.1.card - 1 = 2 → ∀ t t' ht ht', a.1 ⊆ t.1 → a.1 ⊆ t'.1 →
      val t ht a.1 = val t' ht' a.1 := by
    intro a ha t t' ht ht' hat hat'
    rcases eq_or_ne t t' with rfl | hne
    · rfl
    have hcard := hS.card_face a
    funext j
    let f : {s // s ∈ F} → ℝ := fun s => if h : s.1.card - 1 = 3 then
      (simplexIncidence a.1 s.1 : ℝ) * ((g a.1 s.1)ᵀ *ᵥ fun i => u (tet s h, i)) j else 0
    have hpair : ({t, t'} : Finset {s // s ∈ F}) =
        Finset.univ.filter fun s => a.1 ⊆ s.1 ∧ s.1.card - 1 = 3 := by
      refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hat, ht⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton.1 hs ▸ ⟨hat', ht'⟩⟩
      · rw [hS.card_top a ha, Finset.card_pair hne]
    have hsupp : ∀ s ∉ ({t, t'} : Finset {s // s ∈ F}), simplexIncidence a.1 s.1 = 0 := by
      intro s hs
      by_contra hinc
      obtain ⟨h1, h2⟩ := subset_of_simplexIncidence_ne_zero hS.card_face hinc
      exact hs (hpair ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by omega⟩)
    have hval : ∀ b : Face F 3, ∑ i, coboundary F g 3 2 (b, i)
        ((⟨a.1, a.2, by omega⟩ : Face F 2), j) * u (b, i) = f ⟨b.1, b.2.1⟩ := by
      intro b
      have h3 : b.1.card - 1 = 3 := by rw [b.2.2]
      simp only [f, dif_pos h3, mulVec, dotProduct, transpose_apply, coboundary, tet,
        simplexIncidence, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Finset.sum_filter, apply_ite Int.cast, Int.cast_zero, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      rcases eq_or_ne (b.1.erase v) a.1 with hv | hv
      · simp only [hv, if_true, mul_assoc]
        rfl
      · simp [hv, Ne.symm hv]
    have hsum : f t + f t' = 0 := by
      rw [← Finset.sum_pair (f := f) hne, Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
        simp only [f]; split_ifs <;> simp [hsupp s hs]]
      have h := congrFun hu ((⟨a.1, a.2, by omega⟩ : Face F 2), j)
      refine Eq.trans ?_ h
      simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_prod_type, hval]
      refine (Finset.sum_bij_ne_zero (fun (b : Face F 3) _ _ => (⟨b.1, b.2.1⟩ : {s // s ∈ F}))
        (fun _ _ _ => Finset.mem_univ _) (fun b _ _ b' _ _ h => ?_) (fun s _ hs => ?_)
        fun _ _ _ => rfl).symm
      · exact Subtype.ext (congrArg (fun x : {s // s ∈ F} => x.1) h)
      · have h3 : s.1.card - 1 = 3 := by
          by_contra h3
          exact hs (by simp only [f, dif_neg h3])
        exact ⟨tet s h3, Finset.mem_univ _, hs, rfl⟩
    have hcyc : (simplexIncidence a.1 t.1 * o t + simplexIncidence a.1 t'.1 * o t' : ℤ) = 0 := by
      rw [← Finset.sum_pair (f := fun s : {s // s ∈ F} => simplexIncidence a.1 s.1 * o s) hne,
        Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by rw [hsupp s hs, zero_mul]]
      exact ho a
    have hcyc' : (simplexIncidence a.1 t.1 : ℝ) * o t + simplexIncidence a.1 t'.1 * o t' = 0 := by
      exact_mod_cast hcyc
    have hinc : (simplexIncidence a.1 t.1 : ℝ) * simplexIncidence a.1 t.1 = 1 := by
      exact_mod_cast simplexIncidence_mul_self (deg := fun s : {s // s ∈ F} => s.1.card - 1)
        (face := Subtype.val) hS.card_face hat (by omega)
    have hsq : ∀ (s : {s // s ∈ F}), s.1.card - 1 = 3 → (o s : ℝ) * o s = 1 := fun s hs => by
      exact_mod_cast Int.isUnit_mul_self (hou s hs)
    simp only [f, dif_pos ht, dif_pos ht'] at hsum
    have hlin : ∀ (s : {s // s ∈ F}) hs, val s hs a.1 j =
        (o s : ℝ) * ((g a.1 s.1)ᵀ *ᵥ fun i => u (tet s hs, i)) j := fun s hs =>
      congrFun (mulVec_smul (g a.1 s.1)ᵀ (o s : ℝ) fun i => u (tet s hs, i)) j
    rw [hlin t ht, hlin t' ht']
    set x := ((g a.1 t.1)ᵀ *ᵥ fun i => u (tet t ht, i)) j
    set x' := ((g a.1 t'.1)ᵀ *ᵥ fun i => u (tet t' ht', i)) j
    linear_combination (simplexIncidence a.1 t.1 : ℝ) * o t * hsum -
      (simplexIncidence a.1 t.1 : ℝ) * o t * x' * hcyc' * (o t' : ℝ) -
      (o t : ℝ) * x * hinc + (simplexIncidence a.1 t.1 : ℝ) * o t * x' *
        simplexIncidence a.1 t'.1 * hsq t' ht' +
      (o t' : ℝ) * x' * ((simplexIncidence a.1 t.1 : ℝ) * simplexIncidence a.1 t.1) * hsq t ht +
      (o t' : ℝ) * x' * hinc
  -- the value is the same in all tetrahedra on a face
  have hface : ∀ (a : {s // s ∈ F}) t t' ht ht', a.1 ⊆ t.1 → a.1 ⊆ t'.1 →
      val t ht a.1 = val t' ht' a.1 := by
    intro a t t' ht ht' hat hat'
    have hpath := hS.adjAbove a t t' ht ht' hat hat'
    clear hat'
    induction hpath with
    | refl => rfl
    | @tail t₁ t₂ _ hstep ih =>
      obtain ⟨b, hb, hab, hbt₁, hbt₂, ht₁, ht₂⟩ := hstep
      rw [ih ht₁]
      show (g a.1 t₁.1)ᵀ *ᵥ _ = (g a.1 t₂.1)ᵀ *ᵥ _
      rw [← hmul a.1 a.2 b.1 b.2 t₁.1 t₁.2 hab hbt₁, ← hmul a.1 a.2 b.1 b.2 t₂.1 t₂.2 hab hbt₂,
        transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec]
      exact congrArg _ (htri b hb t₁ t₂ ht₁ ht₂ hbt₁ hbt₂)
  choose top hsub htop using hS.exists_top
  -- these values are carried to one another
  have hcarry : ∀ a b : {s // s ∈ F}, a.1 ⊆ b.1 →
      g a.1 b.1 *ᵥ val (top a) (htop a) a.1 = val (top b) (htop b) b.1 := by
    intro a b hab
    rw [hface a (top a) (top b) (htop a) (htop b) (hsub a) (hab.trans (hsub b))]
    show g a.1 b.1 *ᵥ ((g a.1 (top b).1)ᵀ *ᵥ _) = (g b.1 (top b).1)ᵀ *ᵥ _
    rw [← hmul a.1 a.2 b.1 b.2 (top b).1 (top b).2 hab (hsub b), transpose_mul, mulVec_mulVec,
      ← Matrix.mul_assoc, mul_eq_one_comm.1 (horth a.1 a.2 b.1 b.2 hab), Matrix.one_mul]
  let z : Face F 0 × Fin r → ℝ := fun x =>
    val (top ⟨x.1.1, x.1.2.1⟩) (htop _) x.1.1 x.2
  have hz : z = 0 := by
    refine h0 z (funext fun ⟨⟨a, haF, hac⟩, i⟩ => ?_)
    rw [coboundary_mulVec_mk]
    have hterm : ∀ v ∈ a, ∀ j, (if h : a.erase v ∈ F ∧ (a.erase v).card = 0 + 1 then
        z ((⟨a.erase v, h⟩ : Face F 0), j) else 0) =
          if h : a.erase v ∈ F then val (top ⟨a.erase v, h⟩) (htop _) (a.erase v) j else 0 := by
      intro v hv j
      by_cases h : a.erase v ∈ F
      · rw [dif_pos h, dif_pos ⟨h, by rw [Finset.card_erase_of_mem hv, hac]⟩]
      · rw [dif_neg h, dif_neg fun h' => h h'.1]
    have hsum : ∀ v ∈ a, ∑ j, g (a.erase v) a i j *
        (if h : a.erase v ∈ F ∧ (a.erase v).card = 0 + 1 then
          z ((⟨a.erase v, h⟩ : Face F 0), j) else 0) = val (top ⟨a, haF⟩) (htop _) a i := by
      intro v hv
      have hne : (a.erase v).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv, hac]; norm_num)
      obtain ⟨⟨q, hq⟩, hqe⟩ := hS.exists_face ⟨a, haF⟩ _ (Finset.erase_subset v a) hne
      obtain rfl : q = a.erase v := hqe
      rw [← hcarry ⟨_, hq⟩ ⟨a, haF⟩ (Finset.erase_subset v a)]
      exact Finset.sum_congr rfl fun j _ => by rw [hterm v hv j, dif_pos hq]
    rw [Finset.sum_congr rfl fun v hv => by rw [hsum v hv]]
    exact cechSum_const_eq_zero (W := ℝ) (val (top ⟨a, haF⟩) (htop _) a i) hac
  funext ⟨t, i⟩
  have ht3 : t.1.card - 1 = 3 := by rw [t.2.2]
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t.1.card by omega)
  obtain ⟨⟨q, hq⟩, hqe⟩ := hS.exists_face ⟨t.1, t.2.1⟩ {v} (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)
  obtain rfl : q = {v} := hqe
  have hzero : val (top ⟨{v}, hq⟩) (htop _) {v} = 0 := funext fun j =>
    congrFun hz ((⟨{v}, hq, Finset.card_singleton v⟩ : Face F 0), j)
  rw [hface ⟨{v}, hq⟩ _ ⟨t.1, t.2.1⟩ (htop _) ht3 (hsub _)
    (Finset.singleton_subset_iff.2 hv)] at hzero
  have horth' := mul_eq_one_comm.1
    (horth {v} hq t.1 t.2.1 (Finset.singleton_subset_iff.2 hv))
  have h := congrArg (g {v} t.1 *ᵥ ·) hzero
  simp only [val, mulVec_mulVec, horth', one_mulVec, mulVec_zero] at h
  have h' := congrFun h i
  exact (mul_eq_zero.1 h').resolve_left (Int.cast_ne_zero.2 (hou _ ht3).ne_zero)

end IsReidemeisterTorsion

end Gauge
