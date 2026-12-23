import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideFraming
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SmallKnotSplit
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SphereValue
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree

/-!
# A balanced knot in a small ball

A knot in a small ball off the other components of a link links none of them.  If it is balanced
its framing is zero, and the values of the framed link are those of a join of the other components
with the knot.

## Main results

* `SkeinStructure.NullType.coreLinking_eq_zero_of_mem_ball`
* `SkeinStructure.NullType.exists_join_isMarkedValue`
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace unitInterval
open Metric Function
open Canon.FiniteType (Skeleton FramedChordSpace)

namespace SkeinStructure.NullType

/-- Moving a point of a cap straight towards the centre and back onto the sphere keeps it in the
cap. -/
theorem exists_normalize_combination {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x p : sphere (0 : E) 1} (hxp : dist x p ≤ 1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ y : sphere (0 : E) 1, (1 - u) • (x : E) + u • (p : E) ≠ 0 ∧ dist y p ≤ dist x p ∧
      (y : E) = ‖(1 - u) • (x : E) + u • (p : E)‖⁻¹ • ((1 - u) • (x : E) + u • (p : E)) := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hd : ∀ z : sphere (0 : E) 1, dist z p ^ 2 = 2 - 2 * ⟪(z : E), (p : E)⟫ := fun z => by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 z.2, hp]
    ring
  set w := (1 - u) • (x : E) + u • (p : E) with hw
  set c := ⟪(x : E), (p : E)⟫
  have hc : 1 / 2 ≤ c := by nlinarith [hd x, @dist_nonneg _ _ x p]
  have hc1 : c ≤ 1 := by nlinarith [hd x, sq_nonneg (dist x p)]
  have hwp : ⟪w, (p : E)⟫ = (1 - u) * c + u := by
    rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hp]
    ring
  have hpos : c ≤ ⟪w, (p : E)⟫ := by rw [hwp]; nlinarith [hu.1, hu.2]
  have hw0 : w ≠ 0 := fun h => by rw [h, inner_zero_left] at hpos; linarith
  have hw1 : ‖w‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hx, hp, Real.norm_of_nonneg (sub_nonneg.2 hu.2),
      Real.norm_of_nonneg hu.1]
    linarith
  refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩, hw0, ?_, rfl⟩
  have hyp : c ≤ ⟪‖w‖⁻¹ • w, (p : E)⟫ := by
    rw [real_inner_smul_left]
    exact hpos.trans (le_mul_of_one_le_left (le_trans (by linarith) hpos)
      ((one_le_inv₀ (norm_pos_iff.2 hw0)).2 hw1))
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [hd, hd]
  linarith

variable {m : ℕ}

/-- A knot inside a small ball links no component outside it. -/
theorem coreLinking_eq_zero_of_mem_ball
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1))
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r : ℝ}
    (hr : r ≤ 1) (hin : ∀ t, dist (L 0 t) p < r) (hout : ∀ (j : Fin m) t, r < dist (L j.succ t) p) :
    coreLinking L = 0 := by
  funext a
  let g : Fin 2 ↪ Fin (m + 1) := ⟨![a.succ, 0], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero a).symm]⟩
  have h0 : g 0 = a.succ := rfl
  have h1 : g 1 = 0 := rfl
  show L.sphereLinkingNumber 0 a.succ = 0
  rw [L.sphereLinkingNumber_symm, ← h0, ← h1, ← L.sphereLinkingNumber_sublink g]
  choose y hy using fun q : I × ℝ =>
    exists_normalize_combination (x := L 0 q.2) (p := p) ((hin q.2).le.trans hr) q.1.2
  have hc : Continuous fun t => (L 0 t : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp (L.contMDiff 0).continuous
  have hw : Continuous fun q : I × ℝ => (1 - (q.1 : ℝ)) • (L 0 q.2 : EuclideanSpace ℝ (Fin 4)) +
      (q.1 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hc.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  refine sphereLinkingNumber_eq_zero_of_contraction (L.sublink g) (G := y) ?_ ?_ ?_ ?_ ?_
  · refine continuous_induced_rng.2 (Continuous.congr
      ((hw.norm.inv₀ fun q => norm_ne_zero_iff.2 (hy q).1).smul hw) fun q => ?_)
    exact (hy q).2.2.symm
  · exact fun u t => Subtype.ext (by simp only [(hy _).2.2, L.periodic 0 t])
  · rintro q ⟨s, hs⟩
    have h := (hy q).2.1
    rw [← show L a.succ s = y q from hs] at h
    exact lt_irrefl _ ((hout a s).trans_le (h.trans (hin q.2).le))
  · intro t
    apply Subtype.ext
    rw [(hy _).2.2]
    simp
    rfl
  · intro t
    apply Subtype.ext
    simp [(hy _).2.2]

variable {k : ℕ} {α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}

/-- A value at a component is the marked value at it of any link of space that represents the
framed link. -/
theorem IsSphereValue.isMarkedValue {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {v : α}
    (h : IsSphereValue F L i v) {A : Canon.SpatialFramedLink} {a : Fin n ≃ Fin A.numComponents}
    (hA : L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink)
    (hAf : ∀ c, L.framing c = A.framingNumber (a c)) : IsMarkedValue F A (a i) v := by
  obtain ⟨A₀, a₀, hA₀, hA₀f, hv⟩ := h
  have hw := hv.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (hA₀.symm.trans hA) fun c => (hA₀f c).symm.trans (hAf c))
  rwa [Equiv.trans_apply, Equiv.symm_apply_apply] at hw

/-- **A balanced knot in a small ball.**  Its link is represented by the other components joined
with the knot in framing zero, and each of its values is a marked value of the join. -/
theorem exists_join_isMarkedValue {α : Type*}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hL : IsBalanced L) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hin : ∀ t, dist (L.toLink 0 t) p < r)
    (hout : ∀ (j : Fin m) t, r < dist (L.toLink j.succ t) p) :
    ∃ (A B : Canon.SpatialFramedLink) (h : A.IsApart B)
      (e : Fin (m + 1) ≃ Fin (A.join B h).numComponents) (a : Fin m ≃ Fin A.numComponents)
      (b : Fin 1 ≃ Fin B.numComponents),
      (∀ i t, A.curve i t 0 < 0) ∧ (∀ j t, 0 < B.curve j t 0) ∧
      e 0 = Fin.natAdd A.numComponents (b 0) ∧
      (∀ j : Fin m, e j.succ = Fin.castAdd B.numComponents (a j)) ∧
      (L.toLink.sublink ⟨Fin.succ, Fin.succ_injective m⟩).IsotopicB
        (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink ∧
      (∀ j : Fin m, L.framing j.succ = A.framingNumber (a j)) ∧
      (L.toLink.component 0).IsotopicB (Knot.IntFramedLink.ofPeriodOne B b).toSphere.toLink ∧
      B.framingNumber (b 0) = 0 ∧
      ∀ {k : ℕ} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α} {v : α},
        IsSphereValue F L 0 v → IsMarkedValue F (A.join B h) (e 0) v := by
  obtain ⟨A, B, h, e, a, b, hA, hB, he, hes, hJ, hJf, hAi, hAf, hBi, hBf⟩ :=
    exists_join_of_mem_ball L hr (hr1.trans_lt one_lt_two) hin hout
  refine ⟨A, B, h, e, a, b, hA, hB, he, hes, hAi, hAf, hBi, ?_, fun hv => hv.isMarkedValue hJ hJf⟩
  rw [← hBf, hL.framing_eq (y := 0), zero_dotProduct]
  rw [Matrix.zero_vecMul, coreLinking_eq_zero_of_mem_ball L.toLink hr1 hin hout]

end SkeinStructure.NullType

end
