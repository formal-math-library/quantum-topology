/-
The part with two vertices of the integrand of a formal Gaussian integral.
-/
import Canon.Aarhus.Proofs.FramingLiftDeframed
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.RozanskyWitten.Proofs.RWKKT.Gluing.ByVertices

/-!
# A factor with two vertices in a formal Gaussian integral

Merging two legs adds a vertex, so the inverse of the symmetrisation map respects products up to
diagrams with more vertices. A factor in front of a series of diagrams on strands that begins with
`1` and has at least two vertices in every further term therefore changes the term of degree one of
the formal Gaussian integral by the pairing of its own part with two vertices.

## Main results

* `Jacobi.vertexTerm_strandEquiv_symm_mul`: products up to diagrams with more vertices.
* `Jacobi.component_one_gaussianIntegral_mul`: the change of the term of degree one.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram GradedCompletion ConjectureProofs.RWKKT.Gluing

variable (k : Type*) [Field k] [CharZero k] (m : ℕ)

/-- The symmetrisation of coloured open diagrams onto strands. -/
def strandEquiv :
    TangleSpace k (colourKinds m) ≃ₗ[k] TangleSpace k (fun _ : Fin m => SiteKind.interval) :=
  symmetrizationEquiv k (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h)

/-- The combinations of diagrams on strands with at least `v` trivalent vertices. -/
def strandVertexSpan (v : ℕ) : Submodule k (TangleSpace k (fun _ : Fin m => SiteKind.interval)) :=
  Submodule.span k {x | ∃ D : TangleDiagram (Fin m), v ≤ Fintype.card D.V ∧ x = of k _ D}

variable {k m}

/-- On a diagram with at least `v` vertices the part with `v` vertices of the inverse of the
symmetrisation forgets the order of the legs. -/
theorem vertexTerm_strandEquiv_symm_of {v : ℕ} (D : TangleDiagram (Fin m))
    (h : v ≤ Fintype.card D.V) :
    vertexTerm v ((strandEquiv k m).symm (of k _ D)) =
      if Fintype.card D.V = v then of k (colourKinds m) D else 0 := by
  have hfuse : ∀ (A : TangleDiagram (Fin m)) (p q : A.L) (hpq : p ≠ q),
      Fintype.card (A.fuse p q hpq).V = Fintype.card A.V + 1 := fun A p q hpq =>
    (Fintype.card_congr (Equiv.refl (Option A.V))).trans Fintype.card_option
  have h1 := symmetrizationEquiv_symm_of_sub_of_mem_fusionSpan (k := k) (l := List.finRange m)
    (κ := colourKinds m) (κ' := fun _ => SiteKind.interval) (List.nodup_finRange m)
    (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h)
    (P := fun B => v ≤ Fintype.card B.V)
    (fun B s p q hpq hB _ _ _ => by have := hfuse B p q hpq; omega) h
  have h2 : fusionSpan k (colourKinds m) (List.finRange m) (fun B => v ≤ Fintype.card B.V) ≤
      LinearMap.ker (vertexTerm (k := k) (p := m) v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨B, s, p, q, hpq, hB, -, -, -, rfl⟩
    exact (vertexTerm_of v _).trans (if_neg (by have := hfuse B p q hpq; omega))
  have h3 := h2 h1
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h3
  exact h3.trans (vertexTerm_of v D)

/-- **The inverse of the symmetrisation respects products up to diagrams with more vertices.** -/
theorem vertexTerm_strandEquiv_symm_mul {v : ℕ}
    {x : TangleSpace k (fun _ : Fin m => SiteKind.interval)} (hx : x ∈ strandVertexSpan k m v)
    (y : TangleSpace k (fun _ : Fin m => SiteKind.interval)) :
    vertexTerm v ((strandEquiv k m).symm (x * y)) =
      vertexTerm v ((strandEquiv k m).symm x) * vertexTerm 0 ((strandEquiv k m).symm y) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb]
  | smul r a _ ha => simp only [smul_mul_assoc, map_smul, ha]
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
    | hof E =>
      have hc : Fintype.card (D.stack E).V = Fintype.card D.V + Fintype.card E.V :=
        Fintype.card_sum
      have hst : of k (fun _ : Fin m => SiteKind.interval) D * of k _ E = of k _ (D.stack E) :=
        stack_of_of k _ (fun _ => Or.inl rfl) D E
      rw [hst, vertexTerm_strandEquiv_symm_of _ (by omega), vertexTerm_strandEquiv_symm_of _ hD,
        vertexTerm_strandEquiv_symm_of _ (Nat.zero_le _)]
      by_cases h1 : Fintype.card D.V = v
      · by_cases h2 : Fintype.card E.V = 0
        · rw [if_pos (by omega), if_pos h1, if_pos h2]
          exact (colouredOpenAlgebra.of_mul_of k m D E).symm
        · rw [if_neg (by omega), if_neg h2, mul_zero]
      · rw [if_neg (by omega), if_neg h1, zero_mul]

/-- The exponential of a quadratic has no vertices. -/
theorem vertexTerm_component_quadraticExp (A : Matrix (Colour m) (Colour m) k) (v a : ℕ) :
    vertexTerm v (component _ a (quadraticExp A)) =
      if v = 0 then component _ a (quadraticExp A) else 0 := by
  have hs : ∀ w : ℕ, vertexTerm w ((2 : k)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut k x y) =
      if w = 0 then (2 : k)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut k x y else 0 := fun w => by
    have hc : ∀ x y : Colour m, vertexTerm w (colouredStrut k x y) =
        if w = 0 then colouredStrut k x y else 0 := fun x y =>
      (vertexTerm_of w _).trans (if_congr eq_comm rfl rfl)
    simp only [map_smul, map_sum, hc]
    split_ifs
    · rfl
    · simp
  have hp : ∀ (b w : ℕ), vertexTerm w (((2 : k)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut k x y) ^ b) =
      if w = 0 then ((2 : k)⁻¹ • ∑ x, ∑ y, A x y • colouredStrut k x y) ^ b else 0 := fun b => by
    induction b with
    | zero =>
      intro w
      rw [pow_zero]
      exact (vertexTerm_of w _).trans (if_congr eq_comm rfl rfl)
    | succ b ih =>
      intro w
      rw [pow_succ, vertexTerm_mul]
      simp only [ih, hs]
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp
      · rw [if_neg hw.ne']
        refine Finset.sum_eq_zero fun q hq => ?_
        rw [Finset.mem_antidiagonal] at hq
        by_cases h1 : q.1 = 0
        · rw [if_neg (by omega : ¬ q.2 = 0), mul_zero]
        · rw [if_neg h1, zero_mul]
  rw [quadraticExp, component_exp_ofHomogeneous_one, map_smul, hp]
  split_ifs
  · rfl
  · rw [smul_zero]

variable {Λ : Matrix (Colour m) (Colour m) k}
  {N Y : GradedCompletion (degreePart k (fun _ : Fin m => SiteKind.interval))}
  {G G' : GradedCompletion (degreePart k (colourKinds m))}

/-- The part with two vertices of the perturbation changes by that of the factor. -/
theorem vertexTerm_two_gaussianPerturbation_mul
    (hG : ∀ d, strandEquiv k m (component _ d G) = component _ d Y)
    (hG' : ∀ d, strandEquiv k m (component _ d G') = component _ d (N * Y))
    (hN0 : component _ 0 N = 1) (hN : ∀ d, d ≠ 0 → component _ d N ∈ strandVertexSpan k m 2)
    (h0 : component _ 0 (gaussianPerturbation Λ G) = 1)
    (hfree : ∀ d, component _ d (gaussianPerturbation Λ G) ∈ strutFreePart k m) {d : ℕ}
    (hd : d ≠ 0) :
    vertexTerm 2 (component _ d (gaussianPerturbation Λ G')) =
      vertexTerm 2 (component _ d (gaussianPerturbation Λ G)) +
        vertexTerm 2 ((strandEquiv k m).symm (component _ d N)) := by
  set E : PowerSeries (TangleSpace k (colourKinds m)) :=
    PowerSeries.mk fun a => component _ a (quadraticExp (-Λ)) with hE
  set n : PowerSeries (TangleSpace k (colourKinds m)) := PowerSeries.mk fun a =>
    if a = 0 then 0 else vertexTerm 2 ((strandEquiv k m).symm (component _ a N)) with hn
  set g₀ : PowerSeries (TangleSpace k (colourKinds m)) :=
    PowerSeries.mk fun a => vertexTerm 0 (component _ a G) with hg₀
  set g₂ : PowerSeries (TangleSpace k (colourKinds m)) :=
    PowerSeries.mk fun a => vertexTerm 2 (component _ a G) with hg₂
  have hmul : ∀ (v : ℕ) (F : GradedCompletion (degreePart k (colourKinds m))) (e : ℕ),
      vertexTerm v (component _ e (gaussianPerturbation Λ F)) =
        PowerSeries.coeff e (E * PowerSeries.mk fun a => vertexTerm v (component _ a F)) := by
    intro v F e
    rw [gaussianPerturbation, component_mul, map_sum, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [vertexTerm_mul, hE, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [vertexTerm_component_quadraticExp]
    rw [Finset.sum_eq_single (0, v)]
    · rw [if_pos rfl]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      rw [if_neg, zero_mul]
      rintro rfl
      exact hne (Prod.ext rfl (by simpa using hab))
    · exact fun h => absurd (Finset.mem_antidiagonal.2 (zero_add v)) h
  have hone : E * g₀ = 1 := by
    refine PowerSeries.ext fun e => ?_
    rw [← hmul 0 G e, PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      rw [h0]
      exact (vertexTerm_of 0 _).trans (if_pos rfl)
    · exact vertexTerm_component_eq_zero hfree (by omega)
  have hG₂ : (PowerSeries.mk fun a => vertexTerm 2 (component _ a G')) = g₂ + n * g₀ := by
    refine PowerSeries.ext fun e => ?_
    rw [PowerSeries.coeff_mk, map_add, hg₂, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      ← (strandEquiv k m).symm_apply_apply (component _ e G'), hG', component_mul, map_sum, map_sum,
      ← Finset.add_sum_erase (Finset.antidiagonal e) _
        (Finset.mem_antidiagonal.2 (zero_add e) : ((0, e) : ℕ × ℕ) ∈ _), hN0, one_mul, ← hG,
      LinearEquiv.symm_apply_apply]
    congr 1
    rw [← Finset.add_sum_erase (Finset.antidiagonal e) (fun q => PowerSeries.coeff q.1 n *
      PowerSeries.coeff q.2 g₀) (Finset.mem_antidiagonal.2 (zero_add e) : ((0, e) : ℕ × ℕ) ∈ _), hn]
    simp only [PowerSeries.coeff_mk, if_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.mem_antidiagonal] at hq
    have h1 : q.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
    rw [if_neg h1, vertexTerm_strandEquiv_symm_mul (hN _ h1), ← hG, LinearEquiv.symm_apply_apply,
      hg₀, PowerSeries.coeff_mk]
  have hc : E * (n * g₀) = n := by
    have h : E * n = n * E := by
      refine PowerSeries.ext fun e => ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun q _ => colouredOpenAlgebra.mul_comm k m _ _
    rw [← mul_assoc, h, mul_assoc, hone, mul_one]
  rw [hmul 2 G' d, hmul 2 G d, hG₂, mul_add, map_add, hc]
  congr 1
  rw [hn, PowerSeries.coeff_mk, if_neg hd]

/-- **The change of the term of degree one** of a formal Gaussian integral under a factor that
begins with `1` and has at least two vertices in every further term. -/
theorem component_one_gaussianIntegral_mul
    (hG : ∀ d, strandEquiv k m (component _ d G) = component _ d Y)
    (hG' : ∀ d, strandEquiv k m (component _ d G') = component _ d (N * Y))
    (hN0 : component _ 0 N = 1) (hN : ∀ d, d ≠ 0 → component _ d N ∈ strandVertexSpan k m 2)
    (h0 : component _ 0 (gaussianPerturbation Λ G) = 1)
    (hgauss : IsGaussian Λ G) (hgauss' : IsGaussian Λ G') :
    component (Space.degreePart k) 1 (gaussianIntegral Λ G') =
      component (Space.degreePart k) 1 (gaussianIntegral Λ G) +
        ∑ d ∈ Finset.range 4,
          strutPairing Λ⁻¹ (vertexTerm 2 ((strandEquiv k m).symm (component _ (d + 1) N))) := by
  have hint : ∀ F : GradedCompletion (degreePart k (colourKinds m)), IsGaussian Λ F →
      component (Space.degreePart k) 1 (gaussianIntegral Λ F) = ∑ d ∈ Finset.range 5,
        strutPairing Λ⁻¹ (vertexTerm 2 (component _ d (gaussianPerturbation Λ F))) := fun F hF => by
    rw [component_apply]
    unfold gaussianIntegral
    rw [PowerSeries.coeff_mk, map_sum]
    exact Finset.sum_congr rfl fun d _ => vertexProj_strutPairing _ (hF.2 d) 2
  have h0' : component _ 0 (gaussianPerturbation Λ G') =
      component _ 0 (gaussianPerturbation Λ G) := by
    have h : component _ 0 G' = component _ 0 G := (strandEquiv k m).injective (by
      rw [hG', hG, component_zero_mul, hN0, one_mul])
    rw [gaussianPerturbation, gaussianPerturbation, component_zero_mul, component_zero_mul, h]
  rw [hint G' hgauss', hint G hgauss, Finset.sum_range_succ' _ 4,
    Finset.sum_range_succ' (n := 4) (f := fun d => strutPairing Λ⁻¹
      (vertexTerm 2 (component _ d (gaussianPerturbation Λ G)))), h0',
    add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [vertexTerm_two_gaussianPerturbation_mul hG hG' hN0 hN h0 hgauss.2 d.succ_ne_zero, map_add]

end Jacobi

end
