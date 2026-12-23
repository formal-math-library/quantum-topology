import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.SurgeryPairing
import Canon.Lemmas.Jacobi.GaussianParts.StrutFree
import Canon.Lemmas.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.CompletedDiffOpStrut

/-!
# Gluing of scaled wheels to itself and operators in pairings

For the framing `f = p / q` the formal Gaussian integral of `D ⊔ Ω_{x/q} ⊔ exp (f x² / 2)` is
the pairing of `D ⊔ Ω_{x/q}` with `exp (-q x² / 2 p)`. Gluing the legs of `Ω_{x/q}` to each other
leaves the scalar `exp (-θ / 48 p q)` and turns `Ω_{x/q}` into `Ω_{x/p}`; an operator of wheels
on one side of a pairing is multiplication on the other.

## Main results

* `Jacobi.FullOpenSpace.innerProduct_diffOp_left`: gluing is adjoint to the disjoint union.
* `Aarhus.seriesPairing_completedDiffOp`: an operator of wheels on one side of a pairing.
* `Aarhus.seriesPairing_mul_scaledWheels_strutExponential`: the gluing of `Ω_{x/q}` to itself.
-/

noncomputable section

namespace Jacobi.FullOpenSpace

open GaussianParts

/-- An operator of a strutless combination keeps combinations strutless. -/
theorem diffOp_mem_strutlessSpan {R : Type*} [CommRing R] {w y : FullOpenSpace R}
    (hw : w ∈ strutlessSpan R) (hy : y ∈ strutlessSpan R) : diffOp R w y ∈ strutlessSpan R := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, m, C, hC, rfl⟩ := hw
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', m', D, hD, rfl⟩ := hy
      rw [diffOp_of_of]
      exact Submodule.sum_mem _ fun φ _ =>
        cls_mem_strutlessSpan ((hC.sum hD).glue (Diagram.matching_matching φ) _)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

variable {k : Type*} [Field k] [CharZero k]

/-- The inner product with a strutless combination is what an operator leaves closed up. -/
theorem innerProduct_eq_closedPart {y : FullOpenSpace k} (hy : y ∈ strutlessSpan k)
    (u : FullOpenSpace k) : innerProduct k y u = closedPart k (diffOp k u y) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, m, C, hC, rfl⟩ := hy
    induction u using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | hof n' m' D =>
      rw [← cls_fin, ← cls_fin]
      exact (closedPart_diffOp_cls C D hC).symm
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- **Gluing is adjoint to the disjoint union.** -/
theorem innerProduct_diffOp_left {w y : FullOpenSpace k} (hw : w ∈ strutlessSpan k)
    (hy : y ∈ strutlessSpan k) (u : FullOpenSpace k) :
    innerProduct k (diffOp k w y) u = innerProduct k y (u * w) := by
  rw [innerProduct_eq_closedPart (diffOp_mem_strutlessSpan hw hy),
    innerProduct_eq_closedPart hy, diffOp_mul]

end Jacobi.FullOpenSpace

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion

variable {D G H : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}

/-- A term of a series without struts is strutless among all open diagrams. -/
theorem component_fullSeries_mem_strutlessSpan
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1) (e : ℕ) :
    component (FullOpenSpace.degreePart ℂ) e (fullSeries D) ∈ FullOpenSpace.strutlessSpan ℂ := by
  rw [component_fullSeries]
  have hspan := mem_span_legsOnVertices_of_atColour (component_mem e D) (hD e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e D = y
    at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, -, rfl⟩ := hx
    rw [FullOpenSpace.ofOpen_of]
    exact FullOpenSpace.cls_mem_strutlessSpan hC
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- A strutless term of degree `e` glued with wheels and struts has few vertices. -/
theorem vertexProj_innerProduct_fullSeries_eq_zero
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1) {e i s n : ℕ}
    {g : OpenSpace ℂ} (hg : g ∈ OpenSpace.wheelsSpan ℂ i)
    (h : 2 * n < i ∨ 4 * n < e ∨ 4 * n < s) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e (fullSeries D))
      (FullOpenSpace.ofOpen ℂ g * FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s)) = 0 := by
  rw [component_fullSeries]
  have hspan := mem_span_legsOnVertices_of_atColour (component_mem e D) (hD e)
  generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) e D = y
    at hspan ⊢
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, hd, rfl⟩ := hx
    rw [FullOpenSpace.ofOpen_of]
    exact vertexProj_innerProduct_mul_strut_eq_zero hC hg (by omega)
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul r a _ ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- A pairing whose terms vanish outside a box is a finite sum. -/
theorem component_seriesPairing_eq_sum (C Y : FullOpenSpace.Completed ℂ) (n N M : ℕ)
    (h : ∀ e f, N < e ∨ M < f → Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e C)
      (component (FullOpenSpace.degreePart ℂ) f Y)) = 0) :
    component (Space.degreePart ℂ) n (seriesPairing C Y) =
      ∑ e ∈ Finset.range (N + 1), ∑ f ∈ Finset.range (M + 1),
        Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
          (component (FullOpenSpace.degreePart ℂ) e C)
          (component (FullOpenSpace.degreePart ℂ) f Y)) := by
  rw [← Finset.sum_product' _ _ fun e f => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e C)
      (component (FullOpenSpace.degreePart ℂ) f Y))]
  conv_lhs => simp only [seriesPairing, component_apply, PowerSeries.coeff_mk]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  by_contra hout
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hout
  exact hd (h d.1 d.2 (by omega))

/-- An open diagram with as many trivalent vertices as its degree has as many legs. -/
theorem ofOpen_mem_wheelsPart {d : ℕ} {g : OpenSpace ℂ} (hg : g ∈ OpenSpace.wheelsSpan ℂ d)
    (hd : g ∈ TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk) d) :
    FullOpenSpace.ofOpen ℂ g ∈ FullOpenSpace.wheelsPart ℂ d := by
  classical
  have h : FullOpenSpace.degreeTerm ℂ d (FullOpenSpace.ofOpen ℂ g) ∈
      FullOpenSpace.wheelsPart ℂ d := by
    clear hd
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨C, hC, hV, rfl⟩ := hg
      rw [FullOpenSpace.ofOpen_of, FullOpenSpace.degreeTerm_cls]
      split_ifs with h
      · have hL : Fintype.card C.L = d := by omega
        rw [FullOpenSpace.cls_eq_of _ (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hL)]
        exact Submodule.subset_span ⟨_, hC.rename _ _, rfl⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  rwa [FullOpenSpace.degreeTerm_of_mem (FullOpenSpace.ofOpen_mem_degreePart hd), if_pos rfl] at h

/-- **An operator of wheels on one side of a pairing with wheels and struts** is multiplication
by the series on the other. -/
theorem seriesPairing_completedDiffOp
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1)
    (hG : ∀ i, component _ i G ∈ OpenSpace.wheelsSpan ℂ i)
    (hH : ∀ i, component _ i H ∈ OpenSpace.wheelsSpan ℂ i) (W : FullOpenSpace.strutlessSeries ℂ)
    (hW : W.1 = fullSeries H) (c : ℂ) :
    seriesPairing (FullOpenSpace.completedDiffOp ℂ W (fullSeries D))
        (fullSeries G * strutExponential c) =
      seriesPairing (fullSeries D) (fullSeries G * strutExponential c * W.1) := by
  refine GradedCompletion.ext fun n => ?_
  set d := fun e => component (FullOpenSpace.degreePart ℂ) e (fullSeries D)
  set w := fun m => component (FullOpenSpace.degreePart ℂ) m W.1
  set Y := fun f => component (FullOpenSpace.degreePart ℂ) f (fullSeries G * strutExponential c)
  set T : ℕ → ℕ × ℕ → Space ℂ Empty := fun e z => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ (d e) (Y z.1 * w z.2)) with hTdef
  have hd := component_fullSeries_mem_strutlessSpan hD
  have hw : ∀ m, w m ∈ FullOpenSpace.strutlessSpan ℂ := W.2
  have hwp : ∀ m, w m ∈ FullOpenSpace.wheelsPart ℂ m := fun m => by
    simp only [w, hW, component_fullSeries]
    exact ofOpen_mem_wheelsPart (hH m) (component_mem m H)
  have hT : ∀ e z, (4 * n < e ∨ 6 * n < z.1 + z.2) → T e z = 0 := by
    rintro e ⟨f, m⟩ h
    simp only [hTdef, Y, component_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.mem_antidiagonal] at hz
    simp only at h
    rw [component_strutExponential, mul_smul_comm, smul_mul_assoc, map_smul, map_smul,
      mul_right_comm, show w m = FullOpenSpace.ofOpen ℂ (component _ m H) by
        simp only [w, hW, component_fullSeries],
      component_fullSeries, ← FullOpenSpace.ofOpen_mul,
      vertexProj_innerProduct_fullSeries_eq_zero hD (SetLike.GradedMul.mul_mem (hG z.1)
        (hH m)) (by omega), smul_zero]
  have hleft : ∀ e f, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e
        (FullOpenSpace.completedDiffOp ℂ W (fullSeries D)))
      (Y f)) = ∑ m ∈ Finset.range (4 * e + 1), T e (f, m) := fun e f => by
    rw [FullOpenSpace.component_completedDiffOp_of_wheelsPart _ hwp, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun m _ =>
      congrArg _ (FullOpenSpace.innerProduct_diffOp_left (hw m) (hd e) _)
  have hbig : ∀ e f m, 4 * e < m → T e (f, m) = 0 := fun e f m h => by
    have h0 := FullOpenSpace.degreeTerm_diffOp_eq_zero (n := e) (hw m)
      (component_mem m W.1)
      (component_mem e (fullSeries D)) (Or.inl h)
    rw [FullOpenSpace.degreeTerm_diffOp_of_mem_wheelsPart (hwp m)
      (component_mem e (fullSeries D)), if_pos rfl] at h0
    simp only [hTdef]
    rw [← FullOpenSpace.innerProduct_diffOp_left (hw m) (hd e), h0, map_zero,
      LinearMap.zero_apply, map_zero]
  have hright : ∀ e h, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ (d e)
      (component (FullOpenSpace.degreePart ℂ) h
        (fullSeries G * strutExponential c * W.1))) =
      ∑ z ∈ Finset.antidiagonal h, T e z := fun e h => by
    rw [component_mul, map_sum, map_sum]
  rw [component_seriesPairing_eq_sum _ _ n (4 * n) (6 * n) fun e f h => (hleft e f).trans
      (Finset.sum_eq_zero fun m _ => hT e (f, m) (by simp only; omega)),
    component_seriesPairing_eq_sum _ _ n (4 * n) (6 * n) fun e f h => (hright e f).trans
      (Finset.sum_eq_zero fun z hz => hT e z (by
        rw [Finset.mem_antidiagonal] at hz
        omega))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_congr rfl fun f _ => hright e f,
    GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (6 * n) (T e)
      fun z hz => hT e z (Or.inr hz)]
  refine Finset.sum_congr rfl fun f _ => (hleft e f).trans ?_
  rcases le_total (4 * e) (6 * n) with h | h
  · exact Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => hbig e f m (by
      simp only [Finset.mem_range] at hm; omega)
  · exact (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => hT e (f, m) (by
      simp only [Finset.mem_range] at hm ⊢; omega)).symm

/-- The weights of one strut between any two legs. -/
abbrev constWeights (c : ℂ) : Matrix (Colour 2) (Colour 2) ℂ := Matrix.of fun _ _ => c

/-- An open diagram glued through one weight with a scaled wheels element: the weight from the
wheels to the diagram scales the wheels, that from the wheels to themselves gives a scalar. -/
theorem glueSeries_constWeights (c s : ℂ) {j : ℕ} {y : OpenSpace ℂ}
    (hy : y ∈ OpenSpace.wheelsSpan ℂ j) :
    glueSeries (strutPairing (constWeights c)) (scaledWheelsColour s (1 : Colour 2))
        (atColour ℂ 0 y) =
      thetaExp (-(c * s ^ 2) / 48) *
        glueSeries (strutPairing (surgeryWeights c)) (scaledWheelsColour (c * s) (1 : Colour 2))
          (atColour ℂ 0 y) := by
  classical
  set A : Matrix (Colour 2) (Colour 2) ℂ := !![c, c * s; c * s, c * s ^ 2] with hA'
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hC : (constWeights c).IsSymm := Matrix.IsSymm.ext fun i j => rfl
  have hterm : ∀ i, strutPairing (constWeights c)
      (component _ i (scaledWheelsColour s (1 : Colour 2)) * atColour ℂ 0 y) =
      strutPairing A (component _ i (wheelsColour ℂ (1 : Colour 2)) * atColour ℂ 0 y) := fun i => by
    rw [component_scaledWheelsColour, smul_mul_assoc, map_smul,
      strutPairing_component_wheelsColour_mul_atColour hC (isSymm_surgeryWeights c)
        (by simp [surgeryWeights]) (by simp [surgeryWeights]) (by simp [surgeryWeights]) i hy,
      strutPairing_component_wheelsColour_mul_atColour hA (isSymm_surgeryWeights c)
        (by simp [surgeryWeights]) (by simp [surgeryWeights]) (by simp [surgeryWeights, hA']) i hy,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hri : 2 * r ≤ i := by
      have := Finset.mem_range.mp hr
      omega
    simp only [component_scaledWheelsColour, smul_mul_assoc, map_smul, mul_smul_comm, smul_smul]
    congr 1
    simp only [Matrix.of_apply, hA', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hri
    rw [show 2 * r + u - 2 * r = u by omega, pow_add, pow_mul, ← neg_mul, ← neg_mul, mul_pow,
      mul_pow]
    ring
  have hglue : glueSeries (strutPairing (constWeights c)) (scaledWheelsColour s (1 : Colour 2))
      (atColour ℂ 0 y) = glueSeries (strutPairing A) (wheelsColour ℂ (1 : Colour 2))
        (atColour ℂ 0 y) := by
    refine GradedCompletion.ext fun a => ?_
    simp only [component_glueSeries, hterm]
  rw [hglue, glueSeries_wheelsColour_single (u := (1 : Colour 2)) (w := (0 : Colour 2)) hA
    (isSymm_surgeryWeights c) (by simp [surgeryWeights]) (by simp [surgeryWeights])
    (by simp [surgeryWeights, hA']) hy (thetaExp (-(c * s ^ 2) / 48))
    (fun r => by rw [component_thetaExp_neg_div]; simp [hA'])]
  congr 2
  simp [hA', scaledWheelsColour_neg]

/-- **The gluing of `Ω_{x/q}` to itself.** -/
theorem seriesPairing_mul_scaledWheels_strutExponential
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1) {p : ℕ}
    {q : ℤ} (hq : q ≠ 0) :
    seriesPairing (fullSeries D * scaledWheels q.natAbs)
        (strutExponential (-(q : ℂ) / (2 * p))) =
      thetaExp (-1 / (48 * p * q)) *
        seriesPairing (fullSeries D)
          (scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  classical
  set c : ℂ := -(q : ℂ) / (2 * p) with hc
  have hqC : (q.natAbs : ℂ) = q ∨ (q.natAbs : ℂ) = -q := by
    rcases Int.natAbs_eq q with h | h
    · exact Or.inl ((Int.cast_natCast q.natAbs).symm.trans (congrArg Int.cast h.symm))
    · exact Or.inr (by
        rw [← Int.cast_natCast q.natAbs, ← Int.cast_neg]
        exact congrArg Int.cast (by omega))
  have hscaled : ∀ r : ℕ, ∃ S : GradedCompletion
      (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)),
      (∀ i, component _ i S ∈ OpenSpace.wheelsSpan ℂ i) ∧
      GradedCompletion.map (atColour ℂ (1 : Colour 2)) (atColour_mem_degreePart 1) S =
        scaledWheelsColour (r : ℂ)⁻¹ 1 ∧ fullSeries S = scaledWheels r := fun r => by
    refine ⟨GradedCompletion.mk _ fun d => ⟨(r : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ),
      Submodule.smul_mem _ _ (component_mem d _)⟩, fun i => ?_, ?_, ?_⟩
    · rw [component_mk]
      exact Submodule.smul_mem _ _ (OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ i)
    · refine GradedCompletion.ext fun d => ?_
      rw [GradedCompletion.component_map, component_mk, map_smul, component_scaledWheelsColour,
        component_wheelsColour, union_one_eq_atColour]
    · refine GradedCompletion.ext fun d => ?_
      rw [component_fullSeries, component_mk, map_smul, component_scaledWheels,
        FullOpenSpace.ofOpen_component_wheelsElement]
  obtain ⟨S, hS, hSmap, hSfull⟩ := hscaled q.natAbs
  obtain ⟨P, hP, hPmap, hPfull⟩ := hscaled p
  rw [← hSfull, ← hPfull]
  have hDS : ∀ e, atColour ℂ (0 : Colour 1) (component _ e (D * S)) ∈ strutFreePart ℂ 1 :=
    fun e => by
    rw [component_mul, map_sum]
    refine Submodule.sum_mem _ fun z _ => ?_
    rw [map_mul]
    exact mul_mem_strutFreePart (hD z.1)
      (strutlessPart_le_strutFreePart _ _ (atColour_mem_strutlessPart 0 (hS z.2)))
  have hone : ∀ i, component (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) i 1 ∈
      OpenSpace.wheelsSpan ℂ i := fun i => by
    rw [component_one]
    split_ifs with h
    · subst h
      exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  set c₀ : ℂ := -2 * c with hc₀
  refine GradedCompletion.ext fun n => ?_
  rw [show seriesPairing (fullSeries D * fullSeries S) (strutExponential c) =
      seriesPairing (fullSeries (D * S)) (fullSeries 1 * strutExponential c) by
    rw [fullSeries, fullSeries, fullSeries, fullSeries, map_mul, map_one, one_mul],
    component_seriesPairing_strutExponential hDS hone, map_one, ← hc₀]
  set V : ℕ × ℕ → Space ℂ Empty := fun z => Space.vertexProj ℂ Empty (2 * n)
    (strutPairing (constWeights c₀) (component _ z.2 (scaledWheelsColour ((q.natAbs : ℂ)⁻¹)
      (1 : Colour 2)) * atColour ℂ (0 : Colour 2) (component _ z.1 D))) with hVdef
  have hV : ∀ z, (2 * n < z.2 ∨ 4 * n < z.1 + z.2) → V z = 0 := by
    rintro ⟨j, i⟩ h
    have hspan := mem_span_legsOnVertices_of_atColour (component_mem j D) (hD j)
    simp only [hVdef]
    generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) j D = y
      at hspan ⊢
    induction hspan using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, hd, rfl⟩ := hx
      refine Space.vertexProj_of_mem_ne ℂ (e := i + Fintype.card C.V) ?_
        (strutPairing_mem_trivalentPart _ (mul_mem_strutlessPart
          (strutlessPart_mono (Set.subset_univ _) _ (component_scaledWheelsColour_mem _ _ i))
          (strutlessPart_mono (Set.subset_univ _) _ (atColour_mem_strutlessPart 0
            (Submodule.subset_span ⟨C, hC, rfl, rfl⟩)))))
      have hdeg : (Fintype.card C.V + Fintype.card C.L) / 2 = j := hd
      have hle := hC.card_le
      simp only at h
      omega
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb, add_zero]
    | smul r a _ ha => simp only [map_smul, mul_smul_comm, ha, smul_zero]
  have hleft : ∀ e, component (Space.degreePart ℂ) n (glueSeries (strutPairing (surgeryWeights c₀))
      1 (atColour ℂ (0 : Colour 2) (component _ e (D * S)))) = ∑ z ∈ Finset.antidiagonal e, V z :=
    fun e => by
    rw [component_glueSeries, Finset.sum_eq_single 0
      (fun i _ hi => by rw [component_one, if_neg hi, zero_mul, map_zero, map_zero])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h), component_zero_one, one_mul,
      component_mul, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
    have hS' := congrArg (component _ z.2) hSmap
    rw [GradedCompletion.component_map] at hS'
    rw [← hS', ← recolourHom_atColour (fun _ : Colour 1 => (0 : Colour 2)) 0
        (component _ z.1 D * component _ z.2 S),
      strutPairing_recolourHom]
    have hmul : atColour ℂ (0 : Colour 1) (component _ z.1 D * component _ z.2 S) =
        recolourHom (fun _ : Colour 2 => (0 : Colour 1))
          (atColour ℂ (1 : Colour 2) (component _ z.2 S) *
            atColour ℂ (0 : Colour 2) (component _ z.1 D)) := by
      rw [map_mul, map_mul, recolourHom_atColour, recolourHom_atColour,
        colouredOpenAlgebra.mul_comm ℂ 1]
    rw [hmul, strutPairing_recolourHom]
    congr 2
  rw [Finset.sum_congr rfl fun e _ => hleft e,
    GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (4 * n) V
      fun z hz => hV z (Or.inr hz)]
  have hsum : ∀ j, ∑ i ∈ Finset.range (4 * n + 1), V (j, i) =
      component (Space.degreePart ℂ) n (glueSeries (strutPairing (constWeights c₀))
        (scaledWheelsColour ((q.natAbs : ℂ)⁻¹) (1 : Colour 2))
        (atColour ℂ 0 (component _ j D))) := fun j => by
    rw [component_glueSeries]
    exact (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => hV (j, i) (Or.inl (by
      simp only [Finset.mem_range] at hi ⊢; omega))).symm
  have hscale : ∀ j, glueSeries (strutPairing (constWeights c₀))
      (scaledWheelsColour ((q.natAbs : ℂ)⁻¹) (1 : Colour 2)) (atColour ℂ 0 (component _ j D)) =
      thetaExp (-1 / (48 * p * q)) * glueSeries (strutPairing (surgeryWeights c₀))
        (scaledWheelsColour (p : ℂ)⁻¹ (1 : Colour 2)) (atColour ℂ 0 (component _ j D)) :=
    fun j => by
    have hspan := mem_span_legsOnVertices_of_atColour (component_mem j D) (hD j)
    generalize component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) j D = y
      at hspan ⊢
    induction hspan using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨C, hC, -, rfl⟩ := hx
      rw [glueSeries_constWeights c₀ _ (Submodule.subset_span ⟨C, hC, rfl, rfl⟩)]
      have hqq : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
      congr 2
      · rw [hc₀, hc]
        rcases hqC with h | h <;> rw [h] <;>
          rcases eq_or_ne (p : ℂ) 0 with hp | hp <;> simp [hp] <;> field_simp
      · rw [hc₀, hc]
        rcases hqC with h | h <;> rw [h]
        · congr 2
          field_simp
        · rw [← scaledWheelsColour_neg (p : ℂ)⁻¹]
          congr 2
          field_simp
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | smul r a _ ha => simp only [map_smul, mul_smul_comm, ha]
  simp only [hsum, hscale, component_mul, component_seriesPairing_strutExponential hD hP,
    hPmap, ← hc₀, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_antidiagonal] at hz
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_).symm
  rw [component_glueSeries_atColour_eq_zero (component_scaledWheelsColour_mem _ _)
    (by simp only [Finset.mem_range] at hj; omega) (component_mem j D) (hD j), mul_zero]

/-- A pairing is read through its terms in a box. -/
theorem component_seriesPairing_mul_eq_sum (E S Y : FullOpenSpace.Completed ℂ) (n : ℕ)
    (h : ∀ e i s, (4 * n < e ∨ 4 * n < i ∨ 4 * n < s) →
      Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
        (component (FullOpenSpace.degreePart ℂ) e E * component (FullOpenSpace.degreePart ℂ) i S)
        (component (FullOpenSpace.degreePart ℂ) s Y)) = 0) :
    component (Space.degreePart ℂ) n (seriesPairing (E * S) Y) =
      ∑ e ∈ Finset.range (4 * n + 1), ∑ i ∈ Finset.range (4 * n + 1),
        ∑ s ∈ Finset.range (4 * n + 1), Space.vertexProj ℂ Empty (2 * n)
          (FullOpenSpace.innerProduct ℂ
            (component (FullOpenSpace.degreePart ℂ) e E *
              component (FullOpenSpace.degreePart ℂ) i S)
            (component (FullOpenSpace.degreePart ℂ) s Y)) := by
  set V : ℕ → ℕ × ℕ → Space ℂ Empty := fun s z => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) z.1 E * component (FullOpenSpace.degreePart ℂ) z.2 S)
      (component (FullOpenSpace.degreePart ℂ) s Y)) with hV
  have hterm : ∀ d s, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) d (E * S))
      (component (FullOpenSpace.degreePart ℂ) s Y)) = ∑ z ∈ Finset.antidiagonal d, V s z :=
    fun d s => by rw [component_mul, map_sum, LinearMap.sum_apply, map_sum]
  rw [component_seriesPairing_eq_sum _ _ n (8 * n) (4 * n) fun d s hds => (hterm d s).trans
    (Finset.sum_eq_zero fun z hz => h z.1 z.2 s (by rw [Finset.mem_antidiagonal] at hz; omega))]
  simp only [hterm]
  rw [Finset.sum_comm]
  rw [show (∑ e ∈ Finset.range (4 * n + 1), ∑ i ∈ Finset.range (4 * n + 1),
      ∑ s ∈ Finset.range (4 * n + 1), V s (e, i)) =
    ∑ s ∈ Finset.range (4 * n + 1), ∑ e ∈ Finset.range (4 * n + 1),
      ∑ i ∈ Finset.range (4 * n + 1), V s (e, i) by
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (8 * n) (V s)
    fun z hz => h z.1 z.2 s (by omega)]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun e _ he => ?_).symm.trans
    (Finset.sum_congr rfl fun e _ =>
      (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm)
  · exact Finset.sum_eq_zero fun i _ =>
      h e i s (Or.inl (by simp only [Finset.mem_range] at he; omega))
  · exact h e i s (Or.inr (Or.inl (by simp only [Finset.mem_range] at hi; omega)))

/-- A product pairing with a series of three factors, read through its terms in a box. -/
theorem component_seriesPairing_eq_sum_right (E S Y : FullOpenSpace.Completed ℂ) (n : ℕ)
    (h : ∀ e i s, (4 * n < e ∨ 4 * n < i ∨ 4 * n < s) →
      Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
        (component (FullOpenSpace.degreePart ℂ) e E)
        (component (FullOpenSpace.degreePart ℂ) i S *
          component (FullOpenSpace.degreePart ℂ) s Y)) = 0) :
    component (Space.degreePart ℂ) n (seriesPairing E (S * Y)) =
      ∑ e ∈ Finset.range (4 * n + 1), ∑ i ∈ Finset.range (4 * n + 1),
        ∑ s ∈ Finset.range (4 * n + 1), Space.vertexProj ℂ Empty (2 * n)
          (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e E)
            (component (FullOpenSpace.degreePart ℂ) i S *
              component (FullOpenSpace.degreePart ℂ) s Y)) := by
  set V : ℕ → ℕ × ℕ → Space ℂ Empty := fun e z => Space.vertexProj ℂ Empty (2 * n)
    (FullOpenSpace.innerProduct ℂ (component (FullOpenSpace.degreePart ℂ) e E)
      (component (FullOpenSpace.degreePart ℂ) z.1 S *
        component (FullOpenSpace.degreePart ℂ) z.2 Y)) with hV
  have hterm : ∀ e d, Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ
      (component (FullOpenSpace.degreePart ℂ) e E)
      (component (FullOpenSpace.degreePart ℂ) d (S * Y))) = ∑ z ∈ Finset.antidiagonal d, V e z :=
    fun e d => by rw [component_mul, map_sum, map_sum]
  rw [component_seriesPairing_eq_sum _ _ n (4 * n) (8 * n) fun e d hed => (hterm e d).trans
    (Finset.sum_eq_zero fun z hz => h e z.1 z.2 (by rw [Finset.mem_antidiagonal] at hz; omega))]
  simp only [hterm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [GradedCompletion.sum_range_sum_antidiagonal_eq_sum_range_sum_range (8 * n) (V e)
    fun z hz => h e z.1 z.2 (by omega)]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm.trans
    (Finset.sum_congr rfl fun i _ =>
      (Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs => ?_).symm)
  · exact Finset.sum_eq_zero fun s _ =>
      h e i s (Or.inr (Or.inl (by simp only [Finset.mem_range] at hi; omega)))
  · exact h e i s (Or.inr (Or.inr (by simp only [Finset.mem_range] at hs; omega)))

end Aarhus

end
