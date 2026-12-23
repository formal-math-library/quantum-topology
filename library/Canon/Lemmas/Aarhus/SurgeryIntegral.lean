/-
The Gaussian integral of the rational surgery formula as a pairing with the surgery kernel.
-/
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.SurgeryPairingIntegral
import Canon.Lemmas.Jacobi.StrutlessSplit
import Canon.Lemmas.Jacobi.InverseWheels

/-!
# The surgery integral and the surgery kernel

The identity `∫ D ⊔ Ω_{x/q} ⊔ exp (p x² / 2q) = exp (-θ / 48pq) ⟨D, Ω_{x/p} exp (-q x² / 2p)⟩`
is extended from the diagrams with a leg on every component to all strutless series, as trivalent
graphs pass through both sides. Moving the operator of `Ω⁻¹` to the other side gives the kernel
`Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)` of the surgery formula.

## Main results

* `Aarhus.seriesPairing_mul_scaledWheels_of_strutless`: the identity for strutless series.
* `Aarhus.seriesPairing_inverseWheels_mul_scaledWheels`: the surgery integral as the pairing with the kernel.
-/

noncomputable section

namespace Jacobi.Space

variable {k : Type*} [Field k] [CharZero k]

/-- The part with `2 a` vertices of any product. -/
theorem vertexProj_mul' (z w : Space k Empty) (a : ℕ) :
    vertexProj k Empty (2 * a) (z * w) = ∑ x ∈ Finset.antidiagonal a,
      vertexProj k Empty (2 * x.1) z * vertexProj k Empty (2 * x.2) w := by
  induction z using Space.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [add_mul, map_add, hu, hv, Finset.sum_add_distrib]
  | hsmul r u hu => simp only [smul_mul_assoc, map_smul, hu, ← Finset.smul_sum]
  | hof n D =>
    induction w using Space.induction_on with
    | h0 => simp
    | hadd u v hu hv => simp only [mul_add, map_add, hu, hv, Finset.sum_add_distrib]
    | hsmul r u hu => simp only [mul_smul_comm, map_smul, hu, ← Finset.smul_sum]
    | hof m E =>
      exact GaussianParts.vertexProj_mul (of_mem_trivalentPart k n D) (of_mem_trivalentPart k m E) a

end Jacobi.Space

namespace Jacobi.FullOpenSpace

open GradedCompletion

variable {R : Type*} [CommRing R]

/-- The combinations of strutless graphs of degree `e`. -/
def strutlessDegreeSpan (R : Type*) [CommRing R] (e : ℕ) : Submodule R (FullOpenSpace R) :=
  Submodule.span R {x | ∃ (a b : ℕ) (G : Diagram (Fin a) (Fin b)),
    G.LegsOnVertices ∧ a + b = 2 * e ∧ x = cls R G}

/-- A term of a strutless series is a combination of strutless graphs of its degree. -/
theorem mem_strutlessDegreeSpan {e : ℕ} {x : FullOpenSpace R} (hx : x ∈ strutlessSpan R)
    (hd : x ∈ degreePart R e) : x ∈ strutlessDegreeSpan R e := by
  have h : degreeTerm R e x ∈ strutlessDegreeSpan R e := by
    clear hd
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, G, hG, rfl⟩ := hx
      rw [degreeTerm_of]
      split_ifs with h
      · exact Submodule.subset_span ⟨a, b, G, hG, h, (cls_fin a b G).symm⟩
      · exact Submodule.zero_mem _
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu
  rwa [degreeTerm_of_mem hd, if_pos rfl] at h

/-- A trivalent graph passes through the inner product with a strutless combination. -/
theorem innerProduct_ofSpace_mul_mem {K : Type*} [Field K] [CharZero K] (z : Space K Empty)
    {y : FullOpenSpace K} (hy : y ∈ strutlessSpan K) (u : FullOpenSpace K) :
    innerProduct K (ofSpace K Empty z * y) u = z * innerProduct K y u := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, G, hG, rfl⟩ := hy
    rw [← cls_fin]
    exact innerProduct_ofSpace_mul z G hG u
  | zero => simp
  | add v w _ _ hv hw => simp only [mul_add, map_add, LinearMap.add_apply, hv, hw]
  | smul r v _ hv => simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, hv]

end Jacobi.FullOpenSpace

namespace Aarhus

open Jacobi Jacobi.GaussianParts GradedCompletion

/-- The inner product of two graphs has few vertices. -/
theorem vertexProj_innerProduct_cls_eq_zero {V L W M : Type} [Fintype V] [Fintype L] [Fintype W]
    [Fintype M] [DecidableEq V] [DecidableEq L] [DecidableEq W] [DecidableEq M] (G : Diagram V L)
    (H : Diagram W M) {n : ℕ}
    (h : Fintype.card L ≠ Fintype.card M ∨ Fintype.card V + Fintype.card W ≠ 2 * n) :
    Space.vertexProj ℂ Empty (2 * n)
      (FullOpenSpace.innerProduct ℂ (FullOpenSpace.cls ℂ G) (FullOpenSpace.cls ℂ H)) = 0 := by
  rw [innerProduct_cls, map_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls, map_smul]
  refine smul_eq_zero_of_right _ (Space.vertexProj_of_mem_ne ℂ ?_
    (Space.cls_mem_trivalentPart ℂ _))
  have hl := Fintype.card_congr φ
  simp only [Fintype.card_sum]
  omega

variable {e i s n : ℕ} {x g : FullOpenSpace ℂ}

/-- The terms of a strutless series times wheels, paired with struts, are few. -/
theorem vertexProj_innerProduct_mul_left_eq_zero (hx : x ∈ FullOpenSpace.strutlessDegreeSpan ℂ e)
    (hg : g ∈ FullOpenSpace.wheelsPart ℂ i) (h : 4 * n < e ∨ 4 * n < i ∨ 4 * n < s) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ (x * g)
      (FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, G, hG, hd, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨H, -, rfl⟩ := hg
      rw [← FullOpenSpace.cls_fin i i H, FullOpenSpace.cls_mul_cls, ← cls_strutEnds]
      refine vertexProj_innerProduct_cls_eq_zero _ _ ?_
      have hle := hG.card_le
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hle ⊢
      omega
    | zero => simp
    | add u v _ _ hu hv => simp only [mul_add, map_add, LinearMap.add_apply, hu, hv, add_zero]
    | smul r u _ hu => simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, hu, smul_zero]
  | zero => simp
  | add u v _ _ hu hv => simp only [add_mul, map_add, LinearMap.add_apply, hu, hv, add_zero]
  | smul r u _ hu => simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, hu, smul_zero]

/-- The terms of a strutless series paired with wheels and struts are few. -/
theorem vertexProj_innerProduct_mul_right_eq_zero (hx : x ∈ FullOpenSpace.strutlessDegreeSpan ℂ e)
    (hg : g ∈ FullOpenSpace.wheelsPart ℂ i) (h : 4 * n < e ∨ 4 * n < i ∨ 4 * n < s) :
    Space.vertexProj ℂ Empty (2 * n) (FullOpenSpace.innerProduct ℂ x
      (g * FullOpenSpace.of ℂ 0 2 OpenGraph.strut ^ s)) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, G, hG, hd, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨H, -, rfl⟩ := hg
      rw [← FullOpenSpace.cls_fin i i H, ← cls_strutEnds, FullOpenSpace.cls_mul_cls]
      refine vertexProj_innerProduct_cls_eq_zero _ _ ?_
      have hle := hG.card_le
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hle ⊢
      omega
    | zero => simp
    | add u v _ _ hu hv => simp only [add_mul, map_add, hu, hv, add_zero]
    | smul r u _ hu => simp only [smul_mul_assoc, map_smul, hu, smul_zero]
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_zero]
  | smul r u _ hu => simp only [map_smul, LinearMap.smul_apply, hu, smul_zero]

/-- A scaled wheels element read with a leg on every component. -/
theorem exists_scaledSeries (r : ℕ) :
    ∃ S : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)),
      (∀ i, component _ i S ∈ OpenSpace.wheelsSpan ℂ i) ∧ fullSeries S = scaledWheels r := by
  refine ⟨GradedCompletion.mk _ fun d => ⟨(r : ℂ)⁻¹ ^ d • component _ d (wheelsElement ℂ),
    Submodule.smul_mem _ _ (component_mem d _)⟩, fun i => ?_, ?_⟩
  · rw [component_mk]
    exact Submodule.smul_mem _ _ (OpenSpace.component_wheelsElement_mem_wheelsSpan ℂ i)
  · refine GradedCompletion.ext fun d => ?_
    rw [component_fullSeries, component_mk, map_smul, component_scaledWheels,
      FullOpenSpace.ofOpen_component_wheelsElement]

/-- The inverse of the wheels element read with a leg on every component. -/
theorem exists_inverseWheelsSeries :
    ∃ H : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)),
      (∀ i, component _ i H ∈ OpenSpace.wheelsSpan ℂ i) ∧
        fullSeries H = GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) := by
  obtain ⟨H, hH, -, hHfull⟩ := exists_surgerySeries 0 _ (Or.inl rfl)
  refine ⟨H, hH, hHfull.trans ?_⟩
  have h1 : scaledWheels 0 = 1 := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_scaledWheels, component_one]
    rcases d with _ | d
    · rw [pow_zero, one_smul, FullOpenSpace.component_zero_wheels, if_pos rfl]
    · simp
  rw [h1, mul_one]

/-- **The gluing of `Ω_{x/q}` to itself, for every strutless series.** -/
theorem seriesPairing_mul_scaledWheels_of_strutless {E : FullOpenSpace.Completed ℂ}
    (hE : E ∈ FullOpenSpace.strutlessSeries ℂ) {p : ℕ} {q : ℤ} (hq : q ≠ 0) :
    seriesPairing (E * scaledWheels q.natAbs) (strutExponential (-(q : ℂ) / (2 * p))) =
      thetaExp (-1 / (48 * p * q)) *
        seriesPairing E (scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  classical
  set c : ℂ := -(q : ℂ) / (2 * p)
  have hwheel : ∀ r d, component (FullOpenSpace.degreePart ℂ) d (scaledWheels r) ∈
      FullOpenSpace.wheelsPart ℂ d := fun r d => by
    rw [component_scaledWheels]
    exact Submodule.smul_mem _ _ (FullOpenSpace.component_wheels_mem ℂ d)
  -- The boxes of terms of the two sides, as functions of one term of the series.
  let LL : ℕ → FullOpenSpace ℂ → Space ℂ Empty := fun m x =>
    ∑ i ∈ Finset.range (4 * m + 1), ∑ s ∈ Finset.range (4 * m + 1),
      Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ
        (x * component (FullOpenSpace.degreePart ℂ) i (scaledWheels q.natAbs))
        (component (FullOpenSpace.degreePart ℂ) s (strutExponential c)))
  let RR : ℕ → FullOpenSpace ℂ → Space ℂ Empty := fun m x =>
    ∑ i ∈ Finset.range (4 * m + 1), ∑ s ∈ Finset.range (4 * m + 1),
      Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ x
        (component (FullOpenSpace.degreePart ℂ) i (scaledWheels p) *
          component (FullOpenSpace.degreePart ℂ) s (strutExponential c)))
  have hL0 : ∀ {x e i s m}, x ∈ FullOpenSpace.strutlessDegreeSpan ℂ e →
      (4 * m < e ∨ 4 * m < i ∨ 4 * m < s) →
      Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ
        (x * component (FullOpenSpace.degreePart ℂ) i (scaledWheels q.natAbs))
        (component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) = 0 :=
    fun hx h => by
      rw [component_strutExponential, map_smul, map_smul,
        vertexProj_innerProduct_mul_left_eq_zero hx (hwheel _ _) h, smul_zero]
  have hR0 : ∀ {x e i s m}, x ∈ FullOpenSpace.strutlessDegreeSpan ℂ e →
      (4 * m < e ∨ 4 * m < i ∨ 4 * m < s) →
      Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ x
        (component (FullOpenSpace.degreePart ℂ) i (scaledWheels p) *
          component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) = 0 :=
    fun hx h => by
      rw [component_strutExponential, mul_smul_comm, map_smul, map_smul,
        vertexProj_innerProduct_mul_right_eq_zero hx (hwheel _ _) h, smul_zero]
  have hterm : ∀ {X : FullOpenSpace.Completed ℂ}, X ∈ FullOpenSpace.strutlessSeries ℂ → ∀ d,
      component (FullOpenSpace.degreePart ℂ) d X ∈ FullOpenSpace.strutlessDegreeSpan ℂ d :=
    fun hX d => FullOpenSpace.mem_strutlessDegreeSpan (hX d) (component_mem d _)
  have hLsum : ∀ {X : FullOpenSpace.Completed ℂ}, X ∈ FullOpenSpace.strutlessSeries ℂ → ∀ m,
      component (Space.degreePart ℂ) m
        (seriesPairing (X * scaledWheels q.natAbs) (strutExponential c)) =
      ∑ e ∈ Finset.range (4 * m + 1), LL m (component (FullOpenSpace.degreePart ℂ) e X) :=
    fun hX m => component_seriesPairing_mul_eq_sum _ _ _ m fun e i s h => hL0 (hterm hX e) h
  have hRsum : ∀ {X : FullOpenSpace.Completed ℂ}, X ∈ FullOpenSpace.strutlessSeries ℂ → ∀ m,
      component (Space.degreePart ℂ) m
        (seriesPairing X (scaledWheels p * strutExponential c)) =
      ∑ e ∈ Finset.range (4 * m + 1), RR m (component (FullOpenSpace.degreePart ℂ) e X) :=
    fun hX m => component_seriesPairing_eq_sum_right _ _ _ m fun e i s h => hR0 (hterm hX e) h
  -- One diagram with a leg on every component.
  have hopen : ∀ (C : TangleDiagram Unit), C.graph.LegsOnVertices → ∀ m,
      LL m (FullOpenSpace.cls ℂ C.graph) = ∑ z ∈ Finset.antidiagonal m,
        component (Space.degreePart ℂ) z.1 (thetaExp (-1 / (48 * p * q))) *
          RR z.2 (FullOpenSpace.cls ℂ C.graph) := by
    intro C hC m
    set D : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk)) :=
      ofHomogeneous _ C.degree ⟨TangleSpace.of ℂ _ C, TangleSpace.of_mem_degreePart ℂ _ C⟩ with hDd
    have hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1 := fun e => by
      rw [hDd, component_ofHomogeneous]
      split_ifs
      · exact strutlessPart_le_strutFreePart _ _
          (atColour_mem_strutlessPart 0 (Submodule.subset_span ⟨C, hC, rfl, rfl⟩))
      · rw [map_zero]; exact Submodule.zero_mem _
    have hX : fullSeries D ∈ FullOpenSpace.strutlessSeries ℂ :=
      component_fullSeries_mem_strutlessSpan hD
    have hcomp : ∀ e, component (FullOpenSpace.degreePart ℂ) e (fullSeries D) =
        if e = C.degree then FullOpenSpace.cls ℂ C.graph else 0 := fun e => by
      rw [component_fullSeries, hDd, component_ofHomogeneous]
      split_ifs
      · exact FullOpenSpace.ofOpen_of C
      · rw [map_zero]
    have hmemC : FullOpenSpace.cls ℂ C.graph ∈ FullOpenSpace.strutlessDegreeSpan ℂ C.degree := by
      have := hterm hX C.degree
      rwa [hcomp, if_pos rfl] at this
    have hLL : ∀ a, component (Space.degreePart ℂ) a
        (seriesPairing (fullSeries D * scaledWheels q.natAbs) (strutExponential c)) =
        LL a (FullOpenSpace.cls ℂ C.graph) := fun a => by
      rw [hLsum hX a, Finset.sum_eq_single C.degree (fun e _ he => by simp [LL, hcomp, he])
        (fun hnot => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => by
          rw [hcomp, if_pos rfl]
          exact hL0 hmemC (Or.inl (by simp only [Finset.mem_range] at hnot; omega))),
        hcomp, if_pos rfl]
    have hRR : ∀ a, component (Space.degreePart ℂ) a
        (seriesPairing (fullSeries D) (scaledWheels p * strutExponential c)) =
        RR a (FullOpenSpace.cls ℂ C.graph) := fun a => by
      rw [hRsum hX a, Finset.sum_eq_single C.degree (fun e _ he => by simp [RR, hcomp, he])
        (fun hnot => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => by
          rw [hcomp, if_pos rfl]
          exact hR0 hmemC (Or.inl (by simp only [Finset.mem_range] at hnot; omega))),
        hcomp, if_pos rfl]
    rw [← hLL, seriesPairing_mul_scaledWheels_strutExponential hD hq, component_mul]
    exact Finset.sum_congr rfl fun z _ => by rw [hRR]
  -- A trivalent graph passes through both boxes.
  have hgen : ∀ (e : ℕ) (x : FullOpenSpace ℂ), x ∈ FullOpenSpace.strutlessDegreeSpan ℂ e → ∀ m,
      LL m x = ∑ z ∈ Finset.antidiagonal m,
        component (Space.degreePart ℂ) z.1 (thetaExp (-1 / (48 * p * q))) * RR z.2 x := by
    intro e x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, G, hG, -, rfl⟩ := hx
      obtain ⟨z₀, C, hC, hz⟩ := FullOpenSpace.exists_cls_eq_ofSpace_mul (k := ℂ) G hG
      rw [hz]
      have hC' : C.graph.LegsOnVertices := hC
      set K := FullOpenSpace.cls ℂ C.graph
      have hmemK : ∃ d, K ∈ FullOpenSpace.strutlessDegreeSpan ℂ d := by
        have hdeg : (Fintype.card C.V + Fintype.card C.L) = 2 * C.degree := by
          obtain ⟨r, hr⟩ := C.even_card_halfEdge
          unfold TangleDiagram.degree
          omega
        refine ⟨C.degree, FullOpenSpace.mem_strutlessDegreeSpan ?_
          (FullOpenSpace.cls_mem_degreePart hdeg _)⟩
        exact FullOpenSpace.cls_mem_strutlessSpan hC'
      obtain ⟨d₀, hK⟩ := hmemK
      have hLz : ∀ m, LL m (FullOpenSpace.ofSpace ℂ Empty z₀ * K) =
          ∑ u ∈ Finset.antidiagonal m, Space.vertexProj ℂ Empty (2 * u.1) z₀ * LL u.2 K := by
        intro m
        simp only [LL, mul_assoc]
        have hsplit : ∀ i s, Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ
            (FullOpenSpace.ofSpace ℂ Empty z₀ *
              (K * component (FullOpenSpace.degreePart ℂ) i (scaledWheels q.natAbs)))
            (component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) =
            ∑ u ∈ Finset.antidiagonal m, Space.vertexProj ℂ Empty (2 * u.1) z₀ *
              Space.vertexProj ℂ Empty (2 * u.2) (FullOpenSpace.innerProduct ℂ
                (K * component (FullOpenSpace.degreePart ℂ) i (scaledWheels q.natAbs))
                (component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) := fun i s => by
          rw [FullOpenSpace.innerProduct_ofSpace_mul_mem z₀ (FullOpenSpace.mul_mem_strutlessSpan
            (FullOpenSpace.cls_mem_strutlessSpan hC')
            (FullOpenSpace.wheelsPart_le_strutlessSpan i (hwheel _ i))), Space.vertexProj_mul']
        simp only [hsplit, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_antidiagonal] at hu
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm.trans
          (Finset.sum_congr rfl fun i _ =>
            (Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs => ?_).symm)
        · exact Finset.sum_eq_zero fun s _ => by
            rw [hL0 hK (Or.inr (Or.inl (by simp only [Finset.mem_range] at hi; omega))), mul_zero]
        · rw [hL0 hK (Or.inr (Or.inr (by simp only [Finset.mem_range] at hs; omega))), mul_zero]
      have hRz : ∀ m, RR m (FullOpenSpace.ofSpace ℂ Empty z₀ * K) =
          ∑ u ∈ Finset.antidiagonal m, Space.vertexProj ℂ Empty (2 * u.1) z₀ * RR u.2 K := by
        intro m
        simp only [RR]
        have hsplit : ∀ i s, Space.vertexProj ℂ Empty (2 * m) (FullOpenSpace.innerProduct ℂ
            (FullOpenSpace.ofSpace ℂ Empty z₀ * K)
            (component (FullOpenSpace.degreePart ℂ) i (scaledWheels p) *
              component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) =
            ∑ u ∈ Finset.antidiagonal m, Space.vertexProj ℂ Empty (2 * u.1) z₀ *
              Space.vertexProj ℂ Empty (2 * u.2) (FullOpenSpace.innerProduct ℂ K
                (component (FullOpenSpace.degreePart ℂ) i (scaledWheels p) *
                  component (FullOpenSpace.degreePart ℂ) s (strutExponential c))) := fun i s => by
          rw [FullOpenSpace.innerProduct_ofSpace_mul_mem z₀ (FullOpenSpace.cls_mem_strutlessSpan hC'),
            Space.vertexProj_mul']
        simp only [hsplit, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_antidiagonal] at hu
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm.trans
          (Finset.sum_congr rfl fun i _ =>
            (Finset.sum_subset (Finset.range_mono (by omega)) fun s _ hs => ?_).symm)
        · exact Finset.sum_eq_zero fun s _ => by
            rw [hR0 hK (Or.inr (Or.inl (by simp only [Finset.mem_range] at hi; omega))), mul_zero]
        · rw [hR0 hK (Or.inr (Or.inr (by simp only [Finset.mem_range] at hs; omega))), mul_zero]
      -- Associativity of the products, in the completed algebra of trivalent graphs.
      have hmem : ∀ (F : ℕ → FullOpenSpace ℂ → Space ℂ Empty), (F = LL ∨ F = RR) → ∀ a y,
          F a y ∈ Space.degreePart ℂ a := by
        rintro F (rfl | rfl) a y <;>
          exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun s _ =>
            Space.vertexProj_mem ℂ (2 * a) _
      let zs : Space.Completed ℂ := GradedCompletion.mk _ fun a =>
        ⟨Space.vertexProj ℂ Empty (2 * a) z₀, Space.vertexProj_mem ℂ (2 * a) z₀⟩
      let sR : Space.Completed ℂ := GradedCompletion.mk _ fun a =>
        ⟨RR a K, hmem RR (Or.inr rfl) a K⟩
      let sL : Space.Completed ℂ := GradedCompletion.mk _ fun a =>
        ⟨LL a K, hmem LL (Or.inl rfl) a K⟩
      have hzs : ∀ a, component (Space.degreePart ℂ) a zs = Space.vertexProj ℂ Empty (2 * a) z₀ :=
        fun a => component_mk _ a
      have hsR : ∀ a, component (Space.degreePart ℂ) a sR = RR a K := fun a => component_mk _ a
      have hsL : ∀ a, component (Space.degreePart ℂ) a sL = LL a K := fun a => component_mk _ a
      have heq : sL = thetaExp (-1 / (48 * p * q)) * sR := GradedCompletion.ext fun a => by
        rw [component_mul, hsL, hopen C hC' a]
        simp only [hsR, K]
      intro m
      have h1 : component (Space.degreePart ℂ) m (zs * sL) =
          LL m (FullOpenSpace.ofSpace ℂ Empty z₀ * K) := by
        rw [component_mul, hLz]
        simp only [hzs, hsL]
      rw [← h1, heq, mul_left_comm, component_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [component_mul, hRz]
      simp only [hzs, hsR]
    | zero => intro m; simp [LL, RR]
    | add u v _ _ hu hv =>
      intro m
      have hL : LL m (u + v) = LL m u + LL m v := by
        simp only [LL, add_mul, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      have hR : ∀ a, RR a (u + v) = RR a u + RR a v := fun a => by
        simp only [RR, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      simp only [hL, hR, mul_add, Finset.sum_add_distrib, hu m, hv m]
    | smul r u _ hu =>
      intro m
      have hL : LL m (r • u) = r • LL m u := by
        simp only [LL, smul_mul_assoc, map_smul, LinearMap.smul_apply, Finset.smul_sum]
      have hR : ∀ a, RR a (r • u) = r • RR a u := fun a => by
        simp only [RR, map_smul, LinearMap.smul_apply, Finset.smul_sum]
      simp only [hL, hR, mul_smul_comm, ← Finset.smul_sum, hu m]
  refine GradedCompletion.ext fun n => ?_
  rw [hLsum hE n, component_mul,
    Finset.sum_congr rfl fun e _ => hgen e _ (hterm hE e) n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_antidiagonal] at hz
  rw [hRsum hE z.2, Finset.mul_sum]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun e _ he => ?_).symm
  rw [show RR z.2 (component (FullOpenSpace.degreePart ℂ) e E) = 0 from
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ =>
      hR0 (hterm hE e) (Or.inl (by simp only [Finset.mem_range] at he; omega)), mul_zero]

/-- **An operator of wheels inside the surgery integral** moves to the kernel: for a series `D`
without struts and the operator of a series `W` of wheels. -/
theorem seriesPairing_completedDiffOp_mul_scaledWheels
    {D H : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1)
    (hH : ∀ i, component _ i H ∈ OpenSpace.wheelsSpan ℂ i) (W : FullOpenSpace.strutlessSeries ℂ)
    (hW : W.1 = fullSeries H) {p : ℕ} {q : ℤ} (hq : q ≠ 0) :
    seriesPairing (FullOpenSpace.completedDiffOp ℂ W (fullSeries D) * scaledWheels q.natAbs)
        (strutExponential (-(q : ℂ) / (2 * p))) =
      thetaExp (-1 / (48 * p * q)) * seriesPairing (fullSeries D)
        (W.1 * scaledWheels p * strutExponential (-(q : ℂ) / (2 * p))) := by
  have hWp : ∀ m, component (FullOpenSpace.degreePart ℂ) m W.1 ∈
      FullOpenSpace.wheelsPart ℂ m := fun m => by
    rw [hW, component_fullSeries]
    exact ofOpen_mem_wheelsPart (hH m) (component_mem m H)
  have hE : FullOpenSpace.completedDiffOp ℂ W (fullSeries D) ∈ FullOpenSpace.strutlessSeries ℂ :=
    fun d => by
    rw [FullOpenSpace.component_completedDiffOp_of_wheelsPart _ hWp]
    exact Submodule.sum_mem _ fun m _ =>
      FullOpenSpace.diffOp_mem_strutlessSpan (W.2 m) (component_fullSeries_mem_strutlessSpan hD d)
  obtain ⟨P, hP, hPfull⟩ := exists_scaledSeries p
  rw [seriesPairing_mul_scaledWheels_of_strutless hE hq, ← hPfull,
    seriesPairing_completedDiffOp hD hP hH W hW]
  congr 2
  exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

/-- **The surgery integral as the pairing with the surgery kernel**: for a series `D` without
struts, the integral of `Ω̂⁻¹ D ⊔ Ω_{x/q} ⊔ exp (p x² / 2q)` is `exp (-θ / 48pq)` times the
pairing of `D` with `Ω_x⁻¹ Ω_{x/p} exp (-q x² / 2p)`. -/
theorem seriesPairing_inverseWheels_mul_scaledWheels
    {D : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))}
    (hD : ∀ e, atColour ℂ (0 : Colour 1) (component _ e D) ∈ strutFreePart ℂ 1) {p : ℕ}
    {q : ℤ} (hq : q ≠ 0) :
    seriesPairing (FullOpenSpace.completedDiffOp ℂ ⟨GradedCompletion.exp
          (-FullOpenSpace.wheelSeries ℂ), FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
          (fullSeries D) * scaledWheels q.natAbs)
        (strutExponential (-(q : ℂ) / (2 * p))) =
      thetaExp (-1 / (48 * p * q)) * seriesPairing (fullSeries D)
        (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p *
          strutExponential (-(q : ℂ) / (2 * p))) := by
  obtain ⟨H, hH, hHfull⟩ := exists_inverseWheelsSeries
  exact seriesPairing_completedDiffOp_mul_scaledWheels hD hH _ hHfull.symm hq

end Aarhus

end
