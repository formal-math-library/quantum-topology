/-
Tests for the topological metrics of open-closed topological field theories.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.TopologicalMetric
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.Lemmas.OpenClosedTFT.ComplexColouringTheory
import Canon.Lemmas.OpenClosedTFT.DisjointAnnuli
import Canon.Lemmas.OpenClosedTFT.RankOneProducts

/-!
Tests for the topological metrics: the scalar theory multiplies and zero is not its metric; the
metrics are unique; in a theory they are graded symmetric; the first listed string gives the
first argument, and `ρ a b` takes the string from `b` to `a` first; surfaces other than the
cylinder and the half-strip do not matter.  The theory of a finite set of colours `X`, whose
state spaces are `X → ℂ`, has the metrics `∑ c, x c * y c`, which are non-degenerate.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.MetricSanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open Surface.CutExamples OpenClosedAnnulus OpenClosedHalfStrip
open scoped Manifold ContDiff

variable {L : Type}

/-- **The scalar theory.**  Both metrics multiply. -/
theorem isTopologicalMetric_scalarTheory (L : Type) :
    IsTopologicalMetric (fun _ : Option (L × L) => ℂ)
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h)
      (LinearMap.mul ℂ ℂ) fun _ _ => LinearMap.mul ℂ ℂ :=
  ⟨fun S _ _ h _ x => (scalarTheory_amplitude S h x).trans (Fin.prod_univ_two x),
    fun _ _ S _ _ h _ x => (scalarTheory_amplitude S h x).trans (Fin.prod_univ_two x)⟩

/-- **One pair of metrics.**  The metrics of the same products are equal, as there are a
cylinder and a half-strip. -/
theorem isTopologicalMetric_unique {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)]
    {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}
    {η η' : H none →ₗ[ℂ] H none →ₗ[ℂ] ℂ}
    {ρ ρ' : ∀ a b : L, H (some (b, a)) →ₗ[ℂ] H (some (a, b)) →ₗ[ℂ] ℂ}
    (hm : IsTopologicalMetric H Φ η ρ) (hm' : IsTopologicalMetric H Φ η' ρ') :
    η = η' ∧ ρ = ρ' := by
  refine ⟨LinearMap.ext fun x => LinearMap.ext fun y => ?_,
    funext fun a => funext fun b => LinearMap.ext fun x => LinearMap.ext fun y => ?_⟩
  · exact (hm.1 _ _ _ isEnumeration_twoIncoming ⟨annulusHomeomorph⟩ ![x, y]).symm.trans
      (hm'.1 _ _ _ isEnumeration_twoIncoming ⟨annulusHomeomorph⟩ ![x, y])
  · let z : ∀ i, H (![some (b, a), some (a, b)] i) := Fin.cons x (Fin.cons y fun i => i.elim0)
    exact (hm.2 a b _ _ _ (isEnumeration_strip_incoming a b _) nonempty_homeomorph_square
      z).symm.trans
      (hm'.2 a b _ _ _ (isEnumeration_strip_incoming a b _) nonempty_homeomorph_square z)

/-- **The zero forms are not the metrics of the scalar theory.** -/
theorem not_isTopologicalMetric_scalarTheory_zero (L : Type) :
    ¬ IsTopologicalMetric (fun _ : Option (L × L) => ℂ)
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h) (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)
      fun _ _ => (0 : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) := fun h => by
  have he := LinearMap.congr_fun₂
    (isTopologicalMetric_unique (isTopologicalMetric_scalarTheory L) h).1 (1 : ℂ) (1 : ℂ)
  have he' : (1 : ℂ) * 1 = 0 := he
  rw [one_mul] at he'
  exact one_ne_zero he'

/-- **The sign is fixed.**  Minus the multiplication is not the bulk metric of the scalar
theory. -/
theorem not_isTopologicalMetric_scalarTheory_neg (L : Type) :
    ¬ IsTopologicalMetric (fun _ : Option (L × L) => ℂ)
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h)
      (-LinearMap.mul ℂ ℂ) (fun _ _ => LinearMap.mul ℂ ℂ) := fun h => by
  have he := LinearMap.congr_fun₂
    (isTopologicalMetric_unique (isTopologicalMetric_scalarTheory L) h).1 (1 : ℂ) (1 : ℂ)
  have he' : (1 : ℂ) * 1 = -((1 : ℂ) * 1) := he
  norm_num at he'

/-- **Graded symmetry of the bulk metric**, if all metrics are even. -/
theorem bulkMetric_graded_symm (T : OpenClosedTopologicalFieldTheory.{0} L)
    (hT : ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ)
    {η : T.H none →ₗ[ℂ] T.H none →ₗ[ℂ] ℂ}
    {ρ : ∀ a b : L, T.H (some (b, a)) →ₗ[ℂ] T.H (some (a, b)) →ₗ[ℂ] ℂ}
    (hm : IsTopologicalMetric T.H (fun {_ _ _ _} S {_ _} h => T.Φ S h) η ρ)
    {e f : ZMod 2} {x y : T.H none} (hx : x ∈ (T.grading none).part e)
    (hy : y ∈ (T.grading none).part f) : η x y = (-1 : ℂ) ^ (e * f).val * η y x := by
  have hxy : ∀ i, (![x, y] : Fin 2 → T.H none) i ∈
      (T.grading none).part ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h0 := isEnumeration_twoIncoming (L := L)
  have h1 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) (Sanity.Φ_swap_inc T hT h0 hxy)
  rw [map_smul, hm.1 _ _ _ h0 ⟨annulusHomeomorph⟩,
    hm.1 _ _ _ (Sanity.isEnumeration_comp_inc _ h0 (Equiv.swap 0 1)) ⟨annulusHomeomorph⟩] at h1
  exact h1

/-- The boundary metric read on an enumeration whose sectors are written in another way. -/
theorem boundaryMetric_eq (T : OpenClosedTopologicalFieldTheory.{0} L)
    {η : T.H none →ₗ[ℂ] T.H none →ₗ[ℂ] ℂ}
    {ρ : ∀ a b : L, T.H (some (b, a)) →ₗ[ℂ] T.H (some (a, b)) →ₗ[ℂ] ℂ}
    (hm : IsTopologicalMetric T.H (fun {_ _ _ _} S {_ _} h => T.Φ S h) η ρ) (a b : L)
    {S : OpenClosedBorderedSurface.{0} L} {inc : Fin 2 → Fin S.n} {out : Fin 0 → Fin S.n}
    {a' : Fin 2 → Option (L × L)} (ha : a' = ![some (b, a), some (a, b)])
    (h : IsEnumeration S a' (fun _ => none) inc out)
    (hS : Nonempty (S.W ≃ₜ unitInterval × unitInterval)) {z : ∀ i, T.H (a' i)}
    {x : T.H (some (b, a))} {y : T.H (some (a, b))} (hz₀ : HEq (z 0) x) (hz₁ : HEq (z 1) y) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (T.Φ S h (⨂ₜ[ℂ] i, z i)) = ρ a b x y := by
  subst ha
  cases hz₀
  cases hz₁
  exact hm.2 a b S inc out h hS z

/-- **Graded symmetry of the boundary metrics**, if all metrics are even.  Exchanging the labels
exchanges the two arguments, with the sign `-1` when both states are odd. -/
theorem boundaryMetric_graded_symm (T : OpenClosedTopologicalFieldTheory.{0} L)
    (hT : ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ)
    {η : T.H none →ₗ[ℂ] T.H none →ₗ[ℂ] ℂ}
    {ρ : ∀ a b : L, T.H (some (b, a)) →ₗ[ℂ] T.H (some (a, b)) →ₗ[ℂ] ℂ}
    (hm : IsTopologicalMetric T.H (fun {_ _ _ _} S {_ _} h => T.Φ S h) η ρ) (a b : L)
    {e f : ZMod 2} {x : T.H (some (b, a))} {y : T.H (some (a, b))}
    (hx : x ∈ (T.grading (some (b, a))).part e) (hy : y ∈ (T.grading (some (a, b))).part f) :
    ρ a b x y = (-1 : ℂ) ^ (e * f).val * ρ b a y x := by
  let z : ∀ i, T.H (![some (b, a), some (a, b)] i) := Fin.cons x (Fin.cons y fun i => i.elim0)
  have hz : ∀ i, z i ∈ (T.grading (![some (b, a), some (a, b)] i)).part
      ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h0 := isEnumeration_strip_incoming a b fun _ : Fin 0 => (none : Option (L × L))
  have h' := Sanity.isEnumeration_comp_inc _ h0 (Equiv.swap 0 1)
  have hσ : (Equiv.swap (0 : Fin 2) 1).IsStringAdmissible
      (fun i => (![some (b, a), some (a, b)] i).isSome) (∀ _ : Fin 0, (none : Option (L × L)) =
        none) := by
    have ha : ∀ i : Fin 2, (![some (b, a), some (a, b)] i).isSome = true := by
      intro i
      fin_cases i <;> rfl
    refine Or.inr ⟨fun j => rfl, fun i hi => ?_, 1, fun i _ => ?_⟩
    · beta_reduce at hi
      rw [ha i] at hi
      exact Bool.noConfusion hi
    · simp only [ha, true_and]
      fin_cases i <;> decide
  have hp := LinearMap.congr_fun ((T.perm_in (Equiv.swap 0 1) h0 h' hσ).eq hT) (⨂ₜ[ℂ] i, z i)
  rw [LinearMap.comp_apply, gradedReindex_tprod
    (fun i => T.grading (![some (b, a), some (a, b)] i)) (Equiv.swap 0 1) hz,
    Sanity.koszulSign_swap, map_smul] at hp
  have h1 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0)) hp
  rw [map_smul, hm.2 a b _ _ _ h0 nonempty_homeomorph_square z,
    boundaryMetric_eq T hm b a (by funext i; fin_cases i <;> rfl) h' nonempty_homeomorph_square
      (x := y) (y := x) HEq.rfl HEq.rfl] at h1
  exact h1.symm

/-- The form `x, y ↦ ∑ c, x c * y c` on the functions on a finite set. -/
def colourForm (X : Type) [Fintype X] : (X → ℂ) →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => ∑ c, x c * y c)
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun r x y => by simp [mul_assoc, Finset.mul_sum])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun r x y => by simp [mul_left_comm, Finset.mul_sum])

/-- **The theory of a finite set of colours.**  All its state spaces are the functions on `X`,
and both metrics are `∑ c, x c * y c`. -/
theorem isTopologicalMetric_colouringTheory (L X : Type) [Fintype X] [DecidableEq X] :
    IsTopologicalMetric (fun _ : Option (L × L) => X → ℂ)
      (fun {_ _ _ _} S {_ _} h => (colouringTheory L X).Φ S h)
      (colourForm X) fun _ _ => colourForm X := by
  refine ⟨fun S inc out h hS x => ?_, fun a b S inc out h hS x => ?_⟩
  · obtain ⟨e⟩ := hS
    have : ConnectedSpace (Circle × unitInterval) := inferInstance
    have : ConnectedSpace S.W := e.symm.surjective.connectedSpace e.symm.continuous
    refine (colouringTheory_amplitude (m := 1) S h x).trans ?_
    exact Finset.sum_congr rfl fun c _ => Fin.prod_univ_two fun i => x i c
  · obtain ⟨e⟩ := hS
    have : ConnectedSpace S.W := e.symm.surjective.connectedSpace e.symm.continuous
    refine (colouringTheory_amplitude (m := 1) S h x).trans ?_
    exact Finset.sum_congr rfl fun c _ => Fin.prod_univ_two fun i => x i c

/-- **The metrics of the colouring theory are non-degenerate**, and they are the only ones: any
metrics of it have, in either argument, no null vector but zero.  With two colours the state
spaces are planes. -/
theorem colouringTheory_metric_nondegenerate (L X : Type) [Fintype X] [DecidableEq X]
    {η : (X → ℂ) →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] ℂ} {ρ : L → L → (X → ℂ) →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] ℂ}
    (hm : IsTopologicalMetric (fun _ : Option (L × L) => X → ℂ)
      (fun {_ _ _ _} S {_ _} h => (colouringTheory L X).Φ S h) η ρ) :
    (η.Nondegenerate ∧ ∀ a b, (ρ a b).Nondegenerate) ∧
      Module.finrank ℂ ((colouringTheory L X).H none) = Fintype.card X := by
  obtain ⟨rfl, rfl⟩ := isTopologicalMetric_unique hm (isTopologicalMetric_colouringTheory L X)
  have key : (colourForm X).Nondegenerate := by
    constructor <;> intro x hx <;> funext c <;> simpa [colourForm, Pi.single_apply] using hx (Pi.single c 1)
  exact ⟨⟨key, fun _ _ => key⟩, Module.finrank_fintype_fun_eq_card ℂ⟩

/-- The form `x, y ↦ x₁ y₂` on the plane. -/
def firstSecondForm : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x.1 * y.2)
    (fun x x' y => by simp [add_mul]) (fun c x y => by simp [mul_assoc])
    (fun x y y' => by simp [mul_add]) (fun c x y => by simp [mul_left_comm])

/-- The functional of the `i`-th input: the first coordinate for the first input, the second
coordinate for the others. -/
def slotFunctional {m : ℕ} (i : Fin m) : ℂ × ℂ →ₗ[ℂ] ℂ :=
  if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ

/-- The number which the rank-one product of `slotFunctional` gives for two inputs. -/
theorem rankOne_slot_amplitude (e : Fin 0 → ℂ × ℂ) (x : Fin 2 → ℂ × ℂ) :
    PiTensorProduct.isEmptyEquiv (Fin 0) (rankOneProduct slotFunctional e (⨂ₜ[ℂ] i, x i)) =
      firstSecondForm (x 0) (x 1) := by
  rw [rankOneProduct_tprod, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul,
    mul_one, Fin.prod_univ_two]
  rfl

/-- **The first listed string gives the first argument.**  With the arguments exchanged the form
is not the bulk metric. -/
theorem isTopologicalMetric_firstSecond (L : Type) :
    IsTopologicalMetric (fun _ : Option (L × L) => ℂ × ℂ)
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      firstSecondForm (fun _ _ => firstSecondForm) ∧
    ¬ IsTopologicalMetric (fun _ : Option (L × L) => ℂ × ℂ)
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      firstSecondForm.flip (fun _ _ => firstSecondForm) := by
  have h : IsTopologicalMetric (fun _ : Option (L × L) => ℂ × ℂ)
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      firstSecondForm (fun _ _ => firstSecondForm) :=
    ⟨fun _ _ _ _ _ x => rankOne_slot_amplitude _ x,
      fun _ _ _ _ _ _ _ x => rankOne_slot_amplitude _ x⟩
  refine ⟨h, fun h' => ?_⟩
  have he := LinearMap.congr_fun₂ (isTopologicalMetric_unique h h').1
    ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ))
  simp [firstSecondForm] at he

/-- The weight of a list of sectors: `2` when the first string runs from `true` to `false`. -/
def firstWeight {m : ℕ} (a : Fin m → Option (Bool × Bool)) : ℂ :=
  if (List.ofFn a).head? = some (some (true, false)) then 2 else 1

/-- **Which labels.**  When every product carries the weight `2` if its first string runs from
`true` to `false`, the metric `ρ false true` carries it, and `ρ true false` does not; forms which
put it on `ρ true false` are not the metrics. -/
theorem isTopologicalMetric_firstWeight :
    IsTopologicalMetric (fun _ : Option (Bool × Bool) => ℂ)
      (fun {m n a _} _ {_ _} _ => firstWeight a • scalarProduct m n)
      (LinearMap.mul ℂ ℂ)
      (fun a b => (if (a, b) = (false, true) then 2 else 1 : ℂ) • LinearMap.mul ℂ ℂ) ∧
    ¬ IsTopologicalMetric (fun _ : Option (Bool × Bool) => ℂ)
      (fun {m n a _} _ {_ _} _ => firstWeight a • scalarProduct m n)
      (LinearMap.mul ℂ ℂ)
      (fun a b => (if (a, b) = (true, false) then 2 else 1 : ℂ) • LinearMap.mul ℂ ℂ) := by
  have h : IsTopologicalMetric (fun _ : Option (Bool × Bool) => ℂ)
      (fun {m n a _} _ {_ _} _ => firstWeight a • scalarProduct m n)
      (LinearMap.mul ℂ ℂ)
      (fun a b => (if (a, b) = (false, true) then 2 else 1 : ℂ) • LinearMap.mul ℂ ℂ) := by
    refine ⟨fun S inc out _ _ x => ?_, fun a b S inc out _ _ x => ?_⟩
    · change PiTensorProduct.isEmptyEquiv (Fin 0) ((firstWeight fun _ : Fin 2 =>
        (none : Option (Bool × Bool))) • scalarProduct 2 0 (⨂ₜ[ℂ] i, x i)) = x 0 * x 1
      rw [map_smul, scalarProduct_tprod, map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod,
        Fin.prod_univ_two]
      simp [firstWeight]
    · change PiTensorProduct.isEmptyEquiv (Fin 0)
        (firstWeight ![some (b, a), some (a, b)] • scalarProduct 2 0 (⨂ₜ[ℂ] i, (x i : ℂ))) =
          (if (a, b) = (false, true) then 2 else 1 : ℂ) * ((x 0 : ℂ) * x 1)
      rw [map_smul, scalarProduct_tprod (x := fun i => (x i : ℂ)), map_smul,
        PiTensorProduct.isEmptyEquiv_apply_tprod, Fin.prod_univ_two]
      cases a <;> cases b <;> simp [firstWeight]
  refine ⟨h, fun h' => ?_⟩
  have he := LinearMap.congr_fun₂
    (congrFun (congrFun (isTopologicalMetric_unique h h').2 false) true) (1 : ℂ) (1 : ℂ)
  simp at he

open scoped Classical in
/-- **Other surfaces do not matter.**  Products which are zero off the cylinder and the square
have metrics, although two annuli with two incoming closed strings have the product zero. -/
theorem isTopologicalMetric_only_metric_surfaces :
    IsTopologicalMetric (fun _ : Option (Unit × Unit) => ℂ × ℂ)
      (fun {_ _ _ _} S {_ _} _ =>
        if Nonempty (S.W ≃ₜ Circle × unitInterval) ∨
          Nonempty (S.W ≃ₜ unitInterval × unitInterval)
        then rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)) else 0)
      firstSecondForm (fun _ _ => firstSecondForm) ∧
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (inc : Fin 2 → Fin S.n) (out : Fin 0 → Fin S.n),
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧
        ¬ (Nonempty (S.W ≃ₜ Circle × unitInterval) ∨
          Nonempty (S.W ≃ₜ unitInterval × unitInterval)) := by
  refine ⟨⟨fun S inc out _ hS x => ?_, fun a b S inc out _ hS x => ?_⟩, ?_⟩
  · beta_reduce
    rw [if_pos (Or.inl hS)]
    exact rankOne_slot_amplitude _ x
  · beta_reduce
    rw [if_pos (Or.inr hS)]
    exact rankOne_slot_amplitude _ x
  · have : ConnectedSpace (Circle × unitInterval) := inferInstance
    refine ⟨twoAnnuli ![true, true, true, true] ![none, none, some (), some ()],
      (![0, 1] : Fin 2 → Fin 4), (Fin.elim0 : Fin 0 → Fin 4), ?_, ?_⟩
    · refine isEnumeration_twoAnnuli _ _ _ _ (by decide)
        (Function.injective_of_subsingleton _) ?_ (fun j => j.elim0) ?_ ?_
      · intro i
        fin_cases i <;> exact ⟨rfl, rfl⟩
      · intro k hl _
        fin_cases k
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact absurd hl (by decide)
        · exact absurd hl (by decide)
      · intro k _ hε
        fin_cases k <;> exact absurd hε (by decide)
    · rintro (h | h) <;> exact not_nonempty_homeomorph_twoAnnuli _ _ _ h

end OpenClosedTopologicalFieldTheory.MetricSanity

end
