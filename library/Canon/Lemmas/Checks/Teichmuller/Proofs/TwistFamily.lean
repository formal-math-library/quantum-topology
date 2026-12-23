/-
Twists of a marked Fuchsian representation along disjoint curves.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.MarkingFamily
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# Twists along disjoint curves

A representation of a surface group in `SL(2, ℝ)` that is joined to a marked Fuchsian one is
Fuchsian.  So matrices that commute with the images of the generators `bᵢ` twist the images of the
`aᵢ` within Teichmüller space.  The squared trace of `aᵢ` depends on the twist along `bᵢ` alone and
is not constant, so that those of two generators have independent differentials.

## Main results

* `Checks.Twist.isTeichmullerPoint_of_continuous`: connected families of representations.
* `Checks.Twist.exists_twistFamily`: the twists along the curves `bᵢ`.
* `Checks.Twist.exists_markingFamily`: a plane of them on which two squared traces are independent.
-/

open FurtherTheory.Faithful FlatConnection FockGoncharov GarsideBaxter.HigherTeichmuller
open LowDimensionalTopology.TwistedHodge Matrix QuantumRep.SUn
open scoped ContDiff MatrixGroups

noncomputable section

namespace Checks.Twist

variable {g : ℕ}

/-- **Teichmüller space is a union of components**: a connected family of representations of the
surface group in `SL(2, ℝ)` with one point in Teichmüller space lies there. -/
theorem isTeichmullerPoint_of_continuous (hg : 2 ≤ g) {E : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] {f : E → RelatorGroup g →* SL(2, ℝ)}
    (hf : ∀ x, Continuous fun y => f y (PresentedGroup.of x)) {y₀ : E}
    (h₀ : IsTeichmullerPoint (inflate (f y₀))) (y : E) : IsTeichmullerPoint (inflate (f y)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup M.isDiscreteFaithful
  have hw : ∀ γ, Continuous fun y => f y γ := fun γ => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have h1 : ∀ y, (f y).comp (PresentedGroup.mk _) =
        FreeGroup.lift fun x => f y (PresentedGroup.of x) := fun y =>
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    exact (continuous_freeGroup_lift hf w).congr fun y => (DFunLike.congr_fun (h1 y) w).symm
  let Φ (y : E) : CellGroup r →* RealPGL 2 :=
    pslToPGL.comp ((projectivise (f y)).comp e.toMonoidHom)
  have hΦ : Continuous fun y => (⇑(Φ y) : CellGroup r → RealPGL 2) := continuous_pi fun γ =>
    pslToPGL_continuous_injective.1.comp (QuotientGroup.continuous_mk.comp (hw (e γ)))
  have hpos : ∀ y, IsPositiveRep M.hol (Φ y) := forall_of_isClopen
    ⟨isClosed_setOf_isPositiveRep M.isDiscreteFaithful hC hcov,
      isOpen_setOf_isPositiveRep M.isDiscreteFaithful hC hcov⟩ Φ hΦ (c₀ := y₀)
    (isPositiveRep_pslToPGL_comp M
      (isDiscreteFaithful_comp_mulEquiv (isTeichmullerPoint_inflate_iff.1 h₀).1 e))
  refine isTeichmullerPoint_of_connected hg hf (fun y => ?_) h₀ y
  obtain ⟨ρ, h1, h2⟩ := exists_pslToPGL_comp_eq_cellGroup
    ((isPositiveRep_iff_isDiscreteFaithful M).1 (hpos y))
  have h3 : projectivise (f y) = ρ.comp e.symm.toMonoidHom := MonoidHom.ext fun γ =>
    pslToPGL_continuous_injective.2 <| by
      simpa [Φ] using (DFunLike.congr_fun h1 (e.symm γ)).symm
  rw [h3]
  exact isDiscreteFaithful_comp_mulEquiv h2 e.symm

/-- A generator of the surface group is not the identity. -/
theorem of_ne_one (x : Fin g × Fin 2) : (PresentedGroup.of x : RelatorGroup g) ≠ 1 := fun h => by
  classical
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun y => Multiplicative.ofAdd (if y = x then (1 : ℤ) else 0)) r = 1 := by
    rintro r rfl
    exact Marking.lift_surfaceWord_eq_one _ _
  have h1 := (congrArg (PresentedGroup.toGroup hrel) h).trans (map_one _)
  rw [PresentedGroup.toGroup.of, if_pos rfl] at h1
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h1)

/-- **The elements of a Fuchsian surface group are hyperbolic.** -/
theorem two_lt_abs_trace_marking (hg : 2 ≤ g) {ι : RelatorGroup g →* SL(2, ℝ)}
    (h : IsTeichmullerPoint (inflate ι)) {γ : RelatorGroup g} (hγ : γ ≠ 1) :
    2 < |(ι γ).1.trace| := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
  have h₀ := isDiscreteFaithful_comp_mulEquiv (isTeichmullerPoint_inflate_iff.1 h).1 e
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup h₀
  refine two_lt_abs_trace h₀ hC hcov (fun δ hδ => (isOfFinOrder_iff_eq_one δ).1 hδ)
    (γ := e.symm γ) (by simpa using hγ) ?_
  simp [projectivise]

/-- A hyperbolic matrix commutes with the matrices of a smooth curve `W` through the identity.  For
`A` with a trace other than zero the squared trace of `A * W s` is not constant. -/
theorem exists_commute_curve {B : SL(2, ℝ)} (hB : 2 < |B.1.trace|) :
    ∃ W : ℝ → SL(2, ℝ), W 0 = 1 ∧ (∀ s, Commute (W s) B) ∧
      (∀ i j, ContDiff ℝ ∞ fun s => (W s).1 i j) ∧
        ∀ A : SL(2, ℝ), A.1.trace ≠ 0 → ∃ s, deriv (fun s => (A * W s).1.trace ^ 2) s ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, B.1.trace = 2 * t := ⟨B.1.trace / 2, by ring⟩
  have hδ : 0 < t ^ 2 - 1 := by
    rw [ht] at hB
    nlinarith [sq_abs (2 * t)]
  have hd : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := (det_fin_two _).symm.trans B.2
  let c (s : ℝ) : ℝ := √(1 + s ^ 2 * (t ^ 2 - 1))
  have hc0 : ∀ s : ℝ, 0 < 1 + s ^ 2 * (t ^ 2 - 1) := fun s => by positivity
  have hc2 : ∀ s, c s ^ 2 = 1 + s ^ 2 * (t ^ 2 - 1) := fun s => Real.sq_sqrt (hc0 s).le
  have hcs : ContDiff ℝ ∞ c := ContDiff.sqrt (by fun_prop) fun s => (hc0 s).ne'
  let V (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (c s - s * t) • 1 + s • B.1
  have hV : ∀ s, (V s).det = 1 := fun s => by
    rw [trace_fin_two] at ht
    simp [V, det_fin_two]
    linear_combination hc2 s + s ^ 2 * hd + s * (c s - s * t) * ht
  have hVs : ∀ i j, ContDiff ℝ ∞ fun s => V s i j := fun i j =>
    ((hcs.sub (contDiff_id.mul contDiff_const)).mul contDiff_const).add
      (contDiff_id.mul contDiff_const)
  refine ⟨fun s => ⟨V s, hV s⟩, Subtype.ext (by simp [V, c]), fun s => Subtype.ext ?_, hVs,
    fun A hA => ?_⟩
  · change V s * B.1 = B.1 * V s
    simp [V, add_mul, mul_add]
  · by_contra! hcon
    have htr : ∀ s, (A.1 * V s).trace = (c s - s * t) * A.1.trace + s * (A.1 * B.1).trace :=
      fun s => by simp [V, mul_add]
    have hdiff : Differentiable ℝ fun s => (A.1 * V s).trace ^ 2 := by
      simp only [htr]
      exact ((((hcs.sub (contDiff_id.mul contDiff_const)).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)).pow 2).differentiable (by simp)
    have h1 := is_const_of_deriv_eq_zero hdiff hcon
    have e1 := h1 1 0
    have e2 := h1 (-1) 0
    simp only [htr] at e1 e2
    have q0 : c 0 = 1 := by simp [c]
    have q1 : c (-1) = c 1 := by simp [c]
    have q2 := hc2 1
    rw [q0] at e1 e2
    rw [q1] at e2
    have : 0 < (t ^ 2 - 1) * A.1.trace ^ 2 := mul_pos hδ (by positivity)
    nlinarith [sq_nonneg ((A.1 * B.1).trace - t * A.1.trace)]

/-- **Twists along the curves `bᵢ`**: a point of Teichmüller space lies in a smooth family of points
with one parameter for each `i`, in which the squared trace of `aᵢ` is a function of the parameter
number `i` that is not constant. -/
theorem exists_twistFamily (hg : 2 ≤ g) {ι : RelatorGroup g →* SL(2, ℝ)}
    (h : IsTeichmullerPoint (inflate ι)) :
    ∃ (F : (Fin g → ℝ) → RelatorGroup g →* SL(2, ℝ)) (f : Fin g → ℝ → ℝ), F 0 = ι ∧
      (∀ t, IsTeichmullerPoint (inflate (F t))) ∧
      (∀ x i j, ContDiff ℝ ∞ fun t => (F t (PresentedGroup.of x)).1 i j) ∧
      (∀ t k, (F t (PresentedGroup.of (k, 0))).1.trace ^ 2 = f k (t k)) ∧
        ∀ k, ∃ s, deriv (f k) s ≠ 0 := by
  have htr := fun x : Fin g × Fin 2 => two_lt_abs_trace_marking hg h (of_ne_one x)
  choose W hW0 hWc hWs hWd using fun k : Fin g => exists_commute_curve (htr (k, 1))
  let v (t : Fin g → ℝ) (x : Fin g × Fin 2) : SL(2, ℝ) :=
    ι (PresentedGroup.of x) * if x.2 = 0 then W x.1 (t x.1) else 1
  have hι : FreeGroup.lift (fun x => ι (PresentedGroup.of x))
      (FreeGroup.mk (surfaceWord g)) = 1 := by
    have h1 : FreeGroup.lift (fun x => ι (PresentedGroup.of x)) =
        ι.comp (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)}) :=
      FreeGroup.ext_hom _ _ fun x => by simp [PresentedGroup.of]
    rw [h1, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
  have hv : ∀ t, ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (v t) r = 1 := by
    rintro t r rfl
    rw [← hι, Marking.lift_surfaceWord, Marking.lift_surfaceWord]
    refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    have hk : v t (k, 0) * v t (k, 1) = ι (PresentedGroup.of (k, 0)) *
        ι (PresentedGroup.of (k, 1)) * W k (t k) := by
      simp [v, mul_assoc, (hWc k (t k)).eq]
    rw [hk]
    simp [v, mul_assoc]
  let F (t : Fin g → ℝ) : RelatorGroup g →* SL(2, ℝ) := PresentedGroup.toGroup (hv t)
  have hF : ∀ t x, F t (PresentedGroup.of x) = v t x := fun t x => PresentedGroup.toGroup.of (hv t)
  have hF0 : F 0 = ι := PresentedGroup.ext fun x => by simp [hF, v, hW0]
  have hs : ∀ x i j, ContDiff ℝ ∞ fun t => (F t (PresentedGroup.of x)).1 i j := fun x i j => by
    simp only [hF]
    by_cases hx : x.2 = 0
    · have h1 : ∀ t : Fin g → ℝ, (v t x).1 i j =
          ∑ k, (ι (PresentedGroup.of x)).1 i k * (W x.1 (t x.1)).1 k j := fun t => by
        simp only [v, if_pos hx]
        exact Matrix.mul_apply
      simp only [h1]
      exact ContDiff.sum fun k _ => contDiff_const.mul ((hWs x.1 k j).comp (contDiff_apply ℝ ℝ x.1))
    · simp only [v, if_neg hx]
      exact contDiff_const
  refine ⟨F, fun k s => (ι (PresentedGroup.of (k, 0)) * W k s).1.trace ^ 2, hF0, fun t =>
    isTeichmullerPoint_of_continuous hg (fun x => Continuous.subtype_mk
      (continuous_matrix fun i j => (hs x i j).continuous) _) (y₀ := 0) (hF0 ▸ h) t, hs,
    fun t k => by rw [hF]; simp [v], fun k => hWd k _ fun h0 => ?_⟩
  have := htr (k, 0)
  rw [h0, abs_zero] at this
  linarith

/-- **A plane in Teichmüller space on which two squared traces are independent**: some smooth family
of points has the squared traces of `aᵢ` and `aⱼ` functions of the first and of the second parameter
alone, with derivatives other than zero at some point. -/
theorem exists_markingFamily (hg : 2 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    ∃ (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (p q : ℝ → ℝ), IsSmoothMarkingFamily Γ ∧
      (∀ σ τ, (markedGenerator (Γ σ τ) (i, 0)).1.trace ^ 2 = p σ) ∧
      (∀ σ τ, (markedGenerator (Γ σ τ) (j, 0)).1.trace ^ 2 = q τ) ∧
        ∃ σ τ, deriv p σ ≠ 0 ∧ deriv q τ ≠ 0 := by
  obtain ⟨ι, hι⟩ := exists_isTeichmullerPoint hg
  obtain ⟨F, f, -, hF, hFs, hFf, hf⟩ := exists_twistFamily hg hι
  obtain ⟨σ, hσ⟩ := hf i
  obtain ⟨τ, hτ⟩ := hf j
  let Γ (σ τ : ℝ) : SurfaceGroupExtension g →* SL(2, ℝ) :=
    inflate (F (Pi.single i σ + Pi.single j τ))
  have h1 : ∀ i : Fin g, ContDiff ℝ ∞ fun r : ℝ => (Pi.single i r : Fin g → ℝ) := fun i =>
    contDiff_single (F' := fun _ => ℝ) ∞ i
  have hs : ∀ x k l, ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 k l :=
    fun x k l => by
      simp only [Γ, markedGenerator_inflate]
      exact (hFs x k l).comp (((h1 i).comp contDiff_fst).add ((h1 j).comp contDiff_snd))
  refine ⟨Γ, f i, f j,
    ⟨fun σ => ⟨fun τ => hF _, fun x k l => (hs x k l).comp (contDiff_const.prodMk contDiff_id)⟩,
      fun τ => ⟨fun σ => hF _, fun x k l => (hs x k l).comp (contDiff_id.prodMk contDiff_const)⟩,
      hs⟩, fun σ τ => ?_, fun σ τ => ?_, σ, τ, hσ, hτ⟩
  · simp [Γ, hFf, hij]
  · simp [Γ, hFf, hij.symm]

end Checks.Twist
