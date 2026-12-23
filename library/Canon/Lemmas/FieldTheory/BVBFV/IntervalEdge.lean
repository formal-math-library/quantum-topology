/-
The unit interval triangulated by one edge, with its relative cochains.
-/
import Canon.EulerStructure.Canonical
import Canon.Gauge.ReidemeisterTorsion
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.Manifold.IntervalForms
import Canon.Lemmas.Triangulation.Interval

/-!
# The edge triangulation of the interval

The unit interval is triangulated by one edge, of class `C¹`.  This file gives the faces outside a
set of end points, the integrals of `dt` and of constants over the simplices, and the torsion of
the cochains of these faces.

## Main definitions

* `BVBFV.IntervalEdge.edge`: the triangulation.

## Main results

* `BVBFV.IntervalEdge.torsion_both`, `BVBFV.IntervalEdge.torsion_one`,
  `BVBFV.IntervalEdge.torsion_none`: the torsions relative to both ends, to one and to none.
-/

open scoped Manifold ContDiff Matrix
open Module MeasureTheory Manifold AbstractSimplicialComplex Gauge.IsReidemeisterTorsion
  BVBFV.IntervalModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalEdge

/-- The interval as one edge: the point with barycentric coordinates `(1 - t, t)` goes to `t`. -/
def edgeHomeomorph : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization ≃ₜ unitInterval :=
  (Homeomorph.setCongr realization_top).trans stdSimplexHomeomorphUnitInterval

/-- The triangulation of the interval by one edge. -/
abbrev edge : TriangulationB unitInterval :=
  TriangulationB.ofHomeomorph ⊤ edgeHomeomorph

/-- The coordinate of a point of the edge. -/
theorem coe_edgeHomeomorph (y : (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) :
    (edgeHomeomorph y : ℝ) = (y : Fin 2 → ℝ) 1 :=
  rfl

/-- The triangulation is of class `C¹`. -/
theorem isOfClass_edge : edge.IsOfClass (𝓡∂ 1) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  refine ⟨fun w : Fin 2 → ℝ => Set.projIcc (0 : ℝ) 1 zero_le_one (w 1), ?_, ?_, ?_⟩
  · intro y hy
    exact Subtype.ext (congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hy.1 (1 : Fin 2))))
  · exact unitInterval.contMDiffOn_projIcc_comp (F := Fin 2 → ℝ) (contDiff_apply ℝ ℝ (1 : Fin 2))
      fun w hw => mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2)
  · intro y hy L hL v hv hsum hLv
    exact TriangulationB.eq_zero_of_hasMFDerivWithinAt_coord (s := s)
      (fun w hw => congrArg Subtype.val
        (Set.projIcc_of_mem zero_le_one (mem_Icc_of_mem_stdSimplex hw.1 (1 : Fin 2))))
      hy hL hv hsum hLv

/-- The faces are the nonempty sets of vertices. -/
theorem mem_faces_iff (s : Finset (Fin 2)) : s ∈ edge.faces ↔ s.Nonempty :=
  Iff.rfl

/-- The simplex of a vertex is the end point. -/
theorem simplex_singleton (i : Fin 2) :
    edge.simplex ({i} : Finset (Fin 2)) = {if i = 0 then (0 : unitInterval) else 1} := by
  have hval : ((Pi.single i 1 : Fin 2 → ℝ) 1) =
      ((if i = 0 then (0 : unitInterval) else 1) : unitInterval) := by
    fin_cases i <;> simp
  have hmem : (Pi.single i 1 : Fin 2 → ℝ) ∈ closedFace ({i} : Finset (Fin 2)) :=
    single_mem_closedFace (Finset.mem_singleton_self i)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine Subtype.ext (Eq.trans ?_ hval)
    have hy' : (y : Fin 2 → ℝ) = Pi.single i 1 := by
      have hsum := hy.1.2
      funext j
      have h0 : ∀ j, j ≠ i → (y : Fin 2 → ℝ) j = 0 := fun j hj => hy.2 j (by simpa using hj)
      rw [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp)] at hsum
      rcases eq_or_ne j i with rfl | hj
      · simpa using hsum
      · rw [h0 j hj, Pi.single_eq_of_ne hj]
    show (y : Fin 2 → ℝ) 1 = _
    rw [hy']
  · rintro rfl
    exact ⟨⟨_, closedFace_subset_realization (⊤ : AbstractSimplicialComplex (Fin 2))
        (Finset.singleton_nonempty i) hmem⟩, hmem,
      Subtype.ext hval⟩

/-- The edge is not inside the end points. -/
theorem not_simplex_univ_subset (A : Set Ends) :
    ¬ edge.simplex (Finset.univ : Finset (Fin 2)) ⊆ endMap '' A := by
  intro h
  have hmem : (fun _ => (2 : ℝ)⁻¹ : Fin 2 → ℝ) ∈ closedFace (Finset.univ : Finset (Fin 2)) :=
    ⟨⟨fun _ => by positivity, by norm_num⟩, fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨a, -, ha⟩ := h ⟨⟨_, closedFace_subset_realization (⊤ : AbstractSimplicialComplex (Fin 2))
    Finset.univ_nonempty hmem⟩, hmem, rfl⟩
  have h' : ((endMap a : unitInterval) : ℝ) = (2 : ℝ)⁻¹ := congrArg Subtype.val ha
  rcases a with a | a <;> simp [endMap] at h'

/-- The simplex of a vertex lies in the chosen end points exactly when its end does. -/
theorem simplex_singleton_subset_iff (A : Set Ends) (i : Fin 2) :
    edge.simplex ({i} : Finset (Fin 2)) ⊆ endMap '' A ↔
      (if i = 0 then (Sum.inl 0 : Ends) else Sum.inr 0) ∈ A := by
  rw [simplex_singleton, Set.singleton_subset_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases a with a | a <;> fin_cases i <;> simp [endMap] at h ⊢
    · exact Subsingleton.elim a 0 ▸ ha
    · exact Subsingleton.elim a 0 ▸ ha
  · intro h
    refine ⟨_, h, ?_⟩
    fin_cases i <;> rfl

/-- The faces outside the chosen end points. -/
theorem mem_filter_faces_iff (A : Set Ends) [DecidablePred fun s : Finset (Fin 2) =>
    ¬ edge.simplex s ⊆ endMap '' A] (s : Finset (Fin 2)) :
    s ∈ (faces edge).filter (fun s : Finset (Fin 2) => ¬ edge.simplex s ⊆ endMap '' A) ↔
      s = Finset.univ ∨
        ∃ i : Fin 2, s = {i} ∧ (if i = 0 then (Sum.inl 0 : Ends) else Sum.inr 0) ∉ A := by
  rw [Finset.mem_filter, faces, Set.Finite.mem_toFinset]
  have hs : ∀ s : Finset (Fin 2), s.Nonempty → s = Finset.univ ∨ ∃ i, s = {i} := by decide
  constructor
  · rintro ⟨h, hA⟩
    refine (hs s h).imp_right ?_
    rintro ⟨i, rfl⟩
    exact ⟨i, rfl, fun hi => hA ((simplex_singleton_subset_iff A i).2 hi)⟩
  · rintro (rfl | ⟨i, rfl, hi⟩)
    · exact ⟨Finset.univ_nonempty, not_simplex_univ_subset A⟩
    · exact ⟨Finset.singleton_nonempty i, fun h => hi ((simplex_singleton_subset_iff A i).1 h)⟩

/-- The chosen end points are unions of vertices. -/
theorem exists_simplex_subset (A : Set Ends) :
    ∀ x ∈ endMap '' A, ∃ s ∈ faces edge, x ∈ edge.simplex s ∧ edge.simplex s ⊆ endMap '' A := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (if i = 0 then (Sum.inl 0 : Ends) else Sum.inr 0) = a := by
    rcases a with a | a
    · exact ⟨0, by rw [if_pos rfl, Subsingleton.elim a 0]⟩
    · exact ⟨1, by rw [if_neg (by decide), Subsingleton.elim a 0]⟩
  refine ⟨({i} : Finset (Fin 2)), ?_, ?_, ?_⟩
  · rw [faces, Set.Finite.mem_toFinset]
    exact Finset.singleton_nonempty i
  · rw [simplex_singleton, ← hi, Set.mem_singleton_iff]
    fin_cases i <;> rfl
  · exact (simplex_singleton_subset_iff A i).2 (hi ▸ ha)

/-! ### Integrals -/

/-- The integral of `dt` over a parametrisation of the interval by its coordinate is one. -/
theorem setIntegral_dt {g : (Fin 1 → ℝ) → unitInterval}
    (hg : ∀ x ∈ affineSimplex 1, (g x : ℝ) = x 0) :
    ∫ x in affineSimplex 1, IntervalForms.dt (g x) (fun i =>
      mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g (affineSimplex 1) x (Pi.single i (1 : ℝ))) = 1 := by
  set S : Set (Fin 1 → ℝ) := affineSimplex 1
  have hS : S = Set.Icc 0 1 := by
    ext x
    simp only [S, affineSimplex, Set.mem_ofPred_eq, Fin.forall_fin_one, Set.mem_Icc, Pi.le_def,
      Fin.sum_univ_one, Pi.zero_apply, Pi.one_apply]
  have hu : UniqueDiffOn ℝ S := by
    rw [hS]
    exact uniqueDiffOn_convex (convex_Icc 0 1)
      (by rw [← Set.pi_univ_Icc]; exact ⟨fun _ => 2⁻¹, by
        rw [interior_pi_set Set.finite_univ]; intro i _; simp; norm_num⟩)
  have hmem : ∀ x ∈ S, x 0 ∈ Set.Icc (0 : ℝ) 1 := fun x hx => by
    rw [hS] at hx; exact ⟨hx.1 0, hx.2 0⟩
  have hgC : ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) 1 g S :=
    (unitInterval.contMDiffOn_projIcc_comp (F := Fin 1 → ℝ) (contDiff_apply ℝ ℝ (0 : Fin 1))
      hmem).congr fun x hx => Subtype.ext ((hg x hx).trans
        (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (hmem x hx))).symm)
  have key : ∀ x ∈ S, IntervalForms.dt (g x) (fun i =>
      mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single i (1 : ℝ))) = 1 := by
    intro x hx
    have hd : MDifferentiableWithinAt 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x :=
      (hgC x hx).mdifferentiableWithinAt one_ne_zero
    have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g x) :=
      ((contMDiff_subtypeVal_Icc (n := 1) (x := (0 : ℝ)) (y := 1)) (g x)).mdifferentiableAt
        one_ne_zero
    have hvec : (fun i : Fin 1 =>
        mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single i (1 : ℝ))) =
        ![mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x (Pi.single 0 (1 : ℝ))] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hvec]
    refine (extDeriv_constOfIsEmpty_apply (I := 𝓡∂ 1) (fun z : unitInterval => (z : ℝ)) (g x) hv
      _).trans ?_
    have h1 := (hv.hasMFDerivAt.comp_hasMFDerivWithinAt x hd.hasMFDerivWithinAt)
    have h2 : HasFDerivWithinAt (Subtype.val ∘ g) (ContinuousLinearMap.proj 0) S x :=
      (hasFDerivWithinAt_apply (𝕜 := ℝ) (0 : Fin 1) x S).congr (fun y hy => hg y hy) (hg x hx)
    let L : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) (g x)).comp
        (mfderivWithin 𝓘(ℝ, Fin 1 → ℝ) (𝓡∂ 1) g S x)
    have h1' : HasFDerivWithinAt (Subtype.val ∘ g) L S x :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    have h3 : L = ContinuousLinearMap.proj 0 := (hu x hx).eq h1' h2
    show L (Pi.single 0 1) = 1
    rw [h3]
    simp
  rw [setIntegral_congr_fun (by rw [hS]; exact measurableSet_Icc) key, setIntegral_const, hS,
    smul_eq_mul, mul_one, Measure.real, Real.volume_Icc_pi]
  simp

/-- The integral of a constant over the zero-simplex. -/
theorem setIntegral_point (c : ℝ) : ∫ _ in affineSimplex 0, c = c := by
  have h : (affineSimplex 0 : Set (Fin 0 → ℝ)) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨fun i => i.elim0, by simp⟩
  rw [h, setIntegral_univ, integral_const, smul_eq_mul, Measure.real, volume_pi,
    Measure.pi_empty_univ, ENNReal.toReal_one, one_mul]

/-! ### Torsions of the cochains -/

/-- The Betti numbers relative to both ends. -/
def bettiBoth : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- The Betti numbers relative to none. -/
def bettiNone : ℕ → ℕ
  | 0 => 1
  | _ => 0

/-- The Betti numbers relative to one end. -/
def bettiOne : ℕ → ℕ := fun _ => 0

variable {F : Finset (Finset (Fin 2))}

/-- A nonempty set of at most two vertices. -/
theorem isEmpty_face {q : ℕ} (hq : 2 ≤ q) : IsEmpty (Face F q) :=
  ⟨fun a => by
    have h := a.1.card_le_univ
    rw [a.2.2, Fintype.card_fin] at h
    omega⟩

/-- The transition matrices of the trivial system of rank one on two vertices. -/
abbrev one2 : Finset (Fin 2) → Finset (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => 1

/-- The Laplacian of the cochains of these faces. -/
abbrev edgeLaplacian (F : Finset (Finset (Fin 2))) (q : ℕ) :
    Matrix (Face F q × Fin 1) (Face F q × Fin 1) ℝ :=
  Gauge.IsReidemeisterTorsion.laplacian F one2 q

/-- The coboundary is zero unless the degree goes up by one. -/
theorem coboundary_eq_zero {p q : ℕ} (h : p ≠ q + 1) : coboundary F one2 p q = 0 := by
  funext a b
  refine Finset.sum_eq_zero fun v hv => if_neg fun he => h ?_
  have h1 := Finset.card_erase_of_mem hv
  rw [← he, b.1.2.2, a.1.2.2] at h1
  omega

/-- A product of matrices over an empty index is zero. -/
theorem mul_eq_zero_of_isEmpty {α β γ : Type*} [Fintype β] [IsEmpty β] (A : Matrix α β ℝ)
    (B : Matrix β γ ℝ) : A * B = 0 := by
  ext i j
  simp [Matrix.mul_apply]

/-- The cochains relative to both ends. -/
theorem torsion_both (hF : F = {Finset.univ})
    {Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (bettiBoth q)) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hZ : ∀ a j, Z 1 a j = c) :
    (∀ p m, coboundary F one2 m p * Z p = 0 ∧ (coboundary F one2 p m)ᵀ * Z p = 0) ∧
      (∀ p, (edgeLaplacian F p + Z p * (Z p)ᵀ).det ≠ 0 ∧ ((Z p)ᵀ * Z p).det ≠ 0) ∧
      value F one2 Z = |c| := by
  subst hF
  have he : ∀ q, q ≠ 1 → IsEmpty (Face ({Finset.univ} : Finset (Finset (Fin 2))) q) := fun q hq =>
    ⟨fun a => by
      have h := a.2.2
      rw [Finset.mem_singleton.1 a.2.1, Finset.card_univ, Fintype.card_fin] at h
      omega⟩
  let _ : Unique (Face ({Finset.univ} : Finset (Finset (Fin 2))) 1 × Fin 1) :=
    { default := (⟨Finset.univ, Finset.mem_singleton_self _, rfl⟩, 0)
      uniq := fun a =>
        Prod.ext (Subtype.ext (Finset.mem_singleton.1 a.1.2.1)) (Subsingleton.elim _ _) }
  have h21 : coboundary ({Finset.univ} : Finset (Finset (Fin 2))) one2 2 1 = 0 := by
    funext a b
    exact ((he 2 (by decide)).false a.1).elim
  have := he 0 (by decide)
  have h10 : coboundary ({Finset.univ} : Finset (Finset (Fin 2))) one2 1 0 = 0 := by
    funext a b
    exact (IsEmpty.false b.1).elim
  have hu : Unique (Fin (bettiBoth 1)) := inferInstanceAs (Unique (Fin 1))
  have hd1 : (edgeLaplacian ({Finset.univ} : Finset (Finset (Fin 2))) 1 + Z 1 * (Z 1)ᵀ).det =
      c ^ 2 := by
    rw [Matrix.det_unique, edgeLaplacian, Gauge.IsReidemeisterTorsion.laplacian, h21, h10]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_unique, hZ, pow_two]
  have hd2 : ((Z 1)ᵀ * Z 1).det = c ^ 2 := by
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply, hZ, pow_two]
  refine ⟨fun p m => ?_, fun p => ?_, ?_⟩
  · rcases eq_or_ne p 1 with rfl | hp
    · constructor
      · rcases eq_or_ne m 2 with rfl | hm
        · rw [h21, Matrix.zero_mul]
        · rw [coboundary_eq_zero (by omega), Matrix.zero_mul]
      · rcases eq_or_ne m 0 with rfl | hm
        · rw [h10, Matrix.transpose_zero, Matrix.zero_mul]
        · rw [coboundary_eq_zero (by omega), Matrix.transpose_zero, Matrix.zero_mul]
    · have := he p hp
      exact ⟨mul_eq_zero_of_isEmpty _ _, mul_eq_zero_of_isEmpty _ _⟩
  · rcases eq_or_ne p 1 with rfl | hp
    · rw [hd1, hd2]; exact ⟨pow_ne_zero 2 hc, pow_ne_zero 2 hc⟩
    · have := he p hp
      have : IsEmpty (Fin (bettiBoth p)) := by
        have h0 : bettiBoth p = 0 := by rcases p with _ | _ | p <;> simp [bettiBoth] at hp ⊢
        rw [h0]; infer_instance
      simp [Matrix.det_isEmpty]
  · have : IsEmpty (Fin (bettiBoth 0)) := inferInstanceAs (IsEmpty (Fin 0))
    simp only [value, Finset.prod_range_succ, Finset.prod_range_zero, Matrix.det_isEmpty, hd1, hd2,
      exponent]
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- The cochains relative to one end. -/
theorem torsion_one {v : Fin 2} (hF : F = {{v}, Finset.univ})
    {Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (bettiOne q)) ℝ} :
    (∀ p m, coboundary F one2 m p * Z p = 0 ∧ (coboundary F one2 p m)ᵀ * Z p = 0) ∧
      (∀ p, (edgeLaplacian F p + Z p * (Z p)ᵀ).det ≠ 0 ∧ ((Z p)ᵀ * Z p).det ≠ 0) ∧
      value F one2 Z = 1 := by
  subst hF
  have hk : ∀ p, IsEmpty (Fin (bettiOne p)) := fun p => inferInstanceAs (IsEmpty (Fin 0))
  let _ : Unique (Face ({{v}, Finset.univ} : Finset (Finset (Fin 2))) 0 × Fin 1) :=
    { default := (⟨{v}, Finset.mem_insert_self _ _, rfl⟩, 0)
      uniq := fun a => Prod.ext (Subtype.ext <| by
        rcases Finset.mem_insert.1 a.1.2.1 with h | h
        · exact h
        · have := a.1.2.2; rw [Finset.mem_singleton.1 h] at this; simp at this)
        (Subsingleton.elim _ _) }
  let _ : Unique (Face ({{v}, Finset.univ} : Finset (Finset (Fin 2))) 1 × Fin 1) :=
    { default := (⟨Finset.univ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩, 0)
      uniq := fun a => Prod.ext (Subtype.ext <| by
        rcases Finset.mem_insert.1 a.1.2.1 with h | h
        · have := a.1.2.2; rw [h] at this; simp at this
        · exact Finset.mem_singleton.1 h) (Subsingleton.elim _ _) }
  have hd : ∀ a b, coboundary ({{v}, Finset.univ} : Finset (Finset (Fin 2))) one2 1 0 a b *
      coboundary ({{v}, Finset.univ} : Finset (Finset (Fin 2))) one2 1 0 a b = 1 := by
    intro a b
    rw [Subsingleton.elim a default, Subsingleton.elim b default]
    show (∑ w ∈ (Finset.univ : Finset (Fin 2)), if ({v} : Finset (Fin 2)) = Finset.univ.erase w then
      ((-1 : ℝ)) ^ (Finset.univ.filter (· < w)).card * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 else 0) *
      (∑ w ∈ (Finset.univ : Finset (Fin 2)), if ({v} : Finset (Fin 2)) = Finset.univ.erase w then
      ((-1 : ℝ)) ^ (Finset.univ.filter (· < w)).card * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      else 0) = 1
    have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    fin_cases v <;> simp [Fin.sum_univ_two, h0, h1, ← pow_add]
  have h0 : edgeLaplacian ({{v}, Finset.univ} : Finset (Finset (Fin 2))) 0 default default = 1 := by
    rw [edgeLaplacian, Gauge.IsReidemeisterTorsion.laplacian,
      coboundary_eq_zero (p := 0) (q := 0 - 1) (by omega)]
    simp [Matrix.mul_apply, hd]
  have h1 : edgeLaplacian ({{v}, Finset.univ} : Finset (Finset (Fin 2))) 1 default default = 1 := by
    rw [edgeLaplacian, Gauge.IsReidemeisterTorsion.laplacian]
    have := isEmpty_face (F := ({{v}, Finset.univ} : Finset (Finset (Fin 2)))) (q := 2) le_rfl
    simp [Matrix.mul_apply, hd]
  have hdet : ∀ p, (edgeLaplacian ({{v}, Finset.univ} : Finset (Finset (Fin 2))) p +
      Z p * (Z p)ᵀ).det = 1 := by
    intro p
    have := hk p
    rw [mul_eq_zero_of_isEmpty, add_zero]
    rcases p with _ | _ | p
    · rw [Matrix.det_unique]; exact h0
    · rw [Matrix.det_unique]; exact h1
    · have := isEmpty_face (F := ({{v}, Finset.univ} : Finset (Finset (Fin 2)))) (q := p + 2)
        (by omega)
      exact Matrix.det_isEmpty
  refine ⟨fun p m => ?_, fun p => ?_, ?_⟩
  · have := hk p
    exact ⟨Matrix.ext fun _ j => isEmptyElim j, Matrix.ext fun _ j => isEmptyElim j⟩
  · have := hk p
    rw [hdet]
    simp [Matrix.det_isEmpty]
  · have := hk 0
    have := hk 1
    simp [value, hdet, Matrix.det_isEmpty]

/-- The cochains relative to no end. -/
theorem torsion_none (hF : F = {{0}, {1}, Finset.univ})
    {Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (bettiNone q)) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hZ : ∀ a j, Z 0 a j = c) :
    (∀ p m, coboundary F one2 m p * Z p = 0 ∧ (coboundary F one2 p m)ᵀ * Z p = 0) ∧
      (∀ p, (edgeLaplacian F p + Z p * (Z p)ᵀ).det ≠ 0 ∧ ((Z p)ᵀ * Z p).det ≠ 0) ∧
      value F one2 Z = |c|⁻¹ := by
  subst hF
  let F₀ : Finset (Finset (Fin 2)) := {{0}, {1}, Finset.univ}
  let a₀ : Face F₀ 0 × Fin 1 := (⟨{0}, by decide, rfl⟩, 0)
  let a₁ : Face F₀ 0 × Fin 1 := (⟨{1}, by decide, rfl⟩, 0)
  let b : Face F₀ 1 × Fin 1 := (⟨Finset.univ, by decide, rfl⟩, 0)
  have hs : ∀ s : Finset (Fin 2), (s.card = 0 + 1 → s = {0} ∨ s = {1}) ∧
      (s.card = 1 + 1 → s = Finset.univ) := by decide
  have hb : ∀ x : Face F₀ 1 × Fin 1, x = b := fun x =>
    Prod.ext (Subtype.ext ((hs x.1.1).2 x.1.2.2)) (Subsingleton.elim _ _)
  let _ : Unique (Face F₀ 1 × Fin 1) := { default := b, uniq := hb }
  have hbij : Function.Bijective ![a₀, a₁] := by
    constructor
    · intro i j h
      have h' := congrArg (fun x : Face F₀ 0 × Fin 1 => x.1.1) h
      fin_cases i <;> fin_cases j <;> simp [a₀, a₁] at h' ⊢
    · intro x
      rcases (hs x.1.1).1 x.1.2.2 with h | h
      · exact ⟨0, Prod.ext (Subtype.ext h.symm) (Subsingleton.elim _ _)⟩
      · exact ⟨1, Prod.ext (Subtype.ext h.symm) (Subsingleton.elim _ _)⟩
  let e : Fin 2 ≃ Face F₀ 0 × Fin 1 := Equiv.ofBijective _ hbij
  have he0 : e 0 = a₀ := rfl
  have he1 : e 1 = a₁ := rfl
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hd0 : coboundary F₀ one2 1 0 b a₀ = -1 := by
    show (∑ w ∈ (Finset.univ : Finset (Fin 2)), if ({0} : Finset (Fin 2)) = Finset.univ.erase w then
      ((-1 : ℝ)) ^ (Finset.univ.filter (· < w)).card * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      else 0) = -1
    simp [Fin.sum_univ_two, h0, h1, Finset.filter_eq']
  have hd1 : coboundary F₀ one2 1 0 b a₁ = 1 := by
    show (∑ w ∈ (Finset.univ : Finset (Fin 2)), if ({1} : Finset (Fin 2)) = Finset.univ.erase w then
      ((-1 : ℝ)) ^ (Finset.univ.filter (· < w)).card * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      else 0) = 1
    simp [Fin.sum_univ_two, h0, h1]
  have hu : Unique (Fin (bettiNone 0)) := inferInstanceAs (Unique (Fin 1))
  have hsum : ∀ f : Face F₀ 0 × Fin 1 → ℝ, ∑ x, f x = f a₀ + f a₁ := fun f => by
    rw [← e.sum_comp, Fin.sum_univ_two, he0, he1]
  have hcocycle : coboundary F₀ one2 1 0 * Z 0 = 0 := by
    ext x j
    rw [Matrix.mul_apply, hsum, hb x, hd0, hd1, hZ, hZ]
    simp
  have hdet0 : (edgeLaplacian F₀ 0 + Z 0 * (Z 0)ᵀ).det = 4 * c ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, he0, he1, edgeLaplacian,
      Gauge.IsReidemeisterTorsion.laplacian, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_unique, hZ,
      coboundary_eq_zero (F := F₀) (p := 0) (q := 0 - 1) (by omega), zero_mul, add_zero]
    rw [show (default : Face F₀ 1 × Fin 1) = b from rfl, hd0, hd1]
    ring
  have hgram : ((Z 0)ᵀ * Z 0).det = 2 * c ^ 2 := by
    rw [Matrix.det_unique, Matrix.mul_apply, hsum]
    simp [hZ]
    ring
  have hempty1 : IsEmpty (Fin (bettiNone 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have hdet1 : (edgeLaplacian F₀ 1 + Z 1 * (Z 1)ᵀ).det = 2 := by
    have := isEmpty_face (F := F₀) (q := 2) le_rfl
    rw [mul_eq_zero_of_isEmpty, add_zero, Matrix.det_unique, edgeLaplacian,
      Gauge.IsReidemeisterTorsion.laplacian]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add]
    rw [hsum, show (default : Face F₀ 1 × Fin 1) = b from rfl, hd0, hd1]
    norm_num
  have hk : ∀ p, p ≠ 0 → IsEmpty (Fin (bettiNone p)) := fun p hp => by
    have h : bettiNone p = 0 := by rcases p with _ | p <;> simp [bettiNone] at hp ⊢
    rw [h]; infer_instance
  refine ⟨fun p m => ?_, fun p => ?_, ?_⟩
  · rcases eq_or_ne p 0 with rfl | hp
    · constructor
      · rcases eq_or_ne m 1 with rfl | hm
        · exact hcocycle
        · rw [coboundary_eq_zero (by omega), Matrix.zero_mul]
      · rw [coboundary_eq_zero (by omega), Matrix.transpose_zero, Matrix.zero_mul]
    · have := hk p hp
      exact ⟨Matrix.ext fun _ j => isEmptyElim j, Matrix.ext fun _ j => isEmptyElim j⟩
  · rcases p with _ | _ | p
    · rw [hdet0, hgram]
      exact ⟨by positivity, by positivity⟩
    · rw [hdet1]
      simp [Matrix.det_isEmpty]
    · have := hk (p + 2) (by omega)
      have := isEmpty_face (F := F₀) (q := p + 2) (by omega)
      simp [Matrix.det_isEmpty]
  · have hg1 : ((Z 1)ᵀ * Z 1).det = 1 := Matrix.det_isEmpty
    rw [value, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, hdet0,
      hdet1, hgram, hg1]
    simp only [exponent]
    norm_num
    rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) (sq_nonneg c)]
    simp only [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, mul_inv]
    field_simp

end BVBFV.IntervalEdge

end
