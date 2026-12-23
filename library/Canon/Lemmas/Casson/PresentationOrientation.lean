/-
The irreducible locus of a free group is oriented by each free basis.
-/
import Canon.Casson.Heegaard
import Canon.Lemmas.SU2Rep.LocusOrientation
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# Existence of the orientation induced by a free basis

For a free basis `x` of `g` elements the determinant of the three orbit directions followed by
`3 g - 3` crossed homomorphisms, in the coordinates of their values on the basis, is a frame
determinant in the sense of `SU2Rep.IsFrameDet`.  Hence the irreducible locus has an orientation
that is induced by the basis in the sense of Casson's conventions.

## Main results

* `Casson.isFrameDet_freeFrameDet`: the determinant is a frame determinant.
* `Casson.exists_isPresentationOrientation`: existence of the induced orientation.
-/

open Matrix
open scoped Manifold

namespace Casson

open SU2Rep IsCassonOrientation

variable {Γ : Type*} [Group Γ] {g n : ℕ}

/-- A matrix of `su(2)` is the combination of the basis `su2Basis` with its coordinates. -/
theorem sum_su2CoordLin_smul_su2Basis {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    ∑ e, su2CoordLin e X • su2Basis e = X := by
  conv_rhs => rw [← su2Mat_su2CoordLin hX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, su2Basis, su2Mat]

/-- The matrix with given coordinates in the basis `su2Basis`. -/
theorem sum_smul_su2Basis (a : Fin 3 → ℝ) :
    ∑ e, a e • su2Basis e = su2Mat (a 0) (a 1) (a 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, su2Basis, su2Mat]

/-- A combination of orbit directions is minus the principal crossed homomorphism of the same
combination of basis matrices. -/
theorem sum_smul_orbitCocycle (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (a : Fin 3 → ℝ) :
    ∑ e, a e • orbitCocycle ρ e = -coboundaryMap ρ (∑ e, a e • su2Basis e) := by
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, ← smul_neg]
  congr 1
  funext γ
  simp [orbitCocycle, coboundaryMap]

/-- The principal crossed homomorphisms are the combinations of the orbit directions. -/
theorem exists_sum_orbitCocycle_eq {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {c : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hc : c ∈ coboundaries ρ) :
    ∃ a : Fin 3 → ℝ, ∑ e, a e • orbitCocycle ρ e = c := by
  obtain ⟨X, hX, rfl⟩ := hc
  refine ⟨fun e => su2CoordLin e (-X), ?_⟩
  rw [sum_smul_orbitCocycle, sum_su2CoordLin_smul_su2Basis (su2.neg_mem hX), map_neg, neg_neg]

/-- A combination of orbit directions is a principal crossed homomorphism. -/
theorem sum_smul_orbitCocycle_mem (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (a : Fin 3 → ℝ) :
    ∑ e, a e • orbitCocycle ρ e ∈ coboundaries ρ := by
  rw [sum_smul_orbitCocycle]
  exact Submodule.neg_mem _ ⟨_, (sum_smul_su2Basis a).symm ▸ su2Mat_mem _ _ _, rfl⟩

/-- At an irreducible representation the orbit directions are independent. -/
theorem eq_zero_of_sum_smul_orbitCocycle {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : IsIrreducible ρ) {a : Fin 3 → ℝ} (ha : ∑ e, a e • orbitCocycle ρ e = 0) : a = 0 := by
  rw [sum_smul_orbitCocycle, neg_eq_zero, sum_smul_su2Basis] at ha
  have := finite_su2
  have hfin : Module.Finite ℝ (invariants ρ) :=
    Module.Finite.of_injective (Submodule.inclusion fun X hX => hX.1)
      (Submodule.inclusion_injective (p := invariants ρ) (p' := su2) fun X hX => hX.1)
  have hbot : invariants ρ = ⊥ := Submodule.finrank_eq_zero.1 (h0_eq_zero_of_isIrreducible h)
  have hmem : su2Mat (a 0) (a 1) (a 2) ∈ invariants ρ :=
    ⟨su2Mat_mem _ _ _, fun γ => sub_eq_zero.1 (congrFun ha γ)⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := congrArg su2Coord hmem
  rw [su2Coord_su2Mat, su2Coord_zero] at h1
  funext e
  fin_cases e
  exacts [congrFun h1 0, congrFun h1 1, congrFun h1 2]

omit [Group Γ] in
/-- The coordinates of crossed homomorphisms are linear. -/
theorem cocycleCoord_eq_su2CoordLin {m : ℕ} (c : Fin m → Γ) (f : Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (s : Fin (m * 3)) :
    cocycleCoord c f s =
      su2CoordLin (finProdFinEquiv.symm s).2 (f (c (finProdFinEquiv.symm s).1)) :=
  su2Coord_eq_su2CoordLin _ _

omit [Group Γ] in
/-- The coordinates of a combination of crossed homomorphisms. -/
theorem cocycleCoord_sum_smul {m : ℕ} (c : Fin m → Γ) {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (F : ι → Γ → Matrix (Fin 2) (Fin 2) ℂ) (s : Fin (m * 3)) :
    cocycleCoord c (∑ i, a i • F i) s = ∑ i, a i * cocycleCoord c (F i) s := by
  simp only [cocycleCoord_eq_su2CoordLin, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
    smul_eq_mul]

/-- A crossed homomorphism with zero coordinates on a generating family vanishes. -/
theorem eq_zero_of_cocycleCoord_eq_zero {m : ℕ} {c : Fin m → Γ}
    (hc : Subgroup.closure (Set.range c) = ⊤) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : f ∈ cocycles ρ)
    (h : ∀ s, cocycleCoord c f s = 0) : f = 0 := by
  have h1 : cocyclesEval ρ c ⟨f, hf⟩ = 0 := funext fun i => Subtype.ext <| by
    change f (c i) = 0
    have hz : ∀ e, su2CoordLin e (f (c i)) = 0 := fun e => by
      have h2 := h (finProdFinEquiv (i, e))
      rwa [cocycleCoord_eq_su2CoordLin, Equiv.symm_apply_apply] at h2
    rw [← su2Mat_su2CoordLin (hf.1 (c i)), hz, hz, hz]
    ext p q
    fin_cases p <;> fin_cases q <;> simp [su2Mat]
  exact congrArg Subtype.val (cocyclesEval_injective ρ hc (h1.trans (map_zero _).symm))

omit [Group Γ] in
/-- The coordinates of a crossed homomorphism are continuous in its values. -/
theorem continuous_cocycleCoord {X : Type*} [TopologicalSpace X] {m : ℕ} (c : Fin m → Γ)
    {f : X → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ δ, Continuous fun y => f y δ)
    (s : Fin (m * 3)) : Continuous fun y => cocycleCoord c (f y) s := by
  simp only [cocycleCoord_eq_su2CoordLin]
  exact (su2CoordLin _).continuous_of_finiteDimensional.comp (hf _)

/-- The determinant of the orbit directions followed by the members of a frame, in the
coordinates of the values on the elements of `x`. -/
noncomputable def freeFrameDet (h : 3 + (n + 0 * 3) = g * 3) (x : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Matrix.of fun q s : Fin (g * 3) => cocycleCoord x
    (presentationFrame ρ f (fun i : Fin 0 => i.elim0) (Fin.cast h.symm q)) s).det

/-- The rows of the frame determinant: three orbit directions, then the frame. -/
theorem freeFrameDet_eq_det_sumElim (h : 3 + (n + 0 * 3) = g * 3) (x : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    let e : Fin 3 ⊕ Fin n ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
    freeFrameDet h x ρ f = (Matrix.of fun r t : Fin 3 ⊕ Fin n =>
      cocycleCoord x (Sum.elim (orbitCocycle ρ) f r) (e t)).det := by
  intro e
  rw [freeFrameDet, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext r t
  rcases r with i | j
  · have hq : Fin.cast h.symm (e (Sum.inl i)) = Fin.castAdd (n + 0 * 3) i := Fin.ext rfl
    simp [hq, presentationFrame]
  · have hq : Fin.cast h.symm (e (Sum.inr j)) = Fin.natAdd 3 (Fin.castAdd (0 * 3) j) :=
      Fin.ext rfl
    simp only [submatrix_apply, of_apply, hq, presentationFrame, Fin.append_right, Fin.append_left,
      Sum.elim_inr]

/-- The determinant in the coordinates of a free basis is a frame determinant. -/
theorem isFrameDet_freeFrameDet (x : FreeGroupBasis (Fin g) Γ) (h : 3 + (n + 0 * 3) = g * 3) :
    IsFrameDet Γ n (freeFrameDet h x) where
  change ρ _ f f' P _ _ hP := by
    choose C hC using fun j => exists_sum_orbitCocycle_eq (hP j)
    rw [freeFrameDet_eq_det_sumElim, freeFrameDet_eq_det_sumElim]
    set e : Fin 3 ⊕ Fin n ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
    set A : Matrix (Fin 3 ⊕ Fin n) (Fin 3 ⊕ Fin n) ℝ :=
      Matrix.of fun r t => cocycleCoord x (Sum.elim (orbitCocycle ρ) f r) (e t)
    have key : (Matrix.of fun r t : Fin 3 ⊕ Fin n =>
        cocycleCoord x (Sum.elim (orbitCocycle ρ) f' r) (e t)) =
        fromBlocks 1 0 (Matrix.of C) Pᵀ * A := by
      ext r t
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rcases r with i | j
      · simp [A, Matrix.one_apply]
      · have hf' : f' j = ∑ e', C j e' • orbitCocycle ρ e' + ∑ i, P i j • f i := by
          rw [hC j, sub_add_cancel]
        have hcoord : ∀ (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) s,
            cocycleCoord x (u + v) s = cocycleCoord x u s + cocycleCoord x v s := fun u v s => by
          simp [cocycleCoord_eq_su2CoordLin]
        simp [A, hf', hcoord, cocycleCoord_sum_smul]
    rw [key, Matrix.det_mul, det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_transpose]
  ne_zero ρ hρ f hf hind h0 := by
    rw [freeFrameDet_eq_det_sumElim] at h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    set e : Fin 3 ⊕ Fin n ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
    have hw : ∑ i, v (Sum.inl i) • orbitCocycle ρ i + ∑ j, v (Sum.inr j) • f j = 0 := by
      refine eq_zero_of_cocycleCoord_eq_zero (closure_range_freeGroupBasis x) (Submodule.add_mem _
        (coboundaries_le_cocycles ρ (sum_smul_orbitCocycle_mem ρ _))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j))) fun s => ?_
      obtain ⟨t, rfl⟩ := e.surjective s
      have h1 := congrFun hv0 t
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, of_apply, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, ← cocycleCoord_sum_smul] at h1
      simp only [cocycleCoord_eq_su2CoordLin, Pi.add_apply, map_add] at h1 ⊢
      exact h1
    have hb : (fun j => v (Sum.inr j)) = 0 := hind _ (by
      rw [eq_neg_of_add_eq_zero_right hw]
      exact Submodule.neg_mem _ (sum_smul_orbitCocycle_mem ρ _))
    have hb' : ∀ j, v (Sum.inr j) = 0 := congrFun hb
    have ha : (fun i => v (Sum.inl i)) = 0 := eq_zero_of_sum_smul_orbitCocycle hρ (by
      simpa [hb'] using hw)
    refine hv (funext fun r => ?_)
    rcases r with i | j
    exacts [congrFun ha i, hb' j]
  continuous σ f hσ hf := by
    simp only [freeFrameDet_eq_det_sumElim]
    refine Continuous.matrix_det (continuous_matrix fun r t => ?_)
    simp only [of_apply]
    refine continuous_cocycleCoord _ (fun δ => ?_) _
    rcases r with i | j
    · simp only [Sum.elim_inl, orbitCocycle]
      exact continuous_const.sub (((hσ δ).mul continuous_const).mul
        (continuous_star.comp (hσ δ)))
    · exact hf j δ

/-- A group with a free basis of at most one element has no irreducible representation. -/
theorem not_isIrreducible_of_basis_le_one (x : FreeGroupBasis (Fin g) Γ) (hg : g ≤ 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : ¬ IsIrreducible ρ := by
  intro h
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 h
  have : Subsingleton (Fin g) := by
    rw [Fin.subsingleton_iff_le_one]
    exact hg
  have hcomm : ∀ u w : Γ, u * w = w * u := by
    intro u w
    have hu : u ∈ Subgroup.closure (Set.range x) := by simp [closure_range_freeGroupBasis x]
    have hwm : w ∈ Subgroup.closure (Set.range x) := by simp [closure_range_freeGroupBasis x]
    have := Subgroup.isMulCommutative_closure (k := Set.range x) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [Subsingleton.elim i j])
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm
      (⟨u, hu⟩ : Subgroup.closure (Set.range x)) ⟨w, hwm⟩)
  exact hne (by rw [← map_mul, hcomm, map_mul])

/-- **Every free basis orients the irreducible locus.**  The irreducible locus of a group with a
free basis of `g` elements has an orientation induced by the basis, as a presentation without
relators. -/
theorem exists_isPresentationOrientation (x : FreeGroupBasis (Fin g) Γ)
    [HasTraceCharts Γ (3 * g - 3)] :
    ∃ o : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus Γ),
      IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o := by
  have hker : (MonoidHom.id Γ).ker =
      Subgroup.normalClosure (Set.range fun i : Fin 0 => (i.elim0 : Γ)) := by
    rw [MonoidHom.ker_id, eq_comm, Subgroup.normalClosure_eq_bot_iff]
    rintro _ ⟨i, -⟩
    exact i.elim0
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have : IsEmpty (irreducibleLocus Γ) := ⟨fun y => by
      obtain ⟨ρ, -, hρ⟩ := y.2
      exact not_isIrreducible_of_basis_le_one x (by omega) ρ hρ⟩
    exact ⟨⟨fun y => isEmptyElim y, fun y => isEmptyElim y⟩, Function.surjective_id, hker,
      fun ρ hρ => isEmptyElim (⟨_, hρ⟩ : irreducibleLocus Γ)⟩
  have hdim : 3 + ((3 * g - 3) + 0 * 3) = g * 3 := by omega
  have hΓ := hasTangentCharts_of_freeGroupBasis x
  have hD := isFrameDet_freeFrameDet x hdim
  obtain ⟨o, ho⟩ := hΓ.exists_orientation_of_isFrameDet hD
  refine ⟨o, Function.surjective_id, hker, fun ρ hρ => ⟨?_, ?_⟩⟩
  · obtain ⟨γ, f, hf, hD', hT⟩ := hΓ.exists_frame_pos hD (by omega) hρ
    exact ⟨γ, hdim, f, fun i => i.elim0, hf, fun i => i.elim0, fun i => i.elim0,
      hD', hT⟩
  · rintro γ ⟨hdim', f, ν, hf, -, -, hD', hT⟩
    have hν : ν = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    subst hν
    exact ho ρ hρ γ f hf (mul_pos hD' hT)

end Casson
