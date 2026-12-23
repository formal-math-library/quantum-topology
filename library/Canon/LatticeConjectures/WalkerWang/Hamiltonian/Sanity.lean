/-
Tests for the Walker–Wang Hamiltonian on arbitrary cellulations.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.LatticeConjectures.WalkerWang.Sanity
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette

/-!
# Tests for the Walker–Wang Hamiltonian

* On a regular system it is `FusionTheory.walkerWangHamiltonian`.
* On the three-torus cut into one cube, with four vertices and three squares, the vacuum has the
  energy `-7`, for semions and for the toric code.
* Without plaquettes the admissible vacuum of the dumbbell has the energy `-2`, and a charge on
  the bridge between two vacuum loops, admissible nowhere, the energy `0`.
* A semion string over one edge of the theta graph and under another is mixed into the vacuum with
  the phase `i`.
* The states fixed by all terms have the energy `-(|V| + |P|)`. No energy is lower, on admissible
  vectors or on any others, and only those states reach it.
* With a nondegenerate braiding, a plaquette whose strings see a flux other than the vacuum does not
  lower the energy.
* The lowest energy has one state on the three-torus for Fibonacci anyons; on the projective space
  it has one for semions and two for the charges of the toric code, whose braiding is trivial.
-/

namespace LatticeConjectures.HamiltonianTest

set_option synthInstance.maxSize 2000

open CombinatorialMapB FusionTheory
open scoped InnerProductSpace

section Laws

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} [Fintype P] {T : FusionTheory M} (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir}) (L : PlaquetteCurves Γ P)

/-- Link with the regular model: when every curve runs along an edge once, the Hamiltonian is
that of the regular model. -/
theorem hamiltonian_ofSystem (S : Γ.PlaquetteSystem P) :
    (ofSystem S).hamiltonian T B b = T.walkerWangHamiltonian B Γ b S := by
  simp only [PlaquetteCurves.hamiltonian, walkerWangHamiltonian,
    fun p => (WalkerWangCurvesTest.plaquetteOp_regular T B b p S).1]

/-- A ground state has minus the number of all terms as its energy. -/
theorem hamiltonian_apply_of_mem_groundSpace {w} (hw : w ∈ L.groundSpace T B b) :
    L.hamiltonian T B b w = (-(Fintype.card V + Fintype.card P : ℂ)) • w := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    ContinuousLinearMap.coe_coe] at hw
  simp only [PlaquetteCurves.hamiltonian, _root_.sub_apply, _root_.neg_apply,
    _root_.sum_apply, hw.1, hw.2, Finset.sum_const, Finset.card_univ]
  module

/-- On admissible vectors the energy is at least minus the number of all terms, and equal to it
exactly on the ground states. -/
theorem hamiltonian_energy {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ v, T.vertexProj Γ b v w = w) :
    -(Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 ≤ (⟪w, L.hamiltonian T B b w⟫_ℂ).re ∧
      ((⟪w, L.hamiltonian T B b w⟫_ℂ).re = -(Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 ↔
        w ∈ L.groundSpace T B b) := by
  have gap : ∀ p, ‖w - L.plaquetteOp T B b p w‖ ^ 2 =
      ‖w‖ ^ 2 - (⟪w, L.plaquetteOp T B b p w⟫_ℂ).re := by
    intro p
    obtain ⟨hadm, -, hidem, -⟩ :=
      WalkerWangCurvesTest.plaquetteOp_commuting_projections L B b hw hw p
    have h := (WalkerWangCurvesTest.plaquetteOp_commuting_projections L B b hw hadm p).2.1
    rw [hidem] at h
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (L.plaquetteOp T B b p w), h]
    simp only [RCLike.re_to_complex]
    ring
  have he : (⟪w, L.hamiltonian T B b w⟫_ℂ).re + (Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 =
      ∑ p, ‖w - L.plaquetteOp T B b p w‖ ^ 2 := by
    have hn : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      PlaquetteCurves.hamiltonian, _root_.neg_apply, _root_.sub_apply, _root_.sum_apply, hw,
      inner_sub_right, inner_neg_right, inner_sum, Complex.sub_re,
      Complex.neg_re, Complex.re_sum, ← Nat.cast_smul_eq_nsmul ℂ, inner_smul_right, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hn]
    ring
  have h0 := Finset.sum_nonneg fun (p : P) (_ : p ∈ Finset.univ) =>
    sq_nonneg ‖w - L.plaquetteOp T B b p w‖
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul, neg_neg, he,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe]
  exact ⟨fun h => ⟨hw, fun p => (h p).symm⟩, fun h p => (h.2 p).symm⟩

/-- The ground states among all vectors, admissible or not: no vector has an energy below minus
the number of all terms, and exactly the vectors that every term fixes have that energy. -/
theorem hamiltonian_energy_eq_iff (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    -(Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 ≤ (⟪w, L.hamiltonian T B b w⟫_ℂ).re ∧
      ((⟪w, L.hamiltonian T B b w⟫_ℂ).re = -(Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 ↔
        w ∈ L.groundSpace T B b) := by
  have gap : ∀ y : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x), ‖y‖ ≤ ‖w‖ →
      0 ≤ ‖w‖ ^ 2 - (⟪w, y⟫_ℂ).re ∧ (‖w‖ ^ 2 - (⟪w, y⟫_ℂ).re = 0 ↔ y = w) := by
    intro y hy
    have h := norm_sub_sq (𝕜 := ℂ) w y
    simp only [RCLike.re_to_complex] at h
    have h2 : ‖y‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    have h0 := sq_nonneg ‖w - y‖
    refine ⟨by linarith, fun h' => ?_, ?_⟩
    · have : ‖w - y‖ ^ 2 = 0 := by linarith
      rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm] at this
    · rintro rfl
      linarith [inner_self_eq_norm_sq (𝕜 := ℂ) y, RCLike.re_to_complex (x := ⟪y, y⟫_ℂ)]
  have gapA := fun v => gap (T.vertexProj Γ b v w)
    (((T.vertexProj Γ b v).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg w) (isStarProjection_vertexProj v).norm_le))
  have gapB := fun p => gap _ (L.norm_plaquetteOp_apply_le B b p w)
  have he : (⟪w, L.hamiltonian T B b w⟫_ℂ).re + (Fintype.card V + Fintype.card P : ℝ) * ‖w‖ ^ 2 =
      (∑ v, (‖w‖ ^ 2 - (⟪w, T.vertexProj Γ b v w⟫_ℂ).re)) +
        ∑ p, (‖w‖ ^ 2 - (⟪w, L.plaquetteOp T B b p w⟫_ℂ).re) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      PlaquetteCurves.hamiltonian, _root_.neg_apply, _root_.sub_apply, _root_.sum_apply,
      inner_sub_right, inner_neg_right, inner_sum, Complex.sub_re, Complex.neg_re, Complex.re_sum]
    ring
  have hA := Finset.sum_nonneg fun (v : V) (_ : v ∈ Finset.univ) => (gapA v).1
  have hB := Finset.sum_nonneg fun (p : P) (_ : p ∈ Finset.univ) => (gapB p).1
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul, neg_neg, he, add_eq_zero_iff_of_nonneg hA hB,
    Finset.sum_eq_zero_iff_of_nonneg fun v _ => (gapA v).1,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ => (gapB p).1]
  simp only [Finset.mem_univ, true_imp_iff, gapA, gapB, PlaquetteCurves.groundSpace,
    Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, ContinuousLinearMap.coe_coe, sub_eq_zero]

/-- The vectors of the lowest energy, minus the number of all terms, are the ground states. -/
theorem eigenspace_hamiltonian :
    Module.End.eigenspace (L.hamiltonian T B b).toLinearMap
      (-(Fintype.card V + Fintype.card P : ℂ)) = L.groundSpace T B b := by
  ext w
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
  refine ⟨fun h => (hamiltonian_energy_eq_iff B b L w).2.1 ?_,
    hamiltonian_apply_of_mem_groundSpace B b L⟩
  have hn : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
  rw [h, inner_smul_right, Complex.mul_re, hn]
  simp

/-- **Flux costs energy.** Let the braiding be nondegenerate, and let every string round a plaquette
`p` act on an admissible vector as a loop linked with a strand `x p`. Then only the plaquettes at
which this strand is the vacuum lower the energy. -/
theorem hamiltonian_of_flux (hB : B.IsNondegenerate) (x : P → M)
    {w : EuclideanSpace ℂ ((z : E ⊕ V) → T.SiteBasis Γ z)} (hw : ∀ v, T.vertexProj Γ b v w = w)
    (hx : ∀ p s, L.loopOp T B b p s w = hopfChar B (x p) s • w) :
    L.hamiltonian T B b w =
      (-(Fintype.card V + (Finset.univ.filter fun p => x p = T.one).card : ℂ)) • w := by
  have hp (p : P) : L.plaquetteOp T B b p w = if x p = T.one then w else 0 := by
    simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, hx, smul_smul,
      ← Finset.sum_smul, sum_qdim_mul_hopfChar B hB]
    split_ifs with h
    · rw [inv_mul_cancel₀, one_smul]
      exact_mod_cast (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
        ⟨T.one, Finset.mem_univ _⟩).ne'
    · simp
  simp only [PlaquetteCurves.hamiltonian, _root_.sub_apply, _root_.neg_apply, _root_.sum_apply, hw,
    hp, Finset.sum_const, Finset.card_univ, ← Finset.sum_filter]
  module

end Laws

section Values

open SignModel DumbbellCurves CombinatorialMapB.Dumbbell WalkerWangCurvesTest ThetaSphere

/-- On the cubic lattice with one cube the vacuum has the energy `-7`: four vertices and three
squares, each fixing it. -/
theorem hamiltonian_cubeTorus_vacuum (w : Bool) :
    CubeTorus.squares.hamiltonian (signTheory w) (signBraiding w) cubeBranching
        (EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1) =
      (-7 : ℂ) • EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1 := by
  rw [hamiltonian_apply_of_mem_groundSpace _ _ _ (cubeTorus_vacuum_mem_groundSpace w)]
  norm_num

/-- Without plaquettes only the vertices count: the vacuum of the dumbbell has the energy `-2`
and a charge on the bridge between vacuum loops, admissible at neither end, the energy `0`. -/
theorem hamiltonian_bare :
    bareDumbbell.hamiltonian (signTheory false) (signBraiding false) dumbbellBranching
        (EuclideanSpace.single (signConfig (V := Fin 2) (Γ := dumbbell) false ![1, 1, 1]) 1) =
      (-2 : ℂ) •
        EuclideanSpace.single (signConfig (V := Fin 2) (Γ := dumbbell) false ![1, 1, 1]) 1 ∧
    bareDumbbell.hamiltonian (signTheory false) (signBraiding false) dumbbellBranching
        (EuclideanSpace.single (signConfig (V := Fin 2) (Γ := dumbbell) false ![1, -1, 1]) 1) =
      0 := by
  let c := signConfig (V := Fin 2) (Γ := dumbbell) false ![1, -1, 1]
  have h0 : ∀ v, ¬ (signTheory false).IsAdmissibleAt dumbbell dumbbellBranching.1 c v := by
    intro v ha
    obtain ⟨r, hr, hroot⟩ : ∃ r, dumbbell.vert r = v ∧ dumbbell.IsRoot dumbbellBranching.1 r := by
      revert v
      decide +kernel
    obtain ⟨z, hz⟩ := ha r hr (Or.inl hroot)
    rw [isStateAt_signConfig dumbbellBranching false _ hroot] at hz
    have := hz.2
    clear hz ha
    revert this hroot
    revert r v
    decide +kernel
  constructor
  · rw [hamiltonian_apply_of_mem_groundSpace _ _ _
      (single_mem_groundSpace_bare _ vacuum_isAdmissibleAt_bare)]
    norm_num
  · have hA : ∀ v, (signTheory false).vertexProj dumbbell dumbbellBranching v
        (EuclideanSpace.single c 1) = 0 := by
      intro v
      ext c'
      by_cases hc : c' = c
      · subst hc
        simp [vertexProj, Matrix.mulVec_diagonal, h0 v]
      · simp [vertexProj, Matrix.mulVec_diagonal, hc]
    simp [PlaquetteCurves.hamiltonian, hA, c]

/-- Over and under: with a string that runs over one edge of the theta graph and under another, the
Hamiltonian of semions mixes the vacuum with the configuration of that string, with the phase `i`.
Both vertices admit the vacuum, so its own coefficient is `-2 - 1/2`. -/
theorem hamiltonian_linked_semion :
    (ofSystem linkedSystem).hamiltonian (signTheory true) (signBraiding true) circleBranching
        (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
      (-5 / 2 : ℂ) • EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 -
        (Complex.I / 2) •
          EuclideanSpace.single (signConfig true (![-1, -1, 1] : Fin 3 → ℤˣ)) 1 := by
  have hv : ∀ v, (signTheory true).IsAdmissibleAt thetaSphere circleBranching.1
      (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) v := by
    intro v r _ h
    have hr : thetaSphere.IsRoot circleBranching.1 r := by
      rcases h with h | h
      · exact h
      · revert v r
        decide +kernel
    exact ⟨_, (isStateAt_signConfig circleBranching true _ hr _).2 ⟨rfl, one_mul 1⟩⟩
  have hA : ∀ v, (signTheory true).vertexProj thetaSphere circleBranching v
      (EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1) =
        EuclideanSpace.single (signConfig true fun _ : Fin 3 => (1 : ℤˣ)) 1 := by
    intro v
    ext c
    by_cases hc : c = signConfig true fun _ : Fin 3 => (1 : ℤˣ)
    · subst hc
      simp [vertexProj, Matrix.mulVec_diagonal, hv]
    · simp [vertexProj, Matrix.mulVec_diagonal, hc]
  simp only [PlaquetteCurves.hamiltonian, _root_.neg_apply, _root_.sub_apply, _root_.sum_apply, hA,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one,
    linked_plaquetteOp_semion]
  module

/-- For Fibonacci anyons with a nondegenerate braiding, and there is one, the three-torus of one
cube has one state of lowest energy. -/
theorem eigenspace_hamiltonian_fibonacci :
    (∃ B : fibonacci.Braiding, B.IsNondegenerate) ∧
      ∀ B : fibonacci.Braiding, B.IsNondegenerate →
        ∀ b : {dir : Fin 6 → Fin 12 // CubeTorus.tree.IsBranching dir},
          Module.finrank ℂ (Module.End.eigenspace
            (CubeTorus.squares.hamiltonian fibonacci B b).toLinearMap (-7)) = 1 := by
  refine ⟨finrank_groundSpace_fibonacci.1, fun B hB b => ?_⟩
  rw [show Module.End.eigenspace (CubeTorus.squares.hamiltonian fibonacci B b).toLinearMap (-7) =
      CubeTorus.squares.groundSpace fibonacci B b by rw [← eigenspace_hamiltonian]; norm_num]
  exact (finrank_groundSpace_fibonacci.2 B hB).1 b

/-- On the projective space cut into one ball semions have one state of lowest energy, while the
toric code charges, whose braiding is trivial, have two. -/
theorem eigenspace_hamiltonian_signs
    (b : {dir : Fin 3 → Fin 6 // dumbbell.IsBranching dir}) :
    Module.finrank ℂ (Module.End.eigenspace
        (projective.hamiltonian (signTheory true) (signBraiding true) b).toLinearMap (-4)) = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (projective.hamiltonian (signTheory false)
        (signBraiding false) b).toLinearMap (-4)) = 2 := by
  have h (w : Bool) : Module.End.eigenspace
      (projective.hamiltonian (signTheory w) (signBraiding w) b).toLinearMap (-4) =
        projective.groundSpace (signTheory w) (signBraiding w) b := by
    rw [← eigenspace_hamiltonian]
    norm_num
  rw [h, h]
  exact finrank_groundSpace_projective b

end Values

end LatticeConjectures.HamiltonianTest
