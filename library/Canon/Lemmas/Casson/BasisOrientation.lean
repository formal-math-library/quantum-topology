/-
The orientations induced by two free bases of the group of a handlebody.
-/
import Canon.Lemmas.Casson.PresentationOrientation
import Canon.Lemmas.SU2Rep.LocusSign
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Orientations induced by two free bases

The values of a crossed homomorphism on a second free basis depend linearly on its values on the
first one.  The determinant of this change is continuous in the representation and has no zero;
as `SU(2)` is connected it has everywhere the sign that it has at the trivial representation,
where it is the cube of the determinant of the exponent sums of the second basis in the first.
So the second basis induces the orientation of the first one when this determinant is positive,
and the reversed orientation when it is negative.

## Main definitions

* `Casson.changeLin`: the change of coordinates of crossed homomorphisms given by words.
* `Casson.basisMatrix`: the exponent sums of one free basis in another.

## Main results

* `Casson.exponentSum_map`: exponent sums of an image.
* `Casson.det_changeLin_mul_pos`: the sign of the determinant of the change.
* `Casson.isPresentationOrientation_basisChange`: the orientations induced by two free bases.
-/

noncomputable section

open Matrix SU2Rep
open Casson.IsCassonOrientation (cocycleCoord orbitCocycle exponentSum IsPositiveTraceFrame
  IsPresentationOrientation)
open scoped Manifold Kronecker

namespace Casson

variable {Γ : Type*} [Group Γ] {g n : ℕ}

/-! ### Exponent sums -/

/-- Exponent sums are additive. -/
theorem exponentSum_hom {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G) :
    ∃ φ : G →* Multiplicative (Fin g → ℤ), ∀ γ, (φ γ).toAdd = exponentSum x γ :=
  ⟨(FreeGroup.lift fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))).comp
    x.repr.toMonoidHom, fun _ => rfl⟩

/-- An element of a basis has a unit vector of exponent sums. -/
theorem exponentSum_self {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G) (j : Fin g) :
    exponentSum x (x j) = Pi.single j 1 := by
  simp [exponentSum]

/-- The exponent sums of an image are combinations of those of the images of a basis. -/
theorem exponentSum_map {m : ℕ} {F G : Type*} [Group F] [Group G] (x : FreeGroupBasis (Fin m) F)
    (y : FreeGroupBasis (Fin g) G) (φ : F →* G) (γ : F) (k : Fin g) :
    exponentSum y (φ γ) k = ∑ i, exponentSum x γ i * exponentSum y (φ (x i)) k := by
  obtain ⟨ex, hex⟩ := exponentSum_hom x
  obtain ⟨ey, hey⟩ := exponentSum_hom y
  let L : (Fin m → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i, v i * exponentSum y (φ (x i)) k
      map_zero' := by simp
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib] }
  have h : ((AddMonoidHom.toMultiplicative L).comp ex) =
      ((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) k)).comp
        (ey.comp φ)) := x.ext_hom _ _ fun i => by
    apply Multiplicative.toAdd.injective
    simp [L, AddMonoidHom.toMultiplicative, hex, hey, exponentSum_self, Pi.single_apply]
  have := congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)
  simpa [L, AddMonoidHom.toMultiplicative, hex, hey, mul_comm] using this.symm

/-- The exponent sums of the elements of the free basis `x'` in the free basis `x`, a row for each
element of `x'`. -/
def basisMatrix (x x' : FreeGroupBasis (Fin g) Γ) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i k => exponentSum x (x' i) k

/-! ### The change of coordinates of crossed homomorphisms -/

/-- The coordinates of the values on the words `w` of the crossed homomorphism of a free group
with given coordinates of values on the generators. -/
def changeLin (w : Fin g → FreeGroup (Fin g)) (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    (Fin g × Fin 3 → ℝ) →ₗ[ℝ] (Fin g × Fin 3 → ℝ) :=
  LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ freeCocycleLin (FreeGroup.lift u) (w p.1) ∘ₗ
    su2Family (Fin g)

/-- The coordinates of the value on a word. -/
theorem changeLin_apply (w : Fin g → FreeGroup (Fin g))
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin g × Fin 3 → ℝ) (p : Fin g × Fin 3) :
    changeLin w u ξ p =
      su2CoordLin p.2 (freeCocycle (FreeGroup.lift u) (su2Family (Fin g) ξ) (w p.1)) :=
  rfl

/-- The change by an automorphism is undone by the change by its inverse. -/
theorem changeLin_symm_comp (σ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    changeLin (fun i => σ.symm (FreeGroup.of i))
        (fun i => FreeGroup.lift u (σ (FreeGroup.of i))) ∘ₗ
      changeLin (fun i => σ (FreeGroup.of i)) u = LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  set f := freeCocycle (FreeGroup.lift u) (su2Family (Fin g) ξ)
  have hlift : FreeGroup.lift (fun i => FreeGroup.lift u (σ (FreeGroup.of i))) =
      (FreeGroup.lift u).comp σ.toMonoidHom := FreeGroup.ext_hom _ _ fun i => by simp
  have hX : su2Family (Fin g) (changeLin (fun i => σ (FreeGroup.of i)) u ξ) =
      fun i => f (σ.toMonoidHom (FreeGroup.of i)) := funext fun i => by
    rw [su2Family_apply]
    exact su2Mat_su2CoordLin (freeCocycle_mem_su2 _ (su2Family_mem ξ) _)
  have h := congrFun (comp_eq_freeCocycle (FreeGroup.lift u) σ.toMonoidHom
    (f := f) (freeCocycle_mul _ _)) (σ.symm (FreeGroup.of p.1))
  rw [LinearMap.comp_apply, changeLin_apply, hX, hlift, ← h]
  simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
    LinearMap.id_coe, id_eq]
  rw [show f (FreeGroup.of p.1) = su2Family (Fin g) ξ p.1 from freeCocycle_of _ _ _,
    su2CoordLin_su2Family]

/-- The change by an automorphism has non-zero determinant. -/
theorem det_changeLin_ne_zero (σ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    LinearMap.det (changeLin (fun i => σ (FreeGroup.of i)) u) ≠ 0 := by
  intro h
  have := congrArg LinearMap.det (changeLin_symm_comp σ u)
  rw [LinearMap.det_comp, h, mul_zero, LinearMap.det_id] at this
  exact zero_ne_one this

/-- The value of a crossed homomorphism on a word is continuous in the representation. -/
theorem continuous_freeCocycle_lift (X : Fin g → Matrix (Fin 2) (Fin 2) ℂ)
    (z : FreeGroup (Fin g)) : Continuous fun u : Fin g → specialUnitaryGroup (Fin 2) ℂ =>
      freeCocycle (FreeGroup.lift u) X z := by
  have hcoe : ∀ v : FreeGroup (Fin g), Continuous fun u : Fin g → specialUnitaryGroup (Fin 2) ℂ =>
      (FreeGroup.lift u v).1 := fun v => by
    induction v using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of i =>
      simp only [FreeGroup.lift_apply_of]
      exact continuous_subtype_val.comp (continuous_apply i)
    | inv_of i ih =>
      simp only [map_inv, SU2Rep.coe_inv]
      exact ih.star
    | mul v w hv hw =>
      simp only [map_mul, Submonoid.coe_mul]
      exact hv.mul hw
  induction z using FreeGroup.induction_on with
  | C1 => simpa [freeCocycle_one] using continuous_const
  | of i => simpa [freeCocycle_of] using continuous_const
  | inv_of i ih =>
    simp only [cocycle_inv _ (freeCocycle_mul _ _), SU2Rep.coe_inv]
    exact (((hcoe _).mul ih).mul (hcoe _).star).neg
  | mul v w hv hw =>
    simp only [freeCocycle_mul, SU2Rep.coe_inv]
    exact hv.add (((hcoe _).mul hw).mul (hcoe _).star)

/-- The determinant of the change is continuous in the representation. -/
theorem continuous_det_changeLin (w : Fin g → FreeGroup (Fin g)) :
    Continuous fun u => LinearMap.det (changeLin w u) := by
  simp only [← LinearMap.det_toMatrix']
  refine Continuous.matrix_det (continuous_matrix fun p q => ?_)
  simp only [LinearMap.toMatrix'_apply, changeLin_apply]
  exact (su2CoordLin p.2).continuous_of_finiteDimensional.comp
    (continuous_freeCocycle_lift _ _)

/-- At the trivial representation the value of a crossed homomorphism is the combination of its
values on the generators with the exponent sums as coefficients. -/
theorem freeCocycle_lift_one (X : Fin g → Matrix (Fin 2) (Fin 2) ℂ) (z : FreeGroup (Fin g)) :
    freeCocycle (FreeGroup.lift (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ)) X z =
      ∑ k, ((exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) z k : ℤ) : ℝ) • X k := by
  obtain ⟨φ, hφ⟩ := exponentSum_hom (FreeGroupBasis.ofFreeGroup (Fin g))
  simp only [← hφ]
  have h1 : ∀ v : FreeGroup (Fin g),
      FreeGroup.lift (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ) v = 1 := fun v =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift (1 : Fin g → _)) 1 fun i => by simp) v
  induction z using FreeGroup.induction_on with
  | C1 => simp [freeCocycle_one]
  | of i =>
    rw [freeCocycle_of]
    simp only [hφ]
    have : exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.of i) = Pi.single i 1 := by
      simpa using exponentSum_self (FreeGroupBasis.ofFreeGroup (Fin g)) i
    simp [this, Pi.single_apply, ite_smul]
  | inv_of i ih =>
    rw [cocycle_inv _ (freeCocycle_mul _ _), h1, ih]
    simp [map_inv]
  | mul v w hv hw =>
    rw [freeCocycle_mul, h1, hv, hw]
    simp [map_mul, add_smul, Finset.sum_add_distrib]

/-- **The sign of the change.** The determinant of the change by an automorphism has at every
representation the sign of the determinant of the exponent sums. -/
theorem det_changeLin_mul_pos (σ : FreeGroup (Fin g) ≃* FreeGroup (Fin g))
    (u : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    0 < LinearMap.det (changeLin (fun i => σ (FreeGroup.of i)) u) *
      ((Matrix.of fun i k => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g))
        (σ (FreeGroup.of i)) k).det : ℝ) := by
  set w := fun i => σ (FreeGroup.of i)
  set E : Matrix (Fin g) (Fin g) ℤ :=
    Matrix.of fun i k => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (w i) k
  set D := fun v => LinearMap.det (changeLin w v)
  have hne : ∀ v, D v ≠ 0 := det_changeLin_ne_zero σ
  have h1 : D 1 = (E.det : ℝ) ^ 3 := by
    have hmat : LinearMap.toMatrix' (changeLin w 1) =
        E.map (Int.cast : ℤ → ℝ) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext ⟨i, a⟩ ⟨k, b⟩
      rw [LinearMap.toMatrix'_apply, changeLin_apply, freeCocycle_lift_one, map_sum]
      simp only [map_smul, su2CoordLin_su2Family, kroneckerMap_apply, map_apply, smul_eq_mul]
      simp [E, Matrix.one_apply, Pi.single_apply, ite_and]
    simp only [D]
    rw [← LinearMap.det_toMatrix', hmat, det_kronecker]
    rw [det_one, one_pow, mul_one, Fintype.card_fin]
    exact congrArg (· ^ 3) (RingHom.map_det (Int.castRingHom ℝ) E).symm
  have hE : (E.det : ℝ) ≠ 0 := fun h => hne 1 (by rw [h1, h]; simp)
  have hc : Continuous D := continuous_det_changeLin w
  have hsame : 0 < D u * D 1 := by
    have := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
    rcases lt_or_gt_of_ne (hne 1) with h | h <;> rcases lt_or_gt_of_ne (hne u) with h' | h'
    · exact mul_pos_of_neg_of_neg h' h
    · obtain ⟨B, hB⟩ := intermediate_value_univ 1 u hc ⟨h.le, h'.le⟩
      exact absurd hB (hne B)
    · obtain ⟨B, hB⟩ := intermediate_value_univ u 1 hc ⟨h'.le, h.le⟩
      exact absurd hB (hne B)
    · exact mul_pos h' h
  rw [h1, show D u * (E.det : ℝ) ^ 3 = D u * (E.det : ℝ) * (E.det : ℝ) ^ 2 by ring] at hsame
  exact pos_of_mul_pos_left hsame (sq_nonneg _)

/-! ### Two bases -/

variable (x x' : FreeGroupBasis (Fin g) Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The determinant of the change of coordinates from the free basis `x` to `x'` at a
representation. -/
def changeJacobian : ℝ :=
  LinearMap.det (changeLin (fun i => x.repr (x' i)) fun i => ρ (x i))

/-- It has the sign of the determinant of the exponent sums. -/
theorem changeJacobian_mul_pos : 0 < changeJacobian x x' ρ * ((basisMatrix x x').det : ℝ) := by
  have hσ : (fun i => (x'.repr.symm.trans x.repr) (FreeGroup.of i)) = fun i => x.repr (x' i) :=
    funext fun i => by
      rw [MulEquiv.trans_apply]
      exact congrArg x.repr (x'.repr.symm_apply_eq.2 (x'.repr_apply_coe i).symm)
  have h := det_changeLin_mul_pos (x'.repr.symm.trans x.repr) fun i => ρ (x i)
  simp only [congrFun hσ] at h
  exact h

/-- The values on the second basis of a crossed homomorphism with given values on the first. -/
theorem su2CoordLin_basisChange {F : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hF : F ∈ cocycles ρ)
    (p : Fin g × Fin 3) : su2CoordLin p.2 (F (x' p.1)) =
      changeLin (fun i => x.repr (x' i)) (fun i => ρ (x i))
        (fun q => su2CoordLin q.2 (F (x q.1))) p := by
  rw [changeLin_apply]
  have hval : su2Family (Fin g) (fun q => su2CoordLin q.2 (F (x q.1))) = fun i => F (x i) :=
    funext fun i => (su2Family_apply _ _).trans (su2Mat_su2CoordLin (hF.1 _))
  have hx : ∀ i, x.repr.symm (FreeGroup.of i) = x i := fun i =>
    x.repr.symm_apply_eq.2 (x.repr_apply_coe i).symm
  have hρ : FreeGroup.lift (fun i => ρ (x i)) = ρ.comp x.repr.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun i => by simp [hx]
  have h := congrFun (comp_eq_freeCocycle ρ x.repr.symm.toMonoidHom hF.2) (x.repr (x' p.1))
  simp only [Function.comp_apply, MulEquiv.coe_toMonoidHom, hx, MulEquiv.symm_apply_apply] at h
  rw [hval, hρ, ← h]

/-- A frame determinant in the coordinates of the second basis. -/
theorem freeFrameDet_basisChange (h : 3 + (n + 0 * 3) = g * 3)
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ) :
    freeFrameDet h x' ρ f = changeJacobian x x' ρ * freeFrameDet h x ρ f := by
  rw [freeFrameDet_eq_det_sumElim, freeFrameDet_eq_det_sumElim]
  set e : Fin 3 ⊕ Fin n ≃ Fin (g * 3) := finSumFinEquiv.trans (finCongr (by omega))
  set W := LinearMap.toMatrix' (changeLin (fun i => x.repr (x' i)) fun i => ρ (x i)) with hW
  set e' : Fin 3 ⊕ Fin n ≃ Fin g × Fin 3 := e.trans finProdFinEquiv.symm
  have key : (Matrix.of fun r t : Fin 3 ⊕ Fin n =>
      cocycleCoord x' (Sum.elim (orbitCocycle ρ) f r) (e t)) =
      (Matrix.of fun r t => cocycleCoord x (Sum.elim (orbitCocycle ρ) f r) (e t)) *
        (W.submatrix e' e')ᵀ := by
    ext r t
    have hF : Sum.elim (orbitCocycle ρ) f r ∈ cocycles ρ := by
      rcases r with i | j
      · refine coboundaries_le_cocycles ρ ?_
        have h1 : ∑ e, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) e • orbitCocycle ρ e =
            orbitCocycle ρ i := by simp [Pi.single_apply]
        show orbitCocycle ρ i ∈ _
        exact h1 ▸ sum_smul_orbitCocycle_mem ρ _
      · exact hf j
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply,
      cocycleCoord_eq_su2CoordLin]
    rw [su2CoordLin_basisChange x x' ρ hF, ← LinearMap.toMatrix'_mulVec, Matrix.mulVec,
      dotProduct]
    refine Fintype.sum_equiv e'.symm _ _ fun q => ?_
    simp [e', mul_comm, W]
  rw [key, det_mul, det_transpose, det_submatrix_equiv_self, mul_comm, hW,
    LinearMap.det_toMatrix']
  rfl

/-- A positive frame of a free basis, read through the frame determinant. -/
theorem isPositiveTraceFrame_iff (h : 3 + (n + 0 * 3) = g * 3) (γ : Fin n → Γ) :
    IsPositiveTraceFrame x (fun i : Fin 0 => i.elim0) (MonoidHom.id Γ) ρ γ ↔
      ∃ f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, f j ∈ cocycles ρ) ∧
        0 < freeFrameDet h x ρ f ∧ 0 < traceTangentDet ρ γ f := by
  constructor
  · rintro ⟨_, f, ν, hf, -, -, hD, hT⟩
    have hν : ν = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    subst hν
    exact ⟨f, hf, hD, hT⟩
  · rintro ⟨f, hf, hD, hT⟩
    exact ⟨h, f, fun i => i.elim0, hf, fun i => i.elim0, fun i => i.elim0, hD, hT⟩

open scoped Classical in
/-- Preservation of the orientation by trace coordinates, as a sign. -/
theorem preservesAt_traceCoord_iff [HasTraceCharts Γ n]
    (o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)) (γ : Fin n → Γ)
    (ξ : irreducibleLocus Γ) :
    o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ξ ↔
      (1 : SignType) = locusSign o ξ *
        SignType.sign (HasTangentCharts.traceJacobian γ ξ).det := by
  have h := Manifold.carriesOrientation_iff_sign_det (modelOrientation n) (o.toFun ξ)
    (modelOrientation n) (HasTangentCharts.traceJacobian γ ξ)
  rw [if_pos rfl] at h
  exact h

/-- Two bases induce the same orientation or opposite ones, by the sign of the change of first
homology. -/
theorem isPresentationOrientation_basisChange [HasTraceCharts Γ (3 * g - 3)]
    {o : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus Γ)}
    (ho : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o) :
    (0 < (basisMatrix x x').det →
      IsPresentationOrientation x' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o) ∧
    ((basisMatrix x x').det < 0 →
      IsPresentationOrientation x' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o)) := by
  refine ⟨fun hdet => ⟨ho.1, ho.2.1, fun ρ hρ => ?_⟩, fun hdet => ⟨ho.1, ho.2.1, fun ρ hρ => ?_⟩⟩
  all_goals have hirr := mk_mem_irreducibleLocus_iff.1 hρ
  all_goals have hg : 2 ≤ g := Nat.le_of_not_lt fun h =>
    not_isIrreducible_of_basis_le_one x (by omega) ρ hirr
  all_goals have hdim : 3 + ((3 * g - 3) + 0 * 3) = g * 3 := by omega
  · have hJ : 0 < changeJacobian x x' ρ :=
      (pos_iff_pos_of_mul_pos (changeJacobian_mul_pos x x' ρ)).2 (by exact_mod_cast hdet)
    have e : ∀ γ, IsPositiveTraceFrame x' (fun i : Fin 0 => i.elim0) (MonoidHom.id Γ) ρ γ ↔
        IsPositiveTraceFrame x (fun i : Fin 0 => i.elim0) (MonoidHom.id Γ) ρ
          (γ : Fin (3 * g - 3) → Γ) := fun γ => by
      rw [isPositiveTraceFrame_iff x' ρ hdim, isPositiveTraceFrame_iff x ρ hdim]
      refine exists_congr fun f => and_congr_right fun hf => and_congr_left fun _ => ?_
      rw [freeFrameDet_basisChange x x' ρ hdim hf, mul_pos_iff_of_pos_left hJ]
    obtain ⟨⟨γ, hγ⟩, hall⟩ := ho.2.2 ρ hρ
    exact ⟨⟨γ, (e γ).2 hγ⟩, fun γ hγ => hall γ ((e γ).1 hγ)⟩
  · have hΓ := hasTangentCharts_of_freeGroupBasis x
    have hJ : changeJacobian x x' ρ < 0 :=
      (neg_iff_neg_of_mul_pos (changeJacobian_mul_pos x x' ρ)).2 (by exact_mod_cast hdet)
    refine ⟨?_, fun γ hγ => ?_⟩
    · obtain ⟨γ, f, hf, hD, hT⟩ :=
        hΓ.exists_frame_pos (isFrameDet_freeFrameDet x' hdim) (by omega) hρ
      exact ⟨γ, (isPositiveTraceFrame_iff x' ρ hdim γ).2 ⟨f, hf, hD, hT⟩⟩
    obtain ⟨f, hf, hD, hT⟩ := (isPositiveTraceFrame_iff x' ρ hdim γ).1 hγ
    rw [freeFrameDet_basisChange x x' ρ hdim hf] at hD
    set π : Equiv.Perm (Fin (3 * g - 3)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hπ : (Equiv.Perm.sign π : ℤˣ) = -1 := Equiv.Perm.sign_swap (by simp)
    -- exchanging two members makes the frame positive for the first basis
    have hcol : ∀ δ : Fin (3 * g - 3) → Γ,
        traceTangentDet ρ δ (f ∘ π) = -traceTangentDet ρ δ f := fun δ => by
      rw [traceTangentDet, show (Matrix.of fun i j => traceTangent ρ δ ((f ∘ π) j) i) =
        (Matrix.of fun i j => traceTangent ρ δ (f j) i).submatrix id π from rfl,
        det_permute', hπ]
      simp [traceTangentDet]
    have hrow : traceTangentDet ρ (γ ∘ π) (f ∘ π) = traceTangentDet ρ γ f := by
      rw [hcol, traceTangentDet, show (Matrix.of fun i j => traceTangent ρ (γ ∘ π) (f j) i) =
        (Matrix.of fun i j => traceTangent ρ γ (f j) i).submatrix π id from
        Matrix.ext fun i j => by simp [traceTangent_apply], det_permute, hπ]
      simp [traceTangentDet]
    have hneg : freeFrameDet hdim x ρ f < 0 := neg_of_mul_pos_right hD hJ.le
    have hchange := (isFrameDet_freeFrameDet x hdim).change ρ hirr f (f ∘ π)
      (Matrix.of fun i j => if π j = i then 1 else 0) hf (fun j => hf _)
      fun j => by simp [ite_smul]
    have hP : (Matrix.of fun i j => if π j = i then (1 : ℝ) else 0).det = -1 := by
      rw [show (Matrix.of fun i j => if π j = i then (1 : ℝ) else 0) =
          (1 : Matrix _ _ ℝ).submatrix id π from
        Matrix.ext fun i j => by simp [Matrix.one_apply, eq_comm],
        det_permute', hπ, det_one]
      simp
    have hγ' := (preservesAt_traceCoord_iff o (γ ∘ π) _).1 ((ho.2.2 ρ hρ).2 _
      ((isPositiveTraceFrame_iff x ρ hdim _).2 ⟨f ∘ π, fun j => hf _,
        by rw [hchange, hP]; linarith, by rw [hrow]; exact hT⟩))
    refine (preservesAt_traceCoord_iff (-o) γ _).2 ?_
    rw [locusSign_neg]
    have h1 : (1 : SignType) = SignType.sign (traceTangentDet ρ γ f) := (sign_pos hT).symm
    have h2 : (1 : SignType) = SignType.sign (traceTangentDet ρ (γ ∘ π) (f ∘ π)) := by
      rw [hrow]; exact h1
    rw [hΓ.traceTangentDet_eq_det_mfderiv_mul hρ _ hf, sign_mul] at h1
    rw [hΓ.traceTangentDet_eq_det_mfderiv_mul hρ (γ ∘ π)
      (show ∀ j, (f ∘ π) j ∈ cocycles ρ from fun j => hf _), hcol, sign_mul,
      Left.sign_neg] at h2
    revert h1 h2 hγ'
    generalize locusSign o ⟨RepSpace.mk ρ, hρ⟩ = a
    generalize SignType.sign (HasTangentCharts.traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩).det = b
    generalize SignType.sign
      (HasTangentCharts.traceJacobian (γ ∘ π) ⟨RepSpace.mk ρ, hρ⟩).det = c
    generalize SignType.sign (traceTangentDet ρ
      (chartWords (n := 3 * g - 3) ⟨RepSpace.mk ρ, hρ⟩) f) = d
    revert a b c d
    decide

end Casson
