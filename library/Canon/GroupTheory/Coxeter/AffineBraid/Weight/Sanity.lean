import Canon.GroupTheory.Coxeter.AffineBraid.Sanity
import Canon.GroupTheory.Coxeter.AffineBraid.Weight

namespace RootPairing

section Weight

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {B : Type*} {C : CoxeterMatrix B}

/-- The translation `p_λ` by a weight `λ` lies in Lusztig's `Ŵ`. -/
theorem constVAdd_mem_weightExtendedAffineWeylGroup {x : M} (hx : x ∈ P.weightLattice) :
    AffineEquiv.constVAdd R M x ∈ P.weightExtendedAffineWeylGroup :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨x, hx, rfl⟩)

/-- The affine Weyl group `W_a` lies in Lusztig's `Ŵ`. -/
theorem affineWeylGroup_le_weightExtendedAffineWeylGroup :
    P.affineWeylGroup ≤ P.weightExtendedAffineWeylGroup :=
  le_sup_left

/-- Lusztig's `Ŵ` reaches beyond `W_a`: there is a pairing of type `A₁` over `ℚ` (roots `±1`,
coroots `±2`, so the weight lattice is `½ℤ` and the root lattice `ℤ`) whose `Ŵ` contains the
translation `p_{1/2}` by a weight outside the root lattice. -/
theorem exists_A1_constVAdd_half_mem_weightExtendedAffineWeylGroup :
    ∃ P : RootPairing (Fin 2) ℚ ℚ ℚ, P.root 0 = 1 ∧ P.root 1 = -1 ∧
      AffineEquiv.constVAdd ℚ ℚ (1 / 2 : ℚ) ∈ P.weightExtendedAffineWeylGroup := by
  have : (LinearMap.mul ℚ ℚ).IsPerfPair :=
    { bijective_left := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
        fun f ↦ ⟨f 1, by ext; simp⟩⟩
      bijective_right := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
        fun f ↦ ⟨f 1, by ext; simp⟩⟩ }
  let r : Fin 2 ↪ ℚ :=
    ⟨![1, -1], fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩
  let c : Fin 2 ↪ ℚ :=
    ⟨![2, -2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩
  have hr : ∀ i, r i = ![1, -1] i := fun _ ↦ rfl
  have hc : ∀ i, c i = ![2, -2] i := fun _ ↦ rfl
  let Q : RootPairing (Fin 2) ℚ ℚ ℚ :=
    { toLinearMap := LinearMap.mul ℚ ℚ
      root := r
      coroot := c
      root_coroot_two := fun i ↦ by fin_cases i <;> norm_num [hr, hc]
      reflectionPerm := fun _ ↦ Equiv.swap 0 1
      reflectionPerm_root := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def, hr, hc]
      reflectionPerm_coroot := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def, hr, hc] }
  refine ⟨Q, hr 0, hr 1, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨1 / 2, ?_, rfl⟩)⟩
  show (1 / 2 : ℚ) ∈ Q.weightLattice
  simp only [weightLattice, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem,
    Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨?_, fun i ↦ ?_⟩
  · have h : (1 / 2 : ℚ) = (1 / 2 : ℚ) • Q.root 0 := by simp [Q, hr]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · fin_cases i
    · exact ⟨1, by norm_num [Q, coroot', hc]⟩
    · exact ⟨-1, by norm_num [Q, coroot', hc]⟩

/-- Non-instance (near miss): in a pairing of type `A₁` over `ℚ` (roots `±1`, coroots `±2`,
weight lattice `½ℤ`) the translation `p_{1/4}`, by a vector outside the weight lattice, does not
lie in Lusztig's `Ŵ`. -/
theorem exists_A1_constVAdd_quarter_not_mem_weightExtendedAffineWeylGroup :
    ∃ P : RootPairing (Fin 2) ℚ ℚ ℚ, P.root 0 = 1 ∧ P.root 1 = -1 ∧
      AffineEquiv.constVAdd ℚ ℚ (1 / 4 : ℚ) ∉ P.weightExtendedAffineWeylGroup := by
  have : (LinearMap.mul ℚ ℚ).IsPerfPair :=
    { bijective_left := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
        fun f ↦ ⟨f 1, by ext; simp⟩⟩
      bijective_right := ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1,
        fun f ↦ ⟨f 1, by ext; simp⟩⟩ }
  let r : Fin 2 ↪ ℚ :=
    ⟨![1, -1], fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩
  let c : Fin 2 ↪ ℚ :=
    ⟨![2, -2], fun i j h ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩
  have hr : ∀ i, r i = ![1, -1] i := fun _ ↦ rfl
  have hc : ∀ i, c i = ![2, -2] i := fun _ ↦ rfl
  let Q : RootPairing (Fin 2) ℚ ℚ ℚ :=
    { toLinearMap := LinearMap.mul ℚ ℚ
      root := r
      coroot := c
      root_coroot_two := fun i ↦ by fin_cases i <;> norm_num [hr, hc]
      reflectionPerm := fun _ ↦ Equiv.swap 0 1
      reflectionPerm_root := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def, hr, hc]
      reflectionPerm_coroot := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def, hr, hc] }
  refine ⟨Q, hr 0, hr 1, ?_⟩
  have hrefl : ∀ i x, Q.reflection i x = -x := by
    intro i x
    rw [reflection_apply]
    fin_cases i
    · simp [Q, hr, hc]; ring
    · simp [Q, hr, hc]; ring
  refine Q.constVAdd_not_mem_extendedAffineWeylGroup _ (AddSubgroup.zmultiples (1 / 2 : ℚ))
    (fun i ↦ ?_) (fun i x hx ↦ ?_) (fun x hx ↦ ?_) ?_
  · fin_cases i
    · exact ⟨2, by norm_num [Q, hr]⟩
    · exact ⟨-2, by norm_num [Q, hr]⟩
  · rw [hrefl]
    exact neg_mem hx
  · simp only [Submodule.mem_toAddSubgroup, weightLattice, Submodule.mem_inf, Submodule.mem_iInf,
      Submodule.restrictScalars_mem, Submodule.mem_comap, LinearMap.mem_range] at hx
    obtain ⟨n, hn⟩ := hx.2 0
    refine ⟨n, ?_⟩
    have h2 : (n : ℚ) = 2 * x := by simpa [Q, coroot', hc] using hn
    show (n : ℤ) • (1 / 2 : ℚ) = x
    rw [zsmul_eq_mul, h2]
    ring
  · rintro ⟨n, hn⟩
    have h1 : (n : ℚ) * 2 = 1 := by
      change (n : ℤ) • (1 / 2 : ℚ) = 1 / 4 at hn
      rw [zsmul_eq_mul] at hn
      linarith
    have h2 : n * 2 = 1 := by exact_mod_cast h1
    omega

/-- Dictionary for the side: Lusztig's right action `(λ)w := w⁻¹ λ` of `Ŵ` satisfies
`(λ)(ww') = ((λ)w)w'`, so `w ↦ w⁻¹` identifies his right-acting `Ŵ` with this group acting on
the left by evaluation. -/
theorem weightExtendedAffineWeylGroup_inv_mul_apply (w w' : P.weightExtendedAffineWeylGroup)
    (x : M) :
    (((w * w')⁻¹ : P.weightExtendedAffineWeylGroup) : M ≃ᵃ[R] M) x =
      ((w'⁻¹ : P.weightExtendedAffineWeylGroup) : M ≃ᵃ[R] M)
        (((w⁻¹ : P.weightExtendedAffineWeylGroup) : M ≃ᵃ[R] M) x) := by
  rw [mul_inv_rev, Subgroup.coe_mul, AffineEquiv.mul_def, AffineEquiv.trans_apply]

/-- Characterisation of `Ω` by Lusztig's length: an element `y w` of `Ŵ` (`y ∈ Ω`, `w ∈ W_a`)
has length `0` if and only if it normalises the set `S_a` of simple reflections. -/
theorem weightExtendedLength_eq_zero_iff (b : P.flip.Base) (γ : ι)
    (cs : CoxeterSystem C P.affineWeylGroup) (hcs : P.flip.IsAlcoveCoxeterSystem b γ cs)
    (x : P.weightExtendedAffineWeylGroup)
    (hx : ∃ y ∈ P.simpleReflectionNormalizer P.weightLattice.toAddSubgroup cs,
      ∃ w : P.affineWeylGroup, (x : M ≃ᵃ[R] M) = y * w) :
    P.weightExtendedLength b γ cs hcs x = 0 ↔ (x : M ≃ᵃ[R] M) ∈
      Subgroup.normalizer (Set.range fun s ↦ ((cs.simple s : P.affineWeylGroup) : M ≃ᵃ[R] M)) :=
  P.extendedLength_eq_zero_iff _ cs x hx

/-- Uses the tie: for every admissible tie `hcs`, each reflection `s_{α,0}` in a simple
root `α` of the base is a simple reflection of `cs`, so its length is at most `1`. (Not proved here: for a Coxeter system on `W_a` whose simple reflections are other affine reflections, such
as those in the walls `⟨x, α^∨⟩ = 1` and `⟨x, α^∨⟩ = 2` in type `A₁`, the length of `s_{α,0}` is
`3`.) -/
theorem weightExtendedLength_affineReflection_le_one (b : P.flip.Base) (γ : ι)
    (cs : CoxeterSystem C P.affineWeylGroup) (hcs : _) {i : ι} (hi : i ∈ b.support) :
    P.weightExtendedLength b γ cs hcs
      ⟨P.affineReflection i 0, Subgroup.mem_sup_left (Subgroup.subset_closure ⟨(i, 0), rfl⟩)⟩ ≤
        1 := by
  have hmem : P.flip.flip.affineReflection i 0 ∈ P.flip.affineSimpleReflections b γ :=
    Or.inl ⟨i, hi, rfl⟩
  rw [← hcs.2] at hmem
  obtain ⟨s, hs⟩ := hmem
  have hle : cs.length (cs.simple s) ∈ {n | ∃ y ∈ P.simpleReflectionNormalizer
      P.weightLattice.toAddSubgroup cs, ∃ w : P.affineWeylGroup,
      P.affineReflection i 0 = y * (w : M ≃ᵃ[R] M) ∧ cs.length w = n} :=
    ⟨1, one_mem _, cs.simple s, by rw [one_mul]; exact hs.symm, rfl⟩
  exact (Nat.sInf_le hle).trans (cs.length_simple s).le

/-- For a crystallographic pairing every root is a weight. -/
theorem root_mem_weightLattice [P.IsCrystallographic] (i : ι) : P.root i ∈ P.weightLattice := by
  simp only [weightLattice, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem,
    Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨Submodule.subset_span ⟨i, rfl⟩, fun j ↦ ?_⟩
  obtain ⟨n, hn⟩ := P.exists_value (S := ℤ) i j
  exact ⟨n, by simpa using hn⟩

/-- For a crystallographic pairing a reflection maps a vector to a weight exactly when the vector
is a weight. -/
theorem reflection_mem_weightLattice_iff [P.IsCrystallographic] (i : ι) (x : M) :
    P.reflection i x ∈ P.weightLattice ↔ x ∈ P.weightLattice := by
  have key : ∀ y, y ∈ P.weightLattice → P.reflection i y ∈ P.weightLattice := by
    intro y hy
    have hy' := hy
    simp only [weightLattice, Submodule.mem_inf, Submodule.mem_iInf, Submodule.restrictScalars_mem,
      Submodule.mem_comap, LinearMap.mem_range] at hy'
    obtain ⟨n, hn⟩ := hy'.2 i
    rw [reflection_apply]
    have h : (P.coroot' i y) • P.root i = n • P.root i := by
      have h' : P.coroot' i y = (n : R) := by simpa using hn.symm
      rw [h', Int.cast_smul_eq_zsmul]
    rw [h]
    exact P.weightLattice.sub_mem hy (P.weightLattice.smul_mem n (P.root_mem_weightLattice i))
  refine ⟨fun h ↦ ?_, key x⟩
  have := key _ h
  rwa [reflection_same] at this

omit [CharZero R] in
/-- The elements of the finite Weyl group `W` fix `0`. -/
theorem map_zero_of_mem_affineWeylGroupLevel_zero {w : M ≃ᵃ[R] M}
    (hw : w ∈ P.affineWeylGroupLevel 0) : w 0 = 0 := by
  induction hw using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨⟨i, m⟩, rfl⟩ := hf
    simp
  | one => rfl
  | mul f g _ _ hf hg => rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, hg, hf]
  | inv f _ hf => rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hf]

/-- For a crystallographic pairing the elements of `W` map weights, and only weights, to
weights. -/
theorem mem_weightLattice_iff_of_mem_affineWeylGroupLevel_zero [P.IsCrystallographic]
    {w : M ≃ᵃ[R] M} (hw : w ∈ P.affineWeylGroupLevel 0) (x : M) :
    w x ∈ P.weightLattice ↔ x ∈ P.weightLattice := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem f hf =>
    obtain ⟨⟨i, m⟩, rfl⟩ := hf
    simp only [affineReflection_apply, mul_zero, zero_smul, zero_add]
    exact P.reflection_mem_weightLattice_iff i x
  | one => rfl
  | mul f g _ _ hf hg => rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, hf, hg]
  | inv f _ hf => rw [← hf (f⁻¹ x), AffineEquiv.inv_def, AffineEquiv.apply_symm_apply]

omit [CharZero R] in
/-- An element of `W` commutes past a translation: `w p_b = p_{w b} w`. -/
theorem mul_constVAdd_of_mem_affineWeylGroupLevel_zero {w : M ≃ᵃ[R] M}
    (hw : w ∈ P.affineWeylGroupLevel 0) (b : M) :
    w * AffineEquiv.constVAdd R M b = AffineEquiv.constVAdd R M (w b) * w := by
  have h0 := P.map_zero_of_mem_affineWeylGroupLevel_zero hw
  ext x
  rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.mul_def, AffineEquiv.trans_apply,
    AffineEquiv.constVAdd_apply, AffineEquiv.constVAdd_apply, AffineEquiv.map_vadd]
  have hb := w.map_vadd 0 b
  rw [vadd_eq_add, add_zero, h0, vadd_eq_add, add_zero] at hb
  rw [hb]

omit [CharZero R] in
/-- `p_λ w = p_λ' w'` with `w, w' ∈ W` forces `λ = λ'` and `w = w'`. -/
theorem constVAdd_mul_eq_constVAdd_mul_iff {l l' : M} {w w' : M ≃ᵃ[R] M}
    (hw : w ∈ P.affineWeylGroupLevel 0) (hw' : w' ∈ P.affineWeylGroupLevel 0) :
    AffineEquiv.constVAdd R M l * w = AffineEquiv.constVAdd R M l' * w' ↔ l = l' ∧ w = w' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have h0 := congrArg (fun f : M ≃ᵃ[R] M ↦ f 0) h
  simp only [AffineEquiv.mul_def, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
    P.map_zero_of_mem_affineWeylGroupLevel_zero hw, P.map_zero_of_mem_affineWeylGroupLevel_zero hw',
    vadd_eq_add, add_zero] at h0
  subst h0
  exact ⟨rfl, mul_left_cancel h⟩

/-- Lusztig's `Ŵ` is `W ⋉ P`: for a crystallographic pairing, the elements of `Ŵ`
are exactly the `p_λ w` with `λ` a weight and `w` in the finite Weyl group `W`. -/
theorem mem_weightExtendedAffineWeylGroup_iff [P.IsCrystallographic] {f : M ≃ᵃ[R] M} :
    f ∈ P.weightExtendedAffineWeylGroup ↔ ∃ l ∈ P.weightLattice, ∃ w ∈ P.affineWeylGroupLevel 0,
      f = AffineEquiv.constVAdd R M l * w := by
  constructor
  · intro hf
    let H : Subgroup (M ≃ᵃ[R] M) :=
      { carrier := {f | ∃ l ∈ P.weightLattice, ∃ w ∈ P.affineWeylGroupLevel 0,
          f = AffineEquiv.constVAdd R M l * w}
        one_mem' := ⟨0, zero_mem _, 1, one_mem _, by rw [AffineEquiv.constVAdd_zero, mul_one]; rfl⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, u, hu, rfl⟩ ⟨b, hb, v, hv, rfl⟩
          refine ⟨a + u b, add_mem ha
            ((P.mem_weightLattice_iff_of_mem_affineWeylGroupLevel_zero hu b).mpr hb),
            u * v, mul_mem hu hv, ?_⟩
          rw [AffineEquiv.constVAdd_add, ← AffineEquiv.mul_def, mul_assoc, ← mul_assoc u,
            P.mul_constVAdd_of_mem_affineWeylGroupLevel_zero hu b, mul_assoc, mul_assoc]
        inv_mem' := by
          rintro _ ⟨a, ha, u, hu, rfl⟩
          refine ⟨u⁻¹ (-a), (P.mem_weightLattice_iff_of_mem_affineWeylGroupLevel_zero
            (inv_mem hu) (-a)).mpr (neg_mem ha), u⁻¹, inv_mem hu, ?_⟩
          rw [mul_inv_rev, AffineEquiv.inv_def (AffineEquiv.constVAdd R M a),
            AffineEquiv.constVAdd_symm,
            P.mul_constVAdd_of_mem_affineWeylGroupLevel_zero (inv_mem hu)] }
    have hle : P.weightExtendedAffineWeylGroup ≤ H := by
      refine sup_le ?_ ?_
      · rw [affineWeylGroup, Subgroup.closure_le]
        rintro _ ⟨⟨i, m⟩, rfl⟩
        refine ⟨m • P.root i, P.weightLattice.smul_mem m (P.root_mem_weightLattice i),
          P.affineReflection i (0 * 0), Subgroup.subset_closure ⟨(i, 0), rfl⟩, ?_⟩
        ext x
        simp [AffineEquiv.mul_def]
      · rw [Subgroup.closure_le]
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l, hl, 1, one_mem _, (mul_one _).symm⟩
    exact hle hf
  · rintro ⟨l, hl, w, hw, rfl⟩
    exact mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨l, hl, rfl⟩))
      (P.affineWeylGroupLevel_zero_le _ hw)

/-- Lusztig's `Ŵ` is the semidirect product `W ⋉ P`: for a crystallographic pairing, every element
of `Ŵ` is `p_λ w` for exactly one weight `λ` and one `w` in the finite Weyl group `W`. -/
theorem existsUnique_constVAdd_mul_of_mem_weightExtendedAffineWeylGroup [P.IsCrystallographic]
    {f : M ≃ᵃ[R] M} (hf : f ∈ P.weightExtendedAffineWeylGroup) :
    ∃! p : M × (M ≃ᵃ[R] M), p.1 ∈ P.weightLattice ∧ p.2 ∈ P.affineWeylGroupLevel 0 ∧
      f = AffineEquiv.constVAdd R M p.1 * p.2 := by
  obtain ⟨l, hl, w, hw, rfl⟩ := P.mem_weightExtendedAffineWeylGroup_iff.mp hf
  refine ⟨(l, w), ⟨hl, hw, rfl⟩, ?_⟩
  rintro ⟨l', w'⟩ ⟨-, hw', h⟩
  have h' := (P.constVAdd_mul_eq_constVAdd_mul_iff hw' hw).mp h.symm
  exact Prod.ext h'.1 h'.2

end Weight

end RootPairing
