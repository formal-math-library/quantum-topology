import Canon.Lemmas.ComplementaryLemmas.Hecke.Neat
import Canon.Lemmas.ComplementaryLemmas.Hecke.SmallLevel

/-!
# The level `K(N)` is small if `6` divides `N`

Let `F` be a number field and `K_∞` a compact subgroup of `GL_n(F ⊗ ℝ)`.  Only finitely many
`γ ∈ GL_n(F)` with `b⁻¹γb ∈ K(N)` move a compact subset of `GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞` to one that
meets it: their entries have a common denominator and bounded absolute values.  So such a `γ` with a
fixed point has finite order, and `γ = 1` if `6` divides `N`.
-/

open IsDedekindDomain HeightOneSpectrum NumberField Topology

namespace ComplementaryLemmas.Level

section Integrality

variable {F : Type*} [Field F] [NumberField F]

/-- Finitely many finite adeles have a common denominator in the ring of integers. -/
theorem exists_mul_mem_integralAdeles {ι : Type*} [Finite ι] (x : ι → FiniteAdeleRing (𝓞 F) F) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ i, algebraMap F _ d * x i ∈ integralAdeles F := by
  classical
  have hfin : {p : ι × HeightOneSpectrum (𝓞 F) |
      x p.1 p.2 ∉ p.2.adicCompletionIntegers F}.Finite := by
    refine (Set.finite_iUnion fun i => Set.Finite.image (Prod.mk i) (x i).2).subset ?_
    rintro ⟨i, v⟩ h
    exact Set.mem_iUnion.2 ⟨i, v, h, rfl⟩
  choose d hd hdx using fun p : ι × HeightOneSpectrum (𝓞 F) =>
    adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers p.2 (x p.1 p.2)
  refine ⟨∏ p ∈ hfin.toFinset, d p, Finset.prod_ne_zero_iff.2 fun p _ =>
    nonZeroDivisors.ne_zero (hd p), fun i v => ?_⟩
  have hint (a : 𝓞 F) : algebraMap (𝓞 F) (v.adicCompletion F) a ∈ v.adicCompletionIntegers F :=
    (algebraMap (𝓞 F) (v.adicCompletionIntegers F) a).2
  change algebraMap (𝓞 F) (v.adicCompletion F) _ * x i v ∈ _
  by_cases h : x i v ∈ v.adicCompletionIntegers F
  · exact mul_mem (hint _) h
  · rw [← Finset.mul_prod_erase _ _ ((hfin.mem_toFinset (a := (i, v))).2 h), map_mul,
      mul_right_comm, mul_comm (algebraMap _ _ _)]
    exact mul_mem (hdx (i, v)) (hint _)

/-- An element of `F` that is an integral finite adele is an algebraic integer. -/
theorem isIntegral_of_mem_integralAdeles {x : F} (hx : algebraMap F _ x ∈ integralAdeles F) :
    IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := mem_integers_of_valuation_le_one F x fun v =>
    (v.valuedAdicCompletion_eq_valuation' x).symm.trans_le (hx v)
  exact y.isIntegral_coe

variable {n N : ℕ}

/-- The matrices in `K(N)` have integral entries. -/
theorem apply_mem_integralAdeles {g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hg : g ∈ principalLevel F n N) (i j : Fin n) : g i j ∈ integralAdeles F := by
  obtain ⟨⟨B, hB, hBg⟩, -⟩ := hg
  rw [show g i j = (1 + (N : FiniteAdeleRing (𝓞 F) F) • B) i j from (congrFun₂ hBg i j).symm]
  refine add_mem ?_ (mul_mem (natCast_mem _ _) (hB i j))
  rw [Matrix.one_apply]
  split_ifs
  exacts [one_mem _, zero_mem _]

variable {γ : GL (Fin n) F} {b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}

/-- The determinant of a matrix of `GL_n(F)` with a conjugate in `K(N)` is an algebraic integer. -/
theorem isIntegral_det
    (hγ : b⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F _) γ * b ∈ principalLevel F n N) :
    IsIntegral ℤ γ.det.1 := by
  have h : (Matrix.GeneralLinearGroup.map (algebraMap F _) γ).det =
      (b⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F _) γ * b).det := by
    rw [map_mul, mul_comm, map_mul, map_inv, mul_inv_cancel_left]
  refine isIntegral_of_mem_integralAdeles ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
  refine (congrArg (· ∈ integralAdeles F) (congrArg Units.val h)).mpr ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_apply']
  exact sum_mem fun σ _ =>
    mul_mem (intCast_mem _ _) (prod_mem fun i _ => apply_mem_integralAdeles hγ _ _)

variable (N b) in
/-- The matrices of `GL_n(F)` whose conjugates by `b` lie in `K(N)` have a common denominator. -/
theorem exists_isIntegral_mul_apply : ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ γ : GL (Fin n) F,
    b⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F _) γ * b ∈ principalLevel F n N →
      ∀ i j, IsIntegral ℤ (d * γ i j : F) := by
  obtain ⟨d, hd, h⟩ := exists_mul_mem_integralAdeles fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
    b p.1.1 p.1.2 * b⁻¹ p.2.1 p.2.2
  refine ⟨d, hd, fun γ hγ i j => isIntegral_of_mem_integralAdeles ?_⟩
  set M := b⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F _) γ * b with hM
  have h1 : Matrix.GeneralLinearGroup.map (algebraMap F _) γ = b * M * b⁻¹ := by
    rw [hM]
    group
  have h2 : algebraMap F _ (γ i j) = ∑ k, (∑ l, b i l * M l k) * b⁻¹ k j :=
    (congrArg (fun g => g.1 i j) h1).trans (by simp only [Units.val_mul, Matrix.mul_apply])
  rw [map_mul, h2, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun l _ => ?_
  rw [mul_right_comm, ← mul_assoc]
  exact mul_mem (h ((i, l), (k, j))) (apply_mem_integralAdeles hγ _ _)

end Integrality

variable {F : Type} [Field F] [NumberField F] {n N : ℕ}
  {Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F))}

omit [NumberField F] in
/-- The component of `x ∈ F` at an infinite place has the absolute value of `x`. -/
theorem norm_algebraMap_apply (x : F) (v : InfinitePlace F) :
    ‖algebraMap F (InfiniteAdeleRing F) x v‖ = v x :=
  InfinitePlace.Completion.norm_coe v ((WithAbs.equiv v.1).symm x)

omit [NumberField F] in
/-- An element of `ℝ_{>0}K_∞` is the product of an element of `K_∞` and a scalar whose components
have one absolute value. -/
theorem exists_mul_scalar_eq {h : GL (Fin n) (InfiniteAdeleRing F)}
    (hh : h ∈ glArchimedeanLevel F n Kinf) : ∃ k ∈ Kinf, ∃ c : (InfiniteAdeleRing F)ˣ,
      (∀ v w, ‖c.1 v‖ = ‖c.1 w‖) ∧ k * Matrix.GeneralLinearGroup.scalar (Fin n) c = h := by
  let f (v : InfinitePlace F) : (InfiniteAdeleRing F)ˣ →* ℝ :=
    ((normHom (α := v.Completion)).toMonoidHom.comp (Pi.evalMonoidHom _ v)).comp (Units.coeHom _)
  let Z := (⨅ v, ⨅ w, (f v).eqLocus (f w)).map (Matrix.GeneralLinearGroup.scalar (Fin n))
  have : Z.Normal := ⟨by
    rintro _ ⟨c, hc, rfl⟩ g
    rw [← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
    exact ⟨c, hc, rfl⟩⟩
  have hle : glArchimedeanLevel F n Kinf ≤ Kinf ⊔ Z := by
    refine (Subgroup.closure_le _).2 (Set.union_subset (SetLike.coe_subset_coe.2 le_sup_left) ?_)
    rintro _ ⟨c, hc, rfl⟩
    refine Subgroup.mem_sup_right ⟨c, ?_, rfl⟩
    simp only [Subgroup.coe_iInf, Set.mem_iInter]
    intro v w
    have hcl : IsClosed {x : InfiniteAdeleRing F | ‖x v‖ = ‖x w‖} :=
      isClosed_eq (continuous_apply v).norm (continuous_apply w).norm
    refine hcl.closure_subset_iff.2 ?_ hc
    rintro _ ⟨q, -, rfl⟩
    rw [Set.mem_ofPred_eq, norm_algebraMap_apply, norm_algebraMap_apply, ← v.norm_embedding_eq,
      ← w.norm_embedding_eq, map_ratCast, map_ratCast]
  obtain ⟨k, hk, _, ⟨c, hc, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_right.1 (hle hh)
  simp only [Subgroup.coe_iInf, Set.mem_iInter] at hc
  exact ⟨k, hk, c, hc, e⟩

/-- The entries of the matrices in a compact subset of `GL_n(F ⊗ ℝ)` are bounded, like the
determinants of their inverses. -/
theorem exists_norm_le {M : Set (GL (Fin n) (InfiniteAdeleRing F))} (hM : IsCompact M) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ m ∈ M, ∀ v, (∀ i j, ‖m i j v‖ ≤ B) ∧ ‖m⁻¹.det.1 v‖ ≤ B := by
  have hv (v : InfinitePlace F) : Continuous fun x : InfiniteAdeleRing F => x v :=
    continuous_apply v
  have h1 (v : InfinitePlace F) : Continuous fun m : GL (Fin n) (InfiniteAdeleRing F) =>
      ((fun i j => m i j v, m⁻¹.det.1 v) : (Fin n → Fin n → v.Completion) × v.Completion) :=
    (continuous_pi fun i => continuous_pi fun j =>
      (hv v).comp (Units.continuous_val.matrix_elem i j)).prodMk ((hv v).comp
        (Units.continuous_val.comp (Matrix.GeneralLinearGroup.continuous_det.comp continuous_inv)))
  choose B hB using fun v => hM.exists_bound_of_continuousOn (h1 v).continuousOn
  refine ⟨max 1 (⨆ v, B v), le_max_left _ _, fun m hm v => ?_⟩
  have h2 := norm_prod_le_iff.1
    ((hB v m hm).trans ((le_ciSup (Set.finite_range B).bddAbove v).trans (le_max_right 1 _)))
  exact ⟨fun i j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h2.1), h2.2⟩

/-- Let `γ ∈ GL_n(F)` have an integral inverse determinant. If `γ = mc` with a scalar `c` whose
components have one absolute value, then a bound for `m` gives one for the entries of `γ`. -/
theorem apply_le {γ : GL (Fin n) F} {m : GL (Fin n) (InfiniteAdeleRing F)}
    {c : (InfiniteAdeleRing F)ˣ} (hγ : IsIntegral ℤ γ⁻¹.det.1) (hc : ∀ v w, ‖c.1 v‖ = ‖c.1 w‖)
    (e : m * Matrix.GeneralLinearGroup.scalar (Fin n) c = (glDiagonal F n γ).1) {B : ℝ}
    (hB : 1 ≤ B) (h : ∀ v, (∀ i j, ‖m i j v‖ ≤ B) ∧ ‖m⁻¹.det.1 v‖ ≤ B) (v : InfinitePlace F)
    (i j : Fin n) : v (γ i j) ≤ B * B := by
  have he : algebraMap F _ (γ i j) = m i j * c.1 := by
    refine (congrArg (fun g => g.1 i j) e).symm.trans ?_
    simp [Matrix.scalar_apply]
  have hd : m⁻¹.det.1 = algebraMap F _ γ⁻¹.det.1 * c.1 ^ n := by
    have hm : m⁻¹ = (glDiagonal F n γ⁻¹).1 * Matrix.GeneralLinearGroup.scalar (Fin n) c := by
      rw [map_inv, Prod.fst_inv, ← e, ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_rev,
        mul_inv_cancel_left]
    rw [hm, map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, Units.val_mul,
      Units.val_pow_eq_pow_val]
    exact congrArg (· * c.1 ^ n) (RingHom.map_det (algebraMap F (InfiniteAdeleRing F)) γ⁻¹.1).symm
  rw [← norm_algebraMap_apply, he]
  refine (norm_mul _ _).trans_le (mul_le_mul ((h v).1 i j) ?_ (norm_nonneg _) (by positivity))
  obtain hc1 | hc1 := le_total ‖c.1 v‖ 1
  · exact hc1.trans hB
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace F, 1 ≤ w γ⁻¹.det.1 := by
    by_contra! hw
    exact (hw v).not_ge (InfinitePlace.one_le_of_lt_one (a := ⟨_, hγ⟩) (fun h0 =>
      γ⁻¹.det.ne_zero (congrArg Subtype.val h0)) fun z _ => hw z)
  refine (le_self_pow₀ hc1 (Fin.pos i).ne').trans (le_trans ?_ (h w).2)
  rw [hd, hc v w]
  refine (le_mul_of_one_le_left (by positivity) hw).trans_eq ?_
  rw [← norm_algebraMap_apply, ← norm_pow]
  exact (norm_mul _ _).symm

open scoped Pointwise in
/-- Let `K_∞` be compact and `C ⊆ GL_n(F ⊗ ℝ)` compact. Among the `γ ∈ GL_n(F)` with `b⁻¹γb ∈ K(N)`
only finitely many take a point of the image of `C` in `GL_n(F ⊗ ℝ)/ℝ_{>0}K_∞` to another one. -/
theorem finite_setOf (hK : IsCompact (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F))))
    {C : Set (GL (Fin n) (InfiniteAdeleRing F))} (hC : IsCompact C)
    (b : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    {γ : GL (Fin n) F | b⁻¹ * (glDiagonal F n γ).2 * b ∈ principalLevel F n N ∧ ∃ u ∈ C, ∃ v ∈ C,
      u⁻¹ * (glDiagonal F n γ).1 * v ∈ glArchimedeanLevel F n Kinf}.Finite := by
  obtain ⟨B, hB1, hB⟩ := exists_norm_le ((hC.mul hK).mul hC.inv)
  obtain ⟨d, hd, h⟩ := exists_isIntegral_mul_apply N b
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ v : InfinitePlace F, v d ≤ D :=
    ⟨_, le_ciSup (Set.finite_range fun v : InfinitePlace F => v d).bddAbove⟩
  have hfin := Set.Finite.pi' fun _ : Fin n => Set.Finite.pi' fun _ : Fin n =>
    Embeddings.finite_of_norm_le F ℂ (D * (B * B))
  refine (hfin.preimage (f := fun (γ : GL (Fin n) F) i j => d * γ i j) fun γ _ γ' _ e =>
    Units.ext (Matrix.ext fun i j => mul_left_cancel₀ (by simpa using hd) (congrFun₂ e i j))).subset
      ?_
  rintro γ ⟨hγ, u, hu, v, hv, hH⟩ i j
  refine ⟨h γ hγ i j, fun φ => ?_⟩
  obtain ⟨k, hk, c, hc, e⟩ := exists_mul_scalar_eq hH
  have e' : u * k * v⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin n) c = (glDiagonal F n γ).1 := by
    rw [mul_assoc, ← Matrix.GeneralLinearGroup.scalar_commute, mul_assoc u, ← mul_assoc k, e]
    group
  have hγ' : b⁻¹ * (glDiagonal F n γ⁻¹).2 * b ∈ principalLevel F n N := by
    convert inv_mem hγ using 1
    rw [map_inv, Prod.snd_inv]
    group
  rw [map_mul, norm_mul]
  exact mul_le_mul (hD (.mk φ)) (apply_le (isIntegral_det hγ') hc e' hB1
    (hB _ (Set.mul_mem_mul (Set.mul_mem_mul hu hk) (Set.inv_mem_inv.2 hv))) (.mk φ) i j)
    (norm_nonneg _) ((apply_nonneg _ _).trans (hD (.mk φ)))

end ComplementaryLemmas.Level

namespace ComplementaryLemmas.LocallySymmetricSpace

variable {F : Type} [Field F] [NumberField F] {n N : ℕ}
  {Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F))}

/-- The level `K(N)` is small if `6` divides `N` and `K_∞` is compact. -/
theorem isSmallLevel_principalLevel (hN : 6 ∣ N)
    (hK : IsCompact (Kinf : Set (GL (Fin n) (InfiniteAdeleRing F)))) :
    IsSmallLevel Kinf (Level.principalLevel F n N) := by
  have : T2Space (Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → ∀ v : InfinitePlace F, v.Completion))
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → InfiniteAdeleRing F))
  intro a b
  obtain ⟨C, hC, ha⟩ := exists_compact_mem_nhds a
  have hS := Level.finite_setOf (N := N) hK hC b
  set S := {γ : GL (Fin n) F | _}
  have hmem (γ : GL (Fin n) F) (h : b⁻¹ * (glDiagonal F n γ).2 * b ∈ Level.principalLevel F n N)
      (h' : a⁻¹ * (glDiagonal F n γ).1 * a ∈ (glArchimedeanLevel F n Kinf).topologicalClosure) :
      γ ∈ S := by
    have hcont : Continuous fun y => (glDiagonal F n γ).1⁻¹ * a * y := continuous_const_mul _
    obtain ⟨y, hy, hyH⟩ := mem_closure_iff_nhds.1 h' _
      (hcont.continuousAt.preimage_mem_nhds (by convert ha using 2; group))
    refine ⟨h, a, mem_of_mem_nhds ha, _, hy, ?_⟩
    convert show y ∈ glArchimedeanLevel F n Kinf from hyH using 1
    group
  have hone (γ : GL (Fin n) F) (h : b⁻¹ * (glDiagonal F n γ).2 * b ∈ Level.principalLevel F n N)
      (h' : a⁻¹ * (glDiagonal F n γ).1 * a ∈ (glArchimedeanLevel F n Kinf).topologicalClosure) :
      γ = 1 := by
    refine Level.eq_one_of_isOfFinOrder hN h (finite_powers.1 (hS.subset ?_))
    rintro _ ⟨k, rfl⟩
    refine hmem _ ?_ ?_
    · convert pow_mem h k using 1
      simpa using (conj_pow (i := k) (a := b⁻¹) (b := (glDiagonal F n γ).2)).symm
    · convert pow_mem h' k using 1
      simpa using (conj_pow (i := k) (a := a⁻¹) (b := (glDiagonal F n γ).1)).symm
  have h : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 a, ∀ γ ∈ S,
      p.1⁻¹ * (glDiagonal F n γ).1 * p.2 ∈ glArchimedeanLevel F n Kinf → γ = 1 := by
    refine hS.eventually_all.2 fun γ hγ => ?_
    by_cases h : a⁻¹ * (glDiagonal F n γ).1 * a ∈
      (glArchimedeanLevel F n Kinf).topologicalClosure
    · exact .of_forall fun _ _ => hone γ hγ.1 h
    · have hcont : Continuous fun p : GL (Fin n) (InfiniteAdeleRing F) ×
          GL (Fin n) (InfiniteAdeleRing F) => p.1⁻¹ * (glDiagonal F n γ).1 * p.2 := by fun_prop
      rw [← nhds_prod_eq]
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((Subgroup.isClosed_topologicalClosure _).isOpen_compl.mem_nhds h)] with p hp hp'
        using (hp (Subgroup.le_topologicalClosure _ hp')).elim
  obtain ⟨U, hU, hUU⟩ := Filter.mem_prod_same_iff.1 h
  exact ⟨U ∩ C, Filter.inter_mem hU ha, fun γ hγ u hu v hv hH =>
    hUU (Set.mk_mem_prod hu.1 hv.1) γ ⟨hγ, u, hu.2, v, hv.2, hH⟩ hH⟩

end ComplementaryLemmas.LocallySymmetricSpace
