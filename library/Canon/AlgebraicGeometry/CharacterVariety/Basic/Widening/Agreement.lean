import Canon.AlgebraicGeometry.CharacterVariety.Basic


universe u

namespace Matrix.GeneralLinearGroup.points

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

theorem exists_map (G : Subgroup (GL n k)) {A B : Type*} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (f : A →ₐ[k] B) :
    ∃ F : points G A →* points G B,
      ∀ M, ((F M : GL n B) : Matrix n n B) = ((M : GL n A) : Matrix n n A).map f := by
  refine ⟨MonoidHom.codRestrict ((Units.map (f.toRingHom.mapMatrix :
    Matrix n n A →+* Matrix n n B).toMonoidHom).comp (points G A).subtype) _ ?_, fun M => rfl⟩
  intro M q hq
  have h := congrArg f ((M : points G A).2 q hq)
  rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
  exact h

theorem _root_.Matrix.GeneralLinearGroup.repRelations.exists_det_pow_mul_sub_rename
    (P : MvPolynomial (Option (n × n)) k) :
    ∃ (N : ℕ) (Q : MvPolynomial (n × n) k),
      X none * (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det - 1 ∣
        (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det ^ N * P -
          rename some Q ∧
      ∀ v : Option (n × n) → k, v none * (Matrix.of fun i j => v (some (i, j))).det = 1 →
        eval (v ∘ some) Q = (Matrix.of fun i j => v (some (i, j))).det ^ N * eval v P := by
  set D : MvPolynomial (Option (n × n)) k :=
    (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det with hDdef
  set D₀ : MvPolynomial (n × n) k :=
    (Matrix.of fun i j => (X (i, j) : MvPolynomial (n × n) k)).det with hD₀def
  have hD : rename some D₀ = D := by
    rw [hD₀def, hDdef, AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, rename_X]
  have hevD : ∀ v : Option (n × n) → k,
      eval (v ∘ some) D₀ = (Matrix.of fun i j => v (some (i, j))).det := by
    intro v
    rw [hD₀def, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X,
      Function.comp_apply]
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, C a, ?_, fun v _ => ?_⟩
    · rw [pow_zero, one_mul, rename_C, sub_self]
      exact dvd_zero _
    · rw [eval_C, eval_C, pow_zero, one_mul]
  | add p q hp hq =>
    obtain ⟨N₁, Q₁, h₁, e₁⟩ := hp
    obtain ⟨N₂, Q₂, h₂, e₂⟩ := hq
    refine ⟨N₁ + N₂, D₀ ^ N₂ * Q₁ + D₀ ^ N₁ * Q₂, ?_, fun v hv => ?_⟩
    · have : D ^ (N₁ + N₂) * (p + q) - rename some (D₀ ^ N₂ * Q₁ + D₀ ^ N₁ * Q₂) =
          D ^ N₂ * (D ^ N₁ * p - rename some Q₁) + D ^ N₁ * (D ^ N₂ * q - rename some Q₂) := by
        simp only [map_add, map_mul, map_pow, hD]
        ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
    · simp only [map_add, map_mul, map_pow, hevD, e₁ v hv, e₂ v hv]
      ring
  | mul_X p s hp =>
    obtain ⟨N, Q, h, e⟩ := hp
    cases s with
    | none =>
      refine ⟨N + 1, Q, ?_, fun v hv => ?_⟩
      · have : D ^ (N + 1) * (p * X none) - rename some Q =
            (D ^ N * p - rename some Q) + D ^ N * p * (X none * D - 1) := by ring
        rw [this]
        exact dvd_add h (dvd_mul_left _ _)
      · rw [e v hv, map_mul, eval_X, pow_succ]
        linear_combination -((Matrix.of fun i j => v (some (i, j))).det ^ N * eval v p) * hv
    | some ij =>
      refine ⟨N, Q * X ij, ?_, fun v hv => ?_⟩
      · have : D ^ N * (p * X (some ij)) - rename some (Q * X ij) =
            (D ^ N * p - rename some Q) * X (some ij) := by
          rw [map_mul, rename_X]
          ring
        rw [this]
        exact dvd_mul_of_dvd_left h _
      · rw [map_mul, eval_X, e v hv, map_mul, eval_X, Function.comp_apply, mul_assoc]

theorem _root_.Matrix.GeneralLinearGroup.repRelations.vanishingIdeal_eq_span
    (G : Subgroup (GL n k)) :
    vanishingIdeal k {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
        o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} =
      Ideal.span (rename some '' (vanishingIdeal k
          {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} : Set _) ∪
        {X none * (Matrix.of fun i j =>
          (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det - 1}) := by
  set D : MvPolynomial (Option (n × n)) k :=
    (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det with hDdef
  have hev : ∀ g : GL n k, eval (fun o : Option (n × n) =>
      o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2) D =
        (g : Matrix n n k).det := by
    intro g
    rw [hDdef, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eval_X,
      Option.elim_some]
  have hdet : ∀ g : GL n k, ((g : Matrix n n k).det)⁻¹ * (g : Matrix n n k).det = 1 :=
    fun g => inv_mul_cancel₀ (Matrix.isUnits_det_units g).ne_zero
  apply le_antisymm
  · intro P hP
    obtain ⟨N, Q, hdvd, hQev⟩ := repRelations.exists_det_pow_mul_sub_rename P
    have hQ : Q ∈ vanishingIdeal k
        {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨g, hg, rfl⟩
      have h := hQev (fun o => o.elim ((g : Matrix n n k).det)⁻¹ fun ij =>
        (g : Matrix n n k) ij.1 ij.2) (hdet g)
      have hP' : eval (fun o : Option (n × n) => o.elim ((g : Matrix n n k).det)⁻¹ fun ij =>
          (g : Matrix n n k) ij.1 ij.2) P = 0 := (mem_vanishingIdeal_iff.1 hP) _ ⟨g, hg, rfl⟩
      rw [hP', mul_zero] at h
      exact h
    set I := Ideal.span (rename some '' (vanishingIdeal k
          {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2} : Set _) ∪
        {X none * D - 1})
    have hu : X none * D - 1 ∈ I := Ideal.subset_span (Or.inr rfl)
    have hR : rename some Q ∈ I := Ideal.subset_span (Or.inl ⟨Q, hQ, rfl⟩)
    have h1 : Ideal.Quotient.mk I (D ^ N * P) = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [Ideal.Quotient.eq_zero_iff_mem, ← sub_add_cancel (D ^ N * P) (rename some Q), hc]
      exact I.add_mem (I.mul_mem_right _ hu) hR
    have hunit : IsUnit (Ideal.Quotient.mk I D) := by
      refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (X none)) ?_
      rw [mul_comm, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hu
    rw [map_mul, map_pow] at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (hunit.pow N).mul_right_eq_zero.1 h1
  · rw [Ideal.span_le]
    rintro _ (⟨q, hq, rfl⟩ | h)
    · rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
      rintro _ ⟨g, hg, rfl⟩
      rw [aeval_rename]
      exact (mem_vanishingIdeal_iff.1 hq) _ ⟨g, hg, rfl⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
      rintro _ ⟨g, hg, rfl⟩
      change eval _ _ = 0
      rw [map_sub, map_mul, eval_X, map_one, hev g]
      exact sub_eq_zero.2 (hdet g)

theorem exists_equiv_algHom (G : Subgroup (GL n k)) (A : Type*) [CommRing A] [Algebra k A] :
    ∃ e : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] A) ≃
        points G A,
      (∀ f i j, ((e f : GL n A) : Matrix n n A) i j = f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      ∀ f g h, (∀ i j, h (Ideal.Quotient.mk _ (X (some (i, j)))) =
          ∑ l, f (Ideal.Quotient.mk _ (X (some (i, l)))) *
            g (Ideal.Quotient.mk _ (X (some (l, j))))) →
        e h = e f * e g := by
  set I := vanishingIdeal k {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
    o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}
  set D : MvPolynomial (Option (n × n)) k :=
    (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)).det with hDdef
  have hI := repRelations.vanishingIdeal_eq_span G
  have hu : X none * D - 1 ∈ I := by
    change _ ∈ vanishingIdeal k _
    rw [hI]
    exact Ideal.subset_span (Or.inr rfl)
  have hq : ∀ q ∈ vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2},
      rename some q ∈ I := by
    intro q hq
    change _ ∈ vanishingIdeal k _
    rw [hI]
    exact Ideal.subset_span (Or.inl ⟨q, hq, rfl⟩)
  have hf : ∀ (f : MvPolynomial (Option (n × n)) k ⧸ I →ₐ[k] A) (P : MvPolynomial _ k),
      f (Ideal.Quotient.mk I P) = aeval (fun s => f (Ideal.Quotient.mk I (X s))) P := by
    intro f P
    change (f.comp (Ideal.Quotient.mkₐ k I)) P = _
    rw [aeval_unique (f.comp (Ideal.Quotient.mkₐ k I))]
    rfl
  have hfD : ∀ (f : MvPolynomial (Option (n × n)) k ⧸ I →ₐ[k] A),
      f (Ideal.Quotient.mk I D) =
        (Matrix.of fun i j => f (Ideal.Quotient.mk I (X (some (i, j))))).det := by
    intro f
    rw [hf, hDdef, AlgHom.map_det]
    congr 1
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
  have hinv : ∀ (f : MvPolynomial (Option (n × n)) k ⧸ I →ₐ[k] A),
      f (Ideal.Quotient.mk I (X none)) *
        (Matrix.of fun i j => f (Ideal.Quotient.mk I (X (some (i, j))))).det = 1 := by
    intro f
    have h := congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hu)
    simp only [map_sub, map_mul, map_one, map_zero, sub_eq_zero] at h
    rw [hfD] at h
    exact h
  let toFun : (MvPolynomial (Option (n × n)) k ⧸ I →ₐ[k] A) → points G A := fun f =>
    ⟨Matrix.nonsingInvUnit (Matrix.of fun i j => f (Ideal.Quotient.mk I (X (some (i, j)))))
      (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (hinv f))), fun q hq' => by
        have h := congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (hq q hq'))
        rw [map_zero, hf, aeval_rename] at h
        exact h⟩
  let invFun : points G A → (MvPolynomial (Option (n × n)) k ⧸ I →ₐ[k] A) := fun M =>
    Ideal.Quotient.liftₐ I (aeval fun o => o.elim
      ((((Matrix.GeneralLinearGroup.det (M : GL n A))⁻¹ : Aˣ) : A))
      fun ij => ((M : GL n A) : Matrix n n A) ij.1 ij.2) (by
      intro a ha
      change a ∈ vanishingIdeal k _ at ha
      rw [hI] at ha
      refine (Ideal.span_le (I := RingHom.ker (aeval fun o : Option (n × n) => o.elim
        ((((Matrix.GeneralLinearGroup.det (M : GL n A))⁻¹ : Aˣ) : A))
        fun ij => ((M : GL n A) : Matrix n n A) ij.1 ij.2))).2 ?_ ha
      rintro _ (⟨q, hq', rfl⟩ | h)
      · rw [SetLike.mem_coe, RingHom.mem_ker, aeval_rename]
        exact (M : points G A).2 q hq'
      · rw [Set.mem_singleton_iff] at h
        subst h
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X,
          AlgHom.map_det, sub_eq_zero]
        have : (aeval fun o : Option (n × n) => o.elim
            ((((Matrix.GeneralLinearGroup.det (M : GL n A))⁻¹ : Aˣ) : A))
            fun ij => ((M : GL n A) : Matrix n n A) ij.1 ij.2).mapMatrix
              (Matrix.of fun i j => (X (some (i, j)) : MvPolynomial (Option (n × n)) k)) =
            ((M : GL n A) : Matrix n n A) := by
          ext i j
          simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X,
            Option.elim_some]
        rw [this]
        exact Units.inv_mul (Matrix.GeneralLinearGroup.det (M : GL n A)))
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ },
    fun f i j => rfl, fun f g h hh => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
  rotate_left 2
  · rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    exact hh i j
  · intro f
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun s => ?_)
    cases s with
    | none =>
      change (aeval _) (X none) = _
      rw [aeval_X, Option.elim_none]
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [mul_comm]
      exact hinv f
    | some ij =>
      change (aeval _) (X (some ij)) = _
      rw [aeval_X, Option.elim_some]
      rfl
  · intro M
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    change (aeval _) (X (some (i, j))) = _
    rw [aeval_X, Option.elim_some]

theorem exists_equiv_algHom_natural (G : Subgroup (GL n k)) {A B : Type*} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ∃ (eA : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] A) ≃
        points G A)
      (eB : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] B) ≃
        points G B)
      (F : points G A →* points G B),
      (∀ f i j, ((eA f : GL n A) : Matrix n n A) i j =
        f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      (∀ f i j, ((eB f : GL n B) : Matrix n n B) i j =
        f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      (∀ M, ((F M : GL n B) : Matrix n n B) = ((M : GL n A) : Matrix n n A).map φ) ∧
      ∀ f, F (eA f) = eB (φ.comp f) := by
  obtain ⟨eA, hA, -⟩ := exists_equiv_algHom G A
  obtain ⟨eB, hB, -⟩ := exists_equiv_algHom G B
  obtain ⟨F, hF⟩ := exists_map G φ
  refine ⟨eA, eB, F, hA, hB, hF, fun f => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
  rw [hF, Matrix.map_apply, hA, hB]
  rfl

open scoped TensorProduct in
theorem exists_comul_equiv_algHom_mul (G : Subgroup (GL n k)) (A : Type*) [CommRing A]
    [Algebra k A] :
    ∃ (Δ : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}) →ₐ[k]
        (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
          {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
            o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}) ⊗[k]
        (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
          {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
            o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}))
      (e : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] A) ≃
        points G A),
      (∀ i j, Δ (Ideal.Quotient.mk _ (X (some (i, j)))) =
        ∑ l, Ideal.Quotient.mk _ (X (some (i, l))) ⊗ₜ[k] Ideal.Quotient.mk _ (X (some (l, j)))) ∧
      (∀ f i j, ((e f : GL n A) : Matrix n n A) i j = f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      (∀ f g, e ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
        e f * e g) ∧
      ∀ M N, e.symm (M * N) =
        (Algebra.TensorProduct.lift (e.symm M) (e.symm N) fun _ _ => Commute.all _ _).comp Δ := by
  obtain ⟨e, he, -⟩ := exists_equiv_algHom G A
  obtain ⟨e₂, he₂, -⟩ := exists_equiv_algHom G
    ((MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
      {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
        o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}) ⊗[k]
      (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}))
  set Δ := e₂.symm (e₂ Algebra.TensorProduct.includeLeft * e₂ Algebra.TensorProduct.includeRight)
    with hΔdef
  have hΔ : ∀ i j, Δ (Ideal.Quotient.mk _ (X (some (i, j)))) =
      ∑ l, Ideal.Quotient.mk _ (X (some (i, l))) ⊗ₜ[k] Ideal.Quotient.mk _ (X (some (l, j))) := by
    intro i j
    rw [← he₂, hΔdef, Equiv.apply_symm_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [he₂, he₂, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  have hmul : ∀ f g, e ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
      e f * e g := by
    intro f g
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, he, AlgHom.comp_apply, hΔ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.TensorProduct.lift_tmul, he, he]
  refine ⟨Δ, e, hΔ, he, hmul, fun M N => ?_⟩
  rw [Equiv.symm_apply_eq, hmul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

open scoped TensorProduct in
theorem exists_comul_equiv_algHom_mul_natural (G : Subgroup (GL n k)) {A B : Type*} [CommRing A]
    [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) :
    ∃ (Δ : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}) →ₐ[k]
        (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
          {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
            o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}) ⊗[k]
        (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
          {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
            o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2}))
      (eA : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] A) ≃
        points G A)
      (eB : (MvPolynomial (Option (n × n)) k ⧸ vanishingIdeal k
        {v : Option (n × n) → k | ∃ g ∈ G, v = fun o =>
          o.elim ((g : Matrix n n k).det)⁻¹ fun ij => (g : Matrix n n k) ij.1 ij.2} →ₐ[k] B) ≃
        points G B)
      (F : points G A →* points G B),
      (∀ i j, Δ (Ideal.Quotient.mk _ (X (some (i, j)))) =
        ∑ l, Ideal.Quotient.mk _ (X (some (i, l))) ⊗ₜ[k] Ideal.Quotient.mk _ (X (some (l, j)))) ∧
      (∀ f i j, ((eA f : GL n A) : Matrix n n A) i j = f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      (∀ f i j, ((eB f : GL n B) : Matrix n n B) i j = f (Ideal.Quotient.mk _ (X (some (i, j))))) ∧
      (∀ f g, eA ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
        eA f * eA g) ∧
      (∀ f g, eB ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
        eB f * eB g) ∧
      (∀ M, ((F M : GL n B) : Matrix n n B) = ((M : GL n A) : Matrix n n A).map φ) ∧
      ∀ f, F (eA f) = eB (φ.comp f) := by
  obtain ⟨Δ, eA, hΔ, hA, hmA, -⟩ := exists_comul_equiv_algHom_mul G A
  obtain ⟨eB, hB, -⟩ := exists_equiv_algHom G B
  obtain ⟨F, hF⟩ := exists_map G φ
  have hmB : ∀ f g, eB ((Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _).comp Δ) =
      eB f * eB g := by
    intro f g
    refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, hB, AlgHom.comp_apply, hΔ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.TensorProduct.lift_tmul, hB, hB]
  refine ⟨Δ, eA, eB, F, hΔ, hA, hB, hmA, hmB, hF,
    fun f => Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))⟩
  rw [hF, Matrix.map_apply, hA, hB]
  rfl

end Matrix.GeneralLinearGroup.points

namespace Matrix.GeneralLinearGroup.toPoints

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

theorem injective (G : Subgroup (GL n k)) : Function.Injective (toPoints G) :=
  Subgroup.inclusion_injective _

theorem bijective_iff (G : Subgroup (GL n k)) :
    Function.Bijective (toPoints G) ↔ ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k,
      g ∈ G ↔ ∀ q ∈ S, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0 := by
  constructor
  · intro h
    refine ⟨vanishingIdeal k
      {x : n × n → k | ∃ g ∈ G, x = fun ij => (g : Matrix n n k) ij.1 ij.2}, fun g => ⟨?_, ?_⟩⟩
    · intro hg
      exact (toPoints G ⟨g, hg⟩).2
    · intro hg
      obtain ⟨⟨g', hg'⟩, he⟩ := h.2 ⟨g, hg⟩
      have : g' = g := congrArg (fun x : points G k => (x : GL n k)) he
      exact this ▸ hg'
  · rintro ⟨S, hS⟩
    refine ⟨injective G, fun M => ⟨⟨M, (hS M).2 fun q hq => ?_⟩, rfl⟩⟩
    refine (M : points G k).2 q ?_
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨g, hg, rfl⟩
    exact (hS g).1 hg q hq

theorem exists_mulEquiv_of_closed (G : Subgroup (GL n k))
    (hG : ∃ S : Set (MvPolynomial (n × n) k), ∀ g : GL n k,
      g ∈ G ↔ ∀ q ∈ S, aeval (fun ij : n × n => (g : Matrix n n k) ij.1 ij.2) q = 0) :
    ∃ e : G ≃* points G k, ∀ g, e g = toPoints G g :=
  ⟨MulEquiv.ofBijective _ ((bijective_iff G).2 hG), fun _ => rfl⟩

end Matrix.GeneralLinearGroup.toPoints

namespace Matrix.GeneralLinearGroup.RepresentationAlgebra.universalRep

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)} {A : Type*} [CommRing A] [Algebra k A]

theorem map_lift (ρ : Γ →* points G A) (γ : Γ) :
    ((universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
        Matrix n n (RepresentationAlgebra Γ G)).map (lift ρ) = ((ρ γ : GL n A) : Matrix n n A) := by
  ext i j
  change lift ρ (Ideal.Quotient.mk _ (X (γ, i, j))) = _
  exact aeval_X _ _

theorem map_eq_iff_eq_lift (ρ : Γ →* points G A) (f : RepresentationAlgebra Γ G →ₐ[k] A) :
    (∀ γ, ((universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
        Matrix n n (RepresentationAlgebra Γ G)).map f = ((ρ γ : GL n A) : Matrix n n A)) ↔
      f = lift ρ := by
  refine ⟨fun h => Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun x => ?_),
    fun h γ => h ▸ map_lift ρ γ⟩
  obtain ⟨γ, i, j⟩ := x
  exact (congrFun (congrFun (h γ) i) j).trans (congrFun (congrFun (map_lift ρ γ) i) j).symm

theorem pointsMap_comp_eq_iff (ρ : Γ →* points G A) (f : RepresentationAlgebra Γ G →ₐ[k] A) :
    (∃ F : points G (RepresentationAlgebra Γ G) →* points G A,
      (∀ M, ((F M : GL n A) : Matrix n n A) =
        ((M : GL n (RepresentationAlgebra Γ G)) : Matrix n n (RepresentationAlgebra Γ G)).map f) ∧
      F.comp universalRep = ρ) ↔ f = lift ρ := by
  rw [← map_eq_iff_eq_lift]
  constructor
  · rintro ⟨F, hF, hc⟩ γ
    rw [← hF, ← MonoidHom.comp_apply, hc]
  · intro h
    obtain ⟨F, hF⟩ := points.exists_map G f
    exact ⟨F, hF, MonoidHom.ext fun γ => Subtype.ext (Units.ext ((hF _).trans (h γ)))⟩

end Matrix.GeneralLinearGroup.RepresentationAlgebra.universalRep

namespace Matrix.GeneralLinearGroup.RepresentationAlgebra

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}

theorem existsUnique_pointsMap_comp_universalRep {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) :
    ∃! f : RepresentationAlgebra Γ G →ₐ[k] A,
      ∃ F : points G (RepresentationAlgebra Γ G) →* points G A,
        (∀ M, ((F M : GL n A) : Matrix n n A) =
          ((M : GL n (RepresentationAlgebra Γ G)) :
            Matrix n n (RepresentationAlgebra Γ G)).map f) ∧
        F.comp universalRep = ρ :=
  ⟨lift ρ, (universalRep.pointsMap_comp_eq_iff ρ _).2 rfl,
    fun f hf => (universalRep.pointsMap_comp_eq_iff ρ f).1 hf⟩

theorem existsUnique_map_universalRep {A : Type*} [CommRing A] [Algebra k A]
    (ρ : Γ →* points G A) :
    ∃! f : RepresentationAlgebra Γ G →ₐ[k] A,
      ∀ γ, ((universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
        Matrix n n (RepresentationAlgebra Γ G)).map f = ((ρ γ : GL n A) : Matrix n n A) :=
  ⟨lift ρ, (universalRep.map_eq_iff_eq_lift ρ _).2 rfl,
    fun f hf => (universalRep.map_eq_iff_eq_lift ρ f).1 hf⟩

theorem universalMatrix.coe_universalRep (γ : Γ) :
    ((universalRep (G := G) γ : GL n (RepresentationAlgebra Γ G)) :
      Matrix n n (RepresentationAlgebra Γ G)) = universalMatrix γ :=
  rfl

theorem universalMatrix.mul_and_one :
    (∀ γ δ : Γ, universalMatrix (G := G) (γ * δ) = universalMatrix γ * universalMatrix δ) ∧
      universalMatrix (G := G) (1 : Γ) = 1 :=
  ⟨universalMatrix_mul, universalMatrix_one⟩

end Matrix.GeneralLinearGroup.RepresentationAlgebra

namespace Matrix.GeneralLinearGroup.repRelations

open MvPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]
  {Γ : Type u} [Group Γ] {G : Subgroup (GL n k)}

theorem le_ker_iff {A : Type*} [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Γ × n × n) k →ₐ[k] A) :
    repRelations Γ G ≤ RingHom.ker φ ↔ ∃ ρ : Γ →* points G A,
      φ = aeval fun x : Γ × n × n => ((ρ x.1 : GL n A) : Matrix n n A) x.2.1 x.2.2 := by
  constructor
  · intro h
    let f : RepresentationAlgebra Γ G →ₐ[k] A := Ideal.Quotient.liftₐ _ φ fun a ha => h ha
    obtain ⟨F, hF⟩ := points.exists_map G f
    refine ⟨F.comp RepresentationAlgebra.universalRep, MvPolynomial.algHom_ext fun x => ?_⟩
    obtain ⟨γ, i, j⟩ := x
    rw [aeval_X, MonoidHom.comp_apply, hF]
    rfl
  · rintro ⟨ρ, rfl⟩ p hp
    rw [RingHom.mem_ker]
    change RepresentationAlgebra.lift ρ (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]

end Matrix.GeneralLinearGroup.repRelations
