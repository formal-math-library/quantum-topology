/-
Tests for central simple superalgebras.
-/
import Canon.Algebra.Superalgebra.CentralSimple
import Canon.Lemmas.Superalgebra.CliffordOne
import Canon.Lemmas.Superalgebra.GradedEnd
import Canon.Lemmas.Superalgebra.GradedSimpleDichotomy
import Canon.Lemmas.Superalgebra.OddCentral
import Canon.Lemmas.Superalgebra.SimpleEnd

/-!
# Tests for central simple superalgebras

* Examples: the field in degree `0`, the endomorphisms `End V` of a super vector space, and
  `k[e] / (e ^ 2 - a)` with `e` odd, for `a ≠ 0` and `2 ≠ 0`; for `a = 1` this is `Cliff(1)`,
  in which the odd element `e` commutes with every element, so that the supercentre is not
  the centre.
* Failing ones: `k[e] / (e ^ 2)` is not simple, and `k × k` in degree `0` has too large a
  supercentre.
* Characteristic `2`: an odd element that commutes with every element is `0`, so that no
  `k[e] / (e ^ 2 - a)` is central simple there.
* Properties: the scalars embed, the dimension is positive, and the supercentre is trivial in
  the sense of the older files.
* Graded tensor products and super-opposites of central simple superalgebras are central
  simple.
* Over an algebraically closed field in which `2 ≠ 0`, every central simple superalgebra is
  `End V` or `Cliff(1) ⊗ End W` with `W` purely even.
-/

namespace BrauerWall

universe u

open scoped TensorProduct

variable {k : Type u} [Field k]

/-! ### The field and the first properties -/

section Unit

/-- The field is concentrated in degree `0`. -/
theorem unit_grading :
    (CentralSimpleSuperalgebra.unit k).grading 0 = ⊤ ∧
      (CentralSimpleSuperalgebra.unit k).grading 1 = ⊥ :=
  ⟨show TenfoldWay.pureEvenGrading k k 0 = ⊤ from if_pos rfl,
    show TenfoldWay.pureEvenGrading k k 1 = ⊥ from if_neg (by decide)⟩

/-- A central simple superalgebra has trivial supercentre in the sense of the older files. -/
theorem hasTrivialSupercenter (A : CentralSimpleSuperalgebra k) :
    Algebra.HasTrivialSupercenter A.grading :=
  A.isCentralSimple.hasTrivialSupercenter

/-- The field in degree `0` has dimension `1`. -/
theorem finrank_unit : Module.finrank k (CentralSimpleSuperalgebra.unit k).carrier = 1 :=
  Module.finrank_self k

/-- The scalars of a central simple superalgebra embed into it. -/
theorem injective_algebraMap (A : CentralSimpleSuperalgebra k) :
    Function.Injective (algebraMap k A.carrier) :=
  A.isCentralSimple.hasTrivialSupercenter.1

/-- The dimension of a central simple superalgebra is positive. -/
theorem CentralSimpleSuperalgebra.finrank_pos (A : CentralSimpleSuperalgebra k) :
    0 < Module.finrank k A.carrier :=
  haveI := A.isCentralSimple.finite
  haveI := A.isCentralSimple.nontrivial
  Module.finrank_pos

/-- An even element that commutes with every homogeneous element is a scalar. -/
theorem mem_range_algebraMap_of_commute (A : CentralSimpleSuperalgebra k) {z : A.carrier}
    (hz : z ∈ A.grading 0) (h : ∀ j, ∀ a ∈ A.grading j, z * a = a * z) :
    z ∈ Set.range (algebraMap k A.carrier) :=
  A.isCentralSimple.supercentral 0 z ⟨hz, fun j a ha => by
    rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, h j a ha]⟩

/-- An odd element that commutes with the even elements and anticommutes with the odd ones is
`0`. -/
theorem eq_zero_of_anticommute (A : CentralSimpleSuperalgebra k) {z : A.carrier}
    (hz : z ∈ A.grading 1) (h0 : ∀ a ∈ A.grading 0, z * a = a * z)
    (h1 : ∀ a ∈ A.grading 1, z * a = -(a * z)) : z = 0 := by
  obtain ⟨c, hc⟩ := A.isCentralSimple.supercentral 1 z ⟨hz, fun j a ha => by
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
    · rw [ZMod.val_zero, mul_zero, pow_zero, one_smul, h0 a ha]
    · rw [show (1 : ZMod 2).val * (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul, h1 a ha]⟩
  have hz0 : z ∈ A.grading 0 := hc ▸ SetLike.algebraMap_mem_graded A.grading c
  have h := DirectSum.decompose_of_mem_same A.grading hz
  rwa [DirectSum.decompose_of_mem_ne A.grading hz0 (by decide), eq_comm] at h

/-- In characteristic `2`, where the signs disappear, an odd element of a central simple
superalgebra that commutes with every homogeneous element is `0`. -/
theorem eq_zero_of_commute_of_two_eq_zero (h2 : (2 : k) = 0) (A : CentralSimpleSuperalgebra k)
    {z : A.carrier} (hz : z ∈ A.grading 1) (h : ∀ j, ∀ a ∈ A.grading j, z * a = a * z) :
    z = 0 :=
  eq_zero_of_anticommute A hz (h 0) fun a ha => by
    have h1 : (-1 : k) = 1 := by linear_combination (-1 : k) * h2
    rw [h 1 a ha, ← neg_one_smul k (a * z), h1, one_smul]

end Unit

/-! ### The endomorphisms of a super vector space -/

section EndAlgebra

variable {V : Type u} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [DirectSum.Decomposition 𝒱] [Module.Finite k V] [Nontrivial V]

/-- The endomorphisms of a super vector space that is finite-dimensional and not zero, as a
central simple superalgebra, are graded by the maps that keep and the maps that exchange the
even and the odd part. -/
theorem endAlgebra_grading : (endAlgebra 𝒱).grading = endGrading 𝒱 :=
  rfl

/-- An endomorphism is even when it maps the even part to the even part and the odd part to the
odd part, and odd when it exchanges them. -/
theorem mem_endAlgebra_grading (f : Module.End k V) :
    (f ∈ (endAlgebra 𝒱).grading 0 ↔ (∀ v ∈ 𝒱 0, f v ∈ 𝒱 0) ∧ ∀ v ∈ 𝒱 1, f v ∈ 𝒱 1) ∧
      (f ∈ (endAlgebra 𝒱).grading 1 ↔ (∀ v ∈ 𝒱 0, f v ∈ 𝒱 1) ∧ ∀ v ∈ 𝒱 1, f v ∈ 𝒱 0) :=
  ⟨⟨fun h => ⟨h 0, h 1⟩, fun h j v hv => by
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
      · exact h.1 v hv
      · exact h.2 v hv⟩,
    ⟨fun h => ⟨h 0, h 1⟩, fun h j v hv => by
      obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
      · exact h.1 v hv
      · exact h.2 v hv⟩⟩

/-- The dimension of `End V` is the square of the dimension of `V`. -/
theorem finrank_endAlgebra :
    Module.finrank k (endAlgebra 𝒱).carrier = Module.finrank k V ^ 2 := by
  change Module.finrank k (Module.End k V) = _
  rw [Module.finrank_linearMap, sq]

end EndAlgebra

/-! ### Graded tensor products and super-opposites -/

section Operations

/-- The graded tensor product of two central simple superalgebras is central simple. -/
theorem isCentralSimple_tensorGrading (A B : CentralSimpleSuperalgebra k) :
    IsCentralSimple (TenfoldWay.tensorGrading A.grading B.grading) :=
  A.isCentralSimple.tensor B.isCentralSimple

/-- The super-opposite of a central simple superalgebra, with the same even and odd part and
the product `(-1) ^ (|a| |b|) b a`, is central simple. -/
theorem isCentralSimple_superOpposite_grading (A : CentralSimpleSuperalgebra k) :
    IsCentralSimple (Algebra.SuperOpposite.grading A.grading) :=
  A.isCentralSimple.superOpposite

/-- The dimension of the graded tensor product is the product of the dimensions. -/
theorem finrank_tensor (A B : CentralSimpleSuperalgebra k) :
    Module.finrank k (A.tensor B).carrier =
      Module.finrank k A.carrier * Module.finrank k B.carrier := by
  have := A.isCentralSimple.finite
  have := B.isCentralSimple.finite
  change Module.finrank k (A.grading ᵍ⊗[k] B.grading) = _
  rw [← (GradedTensorProduct.of k A.grading B.grading).finrank_eq, Module.finrank_tensorProduct]

/-- The matrices of size `n` over `Cliff(1)`, the graded tensor product of `Cliff(1)` with the
matrices of size `n` in degree `0`, are a central simple superalgebra of dimension `2 n ^ 2`. -/
theorem finrank_clifford_tensor_endAlgebra (h2 : (2 : k) ≠ 0) (n : ℕ) [NeZero n] :
    Module.finrank k ((clifford 1 one_ne_zero h2).tensor
      (endAlgebra (TenfoldWay.pureEvenGrading k (Fin n → k)))).carrier = 2 * n ^ 2 := by
  rw [finrank_tensor, finrank_endAlgebra, Module.finrank_fin_fun]
  exact congrArg (· * n ^ 2) (QuadraticAlgebra.finrank_eq_two (1 : k) 0)

end Operations

/-! ### The superalgebras `k[e] / (e ^ 2 - a)` with `e` odd -/

section Clifford

variable {a : k}

/-- The generator `e` of `k[e] / (e ^ 2 - a)` is odd. -/
theorem omega_mem_clifford_grading (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    (QuadraticAlgebra.omega : QuadraticAlgebra k a 0) ∈ (clifford a ha h2).grading 1 :=
  mem_cliffordGrading_one.2 rfl

/-- The generator `e` of `Cliff(1)` squares to `1`. -/
theorem omega_mul_omega_clifford_one :
    (QuadraticAlgebra.omega : QuadraticAlgebra k 1 0) * QuadraticAlgebra.omega = 1 := by
  ext <;> simp <;> rfl

/-- The generator `e` of `k[e] / (e ^ 2 - a)` is not even. -/
theorem omega_notMem_clifford_grading (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    (QuadraticAlgebra.omega : QuadraticAlgebra k a 0) ∉ (clifford a ha h2).grading 0 := fun h =>
  one_ne_zero (mem_cliffordGrading_zero.1 h)

/-- The superalgebra `k[e] / (e ^ 2)` with `e` odd is not central simple: the multiples of `e`
form a homogeneous ideal. -/
theorem not_isCentralSimple_cliffordGrading_zero : ¬ IsCentralSimple (cliffordGrading (0 : k)) := by
  intro h
  have hI : (Ideal.span {(QuadraticAlgebra.omega : QuadraticAlgebra k 0 0)}).IsHomogeneous
      (cliffordGrading (0 : k)) :=
    Ideal.homogeneous_span _ _ fun x hx => ⟨1, by
      rw [Set.mem_singleton_iff.1 hx]
      exact mem_cliffordGrading_one.2 rfl⟩
  rcases h.simple _ inferInstance hI with h0 | h1
  · have : (QuadraticAlgebra.omega : QuadraticAlgebra k 0 0) ∈ (⊥ : Ideal _) :=
      h0 ▸ Ideal.subset_span rfl
    exact one_ne_zero (congrArg QuadraticAlgebra.im (Ideal.mem_bot.1 this))
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 h1)
    have := congrArg QuadraticAlgebra.re hc
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      mul_zero, zero_mul, add_zero] at this
    exact zero_ne_one (α := k) this

/-- In characteristic `2` the superalgebra `k[e] / (e ^ 2 - a)` with `e` odd is never central
simple: it is commutative, so that its odd generator would have to vanish. -/
theorem not_isCentralSimple_cliffordGrading_of_two_eq_zero (h2 : (2 : k) = 0) (a : k) :
    ¬ IsCentralSimple (cliffordGrading a) := fun h =>
  one_ne_zero (α := k) <| congrArg QuadraticAlgebra.im <|
    eq_zero_of_commute_of_two_eq_zero h2 ⟨QuadraticAlgebra k a 0, cliffordGrading a, h⟩
      (z := QuadraticAlgebra.omega) (mem_cliffordGrading_one.2 rfl) fun _ x _ => mul_comm _ x

/-- The algebra `k × k` in degree `0` is not central simple: `(1, 0)` is in its supercentre. -/
theorem not_isCentralSimple_pureEven_prod :
    ¬ IsCentralSimple (TenfoldWay.pureEvenGrading k (k × k)) := by
  intro h
  obtain ⟨c, hc⟩ := h.supercentral 0 (1, 0)
    ⟨by rw [TenfoldWay.pureEvenGrading, if_pos rfl]; exact Submodule.mem_top,
      fun j x _ => by rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]⟩
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

/-- The dimension of `k[e] / (e ^ 2 - a)` is `2`. -/
theorem finrank_clifford (ha : a ≠ 0) (h2 : (2 : k) ≠ 0) :
    Module.finrank k (clifford a ha h2).carrier = 2 :=
  QuadraticAlgebra.finrank_eq_two a 0

/-- When `2 ≠ 0` there is a central simple superalgebra with an odd element of square `1` that
commutes with every element: the supercentre is not the centre, and a central simple
superalgebra need not be a simple ring. -/
theorem exists_odd_central_sq_one (h2 : (2 : k) ≠ 0) :
    ∃ A : CentralSimpleSuperalgebra k, ∃ x ∈ A.grading 1, x * x = 1 ∧ ∀ y, x * y = y * x :=
  ⟨clifford 1 one_ne_zero h2, QuadraticAlgebra.omega, mem_cliffordGrading_one.2 rfl,
    omega_mul_omega_clifford_one, fun y => mul_comm (G := QuadraticAlgebra k 1 0) _ y⟩

end Clifford

section NonExamples

/-- No central simple superalgebra is `k × k` in degree `0`: the element `(1, 0)` would be in
the supercentre without being a scalar. -/
theorem not_exists_algEquiv_prod_of_grading_zero_eq_top :
    ¬ ∃ A : CentralSimpleSuperalgebra k, ∃ _ : A.carrier ≃ₐ[k] k × k, A.grading 0 = ⊤ := by
  rintro ⟨A, e, h0⟩
  obtain ⟨c, hc⟩ := A.isCentralSimple.supercentral 0 (e.symm (1, 0))
    ⟨h0 ▸ Submodule.mem_top, fun j x _ => e.injective (by
      rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, map_mul, map_mul, mul_comm])⟩
  have h := congrArg e hc
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

/-- No central simple superalgebra is `k[e] / (e ^ 2)` with `e` odd: the multiples of `e` would
form a homogeneous two-sided ideal. -/
theorem not_exists_algEquiv_cliffordGrading_zero :
    ¬ ∃ A : CentralSimpleSuperalgebra k, ∃ e : A.carrier ≃ₐ[k] QuadraticAlgebra k 0 0,
      ∀ i, ∀ x ∈ A.grading i, e x ∈ cliffordGrading (0 : k) i := by
  rintro ⟨A, e, he⟩
  let J : Ideal (QuadraticAlgebra k 0 0) := Ideal.span {QuadraticAlgebra.omega}
  have hJ : J.IsHomogeneous (cliffordGrading (0 : k)) :=
    Ideal.homogeneous_span _ _ fun x hx => ⟨1, by
      rw [Set.mem_singleton_iff.1 hx]
      exact mem_cliffordGrading_one.2 rfl⟩
  have hre : ∀ y ∈ J, y.re = 0 := by
    intro y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    simp
  let I : Ideal A.carrier := J.comap e.toRingEquiv
  have hmem : ∀ x, x ∈ I ↔ e x ∈ J := fun x => Iff.rfl
  have hI : I.IsTwoSided := ⟨fun {x} b hx => by
    rw [hmem, map_mul]
    exact Ideal.mul_mem_right _ _ ((hmem x).1 hx)⟩
  have hIh : I.IsHomogeneous A.grading := fun i x hx => by
    rw [hmem]
    have h := GradedTensorProduct.map_proj A.grading (cliffordGrading (0 : k)) e.toAlgHom he i x
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply] at h
    exact h ▸ hJ i ((hmem x).1 hx)
  rcases A.isCentralSimple.simple I hI hIh with h | h
  · have hω : e.symm QuadraticAlgebra.omega ∈ I := by
      rw [hmem, AlgEquiv.apply_symm_apply]
      exact Ideal.subset_span rfl
    rw [h, Ideal.mem_bot] at hω
    have h1 := congrArg (fun y => (e y).im) hω
    simp only [AlgEquiv.apply_symm_apply, QuadraticAlgebra.omega_im, map_zero] at h1
    exact one_ne_zero (α := k) h1
  · have h1 : (1 : A.carrier) ∈ I := h ▸ Submodule.mem_top
    have h0 := hre _ ((hmem 1).1 h1)
    rw [map_one] at h0
    exact one_ne_zero (α := k) h0

end NonExamples

/-! ### Algebraically closed fields -/

section AlgClosed

variable [IsAlgClosed k]

/-- Over an algebraically closed field in which `2 ≠ 0`, every central simple superalgebra is
isomorphic, as a graded algebra, to the endomorphisms `End V` of a super vector space
`V = k ^ n`, or to the graded tensor product of `Cliff(1)` with the matrices of size `n`, all of
them even, for some `n ≠ 0`. -/
theorem exists_isomorphic_of_isAlgClosed (h2 : (2 : k) ≠ 0) (A : CentralSimpleSuperalgebra k) :
    (∃ (n : ℕ) (_ : NeZero n) (𝒱 : ZMod 2 → Submodule k (Fin n → k))
        (_ : DirectSum.Decomposition 𝒱),
        GradedAlgebra.Isomorphic A.grading (endAlgebra 𝒱).grading) ∨
      ∃ (n : ℕ) (_ : NeZero n), GradedAlgebra.Isomorphic
        ((clifford 1 one_ne_zero h2).tensor
          (endAlgebra (TenfoldWay.pureEvenGrading k (Fin n → k)))).grading A.grading := by
  have := A.isCentralSimple.nontrivial
  rcases Algebra.isSimpleRing_or_exists_odd_central A.grading h2 A.isCentralSimple.simple with
    hs | ⟨u, hu, huu, hc⟩
  · exact Or.inl (exists_isomorphic_endGrading_of_isSimpleRing h2 A hs)
  · exact Or.inr (exists_isomorphic_cliffordGrading_tensor A hu huu hc)

end AlgClosed

end BrauerWall
