import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.DirectSum.Ring


open CategoryTheory Opposite Simplicial DirectSum

universe u

namespace AlgebraicTopology

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (X : TopCat.{u})

noncomputable instance singularCohomology.instAddCommGroup (n : ℕ) :
    AddCommGroup (singularCohomology R A X n) := inferInstance

noncomputable instance singularCohomology.instModule (n : ℕ) :
    Module R (singularCohomology R A X n) := inferInstance

theorem singularCochainCoboundary_apply (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → A)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    singularCochainCoboundary R A X n c σ = (-1 : ℤ) ^ n • ∑ i : Fin (n + 2),
      (-1 : ℤ) ^ (i : ℕ) • c ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op σ) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]

theorem singularCochain_cast_apply {M : Type u} {m n : ℕ} (h : m = n)
    (c : (TopCat.toSSet.obj X) _⦋m⦌ → M) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    _root_.cast (congrArg (fun n => (TopCat.toSSet.obj X) _⦋n⦌ → M) h) c σ =
      c ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 m (by omega)).op σ) := by
  subst h
  have : SimplexCategory.subinterval (n := m) 0 m (by omega) = 𝟙 _ := by
    ext i : 3
    simp [SimplexCategory.subinterval]
  rw [this, op_id, Functor.map_id_apply]
  rfl

theorem singularCochain_cast_mem {M : Type u} [AddCommGroup M] [Module R M] {m n : ℕ} (h : m = n)
    (P : ∀ k : ℕ, Submodule R ((TopCat.toSSet.obj X) _⦋k⦌ → M))
    (c : (TopCat.toSSet.obj X) _⦋m⦌ → M) :
    _root_.cast (congrArg (fun n => (TopCat.toSSet.obj X) _⦋n⦌ → M) h) c ∈ P n ↔ c ∈ P m := by
  subst h
  rfl

theorem subinterval_toOrderHom_val {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (i : Fin (l + 1)) :
    ((SimplexCategory.subinterval j l h).toOrderHom i : ℕ) = i + j := rfl

theorem δ_toOrderHom_val {n : ℕ} (k : Fin (n + 2)) (i : Fin (n + 1)) :
    ((SimplexCategory.δ k).toOrderHom i : ℕ) = if (i : ℕ) < k then (i : ℕ) else (i : ℕ) + 1 := by
  change ((k.succAbove i : Fin (n + 2)) : ℕ) = _
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

variable {X} in
theorem singularCupProduct_add_left {p q : ℕ} (a a' : (TopCat.toSSet.obj X) _⦋p⦌ → A)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X (a + a') b = singularCupProduct X a b + singularCupProduct X a' b := by
  funext σ
  simp [singularCupProduct, add_mul]

variable {X} in
theorem singularCupProduct_add_right {p q : ℕ} (a : (TopCat.toSSet.obj X) _⦋p⦌ → A)
    (b b' : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X a (b + b') = singularCupProduct X a b + singularCupProduct X a b' := by
  funext σ
  simp [singularCupProduct, mul_add]

variable {A X} in
theorem singularCupProduct_smul_left {p q : ℕ} (r : R) (a : (TopCat.toSSet.obj X) _⦋p⦌ → A)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X (r • a) b = r • singularCupProduct X a b := by
  funext σ
  simp [singularCupProduct]

variable {A X} in
theorem singularCupProduct_smul_right {p q : ℕ} (r : R) (a : (TopCat.toSSet.obj X) _⦋p⦌ → A)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X a (r • b) = r • singularCupProduct X a b := by
  funext σ
  simp [singularCupProduct]

theorem singularCupProduct_coboundary {p q : ℕ} (a : (TopCat.toSSet.obj X) _⦋p⦌ → A)
    (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCochainCoboundary R A X (p + q) (singularCupProduct X a b) =
      (-1 : ℤ) ^ q • _root_.cast
        (congrArg (fun n => (TopCat.toSSet.obj X) _⦋n⦌ → A) (Nat.succ_add p q))
        (singularCupProduct X (singularCochainCoboundary R A X p a) b) +
        singularCupProduct X a (singularCochainCoboundary R A X q b) := by
  funext σ
  rw [Pi.add_apply, Pi.smul_apply, singularCochain_cast_apply X (Nat.succ_add p q)]
  simp only [singularCupProduct, singularCochainCoboundary_apply,
    ← Functor.map_comp_apply, ← op_comp]
  simp only [smul_mul_assoc, Finset.sum_mul, mul_smul_comm, Finset.mul_sum, Finset.smul_sum,
    smul_smul]
  rw [← Fin.sum_congr' _ (show p + 1 + (q + 1) = p + q + 2 by omega),
    Fin.sum_univ_add (a := p + 1) (b := q + 1), Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1)]
  conv_rhs => rw [add_assoc]; arg 2; rw [← add_assoc]
  have sgn : ∀ m n : ℕ, m % 2 = n % 2 → (-1 : ℤ) ^ m = (-1) ^ n := fun m n h => by
    rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc, ← pow_add]
      exact sgn _ _ (by omega)
    · congr 1 <;> congr 1 <;>
        refine congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
          (Quiver.Hom.op f)) σ) ?_ <;>
        ext i : 3 <;> have hi := i.isLt <;> simp only [SimplexCategory.len_mk] at hi <;>
        simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply, subinterval_toOrderHom_val, δ_toOrderHom_val, Fin.val_castSucc,
          Fin.val_cast, Fin.val_castAdd, Fin.val_last, Fin.val_zero, add_zero,
          Nat.succ_eq_add_one] <;>
        first
        | omega
        | (by_cases h : (i : ℕ) < j <;> simp [h] <;> omega)
        | (by_cases h : (i : ℕ) + p < j <;> simp [h] <;> omega)
  · have cancel : ∀ (c d : ℤ) (x y : A), x = y → c + d = 0 → c • x + d • y = 0 :=
      fun c d x y hxy hcd => by rw [hxy, ← add_smul, hcd, zero_smul]
    rw [cancel _ _ _ _ ?_ ?_, zero_add]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      · simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ, ← pow_add]
        exact sgn _ _ (by omega)
      · congr 1 <;> congr 1 <;>
          refine congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
            (Quiver.Hom.op f)) σ) ?_ <;>
          ext i : 3 <;> have hi := i.isLt <;> simp only [SimplexCategory.len_mk] at hi <;>
          simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
            Function.comp_apply, subinterval_toOrderHom_val, δ_toOrderHom_val, Fin.val_succ,
            Fin.val_cast, Fin.val_natAdd, add_zero, Nat.succ_eq_add_one] <;>
          first
          | omega
          | (by_cases h : (i : ℕ) < p + 1 + j <;> simp [h] <;> omega)
          | (by_cases h : (i : ℕ) + p < p + 1 + j <;> simp [h] <;> omega)
          | (by_cases h : (i : ℕ) < j + 1 <;> by_cases h' : (i : ℕ) + p < p + 1 + j <;>
              simp [h, h'] <;> omega)
    · congr 1 <;> congr 1 <;>
        refine congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
          (Quiver.Hom.op f)) σ) ?_ <;>
        ext i : 3 <;> have hi := i.isLt <;> simp only [SimplexCategory.len_mk] at hi <;>
        simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply, subinterval_toOrderHom_val, δ_toOrderHom_val, Fin.val_last,
          Fin.val_zero, add_zero, Nat.succ_eq_add_one] <;>
        first
        | omega
        | (by_cases h : (i : ℕ) < p + 1 <;> simp [h] <;> omega)
    · simp only [Fin.val_last, Fin.val_zero, ← pow_add]
      rw [sgn (q + (p + (p + 1))) (q + 1) (by omega), add_zero, pow_succ]
      ring

variable {A X} in
theorem singularCupProduct_zero_left {p q : ℕ} (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X (0 : (TopCat.toSSet.obj X) _⦋p⦌ → A) b = 0 := by
  funext σ
  simp [singularCupProduct]

variable {A X} in
theorem singularCupProduct_zero_right {p q : ℕ} (a : (TopCat.toSSet.obj X) _⦋p⦌ → A) :
    singularCupProduct X a (0 : (TopCat.toSSet.obj X) _⦋q⦌ → A) = 0 := by
  funext σ
  simp [singularCupProduct]

variable {A} in
theorem singularCupProduct_mem_cocycles {p q : ℕ} {a : (TopCat.toSSet.obj X) _⦋p⦌ → A}
    {b : (TopCat.toSSet.obj X) _⦋q⦌ → A} (ha : a ∈ singularCocycles R A X p)
    (hb : b ∈ singularCocycles R A X q) :
    singularCupProduct X a b ∈ singularCocycles R A X (p + q) := by
  rw [singularCocycles, LinearMap.mem_ker] at ha hb ⊢
  rw [singularCupProduct_coboundary, ha, hb, singularCupProduct_zero_left,
    singularCupProduct_zero_right, add_zero]
  funext σ
  simp [singularCochain_cast_apply X (Nat.succ_add p q)]

variable {A} in
theorem singularCupProduct_coboundary_right {k m : ℕ} {z : (TopCat.toSSet.obj X) _⦋k⦌ → A}
    (hz : z ∈ singularCocycles R A X k) (c : (TopCat.toSSet.obj X) _⦋m⦌ → A) :
    singularCupProduct X z (singularCochainCoboundary R A X m c) =
      singularCochainCoboundary R A X (k + m) (singularCupProduct X z c) := by
  rw [singularCocycles, LinearMap.mem_ker] at hz
  rw [singularCupProduct_coboundary, hz, singularCupProduct_zero_left]
  funext σ
  simp [singularCochain_cast_apply X (Nat.succ_add k m)]

variable {A} in
theorem singularCupProduct_coboundary_left {m l : ℕ} {w : (TopCat.toSSet.obj X) _⦋l⦌ → A}
    (hw : w ∈ singularCocycles R A X l) (c : (TopCat.toSSet.obj X) _⦋m⦌ → A) :
    _root_.cast (congrArg (fun n => (TopCat.toSSet.obj X) _⦋n⦌ → A) (Nat.succ_add m l))
      (singularCupProduct X (singularCochainCoboundary R A X m c) w) =
      singularCochainCoboundary R A X (m + l) ((-1 : ℤ) ^ l • singularCupProduct X c w) := by
  rw [singularCocycles, LinearMap.mem_ker] at hw
  rw [map_zsmul, singularCupProduct_coboundary, hw, singularCupProduct_zero_right, add_zero,
    smul_smul, ← pow_add, Even.neg_one_pow ⟨l, rfl⟩, one_smul]

variable {A} in
theorem singularCupProduct_mem_coboundaries_right {k l : ℕ} {z : (TopCat.toSSet.obj X) _⦋k⦌ → A}
    {w : (TopCat.toSSet.obj X) _⦋l⦌ → A} (hz : z ∈ singularCocycles R A X k)
    (hw : w ∈ singularCoboundaries R A X l) :
    singularCupProduct X z w ∈ singularCoboundaries R A X (k + l) := by
  cases l with
  | zero =>
    rw [(Submodule.mem_bot R).1 hw, singularCupProduct_zero_right]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨c, rfl⟩ := hw
    exact ⟨singularCupProduct X z c, (singularCupProduct_coboundary_right R X hz c).symm⟩

variable {A} in
theorem singularCupProduct_mem_coboundaries_left {k l : ℕ} {z : (TopCat.toSSet.obj X) _⦋k⦌ → A}
    {w : (TopCat.toSSet.obj X) _⦋l⦌ → A} (hz : z ∈ singularCoboundaries R A X k)
    (hw : w ∈ singularCocycles R A X l) :
    singularCupProduct X z w ∈ singularCoboundaries R A X (k + l) := by
  cases k with
  | zero =>
    rw [(Submodule.mem_bot R).1 hz, singularCupProduct_zero_left]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨c, rfl⟩ := hz
    rw [← singularCochain_cast_mem R X (Nat.succ_add m l) (singularCoboundaries R A X)]
    exact ⟨_, (singularCupProduct_coboundary_left R X hw c).symm⟩

noncomputable def singularCohomology.cupProduct (k l : ℕ) :
    singularCohomology R A X k →ₗ[R] singularCohomology R A X l →ₗ[R]
      singularCohomology R A X (k + l) :=
  let μ : singularCocycles R A X k →ₗ[R] singularCocycles R A X l →ₗ[R]
      singularCohomology R A X (k + l) :=
    LinearMap.mk₂ R (fun z w => Submodule.Quotient.mk
        ⟨singularCupProduct X z.1 w.1, singularCupProduct_mem_cocycles R X z.2 w.2⟩)
      (fun z z' w => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (singularCupProduct_add_left A z.1 z'.1 w.1)))
      (fun r z w => by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (singularCupProduct_smul_left R r z.1 w.1)))
      (fun z w w' => by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (singularCupProduct_add_right A z.1 w.1 w'.1)))
      (fun r z w => by
        rw [← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext (singularCupProduct_smul_right R r z.1 w.1)))
  Submodule.liftQ _ (Submodule.liftQ _ μ.flip fun w hw => LinearMap.mem_ker.2
      (LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2
        (singularCupProduct_mem_coboundaries_right R X z.2 hw))).flip
    fun z hz => LinearMap.mem_ker.2 (LinearMap.ext fun y =>
      Submodule.Quotient.induction_on _ y fun w => (Submodule.Quotient.mk_eq_zero _).2
        (singularCupProduct_mem_coboundaries_left R X hz w.2))

theorem singularCohomology.cupProduct_mk {k l : ℕ} (z : singularCocycles R A X k)
    (w : singularCocycles R A X l) :
    singularCohomology.cupProduct R A X k l (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk
        ⟨singularCupProduct X z.1 w.1, singularCupProduct_mem_cocycles R X z.2 w.2⟩ :=
  rfl

theorem singularCohomology.gradedMonoid_mk_eq {m n : ℕ} (h : m = n)
    (z : singularCocycles R A X m) (w : singularCocycles R A X n)
    (hzw : ∀ σ, z.1 ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 m (by omega)).op σ) =
      w.1 σ) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) m (Submodule.Quotient.mk z) =
      GradedMonoid.mk n (Submodule.Quotient.mk w) := by
  subst h
  have : z = w := Subtype.ext (funext fun σ => by
    rw [← hzw σ]
    exact singularCochain_cast_apply X rfl z.1 σ)
  rw [this]

theorem gradedMonoid_mk_smul {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    {i j : ℕ} {x : M i} {y : M j} (h : GradedMonoid.mk i x = GradedMonoid.mk j y) (r : R) :
    GradedMonoid.mk i (r • x) = GradedMonoid.mk j (r • y) := by
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq hxy]

variable {A X} in
theorem singularCupProduct_assoc_apply {i j k : ℕ} (a : (TopCat.toSSet.obj X) _⦋i⦌ → A)
    (b : (TopCat.toSSet.obj X) _⦋j⦌ → A) (c : (TopCat.toSSet.obj X) _⦋k⦌ → A)
    (σ : (TopCat.toSSet.obj X) _⦋i + (j + k)⦌) :
    singularCupProduct X (singularCupProduct X a b) c
      ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 (i + j + k) (by omega)).op σ) =
      singularCupProduct X a (singularCupProduct X b c) σ := by
  simp only [singularCupProduct, ← Functor.map_comp_apply, ← op_comp, mul_assoc]
  refine congrArg₂ (· * ·) (congrArg a ?_) (congrArg₂ (· * ·) (congrArg b ?_) (congrArg c ?_))
  all_goals
    refine congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
      (Quiver.Hom.op f)) σ) ?_
    ext t : 3
    simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, subinterval_toOrderHom_val] <;>
    omega

variable {A X} in
theorem singularCupProduct_one_left_apply {k : ℕ} (c : (TopCat.toSSet.obj X) _⦋k⦌ → A)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    singularCupProduct X (fun _ => (1 : A)) c
      ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 (0 + k) (by omega)).op σ) =
      c σ := by
  simp only [singularCupProduct, one_mul, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg c ((congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
    (Quiver.Hom.op f)) σ) (?_ : _ = 𝟙 _)).trans ?_)
  · ext t : 3
    simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, subinterval_toOrderHom_val, SimplexCategory.id_toOrderHom,
      OrderHom.id_coe, id_eq]
    omega
  · simp

variable {A X} in
theorem singularCupProduct_one_right_apply {k : ℕ} (c : (TopCat.toSSet.obj X) _⦋k⦌ → A)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    singularCupProduct X c (fun _ => (1 : A))
      ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 (k + 0) (by omega)).op σ) =
      c σ := by
  simp only [singularCupProduct, mul_one, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg c ((congrArg (fun f => ConcreteCategory.hom ((TopCat.toSSet.obj X).map
    (Quiver.Hom.op f)) σ) (?_ : _ = 𝟙 _)).trans ?_)
  · ext t : 3
    simp only [Fin.ext_iff, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
      Function.comp_apply, subinterval_toOrderHom_val, SimplexCategory.id_toOrderHom,
      OrderHom.id_coe, id_eq]
    omega
  · simp

theorem one_mem_singularCocycles : (fun _ => (1 : A)) ∈ singularCocycles R A X 0 := by
  rw [singularCocycles, LinearMap.mem_ker]
  funext σ
  simp [singularCochainCoboundary_apply, Fin.sum_univ_two]

theorem singularCohomology.one_cupProduct {k : ℕ} (x : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (0 + k)
      (singularCohomology.cupProduct R A X 0 k
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocycles R A X⟩) x) =
      GradedMonoid.mk k x := by
  refine Submodule.Quotient.induction_on _ x fun z => ?_
  rw [singularCohomology.cupProduct_mk]
  exact singularCohomology.gradedMonoid_mk_eq R A X (zero_add k) _ z
    (singularCupProduct_one_left_apply z.1)

theorem singularCohomology.cupProduct_one {k : ℕ} (x : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (k + 0)
      (singularCohomology.cupProduct R A X k 0 x
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocycles R A X⟩)) =
      GradedMonoid.mk k x := by
  refine Submodule.Quotient.induction_on _ x fun z => ?_
  rw [singularCohomology.cupProduct_mk]
  exact singularCohomology.gradedMonoid_mk_eq R A X (add_zero k) _ z
    (singularCupProduct_one_right_apply z.1)

theorem singularCohomology.cupProduct_assoc {i j k : ℕ} (x : singularCohomology R A X i)
    (y : singularCohomology R A X j) (w : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (i + j + k)
      (singularCohomology.cupProduct R A X (i + j) k
        (singularCohomology.cupProduct R A X i j x y) w) =
      GradedMonoid.mk (i + (j + k)) (singularCohomology.cupProduct R A X i (j + k) x
        (singularCohomology.cupProduct R A X j k y w)) := by
  refine Submodule.Quotient.induction_on _ x fun a => ?_
  refine Submodule.Quotient.induction_on _ y fun b => ?_
  refine Submodule.Quotient.induction_on _ w fun c => ?_
  simp only [singularCohomology.cupProduct_mk]
  exact singularCohomology.gradedMonoid_mk_eq R A X (Nat.add_assoc i j k) _ _
    (singularCupProduct_assoc_apply a.1 b.1 c.1)

noncomputable instance singularCohomology.instGOne :
    GradedMonoid.GOne (fun n : ℕ => singularCohomology R A X n) where
  one := Submodule.Quotient.mk ⟨fun _ => (1 : A), one_mem_singularCocycles R A X⟩

noncomputable instance singularCohomology.instGMul :
    GradedMonoid.GMul (fun n : ℕ => singularCohomology R A X n) where
  mul a b := singularCohomology.cupProduct R A X _ _ a b

noncomputable instance singularCohomology.instGRing :
    DirectSum.GRing (fun n : ℕ => singularCohomology R A X n) where
  mul_zero a := map_zero _
  zero_mul b := by
    show singularCohomology.cupProduct R A X _ _ 0 b = 0
    rw [map_zero]
    rfl
  mul_add a b c := map_add _ b c
  add_mul a b c := by
    show singularCohomology.cupProduct R A X _ _ (a + b) c = _
    rw [map_add]
    rfl
  one_mul := by
    rintro ⟨k, x⟩
    exact singularCohomology.one_cupProduct R A X x
  mul_one := by
    rintro ⟨k, x⟩
    exact singularCohomology.cupProduct_one R A X x
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, w⟩
    exact singularCohomology.cupProduct_assoc R A X x y w
  natCast n := (n : ℤ) • GradedMonoid.GOne.one
  natCast_zero := by simp
  natCast_succ n := by
    show ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    rw [Nat.cast_succ, add_smul, one_smul]
  intCast z := z • GradedMonoid.GOne.one
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat n := by
    show (Int.negSucc n) • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [Int.negSucc_eq, neg_smul]
    rfl

noncomputable instance singularCohomology.instGAlgebra :
    DirectSum.GAlgebra R (fun n : ℕ => singularCohomology R A X n) where
  toFun := (LinearMap.toSpanSingleton R _ GradedMonoid.GOne.one).toAddMonoidHom
  map_one := one_smul R _
  map_mul r s := by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    show GradedMonoid.mk 0 ((r * s) • GradedMonoid.GOne.one) = GradedMonoid.mk (0 + 0)
      (singularCohomology.cupProduct R A X 0 0 (r • GradedMonoid.GOne.one)
        (s • GradedMonoid.GOne.one))
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
    exact (gradedMonoid_mk_smul R (singularCohomology.one_cupProduct R A X _) (r * s)).symm
  commutes r := by
    rintro ⟨k, x⟩
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    show GradedMonoid.mk (0 + k)
        (singularCohomology.cupProduct R A X 0 k (r • GradedMonoid.GOne.one) x) =
      GradedMonoid.mk (k + 0)
        (singularCohomology.cupProduct R A X k 0 x (r • GradedMonoid.GOne.one))
    rw [LinearMap.map_smul₂, map_smul]
    exact (gradedMonoid_mk_smul R (singularCohomology.one_cupProduct R A X x) r).trans
      (gradedMonoid_mk_smul R (singularCohomology.cupProduct_one R A X x) r).symm
  smul_def r := by
    rintro ⟨k, x⟩
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    show GradedMonoid.mk k (r • x) = GradedMonoid.mk (0 + k)
      (singularCohomology.cupProduct R A X 0 k (r • GradedMonoid.GOne.one) x)
    rw [LinearMap.map_smul₂]
    exact (gradedMonoid_mk_smul R (singularCohomology.one_cupProduct R A X x) r).symm

end AlgebraicTopology
