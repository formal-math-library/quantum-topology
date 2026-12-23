import Canon.CategoryTheory.Linear.DifferentialGraded.AInfinity
import Canon.RT.Witnesses.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite

namespace CategoryTheory.AInfinitySanity

open Quiver GradedLinearQuiver

universe w u v

/-! ### Graded quivers -/

/-- An arrow of two different degrees is zero. -/
theorem eq_zero_of_two_degrees : ∀ (Q : GradedLinearQuiver.{0, 0} ℚ) (X Y : Q.Obj) (m n : ℤ)
    (a : Q.Hom X Y), m ≠ n → a ∈ Q.homDeg X Y m → a ∈ Q.homDeg X Y n → a = 0 :=
  fun Q X Y _ _ a hmn hm hn => Submodule.disjoint_def.1
    ((Q.isInternal X Y).submodule_iSupIndep.pairwiseDisjoint hmn) a hm hn

/-- Every arrow is a sum of homogeneous ones. -/
theorem iSup_homDeg : ∀ (Q : GradedLinearQuiver.{0, 0} ℚ) (X Y : Q.Obj),
    ⨆ n, Q.homDeg X Y n = ⊤ :=
  fun Q X Y => (Q.isInternal X Y).submodule_iSup_eq_top

/-- Not a grading: every arrow in every degree. -/
theorem not_homDeg_eq_top : ¬ ∃ (Q : GradedLinearQuiver.{0, 0} ℚ) (X : Q.Obj),
    Nontrivial (Q.Hom X X) ∧ ∀ n, Q.homDeg X X n = ⊤ := by
  rintro ⟨Q, X, h, ht⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : Q.Hom X X)
  refine ha (eq_zero_of_two_degrees Q X X 0 1 a zero_ne_one ?_ ?_) <;> rw [ht] <;> trivial

/-! ### The relations in low arity -/

section relations

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k} (A : AInfinityCategory Q)

theorem μ_zero₀ {X Y Z W : Q.Obj} {i : ℤ} (p : Path X Y) (h0 : (0 : Q.Hom Y Z) ∈ Q.homDeg Y Z i)
    (s : Path Z W) : A.μ ((p.cons ⟨i, ⟨0, h0⟩⟩).comp s) = 0 := by
  have h := A.μ_add p ⟨0, h0⟩ ⟨0, h0⟩ s
  rwa [show (⟨0, h0⟩ + ⟨0, h0⟩ : Q.homDeg Y Z i) = ⟨0, h0⟩ from
    Subtype.ext (add_zero 0), left_eq_add] at h

theorem μ_zero₁ {X Y Z : Q.Obj} {i : ℤ} (p : Path X Y) (h0 : (0 : Q.Hom Y Z) ∈ Q.homDeg Y Z i) :
    A.μ (p.cons ⟨i, ⟨0, h0⟩⟩) = 0 := μ_zero₀ A p h0 .nil

theorem μ_zero₂ {X Y Z W : Q.Obj} {i : ℤ} (p : Path X Y) (h0 : (0 : Q.Hom Y Z) ∈ Q.homDeg Y Z i)
    (a : Z ⟶ W) : A.μ ((p.cons ⟨i, ⟨0, h0⟩⟩).cons a) = 0 := μ_zero₀ A p h0 (Path.nil.cons a)

theorem μ_zero₃ {X Y Z W V : Q.Obj} {i : ℤ} (p : Path X Y)
    (h0 : (0 : Q.Hom Y Z) ∈ Q.homDeg Y Z i) (a : Z ⟶ W) (b : W ⟶ V) :
    A.μ (((p.cons ⟨i, ⟨0, h0⟩⟩).cons a).cons b) = 0 :=
  μ_zero₀ A p h0 ((Path.nil.cons a).cons b)

theorem μ_zero₄ {X Y Z W V U : Q.Obj} {i : ℤ} (p : Path X Y)
    (h0 : (0 : Q.Hom Y Z) ∈ Q.homDeg Y Z i) (a : Z ⟶ W) (b : W ⟶ V) (c : V ⟶ U) :
    A.μ ((((p.cons ⟨i, ⟨0, h0⟩⟩).cons a).cons b).cons c) = 0 :=
  μ_zero₀ A p h0 (((Path.nil.cons a).cons b).cons c)

/-- The value of `μ` on a tuple, as an arrow of its degree. -/
abbrev arrow {X Y : Q.Obj} (p : Path X Y) : X ⟶ Y := ⟨_, A.μ p, A.μ_mem p⟩

/-- `μ¹ μ¹ = 0`. -/
theorem mu1_mu1 {X Y : Q.Obj} (a : X ⟶ Y) : A.μ (Path.nil.cons (arrow A (Path.nil.cons a))) = 0 := by
  have h := A.relation (Path.nil.cons a)
  simpa [arrow, insertionSum, splits, μ_zero₁ A, μ_zero₂ A, pathDeg, A.μ_nil] using h

/-- The Leibniz rule: `μ²(μ¹a, b) + μ¹μ²(a, b) + (-1)^{|a| - 1} μ²(a, μ¹b) = 0`. -/
theorem leibniz {X Y Z : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) :
    A.μ ((Path.nil.cons (arrow A (Path.nil.cons a))).cons b) +
      A.μ (Path.nil.cons (arrow A ((Path.nil.cons a).cons b))) +
      ((a.1 - 1).negOnePow : ℤ) • A.μ ((Path.nil.cons a).cons (arrow A (Path.nil.cons b))) = 0 := by
  have h := A.relation ((Path.nil.cons a).cons b)
  simpa [arrow, insertionSum, splits, μ_zero₁ A, μ_zero₂ A, μ_zero₃ A, pathDeg, A.μ_nil] using h

/-- Composition is associative up to the homotopy `μ³`. -/
theorem associativity {X Y Z W : Q.Obj} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    A.μ (((Path.nil.cons (arrow A (Path.nil.cons a))).cons b).cons c) +
      (A.μ ((Path.nil.cons (arrow A ((Path.nil.cons a).cons b))).cons c) +
        A.μ (Path.nil.cons (arrow A (((Path.nil.cons a).cons b).cons c)))) +
      (((a.1 - 1).negOnePow : ℤ) •
          A.μ (((Path.nil.cons a).cons (arrow A (Path.nil.cons b))).cons c) +
        ((a.1 - 1).negOnePow : ℤ) •
          A.μ ((Path.nil.cons a).cons (arrow A ((Path.nil.cons b).cons c))) +
        ((a.1 + b.1 - 2).negOnePow : ℤ) •
          A.μ (((Path.nil.cons a).cons b).cons (arrow A (Path.nil.cons c)))) = 0 := by
  have h := A.relation (((Path.nil.cons a).cons b).cons c)
  simpa [arrow, insertionSum, splits, μ_zero₁ A, μ_zero₂ A, μ_zero₃ A, μ_zero₄ A, pathDeg,
    A.μ_nil] using h

end relations

/-- With `μ²` alone, an A∞-category is associative on arrows of degree `0`. -/
theorem mu2_assoc : ∀ (Q : GradedLinearQuiver.{0, 0} ℚ) (A : AInfinityCategory Q),
    (∀ (X Y : Q.Obj) (p : Path X Y), p.length ≠ 2 → A.μ p = 0) →
      ∀ (X : Q.Obj) (a b c : X ⟶ X), a.1 = 0 → b.1 = 0 → c.1 = 0 →
        A.μ ((Path.nil.cons (⟨_, A.μ ((Path.nil.cons a).cons b), A.μ_mem _⟩ : X ⟶ X)).cons c) =
          A.μ ((Path.nil.cons a).cons (⟨_, A.μ ((Path.nil.cons b).cons c), A.μ_mem _⟩ : X ⟶ X)) := by
  intro Q A h2 X a b c ha _ _
  have h := associativity A a b c
  rw [h2 X X (Path.nil.cons _) (by simp), h2 X X (((Path.nil.cons _).cons _).cons _) (by simp),
    h2 X X (((Path.nil.cons _).cons _).cons _) (by simp),
    h2 X X (((Path.nil.cons _).cons _).cons _) (by simp), ha] at h
  simp only [zero_add, add_zero, zero_sub, smul_zero, Int.negOnePow_neg, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_smul, one_smul, add_neg_eq_zero] at h
  exact h

/-! ### The dg category of cochain complexes -/

section complexes

open CochainComplex.HomComplex RT.Witnesses.CategoryTheory.Presentable.DGCategory.E2Algebra.Opposite

/-- `ℚ → ℚ`, the identity, in degrees `0` and `1`. -/
def disc : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d i j := if i = 0 ∧ j = 1 then 𝟙 (ModuleCat.of ℚ ℚ) else 0
  shape i j h := if_neg fun h' => h (by simp [h'.1, h'.2])
  d_comp_d' i j l _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [if_neg (c := j = 0 ∧ l = 1) fun h' => by omega]
      exact Limits.comp_zero
    · rw [if_neg h]
      exact Limits.zero_comp

/-- The identity in degree `0` and zero elsewhere, no chain map. -/
def cut : Cochain disc disc 0 :=
  Cochain.mk fun p _ _ => if p = 0 then 𝟙 (ModuleCat.of ℚ ℚ) else 0

theorem δ_cut_ne_zero : δ 0 1 cut ≠ 0 := by
  intro h
  have h1 := Cochain.congr_v h 0 1 rfl
  have e₁ : cut.v 0 0 (by simp) ≫ disc.d 0 1 = 𝟙 (ModuleCat.of ℚ ℚ) := by
    change (if (0 : ℤ) = 0 then 𝟙 (ModuleCat.of ℚ ℚ) else 0) ≫
      (if (0 : ℤ) = 0 ∧ (1 : ℤ) = 1 then 𝟙 (ModuleCat.of ℚ ℚ) else 0) = _
    simp
  have e₂ : disc.d 0 1 ≫ cut.v 1 1 (by simp) = 0 := by
    change _ ≫ (if (1 : ℤ) = 0 then 𝟙 (ModuleCat.of ℚ ℚ) else 0) = _
    rw [if_neg one_ne_zero]
    exact Limits.comp_zero
  rw [δ_v 0 1 rfl cut 0 1 rfl 0 1 (by simp) (by simp), e₁, e₂, smul_zero] at h1
  have h2 : (1 : ℚ) + 0 = 0 :=
    congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) h1
  simp at h2

theorem eq_zero_of_chainHom {n : ℤ} (c : Cochain disc disc n) (h : chainHom.{0} c = 0) : c = 0 := by
  have h1 : ∀ (x : (chainComplexes.{0, 0} ℚ).Hom disc disc)
      (hx : x ∈ (chainComplexes.{0, 0} ℚ).homDeg disc disc n), x = 0 →
        cochainOf.{0} ⟨n, ⟨x, hx⟩⟩ = 0 := by
    rintro _ hx rfl
    exact cochainOf_zero hx
  exact (cochainOf_chainHom.{0} c (chainHom_mem c)).symm.trans (h1 _ _ h)

/-- In the dg category of complexes `μ¹(1·b) = 1·μ¹(b)` for the identity `1`, and this is not zero
for all `b`. With the sign `(-1)^{|a|}` in the Leibniz rule it would be. -/
theorem exists_leibniz : ∃ (Q : GradedLinearQuiver.{0, 1} ℚ) (A : AInfinityCategory Q) (X : Q.Obj)
    (a b : X ⟶ X), a.1 = 0 ∧ A.μ (Path.nil.cons a) = 0 ∧
      A.μ (Path.nil.cons (⟨_, A.μ ((Path.nil.cons a).cons b), A.μ_mem _⟩ : X ⟶ X)) =
        A.μ ((Path.nil.cons a).cons (⟨_, A.μ (Path.nil.cons b), A.μ_mem _⟩ : X ⟶ X)) ∧
      A.μ ((Path.nil.cons a).cons (⟨_, A.μ (Path.nil.cons b), A.μ_mem _⟩ : X ⟶ X)) ≠ 0 := by
  have h1 : (chA.{0, 0} (k := ℚ)).μ (Path.nil.cons (chainArrow (Cochain.ofHom (𝟙 disc)))) = 0 := by
    refine (chA_isChainComplexes.1 _).trans ?_
    rw [chainMu1, δ_ofHom, smul_zero]
    exact chainHom_zero
  have h2 := leibniz (chA.{0, 0} (k := ℚ)) (chainArrow (Cochain.ofHom (𝟙 disc))) (chainArrow cut)
  have h3 : ∀ (i : ℤ) (x : (chainComplexes.{0, 0} ℚ).Hom disc disc)
      (hx : x ∈ (chainComplexes.{0, 0} ℚ).homDeg disc disc i), x = 0 →
        (chA.{0, 0} (k := ℚ)).μ ((Path.nil.cons (⟨i, ⟨x, hx⟩⟩ :
          @Quiver.Hom (chainComplexes.{0, 0} ℚ).Obj _ disc disc)).cons (chainArrow cut)) = 0 := by
    rintro i _ hx rfl
    exact μ_zero₂ _ _ _ _
  rw [h3 _ _ _ h1, zero_add] at h2
  refine ⟨chainComplexes.{0, 0} ℚ, chA.{0, 0}, disc, chainArrow (Cochain.ofHom (𝟙 disc)),
    chainArrow cut, rfl, h1, ?_, ?_⟩
  · have h4 : ((((0 : ℤ) - 1).negOnePow : ℤˣ) : ℤ) = -1 := by simp
    change _ + ((((0 : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • _ = _ at h2
    rw [h4, neg_smul, one_smul, add_neg_eq_zero] at h2
    exact h2
  · intro h0
    have h5 : (⟨_, (chA.{0, 0} (k := ℚ)).μ (Path.nil.cons (chainArrow cut)),
        (chA.{0, 0} (k := ℚ)).μ_mem _⟩ : @Quiver.Hom (chainComplexes.{0, 0} ℚ).Obj _ disc disc) =
        chainArrow (chainMu1 cut 1) := arrow_ext rfl (chA_isChainComplexes.1 cut)
    rw [h5, chA_isChainComplexes.2.1] at h0
    have h6 := eq_zero_of_chainHom _ h0
    rw [chainMu2, chainMu1, Int.negOnePow_zero, one_smul, one_smul] at h6
    exact δ_cut_ne_zero ((Cochain.id_comp _).symm.trans h6)

/-- The algebra `ℚ` is an A∞-category without higher operations, and its product is not zero. -/
theorem exists_isDG : ∃ (Q : GradedLinearQuiver.{0, 0} ℚ) (A : AInfinityCategory Q) (X : Q.Obj)
    (a b : X ⟶ X), A.IsDG ∧ A.μ ((Path.nil.cons a).cons b) ≠ 0 := by
  have h : (1 : ℚ) ∈ ptDeg 0 := by simp [ptDeg]
  refine ⟨pt, mulA, (), ⟨0, ⟨(1 : ℚ), h⟩⟩, ⟨0, ⟨(1 : ℚ), h⟩⟩, fun p hp => g2_of_length _ ?_, ?_⟩
  · rw [length_vals]
    omega
  · change (1 : ℚ) * 1 ≠ 0
    simp

end complexes

/-! ### A triple product -/

noncomputable section triple

/-- One object, and one basis arrow `eₙ` in each degree `n`. -/
def line : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := ℤ →₀ ℚ
  addCommGroup _ _ := inferInstanceAs (AddCommGroup (ℤ →₀ ℚ))
  module _ _ := inferInstanceAs (Module ℚ (ℤ →₀ ℚ))
  homDeg _ _ n := LinearMap.range (Finsupp.lsingle n : ℚ →ₗ[ℚ] ℤ →₀ ℚ)
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, Finsupp.iSup_lsingle_range⟩
    simpa using Finsupp.disjoint_lsingle_lsingle (M := ℚ) (R := ℚ) ({i} : Set ℤ) {j | j ≠ i}
      (by simp)

/-- The coordinates of an arrow. -/
def coord {X Y : line.Obj} (f : X ⟶ Y) : ℤ →₀ ℚ := f.2.1

theorem exists_coord {X Y : line.Obj} (f : X ⟶ Y) : ∃ x : ℚ, coord f = Finsupp.single f.1 x := by
  have h : coord f ∈ LinearMap.range (Finsupp.lsingle f.1 : ℚ →ₗ[ℚ] ℤ →₀ ℚ) := f.2.2
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.symm⟩

/-- The coefficient of `(e₁, …, e₁)` in a tuple. -/
def coef {X : line.Obj} : ∀ {Y : line.Obj}, Path X Y → ℚ
  | _, .nil => 1
  | _, .cons p f => coef p * coord f 1

theorem coef_comp {X Y : line.Obj} (p : Path X Y) : ∀ {Z : line.Obj} (q : Path Y Z),
    coef (p.comp q) = coef p * coef q
  | _, .nil => (mul_one _).symm
  | _, .cons q f => by
    rw [Path.comp_cons, coef, coef, coef_comp p q, mul_assoc]

theorem pathDeg_of_coef {X : line.Obj} : ∀ {Y : line.Obj} (p : Path X Y), coef p ≠ 0 →
    pathDeg p = p.length
  | _, .nil, _ => rfl
  | _, .cons p f, h => by
    obtain ⟨x, hx⟩ := exists_coord f
    rw [coef, hx, mul_ne_zero_iff] at h
    have h1 : f.1 = 1 := by
      by_contra hn
      exact h.2 (Finsupp.single_eq_of_ne (Ne.symm hn))
    rw [pathDeg, pathDeg_of_coef p h.1, h1, Path.length_cons, Nat.cast_add, Nat.cast_one]

/-- The coefficient of `e₂` in `μ³`, and `0` in other arities. -/
def tripleCoef {X Y : line.Obj} (p : Path X Y) : ℚ := if p.length = 3 then coef p else 0

theorem tripleCoef_mem {X Y : line.Obj} (p : Path X Y) : (Finsupp.single 2 (tripleCoef p) : ℤ →₀ ℚ) ∈
    LinearMap.range (Finsupp.lsingle (pathDeg p + 2 - p.length) : ℚ →ₗ[ℚ] ℤ →₀ ℚ) := by
  by_cases h : tripleCoef p = 0
  · rw [h, Finsupp.single_zero]
    exact zero_mem _
  · have h3 : p.length = 3 := by
      by_contra hn
      exact h (if_neg hn)
    rw [tripleCoef, if_pos h3] at h ⊢
    rw [pathDeg_of_coef p h, h3]
    exact ⟨coef p, rfl⟩

theorem tripleCoef_comp {X Y Z W : line.Obj} (p : Path X Y) (f : Y ⟶ Z) (s : Path Z W) :
    tripleCoef ((p.cons f).comp s) =
      (if p.length + 1 + s.length = 3 then coef p * coef s else 0) * coord f 1 := by
  rw [tripleCoef, Path.length_comp, Path.length_cons, coef_comp, coef]
  split_ifs
  · ring
  · exact (zero_mul _).symm

/-- `μ³(e₁, e₁, e₁) = e₂`, and all else is zero. -/
def triple : AInfinityCategory line where
  μ p := (Finsupp.single 2 (tripleCoef p) : ℤ →₀ ℚ)
  μ_mem := tripleCoef_mem
  μ_nil _ := Finsupp.single_zero _
  μ_add p f g s := by
    refine Eq.trans ?_ (Finsupp.single_add (M := ℚ) 2 _ _)
    rw [tripleCoef_comp, tripleCoef_comp, tripleCoef_comp, ← mul_add]
    rfl
  μ_smul p c f s := by
    refine Eq.trans ?_ (Finsupp.smul_single c 2 _).symm
    rw [tripleCoef_comp, tripleCoef_comp, smul_eq_mul, mul_left_comm]
    rfl
  relation t := by
    refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    refine smul_eq_zero_of_right _ ?_
    refine (congrArg (Finsupp.single (2 : ℤ)) ?_).trans (Finsupp.single_zero (M := ℚ) 2)
    rw [tripleCoef_comp]
    exact (congrArg _ (Finsupp.single_eq_of_ne (by decide))).trans (mul_zero _)

/-- The basis arrow of degree `n`. -/
def basis (n : ℤ) : @Quiver.Hom line.Obj _ () () := ⟨n, (Finsupp.single n 1 : ℤ →₀ ℚ), 1, rfl⟩

/-- There are A∞-categories that are no dg categories: here `μ³` alone is not zero. -/
theorem triple_basis : (triple.μ (((Path.nil.cons (basis 1)).cons (basis 1)).cons (basis 1)) =
    (Finsupp.single 2 1 : ℤ →₀ ℚ)) ∧ ∀ p : @Path line.Obj _ () (), p.length ≠ 3 →
      triple.μ p = (0 : ℤ →₀ ℚ) := by
  refine ⟨?_, fun p hp => ?_⟩
  · change (Finsupp.single 2 (1 * coord (basis 1) 1 * coord (basis 1) 1 * coord (basis 1) 1) :
      ℤ →₀ ℚ) = _
    have h : coord (basis 1) 1 = 1 := Finsupp.single_eq_same
    rw [h, one_mul, one_mul, one_mul]
  · change (Finsupp.single 2 (if p.length = 3 then coef p else 0) : ℤ →₀ ℚ) = 0
    rw [if_neg hp, Finsupp.single_zero]

/-- No A∞-structure has `μ¹e₀ = e₁` and `μ¹e₁ = e₂`. -/
theorem not_exists_mu1 : ¬ ∃ A : AInfinityCategory line,
    A.μ (Path.nil.cons (basis 0)) = (basis 1).2.1 ∧
      A.μ (Path.nil.cons (basis 1)) = (basis 2).2.1 := by
  rintro ⟨A, h0, h1⟩
  have h := mu1_mu1 A (basis 0)
  rw [show arrow A (Path.nil.cons (basis 0)) = basis 1 from arrow_ext rfl h0, h1] at h
  have h2 : (Finsupp.single 2 1 : ℤ →₀ ℚ) 2 = 0 := congrArg (fun f : ℤ →₀ ℚ => f 2) h
  simp at h2

end triple

end CategoryTheory.AInfinitySanity
