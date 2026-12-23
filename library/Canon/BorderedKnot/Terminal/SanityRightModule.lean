/-
Right differential modules over a slice algebra whose base is the polynomials in `v`.
-/
import Canon.BorderedKnot.Terminal
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Canon.Lemmas.FurtherNotions.BorderedKnot.GradedFree

/-!
# Right differential modules with base `F[v]`

A strictly unital right differential module over a slice algebra with base `F[v]`, graded with
finite pieces, need not be free over `F[v]`.  It is described by the values of a
`DifferentialModule` on a basis exactly when `v` acts without torsion and the Alexander grading is
bounded below along the powers of `v`.

## Main definitions

* `FurtherNotions.IsRightModule`: the laws of a graded right differential module with base `F[v]`.
* `FurtherNotions.IsRightModule.IsDescribedBy`: the module is described by a `DifferentialModule`.

## Main results

* `FurtherNotions.IsRightModule.exists_iff`: which modules are described by a `DifferentialModule`.
* `FurtherNotions.IsRightModule.exists_finite_iff`: which are described by one with a finite basis.
* `FurtherNotions.RightModule.isRightModule`, `FurtherNotions.RightModule.isDescribedBy`: every
  `DifferentialModule` describes a module of this kind.
-/

namespace FurtherNotions

open BorderedKnot SliceAlgebra Polynomial

variable {m k : ℕ} {S : Finset ℕ} {M : Type} [AddCommGroup M] [Module SliceField M]
  [Module SliceField[X] M] [IsScalarTower SliceField SliceField[X] M]

/-- The degree of the variable `v`. -/
def degV : ℤ × ℚ :=
  (0, 1 / 2)

theorem add_nsmul_degV (i : ℤ × ℚ) (n : ℕ) : i + n • degV = (i.1, i.2 + (n : ℚ) / 2) := by
  simp [degV, Prod.ext_iff, div_eq_mul_inv]

/-- A strictly unital right differential module over the slice algebra `B(m, k, S)` with base
`F[v]`: a sum of finite pieces `𝓜 (d, s)`, with a differential `m₁` and products `m₂ a` that are
linear over `F[v]` and satisfy the laws. -/
structure IsRightModule (𝓜 : ℤ × ℚ → Submodule SliceField M) (m₁ : M →ₗ[SliceField[X]] M)
    (m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M) : Prop where
  isInternal : DirectSum.IsInternal 𝓜
  finite : ∀ i, Finite (𝓜 i)
  v_mem : ∀ i, ∀ u ∈ 𝓜 i, (X : SliceField[X]) • u ∈ 𝓜 (i + degV)
  diff_mem : ∀ i, ∀ u ∈ 𝓜 i, m₁ u ∈ 𝓜 (i + (-1, 0))
  act_mem : ∀ i, ∀ u ∈ 𝓜 i, ∀ a : PureElement m k S,
    m₂ (basisElem a) u ∈ 𝓜 (i + (a.maslov, a.alexander))
  diff_diff : ∀ u, m₁ (m₁ u) = 0
  leibniz : ∀ u a, m₂ a (m₁ u) + m₂ (differential a) u = m₁ (m₂ a u)
  assoc : ∀ u a b, m₂ b (m₂ a u) = m₂ (a * b) u
  unit : ∀ u, m₂ 1 u = u

namespace IsRightModule

variable {𝓜 : ℤ × ℚ → Submodule SliceField M} {m₁ : M →ₗ[SliceField[X]] M}
  {m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M}

/-- A homogeneous vector at a single idempotent. -/
def IsHomogeneous (𝓜 : ℤ × ℚ → Submodule SliceField M)
    (m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M) (u : M) (i : ℤ × ℚ)
    (x : IdemState m k) : Prop :=
  u ∈ 𝓜 i ∧ m₂ (basisElem (PureElement.idem x)) u = u

open Classical in
theorem act_idem (h : IsRightModule 𝓜 m₁ m₂) (x : IdemState m k) (a : PureElement m k S) (u : M) :
    m₂ (basisElem a) (m₂ (basisElem (PureElement.idem x)) u) =
      if x = a.left then m₂ (basisElem a) u else 0 := by
  rw [h.assoc, mul_def, mulHom_basisElem, idem_mul]
  split_ifs
  · rfl
  · rw [ofOption, map_zero, LinearMap.zero_apply]

open Classical in
theorem idem_act (h : IsRightModule 𝓜 m₁ m₂) (x : IdemState m k) (a : PureElement m k S) (u : M) :
    m₂ (basisElem (PureElement.idem x)) (m₂ (basisElem a) u) =
      if a.right = x then m₂ (basisElem a) u else 0 := by
  rw [h.assoc, mul_def, mulHom_basisElem, mul_idem]
  split_ifs
  · rfl
  · rw [ofOption, map_zero, LinearMap.zero_apply]

/-- Homogeneous vectors at single idempotents generate. -/
theorem span_isHomogeneous (h : IsRightModule 𝓜 m₁ m₂) :
    Submodule.span SliceField[X] {u | ∃ i x, IsHomogeneous 𝓜 m₂ u i x} = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro u -
  let := h.isInternal.chooseDecomposition
  rw [← DirectSum.sum_support_decompose 𝓜 u]
  refine sum_mem fun i _ => ?_
  rw [← h.unit (DirectSum.decompose 𝓜 u i), one_def, map_sum, LinearMap.sum_apply]
  refine sum_mem fun x _ => Submodule.subset_span ⟨i, x, ?_, ?_⟩
  · have := h.act_mem i _ (DirectSum.decompose 𝓜 u i).2 (PureElement.idem x)
    rw [(PureElement.idem_gradings x).1, (PureElement.idem_gradings x).2.1] at this
    simpa [← Prod.zero_eq_mk] using this
  · rw [h.act_idem]
    exact if_pos rfl

variable {ι : Type} {b : Module.Basis ι SliceField[X] M} {deg : ι → ℤ × ℚ}
  {state : ι → IdemState m k}

omit [Module SliceField M] [IsScalarTower SliceField SliceField[X] M] in
/-- The coordinates of an image are the combination of those of the images of the basis. -/
theorem sum_repr (b : Module.Basis ι SliceField[X] M) (f : M →ₗ[SliceField[X]] M) (u : M) :
    ((b.repr u).sum fun y r => r • b.repr (f (b y))) = b.repr (f u) := by
  conv_rhs => rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply]
  simp [map_finsuppSum]

/-- The coordinates of all products of a vector. -/
theorem extend_repr (b : Module.Basis ι SliceField[X] M)
    (m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M) (u : M)
    (a : SliceAlgebra m k S) :
    extend (fun p => b.repr (m₂ (basisElem p) u)) a = b.repr (m₂ a u) := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single p r =>
    rw [map_smul, extend_basisElem, map_smul, LinearMap.smul_apply]
    exact (b.repr.toLinearMap.map_smul_of_tower r _).symm

/-- An idempotent keeps the coordinates at its state. -/
theorem repr_idem (h : IsRightModule 𝓜 m₁ m₂)
    (hb : ∀ j, IsHomogeneous 𝓜 m₂ (b j) (deg j) (state j)) {x : IdemState m k} {u : M} {j : ι}
    (hj : b.repr (m₂ (basisElem (PureElement.idem x)) u) j ≠ 0) : x = state j := by
  classical
  rw [← sum_repr, Finsupp.sum_apply] at hj
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  beta_reduce at hy
  rw [← (hb y).2, h.act_idem] at hy
  split_ifs at hy with e
  · obtain rfl : state y = x := e
    rw [(hb y).2, b.repr_self, Finsupp.smul_single] at hy
    rw [of_not_not fun hne => hy (Finsupp.single_eq_of_ne hne)]
  · simp at hy

/-- The differential module given by a basis of homogeneous vectors at single idempotents. -/
noncomputable def toDifferentialModule (h : IsRightModule 𝓜 m₁ m₂)
    (hb : ∀ j, IsHomogeneous 𝓜 m₂ (b j) (deg j) (state j)) : DifferentialModule m k S where
  Gen := ι
  state := state
  maslov j := (deg j).1
  alexander j := (deg j).2
  diff j := b.repr (m₁ (b j))
  act j a := b.repr (m₂ (basisElem a) (b j))
  idempotents x a y hy := by
    constructor
    · by_contra hne
      rw [← (hb x).2, h.act_idem, if_neg (Ne.symm hne), map_zero] at hy
      exact hy rfl
    · refine h.repr_idem hb (u := m₂ (basisElem a) (b x)) ?_
      rwa [h.idem_act, if_pos rfl]
  diff_idempotents x y hy := by
    refine h.repr_idem hb (u := m₁ (b x)) ?_
    have := h.leibniz (b x) (basisElem (PureElement.idem (state x)))
    rw [differential_idem, map_zero, LinearMap.zero_apply, add_zero, (hb x).2] at this
    rwa [this]
  unit x := by rw [(hb x).2, b.repr_self]
  assoc x a c := by rw [sum_repr, extend_repr, h.assoc]
  diff_sq x := by rw [sum_repr, h.diff_diff, map_zero]
  leibniz x a := by rw [sum_repr, sum_repr, extend_repr, ← map_add, h.leibniz]
  graded x a y n hn := by
    have := GradedFree.degree_of_coeff_ne_zero h.isInternal h.v_mem b (fun j => (hb j).1)
      (h.act_mem _ _ (hb x).1 a) hn
    exact Prod.ext_iff.1 ((add_nsmul_degV _ _).symm.trans this)
  diff_graded x y n hn := by
    have := GradedFree.degree_of_coeff_ne_zero h.isInternal h.v_mem b (fun j => (hb j).1)
      (h.diff_mem _ _ (hb x).1) hn
    simpa [Prod.ext_iff, sub_eq_add_neg] using (add_nsmul_degV _ _).symm.trans this
  finite_pieces d s := by
    have := h.finite (d, s)
    refine Set.Finite.of_injOn (t := 𝓜 (d, s)) (f := fun p => (X ^ p.2 : SliceField[X]) • b p.1)
      (fun p hp => ?_) (fun p _ q _ hpq => ?_) (Set.toFinite _)
    · have e : deg p.1 + p.2 • degV = (d, s) := (add_nsmul_degV _ _).trans (Prod.ext hp.1 hp.2)
      exact e ▸ GradedFree.X_pow_smul_mem h.v_mem (hb p.1).1 p.2
    · have := congrArg b.repr hpq
      simp only [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one] at this
      rcases (Finsupp.single_eq_single_iff ..).1 this with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext h1 (by simpa using congrArg natDegree h2)
      · simp at h1

/-- The module is described by the values of `T` on a basis: an isomorphism over `F[v]` takes each
basis vector to a homogeneous one at a single idempotent, in the degree and at the state that `T`
gives it, and respects the differential and the products. -/
def IsDescribedBy (𝓜 : ℤ × ℚ → Submodule SliceField M) (m₁ : M →ₗ[SliceField[X]] M)
    (m₂ : SliceAlgebra m k S →ₗ[SliceField] M →ₗ[SliceField[X]] M)
    (T : DifferentialModule m k S) : Prop :=
  ∃ φ : (T.Gen →₀ SliceField[X]) ≃ₗ[SliceField[X]] M, ∀ x,
    IsHomogeneous 𝓜 m₂ (φ (.single x 1)) (T.maslov x, T.alexander x) (T.state x) ∧
      φ (T.diff x) = m₁ (φ (.single x 1)) ∧
        ∀ a, φ (T.act x a) = m₂ (basisElem a) (φ (.single x 1))

/-- **A right differential module with base `F[v]` is described by a `DifferentialModule` exactly
when `v` acts without torsion and the Alexander grading is bounded below along the powers of `v`.**
-/
theorem exists_iff (h : IsRightModule 𝓜 m₁ m₂) : (∃ T, IsDescribedBy 𝓜 m₁ m₂ T) ↔
    (∀ u : M, (X : SliceField[X]) • u = 0 → u = 0) ∧ ∀ i, ∃ n : ℕ, 𝓜 (i - n • degV) = ⊥ := by
  constructor
  · rintro ⟨T, φ, hφ⟩
    refine ⟨fun u hu => ?_, fun i => ?_⟩
    · have := congrArg φ.symm hu
      rw [map_smul, map_zero] at this
      refine φ.symm.injective ((map_zero φ.symm).symm ▸ Finsupp.ext fun x => ?_)
      simpa using DFunLike.congr_fun this x
    · obtain ⟨n, hn⟩ := ((T.finite_pieces i.1 i.2).image Prod.snd).bddAbove
      refine ⟨n + 1, (Submodule.eq_bot_iff _).2 fun u hu => of_not_not fun hne => ?_⟩
      let b : Module.Basis T.Gen SliceField[X] M := .ofRepr φ.symm
      obtain ⟨x, hx⟩ : ∃ x, b.repr u x ≠ 0 := by
        by_contra hx
        push Not at hx
        exact hne (b.repr.map_eq_zero_iff.1 (Finsupp.ext hx))
      obtain ⟨e, he⟩ : ∃ e, (b.repr u x).coeff e ≠ 0 := by
        by_contra he
        push Not at he
        exact hx (Polynomial.ext he)
      have hd := GradedFree.degree_of_coeff_ne_zero h.isInternal h.v_mem b (fun x => (hφ x).1.1)
        hu he
      rw [eq_sub_iff_add_eq, add_assoc, ← add_smul, add_nsmul_degV] at hd
      have : e + (n + 1) ≤ n := hn ⟨(x, e + (n + 1)), Prod.ext_iff.1 hd, rfl⟩
      omega
  · rintro ⟨htf, hbdd⟩
    obtain ⟨ι, b, hb⟩ := GradedFree.exists_basis h.isInternal h.v_mem htf hbdd
      (H := {u | ∃ i x, IsHomogeneous 𝓜 m₂ u i x}) (fun u ⟨i, x, hu⟩ => ⟨i, hu.1⟩)
      h.span_isHomogeneous
    choose deg state hb using hb
    have e := b.repr_symm_single_one
    refine ⟨h.toDifferentialModule hb, b.repr.symm, fun (x : ι) => ⟨?_, ?_, fun a => ?_⟩⟩
    · exact (e x).symm ▸ hb x
    · exact (b.repr.symm_apply_apply _).trans (congrArg m₁ (e x).symm)
    · exact (b.repr.symm_apply_apply _).trans (congrArg (m₂ (basisElem a)) (e x).symm)

/-- The basis is finite exactly when the module is finitely generated over `F[v]`, and exactly when
its value at `v = 0` is finite dimensional over the field. -/
theorem IsDescribedBy.finite_iff {T : DifferentialModule m k S} (hT : IsDescribedBy 𝓜 m₁ m₂ T) :
    (Finite T.Gen ↔ Module.Finite SliceField[X] M) ∧
      (Finite T.Gen ↔ Module.Finite SliceField (QuotSMulTop (X : SliceField[X]) M)) := by
  obtain ⟨φ, -⟩ := hT
  let b : Module.Basis T.Gen SliceField[X] M := .ofRepr φ.symm
  exact ⟨⟨fun _ => .of_basis b, fun _ => Module.Finite.finite_basis b⟩,
    (GradedFree.finite_quotSMulTop_iff b).symm⟩

/-- **The finitely generated right differential modules with base `F[v]` on which `v` acts without
torsion are those described by a `DifferentialModule` with a finite basis.** -/
theorem exists_finite_iff (h : IsRightModule 𝓜 m₁ m₂) :
    (∃ T, Finite T.Gen ∧ IsDescribedBy 𝓜 m₁ m₂ T) ↔
      (∀ u : M, (X : SliceField[X]) • u = 0 → u = 0) ∧ Module.Finite SliceField[X] M := by
  refine ⟨fun ⟨T, hfin, hT⟩ => ⟨(h.exists_iff.1 ⟨T, hT⟩).1, hT.finite_iff.1.1 hfin⟩, ?_⟩
  rintro ⟨htf, hfin⟩
  obtain ⟨T, hT⟩ := h.exists_iff.2 ⟨htf, GradedFree.exists_eq_bot_of_finite h.isInternal
    (fun a b hab => by simpa [degV] using hab) h.v_mem⟩
  exact ⟨T, hT.finite_iff.1.2 hfin, hT⟩

end IsRightModule

/-! ### The free module on a basis -/

namespace RightModule

variable (T : DifferentialModule m k S)

/-- The vectors with terms in the given degrees in the free module on the basis of `T`. -/
def part (I : Set (ℤ × ℚ)) : Submodule SliceField (T.Gen →₀ SliceField[X]) where
  carrier := {u | ∀ x n, (u x).coeff n ≠ 0 → (T.maslov x, T.alexander x) + n • degV ∈ I}
  zero_mem' := by simp
  add_mem' {u w} hu hw x n h := by
    by_cases hux : (u x).coeff n = 0
    · exact hw x n (by simpa [hux] using h)
    · exact hu x n hux
  smul_mem' r u hu x n h := hu x n (right_ne_zero_of_mul (by simpa using h))

/-- The differential on the free module. -/
noncomputable def diff : (T.Gen →₀ SliceField[X]) →ₗ[SliceField[X]] T.Gen →₀ SliceField[X] :=
  Finsupp.linearCombination _ T.diff

/-- The products on the free module. -/
noncomputable def act : SliceAlgebra m k S →ₗ[SliceField]
    (T.Gen →₀ SliceField[X]) →ₗ[SliceField[X]] T.Gen →₀ SliceField[X] :=
  extend fun a => Finsupp.linearCombination _ fun x => T.act x a

variable {T}

theorem single_mem (x : T.Gen) (n : ℕ) (r : SliceField) :
    Finsupp.single x (monomial n r) ∈ part T {(T.maslov x, T.alexander x) + n • degV} := by
  intro y e h
  obtain rfl : x = y := of_not_not fun hne => h (by simp [Ne.symm hne])
  rw [Finsupp.single_eq_same, coeff_monomial, ite_ne_right_iff] at h
  rw [h.1, Set.mem_singleton_iff]

theorem isInternal_part : DirectSum.IsInternal fun i => part T {i} := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro u hu hu'
    have hu' : u ∈ part T {i}ᶜ :=
      iSup₂_le (a := part T {i}ᶜ) (fun j hj w hw x n h e => hj ((hw x n h).symm.trans e)) hu'
    exact Finsupp.ext fun x => Polynomial.ext fun n => of_not_not fun h => hu' x n h (hu x n h)
  · rw [eq_top_iff]
    rintro u -
    induction u using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add u w hu hw => exact add_mem hu hw
    | single x p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact (Finsupp.single_add x p q).symm ▸ add_mem hp hq
      | monomial n r => exact Submodule.mem_iSup_of_mem _ (single_mem x n r)

theorem linearCombination_mem {f : T.Gen → T.Gen →₀ SliceField[X]} {δ : ℤ × ℚ}
    (hf : ∀ x, f x ∈ part T {(T.maslov x, T.alexander x) + δ}) {i : ℤ × ℚ}
    {u : T.Gen →₀ SliceField[X]} (hu : u ∈ part T {i}) :
    Finsupp.linearCombination SliceField[X] f u ∈ part T {i + δ} := by
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun x _ y n h => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, coeff_mul] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : _ = i := hu x a (left_ne_zero_of_mul hne)
  have h2 : _ = _ + δ := hf x y b (right_ne_zero_of_mul hne)
  rw [← (Finset.mem_antidiagonal.1 hab : a + b = n), add_comm a b, add_smul, ← add_assoc, h2, ← h1,
    Set.mem_singleton_iff, add_right_comm]

theorem diff_single (x : T.Gen) : diff T (.single x 1) = T.diff x := by
  rw [diff, Finsupp.linearCombination_single, one_smul]

theorem diff_apply (u : T.Gen →₀ SliceField[X]) : diff T u = u.sum fun y r => r • T.diff y :=
  Finsupp.linearCombination_apply ..

theorem act_apply (a : PureElement m k S) (u : T.Gen →₀ SliceField[X]) :
    act T (basisElem a) u = u.sum fun y r => r • T.act y a := by
  rw [act, extend_basisElem, Finsupp.linearCombination_apply]

theorem act_single (x : T.Gen) (a : SliceAlgebra m k S) :
    act T a (.single x 1) = extend (T.act x) a := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp [ha, ha']
  | single p r => simp [act]

/-- Maps that are linear over `F[v]` and agree on the basis agree. -/
theorem eq_of_single {f g : (T.Gen →₀ SliceField[X]) →ₗ[SliceField[X]] T.Gen →₀ SliceField[X]}
    (h : ∀ x, f (.single x 1) = g (.single x 1)) (u : T.Gen →₀ SliceField[X]) : f u = g u :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x)) u

theorem isRightModule : IsRightModule (fun i => part T {i}) (diff T) (act T) where
  isInternal := isInternal_part
  finite i := by
    have := (T.finite_pieces i.1 i.2).to_subtype
    refine Finite.of_injective (β := {p : T.Gen × ℕ | T.maslov p.1 = i.1 ∧
      T.alexander p.1 + (p.2 : ℚ) / 2 = i.2} → SliceField)
      (fun u p => (u.1 p.1.1).coeff p.1.2) fun u w h => ?_
    refine Subtype.ext (Finsupp.ext fun x => Polynomial.ext fun n => ?_)
    by_cases hp : (T.maslov x, T.alexander x) + n • degV = i
    · exact congrFun h ⟨(x, n), Prod.ext_iff.1 ((add_nsmul_degV _ _).symm.trans hp)⟩
    · rw [of_not_not fun h => hp (u.2 x n h), of_not_not fun h => hp (w.2 x n h)]
  v_mem i u hu x n h := by
    rw [Finsupp.smul_apply, smul_eq_mul] at h
    cases n with
    | zero => simp at h
    | succ n =>
      rw [coeff_X_mul] at h
      rw [succ_nsmul, ← add_assoc, hu x n h]
      rfl
  diff_mem i u hu := linearCombination_mem (fun x y n h => (add_nsmul_degV _ _).trans (by
    simp [T.diff_graded x y n h, sub_eq_add_neg])) hu
  act_mem i u hu a := by
    rw [act, extend_basisElem]
    exact linearCombination_mem (fun x y n h => (add_nsmul_degV _ _).trans (by
      simp [T.graded x a y n h])) hu
  diff_diff := eq_of_single (f := diff T ∘ₗ diff T) (g := 0) fun x => by
    rw [LinearMap.comp_apply, diff_single, diff_apply]
    exact T.diff_sq x
  leibniz u a := by
    refine eq_of_single (f := act T a ∘ₗ diff T + act T (differential a)) (g := diff T ∘ₗ act T a)
      (fun x => ?_) u
    simp only [LinearMap.add_apply, LinearMap.comp_apply, diff_single, act_single]
    refine LinearMap.congr_fun (f := (act T).flip (T.diff x) + extend (T.act x) ∘ₗ differential)
      (g := (diff T).restrictScalars SliceField ∘ₗ extend (T.act x)) (ext_basisElem fun p => ?_) a
    simpa [act_apply, diff_apply] using T.leibniz x p
  assoc u a b := by
    refine eq_of_single (f := act T b ∘ₗ act T a) (g := act T (a * b)) (fun x => ?_) u
    simp only [LinearMap.comp_apply, act_single]
    refine LinearMap.congr_fun (f := (act T b).restrictScalars SliceField ∘ₗ extend (T.act x))
      (g := extend (T.act x) ∘ₗ mulHom.flip b) (ext_basisElem fun p => ?_) a
    refine LinearMap.congr_fun (f := (act T).flip (extend (T.act x) (basisElem p)))
      (g := extend (T.act x) ∘ₗ mulHom (basisElem p)) (ext_basisElem fun q => ?_) b
    simpa [act_apply, mul_def] using T.assoc x p q
  unit u := by
    refine eq_of_single (f := act T 1) (g := .id) (fun x => ?_) u
    rw [act_single, one_def, map_sum, Finset.sum_eq_single (T.state x), extend_basisElem, T.unit]
    · rfl
    · intro s _ hs
      rw [extend_basisElem]
      exact Finsupp.ext fun y => of_not_not fun h => hs (T.idempotents x _ y h).1
    · simp

/-- Every `DifferentialModule` describes a right differential module with base `F[v]`. -/
theorem isDescribedBy : IsRightModule.IsDescribedBy (fun i => part T {i}) (diff T) (act T) T :=
  ⟨.refl .., fun x => ⟨⟨by simpa using single_mem x 0 1, by
    rw [LinearEquiv.refl_apply, act_single, extend_basisElem, T.unit]⟩, (diff_single x).symm,
    fun a => ((act_single x _).trans (extend_basisElem _ a)).symm⟩⟩

end RightModule

end FurtherNotions
