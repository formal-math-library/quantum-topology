import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Flag
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimplifications are unique up to conjugation

Let `s` be a representation of a group on `kⁿ`, and let the parabolic subgroup of a cocharacter of
`GL_n` be minimal among those that contain the image of `s`.  The flag of the cocharacter is then a
composition series, and the diagonal part of `s` is the sum of its quotients.  So by the theorem of
Jordan and Hölder two cocharacters give conjugate diagonal parts.

## Main results

In the namespace `ComplementaryLemmas.Semisimplification`:

* `nonempty_equiv_graded_flag`: the diagonal part is the sum of the quotients of the flag.
* `exists_conj_of_minimal`: the diagonal part is unique up to conjugation.
-/

open Module Matrix Matrix.GeneralLinearGroup
open scoped MonoidAlgebra

namespace ComplementaryLemmas.Semisimplification

section Modules

variable {R M D : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup D] [Module R D]

/-- The quotients of a chain of submodules. -/
abbrev Graded (U : ℕ → Submodule R M) (i : ℕ) : Type _ :=
  U (i + 1) ⧸ (U i).comap (U (i + 1)).subtype

/-- **Jordan-Hölder.** The sums of the simple quotients of two composition series are
isomorphic. -/
theorem nonempty_graded_equiv {U U' : ℕ → Submodule R M} {r r' : ℕ}
    (h : ∀ i < r, U i ⋖ U (i + 1)) (h' : ∀ i < r', U' i ⋖ U' (i + 1)) (h0 : U 0 = U' 0)
    (hr : U r = U' r') :
    Nonempty ((∀ i : Fin r, Graded U i) ≃ₗ[R] ∀ i : Fin r', Graded U' i) := by
  let s : CompositionSeries (Submodule R M) := ⟨r, fun i ↦ U i, fun i ↦ h i i.2⟩
  let s' : CompositionSeries (Submodule R M) := ⟨r', fun i ↦ U' i, fun i ↦ h' i i.2⟩
  obtain ⟨f, hf⟩ := CompositionSeries.jordan_holder s s' h0 hr
  exact ⟨(LinearEquiv.piCongrRight fun i ↦ (hf i).linearEquiv).trans
    (LinearEquiv.piCongrLeft R (fun i : Fin r' ↦ Graded U' i) f)⟩

/-- A module with additive maps to the members of a chain that are linear modulo the member before
is the sum of the quotients of the chain, if it is so as a group. -/
theorem nonempty_equiv_graded {U : ℕ → Submodule R M} {r : ℕ} (f : ℕ → D →+ M)
    (hf : ∀ i d, f i d ∈ U (i + 1)) (hsmul : ∀ i (a : R) d, f i (a • d) - a • f i d ∈ U i)
    (hinj : ∀ d, (∀ i < r, f i d ∈ U i) → d = 0)
    (hsurj : ∀ u : ℕ → M, (∀ i < r, u i ∈ U (i + 1)) → ∃ d, ∀ i < r, f i d - u i ∈ U i) :
    Nonempty (D ≃ₗ[R] ∀ i : Fin r, Graded U i) := by
  let φ (i : Fin r) : D →ₗ[R] Graded U i :=
    { toFun d := Submodule.Quotient.mk ⟨f i d, hf i d⟩
      map_add' d d' := by
        rw [← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext (map_add (f i) d d'))
      map_smul' a d := by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        exact hsmul i a d }
  refine ⟨.ofBijective (LinearMap.pi φ) ⟨?_, fun u ↦ ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun d hd ↦ hinj d fun i hi ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero ((U i).comap (U (i + 1)).subtype)).1 (congrFun hd ⟨i, hi⟩)
  · choose v hv using fun i ↦ Submodule.Quotient.mk_surjective _ (u i)
    obtain ⟨d, hd⟩ := hsurj (fun i ↦ if h : i < r then (v ⟨i, h⟩ : M) else 0) fun i hi ↦ by
      rw [dif_pos hi]
      exact (v ⟨i, hi⟩).2
    refine ⟨d, funext fun i ↦ ?_⟩
    rw [← hv i, LinearMap.pi_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    have := hd i i.2
    rwa [dif_pos i.2] at this

end Modules

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] {Γ : Type*} [Monoid Γ]

/-- The module `kⁿ` over the monoid algebra of `Γ`, which acts by invertible matrices. -/
def MatrixModule (_ : Γ →* GL n k) : Type _ := n → k

variable {s : Γ →* GL n k}

instance : AddCommGroup (MatrixModule s) := inferInstanceAs (AddCommGroup (n → k))

noncomputable instance : Module k[Γ] (MatrixModule s) :=
  Module.compHom (n → k) (MonoidAlgebra.lift k (Module.End k (n → k)) Γ
    ((toLinAlgEquiv' : Matrix n n k ≃ₐ[k] _).toMonoidHom.comp
      ((Units.coeHom _).comp s))).toRingHom

theorem single_smul (γ : Γ) (a : k) (v : MatrixModule s) :
    (MonoidAlgebra.single γ a • v : MatrixModule s) =
      (a • ((s γ : Matrix n n k) *ᵥ v) : n → k) := by
  change MonoidAlgebra.lift k (Module.End k (n → k)) Γ _ (MonoidAlgebra.single γ a) v = _
  rw [MonoidAlgebra.lift_single]
  rfl

/-- A stable subspace is a submodule. -/
def toSubmodule (W : Submodule k (n → k)) (h : ∀ γ, ∀ v ∈ W, (s γ : Matrix n n k) *ᵥ v ∈ W) :
    Submodule k[Γ] (MatrixModule s) where
  carrier := (W : Set (n → k))
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' a v hv := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact (zero_smul k[Γ] v).symm ▸ W.zero_mem
    | add a b ha hb => exact (add_smul a b v).symm ▸ W.add_mem ha hb
    | single γ a => exact (single_smul γ a v).symm ▸ W.smul_mem a (h γ v hv)

/-- A submodule is a subspace. -/
def ofSubmodule (N : Submodule k[Γ] (MatrixModule s)) : Submodule k (n → k) where
  carrier := (N : Set (MatrixModule s))
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' a v hv := by
    have h := single_smul (s := s) 1 a v
    rw [map_one, Units.val_one, one_mulVec] at h
    exact h ▸ N.smul_mem (MonoidAlgebra.single 1 a) hv

theorem mulVec_mem (N : Submodule k[Γ] (MatrixModule s)) (γ : Γ) (v : MatrixModule s)
    (hv : v ∈ N) : (s γ : Matrix n n k) *ᵥ v ∈ ofSubmodule N := by
  have := N.smul_mem (MonoidAlgebra.single γ 1) hv
  rwa [single_smul, one_smul] at this

/-- Isomorphic representations are conjugate. -/
theorem exists_conj_of_linearEquiv {σ : Γ →* GL n k}
    (E : MatrixModule s ≃ₗ[k[Γ]] MatrixModule σ) : ∃ x : GL n k, ∀ γ, x * s γ * x⁻¹ = σ γ := by
  have hE (γ : Γ) (a : k) (v : MatrixModule s) :
      E (a • ((s γ : Matrix n n k) *ᵥ v) : n → k) =
        (a • ((σ γ : Matrix n n k) *ᵥ E v) : n → k) :=
    (congrArg E (single_smul γ a v)).symm.trans ((map_smul E _ v).trans (single_smul γ a (E v)))
  let e : (n → k) ≃ₗ[k] (n → k) :=
    { toFun := E
      invFun := E.symm
      map_add' := map_add E
      map_smul' := fun a v ↦ by
        have := hE 1 a v
        rw [map_one, map_one, Units.val_one] at this
        exact (congrArg (fun w : n → k ↦ E (a • w)) (one_mulVec v)).symm.trans
          (this.trans (congrArg (a • ·) (one_mulVec (E v))))
      left_inv := E.left_inv
      right_inv := E.right_inv }
  obtain ⟨x, hx⟩ := exists_mulVec_eq e
  refine ⟨x, fun γ ↦ mul_inv_eq_iff_eq_mul.2 (Units.ext (toLin'.injective (LinearMap.ext
    fun v ↦ ?_)))⟩
  have := hE γ 1 v
  rw [one_smul, one_smul] at this
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_mul, Units.val_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, hx, hx]
  exact this

/-- The part of a vector in the span of the basis vectors `g e_j` of rank `p j = i`. -/
def part (g : GL n k) (p : n → ℕ) (i : ℕ) : (n → k) →ₗ[k] (n → k) :=
  (g : Matrix n n k).mulVecLin ∘ₗ
    (LinearMap.pi fun j ↦ if p j = i then LinearMap.proj j else 0) ∘ₗ
      ((g⁻¹ : GL n k) : Matrix n n k).mulVecLin

theorem inv_mulVec_part (g : GL n k) (p : n → ℕ) (i : ℕ) (v : n → k) (j : n) :
    (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ part g p i v) j =
      if p j = i then (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v) j else 0 := by
  refine (congrFun (mulVec_mulVec _ _ _) j).trans ?_
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  by_cases h : p j = i <;> simp [h]

/-- Modulo the flag, the part of rank `i` is equivariant. -/
theorem part_mulVec_sub_mem (g x y : GL n k) {p : n → ℕ}
    (h : ((g⁻¹ * x * g : GL n k) : Matrix n n k).BlockTriangular p)
    (hy : ∀ i j, ((g⁻¹ * y * g : GL n k) : Matrix n n k) i j =
      if p i = p j then ((g⁻¹ * x * g : GL n k) : Matrix n n k) i j else 0) (i : ℕ) (v : n → k) :
    part g p i ((y : Matrix n n k) *ᵥ v) - (x : Matrix n n k) *ᵥ part g p i v ∈ flag g p i := by
  intro j hj
  rw [mulVec_sub, Pi.sub_apply, inv_mulVec_part, inv_mulVec_mulVec, inv_mulVec_mulVec, sub_eq_zero,
    funext (inv_mulVec_part g p i v), mulVec, mulVec, dotProduct, dotProduct]
  split_ifs with hji
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hy, hji, ite_mul, mul_ite, zero_mul, mul_zero]
    exact if_congr eq_comm rfl rfl
  · refine (Finset.sum_eq_zero fun l _ ↦ ?_).symm
    split_ifs with hl
    · rw [h (show p l < p j by lia), zero_mul]
    · rw [mul_zero]

/-- **The graded pieces.** Let `σ` be the diagonal part of `s` with respect to a flag that `s`
preserves. Then `σ` is the sum of the quotients of the flag. -/
theorem nonempty_equiv_graded_flag (σ : Γ →* GL n k) (g : GL n k) (p : n → ℕ) {r : ℕ}
    (hr : ∀ j, p j < r) (h : ∀ i, ∀ γ, ∀ v ∈ flag g p i, (s γ : Matrix n n k) *ᵥ v ∈ flag g p i)
    (hσ : ∀ γ i j, ((g⁻¹ * σ γ * g : GL n k) : Matrix n n k) i j =
      if p i = p j then ((g⁻¹ * s γ * g : GL n k) : Matrix n n k) i j else 0) :
    Nonempty (MatrixModule σ ≃ₗ[k[Γ]]
      ∀ i : Fin r, Graded (fun i ↦ toSubmodule (flag g p i) (h i)) i) := by
  let f (i : ℕ) : MatrixModule σ →+ MatrixModule s := (part g p i).toAddMonoidHom
  refine nonempty_equiv_graded (U := fun i ↦ toSubmodule (flag g p i) (h i)) f
    (fun i d j hj ↦ ?_) (fun i a d ↦ ?_) (fun d hd ↦ ?_) fun u hu ↦ ?_
  · refine (inv_mulVec_part g p i d j).trans (if_neg ?_)
    lia
  · induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [zero_smul, map_zero, zero_smul, sub_zero]
      exact zero_mem _
    | add a b ha hb =>
      rw [add_smul, map_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | single γ a =>
      have := (flag g p i).smul_mem a (part_mulVec_sub_mem g (s γ) (σ γ)
        ((blockTriangular_iff_flag g (s γ) p).2 fun i ↦ h i γ) (hσ γ) i d)
      rw [smul_sub, ← map_smul] at this
      rwa [single_smul, single_smul]
  · have h0 : d ∈ flag g p 0 := fun j _ ↦ by
      have := (inv_mulVec_part g p (p j) d j).symm.trans (hd (p j) (hr j) j le_rfl)
      rwa [if_pos rfl] at this
    rwa [flag_zero] at h0
  · let w (j : n) : k := (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ u (p j)) j
    have hw : ((g⁻¹ : GL n k) : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ w) = w := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    refine ⟨(g : Matrix n n k) *ᵥ w, fun i hi j hj ↦ ?_⟩
    refine (congrFun (mulVec_sub _ (part g p i ((g : Matrix n n k) *ᵥ w)) (u i)) j).trans ?_
    rw [Pi.sub_apply, inv_mulVec_part, hw]
    split_ifs with hji
    · rw [← hji, sub_self]
    · rw [zero_sub, neg_eq_zero]
      exact hu i hi j (by lia)

variable {Γ : Type*} [Group Γ] [IsAlgClosed k]

/-- The flag of a cocharacter whose parabolic subgroup is minimal among those that contain the image
of `s` is a composition series. -/
theorem covBy_of_minimal {s : Γ →* (⊤ : Subgroup (GL n k))}
    {c : Cocharacter (⊤ : Subgroup (GL n k))} (hs : s.range ≤ c.parabolic)
    (hmin : ∀ μ : Cocharacter (⊤ : Subgroup (GL n k)), s.range ≤ μ.parabolic →
      μ.parabolic ≤ c.parabolic → μ.parabolic = c.parabolic) {p : n → ℕ}
    (hp : ∀ i j, p i < p j ↔ c.weight j < c.weight i)
    (h : ∀ i, ∀ γ, ∀ v ∈ flag c.conj p i,
      (((Subgroup.subtype _).comp s γ : GL n k) : Matrix n n k) *ᵥ v ∈ flag c.conj p i) (j : n) :
    toSubmodule (flag c.conj p (p j)) (h _) ⋖ toSubmodule (flag c.conj p (p j + 1)) (h _) := by
  refine ⟨SetLike.lt_iff_le_and_exists.2 ⟨flag_mono _ _ (Nat.le_succ _),
    (c.conj : Matrix n n k) *ᵥ Pi.single j 1, fun l hl ↦ ?_, fun hj ↦ ?_⟩, fun N h1 h2 ↦ ?_⟩
  · rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      Pi.single_eq_of_ne]
    rintro rfl
    exact (Nat.lt_succ_self _).not_ge hl
  · have := hj j le_rfl
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      Pi.single_eq_same] at this
    exact one_ne_zero this
  · obtain h | h := eq_or_eq_of_minimal hs hmin hp (i := p j) (W := ofSubmodule N)
      (by rintro _ ⟨γ, rfl⟩ v hv; exact mulVec_mem N γ v hv) h1.le h2.le
    · exact h1.ne' (SetLike.ext fun v ↦ SetLike.ext_iff.1 h v)
    · exact h2.ne (SetLike.ext fun v ↦ SetLike.ext_iff.1 h v)

/-- **Uniqueness of the semisimplification.** Let `s` be a representation on `kⁿ`, and `c` and `c'`
cocharacters of `GL_n` whose parabolic subgroups are minimal among those that contain the image of
`s`. Then the diagonal parts `σ` and `σ'` of `s` for `c` and `c'` are conjugate. -/
theorem exists_conj_of_minimal (s σ σ' : Γ →* (⊤ : Subgroup (GL n k)))
    {c c' : Cocharacter (⊤ : Subgroup (GL n k))} (hs : s.range ≤ c.parabolic)
    (hs' : s.range ≤ c'.parabolic)
    (hmin : ∀ μ : Cocharacter (⊤ : Subgroup (GL n k)), s.range ≤ μ.parabolic →
      μ.parabolic ≤ c.parabolic → μ.parabolic = c.parabolic)
    (hmin' : ∀ μ : Cocharacter (⊤ : Subgroup (GL n k)), s.range ≤ μ.parabolic →
      μ.parabolic ≤ c'.parabolic → μ.parabolic = c'.parabolic)
    (hσ : ∀ γ i j, ((c.conj⁻¹ * σ γ * c.conj : GL n k) : Matrix n n k) i j =
      if c.weight i = c.weight j then
        ((c.conj⁻¹ * s γ * c.conj : GL n k) : Matrix n n k) i j else 0)
    (hσ' : ∀ γ i j, ((c'.conj⁻¹ * σ' γ * c'.conj : GL n k) : Matrix n n k) i j =
      if c'.weight i = c'.weight j then
        ((c'.conj⁻¹ * s γ * c'.conj : GL n k) : Matrix n n k) i j else 0) :
    ∃ x : (⊤ : Subgroup (GL n k)), ∀ γ, x * σ γ * x⁻¹ = σ' γ := by
  obtain ⟨r, p, hp, hr, hpr⟩ := exists_rank c.weight
  obtain ⟨r', p', hp', hr', hpr'⟩ := exists_rank c'.weight
  let ι := Subgroup.subtype (⊤ : Subgroup (GL n k))
  have h (i : ℕ) (γ : Γ) : ∀ v ∈ flag c.conj p i,
      ((ι.comp s γ : GL n k) : Matrix n n k) *ᵥ v ∈ flag c.conj p i :=
    (mem_parabolic_iff_flag c hp).1 (hs ⟨γ, rfl⟩) i
  have h' (i : ℕ) (γ : Γ) : ∀ v ∈ flag c'.conj p' i,
      ((ι.comp s γ : GL n k) : Matrix n n k) *ᵥ v ∈ flag c'.conj p' i :=
    (mem_parabolic_iff_flag c' hp').1 (hs' ⟨γ, rfl⟩) i
  have hw {b : n → ℤ} {q : n → ℕ} (hq : ∀ i j, q i < q j ↔ b j < b i) (i j : n) :
      b i = b j ↔ q i = q j := by
    have := hq i j
    have := hq j i
    lia
  obtain ⟨e⟩ := nonempty_equiv_graded_flag (ι.comp σ) c.conj p hr h
    fun γ i j ↦ (hσ γ i j).trans (if_congr (hw hp i j) rfl rfl)
  obtain ⟨e'⟩ := nonempty_equiv_graded_flag (ι.comp σ') c'.conj p' hr' h'
    fun γ i j ↦ (hσ' γ i j).trans (if_congr (hw hp' i j) rfl rfl)
  obtain ⟨f⟩ := nonempty_graded_equiv (U := fun i ↦ toSubmodule (flag c.conj p i) (h i)) (r := r)
    (U' := fun i ↦ toSubmodule (flag c'.conj p' i) (h' i)) (r' := r')
    (fun i hi ↦ by obtain ⟨j, rfl⟩ := hpr i hi; exact covBy_of_minimal hs hmin hp h j)
    (fun i hi ↦ by obtain ⟨j, rfl⟩ := hpr' i hi; exact covBy_of_minimal hs' hmin' hp' h' j)
    (SetLike.ext fun v ↦ SetLike.ext_iff.1 ((flag_zero _ p).trans (flag_zero _ p').symm) v)
    (SetLike.ext fun v ↦ SetLike.ext_iff.1 ((flag_eq_top _ hr).trans (flag_eq_top _ hr').symm) v)
  obtain ⟨x, hx⟩ := exists_conj_of_linearEquiv (e.trans (f.trans e'.symm))
  exact ⟨⟨x, trivial⟩, fun γ ↦ Subtype.ext (hx γ)⟩

end ComplementaryLemmas.Semisimplification
