import Canon.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet
import Canon.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "ℒ(" n ", " k ")" => (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩

namespace HT.Witnesses.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet

/-- The matrix of `f : α → β`, sending the basis vector `e_b` to `e_{f b}`. -/
def incl {α β : Type} [DecidableEq β] (f : α → β) : Matrix β α ℝ :=
  Matrix.of fun a b => if a = f b then 1 else 0

theorem incl_mul {α β γ : Type} [Fintype β] [DecidableEq β] [DecidableEq γ] (f : β → γ)
    (g : α → β) : incl f * incl g = incl (f ∘ g) := by
  ext a c
  simp [incl, Matrix.mul_apply]

theorem incl_id {α : Type} [DecidableEq α] : incl (id : α → α) = 1 := by
  ext a b
  simp [incl, Matrix.one_apply]

theorem incl_transpose_mul_self {α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) : (incl f)ᵀ * incl f = 1 := by
  ext b c
  simp only [incl, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hf.eq_iff, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

theorem incl_transpose_mul_disjoint {α α' β : Type} [Fintype β] [DecidableEq β] {f : α → β}
    {g : α' → β} (h : ∀ x y, f x ≠ g y) : (incl f)ᵀ * incl g = 0 := by
  ext b c
  simp [incl, Matrix.mul_apply, (h b c).symm]

theorem incl_equiv_mul {α β γ : Type} [Fintype α] [DecidableEq β] (f : α ≃ β)
    (M : Matrix α γ ℝ) : incl f * M = M.submatrix f.symm id := by
  ext a c
  simp only [incl, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (f.symm a)]
  · simp
  · intro y _ hy
    rw [if_neg]
    rintro rfl
    exact hy (f.symm_apply_apply y).symm
  · simp

section Stages

variable (K : Type) [Group K] [Fintype K] [DecidableEq K]

/-- `K` acting on `Fin n × K` by left translation of the second factor. -/
def act (n : ℕ) (g : K) : Fin n × K ≃ Fin n × K :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)

/-- The dimension `m · |K|` of the stage `ℝ[Fin m × K]`. -/
def dim (m : ℕ) : ℕ := Fintype.card (Fin m × K)

/-- The chosen ordering of the basis `Fin m × K` of the stage `m`. -/
noncomputable def eqv (m : ℕ) : Fin m × K ≃ Fin (dim K m) := Fintype.equivFin _

/-- The permutation matrix of `g` on the stage `m`. -/
noncomputable def repMat (m : ℕ) (g : K) : Matrix (Fin (dim K m)) (Fin (dim K m)) ℝ :=
  (incl (act K m g)).submatrix (eqv K m).symm (eqv K m).symm

theorem repMat_mem (m : ℕ) (g : K) : repMat K m g ∈ O(dim K m) := by
  rw [Matrix.mem_orthogonalGroup_iff', repMat, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, incl_transpose_mul_self (act K m g).injective,
    Matrix.submatrix_one_equiv]

/-- The `K`-representation `ℝ[Fin m × K]` (`m` copies of the regular representation). -/
noncomputable def rep (m : ℕ) : K →* O(dim K m) where
  toFun g := ⟨repMat K m g, repMat_mem K m g⟩
  map_one' := by
    apply Subtype.ext
    change repMat K m 1 = 1
    have h : (act K m 1 : Fin m × K → Fin m × K) = id := funext fun x => Prod.ext rfl (one_mul _)
    rw [repMat, h, incl_id, Matrix.submatrix_one_equiv]
  map_mul' g h := by
    apply Subtype.ext
    change repMat K m (g * h) = repMat K m g * repMat K m h
    have e : (act K m (g * h) : Fin m × K → Fin m × K) = act K m g ∘ act K m h :=
      funext fun x => Prod.ext rfl (mul_assoc _ _ _)
    rw [repMat, repMat, repMat, Matrix.submatrix_mul_equiv, incl_mul, e]

/-- The inclusion of `Fin m × K` into `Fin p × K`. -/
def stepFn {m p : ℕ} (h : m ≤ p) : Fin m × K → Fin p × K := Prod.map (Fin.castLE h) id

omit [Group K] [Fintype K] [DecidableEq K] in
theorem stepFn_injective {m p : ℕ} (h : m ≤ p) : Function.Injective (stepFn K h) :=
  (Fin.castLE_injective h).prodMap Function.injective_id

/-- The matrix of the inclusion of the stage `m` into the stage `p ≥ m`. -/
noncomputable def stepMat {m p : ℕ} (h : m ≤ p) : Matrix (Fin (dim K p)) (Fin (dim K m)) ℝ :=
  (incl (stepFn K h)).submatrix (eqv K p).symm (eqv K m).symm

omit [Group K] in
theorem stepMat_isometry {m p : ℕ} (h : m ≤ p) : (stepMat K h)ᵀ * stepMat K h = 1 := by
  rw [stepMat, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    incl_transpose_mul_self (stepFn_injective K h), Matrix.submatrix_one_equiv]

/-- The inclusion `ℝ[Fin m × K] → ℝ[Fin (m + 1) × K]`. -/
noncomputable def step (m : ℕ) : ℒ(dim K m, dim K (m + 1)) :=
  ⟨stepMat K (Nat.le_succ m), stepMat_isometry K _⟩

theorem step_comm (m : ℕ) (g : K) :
    (rep K (m + 1) g).1 * (step K m).1 = (step K m).1 * (rep K m g).1 := by
  change repMat K (m + 1) g * stepMat K _ = stepMat K _ * repMat K m g
  have e : (act K (m + 1) g : _ → _) ∘ stepFn K (Nat.le_succ m) =
      stepFn K (Nat.le_succ m) ∘ act K m g := funext fun _ => rfl
  rw [repMat, repMat, stepMat, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, incl_mul,
    incl_mul, e]

end Stages

/-- The standard inner product `∑ᵢ f i g i` of finitely supported functions. -/
noncomputable def ip {ι : Type} [DecidableEq ι] (f g : ι →₀ ℝ) : ℝ :=
  ∑ i ∈ f.support ∪ g.support, f i * g i

theorem ip_eq {ι : Type} [DecidableEq ι] {f g : ι →₀ ℝ} {s : Finset ι} (hf : f.support ⊆ s)
    (hg : g.support ⊆ s) : ip f g = ∑ i ∈ s, f i * g i := by
  refine Finset.sum_subset (Finset.union_subset hf hg) fun i _ hi => ?_
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hi
  rw [hi.1, zero_mul]

/-- The inner-product core of `ι →₀ ℝ`. -/
@[instance_reducible]
noncomputable def core (ι : Type) [DecidableEq ι] : InnerProductSpace.Core ℝ (ι →₀ ℝ) where
  inner := ip
  conj_inner_symm f g := by
    change (starRingEnd ℝ) (ip g f) = ip f g
    rw [conj_trivial, ip, ip, Finset.union_comm]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  re_inner_nonneg f := by
    rw [RCLike.re_to_real]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  add_left f f' g := by
    change ip (f + f') g = ip f g + ip f' g
    have h1 : f.support ⊆ f.support ∪ f'.support ∪ g.support :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have h2 : f'.support ⊆ f.support ∪ f'.support ∪ g.support :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have h3 : g.support ⊆ f.support ∪ f'.support ∪ g.support := Finset.subset_union_right
    rw [ip_eq (Finsupp.support_add.trans Finset.subset_union_left) h3, ip_eq h1 h3, ip_eq h2 h3,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.add_apply, add_mul]
  smul_left f g r := by
    change ip (r • f) g = (starRingEnd ℝ) r * ip f g
    rw [conj_trivial, ip_eq (Finsupp.support_smul.trans Finset.subset_union_left)
      Finset.subset_union_right, ip, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  definite f hf := by
    have h : ∀ i ∈ f.support ∪ f.support, f i * f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 hf
    ext i
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hi
    exact hi (mul_self_eq_zero.1 (h i (by simp [hi])))

section Space

variable (K : Type) [DecidableEq K]

/-- `ℝ[K]^∞`: the finitely supported functions `ℕ × K → ℝ`, with the standard inner product. -/
def Reg : Type := ℕ × K →₀ ℝ

noncomputable instance : AddCommGroup (Reg K) := inferInstanceAs (AddCommGroup (ℕ × K →₀ ℝ))

noncomputable instance : Module ℝ (Reg K) := inferInstanceAs (Module ℝ (ℕ × K →₀ ℝ))

noncomputable instance : InnerProductSpace.Core ℝ (Reg K) := core (ℕ × K)

noncomputable instance : NormedAddCommGroup (Reg K) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (Reg K) := InnerProductSpace.ofCore _

/-- The identification of `ℝ[K]^∞` with `ℕ × K →₀ ℝ`. -/
noncomputable def toF : Reg K ≃ₗ[ℝ] (ℕ × K →₀ ℝ) where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {K}

theorem inner_reg (x y : Reg K) : inner ℝ x y = ip (toF K x) (toF K y) := rfl

end Space

section Coordinates

variable {K : Type} [DecidableEq K]

/-- `∑ₐ y(a) e_{c(a)}`: the function with the values `y` at the points `c`. -/
noncomputable def embF {α : Type} [Fintype α] (c : α → ℕ × K) (y : α → ℝ) : ℕ × K →₀ ℝ :=
  ∑ a, Finsupp.single (c a) (y a)

/-- `embF c` as a linear map into `ℝ[K]^∞`. -/
noncomputable def emb {α : Type} [Fintype α] (c : α → ℕ × K) : (α → ℝ) →ₗ[ℝ] Reg K where
  toFun y := (toF K).symm (embF c y)
  map_add' y z := by simp [embF, Finset.sum_add_distrib, Finsupp.single_add]
  map_smul' r y := by
    change _ = r • _
    rw [← map_smul]
    congr 1
    simp only [embF, Finset.smul_sum, Finsupp.smul_single, Pi.smul_apply]

omit [DecidableEq K] in
theorem toF_emb {α : Type} [Fintype α] (c : α → ℕ × K) (y : α → ℝ) :
    toF K (emb c y) = embF c y :=
  (toF K).apply_symm_apply _

omit [DecidableEq K] in
theorem embF_incl_mulVec {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (c : β → ℕ × K)
    (f : α → β) (y : α → ℝ) : embF c (incl f *ᵥ y) = embF (c ∘ f) y := by
  simp only [embF, Matrix.mulVec, dotProduct, incl, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finsupp.single_finsetSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [apply_ite (Finsupp.single _)]

omit [DecidableEq K] in
theorem embF_comp_equiv {α β : Type} [Fintype α] [Fintype β] (c : β → ℕ × K) (y : β → ℝ)
    (e : α ≃ β) : embF (c ∘ e) (y ∘ e) = embF c y :=
  e.sum_comp fun b => Finsupp.single (c b) (y b)

omit [DecidableEq K] in
theorem embF_comp_symm {α β : Type} [Fintype α] [Fintype β] (c : α → ℕ × K) (y : β → ℝ)
    (e : α ≃ β) : embF (c ∘ e.symm) y = embF c (y ∘ e) := by
  rw [← embF_comp_equiv (c ∘ e.symm) y e]
  congr 1
  funext a
  simp

omit [DecidableEq K] in
theorem equivMapDomain_embF {α : Type} [Fintype α] (σ : ℕ × K ≃ ℕ × K) (c : α → ℕ × K)
    (y : α → ℝ) : (embF c y).equivMapDomain σ = embF (σ ∘ c) y := by
  simp [embF, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum]

theorem embF_apply {α : Type} [Fintype α] {c : α → ℕ × K} (hc : Function.Injective c)
    (y : α → ℝ) (a : α) : embF c y (c a) = y a := by
  simp only [embF, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => if_neg (hc.ne hb)) (by simp)]
  exact if_pos rfl

theorem embF_apply_of_notMem {α : Type} [Fintype α] {c : α → ℕ × K} (y : α → ℝ) {p : ℕ × K}
    (hp : p ∉ Set.range c) : embF c y p = 0 := by
  simp only [embF, Finsupp.finsetSum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun a _ => if_neg fun h => hp ⟨a, h⟩

theorem support_embF {α : Type} [Fintype α] (c : α → ℕ × K) (y : α → ℝ) :
    (embF c y).support ⊆ Finset.univ.image c := fun p hp => by
  by_contra h
  refine Finsupp.mem_support_iff.1 hp (embF_apply_of_notMem y ?_)
  rintro ⟨a, rfl⟩
  exact h (Finset.mem_image_of_mem c (Finset.mem_univ a))

theorem ip_embF {α : Type} [Fintype α] {c : α → ℕ × K} (hc : Function.Injective c)
    (y z : α → ℝ) : ip (embF c y) (embF c z) = ∑ a, y a * z a := by
  rw [ip_eq (support_embF c y) (support_embF c z), Finset.sum_image fun a _ b _ h => hc h]
  simp [embF_apply hc]

theorem ip_mapDomain {s : ℕ × K → ℕ × K} (hs : Function.Injective s) (f g : ℕ × K →₀ ℝ) :
    ip (f.mapDomain s) (g.mapDomain s) = ip f g := by
  rw [ip_eq (s := (f.support ∪ g.support).image s)
    (Finsupp.mapDomain_support.trans (Finset.image_subset_image Finset.subset_union_left))
    (Finsupp.mapDomain_support.trans (Finset.image_subset_image Finset.subset_union_right)),
    Finset.sum_image fun _ _ _ _ h => hs h, ip]
  simp [Finsupp.mapDomain_apply hs]

theorem ip_equivMapDomain (e : ℕ × K ≃ ℕ × K) (f g : ℕ × K →₀ ℝ) :
    ip (f.equivMapDomain e) (g.equivMapDomain e) = ip f g := by
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
  exact ip_mapDomain e.injective f g

theorem ip_eq_zero {f g : ℕ × K →₀ ℝ} (h : ∀ p, f p = 0 ∨ g p = 0) : ip f g = 0 :=
  Finset.sum_eq_zero fun p _ => (h p).elim (fun h => by rw [h, zero_mul])
    fun h => by rw [h, mul_zero]

omit [DecidableEq K] in
/-- A finitely supported function lives on finitely many `ℕ`-coordinates. -/
theorem exists_bound (f : ℕ × K →₀ ℝ) :
    ∃ N, f ∈ Finsupp.supported ℝ ℝ {p : ℕ × K | p.1 < N} :=
  ⟨f.support.sup fun p => p.1 + 1, (Finsupp.mem_supported _ _).2 fun _ hp =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := fun p : ℕ × K => p.1 + 1) hp)⟩

omit [DecidableEq K] in
/-- So does a finite-dimensional subspace of `ℝ[K]^∞`. -/
theorem exists_bound_submodule (W : Submodule ℝ (Reg K)) [FiniteDimensional ℝ W] :
    ∃ N, ∀ w ∈ W, toF K w ∈ Finsupp.supported ℝ ℝ {p : ℕ × K | p.1 < N} := by
  let b := Module.finBasis ℝ W
  choose N hN using fun j => exists_bound (toF K (b j))
  refine ⟨∑ j, N j, fun w hw => ?_⟩
  have hw' : w = ∑ j, (b.repr ⟨w, hw⟩ j) • (b j : Reg K) := by
    have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [hw', map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Finsupp.supported_mono (s := {p : ℕ × K | p.1 < N j})
    (t := {p : ℕ × K | p.1 < ∑ j, N j}) (fun p hp => ?_) (hN j))
  exact lt_of_lt_of_le (show p.1 < N j from hp)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

end Coordinates

section Universe

variable (K : Type) [Group K] [Fintype K] [DecidableEq K]

/-- `K` acting on `ℕ × K` by left translation of the second factor. -/
def idxAct (g : K) : ℕ × K ≃ ℕ × K := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)

/-- The permutation of coordinates by `g`, an isometry of `ℝ[K]^∞`. -/
noncomputable def regActFun (g : K) : Reg K ≃ₗᵢ[ℝ] Reg K :=
  (toF K ≪≫ₗ Finsupp.domLCongr (idxAct K g) ≪≫ₗ (toF K).symm).isometryOfInner fun f f' =>
    ip_equivMapDomain (idxAct K g) (toF K f) (toF K f')

omit [Fintype K] in
theorem toF_regActFun (g : K) (f : Reg K) :
    toF K (regActFun K g f) = (toF K f).equivMapDomain (idxAct K g) :=
  rfl

/-- The action of `K` on `ℝ[K]^∞`, permuting the copies of the regular representation. -/
noncomputable def regAct : K →* (Reg K ≃ₗᵢ[ℝ] Reg K) where
  toFun := regActFun K
  map_one' := LinearIsometryEquiv.ext fun f => (toF K).injective <| by
    rw [toF_regActFun]
    ext p
    rw [Finsupp.equivMapDomain_apply]
    simp only [idxAct, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
      Equiv.coe_refl, Equiv.mulLeft_symm, Equiv.coe_mulLeft, Prod.map, id, inv_one, one_mul]
    rfl
  map_mul' g h := LinearIsometryEquiv.ext fun f => (toF K).injective <| by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, toF_regActFun, toF_regActFun,
      toF_regActFun]
    ext p
    simp only [Finsupp.equivMapDomain_apply, idxAct, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.coe_refl, Equiv.mulLeft_symm, Equiv.coe_mulLeft, Prod.map, id,
      mul_inv_rev, mul_assoc]

omit [Fintype K] in
theorem toF_regAct (g : K) (f : Reg K) :
    toF K (regAct K g f) = (toF K f).equivMapDomain (idxAct K g) :=
  rfl

/-- The coordinates `(i, k) ↦ (i, k)` of `Fin m × K` in `ℕ × K`. -/
def crd (m : ℕ) (p : Fin m × K) : ℕ × K := (p.1.val, p.2)

omit [Group K] [Fintype K] [DecidableEq K] in
theorem crd_injective (m : ℕ) : Function.Injective (crd K m) := fun _ _ h => by
  simp only [crd, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

/-- The inclusion of the stage `ℝ[Fin m × K]` into `ℝ[K]^∞`. -/
noncomputable def stageIncl (m : ℕ) : EuclideanSpace ℝ (Fin (dim K m)) →ₗᵢ[ℝ] Reg K :=
  ((emb (crd K m ∘ (eqv K m).symm)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin (dim K m) → ℝ)).toLinearMap).isometryOfInner fun x y => by
    simp only [LinearMap.comp_apply, inner_reg, toF_emb, LinearEquiv.coe_coe,
      WithLp.linearEquiv_apply]
    rw [ip_embF ((crd_injective K m).comp (eqv K m).symm.injective)]
    simp [PiLp.inner_apply, mul_comm]

omit [Group K] in
theorem toF_stageIncl (m : ℕ) (x : EuclideanSpace ℝ (Fin (dim K m))) :
    toF K (stageIncl K m x) = embF (crd K m ∘ (eqv K m).symm) x.ofLp :=
  toF_emb _ _

theorem stageIncl_rep (m : ℕ) (g : K) (x : EuclideanSpace ℝ (Fin (dim K m))) :
    stageIncl K m (Matrix.toEuclideanLin (rep K m g).1 x) = regAct K g (stageIncl K m x) := by
  apply (toF K).injective
  rw [toF_stageIncl, toF_regAct, toF_stageIncl, equivMapDomain_embF]
  change embF _ (repMat K m g *ᵥ x.ofLp) = _
  rw [repMat, Matrix.submatrix_mulVec_equiv, embF_comp_equiv, embF_incl_mulVec, Equiv.symm_symm,
    ← Function.comp_assoc, embF_comp_symm]
  rfl

omit [Group K] in
theorem stageIncl_step (m : ℕ) (x : EuclideanSpace ℝ (Fin (dim K m))) :
    stageIncl K (m + 1) (Matrix.toEuclideanLin (step K m).1 x) = stageIncl K m x := by
  apply (toF K).injective
  rw [toF_stageIncl, toF_stageIncl]
  change embF _ (stepMat K _ *ᵥ x.ofLp) = _
  rw [stepMat, Matrix.submatrix_mulVec_equiv, embF_comp_equiv, embF_incl_mulVec, Equiv.symm_symm,
    embF_comp_symm]
  rfl

omit [Group K] in
theorem mem_range_stageIncl {N : ℕ} {u : Reg K}
    (hu : toF K u ∈ Finsupp.supported ℝ ℝ {p : ℕ × K | p.1 < N}) :
    ∃ x, stageIncl K N x = u := by
  refine ⟨WithLp.toLp 2 fun j => toF K u (crd K N ((eqv K N).symm j)), (toF K).injective ?_⟩
  rw [toF_stageIncl]
  ext p
  by_cases hp : p.1 < N
  · have e : p = (crd K N ∘ (eqv K N).symm) (eqv K N (⟨p.1, hp⟩, p.2)) := by simp [crd]
    conv_lhs => rw [e]
    rw [embF_apply ((crd_injective K N).comp (eqv K N).symm.injective)]
    simp [crd]
  · rw [embF_apply_of_notMem]
    · symm
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hp ((Finsupp.mem_supported _ _).1 hu h)
    · rintro ⟨j, rfl⟩
      exact hp ((eqv K N).symm j).1.isLt

/-- The shift `(n, k) ↦ (n + N, k)` of coordinates. -/
def sh (N : ℕ) (p : ℕ × K) : ℕ × K := (p.1 + N, p.2)

omit [Group K] [Fintype K] [DecidableEq K] in
theorem sh_injective (N : ℕ) : Function.Injective (sh K N) := fun _ _ h => by
  simp only [sh, Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_right_cancel h.1) h.2

/-- The shift isometry of `ℝ[K]^∞`, onto the coordinates `≥ N`. -/
noncomputable def shift (N : ℕ) : Reg K →ₗᵢ[ℝ] Reg K :=
  ((toF K).symm.toLinearMap ∘ₗ Finsupp.lmapDomain ℝ ℝ (sh K N) ∘ₗ
    (toF K).toLinearMap).isometryOfInner fun _ _ => ip_mapDomain (sh_injective K N) _ _

omit [Group K] [Fintype K] in
theorem toF_shift (N : ℕ) (f : Reg K) : toF K (shift K N f) = (toF K f).mapDomain (sh K N) :=
  rfl

omit [Fintype K] in
theorem shift_regAct (N : ℕ) (g : K) (f : Reg K) :
    shift K N (regAct K g f) = regAct K g (shift K N f) := by
  apply (toF K).injective
  rw [toF_shift, toF_regAct, toF_regAct, toF_shift, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- The vector `∑ₖ e_{(0, k)}`, fixed by `K`. -/
def zeroCrd (k : K) : ℕ × K := (0, k)

variable [TopologicalSpace K] [DiscreteTopology K]

/-- The `K`-universe `ℝ[K]^∞ = ⨁_ℕ ℝ[K]` of a finite discrete group `K`. -/
noncomputable def regUniverse : CoordinateFree.GUniverse K (Reg K) where
  act := regAct K
  continuous_act _ := continuous_of_discreteTopology
  isUniverse := ⟨by rw [LinearEquiv.rank_eq (toF K), rank_finsupp_self', Cardinal.mk_eq_aleph0]⟩
  exists_invariant_le W hW := by
    obtain ⟨N, hN⟩ := exists_bound_submodule W
    refine ⟨LinearMap.range (stageIncl K N).toLinearMap, inferInstance, ?_, fun w hw => ?_⟩
    · rintro g _ ⟨x, rfl⟩
      exact ⟨Matrix.toEuclideanLin (rep K N g).1 x, stageIncl_rep K N g x⟩
    · obtain ⟨x, hx⟩ := mem_range_stageIncl K (hN w hw)
      exact ⟨x, hx⟩
  exists_fixed := by
    refine ⟨emb (zeroCrd K) fun _ => 1, fun h => ?_, fun g => (toF K).injective ?_⟩
    · have := congrArg (fun u => toF K u (zeroCrd K 1)) h
      simp only [toF_emb, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      rw [embF_apply (fun _ _ h => congrArg Prod.snd h)] at this
      exact one_ne_zero this
    · simp only [toF_regAct, toF_emb]
      rw [equivMapDomain_embF]
      exact embF_comp_equiv (zeroCrd K) (fun _ => 1) (Equiv.mulLeft g)
  exists_copy V W _ hW _ := by
    obtain ⟨N, hN⟩ := exists_bound_submodule W
    refine ⟨(shift K N).comp V.subtypeₗᵢ, fun g v v' h => ?_, fun v => ?_⟩
    · change shift K N v' = regAct K g (shift K N v)
      rw [h]
      exact shift_regAct K N g v
    · refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
      rw [inner_reg]
      refine ip_eq_zero fun p => ?_
      by_cases hp : p.1 < N
      · right
        change (toF K v).mapDomain (sh K N) p = 0
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨q, rfl⟩
        exact absurd hp (by simp [sh])
      · left
        rw [← Finsupp.notMem_support_iff]
        exact fun h => hp ((Finsupp.mem_supported _ _).1 (hN w hw) h)

theorem isComplete_regUniverse : (regUniverse K).IsComplete := by
  intro V _ _ _ ρ _
  let d := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  let s : ℝ := (√(Fintype.card K : ℝ))⁻¹
  let L : V →ₗ[ℝ] (Fin d × K → ℝ) :=
    { toFun := fun v q => s * b.repr (ρ q.2⁻¹ v) q.1
      map_add' := fun u v => by funext q; simp [mul_add]
      map_smul' := fun r v => by funext q; simp; ring }
  have key : ∀ (k : K) (u v : V),
      ∑ i, b.repr (ρ k⁻¹ u) i * b.repr (ρ k⁻¹ v) i = inner ℝ u v := fun k u v => by
    rw [← (ρ k⁻¹).inner_map_map u v, ← b.repr.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hc : s * s * Fintype.card K = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨((emb (crd K d)) ∘ₗ L).isometryOfInner fun u v => ?_, fun g v => ?_⟩
  · simp only [LinearMap.comp_apply, inner_reg, toF_emb]
    rw [ip_embF (crd_injective K d), Fintype.sum_prod_type_right]
    change ∑ k, ∑ i, s * b.repr (ρ k⁻¹ u) i * (s * b.repr (ρ k⁻¹ v) i) = inner ℝ u v
    simp_rw [mul_mul_mul_comm s _ s _, ← Finset.mul_sum, key, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    linear_combination inner ℝ u v * hc
  · apply (toF K).injective
    simp only [LinearMap.coe_isometryOfInner, LinearMap.comp_apply]
    change embF _ _ = toF K (regAct K g (emb _ _))
    rw [toF_regAct, toF_emb, equivMapDomain_embF]
    let σ : Fin d × K ≃ Fin d × K := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)
    rw [show idxAct K g ∘ crd K d = crd K d ∘ σ.symm.symm from funext fun _ => rfl,
      embF_comp_symm]
    congr 1
    funext q
    change s * b.repr (ρ q.2⁻¹ (ρ g v)) q.1 = s * b.repr (ρ (g⁻¹ * q.2)⁻¹ v) q.1
    rw [mul_inv_rev, inv_inv, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- The complete `K`-universe `ℝ[K]^∞` in coordinates: stages `ℝ[Fin m × K]`, the inclusions
`Fin m × K ⊆ ℕ × K`. -/
noncomputable def regCompleteUniverse : OrthogonalSpace.CompleteUniverse (regUniverse K) where
  isComplete := isComplete_regUniverse K
  dim := dim K
  rep := rep K
  continuous_rep _ := continuous_of_discreteTopology
  step := step K
  step_comm := step_comm K
  incl := stageIncl K
  incl_rep := stageIncl_rep K
  incl_step := stageIncl_step K
  exhaustive u := by
    obtain ⟨N, hN⟩ := exists_bound (toF K u)
    obtain ⟨x, hx⟩ := mem_range_stageIncl K hN
    exact ⟨N, x, hx⟩

end Universe

section Lines

open Matrix

/-- `P = v vᵀ` for a unit vector `v`: `P` is the orthogonal projection onto a line. -/
def IsLine {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ vecMulVec v v = P

theorem conj_vecMulVec {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    A * vecMulVec v v * Aᵀ = vecMulVec (A *ᵥ v) (A *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem dotProduct_mulVec_isometry {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℝ} (hA : Aᵀ * A = 1)
    (v w : Fin n → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]

theorem isLine_conj {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℝ} (hA : Aᵀ * A = 1)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsLine P) : IsLine (A * P * Aᵀ) := by
  obtain ⟨v, hv, rfl⟩ := hP
  exact ⟨A *ᵥ v, (dotProduct_mulVec_isometry hA v v).trans hv, (conj_vecMulVec A v).symm⟩

/-- `tr(ρ' A P Aᵀ) = tr(ρ P)` for an isometry `A` intertwining `ρ` and `ρ'`. -/
theorem trace_conj {n k : ℕ} {A : Matrix (Fin k) (Fin n) ℝ} (hA : Aᵀ * A = 1)
    {ρ : Matrix (Fin n) (Fin n) ℝ} {ρ' : Matrix (Fin k) (Fin k) ℝ} (h : ρ' * A = A * ρ)
    (P : Matrix (Fin n) (Fin n) ℝ) : (ρ' * (A * P * Aᵀ)).trace = (ρ * P).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA, Matrix.one_mul]

/-- The space `P(ℝⁿ) = L(ℝ_σ, ℝⁿ)/C₂` of lines in `ℝⁿ`. -/
def lineSpace (n : ℕ) : TopCat.{0} := TopCat.of {P : Matrix (Fin n) (Fin n) ℝ // IsLine P}

/-- `Y(A)(P) = A P Aᵀ`, the image line. -/
def lineMap {n k : CoordLinearIsometryCat} (A : n ⟶ k) : lineSpace n.dim ⟶ lineSpace k.dim :=
  TopCat.ofHom ⟨fun P => ⟨A.1 * P.1 * A.1ᵀ, isLine_conj A.2 P.2⟩,
    ((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
      continuous_const).subtype_mk _⟩

theorem continuous_lineMap (n k : CoordLinearIsometryCat) :
    Continuous fun p : (n ⟶ k) × lineSpace n.dim => (lineMap p.1).hom p.2 := by
  apply continuous_induced_rng.2
  change Continuous fun p : (n ⟶ k) × lineSpace n.dim => p.1.1 * p.2.1 * p.1.1ᵀ
  have h1 : Continuous fun p : (n ⟶ k) × lineSpace n.dim => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : (n ⟶ k) × lineSpace n.dim => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact (h1.matrix_mul h2).matrix_mul h1.matrix_transpose

/-- The global classifying space `B_gl C₂ = L_{C₂,σ}`, `ℝⁿ ↦ P(ℝⁿ)`, `A ↦ (P ↦ A P Aᵀ)`. -/
def lines : OrthogonalSpace.{0} :=
  ⟨{ obj n := lineSpace n.dim
     map A := lineMap A
     map_id n := TopCat.ext fun P => Subtype.ext (by
       change (1 : Matrix _ _ ℝ) * P.1 * 1ᵀ = P.1
       rw [transpose_one, Matrix.one_mul, Matrix.mul_one])
     map_comp f g := TopCat.ext fun P => Subtype.ext (by
       change (g.1 * f.1) * P.1 * (g.1 * f.1)ᵀ = g.1 * (f.1 * P.1 * f.1ᵀ) * g.1ᵀ
       rw [transpose_mul]; simp only [Matrix.mul_assoc]) },
    continuous_lineMap⟩

/-- A `Q`-invariant line `ℝ v`, `Q` orthogonal: `Q v = c v` with `c = tr(Q v vᵀ)`, `c² = 1`. -/
theorem mulVec_of_fixed {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (h : Q * vecMulVec v v * Qᵀ = vecMulVec v v) :
    (Q * vecMulVec v v).trace ^ 2 = 1 ∧ Q *ᵥ v = (Q * vecMulVec v v).trace • v := by
  rw [conj_vecMulVec] at h
  rw [mul_vecMulVec, trace_vecMulVec]
  have hw : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 1 := (dotProduct_mulVec_isometry hQ v v).trans hv
  have h1 : ((Q *ᵥ v) ⬝ᵥ v) • (Q *ᵥ v) = v := by
    have := congrArg (· *ᵥ v) h
    simpa only [vecMulVec_mulVec, hv, op_smul_eq_smul, one_smul] using this
  have ha : ((Q *ᵥ v) ⬝ᵥ v) ^ 2 = 1 := by
    have := congrArg (fun x => x ⬝ᵥ x) h1
    simp only [smul_dotProduct, dotProduct_smul, hw, hv, smul_eq_mul] at this
    linear_combination this
  refine ⟨ha, ?_⟩
  calc Q *ᵥ v = (((Q *ᵥ v) ⬝ᵥ v) * ((Q *ᵥ v) ⬝ᵥ v)) • (Q *ᵥ v) := by rw [← sq, ha, one_smul]
    _ = ((Q *ᵥ v) ⬝ᵥ v) • v := by rw [← smul_smul, h1]

end Lines

section Character

open Matrix Limits

local notation "CU" => _root_.OrthogonalSpace.CompleteUniverse

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}

/-- The diagram `m ↦ π₀(P(ℝ^{d_m})^K)` of `π₀^K(B_gl C₂)`. -/
abbrev lineDiagram (U : CU 𝒰) : ℕ ⥤ Type :=
  U.stages.obj lines ⋙ GSpaceCat.fixedPoints Set.univ ⋙ TopCat.zerothHomotopy

/-- The `K`-fixed lines of the `m`th stage. -/
abbrev FixedLine (U : CU 𝒰) (m : ℕ) : TopCat.{0} :=
  (GSpaceCat.fixedPoints Set.univ).obj ((U.stages.obj lines).obj m)

theorem fixedLine_fixed (U : CU 𝒰) (m : ℕ) (y : FixedLine U m) (g : K) :
    (U.rep m g).1 * y.1.1 * (U.rep m g).1ᵀ = y.1.1 :=
  congrArg Subtype.val (y.2 g trivial)

theorem rep_isometry (U : CU 𝒰) (m : ℕ) (g : K) :
    (U.rep m g).1ᵀ * (U.rep m g).1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).1 (U.rep m g).2

/-- The character `χ_y(g) = tr(ρ(g) P)` by which `K` acts on the fixed line `y = P`. -/
def character (U : CU 𝒰) (m : ℕ) (y : FixedLine U m) (g : K) : ℝ :=
  ((U.rep m g).1 * y.1.1).trace

theorem character_spec (U : CU 𝒰) (m : ℕ) (y : FixedLine U m) {v : Fin (U.dim m) → ℝ}
    (hv : v ⬝ᵥ v = 1) (hP : vecMulVec v v = y.1.1) (g : K) :
    character U m y g ^ 2 = 1 ∧ (U.rep m g).1 *ᵥ v = character U m y g • v := by
  have h := fixedLine_fixed U m y g
  rw [← hP] at h
  have := mulVec_of_fixed (rep_isometry U m g) hv h
  rwa [hP] at this

theorem character_sq (U : CU 𝒰) (m : ℕ) (y : FixedLine U m) (g : K) :
    character U m y g ^ 2 = 1 := by
  obtain ⟨v, hv, hP⟩ := y.1.2
  exact (character_spec U m y hv hP g).1

/-- The character is constant along paths of fixed lines (it takes the values `±1`). -/
theorem character_eq_of_path (U : CU 𝒰) (m : ℕ) {y y' : FixedLine U m}
    (p : Path y y') : character U m y = character U m y' := by
  funext g
  have h1 : Continuous fun y : FixedLine U m => (y.1 : lineSpace (U.dim m)) :=
    continuous_subtype_val
  have h2 : Continuous fun P : lineSpace (U.dim m) => P.1 := continuous_subtype_val
  have hv : Continuous fun y : FixedLine U m => y.1.1 := h2.comp h1
  have hc : Continuous fun t => character U m (p t) g :=
    (continuous_const.matrix_mul (hv.comp p.continuous)).matrix_trace
  rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hc.continuousOn
    (fun t _ => character_sq U m (p t) g) with h | h
  · have h0 := h (Set.mem_univ 0)
    have h1 := h (Set.mem_univ 1)
    simp only [Path.source, Path.target, Pi.one_apply] at h0 h1
    rw [h0, h1]
  · have h0 := h (Set.mem_univ 0)
    have h1 := h (Set.mem_univ 1)
    simp only [Path.source, Path.target, Pi.neg_apply, Pi.one_apply] at h0 h1
    rw [h0, h1]

/-- The stagewise character map `π₀(P(ℝ^{d_m})^K) → (K → ℝ)`. -/
def characterApp (U : CU 𝒰) (m : ℕ) : (lineDiagram U).obj m ⟶ (K → ℝ) :=
  TypeCat.ofHom (ZerothHomotopy.lift (character U m) fun _ _ p => character_eq_of_path U m p)

/-- The cocone of the stagewise character maps. -/
def characterCocone (U : CU 𝒰) : Cocone (lineDiagram U) :=
  ⟨K → ℝ, NatTrans.ofSequence (characterApp U) fun m => by
    rw [Functor.comp_map, Functor.comp_map,
      _root_.OrthogonalSpace.EquivariantHomotopySet.Sanity.stages_map_succ]
    exact ConcreteCategory.hom_ext _ _ fun a => by
      obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective a
      funext g
      exact trace_conj (U.step m).2 (U.step_comm m g) y.1.1⟩

/-- The character map `χ : π₀^K(B_gl C₂) → (K → ℝ)`, `[P] ↦ (g ↦ tr(ρ(g) P))`. -/
noncomputable def characterMap (U : CU 𝒰) : _root_.OrthogonalSpace.PiZero U lines ⟶ (K → ℝ) :=
  colimit.desc _ (characterCocone U)

theorem characterMap_iota (U : CU 𝒰) (m : ℕ) (y : FixedLine U m) :
    characterMap U (colimit.ι (lineDiagram U) m (ZerothHomotopy.mk y)) = character U m y :=
  ConcreteCategory.congr_hom (colimit.ι_desc (characterCocone U) m) (ZerothHomotopy.mk y)

/-- `w(t) = (1 - t) v + t v'`. -/
def segVec {n : ℕ} (v v' : Fin n → ℝ) (t : ℝ) : Fin n → ℝ := (1 - t) • v + t • v'

/-- The line `ℝ w(t)`, as the projection `(w ⬝ w)⁻¹ w wᵀ`. -/
noncomputable def segLine {n : ℕ} (v v' : Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (segVec v v' t ⬝ᵥ segVec v v' t)⁻¹ • vecMulVec (segVec v v' t) (segVec v v' t)

theorem segVec_dot_pos {n : ℕ} {v v' : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1)
    (h : 0 ≤ v ⬝ᵥ v') (t : unitInterval) : 0 < segVec v v' t ⬝ᵥ segVec v v' t := by
  have e : segVec v v' t ⬝ᵥ segVec v v' t =
      (1 - t) ^ 2 + (t : ℝ) ^ 2 + 2 * ((1 - t) * t) * (v ⬝ᵥ v') := by
    simp only [segVec, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hv, hv', dotProduct_comm v' v]
    ring
  rw [e]
  have h0 := t.2.1
  have h1 := t.2.2
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0) h]

theorem isLine_smul {n : ℕ} {w : Fin n → ℝ} (hw : 0 < w ⬝ᵥ w) :
    IsLine ((w ⬝ᵥ w)⁻¹ • vecMulVec w w) := by
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  · rw [smul_vecMulVec, vecMulVec_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hw.le]

theorem segLine_fixed {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : c ^ 2 = 1)
    {v v' : Fin n → ℝ} (h : Q *ᵥ v = c • v) (h' : Q *ᵥ v' = c • v') (t : ℝ) :
    Q * segLine v v' t * Qᵀ = segLine v v' t := by
  have hw : Q *ᵥ segVec v v' t = c • segVec v v' t := by
    simp only [segVec, mulVec_add, mulVec_smul, h, h', smul_add, smul_comm c]
  rw [segLine, Matrix.mul_smul, Matrix.smul_mul, conj_vecMulVec, hw, smul_vecMulVec,
    vecMulVec_smul, smul_smul c c, ← sq, hc, one_smul]

theorem continuous_segLine {n : ℕ} {v v' : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1)
    (h : 0 ≤ v ⬝ᵥ v') : Continuous fun t : unitInterval => segLine v v' t := by
  have hw : Continuous fun t : unitInterval => segVec v v' t :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  exact ((hw.dotProduct hw).inv₀ fun t => (segVec_dot_pos hv hv' h t).ne').smul
    (hw.matrix_vecMulVec hw)

theorem segLine_zero {n : ℕ} {v v' : Fin n → ℝ} (hv : v ⬝ᵥ v = 1) :
    segLine v v' 0 = vecMulVec v v := by
  simp [segLine, segVec, hv]

theorem segLine_one {n : ℕ} {v v' : Fin n → ℝ} (hv' : v' ⬝ᵥ v' = 1) :
    segLine v v' 1 = vecMulVec v' v' := by
  simp [segLine, segVec, hv']

/-- Two fixed lines `ℝ v`, `ℝ v'` with `v ⬝ v' ≥ 0` and the same character are joined by the
segment of fixed lines `ℝ((1 - t) v + t v')`. -/
theorem mk_eq_of_vec (U : CU 𝒰) (m : ℕ) {y z : FixedLine U m} {v v' : Fin (U.dim m) → ℝ}
    (hv : v ⬝ᵥ v = 1) (hv' : v' ⬝ᵥ v' = 1) (hy : vecMulVec v v = y.1.1)
    (hz : vecMulVec v' v' = z.1.1) (h : 0 ≤ v ⬝ᵥ v')
    (hc : ∀ g, (U.rep m g).1 *ᵥ v' = character U m y g • v') :
    ZerothHomotopy.mk y = ZerothHomotopy.mk z := by
  have hl : ∀ t : unitInterval, IsLine (segLine v v' t) := fun t =>
    isLine_smul (segVec_dot_pos hv hv' h t)
  let γ : unitInterval → FixedLine U m := fun t => ⟨⟨segLine v v' t, hl t⟩, fun g _ =>
    Subtype.ext (segLine_fixed (character_sq U m y g) (character_spec U m y hv hy g).2 (hc g) t)⟩
  have hγ : Continuous γ := by
    have h1 : Continuous fun t => ((γ t).1 : lineSpace (U.dim m)) :=
      continuous_induced_rng.2 (continuous_segLine hv hv' h)
    exact continuous_induced_rng.2 h1
  exact ZerothHomotopy.sound
    { toFun := γ
      continuous_toFun := hγ
      source' := Subtype.ext (Subtype.ext ((segLine_zero hv).trans hy))
      target' := Subtype.ext (Subtype.ext ((segLine_one hv').trans hz)) }

/-- Fixed lines with the same character define the same class in the `ZerothHomotopy` of the
fixed lines. -/
theorem mk_eq_of_character_eq (U : CU 𝒰) (m : ℕ) {y z : FixedLine U m}
    (h : character U m y = character U m z) : ZerothHomotopy.mk y = ZerothHomotopy.mk z := by
  obtain ⟨v, hv, hy⟩ := y.1.2
  obtain ⟨v', hv', hz⟩ := z.1.2
  have hc : ∀ g, (U.rep m g).1 *ᵥ v' = character U m y g • v' := fun g => by
    rw [h]; exact (character_spec U m z hv' hz g).2
  by_cases hs : 0 ≤ v ⬝ᵥ v'
  · exact mk_eq_of_vec U m hv hv' hy hz hs hc
  · refine mk_eq_of_vec U m (v' := -v') hv (by rw [neg_dotProduct, dotProduct_neg, neg_neg, hv'])
      hy (by rw [neg_vecMulVec, vecMulVec_neg, neg_neg, hz]) (by rw [dotProduct_neg]; linarith)
      fun g => by rw [mulVec_neg, hc g, smul_neg]

/-- `χ : π₀^K(B_gl C₂) → (K → ℝ)` is injective. -/
theorem characterMap_injective (U : CU 𝒰) : Function.Injective (characterMap U) := by
  intro a b h
  obtain ⟨m, a, rfl⟩ := Types.jointly_surjective' a
  obtain ⟨k, b, rfl⟩ := Types.jointly_surjective' b
  rw [← colimit.w_apply (lineDiagram U) (homOfLE (le_max_left m k)) a,
    ← colimit.w_apply (lineDiagram U) (homOfLE (le_max_right m k)) b] at h ⊢
  obtain ⟨y, hy⟩ := ZerothHomotopy.mk_surjective ((lineDiagram U).map (homOfLE (le_max_left m k)) a)
  obtain ⟨z, hz⟩ :=
    ZerothHomotopy.mk_surjective ((lineDiagram U).map (homOfLE (le_max_right m k)) b)
  rw [← hy, ← hz, characterMap_iota, characterMap_iota] at h
  rw [← hy, ← hz, mk_eq_of_character_eq U _ h]

/-- `χ⟨y⟩ = tr(ρ(-) y)`: the character of `⟨y⟩` is that of `y` as a fixed line of `V`. -/
theorem characterMap_fixedPointClass (U : CU 𝒰) {n : ℕ} (ρ : K →* O(n)) (hρ : Continuous ρ)
    (k : ℕ) (j : ℒ(n, U.dim k)) (hj : ∀ g, (U.rep k g).1 * j.1 = j.1 * (ρ g).1)
    (y : (GSpaceCat.fixedPoints Set.univ).obj ((_root_.OrthogonalSpace.evalRep ρ hρ).obj lines))
    (g : K) :
    characterMap U (_root_.OrthogonalSpace.fixedPointClass U lines ρ hρ k j hj y) g =
      ((ρ g).1 * y.1.1).trace := by
  have := congrFun (characterMap_iota U k ((GSpaceCat.fixedPoints Set.univ).map
    ((_root_.OrthogonalSpace.structureMap hρ (U.continuous_rep k) j hj).app lines) y)) g
  exact this.trans (trace_conj j.2 (hj g) y.1.1)

end Character

section Restriction

open Matrix Limits

local notation "CU" => _root_.OrthogonalSpace.CompleteUniverse

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}
  {G : Type} [Group G] [TopologicalSpace G] {𝕍 : Type*} [NormedAddCommGroup 𝕍]
  [InnerProductSpace ℝ 𝕍] {𝒱 : CoordinateFree.GUniverse G 𝕍}

/-- `α^* : π₀^G(B_gl C₂) → π₀^K(B_gl C₂)`: on characters `χ ↦ χ ∘ α` (the `K`-line with
character `χ ∘ α`, unique up to paths by `characterMap_injective`). -/
noncomputable def restrictionLines (UK : CU 𝒰) (UG : CU 𝒱) (α : K →ₜ* G)
    [Nonempty (_root_.OrthogonalSpace.PiZero UK lines)] :
    _root_.OrthogonalSpace.RestrictionMap UK UG α lines where
  toFun x := Function.invFun ⇑(characterMap UK) fun g => characterMap UG x (α g)
  map_class m k j hj y := by
    refine Eq.trans ?_ (Function.leftInverse_invFun (characterMap_injective UK) _)
    refine congrArg _ (funext fun g => ?_)
    rw [characterMap_iota UG m y]
    have h1 := characterMap_fixedPointClass UK ((UG.rep m).comp α.toMonoidHom)
      ((UG.continuous_rep m).comp (map_continuous α)) k j hj ⟨y.1, fun x _ => y.2 (α x) trivial⟩ g
    exact h1.symm

end Restriction

section Instance

open Matrix Limits

variable (K : Type) [Group K] [Fintype K] [DecidableEq K]

/-- A permutation matrix fixes the constant vectors. -/
theorem repMat_mulVec_const (m : ℕ) (g : K) (c : ℝ) :
    repMat K m g *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  simp only [repMat, mulVec, dotProduct, Matrix.submatrix_apply, incl, Matrix.of_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single ((eqv K m) ((act K m g).symm ((eqv K m).symm i)))]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    apply hb
    rw [h]
    simp
  · simp

/-- The normalised constant vector of the stage `ℝ[Fin 1 × K]`, spanning the trivial line. -/
noncomputable def constVec : Fin (dim K 1) → ℝ := fun _ => (√(dim K 1 : ℝ))⁻¹

theorem repMat_mulVec_constVec (g : K) : repMat K 1 g *ᵥ constVec K = constVec K :=
  repMat_mulVec_const K 1 g _

omit [DecidableEq K] in
theorem constVec_dot : constVec K ⬝ᵥ constVec K = 1 := by
  have hpos : (0 : ℝ) < dim K 1 := by
    exact_mod_cast Fintype.card_pos (α := Fin 1 × K)
  simp only [constVec, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

variable [TopologicalSpace K] [DiscreteTopology K]

/-- `π₀^K(B_gl C₂)` is nonempty: the trivial line `ℝ · (1, …, 1)` of `ℝ[K]` is fixed. -/
instance nonempty_piZero_lines :
    Nonempty (_root_.OrthogonalSpace.PiZero (regCompleteUniverse K) lines) :=
  ⟨colimit.ι (lineDiagram (regCompleteUniverse K)) 1 (ZerothHomotopy.mk
    ⟨⟨vecMulVec (constVec K) (constVec K), ⟨constVec K, constVec_dot K, rfl⟩⟩, fun g _ =>
      Subtype.ext (by
        change repMat K 1 g * vecMulVec (constVec K) (constVec K) * (repMat K 1 g)ᵀ = _
        rw [conj_vecMulVec, repMat_mulVec_constVec]; rfl)⟩)⟩

end Instance

section TwoPoints

open Matrix Limits

theorem incl_mulVec_equiv {α : Type} [Fintype α] [DecidableEq α] (σ : α ≃ α) (x : α → ℝ) :
    incl σ *ᵥ x = x ∘ σ.symm := by
  funext a
  simp only [incl, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (σ.symm a)]
  · simp
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    exact hb (by simp)
  · simp

theorem trace_mul_vecMulVec_of_eigen {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ}
    {c : ℝ} (hv : v ⬝ᵥ v = 1) (h : Q *ᵥ v = c • v) : (Q * vecMulVec v v).trace = c := by
  rw [mul_vecMulVec, trace_vecMulVec, h, smul_dotProduct, hv, smul_eq_mul, mul_one]

variable (K : Type) [Group K] [Fintype K] [DecidableEq K]

/-- The normalised vector `k ↦ χ(k)` of `ℝ[Fin 1 × K]`, spanning a line with character `χ`. -/
noncomputable def charVec (χ : K →* ℤˣ) : Fin (dim K 1) → ℝ :=
  fun i => (√(dim K 1 : ℝ))⁻¹ * ((χ ((eqv K 1).symm i).2 : ℤ) : ℝ)

theorem repMat_mulVec_charVec (χ : K →* ℤˣ) (g : K) :
    repMat K 1 g *ᵥ charVec K χ = ((χ g : ℤ) : ℝ) • charVec K χ := by
  rw [repMat, submatrix_mulVec_equiv, incl_mulVec_equiv]
  funext i
  simp only [charVec, act, Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_snd, Equiv.mulLeft_symm,
    Pi.smul_apply, smul_eq_mul]
  rw [Equiv.coe_mulLeft, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul, Int.cast_mul]
  ring

omit [DecidableEq K] in
theorem charVec_dot (χ : K →* ℤˣ) : charVec K χ ⬝ᵥ charVec K χ = 1 := by
  have hpos : (0 : ℝ) < dim K 1 := by
    exact_mod_cast Fintype.card_pos (α := Fin 1 × K)
  have hs : ∀ i, charVec K χ i * charVec K χ i = (√(dim K 1 : ℝ))⁻¹ * (√(dim K 1 : ℝ))⁻¹ :=
    fun i => by
      simp only [charVec]
      have h1 : ((χ ((eqv K 1).symm i).2 : ℤ) : ℝ) * ((χ ((eqv K 1).symm i).2 : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      linear_combination ((√(dim K 1 : ℝ))⁻¹ * (√(dim K 1 : ℝ))⁻¹) * h1
  simp only [dotProduct, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

variable [TopologicalSpace K] [DiscreteTopology K]

/-- The fixed line `ℝ v` of the stage `ℝ[Fin 1 × K]` with `g v = c(g) v`. -/
def eigenLine (v : Fin (dim K 1) → ℝ) (hv : v ⬝ᵥ v = 1) (c : K → ℝ) (hc : ∀ g, c g ^ 2 = 1)
    (h : ∀ g, repMat K 1 g *ᵥ v = c g • v) : FixedLine (regCompleteUniverse K) 1 :=
  ⟨⟨vecMulVec v v, ⟨v, hv, rfl⟩⟩, fun g _ => Subtype.ext (by
    change repMat K 1 g * vecMulVec v v * (repMat K 1 g)ᵀ = _
    rw [conj_vecMulVec, h, smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq, hc, one_smul]; rfl)⟩

end TwoPoints

/-- `π₀^{S₃}(B_gl C₂)`, the target of `restrictionSign`, has two distinct points: the classes of the
trivial line and of the sign line of `ℝ[S₃]`, told apart by their characters at `(0 1)`. -/
theorem piZero_lines_s3_ne :
    Limits.colimit.ι (lineDiagram (regCompleteUniverse (Equiv.Perm (Fin 3)))) 1
        (ZerothHomotopy.mk (eigenLine _ _ (constVec_dot _) (fun _ => 1) (fun _ => one_pow 2)
          fun g => by rw [repMat_mulVec_constVec, one_smul])) ≠
      Limits.colimit.ι (lineDiagram (regCompleteUniverse (Equiv.Perm (Fin 3)))) 1
        (ZerothHomotopy.mk (eigenLine _ _ (charVec_dot _ Equiv.Perm.sign)
          (fun g => ((Equiv.Perm.sign g : ℤ) : ℝ))
          (fun g => by
            rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
              Int.cast_one])
          (repMat_mulVec_charVec _ Equiv.Perm.sign))) := by
  intro h
  have := congrFun (congrArg (characterMap _) h) (Equiv.swap 0 1)
  rw [characterMap_iota, characterMap_iota] at this
  change (repMat _ 1 _ * Matrix.vecMulVec _ _).trace =
    (repMat _ 1 _ * Matrix.vecMulVec _ _).trace at this
  rw [trace_mul_vecMulVec_of_eigen (constVec_dot _) (by rw [repMat_mulVec_constVec, one_smul]),
    trace_mul_vecMulVec_of_eigen (charVec_dot _ Equiv.Perm.sign)
      (repMat_mulVec_charVec _ Equiv.Perm.sign _), Equiv.Perm.sign_swap (by decide)] at this
  norm_num at this

/-- The sign homomorphism `S₃ → C₂ = ℤˣ`, continuous for the discrete topologies. -/
def signHom : Equiv.Perm (Fin 3) →ₜ* ℤˣ :=
  ⟨Equiv.Perm.sign, continuous_of_discreteTopology⟩

/-- The restriction map `sign^* : π₀^{C₂}(B_gl C₂) → π₀^{S₃}(B_gl C₂)` along the sign
homomorphism `S₃ → C₂ = ℤˣ`, on the global classifying space `B_gl C₂ = L_{C₂,σ}`
(`V ↦ L(σ, V)/C₂`, the lines of `V`), for the complete universes `ℝ[S₃]^∞` and `ℝ[C₂]^∞`
(Schwede, Global homotopy theory, (1.5.9), p. 82; `L_{G,V}` and `B_gl G`, p. 41 and §1.5). On
characters of fixed lines it is `χ ↦ χ ∘ sign`. -/
noncomputable def restrictionSign :
    _root_.OrthogonalSpace.RestrictionMap (regCompleteUniverse (Equiv.Perm (Fin 3)))
      (regCompleteUniverse ℤˣ) signHom lines :=
  restrictionLines _ _ _

end HT.Witnesses.AlgebraicTopology.OrthogonalSpace.EquivariantHomotopySet
