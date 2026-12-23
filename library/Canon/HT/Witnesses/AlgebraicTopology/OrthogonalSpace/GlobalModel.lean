import Canon.AlgebraicTopology.OrthogonalSpace.GlobalModel
import Canon.AlgebraicTopology.OrthogonalSpace.GlobalModel.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2

open CategoryTheory
open scoped Matrix

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "ℒ(" n ", " k ")" => (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩

namespace HT.Witnesses.AlgebraicTopology.OrthogonalSpace.GlobalModel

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

/-- `C₂` is finite. -/
instance fintypeC2 : Fintype OrthogonalSpace.Sanity.C2 :=
  inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- The complete `C₂`-universe `ℝ[C₂]^∞`, the countable sum of regular representations
`ℝ[C₂] = ℝ ⊕ ℝ_sign` (Schwede, *Global homotopy theory*, Definition 1.1.12; for finite `G` the sum
of countably many copies of `ℝG` is a complete universe), exhausted by the stages `ℝ[C₂]^m`. -/
noncomputable def completeUniverseC2 :
    OrthogonalSpace.CompleteUniverse (regUniverse OrthogonalSpace.Sanity.C2) :=
  regCompleteUniverse _

end HT.Witnesses.AlgebraicTopology.OrthogonalSpace.GlobalModel
