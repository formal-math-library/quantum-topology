import Canon.AlgebraicGeometry.Shimura.Toroidal
import Canon.AlgebraicGeometry.Toric.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Nat

noncomputable section

open PointedCone Set Topology Filter
open scoped TensorProduct

namespace ToroidalSanity

/-- The identity of `GL(V)` maps every cone to itself. -/
theorem map_one_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : PointedCone ℝ V) :
    σ.map (1 : V ≃ₗ[ℝ] V).toLinearMap = σ :=
  SetLike.coe_injective (by rw [PointedCone.coe_map]; simp)

/-- The pairing of Toric.Basic on a pure tensor: `⟨m, r ⊗ v⟩ = m(v) r`. -/
theorem dualPairing_tmul {V : Type*} [AddCommGroup V] [Module ℝ V] (Λ : Submodule ℤ V)
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (m : Module.Dual ℤ Λ) (r : ℝ) (v : Λ) :
    dualPairing m (r ⊗ₜ v) = (m v : ℝ) * r := by
  simp only [dualPairing, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul]

/-- `dim_ℝ ℝ² = 2`. -/
theorem finrank_prod_two : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  simp

/-- A face of the hull of `S` is the hull of the points of `S` it contains. -/
theorem eq_hull_inter_of_isFaceOf {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V}
    {τ : PointedCone ℝ V} (hτ : τ.IsFaceOf (hull ℝ S)) : τ = hull ℝ (S ∩ τ) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.2 fun x hx ↦ hx.2)
  have key : ∀ y (hy : y ∈ hull ℝ S), y ∈ τ → y ∈ hull ℝ (S ∩ τ) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact fun h ↦ Submodule.subset_span ⟨hz, h⟩
    | zero => exact fun _ ↦ zero_mem _
    | add y z hy hz ihy ihz =>
      exact fun h ↦ add_mem (ihy (hτ.mem_of_add_mem_left hy hz h))
        (ihz (hτ.mem_of_add_mem_right hy hz h))
    | smul c y hy ih =>
      intro h
      obtain ⟨c, hc⟩ := c
      rcases hc.eq_or_lt with rfl | hc
      · rw [Nonneg.mk_smul, zero_smul]
        exact zero_mem _
      · refine Submodule.smul_mem _ _ (ih (hτ.mem_of_smul_add_mem hy (zero_mem _) hc ?_))
        simpa [Nonneg.mk_smul] using h
  exact key x (hτ.le hx) hx

/-- Faces of two cones meeting in a common face `D` meet in a face of both. -/
theorem isFaceOf_inf_of_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A B D σ τ : PointedCone ℝ V} (hσ : σ.IsFaceOf A) (hτ : τ.IsFaceOf B) (hDA : D.IsFaceOf A)
    (hDB : D.IsFaceOf B) (hAB : A ⊓ B ≤ D) : (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ := by
  have e : σ ⊓ τ = (σ ⊓ D) ⊓ (τ ⊓ D) := by
    refine le_antisymm (fun x hx ↦ ?_) (inf_le_inf inf_le_left inf_le_left)
    have hD : x ∈ D := hAB ⟨hσ.le hx.1, hτ.le hx.2⟩
    exact ⟨⟨hx.1, hD⟩, ⟨hx.2, hD⟩⟩
  have hσD : (σ ⊓ D).IsFaceOf D := (IsFaceOf.isFaceOf_iff_le (hσ.inf_left hDA) hDA).2 inf_le_right
  have hτD : (τ ⊓ D).IsFaceOf D := (IsFaceOf.isFaceOf_iff_le (hτ.inf_left hDB) hDB).2 inf_le_right
  have hm := hσD.inf_left hτD
  rw [← e] at hm
  exact ⟨(IsFaceOf.isFaceOf_iff_le (hm.trans hDA) hσ).2 inf_le_left,
    (IsFaceOf.isFaceOf_iff_le (hm.trans hDB) hτ).2 inf_le_right⟩

/-- The cone `{0}` is a face of every strongly convex cone. -/
theorem bot_isFaceOf_of_lineal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} (h : σ.lineal = ⊥) : (⊥ : PointedCone ℝ V).IsFaceOf σ := by
  have := IsFaceOf.lineal σ
  have e : ((σ.lineal : Submodule ℝ V) : PointedCone ℝ V) = ⊥ := by
    rw [h]
    ext x
    exact Iff.rfl
  rwa [e] at this

/-- If `ℓ ≥ 0` on `s` and `ℓ` vanishes at a nonzero point of `hull s`, it vanishes at a nonzero
point of `s`. -/
theorem exists_mem_ne_zero_of_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ t ∈ s, 0 ≤ ℓ t) {v : V} (hv : v ∈ hull ℝ s)
    (hv0 : v ≠ 0) (hℓv : ℓ v = 0) : ∃ t ∈ s, t ≠ 0 ∧ ℓ t = 0 := by
  have key : ∀ w ∈ hull ℝ s, 0 ≤ ℓ w ∧ (ℓ w = 0 → w = 0 ∨ ∃ t ∈ s, t ≠ 0 ∧ ℓ t = 0) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem t ht =>
      refine ⟨hℓ t ht, fun h ↦ ?_⟩
      by_cases h0 : t = 0
      · exact Or.inl h0
      · exact Or.inr ⟨t, ht, h0, h⟩
    | zero => exact ⟨by simp, fun _ ↦ Or.inl rfl⟩
    | add a b _ _ iha ihb =>
      refine ⟨by rw [map_add]; exact add_nonneg iha.1 ihb.1, fun h ↦ ?_⟩
      rw [map_add] at h
      have ha : ℓ a = 0 := by linarith [iha.1, ihb.1]
      have hb : ℓ b = 0 := by linarith [iha.1, ihb.1]
      rcases iha.2 ha with rfl | ha'
      · rcases ihb.2 hb with rfl | hb'
        · exact Or.inl (add_zero 0)
        · exact Or.inr hb'
      · exact Or.inr ha'
    | smul c a _ ih =>
      obtain ⟨c, hc⟩ := c
      rw [Nonneg.mk_smul, map_smul, smul_eq_mul]
      refine ⟨mul_nonneg hc ih.1, fun h ↦ ?_⟩
      rcases mul_eq_zero.1 h with rfl | h
      · exact Or.inl (zero_smul _ _)
      · rcases ih.2 h with rfl | h'
        · exact Or.inl (smul_zero _)
        · exact Or.inr h'
  exact ((key v hv).2 hℓv).resolve_left hv0

/-- The linear form `(x, y, z) ↦ a x + b y + c z` on `ℝ³`. -/
def form3 (a b c : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := a * v.1 + b * v.2.1 + c * v.2.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

theorem form3_apply (a b c : ℝ) (v : ℝ × ℝ × ℝ) :
    form3 a b c v = a * v.1 + b * v.2.1 + c * v.2.2 := rfl

/-- A linear form nonnegative on `s` is nonnegative on `hull s`. -/
theorem nonneg_of_mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V] {s : Set V}
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ t ∈ s, 0 ≤ ℓ t) {v : V} (hv : v ∈ hull ℝ s) : 0 ≤ ℓ v := by
  induction hv using Submodule.span_induction with
  | mem t ht => exact hℓ t ht
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
  | smul c a _ ha =>
    obtain ⟨c, hc⟩ := c
    rw [Nonneg.mk_smul, map_smul, smul_eq_mul]
    exact mul_nonneg hc ha

/-- The linear form `(x, y) ↦ a x + b y` on `ℝ²`. -/
def form2 (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ where
  toFun v := a * v.1 + b * v.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

theorem form2_apply (a b : ℝ) (v : ℝ × ℝ) : form2 a b v = a * v.1 + b * v.2 := rfl

/-- The lattice `ℤ ⊆ ℝ`. -/
abbrev lat1 : Submodule ℤ ℝ := Submodule.span ℤ (range fun _ : Fin 1 ↦ (1 : ℝ))

theorem one_mem_lat1 : (1 : ℝ) ∈ lat1 := Submodule.subset_span ⟨0, rfl⟩

/-- The basis `{1}` of `ℤ ⊆ ℝ`. -/
def basis1 : Module.Basis (Fin 1) ℤ lat1 :=
  Module.Basis.span (LinearIndependent.of_subsingleton' (0 : Fin 1) fun r hr ↦ by simpa using hr)

/-- The ray `ℝ_{≥0} = hull {1}`. -/
abbrev ray1 : PointedCone ℝ ℝ := hull ℝ {1}

theorem mem_ray1 {x : ℝ} : x ∈ ray1 ↔ 0 ≤ x := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, by simp [Nonneg.mk_smul]⟩⟩
  rintro ⟨⟨a, ha⟩, rfl⟩
  simpa [Nonneg.mk_smul] using ha

theorem ray1_ne_bot : ray1 ≠ ⊥ := fun h ↦ by
  have h1 : (1 : ℝ) ∈ ray1 := mem_ray1.2 zero_le_one
  rw [h] at h1
  exact one_ne_zero ((Submodule.mem_bot _).1 h1)

theorem lineal_ray1 : ray1.lineal = ⊥ :=
  eq_bot_iff.2 fun x hx ↦ by
    rw [mem_lineal, mem_ray1, mem_ray1] at hx
    exact (Submodule.mem_bot _).2 (by linarith [hx.1, hx.2])

theorem lineal_bot : (⊥ : PointedCone ℝ ℝ).lineal = ⊥ :=
  eq_bot_iff.2 fun _ hx ↦ (Submodule.mem_bot _).2 ((Submodule.mem_bot _).1 (mem_lineal.1 hx).1)

theorem bot_isFaceOf_ray1 : (⊥ : PointedCone ℝ ℝ).IsFaceOf ray1 := by
  refine ⟨bot_le, fun {_ _ _} hx hy ha hxy ↦ (Submodule.mem_bot _).2 ?_⟩
  have h := (Submodule.mem_bot _).1 hxy
  rw [mem_ray1] at hx hy
  simp only [smul_eq_mul] at h
  nlinarith

theorem eq_of_isFaceOf_ray1 {τ : PointedCone ℝ ℝ} (hτ : τ.IsFaceOf ray1) : τ = ⊥ ∨ τ = ray1 := by
  by_cases h1 : (1 : ℝ) ∈ τ
  · exact Or.inr (le_antisymm hτ.le (Submodule.span_le.2 (singleton_subset_iff.2 h1)))
  · refine Or.inl (eq_bot_iff.2 fun v hv ↦ (Submodule.mem_bot _).2 ?_)
    rcases (mem_ray1.1 (hτ.le hv)).eq_or_lt with h | h
    · exact h.symm
    · exact (h1 (hτ.mem_of_smul_add_mem (mem_ray1.2 zero_le_one) (zero_mem _) h
        (by simpa using hv))).elim

/-- The decomposition `{0, ℝ_{≥0}}` of `C^std = [0, ∞)` (the `SL_2` cusp, `Γ_P⊥ = 1`). -/
def sl2Decomp : ConeDecomposition lat1 ⊥ (Ici 0) where
  cones := {⊥, ray1}
  rational σ hσ := by
    rcases hσ with rfl | rfl
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{1}, by simpa using one_mem_lat1, by simp⟩
  lineal_eq_bot σ hσ := by
    rcases hσ with rfl | rfl
    · exact lineal_bot
    · exact lineal_ray1
  isFaceOf_mem σ hσ τ hτ := by
    rcases hσ with rfl | rfl
    · exact Or.inl (le_bot_iff.1 hτ.le)
    · exact eq_of_isFaceOf_ray1 hτ
  inf_isFaceOf σ hσ τ hτ := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · simp
    · simpa using bot_isFaceOf_ray1
    · simpa using bot_isFaceOf_ray1
    · simp
  iUnion_eq := by
    ext x
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop, SetLike.mem_coe,
      mem_Ici]
    refine ⟨?_, fun hx ↦ ⟨ray1, Or.inr rfl, mem_ray1.2 hx⟩⟩
    rintro ⟨σ, rfl | rfl, hx⟩
    · exact ((Submodule.mem_bot _).1 hx).ge
    · exact mem_ray1.1 hx
  map_mem g hg σ hσ := by
    rw [Subgroup.mem_bot.1 hg, map_one_eq]
    exact hσ
  finite_orbits := by
    classical
    refine ⟨{⊥, ray1}, fun σ hσ ↦ ⟨1, Subgroup.one_mem _, σ, ?_, (map_one_eq σ).symm⟩⟩
    rcases hσ with rfl | rfl <;> simp

/-- The empty decomposition of the empty set (the degenerate case). -/
def emptyDecomp : ConeDecomposition lat1 ⊥ (∅ : Set ℝ) where
  cones := ∅
  rational _ h := h.elim
  lineal_eq_bot _ h := h.elim
  isFaceOf_mem _ h := h.elim
  inf_isFaceOf _ h := h.elim
  iUnion_eq := by simp
  map_mem _ _ _ h := h.elim
  finite_orbits := ⟨∅, fun _ h ↦ h.elim⟩

/-- The generator `1` of `Λ = ℤ ⊆ ℝ`. -/
def one1 : lat1 := ⟨1, one_mem_lat1⟩

theorem eq_zsmul_one1 (v : lat1) : ∃ k : ℤ, v = k • one1 ∧ (k : ℝ) = v := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 v.2
  have hv : (v : ℝ) = c 0 := by simp [← hc]
  exact ⟨c 0, Subtype.ext (by simp [hv, one1]), hv.symm⟩

/-- A character of `Λ = ℤ` is determined by its value at `1`. -/
theorem dual_ext {a b : Module.Dual ℤ lat1} (h : a one1 = b one1) : a = b := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨k, rfl, -⟩ := eq_zsmul_one1 v
  rw [map_zsmul, map_zsmul, h]

/-- The character `1 ↦ 1` of `Λ = ℤ`. -/
def coord1 : Module.Dual ℤ lat1 := basis1.coord 0

theorem coord1_one1 : coord1 one1 = 1 := by
  have h : basis1 0 = one1 := Subtype.ext (by simp [basis1, one1, Module.Basis.span_apply])
  rw [← h]
  simp [coord1]

theorem mem_bot_lat1 {v : lat1} (hv : (v : ℝ) ∈ (⊥ : PointedCone ℝ ℝ)) : v = 0 :=
  Subtype.ext ((Submodule.mem_bot _).1 hv)

theorem mem_dualMonoid_bot (a : Module.Dual ℤ lat1) : a ∈ dualMonoid lat1 ⊥ := fun v hv ↦ by
  rw [mem_bot_lat1 hv, map_zero]

/-- The dual monoid of the ray `ℝ_{≥0}` for `Λ = ℤ` is `ℕ`: the characters with `m(1) ≥ 0`. -/
theorem mem_dualMonoid_ray1_iff (a : Module.Dual ℤ lat1) :
    a ∈ dualMonoid lat1 ray1 ↔ 0 ≤ a one1 := by
  refine ⟨fun h ↦ h one1 (mem_ray1.2 zero_le_one), fun h v hv ↦ ?_⟩
  obtain ⟨k, rfl, hk⟩ := eq_zsmul_one1 v
  have hv' : (0 : ℝ) ≤ k := hk ▸ mem_ray1.1 hv
  rw [map_zsmul, smul_eq_mul]
  exact mul_nonneg (by exact_mod_cast hv') h

/-- The value `m(1) ∈ ℤ` of a character in a dual monoid. -/
def val1 {σ : PointedCone ℝ ℝ} (a : Multiplicative (dualMonoid lat1 σ)) : ℤ :=
  ((Multiplicative.toAdd a : dualMonoid lat1 σ) : Module.Dual ℤ lat1) one1

@[simp] theorem val1_one {σ : PointedCone ℝ ℝ} :
    val1 (1 : Multiplicative (dualMonoid lat1 σ)) = 0 :=
  rfl

@[simp] theorem val1_mul {σ : PointedCone ℝ ℝ} (a b : Multiplicative (dualMonoid lat1 σ)) :
    val1 (a * b) = val1 a + val1 b :=
  rfl

theorem val1_injective {σ : PointedCone ℝ ℝ} {a b : Multiplicative (dualMonoid lat1 σ)}
    (h : val1 a = val1 b) : a = b :=
  Multiplicative.toAdd.injective (Subtype.ext (dual_ext h))

@[simp] theorem val1_pow {σ : PointedCone ℝ ℝ} (a : Multiplicative (dualMonoid lat1 σ)) (n : ℕ) :
    val1 (a ^ n) = n * val1 a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, val1_mul, ih]; push_cast; ring

/-- The generator `m = 1` of a dual monoid containing it. -/
def gen1 (σ : PointedCone ℝ ℝ) (h : coord1 ∈ dualMonoid lat1 σ) :
    Multiplicative (dualMonoid lat1 σ) :=
  Multiplicative.ofAdd ⟨coord1, h⟩

@[simp] theorem val1_gen1 {σ : PointedCone ℝ ℝ} (h) : val1 (gen1 σ h) = 1 := coord1_one1

theorem coord1_mem_ray1 : coord1 ∈ dualMonoid lat1 ray1 :=
  (mem_dualMonoid_ray1_iff _).2 (by rw [coord1_one1]; exact zero_le_one)

/-- `m ↦ f(m)` as a monoid homomorphism. -/
def torusHom {Λ : Submodule ℤ ℝ} {σ : PointedCone ℝ ℝ} (f : TorusChart Λ σ) :
    Multiplicative (dualMonoid Λ σ) →* ℂ :=
  ⟨⟨f.1, f.2.1⟩, f.2.2⟩

/-- A point of `U_ray(ℂ)` is determined by its value at the generator. -/
theorem torusChart_ray1_apply (f : TorusChart lat1 ray1) (a) :
    f.1 a = f.1 (gen1 ray1 coord1_mem_ray1) ^ (val1 a).toNat := by
  have h0 : 0 ≤ val1 a := (mem_dualMonoid_ray1_iff _).1 (Multiplicative.toAdd a).2
  have ha : a = gen1 ray1 coord1_mem_ray1 ^ (val1 a).toNat :=
    val1_injective (by simp [Int.toNat_of_nonneg h0])
  conv_lhs => rw [ha]
  exact map_pow (torusHom f) _ _

/-- The inverse generator `m = -1` of the dual monoid of `{0}`. -/
def genNeg : Multiplicative (dualMonoid lat1 ⊥) :=
  Multiplicative.ofAdd ⟨-coord1, mem_dualMonoid_bot _⟩

@[simp] theorem val1_genNeg : val1 genNeg = -1 := by
  simp [val1, genNeg, coord1_one1]

theorem torusChart_bot_gen_mul (f : TorusChart lat1 ⊥) :
    f.1 (gen1 ⊥ (mem_dualMonoid_bot _)) * f.1 genNeg = 1 := by
  rw [← f.2.2]
  have e : gen1 ⊥ (mem_dualMonoid_bot _) * genNeg = 1 := val1_injective (by simp)
  rw [e]
  exact f.2.1

theorem torusChart_bot_gen_ne_zero (f : TorusChart lat1 ⊥) :
    f.1 (gen1 ⊥ (mem_dualMonoid_bot _)) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (torusChart_bot_gen_mul f)

/-- A point of `U_0(ℂ) = ℂ^×` is determined by its value at the generator. -/
theorem torusChart_bot_apply (f : TorusChart lat1 ⊥) (a) :
    f.1 a = f.1 (gen1 ⊥ (mem_dualMonoid_bot _)) ^ val1 a := by
  rcases le_or_gt 0 (val1 a) with h0 | h0
  · have ha : a = gen1 ⊥ (mem_dualMonoid_bot _) ^ (val1 a).toNat :=
      val1_injective (by simp [Int.toNat_of_nonneg h0])
    conv_lhs => rw [ha]
    refine (map_pow (torusHom f) _ _).trans ?_
    exact (zpow_natCast _ _).symm.trans (by rw [Int.toNat_of_nonneg h0]; rfl)
  · have ha : a = genNeg ^ (-val1 a).toNat :=
      val1_injective (by simp [Int.toNat_of_nonneg (neg_nonneg.2 h0.le)])
    conv_lhs => rw [ha]
    refine (map_pow (torusHom f) _ _).trans ?_
    have hg : (torusHom f) genNeg = (f.1 (gen1 ⊥ (mem_dualMonoid_bot _)))⁻¹ :=
      (eq_inv_of_mul_eq_one_right (torusChart_bot_gen_mul f))
    rw [hg, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.2 h0.le), zpow_neg, inv_inv]

/-- The chart `ℂ → U_ray(ℂ)`, `q ↦ (m ↦ q^m)`. -/
def chartRay (q : ℂ) : TorusChart lat1 ray1 :=
  ⟨fun a ↦ q ^ (val1 a).toNat, by simp, fun a b ↦ by
    have ha : 0 ≤ val1 a := (mem_dualMonoid_ray1_iff _).1 (Multiplicative.toAdd a).2
    have hb : 0 ≤ val1 b := (mem_dualMonoid_ray1_iff _).1 (Multiplicative.toAdd b).2
    show q ^ (val1 (a * b)).toNat = q ^ (val1 a).toNat * q ^ (val1 b).toNat
    rw [val1_mul, Int.toNat_add ha hb, pow_add]⟩

theorem chartRay_gen (q : ℂ) : (chartRay q).1 (gen1 ray1 coord1_mem_ray1) = q := by
  simp [chartRay]

theorem continuous_chartRay : Continuous chartRay :=
  Continuous.subtype_mk (continuous_pi fun _ ↦ continuous_pow _) _

/-- The chart `ℂ ≃ₜ U_ray(ℂ)`, with inverse `f ↦ f(1)`. -/
def chartRayHomeomorph : ℂ ≃ₜ TorusChart lat1 ray1 where
  toFun := chartRay
  invFun f := f.1 (gen1 ray1 coord1_mem_ray1)
  left_inv := chartRay_gen
  right_inv f := Subtype.ext (funext fun a ↦ by
    simp only [chartRay]
    exact (torusChart_ray1_apply f a).symm)
  continuous_toFun := continuous_chartRay
  continuous_invFun := (continuous_apply _).comp continuous_subtype_val

/-- `U_ray(ℂ) = ℂ`: the chart `q ↦ (m ↦ q^m)` is bijective. -/
theorem bijective_chartRay : Function.Bijective chartRay :=
  chartRayHomeomorph.bijective

/-- The closed orbit of `U_ray(ℂ) = ℂ` is the point `0`. -/
theorem chartRay_mem_closedOrbit_iff (q : ℂ) :
    chartRay q ∈ TorusChart.closedOrbit lat1 ray1 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have := (h (gen1 ray1 coord1_mem_ray1)).1 (by simpa [chartRay] using hq) one1
      (mem_ray1.2 zero_le_one)
    simp [gen1, coord1_one1] at this
  · rintro rfl a
    have h0 : 0 ≤ val1 a := (mem_dualMonoid_ray1_iff _).1 (Multiplicative.toAdd a).2
    by_cases hv : val1 a = 0
    · refine iff_of_true (by simp [chartRay, hv]) fun v _ ↦ ?_
      obtain ⟨k, rfl, -⟩ := eq_zsmul_one1 v
      rw [map_zsmul]
      exact smul_eq_zero_of_right k hv
    · have hpos : 0 < (val1 a).toNat := by omega
      refine iff_of_false (by simp [chartRay, hpos.ne']) fun h ↦ hv ?_
      exact h one1 (mem_ray1.2 zero_le_one)

/-- The chart `ℍ → U_0(ℂ) = ℂ^×`, `τ ↦ (m ↦ τ^m)`. -/
def chartBot (τ : UpperHalfPlane) : TorusChart lat1 ⊥ :=
  ⟨fun a ↦ (τ : ℂ) ^ val1 a, by simp, fun a b ↦ by
    show (τ : ℂ) ^ val1 (a * b) = (τ : ℂ) ^ val1 a * (τ : ℂ) ^ val1 b
    rw [val1_mul, zpow_add₀ τ.ne_zero]⟩

theorem chartBot_gen (τ : UpperHalfPlane) :
    (chartBot τ).1 (gen1 ⊥ (mem_dualMonoid_bot _)) = τ := by
  simp [chartBot]

theorem isOpenEmbedding_chartBot : IsOpenEmbedding chartBot := by
  have hc : Continuous chartBot := Continuous.subtype_mk (continuous_pi fun _ ↦
    UpperHalfPlane.continuous_coe.zpow₀ _ fun τ ↦ Or.inl τ.ne_zero) _
  have he : Continuous fun f : TorusChart lat1 ⊥ ↦ f.1 (gen1 ⊥ (mem_dualMonoid_bot _)) :=
    (continuous_apply _).comp continuous_subtype_val
  have hcomp : (fun f : TorusChart lat1 ⊥ ↦ f.1 (gen1 ⊥ (mem_dualMonoid_bot _))) ∘ chartBot =
      ((↑) : UpperHalfPlane → ℂ) := funext chartBot_gen
  refine ⟨⟨IsInducing.of_comp hc he (hcomp ▸ UpperHalfPlane.isOpenEmbedding_coe.isInducing),
    fun τ τ' h ↦ UpperHalfPlane.ext (by rw [← chartBot_gen τ, h, chartBot_gen])⟩, ?_⟩
  have hr : range chartBot =
      (fun f : TorusChart lat1 ⊥ ↦ f.1 (gen1 ⊥ (mem_dualMonoid_bot _))) ⁻¹' {z | 0 < z.im} := by
    ext f
    refine ⟨?_, fun hf ↦ ⟨⟨_, hf⟩, Subtype.ext (funext fun a ↦ ?_)⟩⟩
    · rintro ⟨τ, rfl⟩
      simpa [chartBot_gen] using τ.im_pos
    · exact (torusChart_bot_apply f a).symm
  rw [hr]
  exact (isOpen_lt continuous_const Complex.continuous_im).preimage he

/-- `U_0(ℂ) = ℂ^×` has no isolated point: `t ↦ (m ↦ e^{t m} f(m))` is a path through `f`. -/
theorem not_isOpen_singleton_torusChart_bot (f : TorusChart lat1 ⊥) : ¬ IsOpen {f} := by
  intro hf
  let c : ℝ → TorusChart lat1 ⊥ := fun t ↦ ⟨fun a ↦ Complex.exp (t * val1 a) * f.1 a,
    by simp [f.2.1], fun a b ↦ by
      show Complex.exp (t * val1 (a * b)) * f.1 (a * b) =
        Complex.exp (t * val1 a) * f.1 a * (Complex.exp (t * val1 b) * f.1 b)
      rw [show f.1 (a * b) = f.1 a * f.1 b from f.2.2 a b, val1_mul]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring⟩
  have hc : Continuous c := Continuous.subtype_mk (continuous_pi fun a ↦
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
      continuous_const) _
  have h0 : c 0 = f := Subtype.ext (funext fun a ↦ by simp [c])
  have hs : c ⁻¹' {f} = {0} := by
    refine subset_antisymm (fun t ht ↦ ?_) (fun t ht ↦ by rw [mem_singleton_iff.1 ht]; exact h0)
    have h := congrArg (fun g : TorusChart lat1 ⊥ ↦ g.1 (gen1 ⊥ (mem_dualMonoid_bot _)))
      (mem_singleton_iff.1 ht)
    simp only [c, val1_gen1, Int.cast_one, mul_one] at h
    have h1 : Complex.exp t = 1 := by
      simpa using mul_right_cancel₀ (torusChart_bot_gen_ne_zero f) (h.trans (one_mul _).symm)
    rw [← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at h1
    exact h1
  exact not_isOpen_singleton (0 : ℝ) (hs ▸ hf.preimage hc)

/-- Degenerate cone: the dual monoid of `{0}` is every character, `{0}^∨ ∩ Λ^∨ = Λ^∨`. -/
theorem dualMonoid_bot {V : Type*} [AddCommGroup V] [Module ℝ V] (Λ : Submodule ℤ V) :
    dualMonoid Λ ⊥ = ⊤ :=
  eq_top_iff.2 fun a _ v hv ↦ by
    rw [show v = 0 from Subtype.ext ((Submodule.mem_bot _).1 hv), map_zero]

/-- Degenerate cone: for `σ = {0}` the closed orbit is the whole torus `U_0(ℂ) = ℂ^×`. -/
theorem closedOrbit_bot : TorusChart.closedOrbit lat1 ⊥ = univ := by
  refine eq_univ_of_forall fun f a ↦ iff_of_true ?_ fun v hv ↦ ?_
  · rw [torusChart_bot_apply f a]
    exact zpow_ne_zero _ (torusChart_bot_gen_ne_zero f)
  · rw [show v = 0 from Subtype.ext ((Submodule.mem_bot _).1 hv), map_zero]

/-- Agreement with Toric.Basic's `PointedCone.dualSemigroup` (`σ^∨ ∩ M` for cones in
`ℝ ⊗[ℤ] N`): for a discrete lattice `Λ` (`ℝ ⊗ Λ → V`, `r ⊗ v ↦ r v`, injective) and a rational
cone `σ`, `σ^∨ ∩ Λ^∨` is the dual semigroup of `σ` pulled back to `ℝ ⊗ Λ`. -/
theorem dualMonoid_eq_dualSemigroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Λ : Submodule ℤ V) [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (ι : ℝ ⊗[ℤ] Λ →ₗ[ℝ] V)
    (hι : ∀ (r : ℝ) (v : Λ), ι (r ⊗ₜ v) = r • (v : V)) (hinj : Function.Injective ι)
    {σ : PointedCone ℝ V} (hσ : ∃ s : Finset V, (s : Set V) ⊆ Λ ∧ σ = hull ℝ (s : Set V)) :
    dualMonoid Λ σ = dualSemigroup (σ.comap ι) := by
  obtain ⟨s, hsΛ, rfl⟩ := hσ
  ext m
  refine ⟨fun hm w hw ↦ ?_, fun hm v hv ↦ ?_⟩
  · have key : ∀ x ∈ hull ℝ (s : Set V), ∃ w, ι w = x ∧ 0 ≤ dualPairing m w := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        refine ⟨(1 : ℝ) ⊗ₜ ⟨x, hsΛ hx⟩, by rw [hι, one_smul], ?_⟩
        rw [dualPairing_tmul, mul_one]
        exact_mod_cast hm ⟨x, hsΛ hx⟩ (Submodule.subset_span hx)
      | zero => exact ⟨0, map_zero ι, by rw [map_zero]⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, rfl, ha⟩ := hx
        obtain ⟨b, rfl, hb⟩ := hy
        exact ⟨a + b, map_add ι a b, by rw [map_add]; exact add_nonneg ha hb⟩
      | smul c x _ hx =>
        obtain ⟨a, rfl, ha⟩ := hx
        refine ⟨(c : ℝ) • a, by rw [map_smul]; rfl, ?_⟩
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg c.2 ha
    obtain ⟨w', hw', h⟩ := key _ hw
    rwa [hinj hw'] at h
  · have h := hm ((1 : ℝ) ⊗ₜ v) (by
      show ι ((1 : ℝ) ⊗ₜ v) ∈ hull ℝ (s : Set V)
      rw [hι, one_smul]
      exact hv)
    rw [dualPairing_tmul, mul_one] at h
    exact_mod_cast h

/-- The faces of two rational strongly convex cones `hull S`, `hull T` meeting in a common face `D`:
a cone decomposition of their union (`Γ = 1`). With `S = T` this is the decomposition of one cone
into its faces. -/
def pairDecomp {V : Type*} [AddCommGroup V] [Module ℝ V] (Λ : Submodule ℤ V) (S T : Set V)
    (hSf : S.Finite) (hTf : T.Finite) (hS : S ⊆ Λ) (hT : T ⊆ Λ) (D : PointedCone ℝ V)
    (hDS : D.IsFaceOf (hull ℝ S)) (hDT : D.IsFaceOf (hull ℝ T)) (hST : hull ℝ S ⊓ hull ℝ T ≤ D)
    (hlS : (hull ℝ S).lineal = ⊥) (hlT : (hull ℝ T).lineal = ⊥) (C : Set V)
    (hC : (hull ℝ S : Set V) ∪ hull ℝ T = C) : ConeDecomposition Λ ⊥ C where
  cones := {τ | τ.IsFaceOf (hull ℝ S) ∨ τ.IsFaceOf (hull ℝ T)}
  rational τ hτ := by
    rcases hτ with hτ | hτ
    · exact ⟨(hSf.subset (inter_subset_left (t := (τ : Set V)))).toFinset,
        by simpa using inter_subset_left.trans hS, by simpa using eq_hull_inter_of_isFaceOf hτ⟩
    · exact ⟨(hTf.subset (inter_subset_left (t := (τ : Set V)))).toFinset,
        by simpa using inter_subset_left.trans hT, by simpa using eq_hull_inter_of_isFaceOf hτ⟩
  lineal_eq_bot τ hτ := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    rw [mem_lineal] at hx
    rcases hτ with hτ | hτ
    · have h : x ∈ (hull ℝ S).lineal := mem_lineal.2 ⟨hτ.le hx.1, hτ.le hx.2⟩
      rwa [hlS] at h
    · have h : x ∈ (hull ℝ T).lineal := mem_lineal.2 ⟨hτ.le hx.1, hτ.le hx.2⟩
      rwa [hlT] at h
  isFaceOf_mem σ hσ τ hτ := hσ.imp hτ.trans hτ.trans
  inf_isFaceOf σ hσ τ hτ := by
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ
    · exact ⟨(IsFaceOf.isFaceOf_iff_le (hσ.inf_left hτ) hσ).2 inf_le_left,
        (IsFaceOf.isFaceOf_iff_le (hσ.inf_left hτ) hτ).2 inf_le_right⟩
    · exact isFaceOf_inf_of_le hσ hτ hDS hDT hST
    · have h := isFaceOf_inf_of_le hτ hσ hDS hDT hST
      rw [inf_comm] at h
      exact h.symm
    · exact ⟨(IsFaceOf.isFaceOf_iff_le (hσ.inf_left hτ) hσ).2 inf_le_left,
        (IsFaceOf.isFaceOf_iff_le (hσ.inf_left hτ) hτ).2 inf_le_right⟩
  iUnion_eq := by
    rw [← hC]
    ext x
    simp only [mem_iUnion, exists_prop, SetLike.mem_coe, mem_union]
    refine ⟨fun ⟨σ, hσ, hx⟩ ↦ hσ.imp (·.le hx) (·.le hx), fun hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact ⟨_, Or.inl IsFaceOf.rfl, hx⟩
    · exact ⟨_, Or.inr IsFaceOf.rfl, hx⟩
  map_mem g hg σ hσ := by
    rw [Subgroup.mem_bot.1 hg, map_one_eq]
    exact hσ
  finite_orbits := by
    classical
    have hfin : ((fun U ↦ hull ℝ U) '' 𝒫 S ∪ (fun U ↦ hull ℝ U) '' 𝒫 T).Finite :=
      (hSf.powerset.image _).union (hTf.powerset.image _)
    refine ⟨hfin.toFinset, fun σ hσ ↦ ⟨1, one_mem _, σ, ?_, (map_one_eq σ).symm⟩⟩
    rw [Finite.mem_toFinset]
    rcases hσ with hσ | hσ
    · exact Or.inl ⟨_, inter_subset_left, (eq_hull_inter_of_isFaceOf hσ).symm⟩
    · exact Or.inr ⟨_, inter_subset_left, (eq_hull_inter_of_isFaceOf hσ).symm⟩

theorem pairDecomp_isSimplicial {V : Type*} [AddCommGroup V] [Module ℝ V] {Λ : Submodule ℤ V}
    {S T : Set V} {hSf : S.Finite} {hTf : T.Finite} {hS : S ⊆ Λ} {hT : T ⊆ Λ}
    {D : PointedCone ℝ V} {hDS hDT hST hlS hlT} {C : Set V} {hC}
    (hliS : LinearIndepOn ℝ id S) (hliT : LinearIndepOn ℝ id T) :
    (pairDecomp Λ S T hSf hTf hS hT D hDS hDT hST hlS hlT C hC).IsSimplicial := by
  rintro τ (hτ | hτ)
  · rw [eq_hull_inter_of_isFaceOf hτ]
    exact IsSimplicial.hull (hSf.subset inter_subset_left) (hliS.mono inter_subset_left)
  · rw [eq_hull_inter_of_isFaceOf hτ]
    exact IsSimplicial.hull (hTf.subset inter_subset_left) (hliT.mono inter_subset_left)

/-- The whole line is not a cone decomposition of `ℝ`: it is not strongly convex. -/
theorem not_exists_coneDecomposition_top :
    ¬ ∃ F : ConeDecomposition lat1 ⊥ (univ : Set ℝ), F.cones = {⊤} := by
  rintro ⟨F, hF⟩
  have h := F.lineal_eq_bot ⊤ (by rw [hF]; exact mem_singleton _)
  have h1 : (1 : ℝ) ∈ (⊤ : PointedCone ℝ ℝ).lineal := mem_lineal.2 ⟨trivial, trivial⟩
  rw [h] at h1
  exact one_ne_zero ((Submodule.mem_bot _).1 h1)

/-- The cone `{0}` alone is not a decomposition of `[0, ∞)`: the cones must cover `C`. -/
theorem not_exists_coneDecomposition_Ici_bot :
    ¬ ∃ F : ConeDecomposition lat1 ⊥ (Ici (0 : ℝ)), F.cones = {⊥} := by
  rintro ⟨F, hF⟩
  have h1 : (1 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 zero_le_one
  rw [← F.iUnion_eq, hF] at h1
  simp at h1

/-- No `{±1}`-invariant decomposition of `[0, ∞)` contains the ray: `-1` maps it to `(-∞, 0]`. -/
theorem not_exists_coneDecomposition_neg :
    ¬ ∃ F : ConeDecomposition lat1 (Subgroup.zpowers (LinearEquiv.neg ℝ)) (Ici (0 : ℝ)),
      ray1 ∈ F.cones := by
  rintro ⟨F, hF⟩
  have hm := F.map_mem _ (Subgroup.mem_zpowers _) ray1 hF
  have h : (-1 : ℝ) ∈ ⋃ σ ∈ F.cones, (σ : Set ℝ) :=
    mem_biUnion hm (by rw [PointedCone.coe_map]; exact ⟨1, mem_ray1.2 zero_le_one, by simp⟩)
  rw [F.iUnion_eq] at h
  norm_num at h

/-- The cones are rational: for the lattice `0` there is no decomposition of `[0, ∞)`. -/
theorem not_nonempty_coneDecomposition_bot :
    ¬ Nonempty (ConeDecomposition (⊥ : Submodule ℤ ℝ) ⊥ (Ici 0)) := by
  rintro ⟨F⟩
  obtain ⟨σ, hσ, h1⟩ := mem_iUnion₂.1 (F.iUnion_eq.superset (mem_Ici.2 (zero_le_one (α := ℝ))))
  obtain ⟨s, hs, rfl⟩ := F.rational σ hσ
  have h : hull ℝ (s : Set ℝ) ≤ ⊥ := Submodule.span_le.2 fun x hx ↦ (Submodule.mem_bot _).1 (hs hx)
  exact one_ne_zero ((Submodule.mem_bot _).1 (h h1))

/-- The ray `ℝ_{≥0} = hull {1}` is simplicial (Mathlib's `PointedCone.IsSimplicial`). -/
theorem isSimplicial_ray1 : ray1.IsSimplicial :=
  IsSimplicial.hull (toFinite _) (LinearIndepOn.singleton one_ne_zero)

/-- The whole line is not simplicial (Mathlib's `PointedCone.IsSimplicial`): an independent set
in `ℝ` has at most one point, and the hull of one point misses `1` or `-1`. -/
theorem not_isSimplicial_top : ¬ (⊤ : PointedCone ℝ ℝ).IsSimplicial := by
  rintro ⟨s, -, hli, hs⟩
  obtain ⟨a, ha⟩ : s.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have h1 : (1 : ℝ) ∈ hull ℝ (∅ : Set ℝ) := hs ▸ Submodule.mem_top
    simp at h1
  have hsa : s ⊆ {a} := fun b hb ↦ by
    by_contra hba
    have hp := (LinearIndepOn.pair_iff id (Ne.symm hba)).1 (hli.mono (pair_subset ha hb)) b (-a)
      (by simp only [id, smul_eq_mul]; ring)
    exact hba (hp.1.trans (neg_eq_zero.1 hp.2).symm)
  have hsub : (⊤ : PointedCone ℝ ℝ) ≤ hull ℝ {a} := hs ▸ Submodule.span_mono hsa
  obtain ⟨⟨c, hc⟩, h1⟩ := Submodule.mem_span_singleton.1 (hsub (Submodule.mem_top (x := (1 : ℝ))))
  obtain ⟨⟨d, hd⟩, h2⟩ := Submodule.mem_span_singleton.1 (hsub (Submodule.mem_top (x := (-1 : ℝ))))
  rw [Nonneg.mk_smul, smul_eq_mul] at h1 h2
  have hcd : c + d = 0 := by linear_combination c * h2 - d * h1
  have hc0 : c = 0 := by linarith
  rw [hc0, zero_mul] at h1
  exact zero_ne_one h1

/-- The model decomposition is simplicial (`{0} = hull ∅`, the ray `hull {1}`). -/
theorem sl2Decomp_isSimplicial : sl2Decomp.IsSimplicial := by
  rintro σ (rfl | rfl)
  · exact ⟨∅, finite_empty, linearIndepOn_empty ℝ id, by simp⟩
  · exact isSimplicial_ray1

/-- The lattice `ℤ³ ⊆ ℝ³`. -/
def lat3 : Submodule ℤ (ℝ × ℝ × ℝ) where
  carrier := {v | ∃ a b c : ℤ, v = ((a : ℝ), (b : ℝ), (c : ℝ))}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by push_cast; rfl⟩
  zero_mem' := ⟨0, 0, 0, by ext <;> simp⟩
  smul_mem' := by
    rintro k _ ⟨a, b, c, rfl⟩
    exact ⟨k * a, k * b, k * c, by ext <;> simp [zsmul_eq_mul]⟩

/-- The generators `(±1, 0, 1)`, `(0, ±1, 1)` of the cone over a square. -/
abbrev sqGens : Set (ℝ × ℝ × ℝ) := {(1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1)}

/-- The cone over a square `hull {(±1, 0, 1), (0, ±1, 1)} = {|x| + |y| ≤ z}`: four rays in `ℝ³`. -/
abbrev sqCone : PointedCone ℝ (ℝ × ℝ × ℝ) := hull ℝ sqGens

theorem sqCone_le {v : ℝ × ℝ × ℝ} (hv : v ∈ sqCone) :
    v.1 + v.2.1 ≤ v.2.2 ∧ v.1 - v.2.1 ≤ v.2.2 ∧ -v.1 + v.2.1 ≤ v.2.2 ∧ -v.1 - v.2.1 ≤ v.2.2 := by
  induction hv using Submodule.span_induction with
  | mem t ht =>
    simp only [sqGens, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  | smul c a _ ha =>
    obtain ⟨c, hc⟩ := c
    simp only [Nonneg.mk_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain ⟨h1, h2, h3, h4⟩ := ha
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hc,
        mul_le_mul_of_nonneg_left h3 hc, mul_le_mul_of_nonneg_left h4 hc]

theorem lineal_sqCone : sqCone.lineal = ⊥ := eq_bot_iff.2 fun v hv ↦ by
  rw [mem_lineal] at hv
  obtain ⟨h1, h2, h3, h4⟩ := sqCone_le hv.1
  obtain ⟨h1', h2', h3', h4'⟩ := sqCone_le hv.2
  simp only [Prod.fst_neg, Prod.snd_neg] at h1' h2' h3' h4'
  refine (Submodule.mem_bot _).2 (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> linarith

theorem sqGens_subset : sqGens ⊆ lat3 := by
  rintro v (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨1, 0, 1, by norm_num⟩
  · exact ⟨0, 1, 1, by norm_num⟩
  · exact ⟨-1, 0, 1, by norm_num⟩
  · exact ⟨0, -1, 1, by norm_num⟩

/-- The decomposition of the cone over a square into its faces (`Λ = ℤ³`, `Γ = 1`). -/
def sqDecomp : ConeDecomposition lat3 ⊥ (sqCone : Set (ℝ × ℝ × ℝ)) :=
  pairDecomp lat3 sqGens sqGens (toFinite _) (toFinite _) sqGens_subset sqGens_subset sqCone
    IsFaceOf.rfl IsFaceOf.rfl inf_le_left lineal_sqCone lineal_sqCone _ (union_self _)

/-- The cone over a square is not simplicial: each of the four linear forms `z ∓ x`, `z ∓ y`
vanishes on exactly one ray of the cone, so an independent generating set would need four
points of `ℝ³`. -/
theorem not_isSimplicial_sqCone : ¬ sqCone.IsSimplicial := by
  rintro ⟨s, -, hli, hs⟩
  have hle : ∀ t ∈ s, _ := fun t ht ↦ sqCone_le (hs ▸ subset_hull ht)
  let ℓ : Fin 4 → (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    ![form3 (-1) 0 1, form3 0 (-1) 1, form3 1 0 1, form3 0 1 1]
  let g : Fin 4 → ℝ × ℝ × ℝ := ![(1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1)]
  have hex : ∀ k : Fin 4, ∃ t ∈ s, t ≠ 0 ∧ ℓ k t = 0 := by
    intro k
    refine exists_mem_ne_zero_of_apply_eq_zero (ℓ k) (fun t ht ↦ ?_) (v := g k) ?_ ?_ ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hle t ht
      fin_cases k <;> simp [ℓ, form3_apply] <;> linarith
    · rw [hs]
      fin_cases k <;> exact subset_hull (by simp [g])
    · fin_cases k <;> simp [g]
    · fin_cases k <;> simp [ℓ, g, form3_apply]
  choose t hts ht0 htℓ using hex
  have hzero : ∀ v ∈ s, ∀ i j : Fin 4, i ≠ j → ℓ i v = 0 → ℓ j v = 0 → v = 0 := by
    intro v hv i j hij hi hj
    obtain ⟨h1, h2, h3, h4⟩ := hle v hv
    obtain ⟨x, y, z⟩ := v
    simp only at h1 h2 h3 h4
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      fin_cases i <;> fin_cases j <;> simp [ℓ, form3_apply] at hi hj hij ⊢ <;> linarith
  have hinj : Function.Injective t := fun i j hij ↦ by
    by_contra hne
    exact ht0 j (hzero _ (hts j) i j hne (hij ▸ htℓ i) (htℓ j))
  have hli' : LinearIndependent ℝ t :=
    (linearIndepOn_id_range_iff hinj).1 (hli.mono (range_subset_iff.2 hts))
  have h43 := hli'.fintype_card_le_finrank
  simp at h43

/-- The face decomposition of the cone over a square is a cone decomposition that is not
simplicial. -/
theorem not_isSimplicial_sqDecomp : ¬ sqDecomp.IsSimplicial :=
  fun h ↦ not_isSimplicial_sqCone (h _ (Or.inl IsFaceOf.rfl))

/-- The ray `ℝ_{≥0}` is unimodular for `ℤ ⊆ ℝ`: it is the hull of the integral basis `{1}`. -/
theorem isUnimodular_ray1 : ray1.IsUnimodular lat1 := by
  have : Nonempty (Fin (Module.finrank ℝ ℝ)) := ⟨⟨0, by simp⟩⟩
  refine ⟨basis1.reindex (finCongr (Module.finrank_self ℝ).symm), ?_⟩
  have h : (fun i ↦ ((basis1.reindex (finCongr (Module.finrank_self ℝ).symm) i : lat1) : ℝ)) =
      fun _ ↦ 1 := funext fun i ↦ by simp [basis1, Module.Basis.span_apply]
  rw [h, range_const]

/-- The model decomposition is smooth: its only top-dimensional cone, the ray, is unimodular;
the cone `{0}` is not top-dimensional (and is not unimodular). -/
theorem sl2Decomp_isSmooth : sl2Decomp.IsSmooth := by
  rintro σ (rfl | rfl) hdim
  · have h0 : Submodule.span ℝ ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = ⊥ :=
      Submodule.span_eq_bot.2 fun x hx ↦ (Submodule.mem_bot _).1 hx
    rw [h0, finrank_bot, Module.finrank_self] at hdim
    exact absurd hdim zero_ne_one
  · exact isUnimodular_ray1

/-- The lattice `ℤ² ⊆ ℝ²`. -/
def lat2 : Submodule ℤ (ℝ × ℝ) where
  carrier := {v | ∃ m n : ℤ, v = ((m : ℝ), (n : ℝ))}
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    exact ⟨m + m', n + n', by push_cast; rfl⟩
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  smul_mem' := by
    rintro c _ ⟨m, n, rfl⟩
    exact ⟨c * m, c * n, by ext <;> simp [zsmul_eq_mul]⟩

theorem mem_lat2 (v : ℝ × ℝ) : v ∈ lat2 ↔ ∃ m n : ℤ, v = ((m : ℝ), (n : ℝ)) := Iff.rfl

/-- The wedge `hull {(1, 0), (1, 2)}` in `ℝ²`, simplicial of index `2` for `ℤ²`. -/
abbrev wedge : PointedCone ℝ (ℝ × ℝ) := hull ℝ {((1 : ℝ), (0 : ℝ)), (1, 2)}

theorem wedge_nonneg (v : ℝ × ℝ) (hv : v ∈ wedge) : 0 ≤ v.2 ∧ 0 ≤ 2 * v.1 - v.2 := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩, rfl⟩ := Submodule.mem_span_pair.1 hv
  rw [Nonneg.mk_smul, Nonneg.mk_smul]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> nlinarith

/-- The wedge `hull {(1, 0), (1, 2)}` is not unimodular for `ℤ²` (its edges span a sublattice of
index `2`), although it is the hull of an `ℝ`-basis of `ℝ²`. -/
theorem not_isUnimodular_wedge : ¬ wedge.IsUnimodular lat2 := by
  unfold PointedCone.IsUnimodular
  rw [finrank_prod_two]
  rintro ⟨b, hb⟩
  have hmem : ∀ v ∈ wedge, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      x • (b 0 : ℝ × ℝ) + y • (b 1 : ℝ × ℝ) = v := by
    intro v hv
    rw [hb] at hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
    refine ⟨c 0, c 1, (c 0).2, (c 1).2, ?_⟩
    rw [← hc, Fin.sum_univ_two, Nonneg.coe_smul, Nonneg.coe_smul]
  have hbw : ∀ i, (b i : ℝ × ℝ) ∈ wedge := fun i ↦ by
    rw [hb]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m0, n0, e0⟩ := (mem_lat2 _).1 (b 0).2
  obtain ⟨m1, n1, e1⟩ := (mem_lat2 _).1 (b 1).2
  have w0 := wedge_nonneg _ (hbw 0)
  have w1 := wedge_nonneg _ (hbw 1)
  rw [e0] at w0
  rw [e1] at w1
  dsimp only at w0 w1
  obtain ⟨x0, y0, hx0, hy0, h0⟩ := hmem (1, 0) (Submodule.subset_span (mem_insert _ _))
  obtain ⟨x1, y1, hx1, hy1, h1⟩ :=
    hmem (1, 2) (Submodule.subset_span (mem_insert_of_mem _ rfl))
  rw [e0, e1] at h0 h1
  have h0a := congrArg Prod.fst h0
  have h0b := congrArg Prod.snd h0
  have h1a := congrArg Prod.fst h1
  have h1b := congrArg Prod.snd h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0a h0b
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1a h1b
  have hw := congrArg Subtype.val (b.sum_repr ⟨(0, 1), (mem_lat2 _).2 ⟨0, 1, by simp⟩⟩)
  rw [Fin.sum_univ_two] at hw
  simp only [Submodule.coe_add, Submodule.coe_smul, e0, e1] at hw
  have hwb := congrArg Prod.snd hw
  simp only [Prod.snd_add, Prod.smul_snd] at hwb
  simp only [zsmul_eq_mul] at hwb
  set k0 := b.repr ⟨(0, 1), (mem_lat2 _).2 ⟨0, 1, by simp⟩⟩ 0
  set k1 := b.repr ⟨(0, 1), (mem_lat2 _).2 ⟨0, 1, by simp⟩⟩ 1
  have hk : k0 * n0 + k1 * n1 = 1 := by exact_mod_cast hwb
  have t0 : x0 * n0 = 0 := by nlinarith [mul_nonneg hx0 w0.1, mul_nonneg hy0 w1.1]
  have t1 : y0 * n1 = 0 := by nlinarith [mul_nonneg hx0 w0.1, mul_nonneg hy0 w1.1]
  have hψ : x1 * (2 * m0 - n0) + y1 * (2 * m1 - n1) = 0 := by linear_combination 2 * h1a - h1b
  have t2 : x1 * (2 * m0 - n0) = 0 := by nlinarith [mul_nonneg hx1 w0.2, mul_nonneg hy1 w1.2]
  have t3 : y1 * (2 * m1 - n1) = 0 := by nlinarith [mul_nonneg hx1 w0.2, mul_nonneg hy1 w1.2]
  by_cases hx : x0 = 0
  · have hy : y0 ≠ 0 := by rintro rfl; rw [hx] at h0a; simp at h0a
    have hn1 : (n1 : ℝ) = 0 := (mul_eq_zero.1 t1).resolve_left hy
    have hx1' : x1 ≠ 0 := by rintro rfl; rw [hn1] at h1b; simp at h1b
    have hn0 : (n0 : ℝ) = 2 * m0 := by linarith [(mul_eq_zero.1 t2).resolve_left hx1']
    have hn1' : n1 = 0 := by exact_mod_cast hn1
    have hn0' : n0 = 2 * m0 := by exact_mod_cast hn0
    have h2 : (2 : ℤ) ∣ 1 := ⟨k0 * m0, by linear_combination -hk + k0 * hn0' + k1 * hn1'⟩
    norm_num at h2
  · have hn0 : (n0 : ℝ) = 0 := (mul_eq_zero.1 t0).resolve_left hx
    have hy1' : y1 ≠ 0 := by rintro rfl; rw [hn0] at h1b; simp at h1b
    have hn1 : (n1 : ℝ) = 2 * m1 := by linarith [(mul_eq_zero.1 t3).resolve_left hy1']
    have hn0' : n0 = 0 := by exact_mod_cast hn0
    have hn1' : n1 = 2 * m1 := by exact_mod_cast hn1
    have h2 : (2 : ℤ) ∣ 1 := ⟨k1 * m1, by linear_combination -hk + k0 * hn0' + k1 * hn1'⟩
    norm_num at h2

theorem lineal_wedge : wedge.lineal = ⊥ := eq_bot_iff.2 fun v hv ↦ by
  rw [mem_lineal] at hv
  have h := wedge_nonneg _ hv.1
  have h' := wedge_nonneg _ hv.2
  simp only [Prod.fst_neg, Prod.snd_neg] at h'
  refine (Submodule.mem_bot _).2 (Prod.ext ?_ ?_) <;> simp <;> linarith [h.1, h.2, h'.1, h'.2]

theorem wedgeGens_subset : ({((1 : ℝ), (0 : ℝ)), (1, 2)} : Set (ℝ × ℝ)) ⊆ lat2 := by
  rintro v (rfl | rfl)
  · exact ⟨1, 0, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩

/-- The decomposition `{0, ray (1,0), ray (1,2), wedge}` of the wedge into its faces (`Λ = ℤ²`,
`Γ = 1`). -/
def wedgeDecomp : ConeDecomposition lat2 ⊥ (wedge : Set (ℝ × ℝ)) :=
  pairDecomp lat2 _ _ (toFinite _) (toFinite _) wedgeGens_subset wedgeGens_subset wedge
    IsFaceOf.rfl IsFaceOf.rfl inf_le_left lineal_wedge lineal_wedge _ (union_self _)

theorem linearIndepOn_wedgeGens :
    LinearIndepOn ℝ id ({((1 : ℝ), (0 : ℝ)), (1, 2)} : Set (ℝ × ℝ)) := by
  refine (LinearIndepOn.pair_iff id (by norm_num)).2 fun a b h ↦ ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [id, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  constructor <;> linarith

/-- The wedge decomposition is simplicial (its cones are hulls of subsets of `{(1,0), (1,2)}`). -/
theorem wedgeDecomp_isSimplicial : wedgeDecomp.IsSimplicial :=
  pairDecomp_isSimplicial linearIndepOn_wedgeGens linearIndepOn_wedgeGens

/-- The wedge decomposition is simplicial but not smooth: its top-dimensional cone, the wedge, is
not unimodular for `ℤ²` (index `2`). -/
theorem not_isSmooth_wedgeDecomp : ¬ wedgeDecomp.IsSmooth := by
  intro h
  have hspan : Submodule.span ℝ (wedge : Set (ℝ × ℝ)) = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ (wedge : Set (ℝ × ℝ)) := subset_hull (by simp)
    have h12 : ((1 : ℝ), (2 : ℝ)) ∈ (wedge : Set (ℝ × ℝ)) := subset_hull (by simp)
    have hv : v = (v.1 - v.2 / 2) • ((1 : ℝ), (0 : ℝ)) + (v.2 / 2) • ((1 : ℝ), (2 : ℝ)) := by
      ext <;> simp
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h10))
      (Submodule.smul_mem _ _ (Submodule.subset_span h12))
  refine not_isUnimodular_wedge (h wedge (Or.inl IsFaceOf.rfl) ?_)
  rw [hspan, finrank_top]

/-- The model is subordinate to the closed strata `[0, ∞)` and `{0}`. -/
theorem sl2Decomp_isSubordinate : sl2Decomp.IsSubordinate {Ici 0, {0}} := by
  rintro S (rfl | rfl)
  · ext x
    simp only [mem_iUnion, exists_prop, SetLike.mem_coe, mem_Ici]
    refine ⟨fun hx ↦ ⟨ray1, Or.inr rfl, fun y hy ↦ mem_ray1.1 hy, mem_ray1.2 hx⟩, ?_⟩
    rintro ⟨σ, -, hsub, hx⟩
    exact hsub hx
  · ext x
    simp only [mem_iUnion, exists_prop, SetLike.mem_coe, mem_singleton_iff]
    refine ⟨fun hx ↦ ⟨⊥, Or.inl rfl, fun y hy ↦ (Submodule.mem_bot _).1 hy, ?_⟩, ?_⟩
    · rw [hx]
      exact zero_mem _
    · rintro ⟨σ, -, hsub, hx⟩
      exact hsub hx

/-- No decomposition of `[0, ∞)` is subordinate to the open cone `(0, ∞)`: every cone contains
`0`, so no cone lies in `(0, ∞)`. -/
theorem not_isSubordinate_Ioi (F : ConeDecomposition lat1 ⊥ (Ici (0 : ℝ))) :
    ¬ F.IsSubordinate {Ioi 0} := by
  intro h
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.2 one_pos
  rw [h _ rfl] at h1
  simp only [mem_iUnion, exists_prop] at h1
  obtain ⟨σ, -, hsub, -⟩ := h1
  exact lt_irrefl _ (mem_Ioi.1 (hsub (zero_mem σ)))

open scoped MatrixGroups in
/-- The group `SL(2, ℤ)`, acting on the matrices by conjugation. -/
def adSL : Subgroup (Equiv.Perm (Matrix (Fin 2) (Fin 2) ℝ)) :=
  Subgroup.map ((MulAction.toPermHom (ConjAct (GL (Fin 2) ℝ)) (Matrix (Fin 2) (Fin 2) ℝ)).comp
    ConjAct.toConjAct.toMonoidHom) 𝒮ℒ

theorem zero_of_mem_adSL {γ : Equiv.Perm (Matrix (Fin 2) (Fin 2) ℝ)} (h : γ ∈ adSL) : γ 0 = 0 := by
  obtain ⟨g, -, rfl⟩ := h
  exact (congrArg (· * _) (mul_zero _)).trans (zero_mul _)

/-- The space `z_P = ℝ` in the Lie algebra, where `P` is the standard parabolic subgroup of `SL_2`
conjugated by an element `s` of `SL(2, ℤ)`. -/
def cuspLie (s : adSL) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := s.1 !![0, t; 0, 0]

theorem cuspLie_injective (s : adSL) : Function.Injective (cuspLie s) := fun _ _ h ↦
  congrFun (congrFun (s.1.injective h) 0) 1

theorem cuspLie_zero (s : adSL) : cuspLie s 0 = 0 :=
  (congrArg s.1 (by ext i j; fin_cases i <;> fin_cases j <;> rfl)).trans (zero_of_mem_adSL s.2)

theorem image_cuspLie_bot (s : adSL) : cuspLie s '' ((⊥ : PointedCone ℝ ℝ) : Set ℝ) = {0} := by
  rw [Submodule.bot_coe, image_singleton, cuspLie_zero]

open scoped MatrixGroups in
/-- The lower triangular matrices are a parabolic subgroup that is conjugate to the standard one. -/
theorem exists_cuspLie_eq_lower : ∃ s : adSL, ∀ t, cuspLie s t = !![0, 0; -t, 0] := by
  refine ⟨⟨_, ⟨_, ⟨ModularGroup.S, rfl⟩, rfl⟩⟩, fun t ↦ ?_⟩
  change (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S).1 * !![0, t; 0, 0] *
    (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)⁻¹.1 = _
  rw [← map_inv, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_S,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_image_cuspLie_eq (s s' : adSL) (S : Set ℝ) :
    ∃ γ ∈ adSL, γ '' (cuspLie s '' S) = cuspLie s' '' S :=
  ⟨s'.1 * s.1⁻¹, mul_mem s'.2 (inv_mem s.2), by
    rw [← image_comp]
    exact image_congr fun t _ ↦ congrArg s'.1 (s.1.symm_apply_apply _)⟩

/-- No element of `SL(2, ℤ)` carries one of the two cones of a parabolic subgroup into a smaller one
of the same or of another parabolic subgroup. -/
theorem exists_adSL_image_subset_iff (s s' : adSL) {σ τ : PointedCone ℝ ℝ} (hσ : σ = ⊥ ∨ σ = ray1)
    (hτ : τ = ⊥ ∨ τ = ray1) :
    (∃ γ ∈ adSL, γ '' (cuspLie s '' σ) ⊆ cuspLie s' '' τ) ↔ σ ≤ τ := by
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hσ with rfl | rfl
    · exact bot_le
    rcases hτ with rfl | rfl
    · rw [image_cuspLie_bot] at h
      have h₁ : γ (cuspLie s 1) = γ (cuspLie s 0) :=
        (h (mem_image_of_mem _ (mem_image_of_mem _ (mem_ray1.2 zero_le_one)))).trans
          (h (mem_image_of_mem _ (mem_image_of_mem _ (mem_ray1.2 le_rfl)))).symm
      exact absurd (cuspLie_injective s (γ.injective h₁)) one_ne_zero
    · exact le_rfl
  · obtain ⟨γ, hγ, h'⟩ := exists_image_cuspLie_eq s s' σ
    exact ⟨γ, hγ, h'.trans_subset (image_mono h)⟩

theorem exists_adSL_image_eq_iff (s s' : adSL) {σ τ : PointedCone ℝ ℝ} (hσ : σ = ⊥ ∨ σ = ray1)
    (hτ : τ = ⊥ ∨ τ = ray1) : (∃ γ ∈ adSL, γ '' (cuspLie s '' σ) = cuspLie s' '' τ) ↔ σ = τ := by
  refine ⟨fun ⟨γ, hγ, h⟩ ↦ le_antisymm
    ((exists_adSL_image_subset_iff s s' hσ hτ).1 ⟨γ, hγ, h.subset⟩)
    ((exists_adSL_image_subset_iff s' s hτ hσ).1 ⟨γ⁻¹, inv_mem hγ, ?_⟩),
    fun h ↦ h ▸ exists_image_cuspLie_eq s s' _⟩
  rw [← h, ← image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one, image_id]

/-- The cone decomposition data of the modular curve, for the group `SL(2, ℤ)` and a finite family
of parabolic subgroups of `SL_2`, all of them conjugate. -/
def sl2ConeData {ι : Type*} [Finite ι] (s : ι → adSL) : ToroidalConeData (fun _ : ι ↦ ℝ) adSL
    (fun i ↦ cuspLie (s i)) (fun _ ↦ lat1) (fun _ ↦ ⊥) (fun _ ↦ Ici 0) (fun _ ↦ {Ici 0, {0}}) where
  decomp _ := sl2Decomp
  isSubordinate _ := sl2Decomp_isSubordinate
  exists_perm _ g hg := ⟨1, one_mem _, fun v ↦ by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  compatible := by
    have key : ∀ S : Set ℝ, S ∈ ({Ici 0, {0}} : Set (Set ℝ)) →
        ∃ c : PointedCone ℝ ℝ, (c = ⊥ ∨ c = ray1) ∧ S = c := by
      rintro S (rfl | rfl)
      · exact ⟨ray1, .inr rfl, Set.ext fun x ↦ mem_ray1.symm⟩
      · exact ⟨⊥, .inl rfl, Submodule.bot_coe.symm⟩
    intro i j S hS S' hS' γ hγ h
    obtain ⟨c, hc, rfl⟩ := key S hS
    obtain ⟨c', hc', rfl⟩ := key S' hS'
    obtain rfl := (exists_adSL_image_eq_iff _ _ hc hc').1 ⟨γ, hγ, h⟩
    have hσ : ∀ σ ∈ sl2Decomp.cones, (σ : Set ℝ) ⊆ c →
        γ '' (cuspLie (s i) '' σ) = cuspLie (s j) '' σ := by
      rintro σ (rfl | rfl) hσc
      · rw [image_cuspLie_bot, image_cuspLie_bot, image_singleton, zero_of_mem_adSL hγ]
      · rcases hc with rfl | rfl
        · exact absurd (le_bot_iff.1 hσc) ray1_ne_bot
        · exact h
    ext T
    exact exists_congr fun σ ↦ and_congr_right fun h₁ ↦ and_congr_right fun h₂ ↦ by rw [hσ σ h₁ h₂]

/-- The `SL_2` cone data are simplicial, so they are the data `Σ` of Goresky §3.2. -/
theorem sl2ConeData_isSimplicial {ι : Type*} [Finite ι] (s : ι → adSL) :
    (sl2ConeData s).IsSimplicial :=
  fun _ ↦ sl2Decomp_isSimplicial

/-- With the open cone `(0, ∞)` as a closed stratum there is no cone decomposition data. -/
theorem not_nonempty_toroidalConeData_Ioi :
    ¬ Nonempty (ToroidalConeData (ι := Unit) (fun _ ↦ ℝ) ⊥ (fun _ ↦ id) (fun _ ↦ lat1)
      (fun _ ↦ ⊥) (fun _ ↦ Ici 0) (fun _ ↦ {Ioi 0})) := by
  rintro ⟨D⟩
  exact not_isSubordinate_Ioi (D.decomp ()) (D.isSubordinate ())

/-- Compatibility: if an element of `Γ` carries a closed stratum for `i` to one for `j`, it carries
the cones inside the one to cones inside the other. -/
theorem exists_cone_of_image_eq {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] {H : Type*} {Γ : Subgroup (Equiv.Perm H)} {e : ∀ i, V i → H}
    {Λ : ∀ i, Submodule ℤ (V i)} {ΓP : ∀ i, Subgroup (V i ≃ₗ[ℝ] V i)} {C : ∀ i, Set (V i)}
    {strata : ∀ i, Set (Set (V i))} (D : ToroidalConeData V Γ e Λ ΓP C strata) {i j : ι}
    {S : Set (V i)} {S' : Set (V j)} (hS : S ∈ strata i) (hS' : S' ∈ strata j)
    {γ : Equiv.Perm H} (hγ : γ ∈ Γ) (h : γ '' (e i '' S) = e j '' S')
    {σ : PointedCone ℝ (V i)} (hσ : σ ∈ (D.decomp i).cones) (hσS : (σ : Set (V i)) ⊆ S) :
    ∃ σ' ∈ (D.decomp j).cones, (σ' : Set (V j)) ⊆ S' ∧ e j '' σ' = γ '' (e i '' σ) := by
  obtain ⟨σ', h1, h2, h3⟩ := (D.compatible i j S hS S' hS' γ hγ h).subset ⟨σ, hσ, hσS, rfl⟩
  exact ⟨σ', h1, h2, h3.symm⟩

/-- The quadrant `hull {(1,0), (0,1)} = [0, ∞)²`. -/
abbrev quadCone : PointedCone ℝ (ℝ × ℝ) := hull ℝ {((1 : ℝ), (0 : ℝ)), (0, 1)}

/-- The cone `hull {(1,0), (1,1)} = {0 ≤ y ≤ x}` below the diagonal. -/
abbrev lowCone : PointedCone ℝ (ℝ × ℝ) := hull ℝ {((1 : ℝ), (0 : ℝ)), (1, 1)}

/-- The cone `hull {(1,1), (0,1)} = {0 ≤ x ≤ y}` above the diagonal. -/
abbrev highCone : PointedCone ℝ (ℝ × ℝ) := hull ℝ {((1 : ℝ), (1 : ℝ)), (0, 1)}

/-- The diagonal ray `hull {(1,1)}`. -/
abbrev diagRay : PointedCone ℝ (ℝ × ℝ) := hull ℝ {((1 : ℝ), (1 : ℝ))}

theorem quadCone_le {v : ℝ × ℝ} (hv : v ∈ quadCone) : 0 ≤ v.1 ∧ 0 ≤ v.2 :=
  ⟨by simpa [form2_apply] using nonneg_of_mem_hull (form2 1 0) (by simp [form2_apply]) hv,
    by simpa [form2_apply] using nonneg_of_mem_hull (form2 0 1) (by simp [form2_apply]) hv⟩

theorem lowCone_le {v : ℝ × ℝ} (hv : v ∈ lowCone) : 0 ≤ v.2 ∧ v.2 ≤ v.1 :=
  ⟨by simpa [form2_apply] using nonneg_of_mem_hull (form2 0 1) (by simp [form2_apply]) hv,
    by simpa [form2_apply] using nonneg_of_mem_hull (form2 1 (-1)) (by simp [form2_apply]) hv⟩

theorem highCone_le {v : ℝ × ℝ} (hv : v ∈ highCone) : 0 ≤ v.1 ∧ v.1 ≤ v.2 :=
  ⟨by simpa [form2_apply] using nonneg_of_mem_hull (form2 1 0) (by simp [form2_apply]) hv,
    by simpa [form2_apply] using nonneg_of_mem_hull (form2 (-1) 1) (by simp [form2_apply]) hv⟩

theorem mem_diagRay {v : ℝ × ℝ} : v ∈ diagRay ↔ 0 ≤ v.1 ∧ v.1 = v.2 := by
  refine ⟨fun hv ↦ ⟨?_, ?_⟩, fun ⟨h0, h⟩ ↦ Submodule.mem_span_singleton.2 ⟨⟨v.1, h0⟩, ?_⟩⟩
  · simpa [form2_apply] using nonneg_of_mem_hull (form2 1 0) (by simp [form2_apply]) hv
  · have h1 := nonneg_of_mem_hull (form2 1 (-1)) (by simp [form2_apply]) hv
    have h2 := nonneg_of_mem_hull (form2 (-1) 1) (by simp [form2_apply]) hv
    simp only [form2_apply] at h1 h2
    linarith
  · ext <;> simp [Nonneg.mk_smul, h]

theorem lineal_quadCone : quadCone.lineal = ⊥ := eq_bot_iff.2 fun v hv ↦ by
  rw [mem_lineal] at hv
  have h := quadCone_le hv.1
  have h' := quadCone_le hv.2
  simp only [Prod.fst_neg, Prod.snd_neg] at h'
  refine (Submodule.mem_bot _).2 (Prod.ext ?_ ?_) <;> simp <;> linarith [h.1, h.2, h'.1, h'.2]

theorem lowCone_le_quadCone : lowCone ≤ quadCone := fun v hv ↦ by
  have h := lowCone_le hv
  refine Submodule.mem_span_pair.2 ⟨⟨v.1, by linarith⟩, ⟨v.2, h.1⟩, ?_⟩
  ext <;> simp [Nonneg.mk_smul]

theorem highCone_le_quadCone : highCone ≤ quadCone := fun v hv ↦ by
  have h := highCone_le hv
  refine Submodule.mem_span_pair.2 ⟨⟨v.1, h.1⟩, ⟨v.2, by linarith⟩, ?_⟩
  ext <;> simp [Nonneg.mk_smul]

theorem lineal_eq_bot_of_le_quadCone {σ : PointedCone ℝ (ℝ × ℝ)} (h : σ ≤ quadCone) :
    σ.lineal = ⊥ := eq_bot_iff.2 fun v hv ↦ by
  rw [mem_lineal] at hv
  have hv' : v ∈ quadCone.lineal := mem_lineal.2 ⟨h hv.1, h hv.2⟩
  rwa [lineal_quadCone] at hv'

theorem diagRay_isFaceOf_lowCone : diagRay.IsFaceOf lowCone := by
  refine ⟨Submodule.span_mono (by simp), fun {x y a} hx hy ha hxy ↦ ?_⟩
  have hx' := lowCone_le hx
  have hy' := lowCone_le hy
  have h := (mem_diagRay.1 hxy).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  refine mem_diagRay.2 ⟨by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx'.2 ha.le]

theorem diagRay_isFaceOf_highCone : diagRay.IsFaceOf highCone := by
  refine ⟨Submodule.span_mono (by simp), fun {x y a} hx hy ha hxy ↦ ?_⟩
  have hx' := highCone_le hx
  have hy' := highCone_le hy
  have h := (mem_diagRay.1 hxy).2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  refine mem_diagRay.2 ⟨hx'.1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx'.2 ha.le]

theorem lowCone_inf_highCone : lowCone ⊓ highCone ≤ diagRay := fun v hv ↦ by
  have h1 := lowCone_le hv.1
  have h2 := highCone_le hv.2
  exact mem_diagRay.2 ⟨h2.1, by linarith⟩

theorem lowCone_union_highCone :
    (lowCone : Set (ℝ × ℝ)) ∪ highCone = quadCone := by
  refine subset_antisymm (union_subset lowCone_le_quadCone highCone_le_quadCone) fun v hv ↦ ?_
  have h := quadCone_le hv
  rcases le_total v.2 v.1 with hle | hle
  · refine Or.inl (Submodule.mem_span_pair.2 ⟨⟨v.1 - v.2, by linarith⟩, ⟨v.2, h.2⟩, ?_⟩)
    ext <;> simp [Nonneg.mk_smul]
  · refine Or.inr (Submodule.mem_span_pair.2 ⟨⟨v.1, h.1⟩, ⟨v.2 - v.1, by linarith⟩, ?_⟩)
    ext <;> simp [Nonneg.mk_smul]

theorem lowGens_subset : ({((1 : ℝ), (0 : ℝ)), (1, 1)} : Set (ℝ × ℝ)) ⊆ lat2 := by
  rintro v (rfl | rfl)
  · exact ⟨1, 0, by norm_num⟩
  · exact ⟨1, 1, by norm_num⟩

theorem highGens_subset : ({((1 : ℝ), (1 : ℝ)), (0, 1)} : Set (ℝ × ℝ)) ⊆ lat2 := by
  rintro v (rfl | rfl)
  · exact ⟨1, 1, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

theorem quadGens_subset : ({((1 : ℝ), (0 : ℝ)), (0, 1)} : Set (ℝ × ℝ)) ⊆ lat2 := by
  rintro v (rfl | rfl)
  · exact ⟨1, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩

/-- The fan subdividing `[0, ∞)²` by the diagonal: the faces of `{0 ≤ y ≤ x}` and `{0 ≤ x ≤ y}`. -/
def quadFan : ConeDecomposition lat2 ⊥ (quadCone : Set (ℝ × ℝ)) :=
  pairDecomp lat2 _ _ (toFinite _) (toFinite _) lowGens_subset highGens_subset diagRay
    diagRay_isFaceOf_lowCone diagRay_isFaceOf_highCone lowCone_inf_highCone
    (lineal_eq_bot_of_le_quadCone lowCone_le_quadCone)
    (lineal_eq_bot_of_le_quadCone highCone_le_quadCone) _ lowCone_union_highCone

/-- The decomposition of `[0, ∞)²` into the faces of the quadrant (no diagonal ray). -/
def quadFaces : ConeDecomposition lat2 ⊥ (quadCone : Set (ℝ × ℝ)) :=
  pairDecomp lat2 _ _ (toFinite _) (toFinite _) quadGens_subset quadGens_subset quadCone
    IsFaceOf.rfl IsFaceOf.rfl inf_le_left lineal_quadCone lineal_quadCone _ (union_self _)

/-- Compatibility excludes data: two classes sharing the closed stratum `[0, ∞)²` (in a common
`H = ℝ²`) cannot carry the fan with the diagonal ray and the fan without it. -/
theorem not_exists_toroidalConeData_quadFan_quadFaces :
    ¬ ∃ D : ToroidalConeData (ι := Bool) (fun _ ↦ ℝ × ℝ) ⊥ (fun _ ↦ id) (fun _ ↦ lat2)
      (fun _ ↦ ⊥) (fun _ ↦ (quadCone : Set (ℝ × ℝ))) (fun _ ↦ {(quadCone : Set (ℝ × ℝ))}),
      D.decomp true = quadFan ∧ D.decomp false = quadFaces := by
  rintro ⟨D, h1, h2⟩
  have hdt : diagRay ∈ (D.decomp true).cones := by
    rw [h1]
    exact (Or.inl diagRay_isFaceOf_lowCone : diagRay.IsFaceOf lowCone ∨ _)
  have hm : (diagRay : Set (ℝ × ℝ)) ∈
      {T | ∃ σ ∈ (D.decomp true).cones, (σ : Set (ℝ × ℝ)) ⊆ quadCone ∧ T = id '' σ} :=
    ⟨diagRay, hdt, fun v hv ↦ lowCone_le_quadCone (diagRay_isFaceOf_lowCone.le hv), by simp⟩
  have hc := D.compatible true false _ (mem_singleton _) _ (mem_singleton _) 1 (one_mem _)
    (image_id _)
  simp only [Equiv.Perm.coe_one, image_id] at hc hm
  rw [hc, h2] at hm
  obtain ⟨σ, hσ, -, hσD⟩ := hm
  obtain rfl : σ = diagRay := SetLike.coe_injective hσD.symm
  have hf : diagRay.IsFaceOf quadCone :=
    (hσ : diagRay.IsFaceOf quadCone ∨ diagRay.IsFaceOf quadCone).elim id id
  have h10 := hf.mem_of_add_mem_left (x := ((1 : ℝ), (0 : ℝ))) (y := ((0 : ℝ), (1 : ℝ)))
    (subset_hull (by simp)) (subset_hull (by simp)) (mem_diagRay.2 (by norm_num))
  norm_num [mem_diagRay] at h10

/-- The ray `ℝ_{≤0} = hull {-1}`. -/
abbrev rayNeg : PointedCone ℝ ℝ := hull ℝ {-1}

theorem mem_rayNeg {x : ℝ} : x ∈ rayNeg ↔ x ≤ 0 := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun hx ↦ ⟨⟨-x, by linarith⟩, by
    simp [Nonneg.mk_smul]⟩⟩
  rintro ⟨⟨a, ha⟩, rfl⟩
  simpa [Nonneg.mk_smul] using ha

theorem lineal_rayNeg : rayNeg.lineal = ⊥ :=
  eq_bot_iff.2 fun x hx ↦ by
    rw [mem_lineal, mem_rayNeg, mem_rayNeg] at hx
    exact (Submodule.mem_bot _).2 (by linarith [hx.1, hx.2])

/-- The fan of `ℙ¹` in `ℝ`: the cones `{0}`, `ℝ_{≥0}` and `ℝ_{≤0}`, covering `ℝ` (`Λ = ℤ`,
`Γ = 1`). Two non-conjugate nonzero cones. -/
def p1Decomp : ConeDecomposition lat1 ⊥ (univ : Set ℝ) :=
  pairDecomp lat1 {1} {-1} (toFinite _) (toFinite _) (by simpa using one_mem_lat1)
    (by simpa using neg_mem one_mem_lat1) ⊥ (bot_isFaceOf_of_lineal lineal_ray1)
    (bot_isFaceOf_of_lineal lineal_rayNeg)
    (fun x hx ↦ (Submodule.mem_bot _).2 (le_antisymm (mem_rayNeg.1 hx.2) (mem_ray1.1 hx.1)))
    lineal_ray1 lineal_rayNeg _ (by
      refine eq_univ_of_forall fun x ↦ ?_
      rcases le_total 0 x with h | h
      · exact Or.inl (mem_ray1.2 h)
      · exact Or.inr (mem_rayNeg.2 h))

theorem nonempty_coneDecomposition_univ :
    Nonempty (ConeDecomposition lat1 ⊥ (univ : Set ℝ)) :=
  ⟨p1Decomp⟩

/-- Cone decomposition data with two non-conjugate nonzero cones over one cusp: the `ℙ¹` fan,
with closed strata `ℝ` (the cusp) and `{0}` (the interior `X`). -/
def p1ConeData : ToroidalConeData (ι := Unit) (fun _ ↦ ℝ) ⊥ (fun _ ↦ id) (fun _ ↦ lat1)
    (fun _ ↦ ⊥) (fun _ ↦ univ) (fun _ ↦ {univ, {0}}) where
  decomp _ := p1Decomp
  isSubordinate _ := by
    rintro S (rfl | rfl)
    · refine subset_antisymm (fun x _ ↦ ?_) (iUnion₂_subset fun σ _ ↦ iUnion_subset fun h ↦ h)
      rcases le_total 0 x with h | h
      · exact mem_iUnion₂.2 ⟨ray1, Or.inl IsFaceOf.rfl, mem_iUnion.2 ⟨subset_univ _,
          mem_ray1.2 h⟩⟩
      · exact mem_iUnion₂.2 ⟨rayNeg, Or.inr IsFaceOf.rfl, mem_iUnion.2 ⟨subset_univ _,
          mem_rayNeg.2 h⟩⟩
    · refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun σ _ ↦ iUnion_subset fun h ↦ h)
      rw [mem_singleton_iff.1 hx]
      exact mem_iUnion₂.2 ⟨⊥, Or.inl (bot_isFaceOf_of_lineal lineal_ray1),
        mem_iUnion.2 ⟨fun y hy ↦ (Submodule.mem_bot _).1 hy, zero_mem _⟩⟩
  exists_perm _ g hg := ⟨1, one_mem _, fun v ↦ by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  compatible := by
    rintro ⟨⟩ ⟨⟩ S - S' - γ hγ h
    rw [Subgroup.mem_bot.1 hγ] at h ⊢
    simp only [Equiv.Perm.coe_one, image_id] at h ⊢
    rw [h]

/-- The `ℙ¹` cone data are simplicial (two rays and `{0}`). -/
theorem p1ConeData_isSimplicial : p1ConeData.IsSimplicial := fun _ ↦
  (pairDecomp_isSimplicial (LinearIndepOn.singleton one_ne_zero)
    (LinearIndepOn.singleton (by norm_num)) : p1Decomp.IsSimplicial)

/-- Rational polyhedral data that are not simplicial: the faces of the cone over a square in `ℝ³`
(`Λ = ℤ³`, `Γ = 1`), with the one closed stratum `sqCone`. -/
def sqConeData : ToroidalConeData (ι := Unit) (fun _ ↦ ℝ × ℝ × ℝ) ⊥ (fun _ ↦ id) (fun _ ↦ lat3)
    (fun _ ↦ ⊥) (fun _ ↦ (sqCone : Set (ℝ × ℝ × ℝ))) (fun _ ↦ {(sqCone : Set (ℝ × ℝ × ℝ))}) where
  decomp _ := sqDecomp
  isSubordinate _ := by
    rintro S rfl
    refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun σ _ ↦ iUnion_subset fun h ↦ h)
    exact mem_iUnion₂.2 ⟨sqCone, Or.inl IsFaceOf.rfl, mem_iUnion.2 ⟨subset_rfl, hx⟩⟩
  exists_perm _ g hg := ⟨1, one_mem _, fun v ↦ by rw [Subgroup.mem_bot.1 hg]; rfl⟩
  compatible := by
    rintro ⟨⟩ ⟨⟩ S - S' - γ hγ h
    rw [Subgroup.mem_bot.1 hγ] at h ⊢
    simp only [Equiv.Perm.coe_one, image_id] at h ⊢
    rw [h]

/-- Cone decomposition data need not be simplicial: the data over the cone over a square are
not (`ToroidalConeData.IsSimplicial` is a separate predicate). -/
theorem not_isSimplicial_sqConeData : ¬ sqConeData.IsSimplicial :=
  fun h ↦ not_isSimplicial_sqDecomp (h ())

/-- A toroidal compactification forces `X^BB` to be compact (the image of `X^tor_Σ`). -/
theorem compactSpace_of_toroidalCompactification {XBB : Type*} [TopologicalSpace XBB]
    {X : Set XBB} {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] {H : Type*} {Γ : Subgroup (Equiv.Perm H)} {e : ∀ i, V i → H}
    {Λ : ∀ i, Submodule ℤ (V i)} {ΓP : ∀ i, Subgroup (V i ≃ₗ[ℝ] V i)} {C : ∀ i, Set (V i)}
    {strata : ∀ i, Set (Set (V i))} {bb : ∀ i, Set (V i) → Set XBB}
    {Sig : ToroidalConeData V Γ e Λ ΓP C strata}
    (T : ToroidalCompactification.{0} XBB X bb Sig) : CompactSpace XBB :=
  ⟨by
    rw [← T.surjective_toBB.range_eq, ← image_univ]
    exact isCompact_univ.image T.continuous_toBB⟩

/-- If there is no proper rational parabolic subgroup, then `X = Γ \ D` is compact and is its own
toroidal compactification. -/
theorem nonempty_homeomorph_of_isEmpty {XBB : Type} [TopologicalSpace XBB] {X : Set XBB}
    {bb : Empty → Set ℝ → Set XBB} {Sig : ToroidalConeData (fun _ : Empty ↦ ℝ) ⊥ (fun _ ↦ id)
      (fun _ ↦ ⊥) (fun _ ↦ ⊥) (fun _ ↦ ∅) (fun _ ↦ ∅)}
    (T : ToroidalCompactification.{0} XBB X bb Sig) : Nonempty (T.carrier ≃ₜ XBB) := by
  have hX : X = univ := by
    rw [← compl_empty_iff, ← image_preimage_eq Xᶜ T.surjective_toBB, ← T.iUnion_stratum,
      iUnion_of_empty, image_empty]
  subst hX
  exact ⟨(Homeomorph.Set.univ _).symm.trans
    ((T.isHomeomorph_restrictPreimage.homeomorph _).trans (Homeomorph.Set.univ _))⟩

/-- A toroidal compactification may be taken over non-simplicial (rational polyhedral) data: over
the cone over a square, the non-simplicial cone `sqCone` has a (nonempty) stratum. -/
theorem exists_stratum_not_isSimplicial_sqConeData {XBB : Type*} [TopologicalSpace XBB]
    {X : Set XBB} {bb : Unit → Set (ℝ × ℝ × ℝ) → Set XBB}
    (T : ToroidalCompactification.{0} XBB X bb sqConeData) :
    ∃ σ : (sqConeData.decomp ()).cones, ¬ σ.1.IsSimplicial ∧ (T.stratum () σ).Nonempty :=
  ⟨⟨sqCone, Or.inl IsFaceOf.rfl⟩, not_isSimplicial_sqCone, T.stratum_nonempty () _⟩

/-- The ray, as a cone of the model data. -/
def rayCone {ι : Type*} [Finite ι] (s : ι → adSL) (i : ι) : ((sl2ConeData s).decomp i).cones :=
  ⟨ray1, show ray1 ∈ ({⊥, ray1} : Set _) from Or.inr rfl⟩

open Classical in
/-- The Baily–Borel strata of the `SL_2` model: the closed stratum `{0}` (the cone of `G`) gives
`X = ℕ`, the closed stratum `[0, ∞)` gives the cusp `∞`. -/
def sl2BB : Unit → Set ℝ → Set (OnePoint ℕ) :=
  fun _ S ↦ if S = {0} then range ((↑) : ℕ → OnePoint ℕ) else {OnePoint.infty}

theorem Ici_ne_singleton_zero : Ici (0 : ℝ) ≠ {0} := fun h ↦ by
  have h1 : (1 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 zero_le_one
  rw [h] at h1
  exact one_ne_zero h1

/-- The local-chart law excludes the toy `ℕ ∪ {∞}` over the `SL_2` data (`X = ℕ`, the former
degenerate `π = id` witness): a point `n` of `X` is isolated in `X^tor`, so the finite fibre of
its chart over it is open, and a point of `U_0(ℂ) × ℂ^m = ℂ^× × ℂ^m` would be isolated. -/
theorem not_nonempty_toroidalCompactification_onePoint :
    ¬ Nonempty (ToroidalCompactification.{0} (OnePoint ℕ) (range ((↑) : ℕ → OnePoint ℕ)) sl2BB
      (sl2ConeData fun _ ↦ 1)) := by
  rintro ⟨T⟩
  let botCone : ((sl2ConeData fun _ ↦ 1).decomp ()).cones := ⟨⊥, Or.inl rfl⟩
  obtain ⟨x, hx⟩ := T.stratum_nonempty () botCone
  have hxX : T.toBB x ∈ range ((↑) : ℕ → OnePoint ℕ) := by
    rw [show T.stratum () botCone = _ from T.stratum_bot () (Or.inl rfl)] at hx
    exact hx
  obtain ⟨n, hn⟩ := hxX
  have hsing : T.toBB ⁻¹' {(n : OnePoint ℕ)} = {x} := by
    refine subset_antisymm (fun y hy ↦ ?_) (by rintro _ rfl; exact hn.symm)
    have hy : T.toBB y = n := hy
    have h : (⟨y, n, hy.symm⟩ : T.toBB ⁻¹' range ((↑) : ℕ → OnePoint ℕ)) = ⟨x, n, hn⟩ :=
      T.isHomeomorph_restrictPreimage.injective (Subtype.ext (hy.trans hn))
    exact congrArg Subtype.val h
  have hno : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    rw [← image_singleton]
    exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
  have hxo : IsOpen ({x} : Set T.carrier) := hsing ▸ hno.preimage T.continuous_toBB
  obtain ⟨m, W, _, φ, hφ, G, _, _, _, -, p, hp, -, ⟨w0, hw0⟩, hfib, -⟩ :=
    T.localToricChart () botCone x hx
  have hO : IsOpen (p ⁻¹' {x}) := hxo.preimage hp
  have hfin : (p ⁻¹' {x}).Finite := (finite_range fun g : G ↦ g • w0).subset
    fun w hw ↦ (hfib w0 w).1 (hw0.trans (mem_singleton_iff.1 hw).symm)
  have : T2Space (TorusChart lat1 ⊥) := inferInstanceAs (T2Space
    {f : Multiplicative (dualMonoid lat1 ⊥) → ℂ // f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b})
  have : T2Space W := hφ.isEmbedding.t2Space
  have hw0o : IsOpen ({w0} : Set W) := by
    have h := hO.inter (hfin.subset (sdiff_subset (t := {w0}))).isClosed.isOpen_compl
    convert h using 1
    ext w
    constructor
    · rintro rfl
      exact ⟨hw0, fun h ↦ h.2 rfl⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 ⟨h1, hne⟩
  have h1 : IsOpen ({(φ w0).1} : Set (TorusChart lat1 ⊥)) := by
    have h := isOpenMap_fst _ (hφ.isOpenMap _ hw0o)
    rwa [image_singleton, image_singleton] at h
  exact not_isOpen_singleton_torusChart_bot _ h1

section ModularCurve

open scoped MatrixGroups UpperHalfPlane Real

/-- The modular curve `Y(1) = SL(2, ℤ)\ℍ`, the quotient of `ℍ` by the image `𝒮ℒ` of `SL(2, ℤ)` in
`GL(2, ℝ)`. It is Hausdorff since `𝒮ℒ` acts properly discontinuously. -/
abbrev Y1 : Type := MulAction.orbitRel.Quotient 𝒮ℒ ℍ

/-- `Y(1)` is locally compact: an open quotient of `ℍ`. -/
instance locallyCompactSpace_Y1 : LocallyCompactSpace Y1 :=
  MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace

/-- `Im (γ • w) ≤ max (Im w) (Im w)⁻¹` for `γ ∈ SL(2, ℤ)`: `Im (γ • w) = Im w / |c w + d|²` with
`(c, d) ≠ 0` integral, and `|c w + d|² ≥ 1` if `c = 0`, `≥ (Im w)²` otherwise. -/
theorem im_smul_le (γ : SL(2, ℤ)) (w : ℍ) : (γ • w).im ≤ max w.im w.im⁻¹ := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.det_coe
  have hy := w.im_pos
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, add_zero]
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by rintro h; rw [hc, h] at hdet; simp at hdet
    have hd1 : (1 : ℝ) ≤ (d : ℝ) * d := by
      have : (1 : ℤ) ≤ d * d := by nlinarith [Int.one_le_abs hd, abs_mul_abs_self d]
      exact_mod_cast this
    rw [hc]
    refine le_max_of_le_left ?_
    simp only [Int.cast_zero, zero_mul, zero_add, mul_zero, add_zero]
    exact div_le_self hy.le hd1
  · have hc1 : (1 : ℝ) ≤ (c : ℝ) * c := by
      have : (1 : ℤ) ≤ c * c := by nlinarith [Int.one_le_abs hc, abs_mul_abs_self c]
      exact_mod_cast this
    have hcy : (c : ℝ) * w.im ≠ 0 := mul_ne_zero (by exact_mod_cast hc) hy.ne'
    have hpos : 0 < (c : ℝ) * w.im * ((c : ℝ) * w.im) := mul_self_pos.2 hcy
    refine le_max_of_le_right ?_
    rw [div_le_iff₀ (by nlinarith [mul_self_nonneg ((c : ℝ) * w.re + d)]), inv_mul_eq_div,
      le_div_iff₀ hy]
    nlinarith [mul_self_nonneg ((c : ℝ) * w.re + d), mul_le_mul_of_nonneg_right hc1
      (mul_self_nonneg w.im)]

/-- The image in `Y(1)` of the band `1/n < Im τ < n`. -/
def band (n : ℕ) : Set Y1 :=
  Quotient.mk _ '' {w : ℍ | w.im < n ∧ (n : ℝ)⁻¹ < w.im}

/-- `Y(1)` is not compact: the open bands exhaust it, but `i (n + 1)` lies in no band `≤ n`, as
every point of its orbit has imaginary part `≤ n + 1` (`im_smul_le`). -/
instance noncompactSpace_Y1 : NoncompactSpace Y1 := by
  refine ⟨fun h ↦ ?_⟩
  have hopen : ∀ n, IsOpen (band n) := fun n ↦ MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
    ((isOpen_lt UpperHalfPlane.continuous_im continuous_const).inter
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  have hcov : univ ⊆ ⋃ n, band n := by
    rintro y -
    induction y using Quotient.inductionOn with
    | h w =>
      obtain ⟨n, hn⟩ := exists_nat_gt (max w.im w.im⁻¹)
      refine mem_iUnion.2 ⟨n, w, ⟨(le_max_left _ _).trans_lt hn, ?_⟩, rfl⟩
      rw [inv_lt_comm₀ ((w.im_pos.trans_le (le_max_left _ _)).trans hn) w.im_pos]
      exact (le_max_right _ _).trans_lt hn
  have hdir : Directed (· ⊆ ·) band := Monotone.directed_le fun m n hmn ↦ by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    have hm : (0 : ℝ) < m := w.im_pos.trans h1
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨w, ⟨h1.trans_le hmn', (inv_anti₀ hm hmn').trans_lt h2⟩, rfl⟩
  obtain ⟨n, hn⟩ := h.elim_directed_cover band hopen hcov hdir
  let z : ℍ := ⟨((n : ℂ) + 1) * Complex.I, by simp; positivity⟩
  obtain ⟨w, ⟨h1, h2⟩, hw⟩ := hn (mem_univ (Quotient.mk _ z))
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := Quotient.exact hw.symm
  have hle := im_smul_le γ w
  change γ • w = z at hγ
  rw [hγ] at hle
  have hz : z.im = n + 1 := by simp [z]
  have hw0 := w.im_pos
  rw [hz] at hle
  rcases le_max_iff.1 hle with h | h
  · linarith
  · have : w.im⁻¹ < n := by
      rw [inv_lt_comm₀ hw0 (hw0.trans h1)]; exact h2
    linarith

/-- A point of `Y(1)`: the orbit of `i`. -/
def y1I : Y1 := Quotient.mk _ UpperHalfPlane.I

/-- Near `w ∈ ℍ`, `ℍ → Y(1)` is the quotient by the finite stabiliser of `w`: an open `V ∋ w`
stable under the stabiliser, such that `γ • v ∈ V` for `v ∈ V` forces `γ • w = w`. -/
theorem exists_nhds_stabilizer (w : ℍ) : ∃ V : Set ℍ, IsOpen V ∧ w ∈ V ∧
    ((MulAction.stabilizer 𝒮ℒ w : Subgroup 𝒮ℒ) : Set 𝒮ℒ).Finite ∧
    (∀ s ∈ MulAction.stabilizer 𝒮ℒ w, ∀ v ∈ V, s • v ∈ V) ∧
    ∀ γ : 𝒮ℒ, ∀ v ∈ V, γ • v ∈ V → γ • w = w := by
  obtain ⟨K, hK, hKw⟩ := exists_compact_mem_nhds w
  have hF := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hK
  have hN : ∀ γ : 𝒮ℒ, γ • w ≠ w → ∃ N : Set ℍ, IsOpen N ∧ w ∈ N ∧ ∀ v ∈ N, γ • v ∉ N := by
    intro γ hγ
    obtain ⟨A, B, hA, hB, hwA, hwB, hAB⟩ := t2_separation (Ne.symm hγ)
    exact ⟨A ∩ (γ • ·) ⁻¹' B, hA.inter (hB.preimage (continuous_const_smul γ)), ⟨hwA, hwB⟩,
      fun v hv hv' ↦ disjoint_left.1 hAB hv'.1 hv.2⟩
  choose! N hNo hNw hNd using hN
  let F := {γ : 𝒮ℒ | ((γ • ·) '' K ∩ K).Nonempty ∧ γ • w ≠ w}
  let V0 := interior K ∩ ⋂ γ ∈ F, N γ
  have hV0 : IsOpen V0 := isOpen_interior.inter
    ((hF.subset fun γ h ↦ h.1).isOpen_biInter fun γ h ↦ hNo γ h.2)
  have hwV0 : w ∈ V0 := ⟨mem_interior_iff_mem_nhds.2 hKw, mem_iInter₂.2 fun γ h ↦ hNw γ h.2⟩
  have h1 : IsCompact ({w} : Set ℍ) := isCompact_singleton
  have hS : ((MulAction.stabilizer 𝒮ℒ w : Subgroup 𝒮ℒ) : Set 𝒮ℒ).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) h1 h1).subset
      fun γ hγ ↦ ⟨w, ⟨w, rfl, MulAction.mem_stabilizer_iff.1 hγ⟩, rfl⟩
  refine ⟨⋂ s ∈ ((MulAction.stabilizer 𝒮ℒ w : Subgroup 𝒮ℒ) : Set 𝒮ℒ), (s • ·) ⁻¹' V0,
    hS.isOpen_biInter fun s _ ↦ hV0.preimage (continuous_const_smul s),
    mem_iInter₂.2 fun s hs ↦ by
      simpa [MulAction.mem_stabilizer_iff.1 hs] using hwV0, hS, ?_, ?_⟩
  · intro t ht v hv
    refine mem_iInter₂.2 fun s hs ↦ ?_
    simp only [mem_preimage, smul_smul]
    exact mem_iInter₂.1 hv (s * t) (mul_mem hs ht)
  · intro γ v hv hγv
    have hv0 : v ∈ V0 := by simpa using mem_iInter₂.1 hv 1 (one_mem _)
    have hγv0 : γ • v ∈ V0 := by simpa using mem_iInter₂.1 hγv 1 (one_mem _)
    by_contra hγ
    have hmem : γ ∈ F := ⟨⟨γ • v, mem_image_of_mem _ (interior_subset hv0.1),
      interior_subset hγv0.1⟩, hγ⟩
    exact hNd γ hγ v (mem_iInter₂.1 hv0.2 γ hmem) (mem_iInter₂.1 hγv0.2 γ hmem)

/-- The local toric chart of `Y(1) ⊆ Y(1) ∪ {∞}` (stratum of `{0}`): near the orbit of `w`,
`Y(1)` is the quotient of an open `V ∋ w` of `ℍ ⊆ ℂ^× = U_0(ℂ)` by the finite stabiliser. -/
theorem chart_bot (S : Set (OnePoint Y1)) (hS : S = range ((↑) : Y1 → OnePoint Y1))
    (x : OnePoint Y1) (hx : x ∈ S) :
    ∃ (m : ℕ) (W : Type) (_ : TopologicalSpace W)
      (φ : W → TorusChart lat1 ⊥ × (Fin m → ℂ)), IsOpenEmbedding φ ∧
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G W),
      (∀ g : G, Continuous fun w : W ↦ g • w) ∧
    ∃ p : W → OnePoint Y1, Continuous p ∧ IsOpenMap p ∧ x ∈ Set.range p ∧
      (∀ w w', p w = p w' ↔ ∃ g : G, g • w = w') ∧
      ∀ w, p w ∈ S ↔ (φ w).1 ∈ TorusChart.closedOrbit lat1 ⊥ := by
  subst hS
  obtain ⟨y, rfl⟩ := hx
  induction y using Quotient.inductionOn with | h w => ?_
  obtain ⟨V, hVo, hwV, hfin, hVS, hVkey⟩ := exists_nhds_stabilizer w
  let act : MulAction (MulAction.stabilizer 𝒮ℒ w) V :=
    { smul := fun s v ↦ ⟨(s : 𝒮ℒ) • (v : ℍ), hVS s s.2 v v.2⟩
      one_smul := fun v ↦ Subtype.ext (one_smul 𝒮ℒ (v : ℍ))
      mul_smul := fun s t v ↦ Subtype.ext (mul_smul (s : 𝒮ℒ) t (v : ℍ)) }
  refine ⟨0, V, inferInstance, fun v ↦ (Homeomorph.prodUnique _ _).symm (chartBot v),
    (Homeomorph.prodUnique _ _).symm.isOpenEmbedding.comp
      (isOpenEmbedding_chartBot.comp hVo.isOpenEmbedding_subtypeVal),
    MulAction.stabilizer 𝒮ℒ w, inferInstance, hfin.to_subtype, act, fun g ↦ ?_,
    fun v ↦ ((Quotient.mk _ (v : ℍ) : Y1) : OnePoint Y1), ?_, ?_, ⟨⟨w, hwV⟩, rfl⟩, ?_, ?_⟩
  · exact ((continuous_const_smul (g : 𝒮ℒ)).comp continuous_subtype_val).subtype_mk _
  · exact OnePoint.continuous_coe.comp (continuous_quotient_mk'.comp continuous_subtype_val)
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap.comp
      (MulAction.isOpenQuotientMap_quotientMk.isOpenMap.comp hVo.isOpenMap_subtype_val)
  · intro v v'
    constructor
    · intro h
      obtain ⟨γ, hγ⟩ := Quotient.exact (OnePoint.coe_injective h)
      have hγw : γ • w = w := hVkey γ v' v'.2 (by
        rw [show γ • (v' : ℍ) = v from hγ]; exact v.2)
      refine ⟨⟨γ⁻¹, inv_mem (MulAction.mem_stabilizer_iff.2 hγw)⟩, Subtype.ext ?_⟩
      show γ⁻¹ • (v : ℍ) = v'
      rw [← hγ, inv_smul_smul]
    · rintro ⟨g, rfl⟩
      refine congrArg (fun y : Y1 ↦ (y : OnePoint Y1)) ?_
      exact Quotient.sound (s := MulAction.orbitRel 𝒮ℒ ℍ)
        (show (v : ℍ) ∈ MulAction.orbit 𝒮ℒ ((g : 𝒮ℒ) • (v : ℍ)) from
          ⟨(g : 𝒮ℒ)⁻¹, inv_smul_smul (g : 𝒮ℒ) (v : ℍ)⟩)
  · intro v
    refine iff_of_true (mem_range_self _) fun a ↦ iff_of_true ?_ fun u hu ↦ ?_
    · exact zpow_ne_zero _ (v : ℍ).ne_zero
    · rw [mem_bot_lat1 hu, map_zero]

/-- The `q`-coordinate `z ↦ e^{2πiz}`. -/
def expC (z : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * z)

theorem continuous_expC : Continuous expC :=
  Complex.continuous_exp.comp (continuous_const.mul continuous_id)

theorem expC_eq_expC_iff {z z' : ℂ} : expC z = expC z' ↔ ∃ n : ℤ, z = z' + n := by
  have h : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [expC, expC, Complex.exp_eq_exp_iff_exists_int]
  exact exists_congr fun n ↦
    ⟨fun e ↦ mul_left_cancel₀ h (by rw [e]; ring), fun e ↦ by rw [e]; ring⟩

theorem norm_expC (z : ℂ) : ‖expC z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [expC, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- The branch `q ↦ log q / 2πi` of the inverse of `expC`. -/
def tauOf (q : ℂ) : ℂ := ((2 * π)⁻¹ : ℝ) • (-Complex.I * Complex.log q)

theorem im_tauOf (q : ℂ) : (tauOf q).im = -Real.log ‖q‖ / (2 * π) := by
  simp [tauOf, Complex.log_re]
  ring

theorem expC_tauOf {q : ℂ} (hq : q ≠ 0) : expC (tauOf q) = q := by
  have h2 : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : 2 * π * Complex.I * tauOf q = Complex.log q := by
    rw [tauOf, Complex.real_smul]
    push_cast
    calc 2 * (π : ℂ) * Complex.I * ((2 * (π : ℂ))⁻¹ * (-Complex.I * Complex.log q)) =
        (2 * (π : ℂ) * (2 * (π : ℂ))⁻¹) * (-(Complex.I * Complex.I)) * Complex.log q := by ring
      _ = Complex.log q := by rw [mul_inv_cancel₀ h2, Complex.I_mul_I]; ring
  rw [expC, e, Complex.exp_log hq]

theorem im_tauOf_pos {q : ℂ} (hq : q ≠ 0) (hq1 : ‖q‖ < 1) : 0 < (tauOf q).im := by
  rw [im_tauOf]
  exact div_pos (by linarith [Real.log_neg (norm_pos_iff.2 hq) hq1]) (by positivity)

/-- The radius `e^{-2π}` of the `q`-disc, the image of `Im τ > 1`. -/
def rCusp : ℝ := Real.exp (-(2 * π))

theorem rCusp_lt_one : rCusp < 1 := by
  rw [rCusp, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by linarith [Real.pi_pos])

theorem one_lt_im_tauOf {q : ℂ} (hq : q ≠ 0) (hq' : ‖q‖ < rCusp) : 1 < (tauOf q).im := by
  have hlog : Real.log ‖q‖ < -(2 * π) := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hq)).2 hq'
  rw [im_tauOf, lt_div_iff₀ (by positivity)]
  linarith

/-- `ℂ → Y(1)`, the orbit of `z` when `Im z > 0` (the value elsewhere is not used). -/
def mkC (z : ℂ) : Y1 :=
  if h : 0 < z.im then Quotient.mk _ ⟨z, h⟩ else Quotient.mk _ UpperHalfPlane.I

theorem mkC_coe (τ : ℍ) : mkC τ = Quotient.mk _ τ := by
  unfold mkC
  rw [dif_pos (show 0 < (τ : ℂ).im from τ.im_pos)]

theorem continuousAt_mkC {z : ℂ} (hz : 0 < z.im) : ContinuousAt mkC z := by
  have h : mkC ∘ ((↑) : ℍ → ℂ) = Quotient.mk _ := funext mkC_coe
  exact (UpperHalfPlane.isOpenEmbedding_coe.continuousAt_iff (g := mkC) (x := ⟨z, hz⟩)).1
    (h ▸ continuous_quotient_mk'.continuousAt)

theorem mk_eq_of_int (τ τ' : ℍ) (n : ℤ) (h : (τ : ℂ) = τ' + n) :
    (Quotient.mk _ τ : Y1) = Quotient.mk _ τ' := by
  refine Quotient.sound (s := MulAction.orbitRel 𝒮ℒ ℍ) ⟨⟨_, ModularGroup.T ^ n, rfl⟩, ?_⟩
  change ModularGroup.T ^ n • τ' = τ
  rw [UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd, h]
  push_cast
  ring

theorem mkC_eq_of_expC_eq {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (h : expC z = expC z') :
    mkC z = mkC z' := by
  obtain ⟨n, hn⟩ := expC_eq_expC_iff.1 h
  have := mk_eq_of_int ⟨z, hz⟩ ⟨z', hz'⟩ n hn
  rw [← mkC_coe, ← mkC_coe] at this
  exact this

/-- If `Im τ, Im (γ • τ) > 1` for `γ ∈ SL(2, ℤ)`, then `c = 0`: otherwise
`Im (γ • τ) ≤ 1 / Im τ`. -/
theorem c_eq_zero_of_one_lt_im {γ : SL(2, ℤ)} {w : ℍ} (hw : 1 < w.im) (hγw : 1 < (γ • w).im) :
    γ 1 0 = 0 := by
  by_contra hc
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply] at hγw
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, Complex.add_im,
    Complex.mul_im, add_zero] at hγw
  set c : ℤ := γ 1 0
  set d : ℤ := γ 1 1
  have hc1 : (1 : ℝ) ≤ (c : ℝ) * c := by
    have : (1 : ℤ) ≤ c * c := by nlinarith [Int.one_le_abs hc, abs_mul_abs_self c]
    exact_mod_cast this
  have hden : w.im * w.im ≤ (c * w.re + d) * (c * w.re + d) + c * w.im * (c * w.im) := by
    nlinarith [mul_self_nonneg ((c : ℝ) * w.re + d),
      mul_le_mul_of_nonneg_right hc1 (mul_self_nonneg w.im)]
  rw [lt_div_iff₀ (by nlinarith)] at hγw
  nlinarith

/-- Two points with `Im > 1` in one `SL(2, ℤ)`-orbit differ by an integer translation. -/
theorem exists_int_of_mk_eq {τ τ' : ℍ} (h1 : 1 < τ.im) (h1' : 1 < τ'.im)
    (h : (Quotient.mk _ τ : Y1) = Quotient.mk _ τ') : ∃ n : ℤ, (τ : ℂ) = τ' + n := by
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := Quotient.exact h
  change γ • τ' = τ at hγ
  have hc : γ 1 0 = 0 := c_eq_zero_of_one_lt_im h1' (by rw [hγ]; exact h1)
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero (g := γ) hc
  refine ⟨n, ?_⟩
  rw [← hγ, hn, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
  push_cast
  ring

theorem isOpen_band (n : ℕ) : IsOpen (band n) :=
  MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
    ((isOpen_lt UpperHalfPlane.continuous_im continuous_const).inter
      (isOpen_lt continuous_const UpperHalfPlane.continuous_im))

/-- A compact subset of `Y(1)` lies in some band `1/n < Im τ < n`. -/
theorem exists_subset_band {K : Set Y1} (hK : IsCompact K) : ∃ n, K ⊆ band n := by
  have hcov : K ⊆ ⋃ n, band n := by
    rintro y -
    induction y using Quotient.inductionOn with
    | h w =>
      obtain ⟨n, hn⟩ := exists_nat_gt (max w.im w.im⁻¹)
      refine mem_iUnion.2 ⟨n, w, ⟨(le_max_left _ _).trans_lt hn, ?_⟩, rfl⟩
      rw [inv_lt_comm₀ ((w.im_pos.trans_le (le_max_left _ _)).trans hn) w.im_pos]
      exact (le_max_right _ _).trans_lt hn
  have hdir : Directed (· ⊆ ·) band := Monotone.directed_le fun m n hmn ↦ by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    have hm : (0 : ℝ) < m := w.im_pos.trans h1
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨w, ⟨h1.trans_le hmn', (inv_anti₀ hm hmn').trans_lt h2⟩, rfl⟩
  exact hK.elim_directed_cover band isOpen_band hcov hdir

theorem im_lt_of_mk_mem_band {τ : ℍ} {n : ℕ} (h : (Quotient.mk _ τ : Y1) ∈ band n) :
    τ.im < n := by
  obtain ⟨w, ⟨h1, h2⟩, hw⟩ := h
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := Quotient.exact hw.symm
  change γ • w = τ at hγ
  have hle := im_smul_le γ w
  rw [hγ] at hle
  have hw0 := w.im_pos
  have hinv : w.im⁻¹ < n := by rw [inv_lt_comm₀ hw0 (hw0.trans h1)]; exact h2
  exact hle.trans_lt (max_lt h1 hinv)

open Classical in
/-- The inverse of the `q`-disc chart at the cusp: `0 ↦ ∞`, `q ↦ [log q / 2πi]`. -/
def pCusp (q : ℂ) : OnePoint Y1 :=
  if q = 0 then OnePoint.infty else ((mkC (tauOf q) : Y1) : OnePoint Y1)

theorem pCusp_zero : pCusp 0 = OnePoint.infty := by simp [pCusp]

theorem pCusp_of_ne {q : ℂ} (hq : q ≠ 0) : pCusp q = ((mkC (tauOf q) : Y1) : OnePoint Y1) := by
  simp [pCusp, hq]

theorem pCusp_expC (τ : ℍ) : pCusp (expC τ) = ((Quotient.mk _ τ : Y1) : OnePoint Y1) := by
  have h0 : expC τ ≠ 0 := Complex.exp_ne_zero _
  have him : 0 < (tauOf (expC τ)).im := by
    rw [im_tauOf, norm_expC, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ (by positivity)]
    exact τ.im_pos
  rw [pCusp_of_ne h0, ← mkC_coe, mkC_eq_of_expC_eq him τ.im_pos (expC_tauOf h0)]

theorem continuousAt_pCusp_of_ne {q0 : ℂ} (h0 : q0 ≠ 0) (h1 : ‖q0‖ < 1) :
    ContinuousAt pCusp q0 := by
  have hc : ∀ {q}, q ∈ Complex.slitPlane → ContinuousAt tauOf q := fun hs ↦ by
    show ContinuousAt (((2 * π)⁻¹ : ℝ) • fun q : ℂ ↦ -Complex.I * Complex.log q) _
    exact ((continuousAt_clog hs).const_mul (-Complex.I)).const_smul _
  obtain ⟨L, hLc, hLe, hLim⟩ : ∃ L : ℂ → ℂ, ContinuousAt L q0 ∧ (∀ q ≠ 0, expC (L q) = q) ∧
      ∀ q, (L q).im = (tauOf q).im := by
    by_cases hs : q0 ∈ Complex.slitPlane
    · exact ⟨tauOf, hc hs, fun q hq ↦ expC_tauOf hq, fun _ ↦ rfl⟩
    · have hs' : -q0 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        push Not at hs
        have hre : q0.re ≠ 0 := fun h ↦ h0 (Complex.ext h hs.2)
        exact Or.inl (by simpa using lt_of_le_of_ne hs.1 hre)
      refine ⟨fun q ↦ tauOf (-q) + 1 / 2, ((hc hs').comp continuous_neg.continuousAt).add
        continuousAt_const, fun q hq ↦ ?_, fun q ↦ by simp [im_tauOf]⟩
      rw [expC, mul_add, Complex.exp_add, ← expC, expC_tauOf (neg_ne_zero.2 hq),
        show 2 * π * Complex.I * (1 / 2) = π * Complex.I by ring, Complex.exp_pi_mul_I]
      ring
  have hpos : 0 < (L q0).im := by rw [hLim]; exact im_tauOf_pos h0 h1
  have hev : pCusp =ᶠ[𝓝 q0] fun q ↦ ((mkC (L q) : Y1) : OnePoint Y1) := by
    have hU : IsOpen {q : ℂ | q ≠ 0 ∧ ‖q‖ < 1} :=
      isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with q hq
    have hp := im_tauOf_pos hq.1 hq.2
    rw [pCusp_of_ne hq.1, mkC_eq_of_expC_eq hp (by rw [hLim]; exact hp)
      ((expC_tauOf hq.1).trans (hLe q hq.1).symm)]
  exact (OnePoint.continuous_coe.continuousAt.comp ((continuousAt_mkC hpos).comp hLc)).congr
    hev.symm

theorem tendsto_pCusp_zero : Tendsto pCusp (𝓝 0) (𝓝 OnePoint.infty) := by
  refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK ↦ ?_
  obtain ⟨n, hn⟩ := exists_subset_band hK.2
  filter_upwards [Metric.ball_mem_nhds 0 (Real.exp_pos (-(2 * π * n)))] with q hq
  rw [mem_ball_zero_iff] at hq
  by_cases hq0 : q = 0
  · exact Or.inr (by simp [pCusp, hq0])
  refine Or.inl ⟨mkC (tauOf q), fun hK' ↦ ?_, (pCusp_of_ne hq0).symm⟩
  have hlog : Real.log ‖q‖ < -(2 * π * n) := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hq0)).2 hq
  have hi : (n : ℝ) < (tauOf q).im := by
    rw [im_tauOf, lt_div_iff₀ (by positivity)]
    linarith
  have hp : 0 < (tauOf q).im := lt_of_le_of_lt (Nat.cast_nonneg n) hi
  have h := im_lt_of_mk_mem_band (τ := ⟨tauOf q, hp⟩) (by rw [← mkC_coe]; exact hn hK')
  have h' : (tauOf q).im < n := h
  linarith

theorem continuousOn_pCusp : ContinuousOn pCusp (Metric.ball 0 1) := fun q hq ↦ by
  rw [mem_ball_zero_iff] at hq
  by_cases hq0 : q = 0
  · subst hq0
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, pCusp_zero]
    exact tendsto_pCusp_zero
  · exact (continuousAt_pCusp_of_ne hq0 hq).continuousWithinAt

theorem isOpen_image_pCusp {O : Set ℂ} (hO : IsOpen O) (hOW : O ⊆ Metric.ball 0 rCusp) :
    IsOpen (pCusp '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨q, hq, rfl⟩
  let A : Set ℍ := {τ | expC τ ∈ O}
  have hA : IsOpen A := hO.preimage (continuous_expC.comp UpperHalfPlane.continuous_coe)
  have hAsub : ((↑) : Y1 → OnePoint Y1) '' (Quotient.mk _ '' A) ⊆ pCusp '' O := by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨expC τ, hτ, pCusp_expC τ⟩
  have hqW := hOW hq
  rw [mem_ball_zero_iff] at hqW
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 0 hq
    let T := -Real.log δ / (2 * π)
    let R : Set ℍ := {τ | T < τ.im}
    have hRA : R ⊆ A := fun τ hτ ↦ hball (by
      have hτ' : -Real.log δ < τ.im * (2 * π) := (div_lt_iff₀ (by positivity)).1 hτ
      rw [mem_ball_zero_iff, norm_expC, UpperHalfPlane.coe_im, ← Real.exp_log hδ]
      exact Real.exp_lt_exp.2 (by linarith))
    have hRo : IsOpen (Quotient.mk _ '' R : Set Y1) :=
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
    have hCc : IsCompact (Quotient.mk _ '' R : Set Y1)ᶜ := by
      refine ((ModularGroup.isCompact_truncatedFundamentalDomain (max T 1)).image
        continuous_quotient_mk').of_isClosed_subset hRo.isClosed_compl fun y hy ↦ ?_
      induction y using Quotient.inductionOn with
      | h τ =>
        obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
        have hgτ : (Quotient.mk _ (g • τ) : Y1) = Quotient.mk _ τ :=
          Quotient.sound (s := MulAction.orbitRel 𝒮ℒ ℍ) ⟨⟨_, g, rfl⟩, rfl⟩
        refine ⟨g • τ, ⟨hg, ?_⟩, hgτ⟩
        by_contra hlt
        exact hy ⟨g • τ, lt_of_le_of_lt (le_max_left _ _) (not_le.1 hlt), hgτ⟩
    refine Filter.mem_of_superset ((OnePoint.isOpen_compl_image_coe.2
      ⟨hRo.isClosed_compl, hCc⟩).mem_nhds ?_) fun y hy ↦ ?_
    · rintro ⟨_, _, h⟩
      exact OnePoint.coe_ne_infty _ (by rw [pCusp_zero] at h; exact h)
    · induction y using OnePoint.rec with
      | infty => exact ⟨0, hq, pCusp_zero⟩
      | coe z =>
        have hz : z ∈ Quotient.mk _ '' R := by
          by_contra h
          exact hy ⟨z, h, rfl⟩
        obtain ⟨τ, hτ, rfl⟩ := hz
        exact hAsub ⟨_, ⟨τ, hRA hτ, rfl⟩, rfl⟩
  · have hp : 1 < (tauOf q).im := one_lt_im_tauOf hq0 hqW
    let τq : ℍ := ⟨tauOf q, by linarith⟩
    refine Filter.mem_of_superset ((OnePoint.isOpenEmbedding_coe.isOpenMap _
      (MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ hA)).mem_nhds
      ⟨_, ⟨τq, ?_, rfl⟩, ?_⟩) hAsub
    · show expC (tauOf q) ∈ O
      rw [expC_tauOf hq0]
      exact hq
    · rw [pCusp_of_ne hq0]
      exact congrArg _ (mkC_coe τq).symm

theorem pCusp_injOn {q q' : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) rCusp)
    (hq' : q' ∈ Metric.ball (0 : ℂ) rCusp) (h : pCusp q = pCusp q') : q = q' := by
  rw [mem_ball_zero_iff] at hq hq'
  by_cases h0 : q = 0 <;> by_cases h0' : q' = 0
  · rw [h0, h0']
  · simp [pCusp, h0, h0'] at h
  · simp [pCusp, h0, h0'] at h
  · have h2 : mkC (tauOf q) = mkC (tauOf q') := OnePoint.coe_injective (by
      rwa [pCusp_of_ne h0, pCusp_of_ne h0'] at h)
    have h1 := one_lt_im_tauOf h0 hq
    have h1' := one_lt_im_tauOf h0' hq'
    obtain ⟨n, hn⟩ := exists_int_of_mk_eq (τ := ⟨tauOf q, by linarith⟩)
      (τ' := ⟨tauOf q', by linarith⟩) h1 h1' (by rw [← mkC_coe, ← mkC_coe]; exact h2)
    rw [← expC_tauOf h0, ← expC_tauOf h0']
    exact expC_eq_expC_iff.2 ⟨n, hn⟩

/-- The local toric chart at the cusp `∞` (stratum of the ray): the `q`-disc `|q| < e^{-2π}` in
`U_ray(ℂ) = ℂ`, `q = e^{2πiτ}`, with `q = 0` (the closed orbit) going to `∞`; `Γ_∞ = ±T^ℤ` acts
through translations (absorbed by `q`) and `-1` acts trivially, so the group is trivial. -/
theorem chart_ray (S : Set (OnePoint Y1)) (hS : S = {OnePoint.infty}) (x : OnePoint Y1)
    (hx : x ∈ S) :
    ∃ (m : ℕ) (W : Type) (_ : TopologicalSpace W)
      (φ : W → TorusChart lat1 ray1 × (Fin m → ℂ)), IsOpenEmbedding φ ∧
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G W),
      (∀ g : G, Continuous fun w : W ↦ g • w) ∧
    ∃ p : W → OnePoint Y1, Continuous p ∧ IsOpenMap p ∧ x ∈ Set.range p ∧
      (∀ w w', p w = p w' ↔ ∃ g : G, g • w = w') ∧
      ∀ w, p w ∈ S ↔ (φ w).1 ∈ TorusChart.closedOrbit lat1 ray1 := by
  subst hS
  obtain rfl := hx
  let act : MulAction Unit (Metric.ball (0 : ℂ) rCusp) :=
    { smul := fun _ q ↦ q, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨0, Metric.ball (0 : ℂ) rCusp, inferInstance,
    fun q ↦ (Homeomorph.prodUnique _ _).symm (chartRayHomeomorph q),
    (Homeomorph.prodUnique _ _).symm.isOpenEmbedding.comp
      (chartRayHomeomorph.isOpenEmbedding.comp Metric.isOpen_ball.isOpenEmbedding_subtypeVal),
    Unit, inferInstance, inferInstance, act, fun _ ↦ continuous_id, fun q ↦ pCusp q, ?_, ?_,
    ⟨⟨0, Metric.mem_ball_self (Real.exp_pos _)⟩, pCusp_zero⟩, fun q q' ↦ ?_, fun q ↦ ?_⟩
  · exact (continuousOn_pCusp.mono (Metric.ball_subset_ball rCusp_lt_one.le)).comp_continuous
      continuous_subtype_val fun q ↦ q.2
  · intro O hO
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have e : (fun q : Metric.ball (0 : ℂ) rCusp ↦ pCusp q) '' ((↑) ⁻¹' O') =
        pCusp '' (O' ∩ Metric.ball 0 rCusp) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨hq, q.2⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqW⟩, rfl⟩
        exact ⟨⟨q, hqW⟩, hq, rfl⟩
    rw [e]
    exact isOpen_image_pCusp (hO'.inter Metric.isOpen_ball) inter_subset_right
  · refine ⟨fun h ↦ ⟨(), Subtype.ext (pCusp_injOn q.2 q'.2 h)⟩, fun ⟨_, h⟩ ↦ ?_⟩
    rw [← h]
    rfl
  · show pCusp q ∈ ({OnePoint.infty} : Set (OnePoint Y1)) ↔
      chartRay q ∈ TorusChart.closedOrbit lat1 ray1
    rw [chartRay_mem_closedOrbit_iff, mem_singleton_iff]
    by_cases hq0 : (q : ℂ) = 0
    · simp [hq0, pCusp_zero]
    · simp [hq0, pCusp_of_ne hq0]

open Classical in
/-- The Baily–Borel strata of `Y(1)^BB = Y(1) ∪ {∞}`: the closed stratum `{0}` (the cone of `G`)
gives `Y(1)`, the closed stratum `[0, ∞)` gives the cusp `∞`. -/
def modularBB {ι : Type*} : ι → Set ℝ → Set (OnePoint Y1) :=
  fun _ S ↦ if S = {0} then range ((↑) : Y1 → OnePoint Y1) else {OnePoint.infty}

variable {ι : Type*} [Finite ι] {s : ι → adSL}

open Classical in
/-- The toroidal compactification of the modular curve `Y(1) = SL(2, ℤ)\ℍ` over the `SL_2` cone
data (`z = ℝ`, `Λ = ℤ`, `Γ_P⊥ = 1`, `Σ = {0, ℝ_{≥0}}`): `X^tor = X^BB = Y(1) ∪ {∞}`, `π = id`
(for a curve the two compactifications agree), the stratum of `{0}` is `Y(1)` and that of the
ray is the cusp `∞`. The local toric charts: near a point of `Y(1)`, an open subset of
`ℍ ⊆ ℂ^× = U_0(ℂ)` divided by the finite stabiliser (`chart_bot`); at the cusp, the `q`-disc in
`U_ray(ℂ) = ℂ` with `q = 0` over `∞` (`chart_ray`). -/
def modularCurveToroidal [Nonempty ι] (s : ι → adSL) :
    ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1)) modularBB
      (sl2ConeData s) :=
  have hcl : closure (range ((↑) : Y1 → OnePoint Y1)) = univ := OnePoint.denseRange_coe.closure_eq
  have hbot : ((⊥ : PointedCone ℝ ℝ) : Set ℝ) ⊆ {0} := fun y hy ↦ (Submodule.mem_bot _).1 hy
  have hray : ¬ (ray1 : Set ℝ) ⊆ {0} := fun h ↦ one_ne_zero (h (mem_ray1.2 zero_le_one))
  { carrier := OnePoint Y1
    toBB := id
    continuous_toBB := continuous_id
    surjective_toBB := Function.surjective_id
    dense_preimage := OnePoint.denseRange_coe
    isHomeomorph_restrictPreimage := IsHomeomorph.id
    stratum := fun _ σ ↦ if σ.1 = ⊥ then range ((↑) : Y1 → OnePoint Y1) else {OnePoint.infty}
    stratum_bot := fun _ _ ↦ by simp
    stratum_eq := by
      intro i j σ τ h
      rw [(exists_adSL_image_eq_iff _ _ σ.2 τ.2).1 h]
    iUnion_stratum := by
      ext x
      induction x using OnePoint.rec with
      | infty =>
        simp only [mem_iUnion, preimage_compl, preimage_id, mem_compl_iff, mem_range,
          OnePoint.coe_ne_infty, exists_false, not_false_eq_true, iff_true]
        exact ⟨Classical.arbitrary ι, ⟨rayCone s _, ray1_ne_bot⟩, by simp [rayCone]⟩
      | coe n =>
        simp only [mem_iUnion, preimage_compl, preimage_id, mem_compl_iff, mem_range,
          exists_apply_eq_apply, not_true_eq_false, iff_false, not_exists]
        rintro _ ⟨σ, hσ⟩ hx
        simp [hσ] at hx
    stratum_nonempty := by
      rintro _ σ
      by_cases h : σ.1 = ⊥
      · simp only [h, if_true]
        exact ⟨_, mem_range_self y1I⟩
      · simp only [h, if_false]
        exact singleton_nonempty _
    disjoint_stratum := by
      rintro i j ⟨σ, hσ⟩ ⟨τ, hτ⟩ hne
      have hst : σ ≠ τ := fun h ↦ hne ((exists_adSL_image_eq_iff _ _ hσ hτ).2 h)
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
      · exact absurd rfl hst
      · simp only [ray1_ne_bot, if_true, if_false]
        exact disjoint_singleton_right.2 (OnePoint.infty_notMem_range_coe)
      · simp only [ray1_ne_bot, if_true, if_false]
        exact disjoint_singleton_left.2 (OnePoint.infty_notMem_range_coe)
      · exact absurd rfl hst
    stratum_subset_closure_iff := by
      rintro i j ⟨σ, hσ⟩ ⟨τ, hτ⟩
      rw [exists_adSL_image_subset_iff _ _ hτ hσ]
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
      · exact iff_of_true subset_closure le_rfl
      · simp only [ray1_ne_bot, if_true, if_false, isClosed_singleton.closure_eq]
        exact iff_of_false (fun h ↦ OnePoint.coe_ne_infty y1I (h (mem_range_self y1I)))
          fun h ↦ ray1_ne_bot (le_bot_iff.1 h)
      · simp only [ray1_ne_bot, if_true, if_false, hcl]
        exact iff_of_true (subset_univ _) bot_le
      · exact iff_of_true subset_closure le_rfl
    image_stratum := by
      rintro _ ⟨σ, hσ⟩ S hS hσS hmin
      rw [image_id]
      rcases hσ with rfl | rfl <;> rcases hS with rfl | rfl
      · exact absurd (hmin {0} (Or.inr rfl) hbot) fun h ↦ one_ne_zero (h (mem_Ici.2 zero_le_one))
      · simp [modularBB]
      · simp [modularBB, Ici_ne_singleton_zero]
      · exact absurd hσS hray
    localToricChart := by
      rintro i ⟨σ, hσ⟩ x hx
      rcases hσ with rfl | rfl
      · exact chart_bot _ (if_pos rfl) x hx
      · exact chart_ray _ (if_neg ray1_ne_bot) x hx }

/-- The modular curve has a toroidal compactification over the `SL_2` data: `Y(1) ∪ {∞}` with its
local toric charts (`modularCurveToroidal`). -/
theorem nonempty_toroidalCompactification_modularCurve [Nonempty ι] (s : ι → adSL) :
    Nonempty (ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1))
      modularBB (sl2ConeData s)) :=
  ⟨modularCurveToroidal s⟩

/-- In any toroidal compactification of `Y(1)` over the `SL_2` data, the ray's stratum lies
exactly over the cusp: `π(X_ray) = {∞}`. -/
theorem image_stratum_rayCone
    (T : ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1))
      modularBB (sl2ConeData s)) (i : ι) :
    T.toBB '' T.stratum i (rayCone s i) = {OnePoint.infty} := by
  have key : T.stratum i (rayCone s i) = T.toBB ⁻¹' (range ((↑) : Y1 → OnePoint Y1))ᶜ := by
    rw [← T.iUnion_stratum]
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ⟨i, ⟨rayCone s i, ray1_ne_bot⟩, hx⟩, ?_⟩
    rintro ⟨j, ⟨σ, hσ⟩, hx⟩
    exact (T.stratum_eq i j (rayCone s i) σ ((exists_adSL_image_eq_iff _ _ (.inr rfl) σ.2).2
      (σ.2.resolve_left hσ).symm)).superset hx
  rw [key, image_preimage_eq _ T.surjective_toBB, OnePoint.compl_range_coe]

/-- Closure relation, `{0} ≤ ray`: in any toroidal compactification of `Y(1)` over the `SL_2` data
the cusp stratum lies in the closure of `X = X_{0}`. -/
theorem stratum_ray_subset_closure_stratum_bot
    (T : ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1))
      modularBB (sl2ConeData s)) (i : ι) :
    T.stratum i (rayCone s i) ⊆ closure (T.stratum i ⟨⊥, Or.inl rfl⟩) :=
  (T.stratum_subset_closure_iff i i _ _).2
    ((exists_adSL_image_subset_iff _ _ (.inl rfl) (.inr rfl)).2 bot_le)

/-- Closure relation, converse: `X = X_{0}` is not in the closure of the cusp stratum (the ray is
not a face of `{0}`). -/
theorem not_stratum_bot_subset_closure_stratum_ray
    (T : ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1))
      modularBB (sl2ConeData s)) (i : ι) :
    ¬ T.stratum i ⟨⊥, Or.inl rfl⟩ ⊆ closure (T.stratum i (rayCone s i)) := by
  intro h
  exact ray1_ne_bot (le_bot_iff.1 ((exists_adSL_image_subset_iff _ _ (.inr rfl) (.inl rfl)).1
    ((T.stratum_subset_closure_iff i i _ _).1 h)))

/-- Cones that are moved to each other by `Γ`, though not by the group `ΓP i` of one parabolic
subgroup, have the same stratum: the rays of two parabolic subgroups of `SL_2`, for the modular
curve. -/
theorem exists_stratum_eq_of_forall_image_ne :
    ∃ (H : Type) (Γ : Subgroup (Equiv.Perm H)) (e : Bool → ℝ → H) (Λ : Bool → Submodule ℤ ℝ)
      (ΓP : Bool → Subgroup (ℝ ≃ₗ[ℝ] ℝ)) (C : Bool → Set ℝ) (strata : Bool → Set (Set ℝ))
      (Sig : ToroidalConeData (fun _ ↦ ℝ) Γ e Λ ΓP C strata) (XBB : Type)
      (_ : TopologicalSpace XBB) (X : Set XBB) (bb : Bool → Set ℝ → Set XBB)
      (T : ToroidalCompactification.{0} XBB X bb Sig) (i j : Bool) (σ : (Sig.decomp i).cones)
      (τ : (Sig.decomp j).cones), (∀ g ∈ ΓP i, e i '' (g '' σ.1) ≠ e j '' τ.1) ∧
        T.stratum i σ = T.stratum j τ := by
  obtain ⟨w, hw⟩ := exists_cuspLie_eq_lower
  let s : Bool → adSL := fun b ↦ cond b 1 w
  refine ⟨_, _, _, _, _, _, _, sl2ConeData s, _, _, _, _, modularCurveToroidal s, true, false,
    rayCone s _, rayCone s _, fun g _ h ↦ ?_, (modularCurveToroidal s).stratum_eq _ _ _ _
      ((exists_adSL_image_eq_iff _ _ (.inr rfl) (.inr rfl)).2 rfl)⟩
  obtain ⟨t, -, ht⟩ := h.superset (mem_image_of_mem _ (mem_ray1.2 zero_le_one))
  have h₁ : (0 : ℝ) = -1 := congrFun (congrFun (ht.trans (hw 1)) 1) 0
  norm_num at h₁

/-- The `π = id` degeneracy is excluded: over the `ℙ¹` fan, whose two nonzero cones are not
conjugate and lie over the one cusp of `Y(1) ∪ {∞}`, no toroidal compactification has an injective
`π` (whatever the Baily–Borel strata): the two cone strata are nonempty, disjoint and both map
to `∞`. -/
theorem not_exists_injective_toroidalCompactification_p1 (bb : Unit → Set ℝ → Set (OnePoint Y1)) :
    ¬ ∃ T : ToroidalCompactification.{0} (OnePoint Y1) (range ((↑) : Y1 → OnePoint Y1)) bb
      p1ConeData, Function.Injective T.toBB := by
  rintro ⟨T, hT⟩
  let σ : (p1ConeData.decomp ()).cones := ⟨ray1, Or.inl IsFaceOf.rfl⟩
  let τ : (p1ConeData.decomp ()).cones := ⟨rayNeg, Or.inr IsFaceOf.rfl⟩
  have hne : ¬ ∃ g ∈ (⊥ : Subgroup (Equiv.Perm ℝ)), g '' (id '' σ.1) = id '' τ.1 := by
    rintro ⟨g, hg, h⟩
    rw [Subgroup.mem_bot.1 hg, Equiv.Perm.coe_one, image_id, image_id, image_id] at h
    have h1 := h.superset (show (-1 : ℝ) ∈ rayNeg from mem_rayNeg.2 (by norm_num))
    linarith [mem_ray1.1 h1]
  have hbd : ∀ ρ : (p1ConeData.decomp ()).cones, ρ.1 ≠ ⊥ → ∀ x ∈ T.stratum () ρ,
      T.toBB x = OnePoint.infty := by
    intro ρ hρ x hx
    have hx' : x ∈ T.toBB ⁻¹' (range ((↑) : Y1 → OnePoint Y1))ᶜ := by
      rw [← T.iUnion_stratum]
      exact mem_iUnion.2 ⟨(), mem_iUnion.2 ⟨⟨ρ, hρ⟩, hx⟩⟩
    exact OnePoint.notMem_range_coe_iff.1 hx'
  have hτ0 : τ.1 ≠ ⊥ := fun h ↦ by
    have h1 : (-1 : ℝ) ∈ rayNeg := mem_rayNeg.2 (by norm_num)
    rw [show rayNeg = ⊥ from h] at h1
    norm_num at h1
  obtain ⟨a, ha⟩ := T.stratum_nonempty () σ
  obtain ⟨b, hb⟩ := T.stratum_nonempty () τ
  have hab : a = b := hT ((hbd σ ray1_ne_bot a ha).trans (hbd τ hτ0 b hb).symm)
  subst hab
  exact disjoint_left.1 (T.disjoint_stratum () () σ τ hne) ha hb

end ModularCurve

end ToroidalSanity
