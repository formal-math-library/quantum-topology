/-
Linear combinations of Lagrangian classes and the filtration by differences of the pair.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorAssoc
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor

/-!
# Linear combinations of Lagrangian classes

Composition and juxtaposition extend bilinearly to rational combinations of classes of Lagrangian
cobordisms. The composites with `id ⊗ (E - Y) ⊗ ⋯ ⊗ (E - Y)` span a decreasing filtration, which
composition and juxtaposition respect; a bracket is such a composite, read in one Y-equivalence
class.

## Main definitions

* `FiniteTypeFoundations.ClassSpan`: the combinations, with `compL`, `tensorL` and `castL`.
* `FiniteTypeFoundations.pairPower`: the juxtaposed differences.
* `FiniteTypeFoundations.pairFiltration`: the filtration.

## Main results

* `FiniteTypeFoundations.pairPower_add`, `pairPower_eq_sum`.
* `FiniteTypeFoundations.compL_mem_pairFiltration`: composites with combinations on either side.
* `FiniteTypeFoundations.pairFiltration_mono`: the filtration of another pair lies in this one
  when its difference does.
-/

noncomputable section

namespace FiniteTypeFoundations

/-- The rational combinations of classes of Lagrangian cobordisms. -/
abbrev ClassSpan (g f : ℕ) : Type 1 :=
  LagrangianClass g f →₀ ℚ

/-- A class as a combination. -/
abbrev classVec {g f : ℕ} (c : LagrangianClass g f) : ClassSpan g f :=
  Finsupp.single c 1

/-- The class of the product cobordism. -/
abbrev idClass (g : ℕ) : LagrangianClass g g :=
  LagrangianClass.mk (Cobordism.identity g) (Cobordism.isLagrangian_identity g)

variable {g h f l g' f' : ℕ}

/-- Composition of combinations, the first on top. -/
def compL : ClassSpan g h →ₗ[ℚ] ClassSpan h f →ₗ[ℚ] ClassSpan g f :=
  Finsupp.linearCombination ℚ fun a =>
    Finsupp.linearCombination ℚ fun b => classVec (LagrangianClass.comp a b)

/-- Juxtaposition of combinations. -/
def tensorL : ClassSpan g f →ₗ[ℚ] ClassSpan g' f' →ₗ[ℚ] ClassSpan (g + g') (f + f') :=
  Finsupp.linearCombination ℚ fun a =>
    Finsupp.linearCombination ℚ fun b => classVec (LagrangianClass.tensor a b)

/-- Renaming the genera. -/
def castL (eg : g = g') (ef : f = f') : ClassSpan g f →ₗ[ℚ] ClassSpan g' f' :=
  Finsupp.lmapDomain ℚ ℚ (cast (congrArg₂ LagrangianClass eg ef))

@[simp]
theorem compL_single (a : LagrangianClass g h) (b : LagrangianClass h f) :
    compL (classVec a) (classVec b) = classVec (LagrangianClass.comp a b) := by
  simp [compL]

@[simp]
theorem tensorL_single (a : LagrangianClass g f) (b : LagrangianClass g' f') :
    tensorL (classVec a) (classVec b) = classVec (LagrangianClass.tensor a b) := by
  simp [tensorL]

@[simp]
theorem castL_rfl (x : ClassSpan g f) : castL rfl rfl x = x :=
  (congrArg (fun u => Finsupp.mapDomain u x) (funext fun c => rfl)).trans Finsupp.mapDomain_id

theorem castL_single (eg : g = g') (ef : f = f') (a : LagrangianClass g f) :
    castL eg ef (classVec a) = classVec (cast (congrArg₂ LagrangianClass eg ef) a) := by
  subst eg ef
  exact castL_rfl _

theorem castL_castL {g'' f'' : ℕ} (eg : g = g') (ef : f = f') (eg' : g' = g'') (ef' : f' = f'')
    (x : ClassSpan g f) :
    castL eg' ef' (castL eg ef x) = castL (eg.trans eg') (ef.trans ef') x := by
  subst eg ef eg' ef'
  simp

theorem castL_compL {h' : ℕ} (eg : g = g') (eh : h = h') (ef : f = f') (x : ClassSpan g h)
    (y : ClassSpan h f) :
    compL (castL eg eh x) (castL eh ef y) = castL eg ef (compL x y) := by
  subst eg eh ef
  simp

theorem castL_tensorL {g₁ f₁ g₂ f₂ : ℕ} (eg : g = g₁) (ef : f = f₁) (eg' : g' = g₂)
    (ef' : f' = f₂) (x : ClassSpan g f) (y : ClassSpan g' f') :
    tensorL (castL eg ef x) (castL eg' ef' y) =
      castL (congrArg₂ (· + ·) eg eg') (congrArg₂ (· + ·) ef ef') (tensorL x y) := by
  subst eg ef eg' ef'
  simp

theorem compL_assoc (x : ClassSpan g h) (y : ClassSpan h l) (z : ClassSpan l f) :
    compL (compL x y) z = compL x (compL y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single c t =>
        rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one b s,
          ← Finsupp.smul_single_one c t]
        simp only [map_smul, LinearMap.smul_apply, compL_single]
        congr 3
        exact congrArg classVec (Subtype.ext (CobordismClass.comp_assoc a.1 b.1 c.1))

theorem compL_idClass (x : ClassSpan g f) : compL x (classVec (idClass f)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    rw [← Finsupp.smul_single_one a r]
    simp only [map_smul, LinearMap.smul_apply, compL_single]
    exact congrArg (r • classVec ·) (Subtype.ext (CobordismClass.comp_identity a.1))

theorem idClass_compL (x : ClassSpan g f) : compL (classVec (idClass g)) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    rw [← Finsupp.smul_single_one a r]
    simp only [map_smul, compL_single]
    exact congrArg (r • classVec ·) (Subtype.ext (CobordismClass.identity_comp a.1))

theorem tensorL_compL {g₁ h₁ f₁ g₂ h₂ f₂ : ℕ} (x : ClassSpan g₁ h₁) (y : ClassSpan g₂ h₂)
    (x' : ClassSpan h₁ f₁) (y' : ClassSpan h₂ f₂) :
    compL (tensorL x y) (tensorL x' y') = tensorL (compL x x') (compL y y') := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single b s =>
      induction x' using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single c t =>
        induction y' using Finsupp.induction_linear with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | single d u =>
          rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one b s,
            ← Finsupp.smul_single_one c t, ← Finsupp.smul_single_one d u]
          simp only [map_smul, LinearMap.smul_apply, tensorL_single, compL_single, smul_smul,
            LagrangianClass.comp_tensor]
          congr 1
          ring

theorem tensorL_assoc {g₁ f₁ g₂ f₂ g₃ f₃ : ℕ} (x : ClassSpan g₁ f₁) (y : ClassSpan g₂ f₂)
    (z : ClassSpan g₃ f₃) :
    castL (Nat.add_assoc g₁ g₂ g₃) (Nat.add_assoc f₁ f₂ f₃) (tensorL (tensorL x y) z) =
      tensorL x (tensorL y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single c t =>
        rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one b s,
          ← Finsupp.smul_single_one c t]
        simp only [map_smul, LinearMap.smul_apply, tensorL_single, castL_single,
          LagrangianClass.tensor_assoc]

theorem tensorL_idClass (g h : ℕ) :
    tensorL (classVec (idClass g)) (classVec (idClass h)) = classVec (idClass (g + h)) := by
  rw [tensorL_single]
  exact congrArg classVec
    (Subtype.ext (CobordismClass.tensor_mk (Cobordism.isTensor_identity g h)))

section pair

variable (E Y : LagrangianClass 3 0)

/-- The difference of the pair. -/
abbrev pairVec : ClassSpan 3 0 :=
  classVec E - classVec Y

/-- `id ⊗ (E - Y) ⊗ ⋯ ⊗ (E - Y)`. -/
def pairPower (f : ℕ) : ∀ k, ClassSpan (f + 3 * k) f
  | 0 => classVec (idClass f)
  | k + 1 => tensorL (pairPower f k) (pairVec E Y)

/-- The juxtaposed differences are the alternating sum of the juxtaposed pairs. -/
theorem pairPower_eq_sum (f : ℕ) :
    ∀ k, pairPower E Y f k =
      ∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • classVec (idTensorPair E Y f k p) := by
  intro k
  induction k with
  | zero =>
    rw [Fintype.sum_unique, show (default : Finset (Fin 0)) = ∅ from Subsingleton.elim _ _]
    simp [pairPower, idTensorPair]
  | succ k ih =>
    rw [sum_finset_fin_succ, pairPower, ih]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hl : Fin.last k ∉ q.map Fin.castSuccEmb := by simp
    have hq : (Finset.univ.filter fun i : Fin k => i.castSucc ∈ q.map Fin.castSuccEmb) = q := by
      ext i; simp
    have hq' : (Finset.univ.filter fun i : Fin k =>
        i.castSucc ∈ insert (Fin.last k) (q.map Fin.castSuccEmb)) = q := by
      ext i; simp
    simp only [idTensorPair, hq, hq', if_neg hl, if_pos (Finset.mem_insert_self _ _),
      Finset.card_insert_of_notMem hl, Finset.card_map, pairVec, map_sub, tensorL_single]
    rw [pow_succ, mul_neg_one]
    module

/-- The step `k` of the filtration: the composites with `k` juxtaposed differences. -/
def pairFiltration (g f k : ℕ) : Submodule ℚ (ClassSpan g f) :=
  LinearMap.range ((compL (g := g)).flip (pairPower E Y f k))

theorem compL_pairPower_mem {k : ℕ} (x : ClassSpan g (f + 3 * k)) :
    compL x (pairPower E Y f k) ∈ pairFiltration E Y g f k :=
  ⟨x, rfl⟩

/-- Composites with a member from the top stay in the filtration. -/
theorem compL_mem_pairFiltration {k : ℕ} (x : ClassSpan g h) {y : ClassSpan h f}
    (hy : y ∈ pairFiltration E Y h f k) : compL x y ∈ pairFiltration E Y g f k := by
  obtain ⟨y, rfl⟩ := hy
  exact ⟨compL x y, compL_assoc x y _⟩

variable (hunit : ∀ {g f : ℕ} (c : LagrangianClass g f), LagrangianClass.tensor c (idClass 0) = c)

include hunit

theorem tensorL_idClass_zero (x : ClassSpan g f) : tensorL x (classVec (idClass 0)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r =>
    rw [← Finsupp.smul_single_one a r]
    simp only [map_smul, LinearMap.smul_apply, tensorL_single, hunit]

/-- The juxtaposed differences juxtapose. -/
theorem pairPower_add (f a : ℕ) : ∀ b, pairPower E Y f (a + b) =
    castL (g := f + 3 * a + (0 + 3 * b)) (f := f + 0) (by omega) rfl
      (tensorL (pairPower E Y f a) (pairPower E Y 0 b)) := by
  intro b
  induction b with
  | zero =>
    rw [show pairPower E Y 0 0 = classVec (idClass 0) from rfl, tensorL_idClass_zero hunit]
    exact (castL_rfl _).symm
  | succ b ih =>
    rw [show pairPower E Y f (a + (b + 1)) =
        tensorL (pairPower E Y f (a + b)) (pairVec E Y) from rfl, ih,
      show pairPower E Y 0 (b + 1) = tensorL (pairPower E Y 0 b) (pairVec E Y) from rfl]
    refine Eq.trans ?_ ((castL_castL _ _ _ _ _).symm.trans
      (congrArg (castL _ _) (tensorL_assoc (pairPower E Y f a) (pairPower E Y 0 b) (pairVec E Y))))
    have h := castL_tensorL (g := f + 3 * a + (0 + 3 * b)) (f := f + 0) (g₁ := f + 3 * (a + b))
      (f₁ := f) (by omega) rfl (rfl : (3 : ℕ) = 3) (rfl : (0 : ℕ) = 0)
      (tensorL (pairPower E Y f a) (pairPower E Y 0 b)) (pairVec E Y)
    rw [castL_rfl] at h
    exact h

/-- Composites with a member from the bottom stay in the filtration. -/
theorem compL_mem_pairFiltration_right {k : ℕ} {x : ClassSpan g h}
    (hx : x ∈ pairFiltration E Y g h k) (y : ClassSpan h f) :
    compL x y ∈ pairFiltration E Y g f k := by
  obtain ⟨x, rfl⟩ := hx
  have key : ∀ k, compL (pairPower E Y h k) y =
      compL (tensorL y (classVec (idClass (3 * k)))) (pairPower E Y f k) := by
    intro k
    induction k with
    | zero =>
      refine (idClass_compL y).trans ((compL_idClass y).symm.trans ?_)
      exact congrArg (fun u => compL u (classVec (idClass f)))
        (tensorL_idClass_zero hunit y).symm
    | succ k ih =>
      have h1 := tensorL_compL (pairPower E Y h k) (pairVec E Y) y (classVec (idClass 0))
      rw [compL_idClass, ih, tensorL_idClass_zero hunit] at h1
      have h2 := tensorL_compL (tensorL y (classVec (idClass (3 * k)))) (classVec (idClass 3))
        (pairPower E Y f k) (pairVec E Y)
      rw [idClass_compL] at h2
      have h3 := tensorL_assoc y (classVec (idClass (3 * k))) (classVec (idClass 3))
      rw [tensorL_idClass] at h3
      refine h1.trans (h2.symm.trans ?_)
      refine congrArg (fun u => compL u (pairPower E Y f (k + 1))) ?_
      rw [castL_rfl] at h3
      exact h3
  exact ⟨compL x (tensorL y (classVec (idClass (3 * k)))),
    (compL_assoc _ _ _).trans ((congrArg (compL x) (key k).symm).trans
      (compL_assoc _ _ _).symm)⟩

/-- The filtration decreases. -/
theorem pairFiltration_succ_le (g f k : ℕ) :
    pairFiltration E Y g f (k + 1) ≤ pairFiltration E Y g f k := by
  rintro _ ⟨x, rfl⟩
  have h := tensorL_compL (classVec (idClass (f + 3 * k))) (pairVec E Y) (pairPower E Y f k)
    (classVec (idClass 0))
  rw [idClass_compL, compL_idClass, tensorL_idClass_zero hunit] at h
  exact ⟨compL x (tensorL (classVec (idClass (f + 3 * k))) (pairVec E Y)),
    (compL_assoc _ _ _).trans (congrArg (compL x) h)⟩

/-- The filtration of another pair lies in this one when its difference lies in the first step
of this one. -/
theorem pairFiltration_mono {E' Y' : LagrangianClass 3 0}
    (h : pairVec E' Y' ∈ pairFiltration E Y 3 0 1) (g f k : ℕ) :
    pairFiltration E' Y' g f k ≤ pairFiltration E Y g f k := by
  have key : ∀ k, pairPower E' Y' f k ∈ pairFiltration E Y (f + 3 * k) f k := by
    intro k
    induction k with
    | zero => exact ⟨classVec (idClass f), idClass_compL _⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := h
      refine ⟨tensorL u v, ?_⟩
      have h1 := tensorL_compL u v (pairPower E Y f k) (pairPower E Y 0 1)
      rw [LinearMap.flip_apply] at hu hv
      rw [hu, hv] at h1
      have h2 : pairPower E Y f (k + 1) = tensorL (pairPower E Y f k) (pairPower E Y 0 1) := by
        rw [pairPower_add E Y hunit f k 1]
        exact castL_rfl _
      rw [LinearMap.flip_apply, h2]
      exact h1
  rintro _ ⟨x, rfl⟩
  exact compL_mem_pairFiltration E Y x (key k)

end pair

end FiniteTypeFoundations

end
