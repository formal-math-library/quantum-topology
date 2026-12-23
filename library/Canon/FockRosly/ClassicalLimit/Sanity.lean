import Canon.FockRosly.ClassicalLimit
import Canon.Lemmas.DefectTQFT.FockRosly.ClassicalLimit
import Canon.Lemmas.FockRosly.GroupData
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.LinearAlgebraicGroup.Representation.Sanity
import Canon.LinearAlgebraicGroup.Torus.Sanity
import Canon.QuantumGroup.HadicWeightRep.Sanity
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# Tests for classical limits of weight representations

* the trivial representation has the trivial representation as classical limit along the
  constant coefficient, and the zero map to the zero space is not one (the kernel is too large);
* a classical limit determines the operators of the quantum group modulo `ħ`, and two classical
  limits of one representation are isomorphic as representations of the group, by the map
  compatible with the reductions;
* for `GL₁` the one-dimensional representation of weight the trace has the determinant as
  classical limit, and not the trivial representation; the real matrices in place of the torus
  give none, and neither do the group `{1, -1}`, which is not connected, and an infinite proper
  subgroup of `GL₁`, which is not closed, both with trivial Lie algebra;
* for `GL₂` with its diagonal torus and root `ε₀ - ε₁` the vector representation has the standard
  representation as classical limit, and not with `e` and `f` exchanged.
-/

namespace QuantumGroup.HadicWeightRep

open PowerSeries LinearAlgebraicGroup LinearAlgebraicGroup.RepresentationSanity

noncomputable section

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ (lieSubalgebra G T))}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The constant coefficient as a semilinear map. -/
def coeffZeroMap : ℂ⟦X⟧ →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ℂ where
  toFun := constantCoeff
  map_add' := map_add _
  map_smul' := fun a b => by simp

theorem isClassicalLimit_trivial (e f : ι → lieAlgebra G) (hd : IsGroupData G T B α e f) :
    (trivial Λ B α).IsClassicalLimit G T e f (Representation.trivial ℂ G ℂ) coeffZeroMap := by
  refine ⟨hd, fun c => ⟨C c, constantCoeff_C c⟩, fun (w : ℂ⟦X⟧) hw => ?_, isRational_trivialRep G ℂ,
    fun _ => 0, isDifferential_trivialRep G ℂ, fun x w => map_zero _, fun i w => map_zero _,
    fun i w => map_zero _⟩
  obtain ⟨w', hw'⟩ := PowerSeries.X_dvd_iff.mpr (show constantCoeff w = 0 from hw)
  exact ⟨w', hw'⟩

theorem not_isClassicalLimit_trivial_zero (e f : ι → lieAlgebra G) :
    ¬ (trivial Λ B α).IsClassicalLimit G T e f (Representation.trivial ℂ G PUnit.{1}) 0 := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨(w : ℂ⟦X⟧), hw⟩ := h (1 : ℂ⟦X⟧) rfl
  have := congrArg (constantCoeff : ℂ⟦X⟧ → ℂ)
    (show (1 : ℂ⟦X⟧) = (X : ℂ⟦X⟧) * w from hw)
  simp at this

variable {W : HadicWeightRep Λ B α} {e f : ι → lieAlgebra G} {V : Type*} [AddCommGroup V]
  [Module ℂ V] {R : Representation ℂ G V} {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}

theorem map_eq_zero_iff_of_isClassicalLimit (h : W.IsClassicalLimit G T e f R π) (w : W.M) :
    π w = 0 ↔ ∃ w', w = (X : ℂ⟦X⟧) • w' := by
  refine ⟨h.2.2.1 w, ?_⟩
  rintro ⟨w', rfl⟩
  rw [map_smulₛₗ, constantCoeff_X, zero_smul]

/-- Two classical limits have isomorphic spaces, compatibly with the reductions. -/
theorem exists_linearEquiv_of_isClassicalLimit {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {R' : Representation ℂ G V'} {π' : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
    (h : W.IsClassicalLimit G T e f R π) (h' : W.IsClassicalLimit G T e f R' π') :
    ∃ Φ : V ≃ₗ[ℂ] V', ∀ w, Φ (π w) = π' w := by
  obtain ⟨s, hs⟩ := h.2.1.hasRightInverse
  have hwell : ∀ w, π' (s (π w)) = π' w := fun w => by
    rw [← sub_eq_zero, ← map_sub, map_eq_zero_iff_of_isClassicalLimit h',
      ← map_eq_zero_iff_of_isClassicalLimit h, map_sub, hs, sub_self]
  let Φ : V →ₗ[ℂ] V' :=
    { toFun := fun v => π' (s v)
      map_add' := fun a b => by
        obtain ⟨a, rfl⟩ := h.2.1 a
        obtain ⟨b, rfl⟩ := h.2.1 b
        rw [← map_add, hwell, hwell, hwell, map_add]
      map_smul' := fun c a => by
        obtain ⟨a, rfl⟩ := h.2.1 a
        rw [hwell, RingHom.id_apply, ← constantCoeff_C (R := ℂ) c, ← map_smulₛₗ, hwell,
          map_smulₛₗ] }
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, fun v' => ?_⟩, hwell⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := h.2.1 a
    obtain ⟨b, rfl⟩ := h.2.1 b
    change π' (s (π a)) = π' (s (π b)) at hab
    rw [hwell, hwell] at hab
    rw [← sub_eq_zero, ← map_sub, map_eq_zero_iff_of_isClassicalLimit h,
      ← map_eq_zero_iff_of_isClassicalLimit h', map_sub, hab, sub_self]
  · obtain ⟨w, rfl⟩ := h'.2.1 v'
    exact ⟨π w, hwell w⟩

/-- The differential of a classical limit gives the reduction of `E i`. -/
theorem map_E_of_isClassicalLimit (h : W.IsClassicalLimit G T e f R π) :
    ∃ r, IsDifferential G R r ∧ ∀ i w, π (W.E i w) = r (e i) (π w) := by
  obtain ⟨-, -, -, -, r, hr, -, hE, -⟩ := h
  exact ⟨r, hr, hE⟩

end General

section Uniqueness

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ (lieSubalgebra G T))}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- A weight representation determines its classical limit as a representation of the group. -/
theorem exists_intertwiner_of_isClassicalLimit {W : HadicWeightRep Λ B α}
    {e f : ι → lieAlgebra G} {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {R' : Representation ℂ G V'} {π' : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}
    (h : W.IsClassicalLimit G T e f R π) (h' : W.IsClassicalLimit G T e f R' π') :
    ∃ Φ : V ≃ₗ[ℂ] V', (∀ w, Φ (π w) = π' w) ∧ ∀ g v, Φ (R g v) = R' g (Φ v) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_of_isClassicalLimit h h'
  have hG := h.1.1.1
  obtain ⟨σ, hd, hH, hE, hF⟩ := DefectTQFT.FockRosly.exists_lieHom_of_isClassicalLimit hG h
  obtain ⟨σ', hd', hH', hE', hF'⟩ := DefectTQFT.FockRosly.exists_lieHom_of_isClassicalLimit hG h'
  let K : LieSubalgebra ℂ (lieAlgebra G) :=
    { carrier := {A | ∀ v, Φ (σ A v) = σ' A (Φ v)}
      add_mem' := fun {a b} ha hb v => by simp [ha v, hb v]
      zero_mem' := fun v => by simp
      smul_mem' := fun c a ha v => by simp [ha v]
      lie_mem' := fun {a b} (ha : ∀ v, Φ (σ a v) = σ' a (Φ v))
          (hb : ∀ v, Φ (σ b v) = σ' b (Φ v)) v => by
        simp [Ring.lie_def, ha, hb] }
  have hK : (⊤ : LieSubalgebra ℂ (lieAlgebra G)) ≤ K := by
    rw [← h.1.2.2.2.1.2.2.2, LieSubalgebra.lieSpan_le]
    rintro A ((hA | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;> intro v <;> obtain ⟨w, rfl⟩ := h.2.1 v
    · rw [← hH ⟨A, hA⟩ w, hΦ, hΦ, hH' ⟨A, hA⟩ w]
    · rw [← hE i w, hΦ, hΦ, hE' i w]
    · rw [← hF i w, hΦ, hΦ, hF' i w]
  have := (DefectTQFT.FockRosly.isReduction_of_isClassicalLimit h').finite
  exact ⟨Φ, hΦ, DefectTQFT.FockRosly.comp_eq_of_differential hG h.1.2.1 h.2.2.2.1 h'.2.2.2.1
    hd hd' Φ.toLinearMap fun A => LinearMap.ext (hK (LieSubalgebra.mem_top A))⟩

end Uniqueness

section ZeroLieAlgebra

variable (G : Subgroup (GL (Fin 1) ℂ))

/-- The zero form on the forms on the trivial Cartan subalgebra, with no roots. -/
local instance isCartanForm_bot :
    IsCartanForm (0 : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G ⊥)))
      (fun i : Empty => i.elim) where
  isSymm := ⟨fun _ _ => rfl⟩
  linearIndependent := linearIndependent_empty_type
  root_self_ne_zero := fun i => i.elim
  exists_coroot := fun i => i.elim
  cartan_nonpos := fun i => i.elim

local instance fact_bot : Fact (∀ i : Empty,
    (i.elim : Module.Dual ℂ (lieSubalgebra G ⊥)) ∈ (⊤ : AddSubgroup _)) :=
  ⟨fun i => i.elim⟩

/-- The group `{1, -1}` is not connected, so it gives no classical limit: its sign representation
could not be told from the trivial one. -/
theorem not_isClassicalLimit_signGroup :
    ¬ (trivial (⊤ : AddSubgroup _)
        (0 : LinearMap.BilinForm ℂ
          (Module.Dual ℂ (lieSubalgebra (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)) ⊥)))
        (fun i : Empty => i.elim)).IsClassicalLimit (Subgroup.zpowers (-1 : GL (Fin 1) ℂ)) ⊥
      (fun i => i.elim) (fun i => i.elim) (Representation.trivial ℂ _ ℂ) coeffZeroMap := fun h => by
  have := finite_zpowers_neg_one (n := Fin 1)
  exact not_isConnected_zariski_of_finite _ zpowers_neg_one_ne_bot h.1.2.1

/-- An infinite proper subgroup of `GL₁` is not closed, so it gives no classical limit. -/
theorem not_isClassicalLimit_of_infinite (hinf : (G : Set (GL (Fin 1) ℂ)).Infinite) (hne : G ≠ ⊤) :
    ¬ (trivial (⊤ : AddSubgroup _)
        (0 : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G ⊥)))
        (fun i : Empty => i.elim)).IsClassicalLimit G ⊥
      (fun i => i.elim) (fun i => i.elim) (Representation.trivial ℂ _ ℂ) coeffZeroMap := fun h =>
  not_isClosed_zariski_of_infinite_one hinf
    (fun e => hne (SetLike.coe_injective (e.trans Subgroup.coe_top.symm))) h.1.1.1

end ZeroLieAlgebra

section Determinant

/-- The group `GL₁`, as a subgroup of itself. -/
abbrev wholeGroup : Subgroup (GL (Fin 1) ℂ) :=
  ⊤

/-- The trace on the Lie algebra of the whole group, as a linear form. -/
def traceWeight : Module.Dual ℂ (lieSubalgebra wholeGroup wholeGroup) where
  toFun x := Matrix.trace ((x : lieAlgebra wholeGroup) : Matrix (Fin 1) (Fin 1) ℂ)
  map_add' _ _ := Matrix.trace_add _ _
  map_smul' c _ := Matrix.trace_smul c _

/-- The zero form on the forms on the Cartan subalgebra, with no roots. -/
local instance isCartanForm_noRoots :
    IsCartanForm (0 : LinearMap.BilinForm ℂ
        (Module.Dual ℂ (lieSubalgebra wholeGroup wholeGroup)))
      (fun i : Empty => i.elim) where
  isSymm := ⟨fun _ _ => rfl⟩
  linearIndependent := linearIndependent_empty_type
  root_self_ne_zero := fun i => i.elim
  exists_coroot := fun i => i.elim
  cartan_nonpos := fun i => i.elim

local instance fact_noRoots : Fact (∀ i : Empty,
    (i.elim : Module.Dual ℂ (lieSubalgebra wholeGroup wholeGroup)) ∈
      (⊤ : AddSubgroup _)) :=
  ⟨fun i => i.elim⟩

/-- The one-dimensional representation of weight the trace. -/
def traceRep : HadicWeightRep (⊤ : AddSubgroup _)
    (0 : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra wholeGroup wholeGroup)))
    (fun i : Empty => i.elim) :=
  charRep traceWeight (AddSubgroup.mem_top _) fun i => i.elim

theorem isClassicalLimit_traceRep :
    traceRep.IsClassicalLimit wholeGroup wholeGroup (fun i => i.elim) (fun i => i.elim)
      (detRep wholeGroup) coeffZeroMap := by
  obtain ⟨hG, hconn, hT, hef⟩ := groupData_one (fun i => i.elim) fun i => i.elim
  refine ⟨⟨hG, hconn, hT, hef, fun i => i.elim⟩, fun c => ⟨C c, constantCoeff_C c⟩, fun (w : ℂ⟦X⟧) hw => ?_, isRational_detRep _,
    _, isDifferential_detRep _, fun x (w : ℂ⟦X⟧) => ?_, fun i => i.elim, fun i => i.elim⟩
  · obtain ⟨w', hw'⟩ := PowerSeries.X_dvd_iff.mpr (show constantCoeff w = 0 from hw)
    exact ⟨w', hw'⟩
  · change constantCoeff (C (traceWeight x) * w) =
      Matrix.trace ((x : lieAlgebra wholeGroup) : Matrix (Fin 1) (Fin 1) ℂ) * constantCoeff w
    rw [map_mul, constantCoeff_C]
    rfl

theorem not_isClassicalLimit_traceRep_trivial :
    ¬ traceRep.IsClassicalLimit wholeGroup wholeGroup (fun i => i.elim) (fun i => i.elim)
      (Representation.trivial ℂ wholeGroup ℂ) coeffZeroMap := by
  rintro ⟨-, -, -, -, r, hr, hH, -⟩
  have hr0 := isDifferential_top_unique _ rfl hr (isDifferential_trivialRep _ ℂ)
  let one : lieAlgebra wholeGroup := ⟨1, mem_lieAlgebra_top 1⟩
  have h := hH ⟨one, mem_lieAlgebra_top 1⟩ (1 : ℂ⟦X⟧)
  rw [hr0] at h
  change constantCoeff (C (Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℂ)) * 1) = 0 at h
  simp [mul_one] at h

/-- The group of the invertible `1 × 1` complex matrices whose entry is real. -/
def realMatrices : Subgroup (GL (Fin 1) ℂ) where
  carrier := {g | ((g : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0}
  mul_mem' := fun {a b} ha hb => by
    have ha' : ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := ha
    have hb' : ((b : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := hb
    change (((a * b : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Complex.mul_im, ha', hb']
    ring
  one_mem' := by
    change ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    simp
  inv_mem' := fun {a} ha => by
    have ha' : ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := ha
    have h1 : ((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0 *
        (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := by
      have h : ((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) *
          (a : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h' := congrFun (congrFun h 0) 0
      rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h'
    change (((a⁻¹ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0
    rw [eq_inv_of_mul_eq_one_left h1, Complex.inv_im, ha']
    simp

/-- The zero form on the forms on the Lie algebra of the group of real matrices,
with no roots. -/
local instance isCartanForm_real :
    IsCartanForm (0 : LinearMap.BilinForm ℂ
        (Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) realMatrices)))
      (fun i : Empty => i.elim) where
  isSymm := ⟨fun _ _ => rfl⟩
  linearIndependent := linearIndependent_empty_type
  root_self_ne_zero := fun i => i.elim
  exists_coroot := fun i => i.elim
  cartan_nonpos := fun i => i.elim

/-- The group of real matrices has the Lie algebra of `GL₁`, but it is no maximal torus, so it
gives no classical limit. -/
theorem not_isClassicalLimit_realMatrices :
    ¬ (trivial (⊤ : AddSubgroup _)
        (0 : LinearMap.BilinForm ℂ
          (Module.Dual ℂ (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) realMatrices)))
        (fun i : Empty => i.elim)).IsClassicalLimit (⊤ : Subgroup (GL (Fin 1) ℂ)) realMatrices
      (fun i => i.elim) (fun i => i.elim) (Representation.trivial ℂ _ ℂ) coeffZeroMap := fun h => by
  rcases (TorusSanity.isMaximalTorus_one_iff _ _).mp h.1.2.2.1 with ⟨-, h1⟩ | ⟨h1, -⟩
  · let z : GL (Fin 1) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (Matrix.of fun _ _ => Complex.I) (by simp)
    have h2 : z ∈ realMatrices := h1 ▸ Subgroup.mem_top z
    simp [realMatrices, z] at h2
  · exact h1 rfl

end Determinant

section Standard

attribute [local instance] LieRing.ofAssociativeRing


/-- The group `GL₂`, as a subgroup of itself. -/
abbrev glPair : Subgroup (GL (Fin 2) ℂ) :=
  ⊤

/-- The diagonal torus of `GL₂`. -/
abbrev diagPair : Subgroup (GL (Fin 2) ℂ) :=
  diagonalSubgroup (Fin 2)

/-- The `k`-th diagonal entry on the Cartan subalgebra of `GL₂`. -/
def entryForm (k : Fin 2) : Module.Dual ℂ (lieSubalgebra glPair diagPair) where
  toFun x := ((x : lieAlgebra glPair) : Matrix (Fin 2) (Fin 2) ℂ) k k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entryForm_apply (k : Fin 2) (x : lieSubalgebra glPair diagPair) :
    entryForm k x = ((x : lieAlgebra glPair) : Matrix (Fin 2) (Fin 2) ℂ) k k :=
  rfl

theorem coe_diagonalEquiv (d : Fin 2 → ℂ) :
    (((lieSubalgebraDiagonalEquiv (Fin 2) d : lieSubalgebra glPair diagPair) : lieAlgebra glPair) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal d :=
  rfl

/-- The diagonal matrix unit `k`, in the Cartan subalgebra of `GL₂`. -/
def diagUnit (k : Fin 2) : lieSubalgebra glPair diagPair :=
  lieSubalgebraDiagonalEquiv (Fin 2) (Pi.single k 1)

theorem entryForm_diagUnit (k l : Fin 2) : entryForm k (diagUnit l) = if k = l then 1 else 0 := by
  simp [entryForm_apply, diagUnit, coe_diagonalEquiv, Pi.single_apply]

theorem dual_apply_eq_entries (l : Module.Dual ℂ (lieSubalgebra glPair diagPair))
    (x : lieSubalgebra glPair diagPair) :
    l x = entryForm 0 x * l (diagUnit 0) + entryForm 1 x * l (diagUnit 1) := by
  have hx : x = entryForm 0 x • diagUnit 0 + entryForm 1 x • diagUnit 1 := by
    obtain ⟨d, rfl⟩ := (lieSubalgebraDiagonalEquiv (Fin 2)).surjective x
    simp only [diagUnit, ← map_smul, ← map_add]
    congr 1
    funext k
    fin_cases k <;> simp [entryForm_apply, coe_diagonalEquiv]
  conv_lhs => rw [hx]
  simp

/-- The root `ε₀ - ε₁`. -/
def pairRoot : Unit → Module.Dual ℂ (lieSubalgebra glPair diagPair) :=
  fun _ => entryForm 0 - entryForm 1

/-- A matrix unit in the Lie algebra of `GL₂`. -/
def pairUnit (i j : Fin 2) : lieAlgebra glPair :=
  ⟨Matrix.single i j 1, mem_lieAlgebra_top _⟩

theorem lie_coe_apply (h : lieSubalgebra glPair diagPair) (x : lieAlgebra glPair) (i j : Fin 2) :
    ((⁅(h : lieAlgebra glPair), x⁆ : lieAlgebra glPair) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (entryForm i h - entryForm j h) * (x : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  obtain ⟨d, rfl⟩ := (lieSubalgebraDiagonalEquiv (Fin 2)).surjective h
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  simp [coe_diagonalEquiv, entryForm_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem isRootBase_pairRoot : (lieSubalgebra glPair diagPair).IsRootBase pairRoot := by
  have hne : pairRoot () ≠ 0 := fun h => by
    simpa [pairRoot, entryForm_diagUnit] using LinearMap.congr_fun h (diagUnit 0)
  refine ⟨isCartanSubalgebra_lieSubalgebra_top_diagonalSubgroup, fun i => ⟨hne, pairUnit 0 1,
    LieSubmodule.mem_top _, fun h => ?_, fun h => ?_⟩, ?_, fun β hβ => ?_⟩
  · simpa [pairUnit] using congrFun (congrFun (congrArg Subtype.val h) 0) 1
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    rw [lie_coe_apply]
    fin_cases a <;> fin_cases b <;> simp [pairUnit, pairRoot]
  · rw [linearIndependent_unique_iff]
    exact hne
  · obtain ⟨hβ0, x, -, hx, h⟩ := hβ
    obtain ⟨a, b, hab⟩ : ∃ a b, (x : Matrix (Fin 2) (Fin 2) ℂ) a b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (Subtype.ext (Matrix.ext hc))
    have hval : β = entryForm a - entryForm b := LinearMap.ext fun y => by
      have e := congrFun (congrFun (congrArg Subtype.val (h y)) a) b
      rw [lie_coe_apply] at e
      exact (mul_right_cancel₀ hab (by simpa using e)).symm
    subst hval
    fin_cases a <;> fin_cases b
    · exact absurd (sub_self _) hβ0
    · exact ⟨fun _ => 1, Or.inl fun _ => zero_le_one, by simp [pairRoot]⟩
    · exact ⟨fun _ => -1, Or.inr fun _ => by norm_num, by simp [pairRoot]⟩
    · exact absurd (sub_self _) hβ0

theorem isChevalleyGenerators_pairUnit :
    (lieSubalgebra glPair diagPair).IsChevalleyGenerators pairRoot (fun _ => pairUnit 0 1)
      fun _ => pairUnit 1 0 := by
  refine ⟨isRootBase_pairRoot, fun _ => ⟨?_, ⟨fun h => ?_, rfl, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩,
    fun i j h => absurd (Subsingleton.elim i j) h, ?_⟩
  · refine (mem_lieSubalgebra_top_diagonalSubgroup_iff _).mpr fun a b hab => ?_
    fin_cases a <;> fin_cases b <;> simp [pairUnit, Ring.lie_def] at hab ⊢
  · simpa [pairUnit, Ring.lie_def] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    fin_cases a <;> fin_cases b <;> simp [pairUnit, Ring.lie_def, Matrix.mul_apply]
    norm_num
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    simp only [pairUnit, LieSubalgebra.coe_bracket, AddSubgroupClass.coe_nsmul, NegMemClass.coe_neg,
      Ring.lie_def, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply]
    fin_cases a <;> fin_cases b <;> norm_num
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    rw [lie_coe_apply]
    fin_cases a <;> fin_cases b <;> simp [pairUnit, pairRoot]
  · refine Subtype.ext (Matrix.ext fun a b => ?_)
    rw [lie_coe_apply]
    fin_cases a <;> fin_cases b <;> simp [pairUnit, pairRoot]
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • (diagUnit 0 : lieAlgebra glPair) +
        (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 • (diagUnit 1 : lieAlgebra glPair) +
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • pairUnit 0 1 +
        (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • pairUnit 1 0 := by
      refine Subtype.ext (Matrix.ext fun a b => ?_)
      fin_cases a <;> fin_cases b <;>
        simp [pairUnit, diagUnit, lieSubalgebraDiagonalEquiv]
    rw [hx]
    exact add_mem (add_mem (add_mem
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl (diagUnit 0).2))))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl (Or.inl (diagUnit 1).2)))))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨(), rfl⟩)))))
      (LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨(), rfl⟩)))

/-- The value of a linear form on the coroot `⁅e, f⁆`. -/
theorem apply_eq_of_coe_eq_lie {h : lieSubalgebra glPair diagPair}
    (hh : (h : lieAlgebra glPair) = ⁅pairUnit 0 1, pairUnit 1 0⁆)
    (l : Module.Dual ℂ (lieSubalgebra glPair diagPair)) :
    l h = l (diagUnit 0) - l (diagUnit 1) := by
  have e : ∀ k, entryForm k h = if k = 0 then 1 else -1 := fun k => by
    rw [entryForm_apply, hh, LieSubalgebra.coe_bracket, Ring.lie_def]
    fin_cases k <;> simp [pairUnit]
  rw [dual_apply_eq_entries l h, e, e]
  simp [sub_eq_add_neg]

/-- The form in which the two diagonal entries are orthonormal. -/
def pairForm : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra glPair diagPair)) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (diagUnit 0)) (LinearMap.applyₗ (diagUnit 0)) +
    (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (diagUnit 1)) (LinearMap.applyₗ (diagUnit 1))

theorem pairForm_apply (l m : Module.Dual ℂ (lieSubalgebra glPair diagPair)) :
    pairForm l m = l (diagUnit 0) * m (diagUnit 0) + l (diagUnit 1) * m (diagUnit 1) := by
  simp [pairForm]

theorem pairing_pairForm (l m : Module.Dual ℂ (lieSubalgebra glPair diagPair)) :
    pairing pairForm l m = l (diagUnit 0) * m (diagUnit 0) + l (diagUnit 1) * m (diagUnit 1) := by
  rw [pairing, pairForm_apply, pairForm_apply]
  ring

local instance isCartanForm_pair : IsCartanForm pairForm pairRoot where
  isSymm := ⟨fun l m => by simp only [pairForm_apply]; ring⟩
  linearIndependent := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h := LinearMap.congr_fun hc (diagUnit 0)
    simpa [pairRoot, entryForm_diagUnit] using h
  root_self_ne_zero i := by simp [pairForm_apply, pairRoot, entryForm_diagUnit]
  exists_coroot i := by
    have : FiniteDimensional ℂ (lieSubalgebra glPair diagPair) :=
      Module.Finite.equiv (lieSubalgebraDiagonalEquiv (Fin 2))
    exact exists_coroot_of_finiteDimensional _
      (by simp [pairForm_apply, pairRoot, entryForm_diagUnit])
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

theorem entryForm_eq_zero_or (k : Fin 2) {v : ℂ⟦X⟧}
    {l : Module.Dual ℂ (lieSubalgebra glPair diagPair)}
    (h : ∀ x, C (entryForm k x) * v = C (l x) * v) : v = 0 ∨ l = entryForm k := by
  refine or_iff_not_imp_left.mpr fun hv => LinearMap.ext fun x => ?_
  exact (C_injective (mul_right_cancel₀ hv (h x))).symm

/-- The operator of `x` on `ℂ⟦X⟧²`: the diagonal matrix of its entries. -/
def vecH : lieSubalgebra glPair diagPair →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)]
    Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) where
  toFun x := Matrix.toLin' (Matrix.diagonal fun k => C (entryForm k x))
  map_add' x y := by rw [← map_add]; simp [Matrix.diagonal_add]
  map_smul' c x := by rw [← map_smul]; simp [← Matrix.diagonal_smul, Pi.smul_def]

theorem vecH_apply (x : lieSubalgebra glPair diagPair) (v : Fin 2 → ℂ⟦X⟧) (k : Fin 2) :
    vecH x v k = C (entryForm k x) * v k := by
  simp [vecH, Matrix.mulVec_diagonal]

theorem mem_weightSpace_vecH {l : Module.Dual ℂ (lieSubalgebra glPair diagPair)}
    {v : Fin 2 → ℂ⟦X⟧} :
    v ∈ weightSpace vecH l ↔ ∀ k, v k = 0 ∨ l = entryForm k := by
  rw [mem_weightSpace_iff]
  refine ⟨fun h k => entryForm_eq_zero_or k fun x => ?_, fun h x => funext fun k => ?_⟩
  · simpa [vecH_apply] using congrFun (h x) k
  · rcases h k with h | h <;> simp [vecH_apply, h]

/-- The vector representation of the h-adic quantum group of `GL₂`. -/
def vecRep : HadicWeightRep (⊤ : AddSubgroup _) pairForm pairRoot where
  M := Fin 2 → ℂ⟦X⟧
  H := vecH
  E := fun _ => fundE
  F := fun _ => fundF
  K μ := Matrix.toLin' (Matrix.diagonal fun k => (hadicPow (μ (diagUnit k)) : ℂ⟦X⟧))
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    rw [show v = ![v 0, 0] + ![0, v 1] by funext i; fin_cases i <;> simp]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem (entryForm 0) ?_)
      (Submodule.mem_iSup_of_mem (entryForm 1) ?_) <;>
    exact mem_weightSpace_vecH.mpr fun k => by fin_cases k <;> simp
  mem_of_weightSpace_ne_bot l _ := AddSubgroup.mem_top l
  K_apply μ l v hv := by
    funext k
    rcases mem_weightSpace_vecH.mp hv k with h | h
    · simp [Matrix.mulVec_diagonal, h]
    · subst h
      fin_cases k <;> simp [Matrix.mulVec_diagonal, pairing_pairForm, entryForm_diagUnit]
  lie_H_E x i := LinearMap.ext fun v => funext fun k => by
    fin_cases k <;> simp [vecH_apply, fundE_apply, pairRoot, sub_mul]
  lie_H_F x i := LinearMap.ext fun v => funext fun k => by
    fin_cases k <;> simp [vecH_apply, fundF_apply, pairRoot, sub_mul]
  lie_E_F i j := LinearMap.ext fun v => funext fun k => by
    rw [if_pos (Subsingleton.elim i j)]
    fin_cases k <;>
      simp [fundE_apply, fundF_apply, pairForm_apply, pairRoot, entryForm_diagUnit,
        Matrix.mulVec_diagonal, show ((1 : ℂ) + 1) / 2 = 1 by norm_num] <;> ring
  serre_E := fun i j hij => absurd (Subsingleton.elim i j) hij
  serre_F := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- The data of the quantum group of `GL₂`: the coroot `(1, -1)` of the root is `⁅e, f⁆`. -/
theorem groupData_pair :
    IsGroupData glPair diagPair pairForm pairRoot (fun _ => pairUnit 0 1)
      (fun _ => pairUnit 1 0) :=
  ⟨BasicSanity.isReductive_top, isConnected_zariski_top,
    TorusSanity.isMaximalTorus_top_diagonalSubgroup _ rfl, isChevalleyGenerators_pairUnit,
    fun i h hh l => by
      rw [apply_eq_of_coe_eq_lie hh]
      norm_num [pairForm_apply, pairRoot, entryForm_diagUnit, sub_eq_add_neg]⟩

/-- Groups with roots have quantum groups: `GL₂` has one. -/
theorem exists_isGroupData_root :
    ∃ (G T : Subgroup (GL (Fin 2) ℂ))
      (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T)))
      (α : Unit → Module.Dual ℂ (lieSubalgebra G T)) (e f : Unit → lieAlgebra G),
      IsCartanForm B α ∧ IsGroupData G T B α e f :=
  ⟨glPair, diagPair, pairForm, pairRoot, _, _, inferInstance, groupData_pair⟩

/-- The constant coefficients of a vector, as a semilinear map. -/
def coeffZeroVec :
    (Fin 2 → ℂ⟦X⟧) →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ) where
  toFun v k := constantCoeff (v k)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp

/-- The vector representation has the standard representation as classical limit. -/
theorem isClassicalLimit_vecRep :
    vecRep.IsClassicalLimit glPair diagPair (fun _ => pairUnit 0 1) (fun _ => pairUnit 1 0)
      (stdRep glPair) coeffZeroVec := by
  refine ⟨groupData_pair, fun v => ⟨fun k => C (v k),
    funext fun k => constantCoeff_C (v k)⟩, fun (w : Fin 2 → ℂ⟦X⟧) hw => ?_,
    isRational_stdRep _, _, isDifferential_stdRep _,
    fun x (w : Fin 2 → ℂ⟦X⟧) => funext fun k => ?_, fun i (w : Fin 2 → ℂ⟦X⟧) => funext fun k => ?_,
    fun i (w : Fin 2 → ℂ⟦X⟧) => funext fun k => ?_⟩
  · have hw' : ∀ k, X ∣ w k := fun k => PowerSeries.X_dvd_iff.mpr (congrFun hw k)
    choose w' hw'' using hw'
    exact ⟨w', funext fun k => (hw'' k).trans (smul_eq_mul _ _).symm⟩
  · obtain ⟨d, rfl⟩ := (lieSubalgebraDiagonalEquiv (Fin 2)).surjective x
    change constantCoeff (vecH _ w k) =
      Matrix.toLin' _ (fun j => constantCoeff (w j)) k
    simp [vecH_apply, entryForm_apply, coe_diagonalEquiv, Matrix.mulVec_diagonal]
  · change constantCoeff (fundE w k) = Matrix.toLin' _ (fun j => constantCoeff (w j)) k
    fin_cases k <;> simp [fundE_apply, pairUnit, Matrix.mulVec, dotProduct]
  · change constantCoeff (fundF w k) = Matrix.toLin' _ (fun j => constantCoeff (w j)) k
    fin_cases k <;> simp [fundF_apply, pairUnit, Matrix.mulVec, dotProduct]

/-- With `e` and `f` exchanged it is none. -/
theorem not_isClassicalLimit_vecRep_swap :
    ¬ vecRep.IsClassicalLimit glPair diagPair (fun _ => pairUnit 1 0) (fun _ => pairUnit 0 1)
      (stdRep glPair) coeffZeroVec := by
  rintro ⟨-, -, -, -, r, hr, -, hE, -⟩
  rw [isDifferential_stdRep_top_iff _ rfl] at hr
  have h := congrFun (hE () ![1, 1]) 0
  rw [hr] at h
  change constantCoeff (fundE ![1, 1] 0) =
    Matrix.toLin' _ (fun j => constantCoeff ((![1, 1] : Fin 2 → ℂ⟦X⟧) j)) 0 at h
  simp [fundE_apply, pairUnit, Matrix.mulVec, dotProduct] at h

/-- A form whose diagonal entries have the square lengths `1` and `2`. -/
def unevenForm : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra glPair diagPair)) :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (diagUnit 0)) (LinearMap.applyₗ (diagUnit 0)) +
    (2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.applyₗ (diagUnit 1))
      (LinearMap.applyₗ (diagUnit 1))

theorem unevenForm_apply (l m : Module.Dual ℂ (lieSubalgebra glPair diagPair)) :
    unevenForm l m = l (diagUnit 0) * m (diagUnit 0) + 2 * (l (diagUnit 1) * m (diagUnit 1)) := by
  simp [unevenForm]

local instance isCartanForm_uneven : IsCartanForm unevenForm pairRoot where
  isSymm := ⟨fun l m => by simp only [unevenForm_apply]; ring⟩
  linearIndependent := IsCartanForm.linearIndependent (B := pairForm) (α := pairRoot)
  root_self_ne_zero i := by norm_num [unevenForm_apply, pairRoot, entryForm_diagUnit]
  exists_coroot i := by
    have : FiniteDimensional ℂ (lieSubalgebra glPair diagPair) :=
      Module.Finite.equiv (lieSubalgebraDiagonalEquiv (Fin 2))
    exact exists_coroot_of_finiteDimensional _
      (by norm_num [unevenForm_apply, pairRoot, entryForm_diagUnit])
  cartan_nonpos i j hij := absurd (Subsingleton.elim i j) hij

/-- The coroot of `ε₀ - ε₁` for the uneven form is `(2/3, -4/3)`, which is not `⁅e, f⁆`: this is
no quantum group of `GL₂`, and already the trivial representation has no classical limit. -/
theorem not_isClassicalLimit_unevenForm :
    ¬ (trivial (⊤ : AddSubgroup _) unevenForm pairRoot).IsClassicalLimit glPair diagPair
      (fun _ => pairUnit 0 1) (fun _ => pairUnit 1 0) (Representation.trivial ℂ _ ℂ)
      coeffZeroMap := fun h => by
  obtain ⟨x, hx⟩ : ∃ x : lieSubalgebra glPair diagPair,
      (x : lieAlgebra glPair) = ⁅pairUnit 0 1, pairUnit 1 0⁆ :=
    ⟨⟨_, (isChevalleyGenerators_pairUnit.2.1 ()).1⟩, rfl⟩
  have e := h.1.2.2.2.2 () x hx (entryForm 0)
  rw [apply_eq_of_coe_eq_lie hx] at e
  norm_num [unevenForm_apply, pairRoot, entryForm_diagUnit] at e

end Standard

end

end QuantumGroup.HadicWeightRep
