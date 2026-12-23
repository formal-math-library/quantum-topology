import Canon.Algebra.Vertex.OperatorAlgebra.Basic
import Canon.Lemmas.VertexOperatorAlgebra.ConstantField
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

noncomputable section

namespace VertexOperatorAlgebra

open VertexOperator
open scoped TensorProduct

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem bddBelow_support_trivialY₀ (x : ℂ) :
    BddBelow (Function.support fun y : ℤ => (if y = 0 then (1 : Module.End ℂ ℂ) else 0) x) :=
  ⟨0, fun y hy => by
    by_contra h
    exact hy (by simp [show y ≠ 0 by omega])⟩

/-- The vertex operator `Y(1, z) = id` on `ℂ`. -/
def trivialY₀ : VertexOperator ℂ ℂ :=
  VertexOperator.of_coeff (fun n => if n = 0 then 1 else 0) bddBelow_support_trivialY₀

/-- The field `Y(a, z) = a · id` on `ℂ`. -/
def trivialY : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ :=
  LinearMap.toSpanSingleton ℂ _ trivialY₀

theorem ncoeff_trivialY₀ (n : ℤ) : ncoeff trivialY₀ n = if n = -1 then 1 else 0 := by
  rw [trivialY₀, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem ncoeff_trivialY (a : ℂ) (n : ℤ) :
    ncoeff (trivialY a) n = if n = -1 then a • 1 else 0 := by
  rw [trivialY, LinearMap.toSpanSingleton_apply, map_smul, Pi.smul_apply, ncoeff_trivialY₀]
  split_ifs <;> simp

private theorem commute_trivialY (a b : ℂ) (m n : ℤ) :
    Commute (ncoeff (trivialY a) m) (ncoeff (trivialY b) n) := by
  rw [ncoeff_trivialY, ncoeff_trivialY]
  split_ifs
  · exact ((Commute.refl 1).smul_left a).smul_right b
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- The one-dimensional vertex operator algebra `ℂ`, with `1 = 1`, `ω = 0` and `c = 0`. -/
def trivialVOA : VertexOperatorAlgebra ℂ where
  vacuum := 1
  Y := trivialY
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_Y_vacuum n := by rw [ncoeff_trivialY, one_smul]
  ncoeff_neg_one_vacuum a := by simp [ncoeff_trivialY]
  ncoeff_vacuum_of_nonneg a n hn := by simp [ncoeff_trivialY, show n ≠ -1 by omega]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_range_one, (commute_trivialY a b _ _).eq, sub_self, smul_zero]⟩
  translation a n := by
    simp only [map_zero, VertexOperator.stressCoeff, Pi.zero_apply, zero_mul, mul_zero, sub_self]
    rw [ncoeff_trivialY]
    split_ifs with h
    · simp [show n = 0 by omega]
    · simp
  virasoro m n := by simp [VertexOperator.stressCoeff]
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by simp [VertexOperator.stressCoeff])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hh
    rw [Module.End.mem_eigenspace_iff] at hx
    have : h • x = 0 := by rw [← hx]; simp [VertexOperator.stressCoeff]
    rcases smul_eq_zero.1 this with rfl | h0
    · simp
    · exact absurd h0 hx0⟩

private theorem ncoeff_moduleY (M : trivialVOA.ModuleCat) (a : ℂ) (n : ℤ) :
    ncoeff (M.Y a) n = if n = -1 then a • 1 else 0 := by
  have ha : a = a • trivialVOA.vacuum := (mul_one a).symm
  conv_lhs => rw [ha, map_smul, map_smul, Pi.smul_apply, M.ncoeff_Y_vacuum]
  split_ifs <;> simp

private theorem isStable_moduleY (M : trivialVOA.ModuleCat) (N : Submodule ℂ M.carrier) :
    IsStable M.Y N := fun a n x hx => by
  rw [ncoeff_moduleY]
  split_ifs
  · simpa using N.smul_mem a hx
  · simp

private theorem isHom_comp {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂]
    [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃] {Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁}
    {Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂} {Y₃ : V →ₗ[ℂ] VertexOperator ℂ M₃} {f : M₁ →ₗ[ℂ] M₂}
    {g : M₂ →ₗ[ℂ] M₃} (hf : IsHom Y₁ Y₂ f) (hg : IsHom Y₂ Y₃ g) : IsHom Y₁ Y₃ (g ∘ₗ f) :=
  fun a n x => by rw [LinearMap.comp_apply, hf, hg]; rfl

private theorem isomorphic_symm {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂]
    [Module ℂ M₂] {Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁} {Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂}
    (h : Isomorphic Y₁ Y₂) : Isomorphic Y₂ Y₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun a n x => e.injective ?_⟩
  have := he a n (e.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  exact this.symm

private theorem isomorphic_trans {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    {Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁} {Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂}
    {Y₃ : V →ₗ[ℂ] VertexOperator ℂ M₃} (h : Isomorphic Y₁ Y₂) (h' : Isomorphic Y₂ Y₃) :
    Isomorphic Y₁ Y₃ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', isHom_comp he he'⟩

private theorem isomorphic_of_isIrreducible (M : trivialVOA.ModuleCat) (hM : IsIrreducible M.Y) :
    Isomorphic M.Y trivialVOA.Y := by
  obtain ⟨hnt, hs⟩ := hM
  obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
  have htop : (ℂ ∙ x) = ⊤ := (hs _ (isStable_moduleY M _)).resolve_left
    (by rwa [Submodule.span_singleton_eq_bot])
  let e : ℂ ≃ₗ[ℂ] M.carrier :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ M.carrier x hx).trans (LinearEquiv.ofTop _ htop)
  refine ⟨e.symm, fun a n y => ?_⟩
  rw [ncoeff_moduleY]
  change _ = ncoeff (trivialY a) n _
  rw [ncoeff_trivialY]
  split_ifs <;> simp

/-- Degenerate case: the zero space carries no vertex operator algebra (`1 ≠ 0`).
Catalogue: qt-def-vertex-operator-algebra. -/
theorem isEmpty_of_subsingleton [Subsingleton V] : IsEmpty (VertexOperatorAlgebra V) :=
  ⟨fun A => A.vacuum_ne_zero (Subsingleton.elim _ _)⟩

/-- The axioms are consistent: `ℂ` with `Y(a, z) = a · id`, `ω = 0` is a VOA of central charge `0`.
Catalogue: qt-def-vertex-operator-algebra. -/
theorem exists_centralCharge_eq_zero :
    ∃ A : VertexOperatorAlgebra ℂ, A.centralCharge = 0 := ⟨trivialVOA, rfl⟩

/-- A module on which all vertex operators vanish is zero, since the vacuum acts as the
identity. -/
theorem subsingleton_of_Y_eq_zero {A : VertexOperatorAlgebra V} (M : A.ModuleCat) (hM : M.Y = 0) :
    Subsingleton M.carrier := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h := M.ncoeff_Y_vacuum (-1)
  rw [hM, LinearMap.zero_apply, map_zero, Pi.zero_apply, if_pos rfl] at h
  exact (LinearMap.congr_fun h x).symm

/-- If all the vertex operators are constant, the product `a_{(-1)} b` is commutative. -/
theorem ncoeff_neg_one_comm (A : VertexOperatorAlgebra V)
    (hA : ∀ (a : V) (n : ℤ), n ≠ -1 → ncoeff (A.Y a) n = 0) (a b : V) :
    ncoeff (A.Y a) (-1) b = ncoeff (A.Y b) (-1) a := by
  obtain ⟨N, hN⟩ := A.locality a b
  have h := hN (-1 - N) (-1)
  rw [Finset.sum_eq_single 0 (fun i _ hi => by
    rw [hA b (-1 + i) (by omega), mul_zero, zero_mul, sub_self, smul_zero]) (by simp)] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul, Nat.cast_zero,
    sub_zero, add_zero, sub_add_cancel] at h
  have h1 := LinearMap.congr_fun h A.vacuum
  simpa [A.ncoeff_neg_one_vacuum, sub_eq_zero] using h1

/-- With `ω = 0` the Virasoro relation `[L_2, L_{-2}] = 4 L_0 + c/2` forces `c = 0`.
Catalogue: qt-def-vertex-operator-algebra. -/
theorem centralCharge_eq_zero_of_conformalVector_eq_zero (A : VertexOperatorAlgebra V)
    (h : A.conformalVector = 0) : A.centralCharge = 0 := by
  have h2 := congrArg (· A.vacuum) (A.virasoro 2 (-2))
  simp only [h, map_zero, VertexOperator.stressCoeff, Pi.zero_apply, mul_zero, sub_self,
    smul_zero, zero_add, LinearMap.zero_apply, LinearMap.smul_apply, Module.End.one_apply] at h2
  norm_num at h2
  rcases smul_eq_zero.1 h2.symm with h3 | h3
  · simpa using h3
  · exact absurd h3 A.vacuum_ne_zero

/-- The translation `T = L_{-1}` is recovered from the fields: `T a = a_(-2) 1`.
Catalogue: qt-def-vertex-operator-algebra. -/
theorem virasoroMode_neg_one_apply (A : VertexOperatorAlgebra V) (a : V) :
    (A.Y A.conformalVector).stressCoeff (-1) a = ncoeff (A.Y a) (-2) A.vacuum := by
  have h0 : (A.Y A.conformalVector).stressCoeff (-1) A.vacuum = 0 :=
    A.ncoeff_vacuum_of_nonneg _ _ (by norm_num)
  have h := congrArg (· A.vacuum) (A.translation a (-1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, h0, map_zero,
    sub_zero, A.ncoeff_neg_one_vacuum] at h
  rw [h]
  norm_num

private theorem ncoeff_three_conformalVector (A : VertexOperatorAlgebra V) :
    ncoeff (A.Y A.conformalVector) 3 A.conformalVector = (A.centralCharge / 2) • A.vacuum := by
  have h := congrArg (· A.vacuum) (A.virasoro 2 (-2))
  norm_num [VertexOperator.stressCoeff, A.ncoeff_neg_one_vacuum, A.ncoeff_vacuum_of_nonneg] at h
  rw [h]
  congr 1
  ring

/-- Agreement: a VOA is a super VOA with zero odd part (the super sign is `+1` on even vectors).
Catalogue: qt-def-super-vertex-operator-algebra. -/
theorem exists_superVertexOperatorAlgebra (A : VertexOperatorAlgebra V) :
    ∃ S : SuperVertexOperatorAlgebra V, S.Y = A.Y ∧ S.parity 1 = ⊥ := by
  refine ⟨{ parity := fun p => if p = 0 then ⊤ else ⊥
            vacuum := A.vacuum
            Y := A.Y
            conformalVector := A.conformalVector
            centralCharge := A.centralCharge
            isCompl_parity := by simp [isCompl_top_bot]
            vacuum_mem := by simp
            conformalVector_mem := by simp
            ncoeff_mem := ?_
            vacuum_ne_zero := A.vacuum_ne_zero
            ncoeff_Y_vacuum := A.ncoeff_Y_vacuum
            ncoeff_neg_one_vacuum := A.ncoeff_neg_one_vacuum
            ncoeff_vacuum_of_nonneg := A.ncoeff_vacuum_of_nonneg
            locality := ?_
            translation := A.translation
            virasoro := A.virasoro
            iSup_eigenspace := ?_
            finiteDimensional_eigenspace := A.finiteDimensional_eigenspace
            exists_le_re := A.exists_le_re }, rfl,
    show (if (1 : ZMod 2) = 0 then (⊤ : Submodule ℂ V) else ⊥) = ⊥ from if_neg (by decide)⟩
  · intro p q a x n ha hx
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · simp [hp, hq]
      · simp only [hq, if_false, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact zero_mem _
    · simp only [hp, if_false, Submodule.mem_bot] at ha
      simp only [ha, map_zero, Pi.zero_apply, LinearMap.zero_apply]
      exact zero_mem _
  · intro p q a b ha hb
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst hp hq
        simpa using A.locality a b
      · simp only [hq, if_false, Submodule.mem_bot] at hb
        subst hb
        exact ⟨0, fun m n => by simp⟩
    · simp only [hp, if_false, Submodule.mem_bot] at ha
      subst ha
      exact ⟨0, fun m n => by simp⟩
  · rw [eq_top_iff, ← A.iSup_eigenspace]
    exact iSup_le fun n => le_iSup_of_le (2 * n) (le_of_eq (by congr 1; push_cast; ring))

/-- Degenerate case: the zero space carries no super VOA (`1 ≠ 0`).
Catalogue: qt-def-super-vertex-operator-algebra. -/
theorem _root_.SuperVertexOperatorAlgebra.isEmpty_of_subsingleton [Subsingleton V] :
    IsEmpty (SuperVertexOperatorAlgebra V) :=
  ⟨fun A => A.vacuum_ne_zero (Subsingleton.elim _ _)⟩

/-- The one-dimensional VOA `ℂ` is rational: all its modules are semisimple, one simple up to `≅`.
Catalogue: qt-def-rational-voa. -/
theorem isRational_trivialVOA : trivialVOA.IsRational :=
  ⟨fun M N _ => let ⟨N', h⟩ := N.exists_isCompl; ⟨N', isStable_moduleY M N', h⟩,
    ⟨1, fun S hS => ⟨0, 1, by decide, isomorphic_trans (isomorphic_of_isIrreducible _ (hS 0))
      (isomorphic_symm (isomorphic_of_isIrreducible _ (hS 1)))⟩⟩⟩

/-- Over a rational VOA, a nonzero module with no stable direct-sum decomposition is simple.
Catalogue: qt-def-rational-voa. -/
theorem IsRational.isIrreducible {A : VertexOperatorAlgebra V} (hA : A.IsRational)
    (M : A.ModuleCat) [Nontrivial M.carrier]
    (hM : ∀ N N' : Submodule ℂ M.carrier, IsStable M.Y N → IsStable M.Y N' → IsCompl N N' →
      N = ⊥ ∨ N' = ⊥) : IsIrreducible M.Y := by
  refine ⟨inferInstance, fun N hN => ?_⟩
  obtain ⟨N', hN', hc⟩ := hA.1 M N hN
  rcases hM N N' hN hN' hc with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [h] using hc.sup_eq_top)

/-- Degenerate example (`c = 0` analogue of the `E₈` example): `ℂ` is holomorphic, modules `Vec`.
Catalogue: qt-def-holomorphic-voa. -/
theorem isHolomorphic_trivialVOA : trivialVOA.IsHolomorphic :=
  ⟨isRational_trivialVOA, ⟨inferInstance, fun N _ => Ideal.eq_bot_or_top N⟩,
    isomorphic_of_isIrreducible⟩

/-- Over a holomorphic VOA any two simple modules are isomorphic (one simple object, as in `Vec`).
Catalogue: qt-def-holomorphic-voa. -/
theorem IsHolomorphic.isomorphic {A : VertexOperatorAlgebra V} (hA : A.IsHolomorphic)
    (M N : A.ModuleCat) (hM : IsIrreducible M.Y) (hN : IsIrreducible N.Y) :
    Isomorphic M.Y N.Y :=
  isomorphic_trans (hA.2.2 M hM) (isomorphic_symm (hA.2.2 N hN))

/-- The one-dimensional VOA `ℂ` satisfies condition (1): `dim V_0 = 1`, the simple modules have
conformal dimension `0` and are isomorphic to `ℂ`.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem conformalDimensionCondition_trivialVOA : trivialVOA.ConformalDimensionCondition := by
  have hL : ∀ M : trivialVOA.ModuleCat, (M.Y trivialVOA.conformalVector).stressCoeff 0 = 0 :=
    fun M => by
      change ncoeff (M.Y 0) (0 + 1) = 0
      rw [map_zero, map_zero]
      rfl
  have hT : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (h : ℂ),
      (0 : Module.End ℂ E).eigenspace h ≠ ⊥ → h = 0 := fun h hh => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hh
    rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
    exact (smul_eq_zero.1 hx.symm).resolve_right hx0
  refine ⟨?_, fun M hM => ⟨0, le_rfl, ?_, fun h' hh' => ⟨0, ?_⟩, fun _ =>
    isomorphic_of_isIrreducible M hM⟩⟩
  · change Module.finrank ℂ ((ncoeff (trivialY 0) (0 + 1)).eigenspace 0) = 1
    rw [map_zero, map_zero, Pi.zero_apply, Module.End.eigenspace_zero, LinearMap.ker_zero,
      finrank_top, Module.finrank_self]
  · have := hM.1
    rw [hL, Complex.ofReal_zero, Module.End.eigenspace_zero, LinearMap.ker_zero]
    exact top_ne_bot
  · rw [hL] at hh'
    simp [hT h' hh']

/-- Under the standing conditions, `V_0 = ℂ1`: every weight-zero vector is a multiple of the vacuum.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem StandingConditions.exists_eq_smul_vacuum {A : VertexOperatorAlgebra V}
    (hA : A.StandingConditions) (v : V)
    (hv : v ∈ ((A.Y A.conformalVector).stressCoeff 0).eigenspace 0) :
    ∃ c : ℂ, v = c • A.vacuum := by
  have h1 : A.vacuum ∈ ((A.Y A.conformalVector).stressCoeff 0).eigenspace 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact A.ncoeff_vacuum_of_nonneg _ _ (by norm_num)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨A.vacuum, h1⟩ :
    ((A.Y A.conformalVector).stressCoeff 0).eigenspace 0)
    (fun h => A.vacuum_ne_zero (congrArg Subtype.val h))).1 hA.conformalDimension.1 ⟨v, hv⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- A conformal embedding preserves the central charge (`ω_(3)ω = (c/2)1` on both sides).
Catalogue: qt-def-conformal-embedding. -/
theorem ConformalEmbedding.centralCharge_eq {A : VertexOperatorAlgebra V}
    {B : VertexOperatorAlgebra W} (f : ConformalEmbedding A B) :
    A.centralCharge = B.centralCharge := by
  have h := f.map_ncoeff A.conformalVector 3 A.conformalVector
  rw [ncoeff_three_conformalVector, map_smul, f.map_vacuum, f.map_conformalVector,
    ncoeff_three_conformalVector] at h
  have := smul_left_injective ℂ B.vacuum_ne_zero h
  simpa using this

/-- A conformal embedding preserves conformal weights: `f (V_h) ⊆ W_h`.
Catalogue: qt-def-conformal-embedding. -/
theorem ConformalEmbedding.map_mem_eigenspace {A : VertexOperatorAlgebra V}
    {B : VertexOperatorAlgebra W} (f : ConformalEmbedding A B) (h : ℂ) (x : V)
    (hx : x ∈ ((A.Y A.conformalVector).stressCoeff 0).eigenspace h) :
    f.toLinearMap x ∈ ((B.Y B.conformalVector).stressCoeff 0).eigenspace h := by
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [← f.map_conformalVector]
  change ncoeff _ (0 + 1) _ = _
  rw [← f.map_ncoeff]
  change f.toLinearMap ((A.Y A.conformalVector).stressCoeff 0 x) = _
  rw [hx, map_smul]

/-- A conformal embedding into a finite-dimensional VOA is an extension
(finite length is automatic).
Catalogue: qt-def-voa-extension. -/
theorem ConformalEmbedding.exists_extension_of_finiteDimensional [FiniteDimensional ℂ W]
    {A : VertexOperatorAlgebra V} {B : VertexOperatorAlgebra W} (f : ConformalEmbedding A B) :
    ∃ e : Extension A B, e.toConformalEmbedding = f := by
  refine ⟨⟨f, Module.finrank ℂ W + 1, fun c _ hc => ?_⟩, rfl⟩
  have hm : StrictMono fun i => Module.finrank ℂ (c i) :=
    fun i j hij => Submodule.finrank_lt_finrank_of_lt (hc hij)
  have := Fintype.card_le_of_injective
    (fun i => (⟨Module.finrank ℂ (c i), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩ :
      Fin (Module.finrank ℂ W + 1))) fun i j h => hm.injective (congrArg Fin.val h)
  simp at this

/-- The one-dimensional VOA `ℂ` is an extension of itself (identity embedding, length one).
Catalogue: qt-def-voa-extension. -/
theorem nonempty_extension_trivialVOA : Nonempty (Extension trivialVOA trivialVOA) :=
  let ⟨e, _⟩ := ConformalEmbedding.exists_extension_of_finiteDimensional
    ⟨LinearMap.id, Function.injective_id, rfl, fun _ _ _ => rfl, rfl⟩
  ⟨e⟩

/-- Degenerate witness: the one-dimensional VOA `ℂ` as a super VOA with zero odd part.
Catalogue: qt-def-super-vertex-operator-algebra. -/
def trivialSuperVOA : SuperVertexOperatorAlgebra ℂ :=
  (exists_superVertexOperatorAlgebra trivialVOA).choose

/-- Degenerate witness: the identity conformal embedding `ℂ ⊆ ℂ` of the one-dimensional VOA.
Catalogue: qt-def-conformal-embedding. -/
def idConformalEmbedding : ConformalEmbedding trivialVOA trivialVOA :=
  ⟨LinearMap.id, Function.injective_id, rfl, fun _ _ _ => rfl, rfl⟩

/-- Degenerate witness: the identity extension `ℂ ⊂ ℂ` of the one-dimensional VOA.
Catalogue: qt-def-voa-extension. -/
def idExtension : Extension trivialVOA trivialVOA :=
  (ConformalEmbedding.exists_extension_of_finiteDimensional idConformalEmbedding).choose

/-- Degenerate case `0 ⊠ M = 0`: a fusion product with the zero module is zero.
Catalogue: qt-con-fusion-tensor-product. -/
theorem IsFusionProduct.subsingleton {A : VertexOperatorAlgebra V} {M₁ M₂ W : A.ModuleCat}
    [Subsingleton M₁.carrier] {𝒴 : IntertwiningOperator M₁ M₂ W} (h : IsFusionProduct 𝒴) :
    Subsingleton W.carrier := by
  obtain ⟨f, -, huniq⟩ := h W 𝒴
  have hid := huniq LinearMap.id ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have h0 := huniq 0 ⟨fun a n x => by simp, fun h x₁ x₂ => by
    rw [Subsingleton.elim x₁ 0]
    simp⟩
  have hx : ∀ x : W.carrier, x = 0 := fun x => by
    simpa using LinearMap.congr_fun (hid.trans h0.symm) x
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

/-- The fusion product is unique up to a unique module isomorphism compatible with `𝒴`.
Catalogue: qt-con-fusion-tensor-product. -/
theorem IsFusionProduct.exists_linearEquiv {A : VertexOperatorAlgebra V} {M₁ M₂ W W' : A.ModuleCat}
    {𝒴 : IntertwiningOperator M₁ M₂ W} {𝒴' : IntertwiningOperator M₁ M₂ W'}
    (h : IsFusionProduct 𝒴) (h' : IsFusionProduct 𝒴') :
    ∃ e : W.carrier ≃ₗ[ℂ] W'.carrier, IsHom W.Y W'.Y e.toLinearMap ∧
      ∀ k x₁ x₂, e (𝒴.mode k x₁ x₂) = 𝒴'.mode k x₁ x₂ := by
  obtain ⟨f, ⟨hf, hf𝒴⟩, -⟩ := h W' 𝒴'
  obtain ⟨g, ⟨hg, hg𝒴⟩, -⟩ := h' W 𝒴
  obtain ⟨u, -, hu⟩ := h W 𝒴
  obtain ⟨u', -, hu'⟩ := h' W' 𝒴'
  have gf : g ∘ₗ f = LinearMap.id :=
    (hu _ ⟨isHom_comp hf hg, fun k x₁ x₂ => by rw [LinearMap.comp_apply, ← hf𝒴, ← hg𝒴]⟩).trans
      (hu _ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩).symm
  have fg : f ∘ₗ g = LinearMap.id :=
    (hu' _ ⟨isHom_comp hg hf, fun k x₁ x₂ => by rw [LinearMap.comp_apply, ← hg𝒴, ← hf𝒴]⟩).trans
      (hu' _ ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩).symm
  exact ⟨LinearEquiv.ofLinearMap f g fg gf, hf, fun k x₁ x₂ => (hf𝒴 k x₁ x₂).symm⟩

section Modules

open CategoryTheory MonoidalCategory

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
  [AddCommGroup M₃] [Module ℂ M₃]

private theorem bddBelow_support_stdY₀ (X : Type*) [AddCommGroup X] [Module ℂ X] (x : X) :
    BddBelow (Function.support fun y : ℤ => (if y = 0 then (1 : Module.End ℂ X) else 0) x) :=
  ⟨0, fun y hy => by
    by_contra h
    exact hy (by simp [show y ≠ 0 by omega])⟩

/-- The constant vertex operator `Y(1, z) = id` on a `ℂ`-module `X`. -/
def stdY₀ (X : Type*) [AddCommGroup X] [Module ℂ X] : VertexOperator ℂ X :=
  VertexOperator.of_coeff (fun n => if n = 0 then 1 else 0) (bddBelow_support_stdY₀ X)

/-- The constant fields `Y(a, z) = a · id` on a `ℂ`-module `X`. -/
def stdY (X : Type*) [AddCommGroup X] [Module ℂ X] : ℂ →ₗ[ℂ] VertexOperator ℂ X :=
  LinearMap.toSpanSingleton ℂ _ (stdY₀ X)

theorem ncoeff_stdY (X : Type*) [AddCommGroup X] [Module ℂ X] (a : ℂ) (n : ℤ) :
    ncoeff (stdY X a) n = if n = -1 then a • 1 else 0 := by
  rw [stdY, LinearMap.toSpanSingleton_apply, map_smul, Pi.smul_apply, stdY₀, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, smul_zero]

private theorem conformalVector_trivialVOA : trivialVOA.conformalVector = 0 := rfl

private theorem vacuum_trivialVOA : trivialVOA.vacuum = 1 := rfl

/-- Every linear map between modules over the one-dimensional VOA `ℂ` is a module map. -/
theorem isHom_moduleY (M N : trivialVOA.ModuleCat) (f : M.carrier →ₗ[ℂ] N.carrier) :
    IsHom M.Y N.Y f := fun a n x => by
  rw [ncoeff_moduleY, ncoeff_moduleY]
  split_ifs <;> simp

/-- Modules over the one-dimensional VOA `ℂ` are finite-dimensional (finite length).
Catalogue: qt-def-vertex-operator-algebra. -/
theorem finiteDimensional_carrier (M : trivialVOA.ModuleCat) : FiniteDimensional ℂ M.carrier := by
  by_contra hM
  obtain ⟨ℓ, hℓ⟩ := M.hasFiniteLength
  let b := Module.Basis.ofVectorSpace ℂ M.carrier
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℂ M.carrier) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hM (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℂ M.carrier)
  refine hℓ (fun i => Submodule.span ℂ (b '' (e '' Set.Iio (i : ℕ))))
    (fun i => isStable_moduleY M _) fun i j hij => lt_of_le_of_ne
      (Submodule.span_mono (Set.image_mono (Set.image_mono (Set.Iio_subset_Iio hij.le))))
      fun h => ?_
  have hmem : b (e i) ∈ Submodule.span ℂ (b '' (e '' Set.Iio (j : ℕ))) :=
    Submodule.subset_span ⟨e i, ⟨i, hij, rfl⟩, rfl⟩
  have h' : Submodule.span ℂ (b '' (e '' Set.Iio (i : ℕ))) =
      Submodule.span ℂ (b '' (e '' Set.Iio (j : ℕ))) := h
  rw [← h'] at hmem
  refine b.linearIndependent.notMem_span_image (s := e '' Set.Iio (i : ℕ)) ?_ hmem
  rintro ⟨k, hk, hki⟩
  exact lt_irrefl (i : ℕ) (e.injective hki ▸ hk)

attribute [local instance] finiteDimensional_carrier

/-- A finite-dimensional space `X` with the constant fields `Y(a, z) = a · id`, a module over the
one-dimensional VOA `ℂ` (for `X = ℂ`: the adjoint module). -/
def stdModule (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] :
    trivialVOA.ModuleCat where
  carrier := X
  Y := stdY X
  ncoeff_Y_vacuum n := by rw [ncoeff_stdY, vacuum_trivialVOA, one_smul]
  jacobi := jacobi_of_scalar trivialY (stdY X) (stdY X) ncoeff_trivialY (ncoeff_stdY X)
    (ncoeff_stdY X) (LinearMap.lsmul ℂ X) _ fun k a x => by
      rw [ncoeff_stdY]
      split_ifs <;> simp
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 (by
    rw [Module.End.mem_eigenspace_iff, conformalVector_trivialVOA, map_zero]
    simp [VertexOperator.stressCoeff])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hh
    rw [Module.End.mem_eigenspace_iff, conformalVector_trivialVOA, map_zero] at hx
    have : h • x = 0 := by rw [← hx]; simp [VertexOperator.stressCoeff]
    rcases smul_eq_zero.1 this with rfl | h0
    · simp
    · exact absurd h0 hx0⟩
  hasFiniteLength := by
    refine ⟨Module.finrank ℂ X + 1, fun c _ hc => ?_⟩
    have hm : StrictMono fun i => Module.finrank ℂ (c i) :=
      fun i j hij => Submodule.finrank_lt_finrank_of_lt (hc hij)
    have := Fintype.card_le_of_injective
      (fun i => (⟨Module.finrank ℂ (c i), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩ :
        Fin (Module.finrank ℂ X + 1))) fun i j h => hm.injective (congrArg Fin.val h)
    simp at this

/-- Degenerate witness: the adjoint module `ℂ` of the one-dimensional VOA `ℂ`.
Catalogue: qt-def-vertex-operator-algebra. -/
def adjointModule : trivialVOA.ModuleCat := stdModule ℂ

/-- `X ↦ (X, Y(a, z) = a · id)`. -/
def toModule : FGModuleCat ℂ ⥤ trivialVOA.ModuleCat where
  obj X := stdModule X
  map f := ⟨f.hom.hom, isHom_moduleY (stdModule _) (stdModule _) f.hom.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying finite-dimensional space of a module. -/
def ofModule : trivialVOA.ModuleCat ⥤ FGModuleCat ℂ where
  obj M := FGModuleCat.of ℂ M.carrier
  map f := FGModuleCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The module category of the one-dimensional VOA `ℂ` is `FGModuleCat ℂ`.
Catalogue: qt-def-vertex-operator-algebra. -/
def moduleEquiv : FGModuleCat ℂ ≌ trivialVOA.ModuleCat :=
  CategoryTheory.Equivalence.mk toModule ofModule
    (NatIso.ofComponents (fun X => Iso.refl X) fun _ => rfl)
    (NatIso.ofComponents (fun M =>
      { hom := ⟨LinearMap.id, isHom_moduleY (stdModule M.carrier) M LinearMap.id⟩
        inv := ⟨LinearMap.id, isHom_moduleY M (stdModule M.carrier) LinearMap.id⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) fun _ => rfl)

/-- An intertwining operator over the one-dimensional VOA `ℂ` lives at the mode `-1`.
Catalogue: qt-con-fusion-tensor-product. -/
theorem mode_eq_zero_of_ne {M₁ M₂ M₃ : trivialVOA.ModuleCat} (I : IntertwiningOperator M₁ M₂ M₃)
    {h : ℂ} (hh : h ≠ -1) : I.mode h = 0 := by
  ext x₁ : 1
  have := I.mode_translation (h + 1) x₁
  rw [conformalVector_trivialVOA, map_zero] at this
  simp only [VertexOperator.stressCoeff, Pi.zero_apply, LinearMap.zero_apply, map_zero,
    add_sub_cancel_right] at this
  rcases smul_eq_zero.1 this.symm with h0 | h0
  · exact absurd (by linear_combination -h0) hh
  · exact h0

/-- `x₁ ↦ x₂ ↦ x₁ ⊗ x₂`, valued in the module `M ⊗ N`. -/
def tensorMk (M N : trivialVOA.ModuleCat) : M.carrier →ₗ[ℂ] N.carrier →ₗ[ℂ]
    (stdModule (TensorProduct ℂ M.carrier N.carrier)).carrier :=
  TensorProduct.mk ℂ M.carrier N.carrier

/-- The canonical intertwining operator `𝒴(x₁, z) x₂ = x₁ ⊗ x₂` (at the mode `-1`) of type
`(M₁ ⊗ M₂; M₁ M₂)` over the one-dimensional VOA `ℂ`. -/
def fusionOp (M N : trivialVOA.ModuleCat) :
    IntertwiningOperator M N (stdModule (TensorProduct ℂ M.carrier N.carrier)) where
  mode h := if h = -1 then tensorMk M N else 0
  mode_eq_zero h x₁ x₂ := ⟨⌈-h.re⌉₊ + 1, fun k hk => by
    split_ifs with hh
    swap
    · rfl
    exfalso
    have hre := congrArg Complex.re hh
    simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    have := Nat.le_ceil (-h.re)
    have hk' : ((⌈-h.re⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at hk'
    linarith⟩
  jacobi := jacobi_of_scalar M.Y N.Y (stdY _) (ncoeff_moduleY M) (ncoeff_moduleY N)
    (ncoeff_stdY _) (tensorMk M N) _ fun k x y => by split_ifs <;> rfl
  mode_translation h x₁ := by
    rw [conformalVector_trivialVOA, map_zero]
    simp only [VertexOperator.stressCoeff, Pi.zero_apply, LinearMap.zero_apply, map_zero]
    by_cases h0 : h = 0
    · simp [h0]
    · rw [if_neg (by intro h1; exact h0 (by linear_combination h1))]
      simp

/-- Over the one-dimensional VOA `ℂ` the fusion product of `M` and `N` is `M ⊗ N`, with the
intertwining operator `𝒴(x₁, z) x₂ = x₁ ⊗ x₂`.
Catalogue: qt-con-fusion-tensor-product. -/
theorem isFusionProduct_fusionOp (M N : trivialVOA.ModuleCat) :
    IsFusionProduct (fusionOp M N) := by
  intro M₃ I
  have hY : (fusionOp M N).mode (-1) = tensorMk M N := if_pos rfl
  refine ⟨TensorProduct.lift (I.mode (-1)),
    ⟨isHom_moduleY (stdModule _) M₃ _, fun h x₁ x₂ => ?_⟩, fun g ⟨_, hg⟩ => ?_⟩
  · by_cases hh : h = -1
    · subst hh
      rw [hY]
      exact (TensorProduct.lift.tmul (f' := I.mode (-1)) x₁ x₂).symm
    · rw [mode_eq_zero_of_ne I hh]
      simp only [fusionOp, hh, if_false, LinearMap.zero_apply]
      exact (map_zero _).symm
  · refine TensorProduct.ext' fun x₁ x₂ => ?_
    have h2 := hg (-1) x₁ x₂
    rw [hY] at h2
    exact h2.symm.trans (TensorProduct.lift.tmul (f' := I.mode (-1)) x₁ x₂).symm

/-- Over the one-dimensional VOA `ℂ` the spaces of intertwining operators are finite-dimensional:
each is determined by the bilinear map at the mode `-1`. -/
theorem finite_intertwiningOperator (M₁ M₂ M₃ : trivialVOA.ModuleCat) : ∃ (n : ℕ)
    (I : Fin n → IntertwiningOperator M₁ M₂ M₃), ∀ J : IntertwiningOperator M₁ M₂ M₃,
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode := by
  let S : Submodule ℂ (ℂ → M₁.carrier →ₗ[ℂ] M₂.carrier →ₗ[ℂ] M₃.carrier) :=
    { carrier := {g | ∀ h, h ≠ -1 → g h = 0}
      add_mem' := fun ha hb h hh => by simp [ha h hh, hb h hh]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c g hg h hh => by simp [hg h hh] }
  have hinj : Function.Injective ((LinearMap.proj (-1 : ℂ)).comp S.subtype) := by
    intro g g' hgg'
    refine Subtype.ext (funext fun h => ?_)
    by_cases hh : h = -1
    · subst hh
      exact hgg'
    · rw [g.2 h hh, g'.2 h hh]
  have : FiniteDimensional ℂ S := Module.Finite.of_injective _ hinj
  let s := Set.range fun J : IntertwiningOperator M₁ M₂ M₃ => J.mode
  have hsS : Submodule.span ℂ s ≤ S := Submodule.span_le.2 (by
    rintro _ ⟨J, rfl⟩ h hh
    exact mode_eq_zero_of_ne J hh)
  have : FiniteDimensional ℂ (Submodule.span ℂ s) := Submodule.finiteDimensional_of_le hsS
  obtain ⟨t, hts, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset s).1
      ((Module.Finite.iff_fg (N := Submodule.span ℂ s)).1 inferInstance)
  choose f hf using fun x : t => hts x.2
  refine ⟨t.card, fun i => f (t.equivFin.symm i), fun J => ?_⟩
  have hJ : J.mode ∈ Submodule.span ℂ (t : Set _) := hspan ▸ Submodule.subset_span ⟨J, rfl⟩
  rw [Submodule.mem_span_finset] at hJ
  obtain ⟨c, -, hc⟩ := hJ
  refine ⟨fun i => c (t.equivFin.symm i), ?_⟩
  rw [← hc, ← Finset.sum_coe_sort t]
  simp only [hf]
  exact (Equiv.sum_comp t.equivFin.symm fun x : t =>
    c (x : ℂ → M₁.carrier →ₗ[ℂ] M₂.carrier →ₗ[ℂ] M₃.carrier) •
      (x : ℂ → M₁.carrier →ₗ[ℂ] M₂.carrier →ₗ[ℂ] M₃.carrier)).symm

/-- Degenerate witness (the `c = 0`, `V = ℂ` case): the one-dimensional VOA `ℂ` satisfies
Kirillov–Ostrik's standing conditions (1)-(3); its module category is `FGModuleCat ℂ`, rigid
symmetric monoidal, and the fusion product is the tensor product of vector spaces.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem standingConditions_trivialVOA : trivialVOA.StandingConditions where
  conformalDimension := conformalDimensionCondition_trivialVOA
  isRational := isRational_trivialVOA
  finite_intertwiningOperator := finite_intertwiningOperator
  isIrreducible := isHolomorphic_trivialVOA.2.1
  rigidBraided := by
    let _ : RigidCategory (FGModuleCat ℂ) := BraidedCategory.rigidCategoryOfRightRigidCategory
    exact ⟨Monoidal.transport moduleEquiv,
      ⟨(inferInstance : BraidedCategory (Monoidal.Transported moduleEquiv))⟩,
      ⟨(rigidCategoryOfEquivalence
        (Monoidal.equivalenceTransported moduleEquiv).symm.toAdjunction :
          RigidCategory (Monoidal.Transported moduleEquiv))⟩,
      fun M N => ⟨fusionOp M N, isFusionProduct_fusionOp M N⟩⟩

/-- Degenerate witness: the canonical intertwining operator `𝒴(x₁, z) x₂ = x₁ ⊗ x₂` of type
`(ℂ ⊗ ℂ; ℂ ℂ)` on the adjoint module of the one-dimensional VOA `ℂ`.
Catalogue: qt-con-fusion-tensor-product. -/
def adjointIntertwiningOperator :
    IntertwiningOperator adjointModule adjointModule (stdModule (TensorProduct ℂ ℂ ℂ)) :=
  fusionOp adjointModule adjointModule

/-- Some vertex operator algebra has a nonzero module. -/
theorem exists_module_nontrivial : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (A : VertexOperatorAlgebra V) (M : A.ModuleCat), Nontrivial M.carrier :=
  ⟨ℂ, inferInstance, inferInstance, trivialVOA, adjointModule, inferInstanceAs (Nontrivial ℂ)⟩

/-- Some intertwining operator is not zero. -/
theorem exists_intertwiningOperator_mode_ne_zero : ∃ (V : Type) (_ : AddCommGroup V)
    (_ : Module ℂ V) (A : VertexOperatorAlgebra V) (M₁ M₂ M₃ : A.ModuleCat)
    (I : IntertwiningOperator M₁ M₂ M₃), I.mode ≠ 0 := by
  refine ⟨ℂ, inferInstance, inferInstance, trivialVOA, adjointModule, adjointModule, _,
    adjointIntertwiningOperator, fun h => ?_⟩
  have h1 : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0 := by
    have h2 := LinearMap.congr_fun (LinearMap.congr_fun (congrFun h (-1)) (1 : ℂ)) (1 : ℂ)
    simp only [adjointIntertwiningOperator, fusionOp, if_pos] at h2
    exact h2
  have h3 := congrArg (TensorProduct.lid ℂ ℂ) h1
  simp at h3

/-- The constant fields `Y(a, z) = μ(a)` (only the mode `a_(-1) = μ(a)` nonzero) of a bilinear
product `μ` on `X`. -/
def constY {X : Type*} [AddCommGroup X] [Module ℂ X] (μ : X →ₗ[ℂ] X →ₗ[ℂ] X) :
    X →ₗ[ℂ] VertexOperator ℂ X :=
  LinearMap.llcomp ℂ X X (HahnModule ℤ ℂ X) (stdY₀ X) ∘ₗ μ

theorem ncoeff_constY {X : Type*} [AddCommGroup X] [Module ℂ X] (μ : X →ₗ[ℂ] X →ₗ[ℂ] X) (a : X)
    (n : ℤ) : ncoeff (constY μ a) n = if n = -1 then μ a else 0 := by
  have h : ncoeff (constY μ a) n = ncoeff (stdY₀ X) n ∘ₗ μ a := rfl
  rw [h, stdY₀, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]; rfl
  · rw [if_neg (by omega), if_neg h, LinearMap.zero_comp]

private theorem virasoroMode_constY_zero {X : Type*} [AddCommGroup X] [Module ℂ X]
    (μ : X →ₗ[ℂ] X →ₗ[ℂ] X) (n : ℤ) : (constY μ 0).stressCoeff n = 0 := by
  simp [VertexOperator.stressCoeff]

private theorem virasoroMode_zero' {X : Type*} [AddCommGroup X] [Module ℂ X] (n : ℤ) :
    (0 : VertexOperator ℂ X).stressCoeff n = 0 := by
  simp [VertexOperator.stressCoeff]

private theorem eq_zero_of_eigenspace_zero_ne_bot {X : Type*} [AddCommGroup X] [Module ℂ X]
    {h : ℂ} (hh : (0 : Module.End ℂ X).eigenspace h ≠ ⊥) : h = 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hh
  rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
  exact (smul_eq_zero.1 hx.symm).resolve_right hx0

private theorem hasFiniteLength_of_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (Y : V →ₗ[ℂ] VertexOperator ℂ X) : HasFiniteLength Y := by
  refine ⟨Module.finrank ℂ X + 1, fun c _ hc => ?_⟩
  have hm : StrictMono fun i => Module.finrank ℂ (c i) :=
    fun i j hij => Submodule.finrank_lt_finrank_of_lt (hc hij)
  have := Fintype.card_le_of_injective
    (fun i => (⟨Module.finrank ℂ (c i), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩ :
      Fin (Module.finrank ℂ X + 1))) fun i j h => hm.injective (congrArg Fin.val h)
  simp at this

/-- The multiplication of `ℂ[ε]/(ε²)` in the basis `1, ε`: `(a + bε)(c + dε) = ac + (ad + bc)ε`. -/
def dualMul : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  LinearMap.mk₂ ℂ (fun a x => (a.1 * x.1, a.1 * x.2 + a.2 * x.1))
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)

theorem dualMul_apply (a x : ℂ × ℂ) : dualMul a x = (a.1 * x.1, a.1 * x.2 + a.2 * x.1) := rfl

private theorem dualMul_one : dualMul (1, 0) = 1 :=
  LinearMap.ext fun x => Prod.ext (by simp [dualMul_apply]) (by simp [dualMul_apply])

/-- The vertex operator algebra `ℂ[ε]/(ε²)` (in the basis `1, ε`) with the constant fields
`Y(a, z) = a ·` (left multiplication), `1 = 1`, `ω = 0` and `c = 0`. -/
def dualNumberVOA : VertexOperatorAlgebra (ℂ × ℂ) where
  vacuum := (1, 0)
  Y := constY dualMul
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := by simp
  ncoeff_Y_vacuum n := by rw [ncoeff_constY, dualMul_one]
  ncoeff_neg_one_vacuum a := by
    rw [ncoeff_constY, if_pos rfl, dualMul_apply]
    exact Prod.ext (by simp) (by simp)
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_constY, if_neg (by omega)]; rfl
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_range_one, ncoeff_constY, ncoeff_constY]
    split_ifs
    · refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;>
        simp [dualMul_apply] <;> ring
    all_goals simp⟩
  translation a n := by
    rw [map_zero, virasoroMode_zero', zero_mul, mul_zero, sub_self, ncoeff_constY]
    split_ifs with h
    · simp [show n = 0 by omega]
    · simp
  virasoro m n := by simp [virasoroMode_zero']
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by simp [virasoroMode_zero'])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    rw [map_zero, virasoroMode_zero'] at hh
    simp [eq_zero_of_eigenspace_zero_ne_bot hh]⟩

private theorem dualNumberVOA_Y : dualNumberVOA.Y = constY dualMul := rfl

private theorem virasoroMode_dualNumberVOA :
    (dualNumberVOA.Y dualNumberVOA.conformalVector).stressCoeff 0 = 0 :=
  virasoroMode_constY_zero dualMul 0

/-- The adjoint module of `ℂ[ε]/(ε²)`: the space `ℂ[ε]/(ε²)` with its own fields. -/
def dualNumberModule : dualNumberVOA.ModuleCat where
  carrier := ℂ × ℂ
  Y := constY dualMul
  ncoeff_Y_vacuum := dualNumberVOA.ncoeff_Y_vacuum
  jacobi := jacobi_of_const (constY dualMul) (constY dualMul) (constY dualMul) dualMul dualMul
    dualMul (ncoeff_constY dualMul) (ncoeff_constY dualMul) (ncoeff_constY dualMul) dualMul _
    (fun k a x => by rw [ncoeff_constY]; split_ifs <;> rfl)
    (fun a x y => Prod.ext (by simp [dualMul_apply]; ring) (by simp [dualMul_apply]; ring))
    (fun a x y => Prod.ext (by simp [dualMul_apply]; ring) (by simp [dualMul_apply]; ring))
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by rw [show dualNumberVOA.conformalVector = 0 from rfl, map_zero]; simp [virasoroMode_zero'])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    rw [show dualNumberVOA.conformalVector = 0 from rfl, map_zero, virasoroMode_zero'] at hh
    simp [eq_zero_of_eigenspace_zero_ne_bot hh]⟩
  hasFiniteLength := hasFiniteLength_of_finiteDimensional _

/-- The line `εV = ℂε` is stable under the constant fields of `ℂ[ε]/(ε²)`. -/
private theorem isStable_dualNumber :
    IsStable (constY dualMul) ((⊥ : Submodule ℂ ℂ).prod ⊤) := fun a n x hx => by
  rw [ncoeff_constY]
  split_ifs
  · simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, and_true] at hx ⊢
    simp [dualMul_apply, hx]
  · exact zero_mem _

/-- `ℂ[ε]/(ε²)` is not rational: in its adjoint module the stable line `εV` has no stable
complement.
Catalogue: qt-def-rational-voa. -/
theorem not_isRational_dualNumberVOA : ¬ dualNumberVOA.IsRational := by
  rintro ⟨h, -⟩
  obtain ⟨N', hN', hc⟩ := h dualNumberModule _ isStable_dualNumber
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1
    (hc.sup_eq_top ▸ Submodule.mem_top : ((1 : ℂ), (0 : ℂ)) ∈ _)
  have hy1 : y.1 = 0 := by simpa [Submodule.mem_prod] using hy
  have hz1 : z.1 = 1 := by
    have := congrArg Prod.fst hyz
    simp only [Prod.fst_add, hy1, zero_add] at this
    exact this
  have h1 : ((0 : ℂ), (1 : ℂ)) ∈ N' := by
    have := hN' ((0 : ℂ), (1 : ℂ)) (-1) z hz
    change ncoeff (constY dualMul _) (-1) z ∈ N' at this
    rw [ncoeff_constY, if_pos rfl, dualMul_apply] at this
    simpa [hz1] using this
  have h2 : ((0 : ℂ), (1 : ℂ)) ∈ ((⊥ : Submodule ℂ ℂ).prod ⊤) := by simp [Submodule.mem_prod]
  have := (Submodule.mem_bot ℂ).1 (hc.disjoint.le_bot ⟨h2, h1⟩)
  exact one_ne_zero (congrArg Prod.snd this)

/-- `ℂ[ε]/(ε²)` is not holomorphic: the stable line `εV` is a proper nonzero stable subspace, so
`V` is not simple.
Catalogue: qt-def-holomorphic-voa. -/
theorem not_isHolomorphic_dualNumberVOA : ¬ dualNumberVOA.IsHolomorphic := by
  rintro ⟨-, ⟨-, h⟩, -⟩
  rcases h _ isStable_dualNumber with h | h
  · have : ((0 : ℂ), (1 : ℂ)) ∈ ((⊥ : Submodule ℂ ℂ).prod ⊤) := by simp [Submodule.mem_prod]
    rw [h] at this
    simp at this
  · have : ((1 : ℂ), (0 : ℂ)) ∈ ((⊥ : Submodule ℂ ℂ).prod ⊤) := by rw [h]; trivial
    simp [Submodule.mem_prod] at this

/-- `ℂ[ε]/(ε²)` fails condition (1): `L_0 = 0`, so `V_0 = V` has dimension `2`, not `1`.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem not_conformalDimensionCondition_dualNumberVOA :
    ¬ dualNumberVOA.ConformalDimensionCondition := by
  rintro ⟨h, -⟩
  rw [virasoroMode_dualNumberVOA, Module.End.eigenspace_zero, LinearMap.ker_zero,
    finrank_top] at h
  simp at h

/-- `ℂ[ε]/(ε²)` does not satisfy Kirillov–Ostrik's standing conditions.
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem not_standingConditions_dualNumberVOA : ¬ dualNumberVOA.StandingConditions :=
  fun h => not_conformalDimensionCondition_dualNumberVOA h.conformalDimension

/-- The conformal embedding `a ↦ (a, 0)` of the one-dimensional VOA `ℂ` into `ℂ[ε]/(ε²)`. -/
def inlConformalEmbedding : ConformalEmbedding trivialVOA dualNumberVOA where
  toLinearMap := LinearMap.inl ℂ ℂ ℂ
  injective := LinearMap.inl_injective
  map_vacuum := rfl
  map_ncoeff a n x := by
    change LinearMap.inl ℂ ℂ ℂ (ncoeff (trivialY a) n x) =
      ncoeff (constY dualMul (a, 0)) n (x, 0)
    rw [ncoeff_trivialY, ncoeff_constY]
    split_ifs
    · refine Prod.ext ?_ ?_ <;> simp [dualMul_apply]
    · rfl
  map_conformalVector := map_zero _

/-- The one-dimensional VOA `ℂ` embeds conformally in `ℂ[ε]/(ε²)` by `a ↦ (a, 0)`: the map
preserves `1`, `ω = 0` and the fields, `(a, 0) · (x, 0) = (ax, 0)`.
Catalogue: qt-def-conformal-embedding. -/
theorem nonempty_conformalEmbedding_trivialVOA_dualNumberVOA :
    Nonempty (ConformalEmbedding trivialVOA dualNumberVOA) :=
  ⟨inlConformalEmbedding⟩

/-- The shear `f(x, y) = (x + y, y)` of `ℂ[ε]/(ε²)` in the basis `1, ε`. -/
def dualShear : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.snd ℂ ℂ ℂ)

theorem dualShear_apply (x : ℂ × ℂ) : dualShear x = (x.1 + x.2, x.2) := rfl

/-- The shear `f(x, y) = (x + y, y)` of `ℂ[ε]/(ε²)` is injective and fixes `1` and `ω = 0`, but
it is not a conformal embedding: at `a = x = ε`, `n = -1`, `f(ε · ε) = 0` while
`f(ε) · f(ε) = (1, 1) · (1, 1) = (1, 2)`.
Catalogue: qt-def-conformal-embedding. -/
theorem not_conformalEmbedding_dualShear :
    Function.Injective dualShear ∧ dualShear dualNumberVOA.vacuum = dualNumberVOA.vacuum ∧
      dualShear dualNumberVOA.conformalVector = dualNumberVOA.conformalVector ∧
      ∀ e : ConformalEmbedding dualNumberVOA dualNumberVOA, e.toLinearMap ≠ dualShear := by
  refine ⟨fun x y h => ?_, ?_, map_zero _, fun e he => ?_⟩
  · simp only [dualShear_apply, Prod.mk.injEq] at h
    exact Prod.ext (by linear_combination h.1 - h.2) h.2
  · exact Prod.ext (by simp [dualShear_apply, dualNumberVOA]) rfl
  · have h := e.map_ncoeff (0, 1) (-1) (0, 1)
    rw [he] at h
    change dualShear (ncoeff (constY dualMul (0, 1)) (-1) (0, 1)) =
      ncoeff (constY dualMul (dualShear (0, 1))) (-1) (dualShear (0, 1)) at h
    rw [ncoeff_constY, ncoeff_constY, if_pos rfl, if_pos rfl] at h
    have h2 := congrArg Prod.snd h
    norm_num [dualShear_apply, dualMul_apply] at h2

/-- `ℂ[ε]/(ε²)` is an extension of the one-dimensional VOA `ℂ` via `a ↦ (a, 0)` (finite length,
as `ℂ[ε]/(ε²)` is finite-dimensional).
Catalogue: qt-def-voa-extension. -/
theorem nonempty_extension_trivialVOA_dualNumberVOA :
    Nonempty (Extension trivialVOA dualNumberVOA) :=
  let ⟨e, _⟩ := ConformalEmbedding.exists_extension_of_finiteDimensional inlConformalEmbedding
  ⟨e⟩

/-- `ℂ` is not an extension of `ℂ[ε]/(ε²)`: no linear map `ℂ² → ℂ` is injective.
Catalogue: qt-def-voa-extension. -/
theorem isEmpty_extension_dualNumberVOA_trivialVOA :
    IsEmpty (Extension dualNumberVOA trivialVOA) :=
  ⟨fun e => by
    have := LinearMap.finrank_le_finrank_of_injective e.injective
    simp at this⟩

/-- The multiplication of the exterior algebra `Λ(ℂ²)` in the basis `(1, θ₁θ₂ | θ₁, θ₂)`. -/
def extMul : ((ℂ × ℂ) × (ℂ × ℂ)) →ₗ[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) →ₗ[ℂ] ((ℂ × ℂ) × (ℂ × ℂ)) :=
  LinearMap.mk₂ ℂ (fun a x =>
    ((a.1.1 * x.1.1, a.1.1 * x.1.2 + a.1.2 * x.1.1 + a.2.1 * x.2.2 - a.2.2 * x.2.1),
      (a.1.1 * x.2.1 + a.2.1 * x.1.1, a.1.1 * x.2.2 + a.2.2 * x.1.1)))
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)
    (fun _ _ _ => by ext <;> simp <;> ring) (fun _ _ _ => by ext <;> simp <;> ring)

theorem extMul_apply (a x : (ℂ × ℂ) × (ℂ × ℂ)) : extMul a x =
    ((a.1.1 * x.1.1, a.1.1 * x.1.2 + a.1.2 * x.1.1 + a.2.1 * x.2.2 - a.2.2 * x.2.1),
      (a.1.1 * x.2.1 + a.2.1 * x.1.1, a.1.1 * x.2.2 + a.2.2 * x.1.1)) := rfl

/-- The parity of `Λ(ℂ²)`: even part `span{1, θ₁θ₂}`, odd part `span{θ₁, θ₂}`. -/
def extParity (p : ZMod 2) : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ)) :=
  if p = 0 then (⊤ : Submodule ℂ (ℂ × ℂ)).prod ⊥ else (⊥ : Submodule ℂ (ℂ × ℂ)).prod ⊤

private theorem mem_extParity_zero (a : (ℂ × ℂ) × (ℂ × ℂ)) : a ∈ extParity 0 ↔ a.2 = 0 := by
  simp [extParity, Submodule.mem_prod]

private theorem mem_extParity_one (a : (ℂ × ℂ) × (ℂ × ℂ)) : a ∈ extParity 1 ↔ a.1 = 0 := by
  rw [extParity, if_neg (by decide)]
  simp [Submodule.mem_prod]

private theorem zmod_two_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem extMul_one : extMul ((1, 0), (0, 0)) = 1 :=
  LinearMap.ext fun x => by ext <;> simp [extMul_apply]

/-- The super vertex operator algebra `Λ(ℂ²)` (in the basis `(1, θ₁θ₂ | θ₁, θ₂)`) with the constant
fields `Y(a, z) = a ·` (left multiplication), parity by degree, `1 = 1`, `ω = 0` and `c = 0`. -/
def exteriorSuperVOA : SuperVertexOperatorAlgebra ((ℂ × ℂ) × (ℂ × ℂ)) where
  parity := extParity
  vacuum := ((1, 0), (0, 0))
  Y := constY extMul
  conformalVector := 0
  centralCharge := 0
  isCompl_parity := by
    rw [extParity, extParity, if_pos rfl, if_neg (by decide)]
    constructor
    · rw [disjoint_iff, Submodule.prod_inf_prod]
      simp
    · rw [codisjoint_iff, Submodule.prod_sup_prod]
      simp
  vacuum_mem := by simp [mem_extParity_zero]
  conformalVector_mem := zero_mem _
  ncoeff_mem p q a x n ha hx := by
    rw [ncoeff_constY]
    split_ifs
    swap
    · exact zero_mem _
    rcases zmod_two_cases p with rfl | rfl <;> rcases zmod_two_cases q with rfl | rfl
    · rw [mem_extParity_zero] at ha hx
      rw [add_zero, mem_extParity_zero]
      simp [extMul_apply, ha, hx]
    · rw [mem_extParity_zero] at ha
      rw [mem_extParity_one] at hx
      rw [zero_add, mem_extParity_one]
      simp [extMul_apply, ha, hx]
    · rw [mem_extParity_one] at ha
      rw [mem_extParity_zero] at hx
      rw [add_zero, mem_extParity_one]
      simp [extMul_apply, ha, hx]
    · rw [mem_extParity_one] at ha hx
      rw [show (1 + 1 : ZMod 2) = 0 from rfl, mem_extParity_zero]
      simp [extMul_apply, ha, hx]
  vacuum_ne_zero := by simp
  ncoeff_Y_vacuum n := by rw [ncoeff_constY, extMul_one]
  ncoeff_neg_one_vacuum a := by
    rw [ncoeff_constY, if_pos rfl]
    ext <;> simp [extMul_apply]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_constY, if_neg (by omega)]; rfl
  locality p q a b ha hb := ⟨0, fun m n => by
    rw [Finset.sum_range_one, ncoeff_constY, ncoeff_constY]
    split_ifs
    swap
    all_goals try simp
    rcases zmod_two_cases p with rfl | rfl <;> rcases zmod_two_cases q with rfl | rfl
    all_goals
      first
      | rw [mem_extParity_zero] at ha
      | rw [mem_extParity_one] at ha
    all_goals
      first
      | rw [mem_extParity_zero] at hb
      | rw [mem_extParity_one] at hb
    all_goals
      refine LinearMap.ext fun x => ?_
      ext <;> simp [extMul_apply, ha, hb, show (1 : ZMod 2).val = 1 from rfl] <;> ring⟩
  translation a n := by
    rw [map_zero, virasoroMode_zero', zero_mul, mul_zero, sub_self, ncoeff_constY]
    split_ifs with h
    · simp [show n = 0 by omega]
    · simp
  virasoro m n := by simp [virasoroMode_zero']
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by simp [virasoroMode_zero'])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    rw [map_zero, virasoroMode_zero'] at hh
    simp [eq_zero_of_eigenspace_zero_ne_bot hh]⟩

/-- The super VOA `Λ(ℂ²)` has nonzero odd part: `θ₁ ∈ V_1̄`.
Catalogue: qt-def-super-vertex-operator-algebra. -/
theorem exteriorSuperVOA_parity_one_ne_bot : exteriorSuperVOA.parity 1 ≠ ⊥ := by
  intro h
  have : (((0 : ℂ), (0 : ℂ)), ((1 : ℂ), (0 : ℂ))) ∈ exteriorSuperVOA.parity 1 :=
    (mem_extParity_one _).2 rfl
  rw [h] at this
  simp at this

/-- The fields of the super VOA `Λ(ℂ²)` fail the ordinary locality of a VOA,
`(z - w)^N [Y(a, z), Y(b, w)] = 0`: for `a = θ₁`, `b = θ₂` the constant fields isolate the term
`θ₁θ₂ - θ₂θ₁ = 2θ₁θ₂ ≠ 0` for every `N`.
Catalogue: qt-def-super-vertex-operator-algebra. -/
theorem not_locality_exteriorSuperVOA : ¬ ∀ a b : (ℂ × ℂ) × (ℂ × ℂ), ∃ N : ℕ, ∀ m n : ℤ,
    ∑ i ∈ Finset.range (N + 1), ((-1 : ℂ) ^ i * N.choose i) •
      (ncoeff (exteriorSuperVOA.Y a) (m + N - i) * ncoeff (exteriorSuperVOA.Y b) (n + i) -
        ncoeff (exteriorSuperVOA.Y b) (n + i) * ncoeff (exteriorSuperVOA.Y a) (m + N - i)) =
      0 := by
  intro h
  obtain ⟨N, hN⟩ := h ((0, 0), (1, 0)) ((0, 0), (0, 1))
  have h0 := hN (-1 - N) (-1)
  change ∑ i ∈ Finset.range (N + 1), ((-1 : ℂ) ^ i * N.choose i) •
      (ncoeff (constY extMul _) (-1 - N + N - i) * ncoeff (constY extMul _) (-1 + i) -
        ncoeff (constY extMul _) (-1 + i) * ncoeff (constY extMul _) (-1 - N + N - i)) = 0 at h0
  rw [Finset.sum_eq_single 0] at h0
  · have := congrArg (·.1.2) (LinearMap.congr_fun h0 ((1, 0), (0, 0)))
    norm_num [ncoeff_constY, extMul_apply] at this
  · intro i _ hi
    rw [ncoeff_constY extMul _ (-1 + i), if_neg (by omega)]
    simp
  · simp

end Modules

section Braiding

open CategoryTheory MonoidalCategory

/-- Regime check: under the standing conditions, the braiding that condition (3) provides comes
with its reverse `β'_{X,Y} = (β_{Y,X})⁻¹`, which condition (3) admits as well; so condition (3)
cannot tell a braiding from its reverse (Huang–Lepowsky chirality).
Catalogue: qt-def-standing-niceness-conditions-on-a-vertex-operator-algebra. -/
theorem standing_rigidBraided_reverse {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : VertexOperatorAlgebra V} (hA : A.StandingConditions) :
    ∃ mon : MonoidalCategory A.ModuleCat, letI := mon;
      ∃ β β' : BraidedCategory A.ModuleCat, Nonempty (RigidCategory A.ModuleCat) ∧
        (∀ M N : A.ModuleCat, ∃ 𝒴 : IntertwiningOperator M N (M ⊗ N), IsFusionProduct 𝒴) ∧
        ∀ X Y : A.ModuleCat, (β'.braiding X Y).hom = (β.braiding Y X).inv := by
  obtain ⟨mon, ⟨β⟩, hR, hF⟩ := hA.rigidBraided
  let _ := mon
  exact ⟨mon, β, @reverseBraiding _ _ _ β, hR, hF, fun _ _ => rfl⟩

end Braiding

end VertexOperatorAlgebra

end
