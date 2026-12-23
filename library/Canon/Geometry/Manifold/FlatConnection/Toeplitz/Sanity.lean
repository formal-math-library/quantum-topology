import Canon.Geometry.Manifold.FlatConnection.Toeplitz
import Canon.Lemmas.SU2Rep.Character
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RepresentationTheory.Irreducible

open Matrix CategoryTheory MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace FlatConnection.Sanity

local notation "SU₂" => specialUnitaryGroup (Fin 2) ℂ
local notation "SU(" n ")" => specialUnitaryGroup (Fin n) ℂ

/-- The quaternion `i = diag(i, -i)` in `SU(2)`. -/
def quatI : SU₂ := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- The quaternion `j` in `SU(2)`. -/
def quatJ : SU₂ := ⟨!![0, 1; -1, 0], by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

/-- `-1` in `SU(2)`. -/
def negOneSU : SU₂ := ⟨-1, by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  simp [Matrix.det_neg]⟩

/-- The genus-two tuple `(a₁, b₁, a₂, b₂) = (i, j, j, i)`. -/
def quatTuple : Fin 2 × Fin 2 → SU₂
  | (0, 0) => quatI
  | (1, 1) => quatI
  | _ => quatJ

/-- The tuple on `π₁(Σ₂ × S¹)` with `t ↦ t₀` and `(i, j, j, i)` on the surface generators. -/
def circleTuple (t : SU₂) : Option (Fin 2 × Fin 2) → SU₂ := fun o => o.elim t quatTuple

theorem span_not_bot_or_top {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ¬ (Submodule.span ℂ {v} = ⊥ ∨ Submodule.span ℂ {v} = ⊤) := by
  rintro (h | h)
  · exact hv (Submodule.span_singleton_eq_bot.mp h)
  · have h1 := finrank_span_singleton (K := ℂ) hv
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    norm_num at h1

theorem isIrreducible_of_quat {X : Type*} (ρ : X → SU₂) {a b : X} (ha : ρ a = quatI)
    (hb : ρ b = quatJ) : IsIrreducible ρ := by
  refine ⟨two_pos, fun W hW => ?_⟩
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hW0
  have hA : ∀ w ∈ W, ![Complex.I * w 0, -Complex.I * w 1] ∈ W := fun w hw => by
    have := hW a w hw
    rw [ha] at this
    convert this using 1
    ext i
    fin_cases i <;> simp [quatI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ : ∀ w ∈ W, ![w 1, -w 0] ∈ W := fun w hw => by
    have := hW b w hw
    rw [hb] at this
    convert this using 1
    ext i
    fin_cases i <;> simp [quatJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hI := Complex.I_ne_zero
  have hscale : ∀ (c : ℂ) (u : Fin 2 → ℂ), c ≠ 0 → c • u ∈ W → u ∈ W := fun c u hc h => by
    simpa [smul_smul, inv_mul_cancel₀ hc] using W.smul_mem c⁻¹ h
  have he : ![1, 0] ∈ W ∨ ![0, 1] ∈ W := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> simp [h0, h1])
      right
      refine hscale (-2 * Complex.I * v 1) _ (by simp [hI, h1]) ?_
      convert W.sub_mem (hA v hvW) (W.smul_mem Complex.I hvW) using 1
      ext i
      fin_cases i <;> simp [h0]
      ring
    · left
      refine hscale (2 * Complex.I * v 0) _ (by simp [hI, h0]) ?_
      convert W.add_mem (W.smul_mem Complex.I hvW) (hA v hvW) using 1
      ext i
      fin_cases i <;> simp
      ring
  have h01 : ![1, 0] ∈ W ∧ ![0, 1] ∈ W := by
    rcases he with h | h
    · refine ⟨h, ?_⟩
      convert W.neg_mem (hJ _ h) using 1
      ext i
      fin_cases i <;> simp
    · refine ⟨?_, h⟩
      convert hJ _ h using 1
      ext i
      fin_cases i <;> simp
  rw [eq_top_iff]
  intro w _
  have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hw]
  exact W.add_mem (W.smul_mem _ h01.1) (W.smul_mem _ h01.2)

theorem quatTuple_mem :
    quatTuple ∈ wordVariety (FreeGroup.mk (surfaceWord 2)) (ConjClasses.mk 1) := by
  change ConjClasses.mk _ = _
  congr 1
  have hw : FreeGroup.mk (surfaceWord 2) =
      FreeGroup.of (0, 0) * FreeGroup.of (0, 1) * (FreeGroup.of (0, 0))⁻¹ *
        (FreeGroup.of (0, 1))⁻¹ * (FreeGroup.of (1, 0) * FreeGroup.of (1, 1) *
          (FreeGroup.of (1, 0))⁻¹ * (FreeGroup.of (1, 1))⁻¹) := rfl
  rw [hw]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
  rw [show quatTuple (0, 0) = quatI from rfl, show quatTuple (0, 1) = quatJ from rfl,
    show quatTuple (1, 0) = quatJ from rfl, show quatTuple (1, 1) = quatI from rfl]
  group

/-- The representation of `FreeGroup X` on `ℂⁿ` induced by a tuple `ρ : X → SU(n)`. -/
def freeRep {X : Type*} {n : ℕ} (ρ : X → SU(n)) : Representation ℂ (FreeGroup X) (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    ((specialUnitaryGroup (Fin n) ℂ).subtype.comp (FreeGroup.lift ρ))

theorem freeRep_of {X : Type*} {n : ℕ} (ρ : X → SU(n)) (x : X) (v : Fin n → ℂ) :
    freeRep ρ (FreeGroup.of x) v = (ρ x : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := by
  simp [freeRep]

/-- A subspace invariant under every generator `ρ(x)` is invariant under all of `FreeGroup X`
(for `ρ(x)⁻¹`: `ρ(x)` restricts to an injective, hence surjective, endomorphism of `W`). -/
theorem freeRep_mem {X : Type*} {n : ℕ} (ρ : X → SU(n)) (W : Submodule ℂ (Fin n → ℂ))
    (hW : ∀ x, ∀ v ∈ W, (ρ x : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W) (w : FreeGroup X) :
    ∀ v ∈ W, freeRep ρ w v ∈ W := by
  induction w using FreeGroup.induction_on with
  | C1 => intro v hv; simpa using hv
  | of x => intro v hv; rw [freeRep_of]; exact hW x v hv
  | inv_of x hx =>
    intro v hv
    have hinj : Function.Injective ((freeRep ρ (FreeGroup.of x)).restrict hx) := fun a b hab => by
      have h := congrArg (fun u : W => freeRep ρ (FreeGroup.of x)⁻¹ u) hab
      simp only [LinearMap.coe_restrict_apply] at h
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one] at h
      exact Subtype.ext h
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj ⟨v, hv⟩
    have hu' : freeRep ρ (FreeGroup.of x) u = v := congrArg Subtype.val hu
    rw [← hu', ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    exact u.2
  | mul a b ha hb =>
    intro v hv
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb v hv)

/-- Agreement: `IsIrreducible ρ` is Mathlib's `Representation.IsIrreducible` of the induced
representation of `FreeGroup X` on `ℂⁿ`. -/
theorem isIrreducible_iff {X : Type*} {n : ℕ} (ρ : X → SU(n)) :
    IsIrreducible ρ ↔ (freeRep ρ).IsIrreducible := by
  constructor
  · rintro ⟨hn, h⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun he => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }
    · exact bot_ne_top (congrArg Subrepresentation.toSubmodule he)
    · rcases h σ.toSubmodule fun x v hv => by
          rw [← freeRep_of]; exact σ.apply_mem_toSubmodule _ hv with h' | h'
      · exact Or.inl (Subrepresentation.toSubmodule_injective h')
      · exact Or.inr (Subrepresentation.toSubmodule_injective h')
  · intro h
    refine ⟨Nat.pos_of_ne_zero fun hn => ?_, fun W hW => ?_⟩
    · subst hn
      obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
      exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
    · rcases h.eq_bot_or_eq_top ⟨W, fun w v hv => freeRep_mem ρ W hW w v hv⟩ with h' | h'
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h')
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h')

/-- For genus `2`, the irreducible locus `Ms` is nonempty (`(i, j, j, i)` lies in it). -/
theorem irreducibleLocus_two_nonempty : (irreducibleLocus 2).Nonempty :=
  ⟨_, ⟨quatTuple, quatTuple_mem⟩,
    isIrreducible_of_quat quatTuple (a := (0, 0)) (b := (0, 1)) rfl rfl, rfl⟩

/-- Degenerate: on the sphere (`g = 0`) the only representation is trivial, so `Ms = ∅`. -/
theorem irreducibleLocus_zero : irreducibleLocus 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  have hv : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  exact span_not_bot_or_top hv (hρ.2 _ fun x => x.1.elim0)

/-- Degenerate: the representation in `SU(0)` (on `ℂ⁰ = 0`) is not irreducible. -/
theorem not_isIrreducible_SU_zero :
    ¬ IsIrreducible (fun _ : Unit => (1 : specialUnitaryGroup (Fin 0) ℂ)) :=
  fun h => lt_irrefl 0 h.1

/-- Degenerate: `X(S² × S¹) = ∅`, since every representation of `π₁ = ℤ` into `SU(2)` fixes an
eigenline of `ρ(t)`. -/
theorem circleProductCharacterVariety_zero : circleProductCharacterVariety 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨μ, hμ⟩ :=
    Module.End.exists_eigenvalue (Matrix.toLin' (ρ.1 none : Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine span_not_bot_or_top hv.2 (hρ.2 _ ?_)
  rintro (_ | x) w hw
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, ← Matrix.toLin'_apply, hv.apply_eq_smul, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * μ, rfl⟩
  · exact x.1.elim0

/-- A family of commuting elements of `SU(2)` is reducible. -/
theorem not_isIrreducible_of_commute {X : Type*} (ρ : X → SU₂) (h : ∀ x y, Commute (ρ x) (ρ y)) :
    ¬ IsIrreducible ρ := by
  intro hρ
  have hv : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine span_not_bot_or_top hv (hρ.2 _ fun x w hw => ?_)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ x : Matrix (Fin 2) (Fin 2) ℂ))
  have htop := (hρ.2 (Module.End.eigenspace (Matrix.toLin' (ρ x : Matrix (Fin 2) (Fin 2) ℂ)) μ)
      fun y v hv => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← hv, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ v) (congrArg Subtype.val (h x y).eq)).resolve_left hμ
  have hw' := Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top : w ∈ _)
  rw [Matrix.toLin'_apply] at hw'
  rw [hw']
  exact Submodule.smul_mem _ _ hw

/-- Degenerate: `X(S¹ × S¹ × S¹) = ∅`, since the group `ℤ³` is commutative. -/
theorem circleProductCharacterVariety_one : circleProductCharacterVariety 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  have h01 : Commute (ρ.1 (some (0, 0))) (ρ.1 (some (0, 1))) := by
    have h : ConjClasses.mk (FreeGroup.lift (ρ.1 ∘ some) (FreeGroup.mk (surfaceWord 1))) =
      ConjClasses.mk 1 := ρ.2.1
    have hw : FreeGroup.mk (surfaceWord 1) =
      FreeGroup.of (0, 0) * FreeGroup.of (0, 1) * (FreeGroup.of (0, 0))⁻¹ *
        (FreeGroup.of (0, 1))⁻¹ := rfl
    rw [hw, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Function.comp_apply] at h
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h)
  refine not_isIrreducible_of_commute ρ.1 (fun x y => ?_) hρ
  rcases x with _ | ⟨x, x'⟩ <;> rcases y with _ | ⟨y, y'⟩
  · exact Commute.refl _
  · exact ρ.2.2 _
  · exact (ρ.2.2 _).symm
  · obtain rfl := Subsingleton.elim x 0
    obtain rfl := Subsingleton.elim y 0
    fin_cases x' <;> fin_cases y'
    exacts [Commute.refl _, h01, h01.symm, Commute.refl _]

theorem circleTuple_negOne_mem :
    circleTuple negOneSU ∈ circleProductVariety 2 SU₂ :=
  ⟨quatTuple_mem, fun x => by
    show negOneSU * quatTuple x = quatTuple x * negOneSU
    exact Subtype.ext (by simp [negOneSU])⟩

/-- Test (`ρ(t) = ±1`): the class of `(i, j, j, i; t = -1)` lies in `X(Σ₂ × S¹)`. -/
theorem circleTuple_negOne_mem_characterVariety :
    (Quotient.mk'' ⟨circleTuple negOneSU, circleTuple_negOne_mem⟩ :
      CircleProductModuli 2 SU₂) ∈ circleProductCharacterVariety 2 :=
  ⟨⟨circleTuple negOneSU, circleTuple_negOne_mem⟩,
    isIrreducible_of_quat (circleTuple negOneSU) (a := some (0, 0)) (b := some (0, 1)) rfl rfl, rfl⟩

/-- Non-instance: `(i, j, j, i; t = i)` is not a representation of `π₁(Σ₂ × S¹)`, since
`t = i` does not commute with `b₁ = j`. -/
theorem circleTuple_quatI_not_mem : circleTuple quatI ∉ circleProductVariety 2 SU₂ := by
  intro h
  have hc : quatI * quatJ = quatJ * quatI := (h.2 (0, 1)).eq
  have h1 := congrArg (fun m : SU₂ => (m : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hc
  simp [quatI, quatJ] at h1
  exact Complex.I_ne_zero (by linear_combination h1 / 2)

/-- Edge (the ambient carrier is wider than `X(Σ × S¹)`): the class of the trivial representation
lies in `CircleProductModuli 2 SU(2)` but not in `X(Σ₂ × S¹) = circleProductCharacterVariety 2`:
it fixes every line of `ℂ²`. -/
theorem exists_circleProductModuli_not_mem_characterVariety :
    ∃ c : FlatConnection.CircleProductModuli 2 (specialUnitaryGroup (Fin 2) ℂ),
      c ∉ FlatConnection.circleProductCharacterVariety 2 := by
  have h1 : (fun _ => 1 : Option (Fin 2 × Fin 2) → SU₂) ∈ circleProductVariety 2 SU₂ :=
    ⟨by
      change ConjClasses.mk _ = _
      rw [← FreeGroup.lift_unique (f := (fun _ => (1 : SU₂)) ∘ some) 1 (fun _ => rfl)]
      rfl, fun _ => Commute.one_left _⟩
  refine ⟨Quotient.mk'' ⟨_, h1⟩, ?_⟩
  rintro ⟨ρ, hρ, he⟩
  obtain ⟨k, hk⟩ := Quotient.exact he
  have hρ1 : ρ.1 = fun _ => 1 := by
    rw [← hk]
    funext o
    simp only [SubMulAction.val_smul, Pi.smul_apply, smul_one]
  have hv : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine span_not_bot_or_top hv (hρ.2 _ fun x w hw => ?_)
  rw [hρ1]
  show ((1 : SU₂) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ∈ _
  rw [OneMemClass.coe_one, Matrix.one_mulVec]
  exact hw

/-- Lemma (the relators): `ρ` lies in `circleProductVariety g G` iff the lift of `ρ` kills the
relators `[t, aᵢ]`, `[t, bᵢ]` and `∏[aᵢ, bᵢ]` of `π₁(Σ_g × S¹)`. -/
theorem circleProductVariety_mem_iff_relators (g : ℕ) (G : Type*) [Group G]
    (ρ : Option (Fin g × Fin 2) → G) :
    ρ ∈ circleProductVariety g G ↔
      ∀ r ∈ (Set.range fun x : Fin g × Fin 2 => FreeGroup.of none * FreeGroup.of (some x) *
            (FreeGroup.of none)⁻¹ * (FreeGroup.of (some x))⁻¹) ∪
          {FreeGroup.map some (FreeGroup.mk (surfaceWord g))}, FreeGroup.lift ρ r = 1 := by
  have hw : FreeGroup.lift ρ (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) =
      FreeGroup.lift (ρ ∘ some) (FreeGroup.mk (surfaceWord g)) := by
    rw [← FreeGroup.lift_unique (f := ρ ∘ some) ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
          Function.comp_apply])]
    rfl
  have hc : ∀ x : Fin g × Fin 2,
      FreeGroup.lift ρ (FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
        (FreeGroup.of (some x))⁻¹) = 1 ↔ Commute (ρ none) (ρ (some x)) := by
    intro x
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    rfl
  constructor
  · rintro ⟨h1, h2⟩ r (⟨x, rfl⟩ | hr)
    · exact (hc x).mpr (h2 x)
    · rw [Set.mem_singleton_iff.mp hr, hw]
      have h1' : ConjClasses.mk (FreeGroup.lift (ρ ∘ some) (FreeGroup.mk (surfaceWord g))) =
          ConjClasses.mk 1 := h1
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at h1'
      exact h1'
  · intro h
    refine ⟨?_, fun x => ?_⟩
    · have h1 := h _ (Or.inr rfl)
      rw [hw] at h1
      change ConjClasses.mk _ = ConjClasses.mk 1
      rw [h1]
    · have h2 := h _ (Or.inl ⟨x, rfl⟩)
      exact (hc x).mp h2

/-- Lemma (the presentation): `circleProductVariety g G` is in bijection with the homomorphisms
from `π₁(Σ_g × S¹) = ⟨aᵢ, bᵢ, t | ∏[aᵢ, bᵢ], [t, aᵢ], [t, bᵢ]⟩` to `G`, by evaluation on the
generators, equivariantly for conjugation. -/
theorem circleProductVariety_equiv_presentedGroup (g : ℕ) (G : Type*) [Group G] :
    ∃ e : circleProductVariety g G ≃ (PresentedGroup
        ((Set.range fun x : Fin g × Fin 2 => FreeGroup.of none * FreeGroup.of (some x) *
            (FreeGroup.of none)⁻¹ * (FreeGroup.of (some x))⁻¹) ∪
          {FreeGroup.map some (FreeGroup.mk (surfaceWord g))}) →* G),
      (∀ ρ o, e ρ (PresentedGroup.of o) = ρ.1 o) ∧
      ∀ (k : ConjAct G) ρ,
        e (k • ρ) = (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom.comp (e ρ) := by
  refine ⟨{ toFun := fun ρ => PresentedGroup.toGroup
              ((circleProductVariety_mem_iff_relators g G ρ.1).mp ρ.2)
            invFun := fun φ => ⟨φ ∘ PresentedGroup.of,
              (circleProductVariety_mem_iff_relators g G _).mpr fun r hr => by
                rw [← FreeGroup.lift_unique (f := φ ∘ PresentedGroup.of)
                  (φ.comp (PresentedGroup.mk _)) (fun _ => rfl), MonoidHom.comp_apply,
                  PresentedGroup.one_of_mem hr, map_one]⟩
            left_inv := fun ρ => Subtype.ext (funext fun o => PresentedGroup.toGroup.of _)
            right_inv := fun φ => PresentedGroup.ext fun o => PresentedGroup.toGroup.of _ },
    fun ρ o => PresentedGroup.toGroup.of ((circleProductVariety_mem_iff_relators g G ρ.1).mp ρ.2),
    fun k ρ => PresentedGroup.ext fun o => ?_⟩
  change PresentedGroup.toGroup
      ((circleProductVariety_mem_iff_relators g G (k • ρ).1).mp (k • ρ).2) (PresentedGroup.of o) =
    MulAut.conj (ConjAct.ofConjAct k) (PresentedGroup.toGroup
      ((circleProductVariety_mem_iff_relators g G ρ.1).mp ρ.2) (PresentedGroup.of o))
  rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, MulAut.conj_apply]
  rfl

open scoped commutatorElement in
/-- Catalogue: qt-con-su-2-character-variety. -/
theorem lift_surfaceWord (g : ℕ) (G : Type*) [Group G] (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅ρ (i, 0), ρ (i, 1)⁆).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih => simp [ih, mul_assoc, commutatorElement_def]

/-- Schur's lemma in `SU(2)`: an element commuting with every member of an irreducible tuple is
`1` or `-1`. -/
theorem eq_one_or_eq_negOneSU_of_commute {X : Type*} {ρ : X → SU₂} (hρ : IsIrreducible ρ)
    {t : SU₂} (ht : ∀ x, Commute t (ρ x)) : t = 1 ∨ t = negOneSU := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (t : Matrix (Fin 2) (Fin 2) ℂ))
  have hW : ∀ x, ∀ v ∈ Module.End.eigenspace (Matrix.toLin' (t : Matrix (Fin 2) (Fin 2) ℂ)) μ,
      (ρ x : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈
        Module.End.eigenspace (Matrix.toLin' (t : Matrix (Fin 2) (Fin 2) ℂ)) μ := by
    intro x v hv
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv ⊢
    have hc : (t : Matrix (Fin 2) (Fin 2) ℂ) * (ρ x : Matrix (Fin 2) (Fin 2) ℂ) =
        (ρ x : Matrix (Fin 2) (Fin 2) ℂ) * (t : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg Subtype.val (ht x).eq
    rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hρ.2 _ hW with h | h
  · exact absurd h hμ
  · have ht1 : (t : Matrix (Fin 2) (Fin 2) ℂ) = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' (t : Matrix (Fin 2) (Fin 2) ℂ)) μ := by
        rw [h]; trivial
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [hv, map_smul, Matrix.toLin'_one, LinearMap.smul_apply, LinearMap.id_apply]
    have hdet : μ ^ 2 = 1 := by
      have h1 := (mem_specialUnitaryGroup_iff.mp t.2).2
      rw [ht1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
      exact h1
    have hfac : (μ - 1) * (μ + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp hfac with hμ1 | hμ1
    · left
      exact Subtype.ext (by rw [ht1, sub_eq_zero.mp hμ1, one_smul]; rfl)
    · right
      exact Subtype.ext (by rw [ht1, eq_neg_of_add_eq_zero_left hμ1]; simp [negOneSU])

/-- Property (the source's `ρ(t) = ±1`): an irreducible representation of `π₁(Σ × S¹)` in `SU(2)`
sends the central generator `t` to `1` or to `-1`. -/
theorem circleProductVariety_none_eq (g : ℕ) (ρ : circleProductVariety g SU₂)
    (hρ : IsIrreducible ρ.1) : ρ.1 none = 1 ∨ ρ.1 none = negOneSU := by
  refine eq_one_or_eq_negOneSU_of_commute hρ fun o => ?_
  cases o with
  | none => exact Commute.refl _
  | some x => exact ρ.2.2 x

/-- With `t ↦ ±1`, irreducibility on `π₁(Σ × S¹)` is irreducibility of the surface part. -/
theorem isIrreducible_elim_iff {X : Type*} {ε : SU₂} (hε : ε = 1 ∨ ε = negOneSU) (σ : X → SU₂) :
    IsIrreducible (fun o : Option X => o.elim ε σ) ↔ IsIrreducible σ := by
  refine ⟨fun h => ⟨h.1, fun W hW => h.2 W fun o v hv => ?_⟩,
    fun h => ⟨h.1, fun W hW => h.2 W fun x => hW (some x)⟩⟩
  cases o with
  | some x => exact hW x v hv
  | none =>
    rcases hε with rfl | rfl
    · simpa using hv
    · show (-1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
      exact W.neg_mem hv

/-- A surface tuple extended by a central value of `t` is a representation of `π₁(Σ × S¹)`. -/
theorem elim_mem_circleProductVariety {g : ℕ} {G : Type*} [Group G] {ε : G}
    (hε : ε ∈ Subgroup.center G) {σ : Fin g × Fin 2 → G}
    (hσ : σ ∈ wordVariety (FreeGroup.mk (surfaceWord g)) (ConjClasses.mk 1)) :
    (fun o : Option (Fin g × Fin 2) => o.elim ε σ) ∈ circleProductVariety g G :=
  ⟨hσ, fun x => (Subgroup.mem_center_iff.mp hε (σ x)).symm⟩

/-- The piece of `Hom(π₁(Σ × S¹), G)/G` on which `t ↦ ε`, for a central `ε`, as a map from
`Hom(π₁(Σ), G)/G`: the class of `σ` goes to the class of `(t ↦ ε, σ)`. -/
def extend (g : ℕ) {G : Type*} [Group G] (ε : Subgroup.center G) :
    PrescribedHolonomyModuli g G (ConjClasses.mk 1) → CircleProductModuli g G :=
  Quotient.map' (fun σ => ⟨fun o => o.elim ε.1 σ.1, elim_mem_circleProductVariety ε.2 σ.2⟩) (by
    rintro σ τ ⟨k, rfl⟩
    refine ⟨k, Subtype.ext (funext fun o => ?_)⟩
    cases o with
    | none =>
      simp only [SubMulAction.val_smul, Pi.smul_apply, Option.elim_none, ConjAct.smul_def]
      rw [Subgroup.mem_center_iff.mp ε.2, mul_inv_cancel_right]
    | some x => rfl)

/-- Each piece is a copy of `Hom(π₁(Σ), G)/G`: the map `[σ] ↦ [t ↦ ε, σ]` is injective. -/
theorem extend_injective (g : ℕ) {G : Type*} [Group G] (ε : Subgroup.center G) :
    Function.Injective (extend g ε) := by
  intro a b
  induction a using Quotient.inductionOn' with | _ a
  induction b using Quotient.inductionOn' with | _ b
  intro h
  obtain ⟨k, hk⟩ := Quotient.exact' h
  exact Quotient.sound' ⟨k, Subtype.ext (funext fun x =>
    congrFun (congrArg Subtype.val hk) (some x))⟩

/-- The pieces for different values of `t` are disjoint. -/
theorem disjoint_range_extend (g : ℕ) {G : Type*} [Group G] {ε ε' : Subgroup.center G}
    (h : ε ≠ ε') : Disjoint (Set.range (extend g ε)) (Set.range (extend g ε')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  induction a using Quotient.inductionOn' with | _ a
  induction b using Quotient.inductionOn' with | _ b
  obtain ⟨k, hk⟩ := Quotient.exact' hb
  have h1 := congrFun (congrArg Subtype.val hk) none
  simp only [SubMulAction.val_smul, Pi.smul_apply, Option.elim_none, ConjAct.smul_def] at h1
  rw [Subgroup.mem_center_iff.mp ε.2, mul_inv_cancel_right] at h1
  exact h (Subtype.ext h1)

/-- `-1` as a central element of `SU(2)`. -/
def negOneCenter : Subgroup.center SU₂ :=
  ⟨negOneSU, Subgroup.mem_center_iff.mpr fun k => Subtype.ext (by simp [negOneSU])⟩

/-- Property (the source's decomposition): `X(Σ × S¹)` is the union of the piece `ρ(t) = 1` and
the piece `ρ(t) = -1`, each the image of `X(Σ)` under the injective map `extend`; the two pieces
are disjoint by `disjoint_range_extend`. -/
theorem circleProductCharacterVariety_eq_union (g : ℕ) :
    circleProductCharacterVariety g =
      extend g 1 '' irreducibleLocus g ∪ extend g negOneCenter '' irreducibleLocus g := by
  have key : ∀ (ε : Subgroup.center SU₂), ε.1 = 1 ∨ ε.1 = negOneSU →
      extend g ε '' irreducibleLocus g ⊆ circleProductCharacterVariety g := by
    rintro ε hε _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨⟨fun o => o.elim ε.1 σ.1, elim_mem_circleProductVariety ε.2 σ.2⟩,
      (isIrreducible_elim_iff hε σ.1).mpr hσ, rfl⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset (key 1 (Or.inl rfl)) (key _ (Or.inr rfl)))
  rintro _ ⟨ρ, hρ, rfl⟩
  have hel : ∀ ε : Subgroup.center SU₂, ρ.1 none = ε.1 → ε.1 = 1 ∨ ε.1 = negOneSU →
      (Quotient.mk'' ρ : CircleProductModuli g SU₂) ∈ extend g ε '' irreducibleLocus g := by
    intro ε h1 hε
    have hρe : ρ.1 = fun o => o.elim ε.1 (ρ.1 ∘ some) := by
      funext o
      cases o with
      | none => exact h1
      | some x => rfl
    refine ⟨Quotient.mk'' ⟨ρ.1 ∘ some, ρ.2.1⟩, ⟨⟨ρ.1 ∘ some, ρ.2.1⟩, ?_, rfl⟩, ?_⟩
    · refine (isIrreducible_elim_iff hε (ρ.1 ∘ some)).mp ?_
      rw [← hρe]
      exact hρ
    · exact congrArg Quotient.mk'' (Subtype.ext hρe.symm)
  rcases circleProductVariety_none_eq g ρ hρ with h1 | h1
  · exact Or.inl (hel 1 h1 (Or.inl rfl))
  · exact Or.inr (hel negOneCenter h1 (Or.inr rfl))

/-- The two pieces are different: `1 ≠ -1` in the centre of `SU(2)`. -/
theorem one_ne_negOneCenter : (1 : Subgroup.center SU₂) ≠ negOneCenter := fun h => by
  have h1 := congrArg (fun m : Subgroup.center SU₂ => (m.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp [negOneCenter, negOneSU] at h1
  norm_num at h1

/-- On the sphere a representation of `π₁(S² × S¹) = ℤ` is the value of `t`. -/
def circleProductVarietyZeroEquiv (G : Type*) [Group G] : circleProductVariety 0 G ≃ G where
  toFun ρ := ρ.1 none
  invFun t := ⟨fun _ => t, rfl, fun x => x.1.elim0⟩
  left_inv ρ := Subtype.ext (funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.1.elim0)
  right_inv _ := rfl

/-- Value (the sphere): `Hom(π₁(S² × S¹), G)/G = Hom(ℤ, G)/G` is the set of conjugacy classes of
`G`, the class of `ρ` going to the class of `ρ(t)`. -/
theorem circleProductModuli_zero_equiv_conjClasses (G : Type*) [Group G] :
    ∃ e : CircleProductModuli 0 G ≃ ConjClasses G,
      ∀ ρ : circleProductVariety 0 G, e (Quotient.mk'' ρ) = ConjClasses.mk (ρ.1 none) := by
  refine ⟨Quotient.congr (circleProductVarietyZeroEquiv G) fun ρ ρ' => ?_, fun ρ => rfl⟩
  constructor
  · rintro ⟨k, hk⟩
    refine isConj_iff.mpr ⟨(ConjAct.ofConjAct k)⁻¹, ?_⟩
    rw [← hk]
    simp [circleProductVarietyZeroEquiv, ConjAct.smul_def, mul_assoc]
  · intro h
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    refine ⟨ConjAct.toConjAct c⁻¹, (circleProductVarietyZeroEquiv G).injective ?_⟩
    change c * ρ.1 none * c⁻¹ = ρ'.1 none at hc
    simp [circleProductVarietyZeroEquiv, ConjAct.smul_def, ← hc, mul_assoc]

/-- Value: for the symmetric group `S₃` there are three classes on the sphere, one for each
conjugacy class, although there are six representations. -/
theorem card_circleProductModuli_zero_perm :
    Nat.card (CircleProductModuli 0 (Equiv.Perm (Fin 3))) = 3 := by
  obtain ⟨e, -⟩ := circleProductModuli_zero_equiv_conjClasses (Equiv.Perm (Fin 3))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

end FlatConnection.Sanity

namespace CategoryTheory.Groupoid.Sanity

/-- The line `ℂ` over `SingleObj ℂˣ`, `u` acting by multiplication by `u`. -/
def scalarLine : SingleObj ℂˣ ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ
  map u := ModuleCat.ofHom (((show ℂˣ from u) : ℂ) • LinearMap.id)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show ((1 : ℂˣ) : ℂ) • z = z from one_smul ℂ z)
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show (((show ℂˣ from v) * (show ℂˣ from u) : ℂˣ) : ℂ) • z =
      ((show ℂˣ from v) : ℂ) • ((show ℂˣ from u) : ℂ) • z by rw [Units.val_mul, mul_smul])

/-- `Aut Q = ℂˣ` acts nontrivially on `L_Q`, so the descended fibre is `0`. -/
theorem invariantSections_scalarLine (c : _root_.Quotient (isIsomorphicSetoid (SingleObj ℂˣ))) :
    invariantSections scalarLine c = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  funext x
  have h2 : (2 : ℂ) * (show ℂ from s x) = (show ℂ from s x) :=
    hs x x (Units.mk0 2 two_ne_zero)
  have h3 : (show ℂ from s x) = 0 := by linear_combination h2
  exact h3

/-- `Aut Q` acts trivially on `L_Q`, so every section over `[Q]` descends. -/
theorem invariantSections_const (c : _root_.Quotient (isIsomorphicSetoid (SingleObj ℂˣ))) :
    invariantSections ((Functor.const (SingleObj ℂˣ)).obj (ModuleCat.of ℂ ℂ)) c = ⊤ := by
  rw [eq_top_iff]
  intro s _ x y f
  obtain rfl : x = y := Subsingleton.elim _ _
  rfl

/-- Agreement: `invariantSections L c` is Mathlib's `ModuleCat.sectionsSubmodule` of `L`
restricted (along `inducedFunctor Subtype.val`) to the isomorphism class `c`. -/
theorem invariantSections_iff_mem_sectionsSubmodule {C : Type*} [Groupoid C]
    (L : C ⥤ ModuleCat.{0} ℂ) (c : _root_.Quotient (isIsomorphicSetoid C))
    (s : Π x : {x : C // _root_.Quotient.mk _ x = c}, L.obj x.1) :
    s ∈ invariantSections L c ↔
      (show Π j : InducedCategory C (fun x : {x : C // _root_.Quotient.mk _ x = c} => x.1),
        ((inducedFunctor (fun x : {x : C // _root_.Quotient.mk _ x = c} => x.1) ⋙ L).obj j)
        from s) ∈ ModuleCat.sectionsSubmodule
          (inducedFunctor (fun x : {x : C // _root_.Quotient.mk _ x = c} => x.1) ⋙ L) :=
  ⟨fun h x y f => h x y f.hom, fun h x y f => h (j := x) (j' := y) (InducedCategory.homMk f)⟩

/-- Characterisation (well-definedness): the descended metric is `⟨s_Q, t_Q⟩_Q` at EVERY
representative `Q` of the class, not only at `Quotient.out`. -/
theorem descendedInner_apply {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (h : HermitianMetric L) (c : _root_.Quotient (isIsomorphicSetoid C))
    (s t : invariantSections L c) (x : {x : C // _root_.Quotient.mk _ x = c}) :
    h.descendedInner c s t = h.inner x.1 (s.1 x) (t.1 x) := by
  obtain ⟨e⟩ : Nonempty (c.out ≅ x.1) := Quotient.exact (c.out_eq.trans x.2.symm)
  have hs := s.2 ⟨c.out, c.out_eq⟩ x e.hom
  have ht := t.2 ⟨c.out, c.out_eq⟩ x e.hom
  rw [← hs, ← ht, h.inner_map]
  rfl

/-- The standard metric `⟨u, v⟩ = conj u · v` on the constant line `ℂ` over `SingleObj ℂˣ`. -/
def constMetric :
    HermitianMetric ((Functor.const (SingleObj ℂˣ)).obj (ModuleCat.of ℂ ℂ)) where
  inner _ := (innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ)
  conj_inner_symm _ u v := inner_conj_symm (𝕜 := ℂ) (show ℂ from u) (show ℂ from v)
  re_inner_nonneg _ u := inner_self_nonneg (𝕜 := ℂ) (x := show ℂ from u)
  definite _ u hu := (inner_self_eq_zero (𝕜 := ℂ) (x := show ℂ from u)).mp hu
  inner_map _ _ _ := rfl

/-- For the standard metric on the constant line, the descended metric on
`L̄_{[Q]} ≅ ℂ` is `⟨s, t⟩ = conj s_Q · t_Q`. -/
theorem descendedInner_const (c : _root_.Quotient (isIsomorphicSetoid (SingleObj ℂˣ)))
    (s t : invariantSections ((Functor.const (SingleObj ℂˣ)).obj (ModuleCat.of ℂ ℂ)) c)
    (x : {x : SingleObj ℂˣ // _root_.Quotient.mk _ x = c}) :
    constMetric.descendedInner c s t =
      starRingEnd ℂ (show ℂ from s.1 x) * (show ℂ from t.1 x) := by
  rw [descendedInner_apply _ _ _ _ x]
  exact RCLike.inner_apply' (show ℂ from s.1 x) (show ℂ from t.1 x)

/-- Agreement (direction 1): each fibre of a `HermitianMetric` is Mathlib's
`InnerProductSpace.Core ℂ (L.obj x)`, with inner product `h.inner x`. -/
@[instance_reducible]
def hermitianMetricCore {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (h : HermitianMetric L) (x : C) : InnerProductSpace.Core ℂ (L.obj x) where
  inner u v := h.inner x u v
  conj_inner_symm := h.conj_inner_symm x
  re_inner_nonneg := h.re_inner_nonneg x
  add_left u v w := by simp only [map_add, LinearMap.add_apply]
  smul_left u v r := by simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite := h.definite x

/-- Agreement (direction 2): fibrewise Mathlib `InnerProductSpace.Core`s for which every `L(f)`
is an isometry give a `HermitianMetric L`. -/
def hermitianMetricOfCore {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (c : ∀ x, InnerProductSpace.Core ℂ (L.obj x))
    (hc : ∀ {x y : C} (f : x ⟶ y) (u v : L.obj x),
      (c y).inner ((L.map f).hom u) ((L.map f).hom v) = (c x).inner u v) :
    HermitianMetric L where
  inner x := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (c x).inner
    (fun u u' v => (c x).add_left u u' v) (fun r u v => (c x).smul_left u v r)
    (fun u v v' => by
      rw [← (c x).conj_inner_symm, (c x).add_left, map_add, (c x).conj_inner_symm,
        (c x).conj_inner_symm])
    (fun r u v => by
      rw [← (c x).conj_inner_symm, (c x).smul_left, map_mul, (c x).conj_inner_symm,
        Complex.conj_conj, smul_eq_mul, RingHom.id_apply])
  conj_inner_symm x u v := (c x).conj_inner_symm u v
  re_inner_nonneg x u := (c x).re_inner_nonneg u
  definite x u := (c x).definite u
  inner_map f u v := hc f u v

/-- Agreement: the fibre `InnerProductSpace.Core` of a `HermitianMetric` has inner product
`h.inner x`. -/
theorem hermitianMetricCore_inner {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (h : HermitianMetric L) (x : C) (u v : L.obj x) :
    (hermitianMetricCore h x).inner u v = h.inner x u v :=
  rfl

/-- Agreement: the `HermitianMetric` built from fibrewise `InnerProductSpace.Core`s has, on each
fibre, the inner product of the given core. -/
theorem hermitianMetricOfCore_inner {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (c : ∀ x, InnerProductSpace.Core ℂ (L.obj x))
    (hc : ∀ {x y : C} (f : x ⟶ y) (u v : L.obj x),
      (c y).inner ((L.map f).hom u) ((L.map f).hom v) = (c x).inner u v)
    (x : C) (u v : L.obj x) :
    (hermitianMetricOfCore c hc).inner x u v = (c x).inner u v :=
  rfl

end CategoryTheory.Groupoid.Sanity

namespace LinearMap.Sanity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
  (H : Submodule ℂ V) [Module.Finite ℂ H]

local notation "bH" => Module.finBasis ℂ H

/-- The Gram matrix of `Module.finBasis ℂ H`. -/
abbrev gram : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
  Matrix.of fun i j => B (Module.finBasis ℂ H i) (Module.finBasis ℂ H j)

theorem gram_mul_inv (hB : ∀ t ∈ H, B t t = 0 → t = 0) : gram B H * (gram B H)⁻¹ = 1 := by
  refine Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr fun hdet => ?_)
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hBt : ∀ i, B (bH i) (∑ j, c j • (bH j : V)) = 0 := fun i => by
    have := congrFun hc i
    simp only [gram, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have key : B (∑ j, c j • (bH j : V)) (∑ j, c j • (bH j : V)) = 0 := by
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hBt, smul_zero]
  have hmem : ∑ j, c j • (bH j : V) ∈ H := H.sum_mem fun j _ => H.smul_mem _ (bH j).2
  have h0 := hB _ hmem key
  have hsum : ∑ j, c j • bH j = 0 := Subtype.ext (by simpa [Submodule.coe_sum] using h0)
  exact hc0 (funext (Fintype.linearIndependent_iff.mp (bH).linearIndependent c hsum))

/-- Characterisation: if `B` is anisotropic on `H`, `B(u, π s) = B(u, s)` for `u ∈ H`. -/
theorem gramProjection_inner (hB : ∀ t ∈ H, B t t = 0 → t = 0) (s : V) (u : H) :
    B u (B.gramProjection H s) = B u s := by
  have hk : ∀ k, B (bH k) (B.gramProjection H s) = B (bH k) s := fun k => by
    calc B (bH k) (B.gramProjection H s)
        = ∑ i, ∑ j, (gram B H)⁻¹ j i * B (bH i) s * gram B H k j := by
          simp only [gramProjection, LinearMap.sum_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Submodule.coe_sum,
            Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, gram, Matrix.of_apply]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, (gram B H * (gram B H)⁻¹) k i * B (bH i) s := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [gram, Matrix.of_apply]
          ring
      _ = B (bH k) s := by simp [gram_mul_inv B H hB, Matrix.one_apply]
  rw [← (bH).sum_repr u]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, LinearMap.map_smulₛₗ,
    LinearMap.sum_apply, LinearMap.smul_apply, hk]

/-- Characterisation: if `B` is anisotropic on `H`, the projection fixes `H` pointwise. -/
theorem gramProjection_apply_of_mem (hB : ∀ t ∈ H, B t t = 0 → t = 0) (t : H) :
    B.gramProjection H t = t := by
  apply Subtype.ext
  have hd : ((B.gramProjection H t : V) - t) ∈ H := H.sub_mem (B.gramProjection H t).2 t.2
  have hu : ∀ u : H, B u ((B.gramProjection H t : V) - t) = 0 := fun u => by
    rw [map_sub, gramProjection_inner B H hB t u, sub_self]
  exact sub_eq_zero.mp (hB _ hd (hu ⟨_, hd⟩))

/-- Degenerate: if the Gram matrix of `B` on `H` is singular (e.g. `B = 0`), Mathlib's inverse
is `0` and the Gram projection is `0`. -/
theorem gramProjection_of_det_eq_zero (hdet : (gram B H).det = 0) : B.gramProjection H = 0 := by
  have hinv : (gram B H)⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; exact not_isUnit_zero)
  simp only [gram] at hinv
  simp only [gramProjection, hinv, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]

/-- Agreement: for the inner product of a complex inner product space, the Gram projection onto
a finite-dimensional subspace is Mathlib's `Submodule.orthogonalProjectionOnto`. -/
theorem gramProjection_innerₛₗ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : Submodule ℂ F) [FiniteDimensional ℂ K] (s : F) :
    (innerₛₗ ℂ : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ).gramProjection K s = K.orthogonalProjectionOnto s := by
  have hB : ∀ t ∈ K, innerₛₗ ℂ t t = 0 → t = 0 := fun t _ ht => inner_self_eq_zero.mp ht
  apply Subtype.ext
  rw [← Submodule.starProjection_apply]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) (Subtype.mem _)
    fun w hw => ?_).symm
  have h : ⟪w, ((innerₛₗ ℂ).gramProjection K s : F)⟫_ℂ = ⟪w, s⟫_ℂ :=
    gramProjection_inner _ K hB s ⟨w, hw⟩
  rw [inner_sub_left, ← inner_conj_symm s w, ← inner_conj_symm _ w, h, sub_self]

/-- Dictionary (slots): for the printed form `A(u, v) = B(v, u)`, linear in the first slot, with
Gram matrix `(h_A)_{ij} = A(sᵢ, sⱼ)`, the projection is (8) as printed,
`π(s) = Σ_{i,j} A(s, sᵢ) (h_A⁻¹)_{ij} sⱼ`. -/
theorem gramProjection_eq_printed (s : V) :
    B.gramProjection H s = ∑ i, ∑ j, (B (Module.finBasis ℂ H i) s *
      (Matrix.of fun i j => B (Module.finBasis ℂ H j) (Module.finBasis ℂ H i))⁻¹ i j) •
        Module.finBasis ℂ H j := by
  have key : ∀ i j,
      (Matrix.of fun i j => B (Module.finBasis ℂ H j) (Module.finBasis ℂ H i))⁻¹ i j =
        (gram B H)⁻¹ j i := fun i j =>
    (congrFun (congrFun (Matrix.transpose_nonsing_inv (gram B H)) i) j).symm
  simp only [gramProjection, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, smul_smul, key]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

end LinearMap.Sanity

namespace Manifold.Sanity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)] [∀ x, NormedAddCommGroup (L x)]
  [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L] [VectorBundle ℝ ℂ L] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ ℂ L I]
  {Ω Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [CompactSpace M]
  (K : KahlerStructure I Ω) (P : PrequantumConnection I L Ω')
  [IsFiniteMeasureOnCompacts (liouvilleVolume Ω)]

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] in
/-- Agreement: the carrier of `smoothSections P` is that of Mathlib's `ContMDiffSection`
(`Cₛ^∞⟮I; ℂ, L⟯`), which is only an `ℝ`-module here (`VectorBundle ℝ ℂ L`). -/
theorem mem_smoothSections_iff_contMDiffSection (s : Π x, L x) :
    s ∈ smoothSections P ↔ ∃ σ : Cₛ^∞⟮I; ℂ, L⟯, ⇑σ = s :=
  ⟨fun h => ⟨⟨s, h⟩, rfl⟩, fun ⟨σ, hσ⟩ => hσ ▸ σ.contMDiff⟩

omit [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace M] in
/-- Test (hypothesis-form on the input `s ≠ 0`): multiplication by the constant function `2`
sends a nonzero smooth section `s` to `2 • s`, which is neither `s` (the identity-map fallback)
nor `0` (the zero-map fallback).
Catalogue: qt-def-berezin-toeplitz-operator. -/
theorem mulSec_two (s : smoothSections P) (hs : s ≠ 0) :
    mulSection P (fun _ => (2 : ℂ)) contMDiff_const s = (2 : ℂ) • s ∧
      mulSection P (fun _ => (2 : ℂ)) contMDiff_const s ≠ s ∧
      mulSection P (fun _ => (2 : ℂ)) contMDiff_const s ≠ 0 := by
  have h : mulSection P (fun _ => (2 : ℂ)) contMDiff_const s = (2 : ℂ) • s := rfl
  have hinv : s = (2 : ℂ)⁻¹ • (2 : ℂ) • s := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨h, fun h2 => hs ?_, fun h2 => hs ?_⟩
  · rw [h, two_smul] at h2
    simpa using h2
  · rw [h] at h2
    rw [hinv, h2, smul_zero]

/-- Characterisation: the `L²` form is conjugate-symmetric, `⟨t, s⟩ = conj ⟨s, t⟩`. -/
theorem l2InnerForm_conj (s t : smoothSections P) :
    l2InnerForm Ω P t s = conj (l2InnerForm Ω P s t) := by
  simp only [l2InnerForm, LinearMap.mk₂'ₛₗ_apply, l2Inner]
  rw [← integral_conj]
  simp_rw [inner_conj_symm]

/-- Normalisation: a section of pointwise norm `1` has `⟨s, s⟩ = Vol(N, ω^m/m!)`. -/
theorem l2InnerForm_self_of_norm_eq_one (s : smoothSections P) (hs : ∀ x, ‖s.1 x‖ = 1) :
    l2InnerForm Ω P s s = ((liouvilleVolume Ω).real Set.univ : ℂ) := by
  simp only [l2InnerForm, LinearMap.mk₂'ₛₗ_apply, l2Inner, inner_self_eq_norm_sq_to_K, hs]
  simp

variable [Module.Finite ℂ ((holomorphicSections K P).comap (smoothSections P).subtype)]

/-- Characterisation: if the `L²` form is definite on `H⁰`, `π` fixes `H⁰` pointwise. -/
theorem bergmanProjection_apply_of_mem
    (hB : ∀ t ∈ (holomorphicSections K P).comap (smoothSections P).subtype,
      l2InnerForm Ω P t t = 0 → t = 0)
    (t : (holomorphicSections K P).comap (smoothSections P).subtype) :
    bergmanProjection K P t = t :=
  LinearMap.Sanity.gramProjection_apply_of_mem _ _ hB t

/-- Characterisation: for a constant `c`, `T_c = c · id` (`H⁰` with definite `L²` form). -/
theorem toeplitzOperator_const
    (hB : ∀ t ∈ (holomorphicSections K P).comap (smoothSections P).subtype,
      l2InnerForm Ω P t t = 0 → t = 0) (c : ℂ) :
    toeplitzOperator K P (fun _ => c) contMDiff_const = c • LinearMap.id := by
  refine LinearMap.ext fun t => ?_
  simp only [toeplitzOperator, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [show mulSection P (fun _ => c) contMDiff_const (t : smoothSections P) =
    c • (t : smoothSections P) from rfl, map_smul, bergmanProjection_apply_of_mem K P hB]

/-- Characterisation: `f ↦ T_f` is additive, `T_{f+g} = T_f + T_g`. -/
theorem toeplitzOperator_add (f f' : M → ℂ) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hf' : ContMDiff I 𝓘(ℝ, ℂ) ∞ f') :
    toeplitzOperator K P (f + f') (hf.add hf') =
      toeplitzOperator K P f hf + toeplitzOperator K P f' hf' := by
  refine LinearMap.ext fun t => ?_
  simp only [toeplitzOperator, LinearMap.comp_apply, LinearMap.add_apply]
  rw [← map_add]
  congr 1
  exact Subtype.ext (funext fun x => add_smul _ _ _)

end Manifold.Sanity

namespace CategoryTheory.Groupoid.Sanity

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

/-- The phase `z/‖z‖ ∈ U(1)` of a unit `z ∈ ℂˣ`. -/
def phase (u : ℂˣ) : ℂ := (u : ℂ) / ((‖(u : ℂ)‖ : ℝ) : ℂ)

theorem norm_phase (u : ℂˣ) : ‖phase u‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr u.ne_zero)]

theorem phase_one : phase 1 = 1 := by simp [phase]

theorem phase_mul (u v : ℂˣ) : phase (u * v) = phase u * phase v := by
  simp only [phase, Units.val_mul, norm_mul, Complex.ofReal_mul]
  rw [div_mul_div_comm]

theorem phase_neg_one : phase (-1) = -1 := by simp [phase]

theorem conj_phase_mul_phase (u : ℂˣ) : starRingEnd ℂ (phase u) * phase u = 1 := by
  rw [Complex.conj_mul', norm_phase, Complex.ofReal_one, one_pow]

/-- The plane `ℂ²` over `SingleObj ℂˣ`, `z` acting by the unitary scalar `z/|z|`: a rank-2 object
of Freed–Quinn's `L` (metrized spaces and unitary maps) functorially over a connected groupoid. -/
def unitaryTwo : SingleObj ℂˣ ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ²
  map u := ModuleCat.ofHom (phase (show ℂˣ from u) • LinearMap.id)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show phase 1 • z = z by rw [phase_one, one_smul])
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show phase ((show ℂˣ from v) * (show ℂˣ from u)) • z =
      phase (show ℂˣ from v) • phase (show ℂˣ from u) • z by rw [phase_mul, mul_smul])

/-- The standard metric `⟨u, v⟩ = Σ conj uᵢ · vᵢ` on the plane `ℂ²` over `SingleObj ℂˣ`; every
`L(z) = (z/|z|) • id` is an isometry since `|z/|z|| = 1`.
See freed-quinn-finite-gauge-group, (1.18)–(1.19). -/
def unitaryTwoMetric : HermitianMetric unitaryTwo where
  inner _ := (innerₛₗ ℂ : ℂ² →ₗ⋆[ℂ] ℂ² →ₗ[ℂ] ℂ)
  conj_inner_symm _ u v := inner_conj_symm (𝕜 := ℂ) (show ℂ² from u) (show ℂ² from v)
  re_inner_nonneg _ u := inner_self_nonneg (𝕜 := ℂ) (x := show ℂ² from u)
  definite _ u hu := (inner_self_eq_zero (𝕜 := ℂ) (x := show ℂ² from u)).mp hu
  inner_map u hu hv := by
    show ⟪phase (show ℂˣ from u) • (show ℂ² from hu), phase (show ℂˣ from u) • (show ℂ² from hv)⟫_ℂ
      = ⟪(show ℂ² from hu), (show ℂ² from hv)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, conj_phase_mul_phase, one_mul]

/-- The first basis vector `e₀ = (1, 0)` of `ℂ²`. -/
def e₀ : ℂ² := PiLp.single 2 0 1

/-- `⟨e₀, e₀⟩ = 1`. -/
theorem e₀_inner_self : ⟪e₀, e₀⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, e₀, PiLp.norm_single, norm_one]
  simp

/-- The metric is positive on `e₀` in every fibre: `⟨e₀, e₀⟩_Q = 1`. -/
theorem unitaryTwoMetric_inner_e₀ (x : SingleObj ℂˣ) : unitaryTwoMetric.inner x e₀ e₀ = 1 :=
  e₀_inner_self

/-- The action is non-trivial — `L(−1) = −id ≠ 𝟙` (unlike on the constant line, where
every automorphism acts trivially and the descended fibre is all of `ℂ`). -/
theorem unitaryTwo_map_neg_one_ne_id :
    unitaryTwo.map (X := SingleObj.star ℂˣ) (Y := SingleObj.star ℂˣ) (-1 : ℂˣ) ≠ 𝟙 _ := by
  intro h
  have h2 : phase (-1) • e₀ = e₀ := congrArg (fun φ => φ.hom e₀) h
  rw [phase_neg_one, neg_one_smul] at h2
  have h3 : ⟪e₀, -e₀⟫_ℂ = ⟪e₀, e₀⟫_ℂ := by rw [h2]
  rw [inner_neg_right, e₀_inner_self] at h3
  norm_num at h3

/-- The fibre has rank 2. -/
theorem finrank_unitaryTwo_obj (x : SingleObj ℂˣ) : Module.finrank ℂ (unitaryTwo.obj x) = 2 := by
  show Module.finrank ℂ ℂ² = 2
  exact finrank_euclideanSpace_fin

/-- The line `ℂ` over `SingleObj ℂˣ`, `z` acting by the unitary scalar `z/|z|`. -/
def unitaryLine : SingleObj ℂˣ ⥤ ModuleCat.{0} ℂ where
  obj _ := ModuleCat.of ℂ ℂ
  map u := ModuleCat.ofHom (phase (show ℂˣ from u) • LinearMap.id)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show phase 1 • z = z by rw [phase_one, one_smul])
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun z =>
    show phase ((show ℂˣ from v) * (show ℂˣ from u)) • z =
      phase (show ℂˣ from v) • phase (show ℂˣ from u) • z by rw [phase_mul, mul_smul])

/-- The standard metric `⟨u, v⟩ = conj u · v` on `unitaryLine`: a metrized line bundle, every
`L(z) = (z/|z|) • id` an isometry. -/
def unitaryLineMetric : HermitianLineMetric unitaryLine where
  inner _ := (innerₛₗ ℂ : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ)
  conj_inner_symm _ u v := inner_conj_symm (𝕜 := ℂ) (show ℂ from u) (show ℂ from v)
  re_inner_nonneg _ u := inner_self_nonneg (𝕜 := ℂ) (x := show ℂ from u)
  definite _ u hu := (inner_self_eq_zero (𝕜 := ℂ) (x := show ℂ from u)).mp hu
  inner_map u hu hv := by
    show ⟪phase (show ℂˣ from u) • (show ℂ from hu), phase (show ℂˣ from u) • (show ℂ from hv)⟫_ℂ
      = ⟪(show ℂ from hu), (show ℂ from hv)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, conj_phase_mul_phase, one_mul]
  finrank_eq_one _ := Module.finrank_self ℂ

/-- The action on `unitaryLine` is non-trivial, `L(−1) = −id ≠ 𝟙`. -/
theorem unitaryLine_map_neg_one_ne_id :
    unitaryLine.map (X := SingleObj.star ℂˣ) (Y := SingleObj.star ℂˣ) (-1 : ℂˣ) ≠ 𝟙 _ := by
  intro h
  have h2 : phase (-1) • (1 : ℂ) = 1 := congrArg (fun φ => φ.hom (1 : ℂ)) h
  rw [phase_neg_one] at h2
  norm_num at h2

/-- Test (the rank clause): the plane `ℂ²`, constant over `SingleObj ℂˣ`, is no metrized line
bundle, since its fibre has rank `2`; its standard metric meets every other clause. -/
theorem hermitianLineMetric_const_plane_isEmpty :
    IsEmpty (CategoryTheory.Groupoid.HermitianLineMetric
      ((CategoryTheory.Functor.const (CategoryTheory.SingleObj ℂˣ)).obj
        (ModuleCat.of ℂ (EuclideanSpace ℂ (Fin 2))))) :=
  ⟨fun h => by
    have h1 := h.finrank_eq_one (SingleObj.star ℂˣ)
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    exact absurd (h1.symm.trans h2) (by norm_num)⟩

end CategoryTheory.Groupoid.Sanity

/-! ### The irreducible locus: conjugation invariance, openness, genus one, reducible classes -/

namespace FlatConnection.Sanity

/-- A matrix of `SU(2)` has the form `[[a, b], [-conj b, conj a]]`. -/
theorem specialUnitary_two_entries (c : specialUnitaryGroup (Fin 2) ℂ) :
    (c : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = conj ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
      (c : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -conj ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  have hu := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp c.2).1
  have hd := (mem_specialUnitaryGroup_iff.mp c.2).2
  have hadj : star (c : Matrix (Fin 2) (Fin 2) ℂ) = adjugate (c : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc star (c : Matrix (Fin 2) (Fin 2) ℂ)
        = star (c : Matrix (Fin 2) (Fin 2) ℂ) * ((c : Matrix (Fin 2) (Fin 2) ℂ) *
            adjugate (c : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = adjugate (c : Matrix (Fin 2) (Fin 2) ℂ) := by rw [← mul_assoc, hu, one_mul]
  have h00 := congrFun (congrFun hadj 0) 0
  have h01 := congrFun (congrFun hadj 1) 0
  simp only [Matrix.adjugate_fin_two, Matrix.star_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
  exact ⟨h00.symm, neg_eq_iff_eq_neg.mp h01.symm⟩

/-- A matrix of `SU(2)` that fixes a nonzero vector is the identity. -/
theorem eq_one_of_mulVec_eq (c : specialUnitaryGroup (Fin 2) ℂ) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (h : (c : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = v) : c = 1 := by
  obtain ⟨h11, h10⟩ := specialUnitary_two_entries c
  have hdet : ((c : Matrix (Fin 2) (Fin 2) ℂ) - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v, hv, by rw [Matrix.sub_mulVec, h, Matrix.one_mulVec, sub_self]⟩
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, sub_zero, h11, h10] at hdet
  have key : Complex.normSq ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) +
      Complex.normSq ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 := by
    have hc : ((Complex.normSq ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) +
        Complex.normSq ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 1) : ℝ) : ℂ) = 0 := by
      push_cast [Complex.normSq_eq_conj_mul_self]
      simp only [map_sub, map_one]
      linear_combination hdet
    exact_mod_cast hc
  have hn0 := Complex.normSq_nonneg ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1)
  have hn1 := Complex.normSq_nonneg ((c : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  have h0 : (c : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 :=
    sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm (by linarith) hn0))
  have h1 : (c : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
    Complex.normSq_eq_zero.mp (le_antisymm (by linarith) hn1)
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h11, h10]

/-- Characterisation in `SU(2)`: a tuple is irreducible exactly when two of its members do not
commute (a reducible unitary tuple on `ℂ²` is simultaneously diagonal). -/
theorem isIrreducible_iff_exists_not_commute {X : Type*}
    (ρ : X → specialUnitaryGroup (Fin 2) ℂ) :
    IsIrreducible ρ ↔ ∃ x y, ¬ Commute (ρ x) (ρ y) := by
  constructor
  · intro hρ
    by_contra hc
    push Not at hc
    have hs : ∀ x, ρ x = 1 ∨ ρ x = negOneSU := fun x =>
      eq_one_or_eq_negOneSU_of_commute hρ fun y => hc x y
    have hv : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
    refine span_not_bot_or_top hv (hρ.2 _ fun x w hw => ?_)
    rcases hs x with h | h
    · rw [h]
      simpa using hw
    · rw [h]
      show (-1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ∈ _
      rw [Matrix.neg_mulVec, Matrix.one_mulVec]
      exact Submodule.neg_mem _ hw
  · rintro ⟨x, y, hxy⟩
    refine ⟨two_pos, fun W hW => ?_⟩
    by_contra hne
    push Not at hne
    apply hxy
    have h1 : Module.finrank ℂ W = 1 := by
      have hlt : Module.finrank ℂ W < 2 := by
        have := Submodule.finrank_lt hne.2
        rwa [Module.finrank_fin_fun] at this
      have hpos : 0 < Module.finrank ℂ W := by
        obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hne.1
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, hvW⟩, fun h => hv0 (congrArg Subtype.val h)⟩
      omega
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
    have hv0' : (v : Fin 2 → ℂ) ≠ 0 := fun h => hv0 (Subtype.ext h)
    have heig : ∀ z, ∃ c : ℂ,
        (ρ z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (v : Fin 2 → ℂ) = c • (v : Fin 2 → ℂ) := fun z => by
      obtain ⟨c, hc⟩ := hv ⟨_, hW z v v.2⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    obtain ⟨a, ha⟩ := heig x
    obtain ⟨b, hb⟩ := heig y
    have hcomm : ((ρ x * ρ y : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (v : Fin 2 → ℂ) =
        ((ρ y * ρ x : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          (v : Fin 2 → ℂ) := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hb, ha, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, hb, smul_smul, smul_smul, mul_comm]
    have hfix : (((ρ y * ρ x)⁻¹ * (ρ x * ρ y) : specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (v : Fin 2 → ℂ) = v := by
      rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hcomm, Matrix.mulVec_mulVec,
        ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mulVec]
    exact (inv_mul_eq_one.mp (eq_one_of_mulVec_eq _ hv0' hfix)).symm

/-- Irreducibility is unchanged by conjugation. -/
theorem isIrreducible_smul_iff {X : Type*} (k : ConjAct (specialUnitaryGroup (Fin 2) ℂ))
    (ρ : X → specialUnitaryGroup (Fin 2) ℂ) : IsIrreducible (k • ρ) ↔ IsIrreducible ρ := by
  simp only [isIrreducible_iff_exists_not_commute, Pi.smul_apply, ConjAct.smul_def,
    Commute.conj_iff]

/-- Conjugation invariance: a class lies in `M_s` exactly when its representative is
irreducible, whichever representative is taken. -/
theorem mk_mem_irreducibleLocus_iff (g : ℕ)
    (ρ : wordVariety (FreeGroup.mk (surfaceWord g))
      (ConjClasses.mk (1 : specialUnitaryGroup (Fin 2) ℂ))) :
    (Quotient.mk'' ρ :
        PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) ∈
      irreducibleLocus g ↔ IsIrreducible ρ.1 := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨k, hk⟩ := Quotient.exact' h
    have hσ' : IsIrreducible σ.1 := hσ
    rw [← hk, SubMulAction.val_smul] at hσ'
    exact (isIrreducible_smul_iff k ρ.1).mp hσ'
  · exact fun h => ⟨ρ, h, rfl⟩

/-- Openness: `M_s` is open in `M = Hom(π, SU(2))/SU(2)`, the quotient of the tuples in
`SU(2)^{2g}` (product topology) that satisfy the surface relation: its preimage is the set of
tuples with two members that do not commute. -/
theorem isOpen_irreducibleLocus (g : ℕ) : IsOpen (irreducibleLocus g) := by
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have h : (Quotient.mk'' :
        _ → PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) ⁻¹'
        irreducibleLocus g =
      ⋃ (x : Fin g × Fin 2) (y : Fin g × Fin 2), {ρ | ρ.1 x * ρ.1 y ≠ ρ.1 y * ρ.1 x} := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact (mk_mem_irreducibleLocus_iff g ρ).trans (isIrreducible_iff_exists_not_commute ρ.1)
  show IsOpen ((Quotient.mk'' :
    _ → PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) ⁻¹'
    irreducibleLocus g)
  rw [h]
  refine isOpen_iUnion fun x => isOpen_iUnion fun y => isOpen_ne_fun ?_ ?_
  · exact ((continuous_apply x).comp continuous_subtype_val).mul
      ((continuous_apply y).comp continuous_subtype_val)
  · exact ((continuous_apply y).comp continuous_subtype_val).mul
      ((continuous_apply x).comp continuous_subtype_val)

/-- A class with a representative whose members commute pairwise is not in `M_s`. -/
theorem mk_notMem_irreducibleLocus_of_commute (g : ℕ)
    (ρ : wordVariety (FreeGroup.mk (surfaceWord g))
      (ConjClasses.mk (1 : specialUnitaryGroup (Fin 2) ℂ)))
    (h : ∀ x y, Commute (ρ.1 x) (ρ.1 y)) :
    (Quotient.mk'' ρ :
        PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) ∉
      irreducibleLocus g := by
  rw [mk_mem_irreducibleLocus_iff, isIrreducible_iff_exists_not_commute]
  rintro ⟨x, y, hxy⟩
  exact hxy (h x y)

/-- Degenerate: on the torus (`g = 1`) the two generators commute, so every representation is
reducible and `M_s = ∅`. -/
theorem irreducibleLocus_one : irreducibleLocus 1 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨x, y, hxy⟩ := (isIrreducible_iff_exists_not_commute ρ.1).mp hρ
  have h1 : FreeGroup.lift ρ.1 (FreeGroup.mk (surfaceWord 1)) = 1 :=
    isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp ρ.2)
  rw [lift_surfaceWord] at h1
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
    List.prod_cons, List.prod_nil, mul_one] at h1
  have hc : Commute (ρ.1 (0, 0)) (ρ.1 (0, 1)) := commutatorElement_eq_one_iff_commute.mp h1
  apply hxy
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  fin_cases i
  fin_cases j
  fin_cases a <;> fin_cases b
  · exact Commute.refl _
  · exact hc
  · exact hc.symm
  · exact Commute.refl _

/-- A tuple whose members commute pairwise satisfies the surface relation. -/
theorem mem_wordVariety_of_commute (g : ℕ) (ρ : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ x y, Commute (ρ x) (ρ y)) :
    ρ ∈ wordVariety (FreeGroup.mk (surfaceWord g))
      (ConjClasses.mk (1 : specialUnitaryGroup (Fin 2) ℂ)) := by
  change ConjClasses.mk _ = _
  rw [lift_surfaceWord, List.prod_eq_one]
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  exact commutatorElement_eq_one_iff_commute.mpr (h _ _)

/-- The class of the trivial representation of the surface group of genus `g`. -/
def trivialClass (g : ℕ) :
    PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1) :=
  Quotient.mk'' ⟨fun _ => 1, mem_wordVariety_of_commute g _ fun _ _ => Commute.refl _⟩

/-- The class of the diagonal representation of genus `2` with every generator sent to `i`. -/
def diagonalClass : PrescribedHolonomyModuli 2 (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1) :=
  Quotient.mk'' ⟨fun _ => quatI, mem_wordVariety_of_commute 2 _ fun _ _ => Commute.refl _⟩

/-- Non-member in every genus: the class of the trivial representation is not in `M_s`. -/
theorem trivialClass_notMem_irreducibleLocus (g : ℕ) : trivialClass g ∉ irreducibleLocus g :=
  mk_notMem_irreducibleLocus_of_commute g _ fun _ _ => Commute.refl _

/-- Non-member in genus `2`: the reducible class of the diagonal representation `(i, i, i, i)`
is not in `M_s`, although it is not the trivial class. -/
theorem diagonalClass_notMem_irreducibleLocus :
    diagonalClass ∉ irreducibleLocus 2 ∧ diagonalClass ≠ trivialClass 2 := by
  refine ⟨mk_notMem_irreducibleLocus_of_commute 2 _ fun _ _ => Commute.refl _, fun h => ?_⟩
  obtain ⟨k, hk⟩ := Quotient.exact' h
  have h1 := congrFun (congrArg Subtype.val hk) (0, 0)
  simp only [SubMulAction.val_smul, Pi.smul_apply, ConjAct.smul_def, mul_one,
    mul_inv_cancel] at h1
  have h2 := congrArg Complex.im (congrFun (congrFun (congrArg Subtype.val h1) 0) 0)
  simp [quatI] at h2

open scoped commutatorElement in
/-- Density: for genus `g ≥ 2` the locus `M_s` is dense in `M`, every class being a limit of
classes of irreducible representations. -/
theorem dense_irreducibleLocus (g : ℕ) (hg : 2 ≤ g) : Dense (irreducibleLocus g) := by
  obtain ⟨rels, hrels⟩ : ∃ rels : Set (FreeGroup (Fin g ⊕ Fin g)), rels =
      {(List.ofFn fun i : Fin g =>
        ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i)⁆).prod} := ⟨_, rfl⟩
  let _ : TopologicalSpace (PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.induced (fun ρ (γ : PresentedGroup rels) => ρ γ) inferInstance
  have h1 := SU2Rep.dense_setOf_not_commute_surfaceGroup hg hrels ⟨rfl⟩
  -- the generators `aᵢ = gen (i, 0)` and `bᵢ = gen (i, 1)` of the surface group
  let gen : Fin g × Fin 2 → PresentedGroup rels := fun x =>
    PresentedGroup.of (if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1)
  have hmem : ∀ ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ,
      (fun x => ρ (gen x)) ∈ wordVariety (FreeGroup.mk (surfaceWord g))
        (ConjClasses.mk (1 : specialUnitaryGroup (Fin 2) ℂ)) := by
    intro ρ
    change ConjClasses.mk _ = ConjClasses.mk 1
    rw [lift_surfaceWord]
    have h : ((List.finRange g).map fun i => ⁅ρ (gen (i, 0)), ρ (gen (i, 1))⁆).prod =
        ρ (PresentedGroup.mk rels (List.ofFn fun i : Fin g =>
          ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i)⁆).prod) := by
      rw [List.ofFn_eq_map, map_list_prod, map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, map_commutatorElement]
      rfl
    rw [h, PresentedGroup.one_of_mem (by rw [hrels]; exact Set.mem_singleton _), map_one]
  let Φ : (PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ) →
      wordVariety (FreeGroup.mk (surfaceWord g))
        (ConjClasses.mk (1 : specialUnitaryGroup (Fin 2) ℂ)) :=
    fun ρ => ⟨fun x => ρ (gen x), hmem ρ⟩
  have hΦc : Continuous Φ := by
    have h : Continuous fun (ρ : PresentedGroup rels →* specialUnitaryGroup (Fin 2) ℂ)
        (γ : PresentedGroup rels) => ρ γ := continuous_induced_dom
    exact Continuous.subtype_mk (continuous_pi fun x => (continuous_apply (gen x)).comp h) _
  have hΦs : Function.Surjective Φ := by
    intro σ
    have hσ : ∀ r ∈ rels, FreeGroup.lift
        (Sum.elim (fun i => σ.1 (i, 0)) (fun i => σ.1 (i, 1))) r = 1 := by
      intro r hr
      rw [hrels, Set.mem_singleton_iff] at hr
      have h := σ.2
      change ConjClasses.mk _ = ConjClasses.mk 1 at h
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left, lift_surfaceWord] at h
      rw [hr, List.ofFn_eq_map, map_list_prod, List.map_map]
      refine Eq.trans (congrArg List.prod (List.map_congr_left fun i _ => ?_)) h
      simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of,
        Sum.elim_inl, Sum.elim_inr]
    refine ⟨PresentedGroup.toGroup hσ, Subtype.ext (funext fun x => ?_)⟩
    obtain ⟨i, j⟩ := x
    change PresentedGroup.toGroup hσ (PresentedGroup.of _) = _
    rw [PresentedGroup.toGroup.of]
    fin_cases j <;> rfl
  have h2 := hΦs.denseRange.dense_image hΦc h1
  have hq : Function.Surjective
      (Quotient.mk'' :
        _ → PrescribedHolonomyModuli g (specialUnitaryGroup (Fin 2) ℂ) (ConjClasses.mk 1)) :=
    Quotient.mk''_surjective
  have h3 := hq.denseRange.dense_image continuous_quotient_mk' h2
  refine h3.mono ?_
  rintro _ ⟨_, ⟨ρ, ⟨γ, δ, hγδ⟩, rfl⟩, rfl⟩
  rw [mk_mem_irreducibleLocus_iff, isIrreducible_iff_exists_not_commute]
  by_contra hcon
  push Not at hcon
  have hgen : ∀ s t : Fin g ⊕ Fin g,
      Commute (ρ (PresentedGroup.of s)) (ρ (PresentedGroup.of t)) := by
    have hs : ∀ s : Fin g ⊕ Fin g, ∃ x, gen x = PresentedGroup.of s := by
      rintro (i | i)
      · exact ⟨(i, 0), rfl⟩
      · exact ⟨(i, 1), rfl⟩
    intro s t
    obtain ⟨x, hx⟩ := hs s
    obtain ⟨y, hy⟩ := hs t
    rw [← hx, ← hy]
    exact hcon x y
  have hA : ∀ (γ : PresentedGroup rels) (t : Fin g ⊕ Fin g),
      Commute (ρ γ) (ρ (PresentedGroup.of t)) := by
    intro γ t
    have := PresentedGroup.generated_by rels
      ((Subgroup.centralizer {ρ (PresentedGroup.of t)}).comap ρ) (fun s => by
        rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        rintro _ rfl
        exact (hgen s t).symm.eq) γ
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at this
    exact (this _ rfl).symm
  have hB := PresentedGroup.generated_by rels
    ((Subgroup.centralizer {ρ γ}).comap ρ) (fun t => by
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact (hA γ t).eq) δ
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at hB
  exact hγδ (hB _ rfl)

end FlatConnection.Sanity

/-! ### Metrized line bundles: the rank clause and the two values of the descended fibre -/

namespace CategoryTheory.Groupoid.Sanity

/-- Test (the rank clause, from below): the zero bundle over `SingleObj ℂˣ` is no metrized
line bundle, its fibre having rank `0`. -/
theorem hermitianLineMetric_zero_isEmpty :
    IsEmpty (CategoryTheory.Groupoid.HermitianLineMetric
      ((CategoryTheory.Functor.const (CategoryTheory.SingleObj ℂˣ)).obj
        (ModuleCat.of ℂ PUnit.{1}))) :=
  ⟨fun h => by
    have h1 := h.finrank_eq_one (SingleObj.star ℂˣ)
    have h2 : Module.finrank ℂ PUnit.{1} = 0 := Module.finrank_zero_of_subsingleton
    exact absurd (h1.symm.trans h2) one_ne_zero⟩

/-- The listed example `ℂ²` with the phase action carries a Hermitian metric
(`unitaryTwoMetric`) but no structure of metrized *line* bundle. -/
theorem hermitianLineMetric_unitaryTwo_isEmpty : IsEmpty (HermitianLineMetric unitaryTwo) :=
  ⟨fun h => by
    have h1 := h.finrank_eq_one (SingleObj.star ℂˣ)
    rw [finrank_unitaryTwo_obj] at h1
    exact absurd h1 (by norm_num)⟩

/-- An invariant section over a class is determined by its value at one object of the class. -/
theorem invariantSections_ext {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    {c : _root_.Quotient (isIsomorphicSetoid C)} (s t : invariantSections L c)
    (x : {x : C // _root_.Quotient.mk _ x = c}) (hx : s.1 x = t.1 x) : s = t := by
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨e⟩ : Nonempty (x.1 ≅ y.1) := Quotient.exact (x.2.trans y.2.symm)
  rw [← s.2 x y e.hom, ← t.2 x y e.hom, hx]

/-- The fibre over a class of the bundle descended from a metrized line bundle has dimension at
most `1`: it embeds in the line over any object of the class. -/
theorem finrank_invariantSections_le_one {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (h : HermitianLineMetric L) (c : _root_.Quotient (isIsomorphicSetoid C)) :
    Module.finrank ℂ (invariantSections L c) ≤ 1 := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep c
  let ev : invariantSections L c →ₗ[ℂ] L.obj x :=
    (LinearMap.proj (R := ℂ) (φ := fun x : {x : C // _root_.Quotient.mk _ x = c} => L.obj x.1)
      ⟨x, hx⟩).comp (invariantSections L c).subtype
  have hev : Function.Injective ev := fun s t hst => invariantSections_ext s t ⟨x, hx⟩ hst
  have : Module.Finite ℂ (L.obj x) := Module.finite_of_finrank_eq_succ (h.finrank_eq_one x)
  exact (LinearMap.finrank_le_finrank_of_injective hev).trans (h.finrank_eq_one x).le

/-- The passage's first value: when some automorphism of `Q` acts non-trivially on the line
`L_Q`, the fibre over `[Q]` of the descended bundle is `0`. -/
theorem invariantSections_eq_bot_of_map_ne {C : Type*} [Groupoid C] {L : C ⥤ ModuleCat.{0} ℂ}
    (h : HermitianLineMetric L) (x : C) (f : x ⟶ x) (hf : L.map f ≠ 𝟙 (L.obj x)) :
    invariantSections L (_root_.Quotient.mk _ x) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot]
  have h0 : s ⟨x, rfl⟩ = 0 := by
    by_contra hne
    refine hf (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
    obtain ⟨a, rfl⟩ :=
      (finrank_eq_one_iff_of_nonzero' (s ⟨x, rfl⟩) hne).mp (h.finrank_eq_one x) v
    rw [map_smul, hs ⟨x, rfl⟩ ⟨x, rfl⟩ f]
    rfl
  exact congrArg Subtype.val (invariantSections_ext ⟨s, hs⟩ 0 ⟨x, rfl⟩ h0)

/-- The passage's second value: when every automorphism of `Q` acts trivially on the line
`L_Q`, the fibre over `[Q]` of the descended bundle has dimension `1`. -/
theorem finrank_invariantSections_eq_one_of_map_eq {C : Type*} [Groupoid C]
    {L : C ⥤ ModuleCat.{0} ℂ} (h : HermitianLineMetric L) (x : C)
    (hx : ∀ f : x ⟶ x, L.map f = 𝟙 (L.obj x)) :
    Module.finrank ℂ (invariantSections L (_root_.Quotient.mk _ x)) = 1 := by
  refine le_antisymm (finrank_invariantSections_le_one h _) ?_
  have : Module.Finite ℂ (L.obj x) := Module.finite_of_finrank_eq_succ (h.finrank_eq_one x)
  obtain ⟨v, hv⟩ : ∃ v : L.obj x, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [h.finrank_eq_one x]; exact one_pos)
  have hiso : ∀ y : {y : C // _root_.Quotient.mk (isIsomorphicSetoid C) y =
      _root_.Quotient.mk _ x}, Nonempty (x ≅ y.1) := fun y => Quotient.exact y.2.symm
  let e := fun y => (hiso y).some
  let s : Π y : {y : C // _root_.Quotient.mk (isIsomorphicSetoid C) y =
      _root_.Quotient.mk _ x}, L.obj y.1 := fun y => (L.map (e y).hom).hom v
  have hs : s ∈ invariantSections L (_root_.Quotient.mk _ x) := by
    intro y z f
    have h1 := hx ((e y).hom ≫ f ≫ (e z).inv)
    have h2 : (e y).hom ≫ f = ((e y).hom ≫ f ≫ (e z).inv) ≫ (e z).hom := by simp
    show (L.map f).hom ((L.map (e y).hom).hom v) = (L.map (e z).hom).hom v
    rw [← ModuleCat.comp_apply, ← L.map_comp, h2, L.map_comp, h1, Category.id_comp]
  have hne : (⟨s, hs⟩ : invariantSections L (_root_.Quotient.mk _ x)) ≠ 0 := by
    intro h0
    have h1 : s ⟨x, rfl⟩ = 0 := congrFun (congrArg Subtype.val h0) ⟨x, rfl⟩
    have h2 : s ⟨x, rfl⟩ = v := by
      show (L.map (e ⟨x, rfl⟩).hom).hom v = v
      rw [hx]
      rfl
    exact hv (h2.symm.trans h1)
  let ev : invariantSections L (_root_.Quotient.mk _ x) →ₗ[ℂ] L.obj x :=
    (LinearMap.proj (R := ℂ) (φ := fun y : {y : C // _root_.Quotient.mk (isIsomorphicSetoid C) y =
      _root_.Quotient.mk _ x} => L.obj y.1) ⟨x, rfl⟩).comp
      (invariantSections L (_root_.Quotient.mk _ x)).subtype
  have hev : Function.Injective ev := fun s t hst => invariantSections_ext s t ⟨x, rfl⟩ hst
  have : Module.Finite ℂ (invariantSections L (_root_.Quotient.mk _ x)) :=
    Module.Finite.of_injective ev hev
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩)

/-- The two values on the examples: the phase line `unitaryLine`, on which `−1` acts by `−1`,
descends to `0`. -/
theorem invariantSections_unitaryLine (c : _root_.Quotient (isIsomorphicSetoid (SingleObj ℂˣ))) :
    invariantSections unitaryLine c = ⊥ := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact invariantSections_eq_bot_of_map_ne unitaryLineMetric x (-1 : ℂˣ)
    unitaryLine_map_neg_one_ne_id

/-- Positivity: some Hermitian metric on the constant line `ℂ` over `SingleObj ℂˣ` gives a
vector the square norm `1`. -/
theorem exists_hermitianMetric_inner_self_eq_one :
    ∃ (h : HermitianMetric ((Functor.const (SingleObj ℂˣ)).obj (ModuleCat.of ℂ ℂ))) (u : ℂ),
      h.inner (SingleObj.star ℂˣ) u u = 1 :=
  ⟨constMetric, 1, by
    show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1
    simp⟩

end CategoryTheory.Groupoid.Sanity
