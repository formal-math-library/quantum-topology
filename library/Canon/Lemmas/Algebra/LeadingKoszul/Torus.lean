import Canon.Lemmas.Algebra.LeadingKoszul.Basic
import Canon.Lemmas.Homology.FiniteExt
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Modules induced from characters of the torus

For an algebra with a leading basis `x α * K μ` over a torus and a character `χ` of the lattice,
`LeadingPBW.Induced χ` is the quotient of the algebra by the left ideal of the `K μ - χ μ`.

* `LeadingPBW.inducedBasis`: the classes of the `x α` are a basis of it.
* `LeadingPBW.inducedLift`: the maps out of it.
* `LeadingPBW.hasFiniteExt_induced`: it has finite `Ext`: the quotients by the `K_l - χ_l`, `l` in
  a set, form short exact sequences by right multiplication.
-/

noncomputable section

universe u

open Submodule CategoryTheory
open scoped ModuleCat

/-- A finitely supported function with finite support moved strictly upwards by an injective map
and multiplied by a nonzero scalar is zero. -/
theorem Finsupp.eq_zero_of_mapDomain_eq_smul {X R : Type*} [Semiring R] [NoZeroDivisors R]
    {f : X → X} (hf : Function.Injective f) (h : X → ℤ) (hh : ∀ x, h x < h (f x)) {c : R}
    {g : X →₀ R} (hg : Finsupp.mapDomain f g = c • g) : g = 0 := by
  by_contra hne
  obtain ⟨x, hx, hmax⟩ := g.support.exists_max_image h (Finsupp.support_nonempty_iff.2 hne)
  rw [Finsupp.mem_support_iff] at hx
  have h1 : c * g (f x) = g x := by
    rw [← smul_eq_mul, ← Finsupp.smul_apply, ← hg, Finsupp.mapDomain_apply hf]
  have h2 : g (f x) ≠ 0 := fun h0 => hx (by rw [← h1, h0, mul_zero])
  exact absurd (hmax _ (Finsupp.mem_support_iff.2 h2)) (not_le.2 (hh x))

namespace LeadingPBW

variable {k A σ τ O : Type u} [Field k] [Ring A] [Algebra k A] [DecidableEq τ]
  [AddCommMonoid O] [LinearOrder O]
  (P : LeadingPBW k A σ τ O) (χ : Multiplicative (τ → ℤ) →* k)

/-- The part of a lattice element on a set of coordinates. -/
def inPart (L : Finset τ) (μ : τ → ℤ) : τ → ℤ := fun i => if i ∈ L then μ i else 0

/-- The part of a lattice element off a set of coordinates. -/
def outPart (L : Finset τ) (μ : τ → ℤ) : τ → ℤ := fun i => if i ∈ L then 0 else μ i

/-- A lattice element is the sum of its two parts. -/
theorem inPart_add_outPart (L : Finset τ) (μ : τ → ℤ) : inPart L μ + outPart L μ = μ := by
  funext i
  by_cases h : i ∈ L <;> simp [inPart, outPart, h]

/-- The left ideal of the `K_l - χ_l`, `l` in a set. -/
def torusIdeal (L : Finset τ) : Submodule A A :=
  span A ((fun l => P.K (.ofAdd (Pi.single l (1 : ℤ))) -
    algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ))))) '' (L : Set τ))

/-- The lattice elements `ν` with `K ν - χ ν` in the left ideal. -/
def torusSubgroup (L : Finset τ) : AddSubgroup (τ → ℤ) where
  carrier := {ν | P.K (.ofAdd ν) - algebraMap k A (χ (.ofAdd ν)) ∈ P.torusIdeal χ L}
  zero_mem' := by simp
  add_mem' {μ ν} hμ hν := by
    have e : P.K (.ofAdd (μ + ν)) - algebraMap k A (χ (.ofAdd (μ + ν))) =
        P.K (.ofAdd μ) • (P.K (.ofAdd ν) - algebraMap k A (χ (.ofAdd ν))) +
          algebraMap k A (χ (.ofAdd ν)) • (P.K (.ofAdd μ) - algebraMap k A (χ (.ofAdd μ))) := by
      rw [ofAdd_add, map_mul, map_mul, map_mul, smul_eq_mul, smul_eq_mul, mul_sub, mul_sub,
        ← Algebra.commutes (χ (.ofAdd ν)) (P.K (.ofAdd μ)),
        Algebra.commutes (χ (.ofAdd μ)) (algebraMap k A (χ (.ofAdd ν)))]
      abel
    show _ ∈ P.torusIdeal χ L
    rw [e]
    exact add_mem (smul_mem _ _ hν) (smul_mem _ _ hμ)
  neg_mem' {μ} hμ := by
    have e : P.K (.ofAdd (-μ)) - algebraMap k A (χ (.ofAdd (-μ))) =
        -(algebraMap k A (χ (.ofAdd (-μ))) * P.K (.ofAdd (-μ))) •
          (P.K (.ofAdd μ) - algebraMap k A (χ (.ofAdd μ))) := by
      rw [smul_eq_mul, mul_sub, neg_mul, neg_mul, mul_assoc, ← map_mul P.K, ← ofAdd_add,
        neg_add_cancel, mul_assoc, ← Algebra.commutes (χ (.ofAdd μ)), ← mul_assoc, ← map_mul,
        ← map_mul χ, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, map_one, map_one, mul_one,
        one_mul]
      abel
    show _ ∈ P.torusIdeal χ L
    rw [e]
    exact smul_mem _ _ hμ

/-- The inner part of every lattice element is in the subgroup. -/
theorem inPart_mem_torusSubgroup (L : Finset τ) (μ : τ → ℤ) :
    inPart L μ ∈ P.torusSubgroup χ L := by
  have e : inPart L μ = ∑ l ∈ L, μ l • (Pi.single l (1 : ℤ) : τ → ℤ) := by
    funext i
    simp [inPart, Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum_mem fun l hl => zsmul_mem
    (show (Pi.single l (1 : ℤ) : τ → ℤ) ∈ P.torusSubgroup χ L from subset_span ⟨l, hl, rfl⟩) _

/-- The coordinates modulo the left ideal. -/
def torusCoord (L : Finset τ) : A →ₗ[k] ((σ → ℕ) × (τ → ℤ)) →₀ k :=
  P.basis.constr k fun p => Finsupp.single (p.1, outPart L p.2) (χ (.ofAdd (inPart L p.2)))

/-- The coordinates of a member of the basis. -/
theorem torusCoord_basis (L : Finset τ) (p : (σ → ℕ) × (τ → ℤ)) :
    P.torusCoord χ L (P.basis p) =
      Finsupp.single (p.1, outPart L p.2) (χ (.ofAdd (inPart L p.2))) := by
  rw [torusCoord, Module.Basis.constr_basis]

/-- The coordinates vanish exactly on the left ideal. -/
theorem ker_torusCoord (L : Finset τ) :
    LinearMap.ker (P.torusCoord χ L) = (P.torusIdeal χ L).restrictScalars k := by
  refine le_antisymm (fun a ha => ?_) fun a ha => ?_
  · let ψ : A →ₗ[k] A :=
      LinearMap.id - (Finsupp.linearCombination k P.basis).comp (P.torusCoord χ L)
    have hψ : ∀ a, ψ a ∈ (P.torusIdeal χ L).restrictScalars k := fun a => by
      have hsum : a ∈ (⊤ : Submodule k A) := trivial
      rw [← P.basis.span_eq] at hsum
      refine (Submodule.span_le (p := ((P.torusIdeal χ L).restrictScalars k).comap ψ)).2 ?_ hsum
      rintro _ ⟨p, rfl⟩
      show P.basis p - Finsupp.linearCombination k P.basis (P.torusCoord χ L (P.basis p)) ∈
        P.torusIdeal χ L
      rw [torusCoord_basis, Finsupp.linearCombination_single]
      have e : P.basis p = P.basis (p.1, outPart L p.2) * P.K (.ofAdd (inPart L p.2)) := by
        rw [basis_mul_K, add_comm, inPart_add_outPart]
      rw [e, Algebra.smul_def, Algebra.commutes, ← mul_sub]
      exact smul_mem _ _ (P.inPart_mem_torusSubgroup χ L p.2)
    simpa [ψ, LinearMap.mem_ker.1 ha] using hψ a
  · rw [restrictScalars_mem] at ha
    rw [LinearMap.mem_ker]
    suffices h : ∀ b, P.torusCoord χ L (b * a) = 0 by simpa using h 1
    induction ha using Submodule.span_induction with
    | mem z hz =>
      intro b
      obtain ⟨l, hl, rfl⟩ := hz
      have hb : ∀ p, P.torusCoord χ L (P.basis p * (P.K (.ofAdd (Pi.single l (1 : ℤ))) -
          algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ)))))) = 0 := fun p => by
        rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, basis_mul_K, map_sub, map_smul,
          torusCoord_basis, torusCoord_basis, Finsupp.smul_single, smul_eq_mul,
          ← map_mul, ← ofAdd_add]
        have h1 : outPart L (p.2 + Pi.single l (1 : ℤ)) = outPart L p.2 := by
          funext i
          by_cases hi : i ∈ L <;> simp [outPart, hi, Pi.single_apply]
          rintro rfl
          exact absurd (Finset.mem_coe.1 hl) hi
        have h2 : inPart L (p.2 + Pi.single l (1 : ℤ)) = Pi.single l (1 : ℤ) + inPart L p.2 := by
          funext i
          by_cases hi : i ∈ L <;> simp [inPart, hi, Pi.single_apply, add_comm]
          rintro rfl
          exact absurd (Finset.mem_coe.1 hl) hi
        rw [h1, h2, sub_self]
      have hmap : (P.torusCoord χ L).comp (LinearMap.mulRight k
          (P.K (.ofAdd (Pi.single l (1 : ℤ))) -
            algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ)))))) = 0 :=
        P.basis.ext fun p => hb p
      exact LinearMap.congr_fun hmap b
    | zero => intro b; rw [mul_zero, map_zero]
    | add a a' _ _ h1 h2 => intro b; rw [mul_add, map_add, h1, h2, add_zero]
    | smul r a _ h => intro b; rw [smul_eq_mul, ← mul_assoc]; exact h _

/-- The quotient by the left ideal of the `K_l - χ_l`, `l` in a set. -/
abbrev TorusQuotient (L : Finset τ) : Type u :=
  A ⧸ P.torusIdeal χ L

/-- Right multiplication by `K_l - χ_l` on the quotient by the others. -/
def torusStep (L : Finset τ) (l : τ) : P.TorusQuotient χ L →ₗ[A] P.TorusQuotient χ L :=
  (P.torusIdeal χ L).mapQ (P.torusIdeal χ L)
    (LinearMap.toSpanSingleton A A
      (P.K (.ofAdd (Pi.single l (1 : ℤ))) - algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ))))))
    (by
      rw [torusIdeal, span_le]
      rintro _ ⟨j, hj, rfl⟩
      set t := P.K (.ofAdd (Pi.single l (1 : ℤ))) -
        algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ))))
      show (P.K (.ofAdd (Pi.single j (1 : ℤ))) -
        algebraMap k A (χ (.ofAdd (Pi.single j (1 : ℤ))))) * t ∈ P.torusIdeal χ L
      have hcomm : Commute (P.K (.ofAdd (Pi.single j (1 : ℤ))) -
          algebraMap k A (χ (.ofAdd (Pi.single j (1 : ℤ))))) t :=
        ((((Commute.all _ _).map P.K).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left
          (Algebra.commute_algebraMap_left _ _))
      rw [hcomm.eq]
      exact smul_mem _ t (subset_span ⟨j, hj, rfl⟩))

/-- Right multiplication by `K_l - χ_l` is injective on the quotient by the others. -/
theorem torusStep_injective {L : Finset τ} {l : τ} (hl : l ∉ L) :
    Function.Injective (P.torusStep χ L l) := by
  set t := P.K (.ofAdd (Pi.single l (1 : ℤ))) -
    algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ)))) with ht
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [Submodule.Quotient.mk_eq_zero]
  have hy' : a * t ∈ P.torusIdeal χ L := (Submodule.Quotient.mk_eq_zero _).1 hy
  let f : (σ → ℕ) × (τ → ℤ) → (σ → ℕ) × (τ → ℤ) := fun p => (p.1, p.2 + Pi.single l (1 : ℤ))
  have hshift : (P.torusCoord χ L).comp (LinearMap.mulRight k t) =
      (Finsupp.lmapDomain k k f).comp (P.torusCoord χ L) -
        χ (.ofAdd (Pi.single l (1 : ℤ))) • P.torusCoord χ L := by
    refine P.basis.ext fun p => ?_
    show P.torusCoord χ L (P.basis p * t) = Finsupp.mapDomain f (P.torusCoord χ L (P.basis p)) -
      χ (.ofAdd (Pi.single l (1 : ℤ))) • P.torusCoord χ L (P.basis p)
    rw [ht, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, basis_mul_K, map_sub, map_smul,
      torusCoord_basis, torusCoord_basis, Finsupp.mapDomain_single]
    have h1 : outPart L (p.2 + Pi.single l (1 : ℤ)) = outPart L p.2 + Pi.single l (1 : ℤ) := by
      funext i
      by_cases hi : i ∈ L <;> simp [outPart, hi, Pi.single_apply]
      rintro rfl
      exact absurd hi hl
    have h2 : inPart L (p.2 + Pi.single l (1 : ℤ)) = inPart L p.2 := by
      funext i
      by_cases hi : i ∈ L <;> simp [inPart, hi, Pi.single_apply]
      rintro rfl
      exact absurd hi hl
    rw [h1, h2]
  have h0 := LinearMap.congr_fun hshift a
  have hmem : a * t ∈ LinearMap.ker (P.torusCoord χ L) := by rwa
      [ker_torusCoord, restrictScalars_mem]
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mem_ker.1 hmem] at h0
  rw [← restrictScalars_mem k, ← ker_torusCoord, LinearMap.mem_ker]
  exact Finsupp.eq_zero_of_mapDomain_eq_smul (f := f)
    (fun p q h => Prod.ext (congrArg Prod.fst h :) (add_right_cancel (congrArg Prod.snd h :)))
    (fun p => p.2 l) (fun p => by simp [f]) (sub_eq_zero.1 h0.symm)

/-- **Right multiplication by `K_l - χ_l`** is a short exact sequence of the quotients. -/
theorem exists_shortExact_torusQuotient {L : Finset τ} {l : τ} (hl : l ∉ L) :
    ∃ (i : ModuleCat.of A (P.TorusQuotient χ L) ⟶ ModuleCat.of A (P.TorusQuotient χ L))
      (p : ModuleCat.of A (P.TorusQuotient χ L) ⟶
        ModuleCat.of A (P.TorusQuotient χ (insert l L))) (w : i ≫ p = 0),
      (ShortComplex.mk i p w).ShortExact := by
  have hle : P.torusIdeal χ L ≤ P.torusIdeal χ (insert l L) :=
    span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
  have hmem : P.K (.ofAdd (Pi.single l (1 : ℤ))) -
      algebraMap k A (χ (.ofAdd (Pi.single l (1 : ℤ)))) ∈ P.torusIdeal χ (insert l L) :=
    subset_span ⟨l, by simp, rfl⟩
  let i : ModuleCat.of A (P.TorusQuotient χ L) ⟶ ModuleCat.of A (P.TorusQuotient χ L) :=
    ModuleCat.ofHom (P.torusStep χ L l)
  let p : ModuleCat.of A (P.TorusQuotient χ L) ⟶
      ModuleCat.of A (P.TorusQuotient χ (insert l L)) := ModuleCat.ofHom (Submodule.factor hle)
  have w : i ≫ p = 0 := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext_ring
    ((Submodule.Quotient.mk_eq_zero _).2 (by simpa using hmem))))
  refine ⟨i, p, w, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y =>
        ⟨fun hy => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have ha : a ∈ P.torusIdeal χ (insert l L) := (Submodule.Quotient.mk_eq_zero _).1 hy
      rw [torusIdeal, Finset.coe_insert, Set.image_insert_eq, span_insert, mem_sup] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := ha
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 hb
      refine ⟨Submodule.Quotient.mk r, (Submodule.Quotient.eq _).2 ?_⟩
      simpa [LinearMap.toSpanSingleton_apply] using (P.torusIdeal χ L).neg_mem hc
    · rintro ⟨z, rfl⟩
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom w) z
  · exact (ModuleCat.mono_iff_injective _).2 (P.torusStep_injective χ hl)
  · exact (ModuleCat.epi_iff_surjective _).2 (Submodule.factor_surjective hle)

/-- The quotient by no `K_l - χ_l` is the algebra. -/
def torusQuotientEmptyIso :
    ModuleCat.of A A ≅ ModuleCat.of A (P.TorusQuotient χ ∅) :=
  ((P.torusIdeal χ ∅).quotEquivOfEqBot (by simp [torusIdeal])).symm.toModuleIso

/-- The quotients by the `K_l - χ_l` have finite `Ext`. -/
theorem hasFiniteExt_torusQuotient (L : Finset τ) :
    ModuleCat.HasFiniteExt k (ModuleCat.of A (P.TorusQuotient χ L)) := by
  induction L using Finset.induction_on with
  | empty => exact ModuleCat.hasFiniteExt_self.of_iso (P.torusQuotientEmptyIso χ)
  | @insert l L hl ih =>
    obtain ⟨i, p, w, hS⟩ := P.exists_shortExact_torusQuotient χ hl
    exact ModuleCat.HasFiniteExt.of_shortExact_right hS ih ih

variable [Fintype τ]

/-- The module induced from a character of the torus. -/
abbrev Induced : Type u := P.TorusQuotient χ Finset.univ

/-- The coordinates in the induced module. -/
def inducedCoord : A →ₗ[k] (σ → ℕ) →₀ k :=
  P.basis.constr k fun p => Finsupp.single p.1 (χ (.ofAdd p.2))

omit [DecidableEq τ] [Fintype τ] in
/-- The coordinates of a member of the basis in the induced module. -/
theorem inducedCoord_basis (p : (σ → ℕ) × (τ → ℤ)) :
    P.inducedCoord χ (P.basis p) = Finsupp.single p.1 (χ (.ofAdd p.2)) := by
  rw [inducedCoord, Module.Basis.constr_basis]

/-- The coordinates vanish exactly on the left ideal. -/
theorem ker_inducedCoord :
    LinearMap.ker (P.inducedCoord χ) = (P.torusIdeal χ Finset.univ).restrictScalars k := by
  have hout : ∀ μ : τ → ℤ, outPart Finset.univ μ = 0 := fun μ => funext fun i => by simp [outPart]
  have hin : ∀ μ : τ → ℤ, inPart Finset.univ μ = μ := fun μ => funext fun i => by simp [inPart]
  have h : P.torusCoord χ Finset.univ =
      (Finsupp.lmapDomain k k fun α => (α, (0 : τ → ℤ))).comp (P.inducedCoord χ) :=
    P.basis.ext fun p => by
      simp [torusCoord_basis, inducedCoord_basis, hout, hin, Finsupp.mapDomain_single]
  rw [← ker_torusCoord, h, LinearMap.ker_comp_of_ker_eq_bot]
  exact LinearMap.ker_eq_bot.2 (Finsupp.mapDomain_injective fun a b h => (congrArg Prod.fst h :))

/-- The induced module has the classes of the `x α` as coordinates. -/
def inducedRepr : P.Induced χ ≃ₗ[k] (σ → ℕ) →₀ k :=
  ((Submodule.Quotient.restrictScalarsEquiv k (P.torusIdeal χ Finset.univ)).symm.trans
    (Submodule.quotEquivOfEq _ _ (P.ker_inducedCoord χ).symm)).trans
      ((P.inducedCoord χ).quotKerEquivOfSurjective fun f => by
        induction f using Finsupp.induction_linear with
        | zero => exact ⟨0, map_zero _⟩
        | add f g hf hg =>
          obtain ⟨a, rfl⟩ := hf
          obtain ⟨b, rfl⟩ := hg
          exact ⟨a + b, map_add _ _ _⟩
        | single α c =>
          exact ⟨c • P.basis (α, 0), by simp [inducedCoord_basis]⟩)

/-- The coordinates of a class. -/
theorem inducedRepr_mk (a : A) :
    P.inducedRepr χ (Submodule.Quotient.mk a) = P.inducedCoord χ a :=
  rfl

/-- The classes of the monomials, a basis of the induced module. -/
def inducedBasis : Module.Basis (σ → ℕ) k (P.Induced χ) :=
  .ofRepr (P.inducedRepr χ)

/-- The class of a member of the basis. -/
theorem mk_basis (p : (σ → ℕ) × (τ → ℤ)) :
    (Submodule.Quotient.mk (P.basis p) : P.Induced χ) =
      χ (.ofAdd p.2) • P.inducedBasis χ p.1 := by
  apply (P.inducedRepr χ).injective
  rw [inducedRepr_mk, inducedCoord_basis, map_smul]
  simp [inducedBasis]

/-- The class of a monomial. -/
theorem inducedBasis_apply (α : σ → ℕ) :
    P.inducedBasis χ α = Submodule.Quotient.mk (P.x α) := by
  rw [x_eq_basis, mk_basis, ofAdd_zero, map_one, one_smul]

/-- The map out of the induced module given by a vector of that weight. -/
def inducedLift {M : Type u} [AddCommGroup M] [Module A M] (v : M)
    (hv : ∀ μ, (P.K (.ofAdd μ) - algebraMap k A (χ (.ofAdd μ))) • v = 0) :
    P.Induced χ →ₗ[A] M :=
  (P.torusIdeal χ Finset.univ).liftQ (LinearMap.toSpanSingleton A M v) (by
    rw [torusIdeal, span_le]
    rintro _ ⟨l, -, rfl⟩
    exact hv _)

/-- The map out of the induced module on the class of an element. -/
theorem inducedLift_mk {M : Type u} [AddCommGroup M] [Module A M] (v : M)
    (hv : ∀ μ, (P.K (.ofAdd μ) - algebraMap k A (χ (.ofAdd μ))) • v = 0) (a : A) :
    P.inducedLift χ v hv (Submodule.Quotient.mk a) = a • v :=
  rfl

/-- The induced module has finite `Ext`. -/
theorem hasFiniteExt_induced :
    ModuleCat.HasFiniteExt k (ModuleCat.of A (P.Induced χ)) :=
  P.hasFiniteExt_torusQuotient χ Finset.univ

end LeadingPBW

end
