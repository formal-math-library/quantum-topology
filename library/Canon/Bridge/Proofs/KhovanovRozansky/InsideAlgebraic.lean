import Canon.Bridge.Proofs.KhovanovRozansky.MarkDivision
import Canon.Lemmas.KhovanovRozansky.EquivalenceUnique
import Canon.Lemmas.KhovanovRozansky.MorseUnique
import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Endomorphisms inside a disc are algebraic up to homotopy

Up to a homotopy inside the disc, the identity of the complex of a marked link diagram is a map
whose image is generated, over the marks outside, by finitely many chains.  So an endomorphism
inside the disc, which keeps the degrees, satisfies up to homotopy a polynomial equation over the
rationals, and it becomes an isomorphism when a suitable multiple of the identity is added.

## Main results

* `Canon.Bridge.KhovanovRozansky.exists_isNullHomotopic_aeval`: the polynomial equation.
* `Canon.Bridge.KhovanovRozansky.exists_isLocalEquivalence_add`: if there is an isomorphism
  inside the disc, each morphism inside it becomes one when a multiple of that isomorphism is added.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen LinkMarking DiscMatching)
open MvPolynomial

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {n : ℕ}

/-- There are finitely many choices of basis elements. -/
theorem finite_index : Finite (m.Index n) := by
  have : ∀ k : Bool ⊕ (Unit ⊕ Unit), Finite (FactorGen n k)
    | .inl _ => inferInstanceAs (Finite (Bool × (Fin 2 ⊕ Fin 2)))
    | .inr (.inl _) => inferInstanceAs (Finite (Fin 2))
    | .inr (.inr _) => inferInstanceAs (Finite (Fin n))
  exact Pi.finite

/-- An endomorphism that keeps a finite-dimensional space is algebraic there. -/
theorem exists_aeval_eq_zero {V : Type*} [AddCommGroup V] [Module ℚ V] (E : Module.End ℚ V)
    (S : Submodule ℚ V) [Module.Finite ℚ S] (hS : ∀ v ∈ S, E v ∈ S) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ ∀ v ∈ S, Polynomial.aeval E p v = 0 := by
  have h : ∀ (q : Polynomial ℚ) (v : S),
      (Polynomial.aeval (E.restrict hS : Module.End ℚ S) q v : V) = Polynomial.aeval E q v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => intro v; simp [hp, hq]
    | monomial k c =>
      intro v
      simp only [Polynomial.aeval_monomial, Module.End.pow_restrict k hS]
      rfl
  refine ⟨(E.restrict hS).charpoly, (E.restrict hS).charpoly_monic.ne_zero, fun v hv => ?_⟩
  rw [← h _ ⟨v, hv⟩, LinearMap.aeval_self_charpoly]
  rfl

variable (m n) in
/-- The chains of a marked diagram in one parity, cohomological degree and internal degree. -/
def tridegreeSubmodule (ε : ZMod 2) (i j : ℤ) : Submodule ℚ (m.Chain n) where
  carrier := {v | m.HasTridegree n ε i j v}
  add_mem' := hasTridegree_add
  zero_mem' := hasTridegree_zero m ε i j
  smul_mem' _ _ hv γ a ha := hv γ a (support_smul ha)

/-- The chains of one parity and two degrees form a finite-dimensional space. -/
theorem finite_tridegreeSubmodule (ε : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ (tridegreeSubmodule m n ε i j) := by
  have := finite_index (m := m) (n := n)
  let B (γ : m.Index n) : ℕ :=
    (j - ((m.tensorProduct n).2.X (m.indexEquiv n γ).1).deg (m.indexEquiv n γ).2).toNat
  have hB : ∀ (v : tridegreeSubmodule m n ε i j) γ,
      v.1 γ ∈ restrictTotalDegree m.MarkVar ℚ (B γ) := by
    intro v γ
    rw [mem_restrictTotalDegree]
    refine Finset.sup_le fun a ha => ?_
    have h := (v.2 γ a ha).2.2
    change a.degree ≤ B γ
    have : (a.degree : ℤ) ≤ B γ := (by omega : (a.degree : ℤ) ≤ _).trans (Int.self_le_toNat _)
    exact_mod_cast this
  let F : tridegreeSubmodule m n ε i j →ₗ[ℚ] ∀ γ, restrictTotalDegree m.MarkVar ℚ (B γ) :=
    { toFun := fun v γ => ⟨v.1 γ, hB v γ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective F fun v w h =>
    Subtype.ext (Finsupp.ext fun γ => congrArg Subtype.val (congrFun h γ))

/-- Polynomials in an endomorphism commute with what commutes with it. -/
theorem aeval_comm {V : Type*} [AddCommGroup V] [Module ℚ V] {E A : Module.End ℚ V}
    (h : ∀ v, E (A v) = A (E v)) (p : Polynomial ℚ) (v : V) :
    Polynomial.aeval E p (A v) = A (Polynomial.aeval E p v) := by
  have hc : Commute E A := LinearMap.ext h
  have hp : Commute (Polynomial.aeval E p) A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_left hq
    | monomial k c =>
      rw [Polynomial.aeval_monomial]
      exact Commute.mul_left (Algebra.commutes c A) (hc.pow_left k)
  exact LinearMap.congr_fun hp v

variable {P : m.Position ≃. m.Position} {M : m.MarkVar ≃. m.MarkVar}

/-- An endomorphism of degree zero that commutes with the marks outside is algebraic on the image of
a map that takes the multiples of the powers `xⁿ` of the marks inside to zero. -/
theorem exists_aeval_comp_eq_zero {E e : m.Chain n →ₗ[ℚ] m.Chain n}
    (hE : ∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n ε i j (E v))
    (hEx : ∀ x, M x ≠ none → ∀ v, E ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • E v)
    (he : ∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n ε i j (e v))
    (hex : ∀ x, M x ≠ none → ∀ v, e ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • e v)
    (he0 : ∀ x, M x = none → ∀ v,
      e ((MvPolynomial.X x ^ n : MvPolynomial m.MarkVar ℚ) • v) = 0) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧
      ∀ v, Polynomial.aeval (E : Module.End ℚ (m.Chain n)) p (e v) = 0 := by
  classical
  have := finite_index (m := m) (n := n)
  have := Fintype.ofFinite (m.Index n)
  have := fun ε i j => finite_tridegreeSubmodule (m := m) (n := n) ε i j
  choose q hq0 hq using fun t : m.Index n × (m.MarkVar →₀ ℕ) =>
    exists_aeval_eq_zero (E : Module.End ℚ (m.Chain n))
      (tridegreeSubmodule m n (m.monomialTridegree n t.1 t.2).1 (m.monomialTridegree n t.1 t.2).2.1
        (m.monomialTridegree n t.1 t.2).2.2) (fun v hv => hE _ _ _ v hv)
  let T : Finset (m.Index n × (m.MarkVar →₀ ℕ)) :=
    Finset.univ ×ˢ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => n)
  refine ⟨∏ t ∈ T, q t, Finset.prod_ne_zero_iff.2 fun t _ => hq0 t, fun v => ?_⟩
  set p := ∏ t ∈ T, q t with hp
  have split : ∀ (γ : m.Index n) (k : ℕ) (x : m.MarkVar) (b : m.MarkVar →₀ ℕ),
      Finsupp.single γ (monomial (Finsupp.single x k + b) (1 : ℚ)) =
        (MvPolynomial.X x ^ k : MvPolynomial m.MarkVar ℚ) • Finsupp.single γ (monomial b 1) := by
    intro γ k x b
    rw [Finsupp.smul_single, smul_eq_mul, X_pow_eq_monomial, monomial_mul, one_mul]
  have key : ∀ (d : ℕ) (a : m.MarkVar →₀ ℕ), a.degree = d → ∀ γ : m.Index n,
      Polynomial.aeval (E : Module.End ℚ (m.Chain n)) p
        (e (Finsupp.single γ (monomial a 1))) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a ha γ
      by_cases h₁ : ∃ x, M x ≠ none ∧ a x ≠ 0
      · obtain ⟨x, hx, hax⟩ := h₁
        obtain ⟨b, rfl⟩ : ∃ b, a = Finsupp.single x 1 + b :=
          ⟨a - Finsupp.single x 1, (add_tsub_cancel_of_le
            (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hax))).symm⟩
        rw [map_add, Finsupp.degree_single] at ha
        rw [split, pow_one, hex x hx]
        have h := aeval_comm (E := E) (A := (LinearMap.lsmul (MvPolynomial m.MarkVar ℚ) (m.Chain n)
          (MvPolynomial.X x)).restrictScalars ℚ) (hEx x hx) p (e (Finsupp.single γ (monomial b 1)))
        refine h.trans ?_
        rw [ih _ (by omega) b rfl, map_zero]
      by_cases h₂ : ∃ x, M x = none ∧ n ≤ a x
      · obtain ⟨x, hx, hax⟩ := h₂
        obtain ⟨b, rfl⟩ : ∃ b, a = Finsupp.single x n + b :=
          ⟨a - Finsupp.single x n, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hax)).symm⟩
        rw [split, he0 x hx, map_zero]
      push Not at h₁ h₂
      have hT : (γ, a) ∈ T := by
        refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 ⟨zero_le, fun x => ?_⟩⟩
        by_cases hx : M x = none
        · exact (h₂ x hx).le
        · rw [h₁ x hx]
          exact Nat.zero_le _
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem q hT
      rw [hp, hr, mul_comm, map_mul, Module.End.mul_apply,
        hq (γ, a) _ (he _ _ _ _ LinkMarking.hasTridegree_single), map_zero]
  rw [← LinkMarking.sum_single_monomial v]
  simp only [map_sum]
  refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun a _ => ?_
  have h : Finsupp.single γ (monomial a (coeff a (v γ))) =
      coeff a (v γ) • Finsupp.single γ (monomial a (1 : ℚ)) := by
    rw [Finsupp.smul_single, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, key _ a rfl, smul_zero]

section Closure

variable {Y : Σ P : Diagram.PD, P.Orientation} {L : DiscMatching X Y} {p : ZMod 2}
  {f g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n}

/-- A sum of morphisms inside a disc is one. -/
theorem isInsideMap_add (hf : L.IsInsideMap n p 0 0 f) (hg : L.IsInsideMap n p 0 0 g) :
    L.IsInsideMap n p 0 0 (f + g) := by
  obtain ⟨f₁, f₂, f₃, K, K₁, K₂, K₃⟩ := DiscMatching.isInsideMap_zero_iff.1 hf
  obtain ⟨g₁, g₂, g₃, J, J₁, J₂, J₃⟩ := DiscMatching.isInsideMap_zero_iff.1 hg
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨isOutsideLinear_add f₁ g₁, isHomogeneous_add f₂ g₂,
    fun v => ?_, K + J, isOutsideLinear_add K₁ J₁, isHomogeneous_add K₂ J₂, fun v => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, f₃, g₃, smul_add]
  · have h := congrArg₂ (· + ·) (K₃ v) (J₃ v)
    simp only [LinearMap.add_apply, map_add, smul_add] at h ⊢
    rw [add_sub_add_comm, h]
    abel

/-- A multiple of a homogeneous map is homogeneous. -/
theorem isHomogeneous_smul {h q : ℤ} (c : ℚ) (hf : L.IsHomogeneous n p h q f) :
    L.IsHomogeneous n p h q (c • f) :=
  fun ε i j v hv γ a ha => hf ε i j v hv γ a (support_smul ha)

/-- A multiple of a morphism inside a disc is one. -/
theorem isInsideMap_smul (c : ℚ) (hf : L.IsInsideMap n p 0 0 f) :
    L.IsInsideMap n p 0 0 (c • f) := by
  obtain ⟨f₁, f₂, f₃, K, K₁, K₂, K₃⟩ := DiscMatching.isInsideMap_zero_iff.1 hf
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨DiscMatching.isOutsideLinear_smul c f₁,
    isHomogeneous_smul c f₂, fun v => ?_, c • K, DiscMatching.isOutsideLinear_smul c K₁,
    isHomogeneous_smul c K₂, fun v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, f₃, smul_comm]
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower]
    rw [← smul_sub, K₃, smul_add, smul_comm c]

end Closure

/-- The identity is a morphism inside a disc. -/
theorem isInsideMap_id (hk : IsKept m P M) :
    DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 LinearMap.id := by
  refine DiscMatching.isInsideMap_zero_iff.2 ⟨isOutsideLinear_id hk, fun ε i j v hv => ?_,
    fun v => (one_zsmul _).symm, 0, isOutsideLinear_zero, isHomogeneous_zero, fun v => ?_⟩
  · rw [add_zero, add_zero, add_zero]
    exact hv
  · simp

/-- A polynomial in an endomorphism inside a disc is one. -/
theorem isInsideMap_aeval (hk : IsKept m P M) {E : m.Chain n →ₗ[ℚ] m.Chain n}
    (hE : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 E) (q : Polynomial ℚ) :
    DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0
      (Polynomial.aeval (E : Module.End ℚ (m.Chain n)) q) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact isInsideMap_smul (L := ⟨m, m, P, M⟩) c (isInsideMap_id hk)
  | add p q hp hq =>
    rw [map_add]
    exact isInsideMap_add (L := ⟨m, m, P, M⟩) hp hq
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    have h := DiscMatching.isInsideMap_comp hk.passesThrough hE ih
    rw [add_zero] at h
    exact h

/-- An endomorphism inside a disc is algebraic up to homotopy. -/
theorem exists_isNullHomotopic_aeval (hk : IsKept m P M) {E : m.Chain n →ₗ[ℚ] m.Chain n}
    (hE : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 E) :
    ∃ q : Polynomial ℚ, q ≠ 0 ∧ DiscMatching.IsNullHomotopic (X := X) (Y := X) ⟨m, m, P, M⟩ n 0
      (Polynomial.aeval (E : Module.End ℚ (m.Chain n)) q) := by
  classical
  have := Fintype.ofFinite m.MarkVar
  obtain ⟨K, hK₁, hK₂, hK₃, hK₄⟩ := exists_reduction (n := n) hk
    (Finset.univ.filter fun x => M x = none) fun x hx => (Finset.mem_filter.1 hx).2
  obtain ⟨E₁, E₂, E₃, -⟩ := DiscMatching.isInsideMap_zero_iff.1 hE
  have hK₂' : ∀ ε i j v, m.HasTridegree n ε i j v →
      m.HasTridegree n (ε + 1) i (j - (n + 1)) (K v) := fun ε i j v hv => by
    have h := hK₂ ε i j v hv
    rwa [add_zero, ← sub_eq_add_neg] at h
  have hK₃' : ∀ x, M x ≠ none → ∀ v, K ((MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • v) =
      (MvPolynomial.X x : MvPolynomial m.MarkVar ℚ) • K v := fun x hx =>
    hK₃ x fun h => hx (Finset.mem_filter.1 h).2
  let e : m.Chain n →ₗ[ℚ] m.Chain n := LinearMap.id - anticommutator K
  have he : ∀ v, e v = v - anticommutator K v := fun _ => rfl
  obtain ⟨q, hq0, hq⟩ := exists_aeval_comp_eq_zero (E := E) (e := e) (M := M)
    (fun ε i j v hv => by
      have h := E₂ ε i j v hv
      rwa [add_zero, add_zero, add_zero] at h)
    (fun x hx => E₁.1 x x (hk.mem_of_ne_none hx))
    (fun ε i j v hv => by
      rw [he, ← one_smul ℚ (anticommutator K v)]
      exact DiscMatching.hasTridegree_sub_smul hv (hasTridegree_anticommutator hK₂' hv) 1)
    (fun x hx v => by
      rw [he, he, anticommutator_apply, anticommutator_apply, hK₃' x hx,
        LinearMap.map_smul (m.factorDifferential n), LinearMap.map_smul (m.factorDifferential n),
        hK₃' x hx, smul_sub, smul_add])
    (fun x hx v => by
      rw [he, hK₄ x (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩), sub_self])
  set f : m.Chain n →ₗ[ℚ] m.Chain n := Polynomial.aeval (E : Module.End ℚ (m.Chain n)) q
  obtain ⟨f₁, f₂, f₃, -⟩ := DiscMatching.isInsideMap_zero_iff.1 (isInsideMap_aeval hk hE q)
  have h₁ := DiscMatching.isOutsideLinear_comp hk.passesThrough hK₁ f₁
  have h₂ := DiscMatching.isHomogeneous_comp (P'' := P) (M'' := M) hK₂ f₂
  rw [add_zero, add_zero] at h₁
  rw [add_zero, add_zero, add_zero] at h₂
  refine ⟨q, hq0, 0, f ∘ₗ K, isOutsideLinear_zero, isHomogeneous_zero, fun v => by simp, ?_, ?_,
    fun v => ?_⟩
  · rwa [zero_add]
  · rwa [zero_add]
  · have h := hq v
    have hd : m.factorDifferential n (f (K v)) = f (m.factorDifferential n (K v)) :=
      (f₃ (K v)).trans (one_zsmul _)
    rw [he, map_sub, sub_eq_zero, anticommutator_apply, map_add] at h
    refine h.trans ?_
    simp only [LinearMap.zero_apply, map_zero, zero_add, LinearMap.comp_apply]
    exact congrArg₂ (· + ·) hd.symm (one_zsmul _).symm

/-- An endomorphism inside a disc becomes invertible up to homotopy when a rational multiple of the
identity is added. -/
theorem exists_inverse_add (hk : IsKept m P M) {E : m.Chain n →ₗ[ℚ] m.Chain n}
    (hE : DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 E) :
    ∃ (c : ℚ) (G : m.Chain n →ₗ[ℚ] m.Chain n),
      DiscMatching.IsInsideMap (X := X) (Y := X) ⟨m, m, P, M⟩ n 0 0 0 G ∧
      DiscMatching.IsNullHomotopic (X := X) (Y := X) ⟨m, m, P, M⟩ n 0
        (G ∘ₗ (E + c • LinearMap.id) - LinearMap.id) ∧
      DiscMatching.IsNullHomotopic (X := X) (Y := X) ⟨m, m, P, M⟩ n 0
        ((E + c • LinearMap.id) ∘ₗ G - LinearMap.id) := by
  obtain ⟨q, hq0, hq⟩ := exists_isNullHomotopic_aeval hk hE
  obtain ⟨a, hb0⟩ : ∃ a, q.eval a ≠ 0 := by
    by_contra! h
    exact hq0 (Polynomial.funext fun a => (h a).trans Polynomial.eval_zero.symm)
  set b := q.eval a with hb
  obtain ⟨r, hr⟩ : Polynomial.X - Polynomial.C a ∣ q - Polynomial.C b :=
    Polynomial.dvd_iff_isRoot.2 (by simp [hb])
  let φ : Polynomial ℚ →ₐ[ℚ] Module.End ℚ (m.Chain n) := Polynomial.aeval E
  have hE' : E + (-a) • LinearMap.id = φ (Polynomial.X - Polynomial.C a) := by
    refine LinearMap.ext fun v => ?_
    simp [φ, ← sub_eq_add_neg]
  have h₁ : Polynomial.C (-b⁻¹) * r * (Polynomial.X - Polynomial.C a) =
      Polynomial.C (-b⁻¹) * q + 1 := by
    rw [mul_assoc, mul_comm r, ← hr, mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hb0,
      map_neg Polynomial.C 1, map_one, sub_neg_eq_add]
  have h₂ : φ (Polynomial.C (-b⁻¹) * q + 1) - 1 = (-b⁻¹) • φ q := by
    rw [map_add, map_one, ← Polynomial.smul_eq_C_mul, map_smul]
    exact add_sub_cancel_right ((-b⁻¹) • φ q) 1
  have hN := DiscMatching.isNullHomotopic_smul (-b⁻¹) hq
  refine ⟨-a, φ (Polynomial.C (-b⁻¹) * r), isInsideMap_aeval hk hE _, ?_, ?_⟩
  · have h₃ : φ (Polynomial.C (-b⁻¹) * r) * φ (Polynomial.X - Polynomial.C a) - 1 =
        (-b⁻¹) • φ q := by rw [← map_mul, h₁, h₂]
    rw [hE']
    exact h₃ ▸ hN
  · have h₃ : φ (Polynomial.X - Polynomial.C a) * φ (Polynomial.C (-b⁻¹) * r) - 1 =
        (-b⁻¹) • φ q := by rw [← map_mul, mul_comm, h₁, h₂]
    rw [hE']
    exact h₃ ▸ hN

/-- A partial bijection and back is the identity where it is defined. -/
theorem eq_of_mem_trans_symm {α β : Type} (Q : α ≃. β) (a a' : α) (h : a' ∈ (Q.trans Q.symm) a) :
    a' = a := by
  obtain ⟨b, h₁, h₂⟩ := (PEquiv.mem_trans _ _ _ _).1 h
  exact Q.inj (Q.mem_iff_mem.1 h₂) h₁

/-- A matching and back keeps what is outside. -/
theorem isKept_source {Y : Σ P : Diagram.PD, P.Orientation} {m' : LinkMarking Y}
    {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
    (hE : ∀ r r', r' ∈ P r → List.Forall₂ (fun x x' => x' ∈ M x) (m.ends r) (m'.ends r')) :
    IsKept m (P.trans P.symm) (M.trans M.symm) := by
  refine ⟨eq_of_mem_trans_symm P, eq_of_mem_trans_symm M, fun r hr x hx => ?_⟩
  obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1
    (fun e => hr (DiscMatching.trans_symm_eq_none_iff.2 e))
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  have hx' := (hE r r' hr').get i.2 ((hE r r' hr').length_eq ▸ i.2)
  exact (PEquiv.mem_trans _ _ _ _).2 ⟨_, hx', M.mem_iff_mem.2 hx'⟩

/-- A morphism inside a disc becomes an isomorphism inside it when a suitable multiple of a given
isomorphism is added. -/
theorem exists_isLocalEquivalence_add {Y : Σ P : Diagram.PD, P.Orientation} {m' : LinkMarking Y}
    {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
    (hE : ∀ r r', r' ∈ P r → m.kind r = m'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ M x) (m.ends r) (m'.ends r'))
    {p : ZMod 2} {g₀ g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hg₀ : DiscMatching.IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p g₀)
    (hg : DiscMatching.IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 g) :
    ∃ c : ℚ, DiscMatching.IsLocalEquivalence (X := X) (Y := Y) ⟨m, m', P, M⟩ n p
      (g + c • g₀) := by
  have hk : ∀ r r', r' ∈ P r → m.kind r = m'.kind r' := fun r r' h => (hE r r' h).1
  obtain ⟨hg₀', h, hh, h₁, h₂⟩ := DiscMatching.exists_inverse hg₀
  have hT := DiscMatching.isInsideMap_comp (DiscMatching.passesThrough_symm hk) hg hh
  rw [CharTwo.add_self_eq_zero] at hT
  have hS := isKept_source fun r r' h => (hE r r' h).2
  obtain ⟨c, G, hG, h₃, h₄⟩ := exists_inverse_add hS hT
  have hT₁ : DiscMatching.PassesThrough P.symm M.symm (P.trans P.symm) (M.trans M.symm)
      P.symm M.symm := by
    have h := DiscMatching.passesThrough_target (P := P.symm) (M := M.symm) fun r r' h =>
      (hk r' r (P.mem_iff_mem.1 h)).symm
    rwa [PEquiv.symm_symm, PEquiv.symm_symm] at h
  have hT₂ : DiscMatching.PassesThrough P.symm M.symm P M (P.symm.trans P.symm.symm)
      (M.symm.trans M.symm.symm) := by
    have h := DiscMatching.passesThrough_symm (P := P.symm) (M := M.symm) fun r r' h =>
      (hk r' r (P.mem_iff_mem.1 h)).symm
    rwa [PEquiv.symm_symm, PEquiv.symm_symm] at h ⊢
  have hT₃ : DiscMatching.PassesThrough (P.symm.trans P.symm.symm) (M.symm.trans M.symm.symm)
      (P.symm.trans P.symm.symm) (M.symm.trans M.symm.symm) (P.symm.trans P.symm.symm)
      (M.symm.trans M.symm.symm) :=
    passesThrough_of_eq (eq_of_mem_trans_symm P.symm) (eq_of_mem_trans_symm M.symm)
  have hGh := DiscMatching.isInsideMap_comp hT₁ hh hG
  rw [add_zero] at hGh
  refine ⟨c, isInsideMap_add hg (isInsideMap_smul c hg₀'), G ∘ₗ h, hGh, ?_, ?_⟩
  · have h₅ := DiscMatching.isNullHomotopic_isInsideMap_comp hS.passesThrough h₁ hG
    rw [add_zero] at h₅
    have e : (G ∘ₗ h) ∘ₗ (g + c • g₀) - LinearMap.id =
        G ∘ₗ (h ∘ₗ g + c • LinearMap.id) - LinearMap.id + c • (G ∘ₗ (h ∘ₗ g₀ - LinearMap.id)) := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul, map_sub]
      module
    exact e ▸ DiscMatching.isNullHomotopic_add h₃ (DiscMatching.isNullHomotopic_smul c h₅)
  · have h₅ := DiscMatching.isNullHomotopic_isInsideMap_comp hT₂
      (DiscMatching.isNullHomotopic_comp_isInsideMap hT₁ hh h₄) hg₀'
    have h₆ := DiscMatching.isNullHomotopic_comp_isInsideMap hT₃
      (DiscMatching.isInsideMap_comp hT₂ hGh hg) h₂
    rw [add_zero, CharTwo.add_self_eq_zero] at h₅ h₆
    have e : (g + c • g₀) ∘ₗ G ∘ₗ h - LinearMap.id =
        g₀ ∘ₗ ((h ∘ₗ g + c • LinearMap.id) ∘ₗ G - LinearMap.id) ∘ₗ h +
          (-((g₀ ∘ₗ h - LinearMap.id) ∘ₗ g ∘ₗ G ∘ₗ h) + (g₀ ∘ₗ h - LinearMap.id)) := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_smul, map_sub]
      module
    exact e ▸ DiscMatching.isNullHomotopic_add h₅
      (DiscMatching.isNullHomotopic_add (DiscMatching.isNullHomotopic_neg h₆) h₂)

end Canon.Bridge.KhovanovRozansky

end
