import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Canon.Lemmas.AlgebraicTopology.CochainCup.Basic.Basic
import Canon.Lemmas.AlgebraicTopology.CochainCup.Core

/-!
# Lemmas on cochains of a simplicial set and on singular cochains

For cochains on any simplicial set: the alternating sum of the pull-backs along the faces squares
to zero, and the cup product of cochains satisfies the Leibniz rule.  For the singular cochains of
a space: the coboundary squares to zero, the cup product of two cocycles is a cocycle, and it is a
coboundary as soon as one of the two factors is a coboundary.  These are the facts that make the
cup product descend to singular cohomology.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section General

variable {R : Type w} [CommRing R] {S : SSet.{u}}
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The Leibniz rule with both sides written with the cup product: the `(p + q + 1)`-simplex `s`
is read as a `((p + 1) + q)`-simplex in the first summand. -/
theorem cochainCup_leibniz (m : A →ₗ[R] B →ₗ[R] C) (p q : ℕ)
    (φ : S _⦋p⦌ → A) (ψ : S _⦋q⦌ → B) (s : S _⦋p + q + 1⦌) :
    ∑ i : Fin (p + q + 2), (-1 : ℤ) ^ (i : ℕ) • cochainCup m p q φ ψ (S.δ i s) =
      cochainCup m (p + 1) q (fun t => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ (S.δ i t)) ψ
          (cast (congrArg (fun k => S _⦋k⦌) (Nat.add_right_comm p q 1)) s) +
        (-1 : ℤ) ^ p • cochainCup m p (q + 1) φ
          (fun t => ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • ψ (S.δ j t)) s := by
  have key : ∀ (n : ℕ) (h : p + q + 1 = n) (φ' : S _⦋p + 1⦌ → A) (t : S _⦋p + q + 1⦌),
      cochainCupAux m (p + 1) q n φ' ψ (cast (congrArg (fun k => S _⦋k⦌) h) t) =
        cochainCupAux m (p + 1) q (p + q + 1) φ' ψ t := by
    intro n h φ' t
    subst h
    rfl
  have h := cochainCupAux_leibniz m p q φ ψ s
  rw [← key (p + 1 + q) (Nat.add_right_comm p q 1)] at h
  exact h

/-- A constant `0`-cochain is a right unit: the product of a `p`-cochain `φ` with the constant
`0`-cochain `b` is `s ↦ m (φ s) b`. -/
theorem cochainCup_const_right (m : A →ₗ[R] B →ₗ[R] C) (p : ℕ) (φ : S _⦋p⦌ → A) (b : B)
    (s : S _⦋p + 0⦌) : cochainCup m p 0 φ (fun _ => b) s = m (φ s) b := by
  have h1 : frontFace p (p + 0) = 𝟙 _ := by
    refine simplexHom_ext_val _ _ fun i => ?_
    rw [frontFace_val]
    have : i.val < p + 1 := i.isLt
    show min i.val p = i.val
    omega
  have h3 : S.map (frontFace p (p + 0)).op s = s := by
    rw [h1]
    simp
  show m (φ (S.map (frontFace p (p + 0)).op s)) b = _
  rw [h3]

/-- A constant `0`-cochain is a left unit: the product of the constant `0`-cochain `a` with a
`q`-cochain `ψ` is `s ↦ m a (ψ s)`, where the `(0 + q)`-simplex `s` is read as a `q`-simplex. -/
theorem cochainCup_const_left (m : A →ₗ[R] B →ₗ[R] C) (q : ℕ) (a : A) (ψ : S _⦋q⦌ → B)
    (s : S _⦋0 + q⦌) :
    cochainCup m 0 q (fun _ => a) ψ s =
      m a (ψ (cast (congrArg (fun k => S _⦋k⦌) (Nat.zero_add q)) s)) := by
  show m a (ψ (S.map (backFace q (0 + q)).op s)) = _
  rw [map_backFace_self S q (0 + q) (Nat.zero_add q) s]

section Associativity

variable {D : Type*} [AddCommGroup D] [Module R D]
  {AB : Type*} [AddCommGroup AB] [Module R AB] {BC : Type*} [AddCommGroup BC] [Module R BC]

/-- Associativity of the cup product of cochains for pairings of coefficient modules that are
associative together: if `m₂ (m₁ a b) c = m₄ a (m₃ b c)`, then `(φ ⌣ ψ) ⌣ χ` and `φ ⌣ (ψ ⌣ χ)`
agree on every simplex, a `(p + q + r)`-simplex being read as a `(p + (q + r))`-simplex. -/
theorem cochainCup_assoc (m₁ : A →ₗ[R] B →ₗ[R] AB) (m₂ : AB →ₗ[R] C →ₗ[R] D)
    (m₃ : B →ₗ[R] C →ₗ[R] BC) (m₄ : A →ₗ[R] BC →ₗ[R] D)
    (hm : ∀ a b c, m₂ (m₁ a b) c = m₄ a (m₃ b c)) (p q r : ℕ)
    (φ : S _⦋p⦌ → A) (ψ : S _⦋q⦌ → B) (χ : S _⦋r⦌ → C) (s : S _⦋p + q + r⦌) :
    cochainCup m₂ (p + q) r (cochainCup m₁ p q φ ψ) χ s =
      cochainCup m₄ p (q + r) φ (cochainCup m₃ q r ψ χ)
        (cast (congrArg (fun k => S _⦋k⦌) (Nat.add_assoc p q r)) s) := by
  have key : ∀ (n : ℕ) (h : p + q + r = n) (t : S _⦋p + q + r⦌),
      m₂ (m₁ (φ (S.map (frontFace p (p + q)).op (S.map (frontFace (p + q) (p + q + r)).op t)))
            (ψ (S.map (backFace q (p + q)).op (S.map (frontFace (p + q) (p + q + r)).op t))))
          (χ (S.map (backFace r (p + q + r)).op t)) =
        m₄ (φ (S.map (frontFace p n).op (cast (congrArg (fun k => S _⦋k⦌) h) t)))
          (m₃ (ψ (S.map (frontFace q (q + r)).op
                (S.map (backFace (q + r) n).op (cast (congrArg (fun k => S _⦋k⦌) h) t))))
            (χ (S.map (backFace r (q + r)).op
                (S.map (backFace (q + r) n).op (cast (congrArg (fun k => S _⦋k⦌) h) t))))) := by
    intro n h t
    subst h
    have e1 : frontFace p (p + q) ≫ frontFace (p + q) (p + q + r) =
        frontFace p (p + q + r) := by
      refine simplexHom_ext_val _ _ fun i => ?_
      show min (min i.val (p + q)) (p + q + r) = min i.val (p + q + r)
      have : i.val < p + 1 := i.isLt
      omega
    have e2 : backFace q (p + q) ≫ frontFace (p + q) (p + q + r) =
        frontFace q (q + r) ≫ backFace (q + r) (p + q + r) := by
      refine simplexHom_ext_val _ _ fun i => ?_
      show min (p + q - (q - i.val)) (p + q + r) = p + q + r - (q + r - min i.val (q + r))
      have : i.val < q + 1 := i.isLt
      omega
    have e3 : backFace r (q + r) ≫ backFace (q + r) (p + q + r) =
        backFace r (p + q + r) := by
      refine simplexHom_ext_val _ _ fun i => ?_
      show p + q + r - (q + r - (q + r - (r - i.val))) = p + q + r - (r - i.val)
      have : i.val < r + 1 := i.isLt
      omega
    show m₂ (m₁ (φ (S.map (frontFace p (p + q)).op (S.map (frontFace (p + q) (p + q + r)).op t)))
          (ψ (S.map (backFace q (p + q)).op (S.map (frontFace (p + q) (p + q + r)).op t))))
        (χ (S.map (backFace r (p + q + r)).op t)) =
      m₄ (φ (S.map (frontFace p (p + q + r)).op t))
        (m₃ (ψ (S.map (frontFace q (q + r)).op (S.map (backFace (q + r) (p + q + r)).op t)))
          (χ (S.map (backFace r (q + r)).op (S.map (backFace (q + r) (p + q + r)).op t))))
    rw [sset_map_map, sset_map_map, sset_map_map, sset_map_map, e1, e2, e3, hm]
  exact key (p + (q + r)) (Nat.add_assoc p q r) s

end Associativity

end General

section Singular

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The coboundary of a singular cochain, as a function: the alternating sum over the faces. -/
theorem singularCoboundary_eq (n : ℕ) (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) :
    singularCoboundary R X A n φ = fun σ =>
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) :=
  rfl

/-- The singular coboundary operator squares to zero. -/
theorem singularCoboundary_comp (n : ℕ) :
    singularCoboundary R X A (n + 1) ∘ₗ singularCoboundary R X A n = 0 :=
  LinearMap.ext fun φ => singularCoboundary_singularCoboundary n φ

/-- In degree zero only the zero cochain is a singular coboundary. -/
theorem mem_singularCoboundaries_zero {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → A} :
    φ ∈ singularCoboundariesB R X A 0 ↔ φ = 0 :=
  Iff.rfl

/-- Every singular coboundary is a cocycle. -/
theorem singularCoboundaries_le_singularCocycles (n : ℕ) :
    singularCoboundariesB R X A n ≤ singularCocyclesB R X A n := by
  cases n with
  | zero =>
    intro φ hφ
    rw [mem_singularCoboundaries_zero.mp hφ]
    exact Submodule.zero_mem _
  | succ n =>
    rintro φ ⟨χ, rfl⟩
    exact singularCoboundary_singularCoboundary n χ

/-- A cup product of singular cochains landing in a degree that is a successor, with first factor
a coboundary and second factor a cocycle, is a coboundary. -/
theorem cochainCupAux_singularCoboundary_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (χ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hψ : ψ ∈ singularCocyclesB R X B q) (N : ℕ)
    (hN : N = p + q + 1) :
    cochainCupAux m (p + 1) q N (singularCoboundary R X A p χ) ψ ∈
      singularCoboundariesB R X C N := by
  subst hN
  rw [mem_singularCocycles] at hψ
  refine mem_singularCoboundaries_succ.mpr ⟨cochainCupAux m p q (p + q) χ ψ, ?_⟩
  rw [singularCoboundary_cochainCupAux, hψ]
  simp

/-- The cup product of a singular coboundary and a singular cocycle is a coboundary. -/
theorem cochainCup_mem_singularCoboundaries_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCoboundariesB R X A p)
    (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCoboundariesB R X C (p + q) := by
  cases p with
  | zero =>
    rw [mem_singularCoboundaries_zero.mp hφ]
    simp
  | succ p =>
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hφ
    exact cochainCupAux_singularCoboundary_left m χ hψ _ (Nat.add_right_comm _ _ _)

/-- The cup product of a singular cocycle and a singular coboundary is a coboundary. -/
theorem cochainCup_mem_singularCoboundaries_right (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A}
    {ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B} (hφ : φ ∈ singularCocyclesB R X A p)
    (hψ : ψ ∈ singularCoboundariesB R X B q) :
    cochainCup m p q φ ψ ∈ singularCoboundariesB R X C (p + q) := by
  cases q with
  | zero =>
    rw [mem_singularCoboundaries_zero.mp hψ]
    simp
  | succ q =>
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hψ
    rw [mem_singularCocycles] at hφ
    refine mem_singularCoboundaries_succ.mpr
      ⟨(-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ, ?_⟩
    show singularCoboundary R X C (p + q) ((-1 : ℤ) ^ p • cochainCupAux m p q (p + q) φ χ) =
      cochainCupAux m p (q + 1) (p + q + 1) φ (singularCoboundary R X B q χ)
    rw [map_zsmul, singularCoboundary_cochainCupAux, hφ, smul_add, smul_smul, ← pow_add,
      ← two_mul, pow_mul]
    simp

end Singular

end AlgebraicTopology
