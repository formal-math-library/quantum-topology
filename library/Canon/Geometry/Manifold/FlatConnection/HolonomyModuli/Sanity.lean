import Canon.Geometry.Manifold.FlatConnection.HolonomyModuli
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FlatTorusHolonomy
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the moduli space of flat connections through holonomies
-/

namespace FlatConnection.HolonomyModuliSanity

open Manifold

section General

variable {X : Type*} [TopologicalSpace X] {x y : X} {G : Type*} [Group G]

/-- Two holonomies give the same point of the moduli space exactly when they are conjugate by one
element of `G`: the gauge equivalence is already an equivalence relation. -/
theorem mk_eq_mk_iff (ρ ρ' : FundamentalGroup X x →* G) :
    (Quot.mk _ ρ : HolonomyModuli X x G) = Quot.mk _ ρ' ↔
      ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ := by
  have hE : Equivalence fun ρ ρ' : FundamentalGroup X x →* G =>
      ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ := by
    refine ⟨fun ρ => ⟨1, by ext γ; simp⟩, ?_, ?_⟩
    · rintro ρ ρ' ⟨g, rfl⟩
      exact ⟨g⁻¹, by ext γ; simp [mul_assoc]⟩
    · rintro ρ ρ' ρ'' ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨k * g, by ext γ; simp [mul_assoc]⟩
  constructor
  · intro h
    refine hE.eqvGen_iff.1 (((Quot.eq (r := HolonomyModuli.Rel X x G)).1 h).mono ?_)
    rintro a b ⟨g, hg⟩
    exact ⟨g, MonoidHom.ext fun γ => by simpa using hg γ⟩
  · rintro ⟨g, rfl⟩
    exact Quot.sound ⟨g, fun γ => by simp⟩

/-- A gauge transformation conjugates the holonomy and does not move its point. -/
theorem mk_conj (ρ : FundamentalGroup X x →* G) (g : G) :
    (Quot.mk _ ((MulAut.conj g).toMonoidHom.comp ρ) : HolonomyModuli X x G) = Quot.mk _ ρ :=
  ((mk_eq_mk_iff ρ _).2 ⟨g, rfl⟩).symm

/-- For a commutative gauge group nothing is identified: the moduli space is the set of the
holonomies. -/
theorem mk_injective_of_comm {A : Type*} [CommGroup A] :
    Function.Injective (Quot.mk _ : (FundamentalGroup X x →* A) → HolonomyModuli X x A) := by
  intro ρ ρ' h
  obtain ⟨g, rfl⟩ := (mk_eq_mk_iff ρ ρ').1 h
  ext γ
  simp

/-- The value of a class function of `G` on the holonomy along a loop (a Wilson loop, such as the
trace in a representation) is a function on the moduli space. -/
theorem exists_wilsonLoop {α : Type*} (χ : G → α) (hχ : ∀ g h, χ (g * h * g⁻¹) = χ h)
    (γ : FundamentalGroup X x) :
    ∃ W : HolonomyModuli X x G → α, ∀ ρ : FundamentalGroup X x →* G, W (Quot.mk _ ρ) = χ (ρ γ) :=
  ⟨Quot.lift (fun ρ => χ (ρ γ)) (by
    rintro ρ ρ' ⟨g, hg⟩
    rw [hg γ, hχ]), fun _ => rfl⟩

/-- On a simply connected space, such as the sphere, every flat connection is trivial: the moduli
space is one point. -/
theorem nonempty_unique_of_simplyConnected [SimplyConnectedSpace X] :
    Nonempty (Unique (HolonomyModuli X x G)) := by
  refine ⟨⟨⟨Quot.mk _ 1⟩, fun a => ?_⟩⟩
  induction a using Quot.ind with
  | _ ρ =>
    refine congrArg _ (MonoidHom.ext fun γ => ?_)
    rw [Subsingleton.elim γ 1, map_one, map_one]

/-- The base point does not matter: moving the holonomies along a path from `x` to `y` is a
bijection between the moduli spaces at `y` and at `x`. -/
theorem exists_equiv_of_path (p : Path x y) :
    ∃ e : HolonomyModuli X y G ≃ HolonomyModuli X x G, ∀ ρ : FundamentalGroup X y →* G,
      e (Quot.mk _ ρ) =
        Quot.mk _ (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) := by
  refine ⟨Quot.congr (FundamentalGroup.fundamentalGroupMulEquivOfPath p).monoidHomCongrLeftEquiv.symm
    ?_, fun ρ => rfl⟩
  intro ρ ρ'
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, fun γ => hg _⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, fun γ => ?_⟩
    have := hg ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm γ)
    simpa using this

/-- The bijection between the moduli spaces at two base points does not depend on the path that
moves the holonomies. -/
theorem mk_comp_mulEquivOfPath_eq (p q : Path x y) (ρ : FundamentalGroup X y →* G) :
    (Quot.mk _ (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) :
        HolonomyModuli X x G) =
      Quot.mk _ (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom) := by
  have hq : FundamentalGroup.fundamentalGroupMulEquivOfPath q =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans (p.symm.trans q)) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath_congr (Quotient.exact
      (Path.Homotopic.Quotient.trans_symm_trans (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk q)).symm)
  refine Quot.sound ⟨ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.symm.trans q))),
    fun γ => ?_⟩
  change ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath q γ) =
    _ * ρ (FundamentalGroup.fundamentalGroupMulEquivOfPath p γ) * _
  rw [hq, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul, map_mul,
    map_inv]

end General

section Torus

open FlatTorus

variable {G : Type*} [Group G]

/-- On the torus `ℝ² / ℤ²`, which bounds the solid torus, a flat connection is determined up to
gauge by its holonomies around the two coordinate circles, up to simultaneous conjugation. -/
theorem torus_mk_eq_mk_iff (ρ ρ' : FundamentalGroup (FlatTorus 2) 0 →* G) :
    (Quot.mk _ ρ : HolonomyModuli (FlatTorus 2) 0 G) = Quot.mk _ ρ' ↔
      ∃ g : G, ρ' (coordClass 0) = g * ρ (coordClass 0) * g⁻¹ ∧
        ρ' (coordClass 1) = g * ρ (coordClass 1) * g⁻¹ := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, by simp, by simp⟩
  · rintro ⟨g, h0, h1⟩
    exact ⟨g, monoidHom_ext_coordClass (by simpa using h0) (by simpa using h1)⟩

/-- The flat connections on the torus with the commuting holonomies `(a, b)` and `(a', b')` are
the same point exactly when one element of `G` conjugates `a` to `a'` and `b` to `b'`. -/
theorem torus_mk_pairHom_eq_iff (a b a' b' : G) (h : a * b = b * a) (h' : a' * b' = b' * a') :
    (Quot.mk _ (pairHom a b h) : HolonomyModuli (FlatTorus 2) 0 G) = Quot.mk _ (pairHom a' b' h') ↔
      ∃ g : G, a' = g * a * g⁻¹ ∧ b' = g * b * g⁻¹ := by
  rw [torus_mk_eq_mk_iff]
  simp

/-- Every point of the moduli space of the torus is given by a pair of commuting holonomies. -/
theorem torus_exists_pairHom (z : HolonomyModuli (FlatTorus 2) 0 G) :
    ∃ (a b : G) (h : a * b = b * a), z = Quot.mk _ (pairHom a b h) := by
  induction z using Quot.ind with
  | _ ρ =>
    obtain ⟨h, e⟩ := eq_pairHom ρ
    exact ⟨_, _, h, congrArg _ e⟩

/-- For the symmetric group on three letters, the transpositions `(0 1)` and `(1 2)` as the
holonomy around the first circle, with trivial holonomy around the second, give the same point,
as they are conjugate; the holonomy `(0 1)` around the first circle and around the second circle
give different points. -/
theorem torus_perm_three :
    (Quot.mk _ (pairHom (Equiv.swap (0 : Fin 3) 1) 1 (Commute.one_right _).eq) :
        HolonomyModuli (FlatTorus 2) 0 (Equiv.Perm (Fin 3))) =
      Quot.mk _ (pairHom (Equiv.swap (1 : Fin 3) 2) 1 (Commute.one_right _).eq) ∧
    (Quot.mk _ (pairHom (Equiv.swap (0 : Fin 3) 1) 1 (Commute.one_right _).eq) :
        HolonomyModuli (FlatTorus 2) 0 (Equiv.Perm (Fin 3))) ≠
      Quot.mk _ (pairHom 1 (Equiv.swap (0 : Fin 3) 1) (Commute.one_left _).eq) := by
  constructor
  · rw [torus_mk_pairHom_eq_iff]
    decide
  · rw [Ne, torus_mk_pairHom_eq_iff]
    decide

/-- The double transposition `(0 1)(2 3)` in the alternating group on four letters. -/
def kleinX : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The double transposition `(0 2)(1 3)` in the alternating group on four letters. -/
def kleinY : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The two double transpositions commute. -/
theorem kleinX_mul_kleinY : kleinX * kleinY = kleinY * kleinX := by decide

/-- An even power of an involution is the identity. -/
theorem zpow_of_even {a : G} (ha : a * a = 1) {n : ℤ} (hn : Even n) : a ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, zpow_mul, zpow_two, ha, one_zpow]

/-- An odd power of an involution is the involution. -/
theorem zpow_of_odd {a : G} (ha : a * a = 1) {n : ℤ} (hn : Odd n) : a ^ n = a := by
  obtain ⟨k, rfl⟩ := hn
  rw [zpow_add, zpow_mul, zpow_two, ha, one_zpow, one_mul, zpow_one]

/-- The conjugation must be by one element for all loops. For the alternating group on four
letters and the commuting double transpositions `x = (0 1)(2 3)` and `y = (0 2)(1 3)`, the
holonomies `(x, y)` and `(y, x)` take conjugate values on every loop, but they are different
points of the moduli space: no even permutation exchanges `x` and `y`. -/
theorem torus_alternatingGroup_four_ne :
    (∀ γ : FundamentalGroup (FlatTorus 2) 0, ∃ g : alternatingGroup (Fin 4),
        pairHom kleinY kleinX kleinX_mul_kleinY.symm γ =
          g * pairHom kleinX kleinY kleinX_mul_kleinY γ * g⁻¹) ∧
      (Quot.mk _ (pairHom kleinX kleinY kleinX_mul_kleinY) :
          HolonomyModuli (FlatTorus 2) 0 (alternatingGroup (Fin 4))) ≠
        Quot.mk _ (pairHom kleinY kleinX kleinX_mul_kleinY.symm) := by
  constructor
  · intro γ
    rw [pairHom_apply, pairHom_apply]
    have hX : kleinX * kleinX = 1 := by decide
    have hY : kleinY * kleinY = 1 := by decide
    rcases Int.even_or_odd (Multiplicative.toAdd (windingEquiv 2 γ 0)) with h0 | h0 <;>
      rcases Int.even_or_odd (Multiplicative.toAdd (windingEquiv 2 γ 1)) with h1 | h1
    · rw [zpow_of_even hX h0, zpow_of_even hY h0, zpow_of_even hX h1, zpow_of_even hY h1]
      exact ⟨1, by simp⟩
    · rw [zpow_of_even hX h0, zpow_of_even hY h0, zpow_of_odd hX h1, zpow_of_odd hY h1]
      obtain ⟨g, hg⟩ : ∃ g : alternatingGroup (Fin 4), kleinX = g * kleinY * g⁻¹ := by decide
      exact ⟨g, by simpa using hg⟩
    · rw [zpow_of_odd hX h0, zpow_of_odd hY h0, zpow_of_even hX h1, zpow_of_even hY h1]
      obtain ⟨g, hg⟩ : ∃ g : alternatingGroup (Fin 4), kleinY = g * kleinX * g⁻¹ := by decide
      exact ⟨g, by simpa using hg⟩
    · rw [zpow_of_odd hX h0, zpow_of_odd hY h0, zpow_of_odd hX h1, zpow_of_odd hY h1]
      exact ⟨1, by simpa using kleinX_mul_kleinY.symm⟩
  · rw [Ne, torus_mk_pairHom_eq_iff]
    decide

/-- Simultaneous conjugacy of the pairs of commuting permutations of three letters. -/
def pairSetoid :
    Setoid {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} where
  r p q := ∃ g : Equiv.Perm (Fin 3), q.1.1 = g * p.1.1 * g⁻¹ ∧ q.1.2 = g * p.1.2 * g⁻¹
  iseqv := by
    refine ⟨fun p => ⟨1, by simp, by simp⟩, ?_, ?_⟩
    · rintro p q ⟨g, h1, h2⟩
      exact ⟨g⁻¹, by rw [h1]; group, by rw [h2]; group⟩
    · rintro p q r ⟨g, h1, h2⟩ ⟨k, h3, h4⟩
      exact ⟨k * g, by rw [h3, h1]; group, by rw [h4, h2]; group⟩

/-- The eighteen pairs of commuting permutations of three letters fall into eight classes
of simultaneous conjugacy. -/
theorem card_quotient_pairSetoid : Nat.card (Quotient pairSetoid) = 8 := by
  have h : @Fintype.card (Quotient pairSetoid) (@Quotient.fintype _ _ pairSetoid fun p q =>
      inferInstanceAs (Decidable (∃ g : Equiv.Perm (Fin 3),
        q.1.1 = g * p.1.1 * g⁻¹ ∧ q.1.2 = g * p.1.2 * g⁻¹))) = 8 := by
    decide
  rw [← h]
  exact @Nat.card_eq_fintype_card _ (_)

/-- For the symmetric group on three letters the torus has exactly eight flat connections up to
gauge, while there are eighteen holonomies. -/
theorem torus_card_perm_three :
    Nat.card (HolonomyModuli (FlatTorus 2) 0 (Equiv.Perm (Fin 3))) = 8 := by
  let f : Quotient pairSetoid → HolonomyModuli (FlatTorus 2) 0 (Equiv.Perm (Fin 3)) :=
    Quotient.lift (fun p => Quot.mk _ (pairHom p.1.1 p.1.2 p.2))
      fun p q h => (torus_mk_pairHom_eq_iff _ _ _ _ _ _).2 h
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
      exact fun h => Quotient.sound ((torus_mk_pairHom_eq_iff _ _ _ _ _ _).1 h)
    · intro z
      obtain ⟨a, b, h, rfl⟩ := torus_exists_pairHom z
      exact ⟨Quotient.mk _ ⟨(a, b), h⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), card_quotient_pairSetoid]

end Torus

section SLTwo

open FlatTorus Matrix

/-- The diagonal matrix with the entries `z` and `z⁻¹` in `SL(2, ℂ)`. -/
def diagSL (z : ℂˣ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(z : ℂ), 0; 0, ((z⁻¹ : ℂˣ) : ℂ)], by simp [Matrix.det_fin_two_of]⟩

/-- The diagonal matrices commute. -/
theorem diagSL_mul_comm (m l : ℂˣ) : diagSL m * diagSL l = diagSL l * diagSL m := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The first row of the equation `diag(z', z'⁻¹) g = g diag(z, z⁻¹)`. -/
theorem diagSL_mul_entries (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (z z' : ℂˣ)
    (h : diagSL z' * g = g * diagSL z) :
    (z' : ℂ) * g.1 0 0 = g.1 0 0 * z ∧ (z' : ℂ) * g.1 0 1 = g.1 0 1 * ((z⁻¹ : ℂˣ) : ℂ) := by
  have h' := congrArg Subtype.val h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h'
  have a := congrFun (congrFun h' 0) 0
  have b := congrFun (congrFun h' 0) 1
  simp only [diagSL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
    add_zero, zero_add] at a b
  exact ⟨a, b⟩

/-- The matrix of `SL(2, ℂ)` that represents the nontrivial element of the Weyl group. -/
def weylSL : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- The conjugation by `weylSL` exchanges the two eigenvalues. -/
theorem diagSL_inv (z : ℂˣ) : diagSL z⁻¹ = weylSL * diagSL z * weylSL⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, weylSL, Matrix.mul_apply, Fin.sum_univ_two]

/-- The source's case, the torus with the complex gauge group `SL(2, ℂ)`: the flat connections
whose holonomies around the two circles are diagonal with the eigenvalues `(m, m⁻¹)` and
`(l, l⁻¹)` form the quotient of `ℂˣ × ℂˣ` by the involution `(m, l) ↦ (m⁻¹, l⁻¹)` of the Weyl
group. -/
theorem torus_diagSL_eq_iff (m l m' l' : ℂˣ) :
    (Quot.mk _ (pairHom (diagSL m) (diagSL l) (diagSL_mul_comm m l)) :
        HolonomyModuli (FlatTorus 2) 0 (Matrix.SpecialLinearGroup (Fin 2) ℂ)) =
      Quot.mk _ (pairHom (diagSL m') (diagSL l') (diagSL_mul_comm m' l')) ↔
    (m' = m ∧ l' = l) ∨ (m' = m⁻¹ ∧ l' = l⁻¹) := by
  rw [torus_mk_pairHom_eq_iff]
  constructor
  · rintro ⟨g, hm, hl⟩
    obtain ⟨m00, m01⟩ := diagSL_mul_entries g m m' (by rw [hm]; group)
    obtain ⟨l00, l01⟩ := diagSL_mul_entries g l l' (by rw [hl]; group)
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have := g.2
      rwa [Matrix.det_fin_two] at this
    by_cases h00 : g.1 0 0 = 0
    · have h01 : g.1 0 1 ≠ 0 := by
        intro h
        rw [h00, h] at hdet
        simp at hdet
      refine Or.inr ⟨Units.ext ?_, Units.ext ?_⟩
      · exact mul_right_cancel₀ h01 (m01.trans (mul_comm _ _))
      · exact mul_right_cancel₀ h01 (l01.trans (mul_comm _ _))
    · refine Or.inl ⟨Units.ext ?_, Units.ext ?_⟩
      · exact mul_right_cancel₀ h00 (m00.trans (mul_comm _ _))
      · exact mul_right_cancel₀ h00 (l00.trans (mul_comm _ _))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨weylSL, diagSL_inv m, diagSL_inv l⟩

end SLTwo

section GenusOne

open FlatTorus

variable {G : Type*} [Group G]

/-- A family on the two standard generators of the genus-one surface group lies in the
relator variety exactly when its two values commute. -/
theorem mem_wordVariety_one_iff (σ : Fin 1 × Fin 2 → G) :
    σ ∈ wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk (1 : G)) ↔
      σ (0, 0) * σ (0, 1) = σ (0, 1) * σ (0, 0) := by
  change ConjClasses.mk (FreeGroup.lift σ (FreeGroup.mk (surfaceWord 1))) = ConjClasses.mk 1 ↔ _
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  have hw : surfaceWord 1 = [((0, 0), true), ((0, 1), true), ((0, 0), false), ((0, 1), false)] := by
    decide
  rw [hw, FreeGroup.lift_mk]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
    mul_one]
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-- On the torus, the surface of genus one, the moduli space is the one built from the standard
presentation of the surface group, `FlatConnection.PrescribedHolonomyModuli 1 G` at the class of
the identity: a pair of commuting elements up to simultaneous conjugation goes to the flat
connection with these holonomies around the two coordinate circles. -/
theorem exists_equiv_moduliSpace_one :
    ∃ e : PrescribedHolonomyModuli 1 G (ConjClasses.mk 1) ≃ HolonomyModuli (FlatTorus 2) 0 G,
      ∀ (σ : wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk (1 : G)))
        (ρ : FundamentalGroup (FlatTorus 2) 0 →* G),
        ρ (coordClass 0) = σ.1 (0, 0) → ρ (coordClass 1) = σ.1 (0, 1) →
          e (Quotient.mk _ σ) = Quot.mk _ ρ := by
  let f : PrescribedHolonomyModuli 1 G (ConjClasses.mk 1) → HolonomyModuli (FlatTorus 2) 0 G :=
    Quotient.lift (fun σ : wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk (1 : G)) =>
      (Quot.mk _ (pairHom (σ.1 (0, 0)) (σ.1 (0, 1)) ((mem_wordVariety_one_iff σ.1).1 σ.2)) :
        HolonomyModuli (FlatTorus 2) 0 G)) (by
      rintro σ σ' ⟨k, hk⟩
      refine ((torus_mk_pairHom_eq_iff _ _ _ _ _ _).2 ⟨ConjAct.ofConjAct k, ?_, ?_⟩).symm
      · rw [← ConjAct.smul_def]
        exact congrArg (fun τ : wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk (1 : G)) =>
          τ.1 (0, 0)) hk.symm
      · rw [← ConjAct.smul_def]
        exact congrArg (fun τ : wordVariety (FreeGroup.mk (surfaceWord 1)) (ConjClasses.mk (1 : G)) =>
          τ.1 (0, 1)) hk.symm)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ σ =>
      induction b using Quotient.inductionOn with
      | _ σ' =>
      intro h
      obtain ⟨g, h0, h1⟩ := (torus_mk_pairHom_eq_iff _ _ _ _ _ _).1 h
      refine Quotient.sound ⟨ConjAct.toConjAct g⁻¹, Subtype.ext (funext fun i => ?_)⟩
      obtain ⟨i, j⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change ConjAct.toConjAct g⁻¹ • σ'.1 (0, j) = σ.1 (0, j)
      rw [ConjAct.toConjAct_smul, inv_inv]
      fin_cases j
      · change g⁻¹ * σ'.1 (0, 0) * g = σ.1 (0, 0)
        rw [h0]
        group
      · change g⁻¹ * σ'.1 (0, 1) * g = σ.1 (0, 1)
        rw [h1]
        group
    · intro z
      obtain ⟨a, b, h, rfl⟩ := torus_exists_pairHom z
      exact ⟨Quotient.mk _ ⟨fun i => if i.2 = 0 then a else b,
        (mem_wordVariety_one_iff _).2 h⟩, rfl⟩
  refine ⟨Equiv.ofBijective f hf, fun σ ρ h0 h1 => ?_⟩
  change Quot.mk _ (pairHom (σ.1 (0, 0)) (σ.1 (0, 1)) _) = Quot.mk _ ρ
  refine congrArg _ (monoidHom_ext_coordClass ?_ ?_)
  · rw [pairHom_coordClass_zero, h0]
  · rw [pairHom_coordClass_one, h1]

end GenusOne

end FlatConnection.HolonomyModuliSanity
