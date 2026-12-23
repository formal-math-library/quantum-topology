/-
Tests for the flavours of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.BigonDifferential
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.HeegaardFloer.ShearedBigon
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Mathlib.Tactic

/-!
# Tests for `HeegaardFloer.floerHomology`

* The levels of the four flavours, and the action of `U` on them: on `+` the class `[x, 0]` is
  killed and `[x, i + 1]` goes to `[x, i]`, on hat everything is killed, on `-` and `∞` it is
  injective.
* A complex with one arrow from `x` to `y` which passes the basepoint once: in `HF⁺` the class of
  `[x, 0]` survives and every `[y, j]` is a boundary, in `HF⁻` the class of `[y, -1]` survives
  and `[y, -2]` is a boundary, in the hat flavour both generators survive.  An arrow that avoids
  the basepoint leaves nothing in any flavour.
* The bigon between the real axis and the punctured unit circle realises both arrows, according
  to the position of the basepoint.  With the basepoint inside, the class of `[x, 0]` in `HF⁺` is
  not zero for the corner `x` at which it starts: in the dual complex it would be a boundary.
* The two short exact sequences of complexes: `0 → CF⁻ → CF^∞ → CF⁺ → 0`, and
  `0 → CF-hat → CF⁺ → CF⁺ → 0` with `U` as the second map.
* The hat flavour is the hat homology of the diagram.
* A bigon with the corners `3π / 4` and `π / 4`, the image of the bigon under a shear, counts as
  the bigon does: this fixes the sign and the size of the corner term of the Maslov index.
* For two crossing families of closed curves every class of disks has exactly one Maslov index
  and, off the curves, at most one multiplicity: the conditions that select the counted classes
  say that the index is one and the multiplicity at the basepoint the given one.
* The homology sequences of the two short exact sequences: `HF⁺` vanishes exactly when `ĤF` does,
  the kernel and image of a large power of `U` are those of the maps to and from `HF^∞` (Lemma 4.6
  of the source), and so the two reduced groups are isomorphic and finite (Proposition 4.8).
* The 3-sphere, from its standard diagram of genus one and the symmetric product of the torus:
  each flavour has one class on each of its levels, moved down by `U`; so hat is the field with
  two elements and `-` is free of rank one over the polynomials in `U`.
-/

namespace HeegaardFloer

open scoped Manifold ContDiff Polynomial
open Polynomial

namespace FlavourSanity

section Homology

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {U δ : Module.End R M}

/-- A polynomial in `U` acts on an element of the module as the endomorphism it defines. -/
theorem of_symm_smul (P : R[X]) (v : M) :
    (Module.AEval'.of U).symm (P • Module.AEval'.of U v) = aeval U P v := by
  simp [Module.AEval'.of]

/-- When `U` is a chain map the cycles are the kernel of the differential. -/
theorem mem_stableCycles_iff (h : U * δ = δ * U) (v : M) :
    Module.AEval'.of U v ∈ stableCycles U δ ↔ δ v = 0 := by
  constructor
  · intro hv
    have := hv 1
    rwa [of_symm_smul, map_one] at this
  · intro hv P
    rw [of_symm_smul]
    have hc : Commute (aeval U P) δ := by
      induction P using Polynomial.induction_on with
      | C r =>
        rw [aeval_C]
        exact Algebra.commute_algebraMap_left r δ
      | add p q hp hq =>
        rw [map_add]
        exact hp.add_left hq
      | monomial n r _ =>
        rw [map_mul, aeval_C, map_pow, aeval_X]
        exact (Algebra.commute_algebraMap_left r δ).mul_left ((show Commute U δ from h).pow_left _)
    have := congrArg (fun f : Module.End R M => f v) hc.eq
    simp only [Module.End.mul_apply, hv, map_zero] at this
    exact this.symm

/-- When `U` is a chain map the boundaries are the image of the differential. -/
theorem mem_span_iff (h : U * δ = δ * U) (v : M) :
    Module.AEval'.of U v ∈
        Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)) ↔
      v ∈ LinearMap.range δ := by
  refine ⟨fun hv => ?_, fun hv => Submodule.subset_span ⟨v, hv, rfl⟩⟩
  suffices ∀ a ∈ Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M)),
      (Module.AEval'.of U).symm a ∈ LinearMap.range δ by simpa using this _ hv
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    simpa using hu
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul P x _ hx =>
    revert hx
    generalize hy : x = y
    clear hy
    induction P using Polynomial.induction_on generalizing y with
    | C r =>
      intro hx
      rw [Module.AEval.C_smul, map_smul]
      exact Submodule.smul_mem _ _ hx
    | add p q hp hq =>
      intro hx
      rw [add_smul, map_add]
      exact add_mem (hp y hx) (hq y hx)
    | monomial n r ih =>
      intro hx
      rw [pow_succ, ← mul_assoc, mul_smul]
      refine ih _ ?_
      rw [Module.AEval.of_symm_X_smul]
      obtain ⟨u, hu⟩ := hx
      exact ⟨U u, by rw [← Module.End.mul_apply, ← h, Module.End.mul_apply, hu]; rfl⟩

/-- The class of a cycle. -/
noncomputable def cls (h : U * δ = δ * U) (v : M) (hv : δ v = 0) :
    polynomialHomology U δ :=
  Submodule.Quotient.mk ⟨Module.AEval'.of U v, (mem_stableCycles_iff h v).2 hv⟩

/-- A class vanishes exactly when it is a boundary. -/
theorem cls_eq_zero_iff (h : U * δ = δ * U) (v : M) (hv : δ v = 0) :
    cls h v hv = 0 ↔ v ∈ LinearMap.range δ := by
  rw [← mem_span_iff h]
  exact Submodule.Quotient.mk_eq_zero _

/-- The variable acts on classes as `U`. -/
theorem X_smul_cls (h : U * δ = δ * U) (v : M) (hv : δ v = 0) (hUv : δ (U v) = 0) :
    (Polynomial.X : R[X]) • cls h v hv = cls h (U v) hUv :=
  congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_smul_of _ _))

/-- The homology vanishes exactly when every cycle is a boundary. -/
theorem subsingleton_iff (h : U * δ = δ * U) :
    Subsingleton (polynomialHomology U δ) ↔ LinearMap.ker δ ≤ LinearMap.range δ := by
  constructor
  · intro hs v hv
    exact (cls_eq_zero_iff h v hv).1 (Subsingleton.elim _ _)
  · intro hle
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    exact (cls_eq_zero_iff h v ((mem_stableCycles_iff h v).1 ha)).2
      (hle ((mem_stableCycles_iff h v).1 ha))

end Homology

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ}

/-- The levels: `0` for hat, the natural numbers for `+`, the negative integers for `-`, all
integers for `∞`. -/
theorem levels_values (i : ℤ) :
    (i ∈ Flavour.hat.levels ↔ i = 0) ∧ (i ∈ Flavour.plus.levels ↔ 0 ≤ i) ∧
      (i ∈ Flavour.minus.levels ↔ i < 0) ∧ i ∈ Flavour.infinity.levels :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, trivial⟩

/-- There are exactly the four flavours, and they are distinct. -/
theorem flavour_four (f : Flavour) :
    (f = .hat ∨ f = .plus ∨ f = .minus ∨ f = .infinity) ∧
      [Flavour.hat, Flavour.plus, Flavour.minus, Flavour.infinity].Pairwise (· ≠ ·) := by
  constructor
  · obtain ⟨L, rfl | rfl | rfl | rfl⟩ := f
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have h : ∀ (f g : Flavour) (i : ℤ), i ∈ f.levels → i ∉ g.levels → f ≠ g :=
      fun f g i hi hi' e => hi' (e ▸ hi)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨(h Flavour.plus .hat 1 ?_ ?_).symm, h _ _ 0 rfl ?_, (h Flavour.infinity .hat 1 trivial ?_).symm⟩,
      ⟨h _ _ 0 ?_ ?_, (h Flavour.infinity .plus (-1) trivial ?_).symm⟩,
      (h Flavour.infinity .minus 0 trivial ?_).symm⟩ <;>
      norm_num [Flavour.hat, Flavour.plus, Flavour.minus]

/-- `U` lowers the level by one. -/
theorem lowerLevel_single (x : G) (i : L) (j : L) (hj : (j : ℤ) = (i : ℤ) - 1) :
    lowerLevel R G L (Finsupp.single (x, i) 1) = Finsupp.single (x, j) 1 := by
  have h : (i : ℤ) - 1 ∈ L := hj ▸ j.2
  simp only [lowerLevel, Finsupp.linearCombination_single, one_smul, dif_pos h]
  exact congrArg (fun k => Finsupp.single (x, k) (1 : R)) (Subtype.ext hj.symm)

/-- `U` kills the generators at a level whose predecessor is no level. -/
theorem lowerLevel_single_eq_zero (x : G) (i : L) (h : (i : ℤ) - 1 ∉ L) (r : R) :
    lowerLevel R G L (Finsupp.single (x, i) r) = 0 := by
  simp only [lowerLevel, Finsupp.linearCombination_single, dif_neg h, smul_zero]

/-- The zero differential. -/
theorem levelDifferential_zero : levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) L = 0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp [levelDifferential]

/-- On the hat flavour `U` is zero, as the source declares. -/
theorem lowerLevel_hat : lowerLevel R G Flavour.hat.levels = 0 := by
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => ?_
  rw [lowerLevel_single_eq_zero x i (fun h => ?_) r, LinearMap.zero_apply]
  have h₀ : (i : ℤ) = 0 := i.2
  have h₁ : (i : ℤ) - 1 = 0 := h
  omega

/-- With zero differential the class `[x, 0]` of `HF⁺` is non-zero and killed by `U`, and `U`
carries `[x, 1]` to it. -/
theorem plus_zero_differential [Nontrivial R] (x : G) :
    ∃ u v : levelHomology (fun (_ _ : G) (_ : ℤ) => (0 : R)) Flavour.plus.levels,
      v ≠ 0 ∧ (Polynomial.X : R[X]) • v = 0 ∧ (Polynomial.X : R[X]) • u = v := by
  let δ := levelDifferential (fun (_ _ : G) (_ : ℤ) => (0 : R)) Flavour.plus.levels
  have hδ : δ = 0 := levelDifferential_zero
  have h : lowerLevel R G Flavour.plus.levels * δ = δ * lowerLevel R G Flavour.plus.levels := by
    rw [hδ, mul_zero, zero_mul]
  have hc : ∀ w, δ w = 0 := fun w => by rw [hδ]; rfl
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let i₁ : Flavour.plus.levels := ⟨1, zero_le_one' ℤ⟩
  refine ⟨cls h (Finsupp.single (x, i₁) 1) (hc _), cls h (Finsupp.single (x, i₀) 1) (hc _),
    fun hv => ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (cls_eq_zero_iff h _ (hc _)).1 hv
    rw [hc] at hw
    exact Finsupp.single_ne_zero.2 one_ne_zero hw.symm
  · refine (X_smul_cls h _ (hc _) (hc _)).trans ((cls_eq_zero_iff h _ _).2 ?_)
    rw [lowerLevel_single_eq_zero _ _ (show (0 : ℤ) - 1 ∉ Set.Ici (0 : ℤ) by norm_num)]
    exact zero_mem _
  · refine (X_smul_cls h _ (hc _) (hc _)).trans ?_
    congr 1
    exact lowerLevel_single x i₁ i₀ (by norm_num [i₀, i₁])

/-- `U` is bijective on the `∞` flavour. -/
theorem lowerLevel_infinity_bijective :
    Function.Bijective (lowerLevel R G Flavour.infinity.levels) := by
  let e : G × Flavour.infinity.levels ≃ G × Flavour.infinity.levels :=
    { toFun := fun p => (p.1, ⟨(p.2 : ℤ) - 1, trivial⟩)
      invFun := fun p => (p.1, ⟨(p.2 : ℤ) + 1, trivial⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (by simp))
      right_inv := fun p => Prod.ext rfl (Subtype.ext (by simp)) }
  have he : lowerLevel R G Flavour.infinity.levels =
      (Finsupp.domLCongr e : (_ →₀ R) ≃ₗ[R] _).toLinearMap := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have h : (p.2 : ℤ) - 1 ∈ Flavour.infinity.levels := trivial
    simp only [lowerLevel, LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, dif_pos h, LinearEquiv.coe_coe,
      Finsupp.domLCongr_single]
    rfl
  rw [he]
  exact (Finsupp.domLCongr e : (_ →₀ R) ≃ₗ[R] _).bijective

end Levels

section Arrow

variable {R : Type*} [CommRing R] {G : Type*} {x y : G} {n : ℤ} {L : Set ℤ}
  {c : G → G → ℤ → R}

/-- The coefficient `c` is a single arrow from `x` to `y` with the number `n` at the basepoint. -/
def IsArrow (c : G → G → ℤ → R) (x y : G) (n : ℤ) : Prop :=
  ∀ u v k, c u v k ≠ 0 → u = x ∧ v = y ∧ k = n

/-- The differential of an arrow sends `[x, i]` to `[y, i - n]` when that is a level. -/
theorem IsArrow.apply (h : IsArrow c x y n) (hc : c x y n = 1) (i j : L)
    (hj : (j : ℤ) = (i : ℤ) - n) :
    levelDifferential c L (Finsupp.single (x, i) 1) = Finsupp.single (y, j) 1 := by
  simp only [levelDifferential, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ (y, j)]
  · rw [show (i : ℤ) - j = n by omega, hc]
  · intro p hp
    rw [Finsupp.single_eq_zero]
    by_contra hne
    obtain ⟨-, h₁, h₂⟩ := h _ _ _ hne
    exact hp (Prod.ext h₁ (Subtype.ext (show (p.2 : ℤ) = j by omega)))

/-- An arrow from one generator to another through the basepoint sends `[x, 1]` to `[y, 0]`. -/
theorem levelDifferential_single_arrow :
    levelDifferential (fun u v k => if u = false ∧ v = true ∧ k = 1 then (1 : ℤ) else 0)
        ({0, 1} : Set ℤ) (Finsupp.single (false, ⟨1, Or.inr rfl⟩) 1) =
      Finsupp.single (true, ⟨0, Or.inl rfl⟩) 1 :=
  IsArrow.apply (n := 1)
    (fun u v k hne => by split_ifs at hne with hc <;> [exact hc; exact absurd rfl hne])
    (if_pos ⟨rfl, rfl, rfl⟩) _ _ (by norm_num)

/-- The differential of an arrow kills `[x, i]` when `i - n` is no level. -/
theorem IsArrow.apply_eq_zero (h : IsArrow c x y n) (i : L) (hi : (i : ℤ) - n ∉ L) (r : R) :
    levelDifferential c L (Finsupp.single (x, i) r) = 0 := by
  simp only [levelDifferential, Finsupp.linearCombination_single]
  rw [finsum_eq_zero_of_forall_eq_zero, smul_zero]
  intro p
  rw [Finsupp.single_eq_zero]
  by_contra hne
  obtain ⟨-, -, h₂⟩ := h _ _ _ hne
  exact hi (show (i : ℤ) - n ∈ L by rw [show (i : ℤ) - n = p.2 by omega]; exact p.2.2)

/-- The differential of an arrow kills the generators other than `x`. -/
theorem IsArrow.apply_of_ne (h : IsArrow c x y n) {u : G} (hu : u ≠ x) (i : L) (r : R) :
    levelDifferential c L (Finsupp.single (u, i) r) = 0 := by
  simp only [levelDifferential, Finsupp.linearCombination_single]
  rw [finsum_eq_zero_of_forall_eq_zero, smul_zero]
  intro p
  rw [Finsupp.single_eq_zero]
  by_contra hne
  exact hu (h _ _ _ hne).1

/-- An arrow with `n = 0` or `n = 1` commutes with `U`, on any set of levels. -/
theorem IsArrow.comm (h : IsArrow c x y n) (hc : c x y n = 1) (hn : n = 0 ∨ n = 1) :
    lowerLevel R G L * levelDifferential c L = levelDifferential c L * lowerLevel R G L := by
  refine Finsupp.lhom_ext' fun ⟨u, i⟩ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  by_cases hu : u = x
  swap
  · rw [h.apply_of_ne hu, map_zero]
    by_cases hi : (i : ℤ) - 1 ∈ L
    · rw [lowerLevel_single u i ⟨_, hi⟩ rfl, h.apply_of_ne hu]
    · rw [lowerLevel_single_eq_zero u i hi, map_zero]
  subst hu
  rcases hn with rfl | rfl
  · rw [h.apply hc i i (by simp)]
    by_cases hi : (i : ℤ) - 1 ∈ L
    · rw [lowerLevel_single u i ⟨_, hi⟩ rfl, lowerLevel_single y i ⟨_, hi⟩ rfl,
        h.apply hc ⟨_, hi⟩ ⟨_, hi⟩ (by simp)]
    · rw [lowerLevel_single_eq_zero u i hi, lowerLevel_single_eq_zero y i hi, map_zero]
  · by_cases hi : (i : ℤ) - 1 ∈ L
    · rw [h.apply hc i ⟨_, hi⟩ rfl, lowerLevel_single u i ⟨_, hi⟩ rfl]
      by_cases hi' : (i : ℤ) - 1 - 1 ∈ L
      · rw [lowerLevel_single y ⟨_, hi⟩ ⟨_, hi'⟩ rfl, h.apply hc ⟨_, hi⟩ ⟨_, hi'⟩ rfl]
      · rw [lowerLevel_single_eq_zero y ⟨_, hi⟩ hi', h.apply_eq_zero ⟨_, hi⟩ hi']
    · rw [h.apply_eq_zero i hi, map_zero, lowerLevel_single_eq_zero u i hi, map_zero]

/-- The coefficient of `[x, i]` in a boundary of an arrow is zero. -/
theorem IsArrow.apply_coord (h : IsArrow c x y n) (hc : c x y n = 1) (hxy : x ≠ y) (i : L)
    (w : G × L →₀ R) : levelDifferential c L w (x, i) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    obtain ⟨u, j⟩ := p
    by_cases hu : u = x
    swap
    · rw [h.apply_of_ne hu, Finsupp.coe_zero, Pi.zero_apply]
    subst hu
    by_cases hj : (j : ℤ) - n ∈ L
    · rw [show Finsupp.single (u, j) r = r • Finsupp.single (u, j) (1 : R) by simp, map_smul,
        h.apply hc j ⟨_, hj⟩ rfl, Finsupp.smul_single]
      exact Finsupp.single_eq_of_ne fun e => hxy (congrArg Prod.fst e)
    · rw [h.apply_eq_zero j hj, Finsupp.coe_zero, Pi.zero_apply]

/-- The coefficient of `[y, k]` in a boundary of an arrow is zero when `k + n` is no level. -/
theorem IsArrow.apply_coord_target (h : IsArrow c x y n) (hc : c x y n = 1) (k : L)
    (hk : (k : ℤ) + n ∉ L) (w : G × L →₀ R) : levelDifferential c L w (y, k) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    obtain ⟨u, j⟩ := p
    by_cases hu : u = x
    swap
    · rw [h.apply_of_ne hu, Finsupp.coe_zero, Pi.zero_apply]
    subst hu
    by_cases hj : (j : ℤ) - n ∈ L
    · rw [show Finsupp.single (u, j) r = r • Finsupp.single (u, j) (1 : R) by simp, map_smul,
        h.apply hc j ⟨_, hj⟩ rfl, Finsupp.smul_single]
      refine Finsupp.single_eq_of_ne fun e => hk ?_
      have e' : (j : ℤ) - n = k := (congrArg (fun p : G × L => (p.2 : ℤ)) e).symm
      rw [show (k : ℤ) + n = j by omega]
      exact j.2
    · rw [h.apply_eq_zero j hj, Finsupp.coe_zero, Pi.zero_apply]

variable [Nontrivial R]

/-- An arrow through the basepoint: in `HF⁺` the class of `[x, 0]` is not zero and is killed by
`U`, and the class of every `[y, j]` is zero. -/
theorem plus_arrow_one (h : IsArrow c x y 1) (hc : c x y 1 = 1) (hxy : x ≠ y) :
    (∃ v : levelHomology c Flavour.plus.levels, v ≠ 0 ∧ (Polynomial.X : R[X]) • v = 0) ∧
      ∀ j : Flavour.plus.levels, Finsupp.single (y, j) (1 : R) ∈
        LinearMap.range (levelDifferential c Flavour.plus.levels) := by
  have hcomm := h.comm hc (L := Flavour.plus.levels) (Or.inr rfl)
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  have hnot : (i₀ : ℤ) - 1 ∉ Flavour.plus.levels := by norm_num [i₀, Flavour.plus]
  have hz : levelDifferential c _ (Finsupp.single (x, i₀) 1) = 0 := h.apply_eq_zero i₀ hnot 1
  constructor
  · refine ⟨cls hcomm _ hz, fun hv => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := (cls_eq_zero_iff hcomm _ hz).1 hv
      have := h.apply_coord hc hxy i₀ w
      rw [hw, Finsupp.single_eq_same] at this
      exact one_ne_zero this
    · have hU := lowerLevel_single_eq_zero (R := R) x i₀ hnot 1
      refine (X_smul_cls hcomm _ hz (by rw [hU, map_zero])).trans ((cls_eq_zero_iff hcomm _ _).2 ?_)
      rw [hU]
      exact zero_mem _
  · intro j
    have hj : (j : ℤ) + 1 ∈ Flavour.plus.levels := by
      have := j.2
      simp only [Flavour.plus, Set.mem_Ici] at this ⊢
      omega
    exact ⟨Finsupp.single (x, ⟨_, hj⟩) 1, h.apply hc _ j (by simp)⟩

/-- An arrow through the basepoint: in `HF⁻` the class of `[y, -1]` is not zero, and its image
`[y, -2]` under `U` is a boundary. -/
theorem minus_arrow_one (h : IsArrow c x y 1) (hc : c x y 1 = 1) (hxy : x ≠ y) :
    (∃ v : levelHomology c Flavour.minus.levels, v ≠ 0 ∧ (Polynomial.X : R[X]) • v = 0) := by
  have hcomm := h.comm hc (L := Flavour.minus.levels) (Or.inr rfl)
  let k : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  let k' : Flavour.minus.levels := ⟨-2, show (-2 : ℤ) < 0 by norm_num⟩
  have hz : ∀ j : Flavour.minus.levels,
      levelDifferential c _ (Finsupp.single (y, j) (1 : R)) = 0 :=
    fun j => h.apply_of_ne hxy.symm j 1
  have hU : lowerLevel R G Flavour.minus.levels (Finsupp.single (y, k) 1) =
      Finsupp.single (y, k') 1 := lowerLevel_single y k k' (by norm_num [k, k'])
  refine ⟨cls hcomm _ (hz k), fun hv => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (cls_eq_zero_iff hcomm _ (hz k)).1 hv
    have := h.apply_coord_target hc k (by norm_num [k, Flavour.minus]) w
    rw [hw, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  · refine (X_smul_cls hcomm _ (hz k) (by rw [hU]; exact hz k')).trans
      ((cls_eq_zero_iff hcomm _ _).2 ?_)
    rw [hU]
    exact ⟨Finsupp.single (x, k) 1, h.apply hc k k' (by norm_num [k, k'])⟩

omit [Nontrivial R] in
/-- An arrow through the basepoint is not seen by the hat flavour: both ends survive. -/
theorem hat_arrow_one (h : IsArrow c x y 1) : levelDifferential c Flavour.hat.levels = 0 := by
  refine Finsupp.lhom_ext fun ⟨u, i⟩ r => ?_
  rw [LinearMap.zero_apply]
  by_cases hu : u = x
  · subst hu
    refine h.apply_eq_zero i ?_ r
    have h₀ : (i : ℤ) = 0 := i.2
    simp only [Flavour.hat, Set.mem_singleton_iff]
    omega
  · exact h.apply_of_ne hu i r

omit [Nontrivial R] in
/-- An arrow that avoids the basepoint, between the two only generators, leaves nothing in any
flavour. -/
theorem arrow_zero (h : IsArrow c x y 0) (hc : c x y 0 = 1) (hxy : x ≠ y)
    (hG : ∀ u, u = x ∨ u = y) (f : Flavour) : Subsingleton (levelHomology c f.levels) := by
  refine (subsingleton_iff (h.comm hc (Or.inl rfl))).2 fun w hw => ?_
  classical
  refine ⟨w.sum fun p r => if p.1 = y then Finsupp.single (x, p.2) r else 0, ?_⟩
  have hs : ∀ (i : f.levels) (r : R),
      levelDifferential c f.levels (Finsupp.single (x, i) r) = Finsupp.single (y, i) r :=
    fun i r => by
      rw [show Finsupp.single (x, i) r = r • Finsupp.single (x, i) (1 : R) by simp, map_smul,
        h.apply hc i i (by simp), Finsupp.smul_single, smul_eq_mul, mul_one]
  have hcoord : ∀ i : f.levels, w (x, i) = 0 := by
    intro i
    have key : ∀ v, levelDifferential c f.levels v (y, i) = v (x, i) := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single p r =>
        obtain ⟨u, j⟩ := p
        rcases hG u with rfl | rfl
        · rw [hs]
          by_cases hji : j = i
          · subst hji; simp
          · rw [Finsupp.single_eq_of_ne (by simp [Ne.symm hji]),
              Finsupp.single_eq_of_ne (by simp [Ne.symm hji])]
        · rw [h.apply_of_ne hxy.symm, Finsupp.coe_zero, Pi.zero_apply,
            Finsupp.single_eq_of_ne (by simp [hxy])]
    rw [← key w, LinearMap.mem_ker.1 hw]
    rfl
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single w]
  refine Finset.sum_congr rfl fun ⟨u, i⟩ hp => ?_
  rcases hG u with rfl | rfl
  · exact absurd (hcoord i) (Finsupp.mem_support_iff.1 hp)
  · rw [if_pos rfl, hs]

end Arrow

section LevelShift

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

open Classical in
/-- A coordinate of a chain shifted twice. -/
private theorem levelShift_levelShift_apply {L'' : Set ℤ} (e e' : ℤ) (v : G × L →₀ R) (x : G)
    (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  rw [levelShift_apply]
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h, if_pos h]
    exact levelShift_apply _ _ _ _
  · rw [dif_neg h, if_neg h]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    (levelShift R G e L L' ∘ₗ levelDifferential c L) v =
      (levelDifferential c L' ∘ₗ levelShift R G e L L') v := by
  suffices h : levelShift R G e L L' ∘ₗ levelDifferential c L =
      levelDifferential c L' ∘ₗ levelShift R G e L L' from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, k⟩ => ?_
  have hs : ∀ h : (i : ℤ) + e ∈ L', levelShift R G e L L' (Finsupp.single (x, i) r) =
      Finsupp.single (x, ⟨(i : ℤ) + e, h⟩) r := fun h => by
    simp only [levelShift, Finsupp.linearCombination_single, dif_pos h, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  have hs' : (i : ℤ) + e ∉ L' → levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := fun h => by
    simp only [levelShift, Finsupp.linearCombination_single, dif_neg h, smul_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_apply]
  by_cases hk : (k : ℤ) - e ∈ L
  · rw [dif_pos hk, levelDifferential_single_apply hfin]
    by_cases hi : (i : ℤ) + e ∈ L'
    · rw [hs hi, levelDifferential_single_apply hfin']
      exact congrArg (fun n => r * c x y n)
        (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by omega)
    · have hlt : (i : ℤ) + e < k := (hL i i.2 k k.2).resolve_left fun h => hi (h.1 hk)
      have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg x y _ (by omega)
      rw [hs' hi, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      change r * c x y ((i : ℤ) - ((k : ℤ) - e)) = 0
      rw [h0, mul_zero]
  · rw [dif_neg hk]
    by_cases hi : (i : ℤ) + e ∈ L'
    · have hlt : (i : ℤ) + e < k := (hL i i.2 k k.2).resolve_left fun h => hk (h.2 hi)
      have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg x y _ (by omega)
      rw [hs hi, levelDifferential_single_apply hfin']
      change 0 = r * c x y ((i : ℤ) + e - k)
      rw [h0, mul_zero]
    · rw [hs' hi, map_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨⟨0, fun a h => (show a = 0 from h).ge⟩, ⟨0, fun a h => (show 0 ≤ a from h)⟩⟩

end LevelShift

section Exact

open FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G : Type*}

/-- **`0 → CF⁻ → CF^∞ → CF⁺ → 0`** is a short exact sequence of complexes, for counts that vanish
at negative multiplicities: the levels of `-` span a subcomplex of that of `∞`, and the quotient is
spanned by those of `+`. -/
theorem shortExact_minus_infinity_plus [Finite G] (c : G → G → ℤ → R)
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    let ι := levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels
    let π := levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels
    ι ∘ₗ levelDifferential c Flavour.minus.levels =
        levelDifferential c Flavour.infinity.levels ∘ₗ ι ∧
      π ∘ₗ levelDifferential c Flavour.infinity.levels =
        levelDifferential c Flavour.plus.levels ∘ₗ π ∧
      Function.Injective ι ∧ LinearMap.range ι = LinearMap.ker π ∧ Function.Surjective π := by
  have hfin := fun (L : Set ℤ) x y i (_ : i ∈ L) => finite_of_finite (c := c) hf L x y i
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels ↔ True := fun i => Iff.rfl
  refine ⟨LinearMap.ext fun v => levelShift_levelDifferential (hfin _) (hfin _) hneg 0
      (fun i hi k hk => by simp only [mM, mI, iff_true] at hi hk ⊢; omega) v,
    LinearMap.ext fun v => levelShift_levelDifferential (hfin _) (hfin _) hneg 0
      (fun i hi k hk => by simp only [mP, mI, true_iff] at hi hk ⊢; omega) v,
    fun v w h => Finsupp.ext fun ⟨x, k⟩ => ?_, le_antisymm ?_ fun v hv =>
      ⟨levelShift R G 0 _ _ v, Finsupp.ext fun ⟨x, k⟩ => ?_⟩,
    fun w => ⟨levelShift R G 0 _ _ w, Finsupp.ext fun ⟨x, k⟩ => ?_⟩⟩
  · simpa [levelShift_apply, k.2] using DFunLike.congr_fun h (x, ⟨(k : ℤ), trivial⟩)
  · rintro _ ⟨u, rfl⟩
    refine Finsupp.ext fun ⟨x, k⟩ => ?_
    simp [levelShift_levelShift_apply, mM, mI, not_lt.2 ((mP _).1 k.2)]
  · by_cases hk : (k : ℤ) < 0
    · simp [levelShift_levelShift_apply, mM, mI, hk]
    · simp only [levelShift_levelShift_apply, sub_zero, mM, hk, if_false]
      simpa [levelShift_apply, mI] using
        (DFunLike.congr_fun (LinearMap.mem_ker.1 hv) (x, ⟨(k : ℤ), (mP _).2 (not_lt.1 hk)⟩)).symm
  · simp [levelShift_levelShift_apply, mI, k.2]

/-- **`0 → CF-hat → CF⁺ → CF⁺ → 0`**, the second map being `U`, is a short exact sequence of
complexes, for counts that vanish at negative multiplicities. -/
theorem shortExact_hat_plus_plus [Finite G] (c : G → G → ℤ → R)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    let ι := levelShift R G 0 Flavour.hat.levels Flavour.plus.levels
    let U := lowerLevel R G Flavour.plus.levels
    ι ∘ₗ levelDifferential c Flavour.hat.levels =
        levelDifferential c Flavour.plus.levels ∘ₗ ι ∧
      U ∘ₗ levelDifferential c Flavour.plus.levels =
        levelDifferential c Flavour.plus.levels ∘ₗ U ∧
      Function.Injective ι ∧ LinearMap.range ι = LinearMap.ker U ∧ Function.Surjective U := by
  have hH := fun x y i (_ : i ∈ Flavour.hat.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.1 x y i
  have hP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have hU : lowerLevel R G Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels =
      levelDifferential c Flavour.plus.levels ∘ₗ lowerLevel R G Flavour.plus.levels := by
    rw [lowerLevel_eq]
    exact LinearMap.ext fun v => levelShift_levelDifferential hP hP hneg (-1)
      (fun i hi k hk => by simp only [mP] at hi hk ⊢; omega) v
  refine ⟨LinearMap.ext fun v => levelShift_levelDifferential hH hP hneg 0
      (fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega) v,
    hU, fun v w h => Finsupp.ext fun ⟨x, k⟩ => ?_,
    le_antisymm ?_ fun v hv => ⟨levelShift R G 0 _ _ v, Finsupp.ext fun ⟨x, k⟩ => ?_⟩,
    fun w => ⟨levelShift R G 1 _ _ w, Finsupp.ext fun ⟨x, k⟩ => ?_⟩⟩
  · simpa [levelShift_apply, k.2] using
      DFunLike.congr_fun h (x, ⟨(k : ℤ), show (0 : ℤ) ≤ k from ((mH _).1 k.2).ge⟩)
  · rintro _ ⟨u, rfl⟩
    refine Finsupp.ext fun ⟨x, k⟩ => ?_
    have := (mP _).1 k.2
    simp only [lowerLevel_eq, levelShift_levelShift_apply, mH, mP, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · have hk2 := (mP _).1 k.2
    by_cases hk : (k : ℤ) = 0
    · simp [levelShift_levelShift_apply, mH, mP, hk]
      congr
      exact hk.symm
    · simp only [levelShift_levelShift_apply, sub_zero, mH, hk, if_false]
      have := DFunLike.congr_fun (LinearMap.mem_ker.1 hv)
        (x, ⟨(k : ℤ) - 1, (mP _).2 (by omega)⟩)
      simpa [lowerLevel_eq, levelShift_apply, mP, hk2] using this.symm
  · have hk2 := (mP _).1 k.2
    simp only [lowerLevel_eq, levelShift_levelShift_apply, mP]
    rw [if_pos (by omega), dif_pos (by omega)]
    congr
    omega

/-- **`HF⁺` vanishes exactly when `ĤF` does**, for a differential of `CF⁺` of square zero whose
counts vanish at negative multiplicities: the long exact sequence of `0 → ĈF → CF⁺ → CF⁺ → 0`. -/
theorem subsingleton_hat_iff_plus [Finite G] (c : G → G → ℤ → R)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ
      levelDifferential c Flavour.plus.levels = 0) :
    Subsingleton (levelHomology c Flavour.hat.levels) ↔
      Subsingleton (levelHomology c Flavour.plus.levels) := by
  obtain ⟨i, k, h₁, h₂, h₃⟩ := exists_exact_hat_plus hneg hsq
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun v => ?_,
    fun h => subsingleton_of_forall_eq 0 fun v => ?_⟩
  · have h0 : ∀ w : levelHomology c Flavour.plus.levels, (Polynomial.X : R[X]) • w = 0 → w = 0 := fun w hw => by
      obtain ⟨a, rfl⟩ := (h₁ w).1 hw
      rw [Subsingleton.elim a 0, map_zero]
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero bddBelow_levels.2 v
    induction n generalizing v with
    | zero => simpa using hn
    | succ n ih => exact h0 v (ih _ (by rw [smul_smul, ← pow_succ, hn]))
  · obtain ⟨u, rfl⟩ := (h₃ v).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim u 0, map_zero]

/-- Neither `i ≤ 0`, nor `i > 0`, nor no level at all is the set of levels of a flavour. -/
theorem not_flavour_levels (f : Flavour) :
    f.levels ≠ Set.Iic 0 ∧ f.levels ≠ Set.Ioi 0 ∧ f.levels ≠ ∅ := by
  obtain ⟨L, hL⟩ := f
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> dsimp only at e <;> subst e <;>
    rcases hL with e | e | e | e <;>
    · have h₁ := Set.ext_iff.1 e (-1)
      have h₂ := Set.ext_iff.1 e 0
      have h₃ := Set.ext_iff.1 e 1
      simp at h₁ h₂ h₃

end Exact

section Diagram

open FloerAnalysis.FlavourLevels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b : Fin d → Set S) (z : S)
  (J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (G : Set ↥(torus a ∩ torus b))

/-- The counts of a diagram between the generators in `G`. -/
noncomputable abbrev counts (x y : G) (n : ℤ) : ZMod 2 :=
  levelCount SymmetricProductSpace.mk a b z J (x.1 : SymmetricProductSpace S d)
    (y.1 : SymmetricProductSpace S d) n

/-- The differential of a flavour of a diagram squares to zero. -/
def SquaresToZero (f : Flavour) : Prop :=
  levelDifferential (counts a b z J G) f.levels ∘ₗ levelDifferential (counts a b z J G) f.levels = 0

/-- No disk is counted at a negative multiplicity. -/
theorem counts_neg (x y : G) (n : ℤ) (hn : n < 0) : counts a b z J G x y n = 0 :=
  if_pos hn

variable [Finite ↥(torus a ∩ torus b)]

/-- **The exact triangle `ĤF → HF⁺ → HF⁺ → ĤF`** of a diagram, linear over `F₂[U]`, the map in
the middle being `U`. -/
theorem floerHomology_exact_hat_plus (hsq : SquaresToZero a b z J G .plus) :
    ∃ (i : floerHomology a b z J .hat G →ₗ[(ZMod 2)[X]] floerHomology a b z J .plus G)
      (k : floerHomology a b z J .plus G →ₗ[(ZMod 2)[X]] floerHomology a b z J .hat G),
      Function.Exact i (fun v => (X : (ZMod 2)[X]) • v) ∧
        Function.Exact (fun v => (X : (ZMod 2)[X]) • v) k ∧ Function.Exact k i :=
  exists_exact_hat_plus (G := G) (counts_neg a b z J G) hsq

/-- `HF⁺` of a diagram is not zero exactly when `ĤF` is not. -/
theorem subsingleton_floerHomology_plus_iff (hsq : SquaresToZero a b z J G .plus) :
    Subsingleton (floerHomology a b z J .plus G) ↔ Subsingleton (floerHomology a b z J .hat G) :=
  (subsingleton_hat_iff_plus _ (counts_neg a b z J G) hsq).symm

variable (hf : ∀ x y : G, {n | counts a b z J G x y n ≠ 0}.Finite)
  (hsq : SquaresToZero a b z J G .infinity)

include hf hsq in
/-- **Lemma 4.6 of Ozsváth and Szabó**: for all large `n` the kernel of `U ^ n` on `HF⁻` is the
kernel of the map to `HF^∞`, and the image of `U ^ n` on `HF⁺` is that of the map from `HF^∞`,
these maps forming an exact triangle with a connecting map. -/
theorem floerHomology_kernel_and_image_of_pow :
    ∃ (i : floerHomology a b z J .minus G →ₗ[(ZMod 2)[X]] floerHomology a b z J .infinity G)
      (p : floerHomology a b z J .infinity G →ₗ[(ZMod 2)[X]] floerHomology a b z J .plus G)
      (k : floerHomology a b z J .plus G →ₗ[(ZMod 2)[X]] floerHomology a b z J .minus G)
      (N : ℕ), Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      ∀ n ≥ N, (∀ v, (X : (ZMod 2)[X]) ^ n • v = 0 ↔ i v = 0) ∧
        (∀ w, (∃ v, (X : (ZMod 2)[X]) ^ n • v = w) ↔ ∃ u, p u = w) :=
  exists_reduced (G := G) hf (counts_neg a b z J G) hsq

include hf hsq in
/-- **`HF_red`**: for all large `n` the quotient of `HF⁺` by the image of `U ^ n` is isomorphic
over `F₂[U]` to the kernel of `U ^ n` on `HF⁻`, and this kernel is finite. -/
theorem floerHomology_reduced :
    ∃ N : ℕ, ∀ n ≥ N,
      Nonempty ((floerHomology a b z J .plus G ⧸
          LinearMap.range (LinearMap.lsmul (ZMod 2)[X] (floerHomology a b z J .plus G)
            ((X : (ZMod 2)[X]) ^ n))) ≃ₗ[(ZMod 2)[X]]
        LinearMap.ker (LinearMap.lsmul (ZMod 2)[X] (floerHomology a b z J .minus G)
          ((X : (ZMod 2)[X]) ^ n))) ∧
      Finite (LinearMap.ker (LinearMap.lsmul (ZMod 2)[X] (floerHomology a b z J .minus G)
        ((X : (ZMod 2)[X]) ^ n))) := by
  obtain ⟨i, p, k, N, -, h₂, h₃, hN⟩ := floerHomology_kernel_and_image_of_pow a b z J G hf hsq
  refine ⟨N, fun n hn => ⟨⟨?_⟩, ?_⟩⟩
  · refine (Submodule.quotEquivOfEq _ (LinearMap.ker k) ?_).trans
      (k.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ ?_))
    · ext w
      exact ((hN n hn).2 w).trans (h₂ w).symm
    · ext v
      exact (h₃ v).symm.trans ((hN n hn).1 v).symm
  · have : Module.Finite (ZMod 2)[X] (floerHomology a b z J .minus G) :=
      finite_levelHomology_minus (G := G)
    have : Module.Finite (ZMod 2)[X] (LinearMap.ker (LinearMap.lsmul (ZMod 2)[X]
        (floerHomology a b z J .minus G) ((X : (ZMod 2)[X]) ^ n))) :=
      Module.Finite.of_fg (IsNoetherian.noetherian _)
    refine finite_of_pow_smul_eq_zero (R := ZMod 2) n fun v => Subtype.ext ?_
    exact LinearMap.mem_ker.1 v.2

end Diagram

section Bigon

open PlaneModel Complex

variable (z : ℂ)

/-- The model of the plane with the real axis and the punctured circle: the generators. -/
abbrev Gen : Type :=
  ↥(Set.univ : Set ↥(realAxisTorus ∩ puncturedCircleTorus))

/-- The counts of the bigon model at a basepoint. -/
noncomputable def bigonCount (u v : Gen) (n : ℤ) : ZMod 2 :=
  levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
    (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (u.1 : Fin 1 → ℂ) (v.1 : Fin 1 → ℂ) n

/-- The bigon is an arrow from `-1` to `1` with its multiplicity at the basepoint. -/
theorem isArrow_bigonCount {m : ℤ} (hm : 0 ≤ m)
    (hz : ∀ k : ℤ, HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z bigonClass k ↔ k = m) :
    IsArrow (bigonCount z) ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m ∧
      bigonCount z ⟨genMinus, trivial⟩ ⟨genPlus, trivial⟩ m = 1 := by
  constructor
  · intro u v k hne
    obtain ⟨u, hu⟩ := u
    obtain ⟨v, hv⟩ := v
    unfold bigonCount levelCount at hne
    split_ifs at hne with hk
    · exact absurd rfl hne
    rcases eq_genMinus_or_eq_genPlus u with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus v with rfl | rfl
    · exact absurd (diskCount_same _ _) hne
    · refine ⟨rfl, rfl, ?_⟩
      by_contra hkm
      refine hne (diskCount_bigon_of_neg fun hP => hkm ?_)
      exact (hP.2 m).1 ((hz m).2 rfl) ▸ rfl
    · exact absurd (diskCount_reversed _) hne
    · exact absurd (diskCount_same _ _) hne
  · unfold bigonCount levelCount
    rw [if_neg (by omega)]
    exact diskCount_bigon_of_pos
      ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 hμ, hz⟩

/-- With the basepoint in the bigon, the bigon counts once with the multiplicity one. -/
theorem levelCount_bigon_inside (hn : ‖z‖ < 1) (him : 0 < z.im) :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (genMinus : Fin 1 → ℂ)
      (genPlus : Fin 1 → ℂ) 1 = 1 :=
  (isArrow_bigonCount z zero_le_one
    fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k)).2

/-- With the basepoint off the bigon, the bigon counts once with the multiplicity zero. -/
theorem levelCount_bigon_off (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (genMinus : Fin 1 → ℂ)
      (genPlus : Fin 1 → ℂ) 0 = 1 :=
  (isArrow_bigonCount z le_rfl
    fun k => hasClassMultiplicity_bigonClass_iff_of_off hz (n := k)).2

/-- With the basepoint at half the imaginary unit the bigon counts once, with multiplicity one. -/
theorem levelCount_bigon_half :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (I / 2) standardStructure (genMinus : Fin 1 → ℂ)
      (genPlus : Fin 1 → ℂ) 1 = 1 :=
  levelCount_bigon_inside (I / 2) (by norm_num) (by norm_num)

/-- With the basepoint in the bigon, no disk from `-1` to `1` is counted with another
multiplicity than one. -/
theorem levelCount_bigon_inside_ne (hn : ‖z‖ < 1) (him : 0 < z.im) {k : ℤ} (hk : k ≠ 1) :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (genMinus : Fin 1 → ℂ)
      (genPlus : Fin 1 → ℂ) k = 0 := by
  by_contra hne
  exact hk ((isArrow_bigonCount z zero_le_one
    fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k)).1
      (⟨genMinus, trivial⟩ : Gen) ⟨genPlus, trivial⟩ k hne).2.2

/-- The bigon runs from `-1` to `1` only: no disk from `1` to `-1` is counted, at any
multiplicity and for any basepoint. -/
theorem levelCount_bigon_reversed (k : ℤ) :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure (genPlus : Fin 1 → ℂ)
      (genMinus : Fin 1 → ℂ) k = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact diskCount_reversed _

/-- A family equal to the complex structure at `s = 0` and zero elsewhere is no path of almost
complex structures, and gives no count: the bigon beside the basepoint needs the whole path. -/
theorem levelCount_bigon_cut_path :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) (2 * I)
      (fun s => if s = 0 then standardStructure s else 0) (genMinus : Fin 1 → ℂ)
      (genPlus : Fin 1 → ℂ) 0 = 0 := by
  unfold levelCount diskCount
  rw [if_neg (lt_irrefl 0)]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  have : unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) (fun s => if s = 0 then standardStructure s else 0)
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | w.im = 0})
      (torus.model (fun p : Fin 1 → ℂ => p) fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
      (genMinus : Fin 1 → ℂ) (genPlus : Fin 1 → ℂ) φ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun _ ⟨_, hu, _⟩ => ?_
    have h := hu.1.1 1 ⟨zero_le_one, le_rfl⟩ (0 : Fin 1 → ℂ) (fun _ => 1)
    have h1 : (if (1 : ℝ) = 0 then standardStructure 1 else 0) = 0 := if_neg one_ne_zero
    change ((if (1 : ℝ) = 0 then standardStructure 1 else 0) 0)
      (((if (1 : ℝ) = 0 then standardStructure 1 else 0) 0) fun _ => (1 : ℂ)) = _ at h
    rw [h1] at h
    exact one_ne_zero (neg_eq_zero.1 (congrFun h.symm 0))
  rw [this, Set.ncard_empty, Nat.cast_zero, ite_self]

/-- With the basepoint in the bigon, `HF⁺` of the model has a non-zero class killed by `U`. -/
theorem plus_bigon_inside (hn : ‖z‖ < 1) (him : 0 < z.im) :
    ∃ v : floerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure .plus Set.univ,
      v ≠ 0 ∧ (Polynomial.X : (ZMod 2)[X]) • v = 0 := by
  obtain ⟨h, hc⟩ := isArrow_bigonCount z zero_le_one
    fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k)
  exact (plus_arrow_one h hc fun e => genMinus_ne_genPlus (congrArg Subtype.val e)).1

/-- With the basepoint in the bigon, `HF⁻` of the model has a non-zero class killed by `U`. -/
theorem minus_bigon_inside (hn : ‖z‖ < 1) (him : 0 < z.im) :
    ∃ v : floerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure .minus Set.univ,
      v ≠ 0 ∧ (Polynomial.X : (ZMod 2)[X]) • v = 0 := by
  obtain ⟨h, hc⟩ := isArrow_bigonCount z zero_le_one
    fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k)
  exact minus_arrow_one h hc fun e => genMinus_ne_genPlus (congrArg Subtype.val e)

/-- The element `w` of the homology is the class of the cycle `[x, i]`. -/
def IsLevelClass {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {L : Set ℤ}
    (w : levelHomology c L) (x : G) (i : L) : Prop :=
  ∃ h, w = Submodule.Quotient.mk
    ⟨Module.AEval'.of (lowerLevel R G L) (Finsupp.single (x, i) 1), h⟩

/-- With the basepoint in the bigon, the class of `[x, 0]` in `HF⁺` is not zero for the corner
`x = -1` at which the bigon starts: no disk ends there. -/
theorem plus_bigon_start_ne_zero (hn : ‖z‖ < 1) (him : 0 < z.im) :
    ∃ w : floerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
        (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure .plus Set.univ,
      IsLevelClass w ⟨genMinus, trivial⟩ ⟨0, le_refl (0 : ℤ)⟩ ∧ w ≠ 0 := by
  obtain ⟨h, hc⟩ := isArrow_bigonCount z zero_le_one
    fun k => hasClassMultiplicity_bigonClass_iff_of_im_pos hn him (n := k)
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  have hcomm := h.comm hc (L := Flavour.plus.levels) (Or.inr rfl)
  have hz := h.apply_eq_zero i₀ (by norm_num [i₀, Flavour.plus]) 1
  refine ⟨cls hcomm _ hz, ⟨(mem_stableCycles_iff hcomm _).2 hz, rfl⟩, fun hv => ?_⟩
  obtain ⟨w, hw⟩ := (cls_eq_zero_iff hcomm _ hz).1 hv
  have := h.apply_coord hc (fun e => genMinus_ne_genPlus (congrArg Subtype.val e)) i₀ w
  rw [hw, Finsupp.single_eq_same] at this
  exact one_ne_zero this

/-- With the basepoint off the bigon, every flavour of the model vanishes. -/
theorem bigon_off (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) (f : Flavour) :
    Subsingleton (floerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure f Set.univ) := by
  obtain ⟨h, hc⟩ := isArrow_bigonCount z le_rfl
    fun k => hasClassMultiplicity_bigonClass_iff_of_off hz (n := k)
  refine arrow_zero h hc (fun e => genMinus_ne_genPlus (congrArg Subtype.val e)) (fun u => ?_) f
  rcases eq_genMinus_or_eq_genPlus u.1 with e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Subtype.ext e)

/-- With no generator chosen every flavour is zero. -/
theorem subsingleton_empty (f : Flavour) :
    Subsingleton (floerHomology.model (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) z standardStructure f ∅) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective a
  exact (Submodule.Quotient.mk_eq_zero _).2
    (Subsingleton.elim b 0 ▸ by simp [Submodule.submoduleOf])

end Bigon

section ThreeSphere

open Metric TorusSphereMaps Manifold3
open scoped Real

/-- No disk of the standard diagram of genus one of the 3-sphere is counted. -/
theorem levelCount_threeSphere (z : AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.meridian (Circle.exp π)) ∩ torus (TorusModel.longitude (Circle.exp π)))
    (hy : y ∈ torus (TorusModel.meridian (Circle.exp π)) ∩ torus (TorusModel.longitude (Circle.exp π)))
    (n : ℤ) :
    levelCount SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
      (TorusModel.longitude (Circle.exp π)) z J x y n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J
      (fun φ hφ => one_ne_zero ((TorusModel.isMaslovIndex_iff hx hy φ 1).1 hφ)) _

/-- Value (the 3-sphere): from its standard pointed diagram of genus one, for every path of
structures, `HF^f` has one class for each level of the flavour `f`, and `U` carries the level
`i + 1` to the level `i` and kills a level that has no level below it.  So `ĤF` is the field with
two elements with `U = 0`, and `HF⁻` is free of rank one over `F₂[U]`. -/
theorem floerHomology_threeSphere :
    ∃ (ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (z : AngleTorus),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 solidTorusLe solidTorusGe
        (fun i => ι ∘ lowerCircle i) (fun i => ι ∘ upperCircle i) (fun _ => ι z) ι ∧
      ∀ J, (∀ f : Flavour, ∃ Φ : floerHomology (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle)
          z J f Set.univ ≃+ (f.levels →₀ ZMod 2), ∀ v (i : f.levels),
            (∀ h : (i : ℤ) + 1 ∈ f.levels,
              Φ ((X : (ZMod 2)[X]) • v) i = Φ v ⟨(i : ℤ) + 1, h⟩) ∧
            ((i : ℤ) + 1 ∉ f.levels → Φ ((X : (ZMod 2)[X]) • v) i = 0)) ∧
        (Nonempty (floerHomology (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) z J .hat
            Set.univ ≃+ ZMod 2) ∧
          ∀ v : floerHomology (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) z J .hat Set.univ,
            (X : (ZMod 2)[X]) • v = 0) ∧
        Nonempty (floerHomology (Set.range ∘ lowerCircle) (Set.range ∘ upperCircle) z J .minus
          Set.univ ≃ₗ[(ZMod 2)[X]] (ZMod 2)[X]) := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := exists_clifford_data
  obtain ⟨w, hw⟩ := exists_clifford_basepoint
  have hd := isComplexHeegaardDiagram_clifford hι hα hβ hw
  obtain ⟨z, hz⟩ : ∃ z, ι z = w :=
    Set.mem_range.1 (hd.complexStructure.range_eq ▸
      (isComplexHeegaardDiagram_one_iff.1 hd).1.2.1.1)
  refine ⟨ι, z, ?_, fun J => ?_⟩
  · convert hd using 1
    · exact funext fun i => funext fun u => (clifford_curves hι hα hβ i u).1
    · exact funext fun i => funext fun u => (clifford_curves hι hα hβ i u).2
    · exact funext fun i => by rw [hz]; fin_cases i; rfl
  rw [range_lowerCircle, range_upperCircle]
  let G := ↥(Set.univ : Set ↥(torus (TorusModel.meridian (Circle.exp π)) ∩
    torus (TorusModel.longitude (Circle.exp π))))
  let x₀ : G := ⟨⟨_, (Set.ext_iff.1 TorusModel.torus_inter_torus _).2 rfl⟩, trivial⟩
  let _ : Unique G :=
    { default := x₀
      uniq := fun x => Subtype.ext (Subtype.ext ((Set.ext_iff.1 TorusModel.torus_inter_torus _).1
        x.1.2)) }
  have hc : ∀ (x y : G) (n : ℤ), levelCount SymmetricProductSpace.mk
      (TorusModel.meridian (Circle.exp π)) (TorusModel.longitude (Circle.exp π)) z J
      x.1.1 y.1.1 n = 0 := fun x y => levelCount_threeSphere z J x.1.2 y.1.2
  refine ⟨fun f => ?_, ?_, FlavourValues.exists_linearEquiv_minus (G := G) hc⟩
  · obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv (G := G) (L := f.levels) hc
    exact ⟨Φ, hX⟩
  · obtain ⟨Φ, -, hX⟩ := FlavourValues.exists_addEquiv (G := G) (L := Flavour.hat.levels) hc
    let _ : Unique Flavour.hat.levels :=
      { default := ⟨0, rfl⟩, uniq := fun i => Subtype.ext i.2 }
    refine ⟨⟨Φ.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default).toAddEquiv⟩,
      fun v => Φ.injective ((map_zero Φ).symm ▸ Finsupp.ext fun i => (hX v i).2 ?_)⟩
    have hi : (i : ℤ) = 0 := i.2
    intro h
    have h' : (i : ℤ) + 1 = 0 := h
    omega

/-- The set of generators counts: for a `Spin^c` structure without generators, `G = ∅`, every
flavour of the same diagram is zero. -/
theorem floerHomology_threeSphere_empty (z : AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) (f : Flavour) :
    Subsingleton (floerHomology (TorusModel.meridian (Circle.exp π))
      (TorusModel.longitude (Circle.exp π)) z J f ∅) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective a
  obtain rfl : b = 0 := Finsupp.ext fun p => absurd p.1.2 (Set.notMem_empty _)
  exact (Submodule.Quotient.mk_eq_zero _).2 (by simp [Submodule.submoduleOf])

/-- The hypotheses of Lemma 4.6 hold on the standard diagram of the 3-sphere, and there
`HF_red` is zero. -/
theorem floerHomology_threeSphere_reduced (z : AngleTorus)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :
    let a := TorusModel.meridian (Circle.exp π)
    let b := TorusModel.longitude (Circle.exp π)
    (∀ x y : ↥(Set.univ : Set ↥(torus a ∩ torus b)),
      {n | counts a b z J Set.univ x y n ≠ 0}.Finite) ∧
    SquaresToZero a b z J Set.univ .infinity ∧
    ∀ (n : ℕ) (v : floerHomology a b z J .minus Set.univ),
      (X : (ZMod 2)[X]) ^ n • v = 0 → v = 0 := by
  intro a b
  let G := ↥(Set.univ : Set ↥(torus a ∩ torus b))
  let x₀ : G := ⟨⟨_, (Set.ext_iff.1 TorusModel.torus_inter_torus _).2 rfl⟩, trivial⟩
  let _ : Unique G :=
    { default := x₀
      uniq := fun x => Subtype.ext (Subtype.ext ((Set.ext_iff.1 TorusModel.torus_inter_torus _).1
        x.1.2)) }
  have hc : ∀ (x y : G) n, counts a b z J Set.univ x y n = 0 :=
    fun x y => levelCount_threeSphere z J x.1.2 y.1.2
  refine ⟨fun x y => by simp [hc x y], ?_, fun n v hv => ?_⟩
  · refine Finsupp.lhom_ext fun p r => ?_
    simp [levelDifferential, hc]
  · obtain ⟨e⟩ := FlavourValues.exists_linearEquiv_minus (G := G) hc
    change levelHomology (counts a b z J Set.univ) Flavour.minus.levels at v
    have := congrArg e (show (X : (ZMod 2)[X]) ^ n • v = 0 from hv)
    rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at this
    exact e.map_eq_zero_iff.1 (this.resolve_left (pow_ne_zero n X_ne_zero))

end ThreeSphere

section Hat

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **The hat flavour is the hat homology of the diagram**: the two groups are isomorphic, by
`[x, 0] ↦ x`. -/
theorem nonempty_hat_addEquiv [Finite ↥(torus.model q a ∩ torus.model q b)] :
    Nonempty (floerHomology.model q a b z J .hat Set.univ ≃+
      hatFloerHomology.model q a b (fun _ : Fin 1 => z) J) := by
  let e : ↥(Set.univ : Set ↥(torus.model q a ∩ torus.model q b)) × Flavour.hat.levels ≃
      ↥(torus.model q a ∩ torus.model q b) :=
    { toFun := fun p => p.1.1
      invFun := fun x => (⟨x, trivial⟩, ⟨0, rfl⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (show (0 : ℤ) = p.2 from p.2.2.symm))
      right_inv := fun _ => rfl }
  let E : (↥(Set.univ : Set ↥(torus.model q a ∩ torus.model q b)) × Flavour.hat.levels →₀ ZMod 2)
      ≃ₗ[ZMod 2] _ := Finsupp.domLCongr e
  unfold floerHomology.model levelHomology hatFloerHomology.model
  set δ := levelDifferential (fun x y : (Set.univ : Set ↥(torus.model q a ∩ torus.model q b)) =>
    levelCount q a b z J (x.1 : X) (y.1 : X)) Flavour.hat.levels with hδ
  have hcomm : Commute (lowerLevel (ZMod 2) _ Flavour.hat.levels) δ := by
    rw [lowerLevel_hat]
    exact Commute.zero_left δ
  set δ' := Finsupp.linearCombination (ZMod 2) fun x : ↥(torus.model q a ∩ torus.model q b) =>
    ∑ᶠ y : ↥(torus.model q a ∩ torus.model q b), Finsupp.single y
      (diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ p ∈ Set.range (fun _ : Fin 1 => z), ∀ n, HasClassMultiplicity q a b p φ n ↔ n = 0)
    with hδ'
  have hEE : δ' ∘ₗ E.toLinearMap = E.toLinearMap ∘ₗ δ := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have := Finite.of_equiv _ e.symm
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, E,
      Finsupp.domLCongr_single, hδ', hδ, levelDifferential, Finsupp.linearCombination_single,
      one_smul]
    rw [map_finsum _ (Set.toFinite _), ← finsum_comp_equiv e]
    refine finsum_congr fun r => ?_
    rw [Finsupp.domLCongr_single]
    congr 1
    have h0 : (p.2 : ℤ) - r.2 = 0 := by
      rw [show (p.2 : ℤ) = 0 from p.2.2, show (r.2 : ℤ) = 0 from r.2.2, sub_zero]
    unfold levelCount
    rw [h0, if_neg (lt_irrefl 0)]
    simp only [Set.range_const, Set.mem_singleton_iff, forall_eq]
    rfl
  have hiff : ∀ v, δ' (E v) = E (δ v) := fun v => LinearMap.congr_fun hEE v
  choose rep hrep hrep' using PolynomialHomology.exists_cycleClass_eq hcomm
  let g : polynomialHomology (lowerLevel (ZMod 2) _ Flavour.hat.levels) δ →
      differentialHomology δ' := fun w =>
    Submodule.Quotient.mk ⟨E (rep w), LinearMap.mem_ker.2 (by rw [hiff, hrep, map_zero])⟩
  have hg : ∀ v (hv : δ v = 0), g (PolynomialHomology.cycleClass hcomm v hv) =
      Submodule.Quotient.mk ⟨E v, LinearMap.mem_ker.2 (by rw [hiff, hv, map_zero])⟩ := by
    intro v hv
    obtain ⟨u, hu⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range hcomm
      (hrep' (PolynomialHomology.cycleClass hcomm v hv))
    exact (Submodule.Quotient.eq _).2 ⟨E u, by rw [hiff, hu, map_sub]; rfl⟩
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' g fun v w => ?_) ⟨fun v w h => ?_, fun c => ?_⟩⟩
  · conv_lhs => rw [← hrep' v, ← hrep' w,
      ← FloerAnalysis.PolynomialHomology.cycleClass_add hcomm _ _ (hrep v) (hrep w), hg]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add E _ _))
  · obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 h
    rw [← hrep' v, ← hrep' w]
    refine PolynomialHomology.cycleClass_eq hcomm ⟨E.symm u, E.injective ?_⟩
    rw [← hiff, E.apply_symm_apply, hu]
    simp
  · obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hv' : δ (E.symm v) = 0 :=
      E.injective (by rw [← hiff, E.apply_symm_apply, hv, map_zero])
    exact ⟨PolynomialHomology.cycleClass hcomm (E.symm v) hv',
      (hg _ hv').trans (congrArg Submodule.Quotient.mk (Subtype.ext (E.apply_symm_apply v)))⟩

/-- The hat flavour vanishes exactly when the hat homology of the diagram does. -/
theorem hat_subsingleton_iff [Finite ↥(torus.model q a ∩ torus.model q b)] :
    Subsingleton (floerHomology.model q a b z J .hat Set.univ) ↔
      Subsingleton (hatFloerHomology.model q a b (fun _ : Fin 1 => z) J) :=
  (nonempty_hat_addEquiv q a b z J).elim fun e => e.toEquiv.subsingleton_congr

/-- A family of endomorphisms that is no smooth path of almost complex structures on `[0, 1]`
gives the count zero: the whole path enters the count. -/
theorem levelCount_eq_zero_of_not_path (hJ : ¬ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (x y : X)
    (n : ℤ) : levelCount q a b z J x y n = 0 := by
  unfold levelCount diskCount
  split_ifs
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    have : unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hu, _⟩ => hJ hu.1
    rw [this, Set.ncard_empty, Nat.cast_zero, ite_self]

end Hat

section Classes

open CurveFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- For two crossing families of closed curves and a basepoint off them, a class whose Maslov
index is `m` and whose multiplicity at the basepoint is `k` enters the count at the level `n`
exactly when `m = 1` and `k = n`. -/
theorem selected_iff {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {z : S} (hza : ∀ i, z ∉ Set.range (a i)) (hzb : ∀ i, z ∉ Set.range (b i))
    {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus fun i => Set.range (a i)) (torus fun i => Set.range (b i)) x y}
    {m k : ℤ}
    (hm : HasClassMaslovIndex SymmetricProductSpace.mk (fun i => Set.range (a i))
      (fun i => Set.range (b i)) φ m)
    (hk : HasClassMultiplicity SymmetricProductSpace.mk (fun i => Set.range (a i))
      (fun i => Set.range (b i)) z φ k) (n : ℤ) :
    ((∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (fun i => Set.range (a i))
        (fun i => Set.range (b i)) φ μ → μ = 1) ∧
      ∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun i => Set.range (a i))
        (fun i => Set.range (b i)) z φ j ↔ j = n) ↔ m = 1 ∧ k = n := by
  refine ⟨fun h => ⟨h.1 m hm, (h.2 k).1 hk⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  refine ⟨fun μ hμ => ?_, fun j => ⟨fun hj => ?_, fun hj => hj ▸ hk⟩⟩
  · exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ hm
  · exact DiagramClasses.hasClassMultiplicity_unique hza hzb hj hk

end Classes

section Corners

open PlaneModel Complex ShearedBigon
open scoped Real

/-- The shear carries a disk of multiplicity `n` at a point to one of multiplicity `n` at the
image of the point. -/
theorem hasMultiplicity_shearDiffeo_comp_iff (p : ℂ)
    (U : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → ℂ)) (n : ℤ) :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) (shearBy 1 p)
        ((shearDiffeo.toHomeomorph : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp U) n ↔
      HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n := by
  rw [← planeDisk_eval U]
  set u : C(Metric.closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have hinj : ∀ c : ℝ, Function.Injective (shearBy c) := fun c a b h => by
    have hr : a.re = b.re := by simpa using congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [shearBy_im, hr, add_left_inj] at hi
    exact Complex.ext hr hi
  have hdet : ∀ (c : ℝ) (w : ℂ), 0 < (shearDeriv c w).det := fun c w => by
    show 0 < LinearMap.det (shearDeriv c w : ℂ →ₗ[ℝ] ℂ)
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  let F (c : ℝ) : C(ℂ, ℂ) := ⟨shearBy c, (contDiff_shearBy c).continuous⟩
  have e : (shearDiffeo.toHomeomorph : C(Fin 1 → ℂ, Fin 1 → ℂ)).comp (planeDisk u) =
      planeDisk ((F 1).comp u) := by
    ext z k
    rfl
  rw [e]
  constructor
  · intro h
    have h2 := hasMultiplicity_comp_of_det_pos (f := F (-1)) (hinj (-1))
      (hasFDerivAt_shearBy (-1) (shearBy 1 p)) (hdet _ _) h
    have e2 : (F (-1)).comp ((F 1).comp u) = u :=
      ContinuousMap.ext fun z => shearBy_neg_one_shearBy_one (u z)
    rw [e2] at h2
    rwa [show F (-1) (shearBy 1 p) = p from shearBy_neg_one_shearBy_one p] at h2
  · exact hasMultiplicity_comp_of_det_pos (f := F 1) (hinj 1) (hasFDerivAt_shearBy 1 p) (hdet _ _)

/-- The bigon between the parabola `y = x² / 2` and the sheared circle has corners of angles
`3π / 4` and `π / 4` and counts once, at the level one, for a basepoint inside it.  With the
opposite sign of the corner term its index would be two and it would not count. -/
theorem levelCount_sheared_bigon :
    levelCount (fun p : Fin 1 → ℂ => p) (fun _ => parabola) (fun _ => shearedCircle) (I / 2)
      shearedStructure (fun _ => cornerLeft) (fun _ => cornerRight) 1 = 1 := by
  have hx : shearDiffeo (genMinus : Fin 1 → ℂ) = fun _ => cornerLeft :=
    funext fun _ => shearBy_one_neg_one
  have hy : shearDiffeo (genPlus : Fin 1 → ℂ) = fun _ => cornerRight :=
    funext fun _ => shearBy_one_one
  have hz : shearBy 1 (I / 2) = I / 2 := by apply Complex.ext <;> simp
  rw [← hx, ← hy]
  unfold levelCount
  rw [if_neg (by norm_num), diskCount_shear]
  refine diskCount_bigon_of_pos ⟨fun μ hμ => ?_, fun k => ?_⟩
  · exact (hasClassMaslovIndex_bigon_iff _ _).1
      ((hasClassMaslovIndex_shearClassEquiv_iff _ μ).1 hμ)
  · rw [← hz]
    refine Iff.trans (hasClassMultiplicity_whitneyClassEquiv_iff _ _ _ _ _ _ _
      (hasMultiplicity_shearDiffeo_comp_iff (I / 2)) bigonClass k) ?_
    exact hasClassMultiplicity_bigonClass_iff_of_im_pos (by norm_num) (by norm_num)

end Corners

end FlavourSanity

end HeegaardFloer
