/-
Invariant homomorphisms on the image of the twists of the blocks in the closed mapping classes.
-/
import Canon.Casson.Morita.Proofs.Core.ClosedCore
import Canon.Casson.Morita.Proofs.Core.ThirdTermElement
import Canon.GroupTheory.ConjInvariantHom
import Canon.Lemmas.GroupTheory.AutLowerCentralCommutator
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Invariant homomorphisms of the closed surface

Let a group be a quotient of the stabiliser of the surface word by the automorphisms that are
inner modulo the word, and let `K` be the image of the normal subgroup of the twists of the
blocks.  The core of the closed surface descends to an invariant homomorphism of `K` to the
integers.  By the lantern relation an invariant homomorphism is fixed by its value `F` on the
twist of one handle, and is `F h (g - h) / (g - 1)` on the twist of `h` handles.  So the invariant
homomorphisms are cyclic and commensurable with the core, which is not zero on an element of the
third term and vanishes on the third lower central term of what acts trivially on the classes.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_closedCoreHom`: the homomorphism.
* `FiniteTypeFoundations.MoritaCore.invariant_blockTwist`: the values of an invariant homomorphism.
* `FiniteTypeFoundations.MoritaCore.exists_closedHomomorphisms`: the algebra of the closed surface.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)
open JohnsonKernel (Realises)

variable {g : ℕ}

/-- An automorphism acting trivially on the classes is trivial modulo the second term. -/
theorem apply_mul_inv_mem_of_classMatrix {a : wordStabilizer g}
    (ha : classMatrix (a : Aut g) = 1) (x : FreeGroup (Fin g ⊕ Fin g)) :
    (a : Aut g) x * x⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 :=
  JohnsonKernel.mem_commutator_of_cl_eq_zero (by
    rw [cl_mul, cl_inv, cl_apply, ha, Matrix.one_mulVec, add_neg_cancel])

/-- **The lower central series of what acts trivially on the classes** lies in the filtration by
the lower central series of the free group. -/
theorem trivial_of_mem_lowerCentralSeries {T : Subgroup (wordStabilizer g)}
    (hT : ∀ a ∈ T, classMatrix (a : Aut g) = 1) :
    ∀ (j : ℕ), ∀ a ∈ T.lowerCentralSeries j, ∀ x, (a : Aut g) x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries (j + 1)
  | 0, a, ha => apply_mul_inv_mem_of_classMatrix (hT a ha)
  | j + 1, a, ha => by
    let L := (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries (j + 1 + 1)
    have hinv : ∀ {b : Aut g}, (∀ x, b x * x⁻¹ ∈ L) → ∀ x, b⁻¹ x * x⁻¹ ∈ L := fun {b} hb x => by
      have h := inv_mem (hb (b⁻¹ x))
      simpa using h
    let M : Subgroup (wordStabilizer g) :=
      { carrier := {b | ∀ x, (b : Aut g) x * x⁻¹ ∈ L}
        one_mem' := fun x => by simp
        mul_mem' := fun {b c} hb hc x => by
          have h := mul_mem (hb ((c : Aut g) x)) (hc x)
          simpa [mul_assoc] using h
        inv_mem' := fun {b} hb => hinv hb }
    refine (Subgroup.commutator_le.2 fun c hc t ht => ?_ : ⁅T.lowerCentralSeries j, T⁆ ≤ M) ha
    rw [← commutatorElement_inv]
    exact M.inv_mem fun x => MulAut.commutatorElement_mul_inv_mem
      (apply_mul_inv_mem_of_classMatrix (hT t ht)) (trivial_of_mem_lowerCentralSeries hT j c hc) x

/-- The twists of the blocks are trivial modulo the third term. -/
theorem normalClosure_blockTwists_le_secondTrivial :
    Subgroup.normalClosure (blockTwists g) ≤ secondTrivial g :=
  Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨p, h, hph, rfl⟩
    exact blockTwist_mem_secondTrivial hph

/-- The twist of the first handles is among the generators. -/
theorem blockTwist_mem_normalClosure {p h : ℕ} (hph : p + h ≤ g) :
    blockTwist p h hph ∈ Subgroup.normalClosure (blockTwists g) :=
  Subgroup.subset_normalClosure ⟨p, h, hph, rfl⟩

variable {d : wordStabilizer g → ℚ}

/-- The core of the closed surface does not depend on the place of the block. -/
theorem closedCore_blockTwist_eq (hd : IsCoreFun 3 d) :
    ∀ (p : ℕ) {h : ℕ} (hph : p + h ≤ g),
      closedCore d (blockTwist p h hph) = closedCore d (blockTwist 0 h (by omega))
  | 0, _, _ => rfl
  | p + 1, h, hph => by
    obtain ⟨γ, hγ⟩ := isConj_blockTwist (g := g) hph
    have := closedCore_conj hd (blockTwist_mem_secondTrivial hph) γ
    rw [hγ] at this
    rw [← this, closedCore_blockTwist_eq hd p]

/-- The core of the closed surface is an integer on the twists of the blocks. -/
theorem exists_closedCore_eq_int (hd : IsCoreFun 3 d)
    (hval : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1))
    {a : wordStabilizer g} (ha : a ∈ Subgroup.normalClosure (blockTwists g)) :
    ∃ n : ℤ, closedCore d a = n := by
  let M : Subgroup (wordStabilizer g) :=
    { carrier := {b | b ∈ secondTrivial g ∧ ∃ n : ℤ, closedCore d b = n}
      one_mem' := ⟨one_mem _, 0, by simpa using closedCore_zpow hd (one_mem _) 0⟩
      mul_mem' := fun {b c} ⟨hb, m, hm⟩ ⟨hc, n, hn⟩ => ⟨mul_mem hb hc, m + n, by
        rw [closedCore_mul hd hb hc, hm, hn, Int.cast_add]⟩
      inv_mem' := fun {b} ⟨hb, m, hm⟩ => ⟨inv_mem hb, -m, by
        rw [closedCore_inv hd hb, hm, Int.cast_neg]⟩ }
  have : M.Normal := ⟨fun b ⟨hb, n, hn⟩ q =>
    ⟨Subgroup.Normal.conj_mem inferInstance b hb q, n, by rw [closedCore_conj hd hb, hn]⟩⟩
  refine (Subgroup.normalClosure_le_normal (N := M) ?_ ha).2
  rintro _ ⟨p, h, hph, rfl⟩
  exact ⟨blockTwist_mem_secondTrivial hph, 12 * h * ((g : ℤ) - h), by
    rw [closedCore_blockTwist_eq hd, closedCore_blockTwist hval]; push_cast; rfl⟩

variable {G : Type*} [Group G] {Φ : wordStabilizer g →* G}

/-- **The core of the closed surface descends** to an invariant homomorphism to the integers. -/
theorem exists_closedCoreHom (hg : 2 ≤ g) (hΦ : Function.Surjective Φ)
    (hker : ∀ a, Φ a = 1 → ∃ w, Realises a w) (hd : IsCoreFun 3 d)
    (hval : ∀ (p h : ℕ) (hph : p + h ≤ g), d (blockTwist p h hph) = -4 * h * (h - 1)) :
    ∃ D ∈ ((Subgroup.normalClosure (blockTwists g)).map Φ).conjInvariantHoms (Multiplicative ℤ),
      ∀ (k : (Subgroup.normalClosure (blockTwists g)).map Φ) (a : wordStabilizer g),
        a ∈ secondTrivial g → Φ a = k →
          ((Multiplicative.toAdd (D k) : ℤ) : ℚ) = closedCore d a := by
  classical
  let N := Subgroup.normalClosure (blockTwists g)
  have hsec := normalClosure_blockTwists_le_secondTrivial (g := g)
  have hwell : ∀ {a b}, a ∈ secondTrivial g → b ∈ secondTrivial g → Φ a = Φ b →
      closedCore d a = closedCore d b := fun {a b} ha hb h => by
    obtain ⟨w, hw⟩ := hker (a⁻¹ * b) (by rw [map_mul, map_inv, h, inv_mul_cancel])
    have h0 := closedCore_eq_zero_of_realises hval hg hd (mul_mem (inv_mem ha) hb) hw
    rw [closedCore_mul hd (inv_mem ha) hb, closedCore_inv hd ha] at h0
    linarith
  have hlift : ∀ k : N.map Φ, ∃ a, a ∈ N ∧ Φ a = k := fun k => k.2
  choose lft hlft hΦlft using hlift
  choose n hn using fun k => exists_closedCore_eq_int hd hval (hlft k)
  have key : ∀ (k : N.map Φ) (a : wordStabilizer g), a ∈ secondTrivial g → Φ a = k →
      (n k : ℚ) = closedCore d a := fun k a ha h => by
    rw [← hn, hwell (hsec (hlft k)) ha ((hΦlft k).trans h.symm)]
  let D : N.map Φ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun k => Multiplicative.ofAdd (n k)) fun k l => by
      show Multiplicative.ofAdd (n (k * l)) = Multiplicative.ofAdd (n k + n l)
      refine congrArg Multiplicative.ofAdd ((Int.cast_inj (α := ℚ)).1 ?_)
      rw [key (k * l) (lft k * lft l) (mul_mem (hsec (hlft k)) (hsec (hlft l)))
        (by rw [map_mul, hΦlft, hΦlft, Subgroup.coe_mul]),
        closedCore_mul hd (hsec (hlft k)) (hsec (hlft l)), hn, hn, Int.cast_add]
  refine ⟨D, fun φ a b hab => ?_, fun k a ha h => key k a ha h⟩
  obtain ⟨q, rfl⟩ := hΦ φ
  refine congrArg Multiplicative.ofAdd ((Int.cast_inj (α := ℚ)).1 ?_)
  rw [key b (q * lft a * q⁻¹) (Subgroup.Normal.conj_mem inferInstance _ (hsec (hlft a)) q)
    (by rw [map_mul, map_mul, map_inv, hΦlft, hab]), closedCore_conj hd (hsec (hlft a)), ← hn]

/-- **The values of an invariant homomorphism.**  With the value `F` on the twist of one handle it
is `F h (g - h) / (g - 1)` on the twist of `h` handles. -/
theorem invariant_blockTwist (hg : 2 ≤ g) (hR : Φ (relatorConj g) = 1)
    {f : (Subgroup.normalClosure (blockTwists g)).map Φ →* Multiplicative ℤ}
    (hf : f ∈ ((Subgroup.normalClosure (blockTwists g)).map Φ).conjInvariantHoms
      (Multiplicative ℤ)) {h : ℕ} (hh : 0 + h ≤ g) :
    ((g : ℤ) - 1) * Multiplicative.toAdd
        (f ⟨_, Subgroup.mem_map_of_mem Φ (blockTwist_mem_normalClosure hh)⟩) =
      Multiplicative.toAdd (f ⟨_, Subgroup.mem_map_of_mem Φ
        (blockTwist_mem_normalClosure (show 0 + 1 ≤ g by omega))⟩) * (h * ((g : ℤ) - h)) := by
  let N := Subgroup.normalClosure (blockTwists g)
  let F : N →* Multiplicative ℤ := f.comp (Φ.subgroupMap N)
  let T : ∀ p k, p + k ≤ g → N := fun p k hpk => ⟨_, blockTwist_mem_normalClosure hpk⟩
  let V : ∀ p k, p + k ≤ g → ℤ := fun p k hpk => Multiplicative.toAdd (F (T p k hpk))
  have hconj : ∀ (q : wordStabilizer g) (a b : N), (b : wordStabilizer g) = q * a * q⁻¹ →
      F b = F a := fun q a b hab => hf (Φ q) _ _ (by
    show Φ b = Φ q * Φ a * (Φ q)⁻¹
    rw [hab, map_mul, map_mul, map_inv])
  have hplace : ∀ p k (hpk : p + k ≤ g), V p k hpk = V 0 k (by omega) := by
    intro p
    induction p with
    | zero => exact fun _ _ => rfl
    | succ p ih =>
      intro k hpk
      obtain ⟨γ, hγ⟩ := isConj_blockTwist (g := g) hpk
      rw [← ih k (by omega)]
      exact congrArg Multiplicative.toAdd (hconj γ _ (T p k (by omega)) hγ.symm).symm
  have h0 : V 0 0 (by omega) = 0 := by
    show Multiplicative.toAdd (F _) = 0
    rw [show T 0 0 (by omega) = 1 from Subtype.ext (blockTwist_zero 0 (zero_le)), map_one, toAdd_one]
  have hstep : ∀ m (hm : m + 2 ≤ g), V 0 (m + 2) (by omega) + V 0 m (by omega) +
      2 * V 0 1 (by omega) = 2 * V 0 (m + 1) (by omega) + V 0 2 (by omega) := by
    intro m hm
    obtain ⟨β, e⟩ := blockTwist_lantern hm
    let X : N := ⟨β * T 0 (m + 1) (by omega) * β⁻¹,
      Subgroup.normalClosure_normal.conj_mem _ (SetLike.coe_mem _) β⟩
    have e' : T 0 (m + 2) (by omega) * T 0 m (by omega) * T m 1 (by omega) *
        T (m + 1) 1 (by omega) = T 0 (m + 1) (by omega) * X * T m 2 (by omega) := Subtype.ext e
    have h := congrArg (fun z => Multiplicative.toAdd (F z)) e'
    simp only [map_mul, toAdd_mul, hconj β (T 0 (m + 1) (by omega)) X rfl] at h
    have a := hplace m 1 (by omega)
    have b := hplace (m + 1) 1 (by omega)
    have c := hplace m 2 (by omega)
    simp only [V] at a b c ⊢
    linarith
  have hpair : ∀ m, ∀ hm : m + 1 ≤ g,
      2 * V 0 m (by omega) = 2 * m * V 0 1 (by omega) +
          m * ((m : ℤ) - 1) * (V 0 2 (by omega) - 2 * V 0 1 (by omega)) ∧
        2 * V 0 (m + 1) (by omega) = 2 * (m + 1) * V 0 1 (by omega) +
          (m + 1) * (m : ℤ) * (V 0 2 (by omega) - 2 * V 0 1 (by omega)) := by
    intro m
    induction m with
    | zero => exact fun hm => ⟨by simp [h0], by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨i1, i2⟩ := ih (by omega)
      refine ⟨by push_cast; linear_combination i2, ?_⟩
      have := hstep m (by omega)
      push_cast
      linear_combination 2 * this + 2 * i2 - i1
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have hg0 : V 0 (k + 1) (by omega) = 0 := by
    show Multiplicative.toAdd (F _) = 0
    rw [show F (T 0 (k + 1) (by omega)) = f 1 from congrArg f (Subtype.ext (by
      show Φ (blockTwist 0 (k + 1) (zero_add (k + 1)).le) = 1
      rw [← relatorConj_eq_blockTwist, hR])), map_one, toAdd_one]
  have hk := (hpair k le_rfl).2
  rw [hg0] at hk
  have hkne : ((k : ℤ) + 1) ≠ 0 := by positivity
  have hδ : (k : ℤ) * (V 0 2 (by omega) - 2 * V 0 1 (by omega)) = -2 * V 0 1 (by omega) :=
    mul_left_cancel₀ hkne (by linear_combination -hk)
  have key : 2 * ((k : ℤ) * V 0 h hh) = 2 * (V 0 1 (by omega) * (h * ((k : ℤ) + 1 - h))) := by
    rcases Nat.lt_or_ge h (k + 1) with hlt | hge
    · linear_combination (k : ℤ) * (hpair h (by omega)).1 + (h : ℤ) * ((h : ℤ) - 1) * hδ
    · obtain rfl : h = k + 1 := by omega
      rw [hg0]
      push_cast
      ring
  push_cast
  rw [add_sub_cancel_right]
  exact mul_left_cancel₀ two_ne_zero key

/-- An invariant homomorphism is fixed by its value on the twist of one handle. -/
theorem invariant_ext (hg : 2 ≤ g) (hR : Φ (relatorConj g) = 1)
    {f f' : (Subgroup.normalClosure (blockTwists g)).map Φ →* Multiplicative ℤ}
    (hf : f ∈ ((Subgroup.normalClosure (blockTwists g)).map Φ).conjInvariantHoms
      (Multiplicative ℤ))
    (hf' : f' ∈ ((Subgroup.normalClosure (blockTwists g)).map Φ).conjInvariantHoms
      (Multiplicative ℤ))
    (h1 : f ⟨_, Subgroup.mem_map_of_mem Φ (blockTwist_mem_normalClosure
        (show 0 + 1 ≤ g by omega))⟩ =
      f' ⟨_, Subgroup.mem_map_of_mem Φ (blockTwist_mem_normalClosure
        (show 0 + 1 ≤ g by omega))⟩) : f = f' := by
  let N := Subgroup.normalClosure (blockTwists g)
  let M : Subgroup (wordStabilizer g) :=
    ((f.comp (Φ.subgroupMap N)).eqLocus (f'.comp (Φ.subgroupMap N))).map N.subtype
  have hM : ∀ {a} (ha : a ∈ N), a ∈ M ↔
      f ⟨_, Subgroup.mem_map_of_mem Φ ha⟩ = f' ⟨_, Subgroup.mem_map_of_mem Φ ha⟩ := fun {a} ha => by
    constructor
    · rintro ⟨⟨b, hb⟩, he, rfl⟩
      exact he
    · exact fun he => ⟨⟨a, ha⟩, he, rfl⟩
  have hMN : M ≤ N := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  have : M.Normal := ⟨fun a ha q => by
    have haN := hMN ha
    rw [hM (Subgroup.normalClosure_normal.conj_mem a haN q),
      hf (Φ q) ⟨_, Subgroup.mem_map_of_mem Φ haN⟩ ⟨_, _⟩ (by simp),
      hf' (Φ q) ⟨_, Subgroup.mem_map_of_mem Φ haN⟩ ⟨_, _⟩ (by simp)]
    exact (hM haN).1 ha⟩
  have hzero : ∀ k (hk : 0 + k ≤ g), blockTwist 0 k hk ∈ M := fun k hk => by
    rw [hM (blockTwist_mem_normalClosure hk)]
    refine Multiplicative.toAdd.injective
      (mul_left_cancel₀ (show ((g : ℤ) - 1) ≠ 0 by omega) ?_)
    rw [invariant_blockTwist hg hR hf hk, invariant_blockTwist hg hR hf' hk, h1]
  have hall : ∀ p k (hpk : p + k ≤ g), blockTwist p k hpk ∈ M := by
    intro p
    induction p with
    | zero => exact hzero
    | succ p ih =>
      intro k hpk
      obtain ⟨γ, hγ⟩ := isConj_blockTwist (g := g) hpk
      have h := Subgroup.Normal.conj_mem (H := M) inferInstance _ (ih k (by omega)) γ⁻¹
      rw [← hγ] at h
      simpa [mul_assoc] using h
  refine MonoidHom.ext fun ⟨x, a, ha, hx⟩ => ?_
  subst hx
  refine (hM ha).1 (Subgroup.normalClosure_le_normal (N := M) ?_ ha)
  rintro _ ⟨p, k, hpk, rfl⟩
  exact hall p k hpk

/-- **The algebra of the closed surface.**  The invariant homomorphisms of `K` form an infinite
cyclic group commensurable with one whose values on the twists are `12 h (g - h)`, which is not
trivial on an element of the third term and is trivial on the third lower central term of what acts
trivially on the classes. -/
theorem exists_closedHomomorphisms (hg : 2 ≤ g) (hΦ : Function.Surjective Φ)
    (hker : ∀ a, Φ a = 1 ↔ ∃ w, Realises a w) {K : Subgroup G}
    (hK : K = (Subgroup.normalClosure (blockTwists g)).map Φ) :
    (∃ f₀ : K →* Multiplicative ℤ, f₀ ≠ 1 ∧
      K.conjInvariantHoms (Multiplicative ℤ) = Subgroup.zpowers f₀) ∧
    ∃ D ∈ K.conjInvariantHoms (Multiplicative ℤ),
      (∀ f ∈ K.conjInvariantHoms (Multiplicative ℤ), ∃ m n : ℤ, m ≠ 0 ∧ f ^ m = D ^ n) ∧
      (∀ (k : K) (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g) (s : ℤ),
        (k : G) = Φ (q * blockTwist 0 h hh ^ s * q⁻¹) →
          Multiplicative.toAdd (D k) = s * (12 * h * ((g : ℤ) - h))) ∧
      (∃ (a : wordStabilizer g) (k : K), (k : G) = Φ a ∧ D k ≠ 1 ∧
        ∀ x, (a : Aut g) x * x⁻¹ ∈
          (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3) ∧
      ∀ (T : Subgroup (wordStabilizer g)), (∀ a ∈ T, classMatrix (a : Aut g) = 1) →
        ∀ (k : K), ∀ b ∈ T.lowerCentralSeries 2, (k : G) = Φ b → D k = 1 := by
  subst hK
  let N := Subgroup.normalClosure (blockTwists g)
  obtain ⟨d, hd, hval⟩ := exists_isCoreFun_blockTwist g
  obtain ⟨D, hD, hDv⟩ := exists_closedCoreHom hg hΦ (fun a => (hker a).1) hd hval
  have hR : Φ (relatorConj g) = 1 := (hker _).2 ⟨1, fun z => by
    have hr : Surface.surfaceRelator g ∈ JohnsonKernel.wordClosure g :=
      Subgroup.subset_normalClosure rfl
    rw [← QuotientGroup.eq, one_mul, inv_one, mul_one]
    show _ = (QuotientGroup.mk (Surface.surfaceRelator g * z * (Surface.surfaceRelator g)⁻¹) :
      _ ⧸ JohnsonKernel.wordClosure g)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).2 hr, one_mul, inv_one, mul_one]⟩
  have hvals : ∀ (k : N.map Φ) (q : wordStabilizer g) (h : ℕ) (hh : 0 + h ≤ g) (s : ℤ),
      (k : G) = Φ (q * blockTwist 0 h hh ^ s * q⁻¹) →
        Multiplicative.toAdd (D k) = s * (12 * h * ((g : ℤ) - h)) := fun k q h hh s hk => by
    have ht := blockTwist_mem_secondTrivial hh
    refine (Int.cast_inj (α := ℚ)).1 ?_
    rw [hDv k _ (Subgroup.Normal.conj_mem inferInstance _ (zpow_mem ht s) q) hk.symm,
      closedCore_conj hd (zpow_mem ht s), closedCore_zpow hd ht, closedCore_blockTwist hval]
    push_cast
    rfl
  let t : N.map Φ := ⟨_, Subgroup.mem_map_of_mem Φ
    (blockTwist_mem_normalClosure (show 0 + 1 ≤ g by omega))⟩
  have hDt : Multiplicative.toAdd (D t) = 12 * ((g : ℤ) - 1) := by
    rw [hvals t 1 1 (by omega) 1 (by simp [t])]
    simp
  let H := (N.map Φ).conjInvariantHoms (Multiplicative ℤ)
  let ev : H →* Multiplicative ℤ :=
    { toFun := fun f => f.1 t, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hev : Function.Injective ev := fun f f' h => Subtype.ext (invariant_ext hg hR f.2 f'.2 h)
  refine ⟨?_, D, hD, fun f hf => ⟨Multiplicative.toAdd (D t), Multiplicative.toAdd (f t),
    by rw [hDt]; omega, ?_⟩, hvals, ?_, fun T hT k b hb hk => ?_⟩
  · obtain ⟨f₀, hf₀⟩ := (isCyclic_of_injective ev hev).exists_generator
    refine ⟨f₀.1, fun h1 => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hf₀ ⟨D, hD⟩)
      have : D = 1 := by
        have := congrArg Subtype.val hm
        simpa [h1] using this.symm
      rw [this] at hDt
      simp at hDt
      omega
    · refine le_antisymm (fun f hf => ?_) (Subgroup.zpowers_le.2 f₀.2)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hf₀ ⟨f, hf⟩)
      exact ⟨m, congrArg Subtype.val hm⟩
  · refine invariant_ext hg hR (zpow_mem hf _) (zpow_mem hD _) ?_
    have e1 := map_zpow ev ⟨f, hf⟩ (Multiplicative.toAdd (D t))
    have e2 := map_zpow ev ⟨D, hD⟩ (Multiplicative.toAdd (f t))
    refine (e1.trans (Eq.trans ?_ e2.symm) :)
    refine Multiplicative.toAdd.injective ?_
    simp only [ev, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_zpow, smul_eq_mul]
    ring
  · obtain ⟨a, ha, ha3, hne⟩ := exists_thirdTerm_apply_ne_zero hg
    refine ⟨a, ⟨_, Subgroup.mem_map_of_mem Φ ha⟩, rfl, fun h1 => hne d hd hval ?_, ha3⟩
    have h := hDv ⟨_, Subgroup.mem_map_of_mem Φ ha⟩ a
      (normalClosure_blockTwists_le_secondTrivial ha) rfl
    rw [h1, toAdd_one, Int.cast_zero, closedCore_of_thirdTrivial d ha3] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (by positivity)
  · have h3 := trivial_of_mem_lowerCentralSeries hT 2 b hb
    have h2 : b ∈ secondTrivial g := fun x => Subgroup.lowerCentralSeries_antitone _ (by omega) (h3 x)
    have h := hDv k b h2 hk.symm
    rw [closedCore_of_thirdTrivial d h3,
      (hd.mem_zeroSubgroup.1 (hd.apply_lowerCentralSeries_two hT hb)).2, mul_zero,
      Int.cast_eq_zero] at h
    exact Multiplicative.toAdd.injective h

end FiniteTypeFoundations.MoritaCore
