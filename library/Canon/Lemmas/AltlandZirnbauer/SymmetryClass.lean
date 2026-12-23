import Canon.AltlandZirnbauer.SymmetryClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Classification of twisted extensions of subgroups of the Klein four-group

A twisted extension of a subgroup of `{1, T, C, S}` by the circle is isomorphic to a standard
model, determined by two signs which are the squares of the lifts of `T` and `C`: the lifts of the
generators can be rescaled so that they commute and, where the element is unitary, square to `1`.

## Main results

* `AltlandZirnbauer.TwistedExtension.existsUnique_hasLiftSquare`: the square of a lift.
* `AltlandZirnbauer.TwistedExtension.exists_iso_model`: the classification by signs.
* `AltlandZirnbauer.CartanLabel.existsUnique_describes`: every extension has exactly one label.
* `AltlandZirnbauer.CartanLabel.iso_of_describes`: the label determines the class.
-/

noncomputable section

namespace AltlandZirnbauer

theorem signAct_one (z : Circle) : signAct 1 z = z := by
  simp [signAct]

theorem signAct_neg_one (z : Circle) : signAct (-1) z = z⁻¹ := by
  simp [signAct]

theorem signAct_mul (s : ℤˣ) (z w : Circle) : signAct s (z * w) = signAct s z * signAct s w :=
  mul_zpow z w _

theorem signAct_mul_sign (s t : ℤˣ) (z : Circle) :
    signAct (s * t) z = signAct s (signAct t z) := by
  rw [signAct, signAct, signAct, Units.val_mul, mul_comm, zpow_mul]

theorem signCircle_inv (ε : ℤˣ) : (signCircle ε)⁻¹ = signCircle ε := by
  rw [← map_inv, Int.units_inv_eq_self]

theorem signAct_signCircle (s ε : ℤˣ) : signAct s (signCircle ε) = signCircle ε := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [signAct_one]
  · rw [signAct_neg_one, signCircle_inv]

theorem signCircle_injective : Function.Injective signCircle := by
  intro a b h
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
  · rfl
  · exfalso; simp [signCircle, Circle.ext_iff] at h; norm_num at h
  · exfalso; simp [signCircle, Circle.ext_iff] at h; norm_num at h
  · rfl

/-- The points of the circle fixed by inversion are the two signs. -/
theorem exists_signCircle_eq {z : Circle} (h : z⁻¹ = z) : ∃ ε : ℤˣ, signCircle ε = z := by
  have hz : (z : ℂ) * z = 1 := by
    have : z * z = 1 := by
      calc z * z = z⁻¹ * z := by rw [h]
        _ = 1 := inv_mul_cancel z
    exact_mod_cast congrArg (fun w : Circle => (w : ℂ)) this
  rcases mul_self_eq_one_iff.1 hz with h1 | h1
  · exact ⟨1, by rw [map_one]; exact Circle.ext h1.symm⟩
  · exact ⟨-1, Circle.ext (by simp [signCircle, h1])⟩

/-- Every point of the circle has a square root. -/
theorem exists_mul_self_eq (z : Circle) : ∃ w : Circle, w * w = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t / 2), by rw [← Circle.exp_add, add_halves]⟩

theorem chiral_mem_or (g : KleinGroup) :
    g = 1 ∨ g = timeReversal ∨ g = particleHole ∨ g = chiral := by
  rcases g with ⟨a, b⟩
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [timeReversal, particleHole, chiral, Prod.ext_iff]

/-- A subgroup of the Klein four-group is one of the five subgroups, told apart by whether it
contains `T`, `C` and `S`. -/
theorem subgroup_cases (A : Subgroup KleinGroup) :
    A = ⊥ ∨ A = Subgroup.zpowers chiral ∨ A = Subgroup.zpowers timeReversal ∨
      A = Subgroup.zpowers particleHole ∨ A = ⊤ := by
  have key : ∀ x ∈ A, x ≠ 1 → (∀ y ∈ A, y = 1 ∨ y = x) → A = Subgroup.zpowers x := by
    intro x hx _ h
    refine le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.2 hx)
    rcases h y hy with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  have hT : timeReversal * particleHole = chiral := by decide
  have hS : timeReversal * chiral = particleHole := by decide
  have hC : particleHole * chiral = timeReversal := by decide
  by_cases ht : timeReversal ∈ A <;> by_cases hc : particleHole ∈ A
  · refine Or.inr (Or.inr (Or.inr (Or.inr ((Subgroup.eq_top_iff' A).2 fun x => ?_))))
    rcases chiral_mem_or x with rfl | rfl | rfl | rfl
    exacts [one_mem _, ht, hc, hT ▸ A.mul_mem ht hc]
  · refine Or.inr (Or.inr (Or.inl (key _ ht (by decide) fun y hy => ?_)))
    rcases chiral_mem_or y with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, absurd hy hc, absurd (hS ▸ A.mul_mem ht hy) hc]
  · refine Or.inr (Or.inr (Or.inr (Or.inl (key _ hc (by decide) fun y hy => ?_))))
    rcases chiral_mem_or y with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, absurd hy ht, Or.inr rfl, absurd (hC ▸ A.mul_mem hc hy) ht]
  · by_cases hs : chiral ∈ A
    · refine Or.inr (Or.inl (key _ hs (by decide) fun y hy => ?_))
      rcases chiral_mem_or y with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hy ht, absurd hy hc, Or.inr rfl]
    · refine Or.inl ((Subgroup.eq_bot_iff_forall A).2 fun y hy => ?_)
      rcases chiral_mem_or y with rfl | rfl | rfl | rfl
      exacts [rfl, absurd hy ht, absurd hy hc, absurd hy hs]

/-- An element of the subgroup generated by an involution of the Klein group is `1` or that
involution. -/
theorem eq_one_or_eq_of_mem_zpowers {g x : KleinGroup} (hx : x ∈ Subgroup.zpowers g) :
    x = 1 ∨ x = g := by
  obtain ⟨k, rfl⟩ := hx
  have hg : g * g = 1 := by rcases chiral_mem_or g with rfl | rfl | rfl | rfl <;> decide
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact Or.inl (by show g ^ (2 * m) = 1; rw [zpow_mul, zpow_two, hg, one_zpow])
  · exact Or.inr (by show g ^ (2 * m + 1) = g; rw [zpow_add, zpow_mul, zpow_two, hg, one_zpow,
      one_mul, zpow_one])

/-- The bimultiplicative sign of a pair of elements that is `a` on `(T, T)`, `b` on `(C, C)` and
trivial on `(T, C)` and `(C, T)`. -/
def signPairing (a b : ℤˣ) (g h : KleinGroup) : ℤˣ :=
  (if g.1 * g.2 = -1 ∧ h.1 * h.2 = -1 then a else 1) *
    (if g.2 = -1 ∧ h.2 = -1 then b else 1)

theorem signPairing_mul_left : ∀ (a b : ℤˣ) (g h k : KleinGroup),
    signPairing a b (g * h) k = signPairing a b g k * signPairing a b h k := by
  decide

theorem signPairing_mul_right : ∀ (a b : ℤˣ) (g h k : KleinGroup),
    signPairing a b g (h * k) = signPairing a b g h * signPairing a b g k := by
  decide

theorem signPairing_one_left : ∀ (a b : ℤˣ) (g : KleinGroup), signPairing a b 1 g = 1 := by
  decide

theorem signPairing_one_right : ∀ (a b : ℤˣ) (g : KleinGroup), signPairing a b g 1 = 1 := by
  decide

theorem signPairing_timeReversal :
    ∀ a b : ℤˣ, signPairing a b timeReversal timeReversal = a := by
  decide

theorem signPairing_particleHole :
    ∀ a b : ℤˣ, signPairing a b particleHole particleHole = b := by
  decide

/-- The carrier of the model extension with signs `a`, `b`. -/
structure SignPairExtension (A : Subgroup KleinGroup) (a b : ℤˣ) where
  /-- The coordinate on the circle. -/
  circle : Circle
  /-- The element of the base. -/
  base : A

namespace SignPairExtension

variable {A : Subgroup KleinGroup} {a b : ℤˣ}

theorem ext' {x y : SignPairExtension A a b} (h₁ : x.circle = y.circle) (h₂ : x.base = y.base) :
    x = y := by
  cases x; cases y; simp_all

instance : Mul (SignPairExtension A a b) :=
  ⟨fun x y => ⟨x.circle * signAct (restrictedSign A x.base) y.circle *
    signCircle (signPairing a b x.base y.base), x.base * y.base⟩⟩

instance : One (SignPairExtension A a b) := ⟨⟨1, 1⟩⟩

instance : Inv (SignPairExtension A a b) :=
  ⟨fun x => ⟨(signAct (restrictedSign A x.base) x.circle)⁻¹ *
    signCircle (signPairing a b x.base x.base), x.base⁻¹⟩⟩

theorem mul_def (x y : SignPairExtension A a b) : x * y =
    ⟨x.circle * signAct (restrictedSign A x.base) y.circle *
      signCircle (signPairing a b x.base y.base), x.base * y.base⟩ :=
  rfl

instance : Group (SignPairExtension A a b) :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine ext' ?_ (mul_assoc _ _ _)
      simp only [mul_def, map_mul, Subgroup.coe_mul, signPairing_mul_left, signPairing_mul_right,
        signAct_mul, signAct_signCircle, signAct_mul_sign]
      ac_rfl)
    (fun x => by
      refine ext' ?_ (one_mul _)
      show (1 : Circle) * signAct (restrictedSign A 1) x.circle *
        signCircle (signPairing a b ((1 : A) : KleinGroup) x.base) = x.circle
      simp [signPairing_one_left, signAct_one])
    (fun x => by
      refine ext' ?_ (inv_mul_cancel _)
      show (signAct (restrictedSign A x.base) x.circle)⁻¹ *
          signCircle (signPairing a b x.base x.base) *
          signAct (restrictedSign A x.base⁻¹) x.circle *
          signCircle (signPairing a b ((x.base⁻¹ : A) : KleinGroup) x.base) = 1
      have h : (x.base : KleinGroup)⁻¹ = x.base := Prod.ext (Int.units_inv_eq_self _)
        (Int.units_inv_eq_self _)
      have h' : x.base⁻¹ = x.base := Subtype.ext h
      rw [h']
      calc (signAct (restrictedSign A x.base) x.circle)⁻¹ *
              signCircle (signPairing a b x.base x.base) *
              signAct (restrictedSign A x.base) x.circle *
              signCircle (signPairing a b x.base x.base)
          = signCircle (signPairing a b x.base x.base) *
              signCircle (signPairing a b x.base x.base) := by
            rw [mul_right_comm (signAct (restrictedSign A x.base) x.circle)⁻¹, inv_mul_cancel, one_mul]
        _ = 1 := by rw [← map_mul, Int.units_mul_self, map_one])

end SignPairExtension

namespace TwistedExtension

section

variable {A : Type*} [Group A] {φ : A →* ℤˣ} (τ : TwistedExtension φ)

/-- Moving an element of the circle to the left of an element of the extension. -/
theorem mul_inl (e : τ.carrier) (z : Circle) :
    e * τ.ext.inl z = τ.ext.inl (signAct (φ (τ.ext.rightHom e)) z) * e := by
  rw [← τ.conj_inl, inv_mul_cancel_right]

theorem exists_eq_inl_mul {e e' : τ.carrier} (h : τ.ext.rightHom e = τ.ext.rightHom e') :
    ∃ z : Circle, e = τ.ext.inl z * e' := by
  have hm : e * e'⁻¹ ∈ τ.ext.inl.range := by
    rw [τ.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hm
  exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩

/-- The square of a lift of an involution lies in the circle. -/
theorem exists_mul_self_eq_inl {e : τ.carrier} {g : A} (he : τ.ext.rightHom e = g)
    (hg : g * g = 1) : ∃ z : Circle, e * e = τ.ext.inl z := by
  obtain ⟨z, hz⟩ := τ.exists_eq_inl_mul (e := e * e) (e' := 1) (by rw [map_mul, he, hg, map_one])
  exact ⟨z, by rwa [mul_one] at hz⟩

/-- For an antiunitary involution the square of a lift is a sign, the same for all lifts. -/
theorem existsUnique_hasLiftSquare {g : A} (hg : φ g = -1) (hg' : g * g = 1) :
    ∃! ε : ℤˣ, τ.HasLiftSquare g ε := by
  obtain ⟨e, he⟩ := τ.ext.rightHom_surjective g
  obtain ⟨z, hz⟩ := τ.exists_mul_self_eq_inl he hg'
  have hfix : z⁻¹ = z := by
    apply τ.ext.inl_injective
    rw [← signAct_neg_one, ← hg, ← he, ← τ.conj_inl, ← hz]
    group
  obtain ⟨ε, rfl⟩ := exists_signCircle_eq hfix
  refine ⟨ε, fun e' he' => ?_, fun ε' h => ?_⟩
  · obtain ⟨w, rfl⟩ := τ.exists_eq_inl_mul (he'.trans he.symm)
    calc τ.ext.inl w * e * (τ.ext.inl w * e)
        = τ.ext.inl w * (e * τ.ext.inl w) * e := by simp only [mul_assoc]
      _ = τ.ext.inl (w * w⁻¹) * (e * e) := by
          rw [τ.mul_inl, he, hg, signAct_neg_one, map_mul]; simp only [mul_assoc]
      _ = τ.ext.inl (signCircle ε) := by rw [mul_inv_cancel, map_one, one_mul, hz]
  · exact signCircle_injective (τ.ext.inl_injective ((h e he).symm.trans hz))

/-- Rescaling a lift of a unitary involution makes its square `1`. -/
theorem exists_lift_mul_self_eq_one {g : A} (hg : φ g = 1) (hg' : g * g = 1) :
    ∃ e : τ.carrier, τ.ext.rightHom e = g ∧ e * e = 1 := by
  obtain ⟨e, he⟩ := τ.ext.rightHom_surjective g
  obtain ⟨z, hz⟩ := τ.exists_mul_self_eq_inl he hg'
  obtain ⟨w, hw⟩ := exists_mul_self_eq z⁻¹
  refine ⟨τ.ext.inl w * e, by simp [he], ?_⟩
  calc τ.ext.inl w * e * (τ.ext.inl w * e)
      = τ.ext.inl w * (e * τ.ext.inl w) * e := by simp only [mul_assoc]
    _ = τ.ext.inl (w * w) * (e * e) := by
        rw [τ.mul_inl, he, hg, signAct_one, map_mul]; simp only [mul_assoc]
    _ = 1 := by rw [hw, hz, ← map_mul, inv_mul_cancel, map_one]

/-- Two lifts of commuting antiunitary elements can be rescaled so that they commute. -/
theorem exists_commuting_lifts {g h : A} (hh : φ h = -1) (hgh : g * h = h * g) :
    ∃ t c : τ.carrier, τ.ext.rightHom t = g ∧ τ.ext.rightHom c = h ∧ c * t = t * c := by
  obtain ⟨t, ht⟩ := τ.ext.rightHom_surjective g
  obtain ⟨c, hc⟩ := τ.ext.rightHom_surjective h
  obtain ⟨z, hz⟩ := τ.exists_eq_inl_mul (e := c * t) (e' := t * c)
    (by rw [map_mul, map_mul, ht, hc, hgh])
  obtain ⟨w, hw⟩ := exists_mul_self_eq z
  refine ⟨τ.ext.inl w * t, c, by simp [ht], hc, ?_⟩
  calc c * (τ.ext.inl w * t) = τ.ext.inl w⁻¹ * (c * t) := by
        rw [← mul_assoc, τ.mul_inl, hc, hh, signAct_neg_one, mul_assoc]
    _ = τ.ext.inl (w⁻¹ * z) * (t * c) := by rw [hz, map_mul, mul_assoc]
    _ = τ.ext.inl w * t * c := by rw [← hw, inv_mul_cancel_left, mul_assoc]

theorem hasLiftSquare_of_iso {τ τ' : TwistedExtension φ} (h : τ.Iso τ') {g : A} {ε : ℤˣ}
    (hε : τ.HasLiftSquare g ε) : τ'.HasLiftSquare g ε := by
  obtain ⟨f⟩ := h
  intro e he
  obtain ⟨e₀, rfl⟩ := EquivLike.surjective f e
  rw [f.rightHom_map] at he
  rw [← map_mul, hε e₀ he, f.map_inl]

/-- Two twisted extensions with sections of equal multiplication table are isomorphic. -/
theorem iso_of_sections {τ τ' : TwistedExtension φ} (s : A → τ.carrier) (s' : A → τ'.carrier)
    (hs : ∀ a, τ.ext.rightHom (s a) = a) (hs' : ∀ a, τ'.ext.rightHom (s' a) = a)
    (f : A → A → Circle) (hf : ∀ a b, s a * s b = τ.ext.inl (f a b) * s (a * b))
    (hf' : ∀ a b, s' a * s' b = τ'.ext.inl (f a b) * s' (a * b)) : τ.Iso τ' := by
  have hn : ∀ e : τ.carrier, ∃ z, e = τ.ext.inl z * s (τ.ext.rightHom e) :=
    fun e => τ.exists_eq_inl_mul (hs _).symm
  choose n hn using hn
  have uniq : ∀ (z : Circle) (a : A), n (τ.ext.inl z * s a) = z := fun z a => by
    have h := hn (τ.ext.inl z * s a)
    rw [map_mul, GroupExtension.rightHom_inl, one_mul, hs] at h
    exact τ.ext.inl_injective (mul_right_cancel h).symm
  let F : τ.carrier → τ'.carrier := fun e => τ'.ext.inl (n e) * s' (τ.ext.rightHom e)
  have hF : ∀ (z : Circle) (a : A), F (τ.ext.inl z * s a) = τ'.ext.inl z * s' a := fun z a => by
    simp only [F, uniq, map_mul, GroupExtension.rightHom_inl, one_mul, hs]
  have prod : ∀ (ρ : TwistedExtension φ) (r : A → ρ.carrier) (_ : ∀ a, ρ.ext.rightHom (r a) = a)
      (_ : ∀ a b, r a * r b = ρ.ext.inl (f a b) * r (a * b)) (z w : Circle) (a b : A),
      ρ.ext.inl z * r a * (ρ.ext.inl w * r b) =
        ρ.ext.inl (z * signAct (φ a) w * f a b) * r (a * b) := by
    intro ρ r hr hrf z w a b
    calc ρ.ext.inl z * r a * (ρ.ext.inl w * r b)
        = ρ.ext.inl z * (r a * ρ.ext.inl w) * r b := by simp only [mul_assoc]
      _ = ρ.ext.inl z * ρ.ext.inl (signAct (φ a) w) * (r a * r b) := by
          rw [ρ.mul_inl, hr]; simp only [mul_assoc]
      _ = _ := by rw [hrf, map_mul, map_mul]; simp only [mul_assoc]
  have hmul : ∀ x y, F (x * y) = F x * F y := fun x y => by
    have hx := hn x
    have hy := hn y
    rw [hx, hy, prod τ s hs hf, hF, hF, hF, prod τ' s' hs' hf']
  have h1 : F 1 = 1 := mul_left_cancel (a := F 1) (by rw [← hmul, one_mul, mul_one])
  refine ⟨GroupExtension.Equiv.ofMonoidHom ⟨⟨F, h1⟩, hmul⟩ ?_ ?_⟩
  · ext z
    show F (τ.ext.inl z) = τ'.ext.inl z
    -- write `z` as a multiple of the section at `1`
    have hs1 : τ.ext.inl (f 1 1) = s 1 := by
      refine (mul_right_cancel (b := s 1) ?_).symm
      simpa using hf 1 1
    have hs1' : τ'.ext.inl (f 1 1) = s' 1 := by
      refine (mul_right_cancel (b := s' 1) ?_).symm
      simpa using hf' 1 1
    have hz : τ.ext.inl z = τ.ext.inl (z * (f 1 1)⁻¹) * s 1 := by
      rw [← hs1, ← map_mul, inv_mul_cancel_right]
    rw [hz, hF, ← hs1', ← map_mul, inv_mul_cancel_right]
  · ext e
    show τ'.ext.rightHom (F e) = τ.ext.rightHom e
    simp only [F, map_mul, GroupExtension.rightHom_inl, one_mul, hs']

end

variable (A : Subgroup KleinGroup) (a b : ℤˣ)

/-- The model twisted extension with signs `a` at `T` and `b` at `C`. -/
def model : TwistedExtension (restrictedSign A) where
  carrier := SignPairExtension A a b
  ext :=
    { inl :=
        { toFun := fun z => ⟨z, 1⟩
          map_one' := rfl
          map_mul' := fun z w => SignPairExtension.ext'
            (by simp [SignPairExtension.mul_def, signPairing_one_left, signAct_one])
            (one_mul 1).symm }
      rightHom :=
        { toFun := SignPairExtension.base
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      inl_injective := fun z w h => congrArg SignPairExtension.circle h
      range_inl_eq_ker_rightHom := by
        ext x
        refine ⟨?_, fun hx => ⟨x.circle, SignPairExtension.ext' rfl hx.symm⟩⟩
        rintro ⟨z, rfl⟩
        rfl
      rightHom_surjective := fun g => ⟨⟨1, g⟩, rfl⟩ }
  conj_inl e z := by
    rw [mul_inv_eq_iff_eq_mul]
    refine SignPairExtension.ext' ?_ (by show e.base * 1 = 1 * e.base; simp)
    show e.circle * signAct (restrictedSign A e.base) z *
        signCircle (signPairing a b e.base ((1 : A) : KleinGroup)) =
      signAct (restrictedSign A e.base) z * signAct (restrictedSign A 1) e.circle *
        signCircle (signPairing a b ((1 : A) : KleinGroup) e.base)
    simp [signPairing_one_left, signPairing_one_right, signAct_one, mul_comm]

/-- The standard section of the model. -/
def modelSection (g : A) : (model A a b).carrier :=
  (⟨1, g⟩ : SignPairExtension A a b)

theorem modelSection_mul (g h : A) : modelSection A a b g * modelSection A a b h =
    (model A a b).ext.inl (signCircle (signPairing a b g h)) * modelSection A a b (g * h) := by
  refine SignPairExtension.ext' ?_ (one_mul (g * h)).symm
  show (1 : Circle) * signAct (restrictedSign A g) 1 * signCircle (signPairing a b g h) =
    signCircle (signPairing a b g h) * signAct (restrictedSign A 1) 1 *
      signCircle (signPairing a b ((1 : A) : KleinGroup) ((g * h : A) : KleinGroup))
  simp [signPairing_one_left, signAct]

/-- In the model the lifts of an antiunitary element square to its sign. -/
theorem hasLiftSquare_model (g : A) (hg : restrictedSign A g = -1) :
    (model A a b).HasLiftSquare g (signPairing a b g g) := by
  rintro ⟨z, x⟩ (rfl : x = g)
  refine SignPairExtension.ext' ?_ (Subtype.ext ?_)
  · show z * signAct (restrictedSign A x) z * signCircle (signPairing a b x x) =
      signCircle (signPairing a b x x)
    rw [hg, signAct_neg_one, mul_inv_cancel, one_mul]
  · exact Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)

variable {A}

/-- An extension of the subgroup generated by one involution is a model, once the square of some
lift is the sign of that involution. -/
theorem iso_model_zpowers {g : KleinGroup} (hA : A = Subgroup.zpowers g) (hg : g ≠ 1)
    (τ : TwistedExtension (restrictedSign A)) {e : τ.carrier}
    (he : (τ.ext.rightHom e : KleinGroup) = g)
    (hsq : e * e = τ.ext.inl (signCircle (signPairing a b g g))) :
    τ.Iso (model A a b) := by
  classical
  let s : A → τ.carrier := fun x => if (x : KleinGroup) = 1 then 1 else e
  have hmem : ∀ x : A, (x : KleinGroup) = 1 ∨ (x : KleinGroup) = g := fun x =>
    eq_one_or_eq_of_mem_zpowers (by rw [← hA]; exact x.2)
  refine iso_of_sections s (modelSection A a b) (fun x => ?_) (fun x => rfl)
    (fun x y => signCircle (signPairing a b x y)) (fun x y => ?_) (modelSection_mul A a b)
  · rcases hmem x with h | h
    · simp only [s, h, if_true, map_one]
      exact Subtype.ext h.symm
    · simp only [s, h, if_neg hg]
      exact Subtype.ext (he.trans h.symm)
  · have hgg : g * g = 1 := Prod.ext (Int.units_mul_self _) (Int.units_mul_self _)
    rcases hmem x with h | h <;> rcases hmem y with h' | h' <;>
      simp [-OneMemClass.coe_eq_one, s, Subgroup.coe_mul, h, h', hg, hgg, hsq, signPairing_one_left, signPairing_one_right]

/-- The classification: every twisted extension is a model, with trivial sign at the antiunitary
elements that are absent. -/
theorem exists_iso_model (τ : TwistedExtension (restrictedSign A)) :
    ∃ a b : ℤˣ, (timeReversal ∉ A → a = 1) ∧ (particleHole ∉ A → b = 1) ∧
      τ.Iso (model A a b) := by
  classical
  have inv : ∀ g : A, g * g = 1 := fun g =>
    Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _))
  rcases subgroup_cases A with hA | hA | hA | hA | hA
  · refine ⟨1, 1, fun _ => rfl, fun _ => rfl, iso_of_sections (fun _ => 1) (modelSection A 1 1)
      (fun x => ?_) (fun x => rfl) (fun x y => signCircle (signPairing 1 1 x y)) (fun x y => ?_)
      (modelSection_mul A 1 1)⟩
    · subst hA
      rw [map_one]
      exact Subsingleton.elim _ _
    · have hx : (x : KleinGroup) = 1 := Subgroup.mem_bot.1 (hA ▸ x.2)
      simp [hx, signPairing_one_left]
  · have hm : chiral ∈ A := hA ▸ Subgroup.mem_zpowers chiral
    obtain ⟨e, he, hsq⟩ := τ.exists_lift_mul_self_eq_one (g := ⟨chiral, hm⟩) rfl (inv _)
    refine ⟨1, 1, fun _ => rfl, fun _ => rfl,
      iso_model_zpowers 1 1 hA (by decide) τ (congrArg Subtype.val he) ?_⟩
    rw [hsq, show signPairing 1 1 chiral chiral = 1 from by decide, map_one, map_one]
  · have hm : timeReversal ∈ A := hA ▸ Subgroup.mem_zpowers timeReversal
    obtain ⟨ε, hε, -⟩ := τ.existsUnique_hasLiftSquare (g := ⟨timeReversal, hm⟩) rfl (inv _)
    obtain ⟨e, he⟩ := τ.ext.rightHom_surjective ⟨timeReversal, hm⟩
    refine ⟨ε, 1, fun h => absurd hm h, fun _ => rfl,
      iso_model_zpowers ε 1 hA (by decide) τ (congrArg Subtype.val he) ?_⟩
    rw [hε e he, signPairing_timeReversal]
  · have hm : particleHole ∈ A := hA ▸ Subgroup.mem_zpowers particleHole
    obtain ⟨ε, hε, -⟩ := τ.existsUnique_hasLiftSquare (g := ⟨particleHole, hm⟩) rfl (inv _)
    obtain ⟨e, he⟩ := τ.ext.rightHom_surjective ⟨particleHole, hm⟩
    refine ⟨1, ε, fun _ => rfl, fun h => absurd hm h,
      iso_model_zpowers 1 ε hA (by decide) τ (congrArg Subtype.val he) ?_⟩
    rw [hε e he, signPairing_particleHole]
  · have hT : timeReversal ∈ A := hA ▸ Subgroup.mem_top _
    have hC : particleHole ∈ A := hA ▸ Subgroup.mem_top _
    obtain ⟨t, c, ht, hc, hct⟩ := τ.exists_commuting_lifts (g := ⟨timeReversal, hT⟩)
      (h := ⟨particleHole, hC⟩) rfl (mul_comm _ _)
    obtain ⟨a, ha, -⟩ := τ.existsUnique_hasLiftSquare (g := ⟨timeReversal, hT⟩) rfl (inv _)
    obtain ⟨b, hb, -⟩ := τ.existsUnique_hasLiftSquare (g := ⟨particleHole, hC⟩) rfl (inv _)
    have htt := ha t ht
    have hcc := hb c hc
    let s : A → τ.carrier := fun x =>
      (if (x : KleinGroup).1 * (x : KleinGroup).2 = -1 then t else 1) *
        (if (x : KleinGroup).2 = -1 then c else 1)
    refine ⟨a, b, fun h => absurd hT h, fun h => absurd hC h, iso_of_sections s
      (modelSection A a b) (fun x => ?_) (fun x => rfl)
      (fun x y => signCircle (signPairing a b x y)) (fun x y => ?_) (modelSection_mul A a b)⟩
    · refine Subtype.ext ?_
      rcases chiral_mem_or (x : KleinGroup) with h | h | h | h <;>
        simp [s, h, ht, hc, timeReversal, particleHole, chiral]
    · have central : ∀ (ε : ℤˣ) (u : τ.carrier),
          u * τ.ext.inl (signCircle ε) = τ.ext.inl (signCircle ε) * u := fun ε u => by
        rw [τ.mul_inl, signAct_signCircle]
      have hctx : ∀ u, c * (t * u) = t * (c * u) := fun u => by rw [← mul_assoc, hct, mul_assoc]
      have httx : ∀ u, t * (t * u) = τ.ext.inl (signCircle a) * u := fun u => by
        rw [← mul_assoc, htt]
      have hbx : ∀ u, t * (τ.ext.inl (signCircle b) * u) = τ.ext.inl (signCircle b) * (t * u) :=
        fun u => by rw [← mul_assoc, central, mul_assoc]
      have hbt := central b t
      have hab := central a (τ.ext.inl (signCircle b))
      rcases chiral_mem_or (x : KleinGroup) with h | h | h | h <;>
        rcases chiral_mem_or (y : KleinGroup) with h' | h' | h' | h' <;>
        simp [-OneMemClass.coe_eq_one, s, Subgroup.coe_mul, h, h', timeReversal, particleHole, chiral, signPairing,
          mul_assoc, hctx, httx, hbx, htt, hcc, hct, hbt, hab]

end TwistedExtension

namespace CartanLabel

open TwistedExtension

theorem timeReversal_mem_symmetries (L : CartanLabel) :
    timeReversal ∈ L.symmetries ↔ L.timeReversalSquare.isSome := by
  rcases L with - | - | r
  · simp [symmetries, timeReversalSquare, timeReversal]
  · exact ⟨fun h => absurd (eq_one_or_eq_of_mem_zpowers h) (by decide),
      fun h => absurd h (by simp [timeReversalSquare])⟩
  · cases r <;> simp only [symmetries, timeReversalSquare, Option.isSome_some, Option.isSome_none,
      Bool.false_eq_true, iff_false, Subgroup.mem_zpowers, Subgroup.mem_top]
    all_goals exact fun h => absurd (eq_one_or_eq_of_mem_zpowers h) (by decide)

theorem particleHole_mem_symmetries (L : CartanLabel) :
    particleHole ∈ L.symmetries ↔ L.particleHoleSquare.isSome := by
  rcases L with - | - | r
  · simp [symmetries, particleHoleSquare, particleHole]
  · exact ⟨fun h => absurd (eq_one_or_eq_of_mem_zpowers h) (by decide),
      fun h => absurd h (by simp [particleHoleSquare])⟩
  · cases r <;> simp only [symmetries, particleHoleSquare, Option.isSome_some, Option.isSome_none,
      Bool.false_eq_true, iff_false, Subgroup.mem_zpowers, Subgroup.mem_top]
    all_goals exact fun h => absurd (eq_one_or_eq_of_mem_zpowers h) (by decide)

/-- A label is determined by its subgroup and its two squares. -/
theorem eq_of_squares {L L' : CartanLabel} (h : L.symmetries = L'.symmetries)
    (ht : L.timeReversalSquare = L'.timeReversalSquare)
    (hc : L.particleHoleSquare = L'.particleHoleSquare) : L = L' := by
  have hne : (⊥ : Subgroup KleinGroup) ≠ Subgroup.zpowers chiral := fun he =>
    absurd (Subgroup.mem_bot.1 (he.symm ▸ Subgroup.mem_zpowers chiral)) (by decide)
  rcases L with - | - | r <;> rcases L' with - | - | r'
  · rfl
  · exact absurd h hne
  · cases r' <;> simp_all [timeReversalSquare, particleHoleSquare]
  · exact absurd h.symm hne
  · rfl
  · cases r' <;> simp_all [timeReversalSquare, particleHoleSquare]
  · cases r <;> simp_all [timeReversalSquare, particleHoleSquare]
  · cases r <;> simp_all [timeReversalSquare, particleHoleSquare]
  · cases r <;> cases r' <;> simp_all [timeReversalSquare, particleHoleSquare]

/-- Every pair of a subgroup and signs that are trivial at absent elements comes from a label. -/
theorem exists_label (A : Subgroup KleinGroup) (a b : ℤˣ) :
    ∃ L : CartanLabel, L.symmetries = A ∧ (∀ ε ∈ L.timeReversalSquare, ε = a) ∧
      ∀ ε ∈ L.particleHoleSquare, ε = b := by
  rcases subgroup_cases A with hA | hA | hA | hA | hA <;> subst hA
  · exact ⟨.A, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
  · exact ⟨.AIII, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
  · rcases Int.units_eq_one_or a with rfl | rfl
    · exact ⟨.real .AI, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
    · exact ⟨.real .AII, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
  · rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨.real .D, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
    · exact ⟨.real .C, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
  · rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · exact ⟨.real .BDI, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
    · exact ⟨.real .CI, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
    · exact ⟨.real .DIII, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩
    · exact ⟨.real .CII, rfl, by simp [timeReversalSquare], by simp [particleHoleSquare]⟩

theorem antiunitary_eq {A : Subgroup KleinGroup} {g : A}
    (hg : (g : KleinGroup) = timeReversal ∨ (g : KleinGroup) = particleHole) :
    restrictedSign A g = -1 := by
  rcases hg with h | h <;> simp [restrictedSign, h, timeReversal, particleHole]

/-- The lifts in a twisted extension of a label's subgroup determine the label. -/
theorem existsUnique_describes {A : Subgroup KleinGroup}
    (τ : TwistedExtension (restrictedSign A)) : ∃! L : CartanLabel, L.Describes A τ := by
  obtain ⟨a, b, -, -, h⟩ := τ.exists_iso_model
  have h' : (model A a b).Iso τ := (isoSetoid (restrictedSign A)).iseqv.symm h
  obtain ⟨L, hL, hta, hcb⟩ := exists_label A a b
  refine ⟨L, ⟨hL.symm, fun g ε hε hg => ?_, fun g ε hε hg => ?_⟩, fun L' hL' => ?_⟩
  · have := hasLiftSquare_of_iso h' (hasLiftSquare_model A a b g (antiunitary_eq (.inl hg)))
    rwa [hg, signPairing_timeReversal, ← hta ε hε] at this
  · have := hasLiftSquare_of_iso h' (hasLiftSquare_model A a b g (antiunitary_eq (.inr hg)))
    rwa [hg, signPairing_particleHole, ← hcb ε hε] at this
  · obtain ⟨hA', ht', hc'⟩ := hL'
    have hs : L'.symmetries = L.symmetries := hA'.symm.trans hL.symm
    refine eq_of_squares hs ?_ ?_
    · have hiff := (timeReversal_mem_symmetries L').symm.trans
        ((by rw [hs]) : timeReversal ∈ L'.symmetries ↔ timeReversal ∈ L.symmetries) |>.trans
        (timeReversal_mem_symmetries L)
      rcases hx : L'.timeReversalSquare with - | ε'
      · rcases hy : L.timeReversalSquare with - | ε
        · rfl
        · simp [hx, hy] at hiff
      · rcases hy : L.timeReversalSquare with - | ε
        · simp [hx, hy] at hiff
        · have hm : timeReversal ∈ A := hA' ▸ (timeReversal_mem_symmetries L').2 (by simp [hx])
          have h1 := ht' ⟨_, hm⟩ ε' (by simp [hx]) rfl
          have h2 := hasLiftSquare_of_iso h'
            (hasLiftSquare_model A a b ⟨_, hm⟩ (antiunitary_eq (.inl rfl)))
          rw [signPairing_timeReversal, ← hta ε (by simp [hy])] at h2
          obtain ⟨e, he⟩ := τ.ext.rightHom_surjective ⟨_, hm⟩
          rw [signCircle_injective (τ.ext.inl_injective ((h1 e he).symm.trans (h2 e he)))]
    · have hiff := (particleHole_mem_symmetries L').symm.trans
        ((by rw [hs]) : particleHole ∈ L'.symmetries ↔ particleHole ∈ L.symmetries) |>.trans
        (particleHole_mem_symmetries L)
      rcases hx : L'.particleHoleSquare with - | ε'
      · rcases hy : L.particleHoleSquare with - | ε
        · rfl
        · simp [hx, hy] at hiff
      · rcases hy : L.particleHoleSquare with - | ε
        · simp [hx, hy] at hiff
        · have hm : particleHole ∈ A := hA' ▸ (particleHole_mem_symmetries L').2 (by simp [hx])
          have h1 := hc' ⟨_, hm⟩ ε' (by simp [hx]) rfl
          have h2 := hasLiftSquare_of_iso h'
            (hasLiftSquare_model A a b ⟨_, hm⟩ (antiunitary_eq (.inr rfl)))
          rw [signPairing_particleHole, ← hcb ε (by simp [hy])] at h2
          obtain ⟨e, he⟩ := τ.ext.rightHom_surjective ⟨_, hm⟩
          rw [signCircle_injective (τ.ext.inl_injective ((h1 e he).symm.trans (h2 e he)))]

/-- Being described by a label is invariant under isomorphism. -/
theorem Describes.of_iso {L : CartanLabel} {A : Subgroup KleinGroup}
    {τ τ' : TwistedExtension (restrictedSign A)} (h : τ.Iso τ') (hL : L.Describes A τ) :
    L.Describes A τ' :=
  ⟨hL.1, fun g ε hε hg => hasLiftSquare_of_iso h (hL.2.1 g ε hε hg),
    fun g ε hε hg => hasLiftSquare_of_iso h (hL.2.2 g ε hε hg)⟩

/-- Twisted extensions of a subgroup with one label are isomorphic. -/
theorem iso_of_describes {L : CartanLabel} {A : Subgroup KleinGroup}
    {τ τ' : TwistedExtension (restrictedSign A)} (h : L.Describes A τ) (h' : L.Describes A τ') :
    τ.Iso τ' := by
  obtain ⟨a, b, ha, hb, hi⟩ := τ.exists_iso_model
  obtain ⟨a', b', ha', hb', hi'⟩ := τ'.exists_iso_model
  have hL := h.of_iso hi
  have hL' := h'.of_iso hi'
  have hs : L.symmetries = A := h.1.symm
  have eqa : a = a' := by
    by_cases hm : timeReversal ∈ A
    · obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.1
        ((timeReversal_mem_symmetries L).1 (hs.symm ▸ hm))
      have key : ∀ x y : ℤˣ, L.Describes A (model A x y) → x = ε := fun x y hd => by
        obtain ⟨e, he⟩ := (model A x y).ext.rightHom_surjective ⟨_, hm⟩
        have h1 := hasLiftSquare_model A x y ⟨_, hm⟩ (antiunitary_eq (.inl rfl)) e he
        rw [signPairing_timeReversal] at h1
        exact signCircle_injective ((model A x y).ext.inl_injective
          (h1.symm.trans (hd.2.1 ⟨_, hm⟩ ε (by simp [hε]) rfl e he)))
      rw [key a b hL, key a' b' hL']
    · rw [ha hm, ha' hm]
  have eqb : b = b' := by
    by_cases hm : particleHole ∈ A
    · obtain ⟨ε, hε⟩ := Option.isSome_iff_exists.1
        ((particleHole_mem_symmetries L).1 (hs.symm ▸ hm))
      have key : ∀ x y : ℤˣ, L.Describes A (model A x y) → y = ε := fun x y hd => by
        obtain ⟨e, he⟩ := (model A x y).ext.rightHom_surjective ⟨_, hm⟩
        have h1 := hasLiftSquare_model A x y ⟨_, hm⟩ (antiunitary_eq (.inr rfl)) e he
        rw [signPairing_particleHole] at h1
        exact signCircle_injective ((model A x y).ext.inl_injective
          (h1.symm.trans (hd.2.2 ⟨_, hm⟩ ε (by simp [hε]) rfl e he)))
      rw [key a b hL, key a' b' hL']
    · rw [hb hm, hb' hm]
  subst eqa eqb
  exact (isoSetoid _).iseqv.trans hi ((isoSetoid _).iseqv.symm hi')

/-- Every label describes some twisted extension. -/
theorem exists_describes (L : CartanLabel) :
    ∃ τ : TwistedExtension (restrictedSign L.symmetries), L.Describes L.symmetries τ := by
  refine ⟨model L.symmetries (L.timeReversalSquare.getD 1) (L.particleHoleSquare.getD 1), rfl,
    fun g ε hε hg => ?_, fun g ε hε hg => ?_⟩
  · have := hasLiftSquare_model L.symmetries (L.timeReversalSquare.getD 1)
      (L.particleHoleSquare.getD 1) g (antiunitary_eq (.inl hg))
    rw [hg, signPairing_timeReversal] at this
    simpa [Option.mem_def.1 hε] using this
  · have := hasLiftSquare_model L.symmetries (L.timeReversalSquare.getD 1)
      (L.particleHoleSquare.getD 1) g (antiunitary_eq (.inr hg))
    rw [hg, signPairing_particleHole] at this
    simpa [Option.mem_def.1 hε] using this

/-- The unitary labels are A and AIII. -/
theorem unitary_symmetries_iff (L : CartanLabel) :
    (∀ g ∈ L.symmetries, antiunitarySign g = 1) ↔ L = .A ∨ L = .AIII := by
  constructor
  · intro h
    rcases L with - | - | r
    · exact .inl rfl
    · exact .inr rfl
    · exfalso
      have hT : (real r).timeReversalSquare.isSome → False := fun hm =>
        absurd (h timeReversal ((timeReversal_mem_symmetries _).2 hm)) (by decide)
      have hC : (real r).particleHoleSquare.isSome → False := fun hm =>
        absurd (h particleHole ((particleHole_mem_symmetries _).2 hm)) (by decide)
      cases r <;> first | exact hT rfl | exact hC rfl
  · rintro (rfl | rfl) g hg
    · rw [Subgroup.mem_bot.1 hg]; rfl
    · rcases eq_one_or_eq_of_mem_zpowers hg with rfl | rfl <;> rfl

end CartanLabel

end AltlandZirnbauer
