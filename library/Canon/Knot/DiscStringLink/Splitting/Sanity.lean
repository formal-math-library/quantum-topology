/-
Tests for the notions of the splitting of the link-homotopy group.
-/
import Canon.Knot.DiscStringLink.Splitting
import Canon.Knot.DiscStringLink.Meridian.Sanity
import Canon.Knot.DiscStringLink.Sanity
import Canon.Lemmas.Knot.DiscStringLink.Twist
import Canon.Lemmas.LinkHomotopy.Colouring.Detect
import Canon.Lemmas.LinkHomotopy.LastString
import Canon.Lemmas.LinkHomotopy.Splitting.Semidirect
import Canon.GroupTheory.ReducedFreeGroup.Sanity

/-!
# Tests for the class of the last string and for iterated semidirect products

The class of the last string of the twist is the meridian, classes multiply in the order of
stacking, and the iterated products for one, two and three are trivial, infinite cyclic and not
commutative; for three the action may be non-trivial.
-/

noncomputable section

namespace DiscStringLink.SplittingSanity

open Set unitInterval LinkHomotopy.Plane

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}
  {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}

/-- Value. The last string of the trivial string link has the trivial class. -/
theorem isLastStringClass_trivial :
    ∀ {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)},
      (b : ℂ) = p (Fin.last n) → IsLastStringClass (b := b) (trivial p) 1 :=
  fun {_ _ b} hb => ⟨fun _ _ => rfl, Path.refl b, fun _ => hb, rfl⟩

/-- Property. A string link whose first strings are vertical has exactly one class, and every
class occurs. -/
theorem existsUnique_class (hb : (b : ℂ) = p (Fin.last n)) :
    (∀ L : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) →
        ∃! c, IsLastStringClass (b := b) L c) ∧
      ∀ c, ∃ L : DiscStringLink p,
        (∀ j : Fin n, L.IsStraight j.castSucc) ∧ IsLastStringClass (b := b) L c :=
  ⟨fun _ hL => LinkHomotopy.existsUnique_isLastStringClass hb hL,
    LinkHomotopy.exists_isLastStringClass_eq hb⟩

/-- Property. The class of a stack is the product, the lower factor first. -/
theorem isLastStringClass_stack {L L' : DiscStringLink p}
    {c c' : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ}
    (h : IsLastStringClass L c) (h' : IsLastStringClass L' c') :
    IsLastStringClass (L.stack L') (c * c') :=
  LinkHomotopy.isLastStringClass_stack h h'

/-- Value. The class of the second string of the twist, which runs once positively around the
first, is the meridian of the first point. -/
theorem isLastStringClass_twist :
    ∀ {b : puncturedDisc fun j : Fin 1 => (twistPts j.castSucc : ℂ)}, (b : ℂ) = 1 / 2 →
      ∀ e : FreeGroup (Fin 1) →*
          (FundamentalGroup (puncturedDisc fun j : Fin 1 => (twistPts j.castSucc : ℂ)) b)ᵐᵒᵖ,
        IsMeridianHom (fun _ => straightArc (1 / 2) 0) e →
          IsLastStringClass twist (e (FreeGroup.of 0)) := by
  intro b hb e he
  let l : Path b b :=
    { toFun := fun t => ⟨twistCurve t, ⟨mem_closedBall_zero_iff.2
        (by rw [norm_twistCurve]; norm_num), fun ⟨j, h⟩ => by
          have h' := congrArg (‖·‖) h
          rw [Subsingleton.elim j 0] at h'
          simp [norm_twistCurve, twistPts_zero] at h'⟩⟩
      continuous_toFun := (contDiff_twistCurve.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp [twistCurve_of_ends, hb])
      target' := Subtype.ext (by
        simp [twistCurve_of_ends (t := 1) (Or.inr (by norm_num)), hb]) }
  exact ⟨fun j => Subsingleton.elim 0 j ▸ isStraight_twist_zero, l, fun _ => rfl, MeridianSanity.meridianHom_of_positive_turn (q := fun j : Fin 1 =>
    (twistPts j.castSucc : ℂ)) twistPts_zero hb he (fun t => twistAngle t)
    ((continuous_const.mul TorusStrand.contDiff_ramp.continuous).comp continuous_subtype_val)
    (by simp [twistAngle, TorusStrand.ramp_of_le])
    (by simp [twistAngle, TorusStrand.ramp_of_ge (t := 1) (by norm_num)]) l fun _ => rfl⟩

/-- Non-example. The class is only that of a string link whose first strings are vertical: the
twist with its strings numbered the other way has none, although its last string is vertical. -/
theorem not_isLastStringClass_swap :
    ∀ {b : puncturedDisc fun j : Fin 1 =>
        (((Equiv.swap (0 : Fin 2) 1).toEmbedding.trans twistPts) j.castSucc : ℂ)} c,
      ¬ IsLastStringClass (b := b) (twist.sublink (Equiv.swap (0 : Fin 2) 1).toEmbedding) c := by
  rintro b c ⟨h, -⟩
  have h' : (twist.strand 1 (1 / 2 : ℝ) : ℂ) = twistPts 1 := h 0 (1 / 2)
  have e : (twist.strand 1 (1 / 2 : ℝ) : ℂ) = -(1 / 2) := congrArg Prod.fst Sanity.curve_twist_half
  rw [e, twistPts_one] at h'
  norm_num at h'

/-- Property. In the reduced free group the class is that of the string link up to link homotopy:
link-homotopic string links with vertical first strings have the same reduced class. -/
theorem reducedClass_eq_of_linkHomotopic :
    ∀ {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}
      {a : Fin n → C(I, ℂ)}, IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a →
      ∀ {e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ}, IsMeridianHom a e →
      ∀ {L L' : DiscStringLink p} {w w' : FreeGroup (Fin n)},
        IsLastStringClass L (e w) → IsLastStringClass L' (e w') →
        HomotopyClass.mk L = HomotopyClass.mk L' →
          ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w' :=
  fun ha _ he _ _ _ _ hw hw' h =>
    LinkHomotopy.mk_eq_of_linkHomotopic ha he hw.1 hw'.1 hw hw' h

/-- Value. For `n = 0` and `n = 1` the iterated product is the trivial group. -/
theorem subsingleton_zero_one :
    ¬ IsIteratedReducedFreeSemidirect 0 (Multiplicative ℤ) ∧
      ¬ IsIteratedReducedFreeSemidirect 1 (Multiplicative ℤ) :=
  ⟨fun h => absurd (@Subsingleton.elim _ h (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1))
      (by decide),
    fun h => absurd (@Subsingleton.elim _ (LinkHomotopy.subsingleton_of_isIterated_one h)
      (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1)) (by decide)⟩

/-- Value. For `n = 2` it is `RF(1)`, the infinite cyclic group, and nothing finite. -/
theorem iterated_two :
    IsIteratedReducedFreeSemidirect 2 (Multiplicative ℤ) ∧
      ¬ IsIteratedReducedFreeSemidirect 2 (Multiplicative (ZMod 2)) := by
  have hs : ∀ a : ReducedFreeGroup (Fin 0), a = 1 := fun a => by
    obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq a
    rw [Subsingleton.elim g 1, map_one]
  have h1 : IsIteratedReducedFreeSemidirect 1 PUnit :=
    ⟨PUnit, inferInstance, 1, inferInstanceAs (Subsingleton PUnit),
      ⟨{ toFun := fun _ => 1
         invFun := fun _ => 1
         left_inv := fun _ => rfl
         right_inv := fun x => SemidirectProduct.ext (hs _).symm rfl
         map_mul' := fun _ _ => (mul_one 1).symm }⟩⟩
  obtain ⟨r⟩ := LinkHomotopy.nonempty_reducedFreeGroup_one_equiv
  refine ⟨⟨PUnit, inferInstance, 1, h1, ⟨r.symm.trans
    { toFun := fun a => ⟨a, 1⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun x => by ext <;> rfl
      map_mul' := fun a b => by ext <;> simp }⟩⟩, ?_⟩
  rintro ⟨Q, hQ, φ, h, ⟨Ψ⟩⟩
  have : Finite (ReducedFreeGroup (Fin 1)) :=
    Finite.of_injective (fun a => Ψ.symm (SemidirectProduct.inl a))
      (Ψ.symm.injective.comp SemidirectProduct.inl_injective)
  have : Infinite (ReducedFreeGroup (Fin 1)) := Infinite.of_injective _ r.symm.injective
  exact _root_.not_finite (ReducedFreeGroup (Fin 1))

/-- Value. For `n = 3` the action need not be trivial: `RF(2) ⋊ ℤ`, in which a generator of `ℤ`
inverts both generators of `RF(2)`, is an iterated product. -/
theorem iterated_three_inversion :
    ∃ φ : Multiplicative ℤ →* MulAut (ReducedFreeGroup (Fin 2)),
      (∀ i, φ (Multiplicative.ofAdd 1) (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i)) =
        (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹) ∧
      IsIteratedReducedFreeSemidirect 3
        (SemidirectProduct (ReducedFreeGroup (Fin 2)) (Multiplicative ℤ) φ) := by
  have hf : ∀ i g, Commute ((ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹)
      (FreeGroup.lift (fun i => (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹) g *
        (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹ *
        (FreeGroup.lift (fun i => (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹) g)⁻¹) :=
    fun i g => by
      have h := ReducedFreeGroup.commute_conj i
        (FreeGroup.lift (fun i => (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹) g)
      simpa [conj_inv, mul_assoc] using h.inv_inv
  let f := ReducedFreeGroup.lift (fun i => (ReducedFreeGroup.mk (Fin 2) (FreeGroup.of i))⁻¹) hf
  have hff : f.comp f = MonoidHom.id _ := ReducedFreeGroup.hom_ext fun i => by
    simp [f, ReducedFreeGroup.lift_mk, FreeGroup.lift_apply_of]
  refine ⟨zpowersHom _ (MonoidHom.toMulEquiv f f hff hff), fun i => ?_, _, inferInstance, _,
    iterated_two.1, ⟨MulEquiv.refl _⟩⟩
  simp [f, ReducedFreeGroup.lift_mk, FreeGroup.lift_apply_of]

/-- Property. For `n = 3` it is never commutative, as `RF(2)` is not. -/
theorem not_commutative_three {G : Type} [Monoid G] (h : IsIteratedReducedFreeSemidirect 3 G) :
    ¬ ∀ x y : G, x * y = y * x := fun hc => by
  obtain ⟨Q, hQ, φ, -, ⟨Ψ⟩⟩ := h
  refine ReducedFreeGroupSanity.not_commute_two
    ((Ψ.symm.injective.comp SemidirectProduct.inl_injective) ?_)
  simp only [Function.comp_apply, map_mul]
  exact hc _ _

/-- Property. The notion is invariant under isomorphism. -/
theorem congr {m : ℕ} {G G' : Type} [Monoid G] [Monoid G'] (e : G ≃* G')
    (h : IsIteratedReducedFreeSemidirect m G) : IsIteratedReducedFreeSemidirect m G' :=
  LinkHomotopy.isIterated_congr e h

end DiscStringLink.SplittingSanity

end
