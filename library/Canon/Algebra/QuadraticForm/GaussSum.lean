import Canon.Algebra.QuadraticForm.MetricGroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.RingTheory.IntegralDomain


universe u v w

structure QuadraticFunction (G : Type u) (A : Type v) [AddCommGroup G] [AddCommGroup A] where
  toFun : G → A
  polar_add_left : ∀ x y z, toFun (x + y + z) - toFun (x + y) - toFun z =
    (toFun (x + z) - toFun x - toFun z) + (toFun (y + z) - toFun y - toFun z)

namespace QuadraticFunction

variable {G : Type u} {A : Type v} [AddCommGroup G] [AddCommGroup A]

instance : CoeFun (QuadraticFunction G A) fun _ => G → A := ⟨toFun⟩

def IsHomogeneous (q : QuadraticFunction G A) : Prop :=
  ∀ (n : ℤ) (x : G), q (n • x) = (n * n) • q x

noncomputable def gaussSum {R : Type w} [CommRing R] [Finite G]
    (s : QuadraticFunction G (Additive Rˣ)) : R :=
  ∑ᶠ x, ((Additive.toMul (s x) : Rˣ) : R)

noncomputable def gaussBrown [Finite G] (q : QuadraticFunction G (AddCircle (1 : ℚ))) : ℂ :=
  ∑ᶠ x, (AddCircle.toCircle (T := 1) (QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom
    (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by
      simp only [one_smul, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_ratCast,
        Rat.cast_one]⟩)) (q x)) : ℂ)

end QuadraticFunction

variable {M : Type v} [CommGroup M]

noncomputable def PreMetricGroup.gaussSum {R : Type v} [CommRing R] (G : PreMetricGroup.{u} Rˣ)
    (ε : ℤˣ) : R :=
  ∑ᶠ a : G.carrier, ((Additive.toMul (G.form a) ^ (ε : ℤ) : Rˣ) : R)

def MetricGroup.WittEquiv (G H : MetricGroup.{u} M) : Prop :=
  Nonempty (G.anisotropicSubquotient.form.IsometryEquiv H.anisotropicSubquotient.form)

def MetricGroup.wittSetoid (M : Type v) [CommGroup M] : Setoid (MetricGroup.{u} M) where
  r := MetricGroup.WittEquiv
  iseqv := ⟨fun _ => ⟨QuadraticMap.IsometryEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩


namespace MetricGroup

def trivial : MetricGroup.{u} M where
  carrier := PUnit
  form := 0
  polarNondegenerate := ⟨fun a b _ => Subsingleton.elim a b, fun f =>
    ⟨0, LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero f, map_zero]⟩⟩

def prod (G H : MetricGroup.{u} M) : MetricGroup.{u} M where
  carrier := G.carrier × H.carrier
  form := G.form.prod H.form
  polarNondegenerate := by
    refine ⟨fun x y h => Prod.ext (G.polarNondegenerate.1 (LinearMap.ext fun a => ?_))
      (H.polarNondegenerate.1 (LinearMap.ext fun b => ?_)), fun f => ?_⟩
    · have h' := LinearMap.congr_fun h (a, 0)
      rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_prod, QuadraticMap.polar_prod, QuadraticMap.polar_zero_right,
        QuadraticMap.polar_zero_right, add_zero, add_zero, ← QuadraticMap.polarBilin_apply_apply,
        ← QuadraticMap.polarBilin_apply_apply] at h'
    · have h' := LinearMap.congr_fun h (0, b)
      rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
        QuadraticMap.polar_prod, QuadraticMap.polar_prod, QuadraticMap.polar_zero_right,
        QuadraticMap.polar_zero_right, zero_add, zero_add, ← QuadraticMap.polarBilin_apply_apply,
        ← QuadraticMap.polarBilin_apply_apply] at h'
    · obtain ⟨x₁, hx₁⟩ := G.polarNondegenerate.2 (f ∘ₗ LinearMap.inl ℤ _ _)
      obtain ⟨x₂, hx₂⟩ := H.polarNondegenerate.2 (f ∘ₗ LinearMap.inr ℤ _ _)
      refine ⟨(x₁, x₂), LinearMap.ext fun a => ?_⟩
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_prod,
        ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply, hx₁, hx₂,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        ← map_add, Prod.mk_add_mk, add_zero, zero_add]

def neg (G : MetricGroup.{u} M) : MetricGroup.{u} M where
  carrier := G.carrier
  form := -G.form
  polarNondegenerate := by
    have h : ⇑(-G.form).polarBilin = ⇑G.form.polarBilin ∘ Neg.neg := funext fun x =>
      LinearMap.ext fun y => by
        rw [Function.comp_apply, QuadraticMap.polarBilin_apply_apply,
          QuadraticMap.polarBilin_apply_apply, FunLike.coe_neg,
          QuadraticMap.polar_neg, QuadraticMap.polar_neg_left]
    rw [h]
    exact G.polarNondegenerate.comp neg_bijective

def prodAssoc (G H K : MetricGroup.{u} M) :
    ((G.prod H).prod K).form.IsometryEquiv (G.prod (H.prod K)).form where
  toLinearEquiv := LinearEquiv.prodAssoc ℤ G.carrier H.carrier K.carrier
  map_app' _ := (add_assoc _ _ _).symm

def StableEquiv (G H : MetricGroup.{u} M) : Prop :=
  ∃ K L : MetricGroup.{u} M, K.form.IsHyperbolic ∧ L.form.IsHyperbolic ∧
    Nonempty ((G.prod K).form.IsometryEquiv (H.prod L).form)

def stableSetoid (M : Type v) [CommGroup M] : Setoid (MetricGroup.{u} M) where
  r := StableEquiv
  iseqv := by
    have htriv : (MetricGroup.trivial.{u} : MetricGroup M).form.IsHyperbolic :=
      show QuadraticMap.IsHyperbolic (0 : QuadraticMap ℤ PUnit.{u + 1} (Additive M)) from
        ⟨⊥, fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero],
          Submodule.ext fun x => by
            rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)⟩
    have hprod : ∀ {G₁ G₂ : Type u} [AddCommGroup G₁] [AddCommGroup G₂]
        {Q₁ : QuadraticMap ℤ G₁ (Additive M)} {Q₂ : QuadraticMap ℤ G₂ (Additive M)},
        Q₁.IsHyperbolic → Q₂.IsHyperbolic → (Q₁.prod Q₂).IsHyperbolic := by
      open QuadraticMap in
      intro G₁ G₂ _ _ Q₁ Q₂ h₁ h₂
      obtain ⟨L₁, hL₁, hL₁'⟩ := h₁
      obtain ⟨L₂, hL₂, hL₂'⟩ := h₂
      refine ⟨L₁.prod L₂, fun x hx => ?_, le_antisymm ?_ ?_⟩
      · rw [prod_apply, hL₁ _ hx.1, hL₂ _ hx.2, add_zero]
      · intro x hx
        refine ⟨?_, ?_⟩
        · rw [← hL₁']
          intro n hn
          have h := hx (n, 0) ⟨hn, zero_mem _⟩
          rwa [polarBilin_apply_apply, polar_prod, polar_zero_left, add_zero,
            ← polarBilin_apply_apply] at h
        · rw [← hL₂']
          intro n hn
          have h := hx (0, n) ⟨zero_mem _, hn⟩
          rwa [polarBilin_apply_apply, polar_prod, polar_zero_left, zero_add,
            ← polarBilin_apply_apply] at h
      · intro x hx n hn
        have h₁ : x.1 ∈ Q₁.orthogonal L₁ := hL₁'.symm ▸ hx.1
        have h₂ : x.2 ∈ Q₂.orthogonal L₂ := hL₂'.symm ▸ hx.2
        rw [polarBilin_apply_apply, polar_prod, ← polarBilin_apply_apply,
          ← polarBilin_apply_apply, h₁ _ hn.1, h₂ _ hn.2, add_zero]
    refine ⟨fun G => ⟨trivial, trivial, htriv, htriv,
      ⟨QuadraticMap.IsometryEquiv.refl _⟩⟩, fun ⟨K, L, hK, hL, ⟨e⟩⟩ => ⟨L, K, hL, hK, ⟨e.symm⟩⟩,
      ?_⟩
    rintro G H J ⟨K, L, hK, hL, ⟨e⟩⟩ ⟨K', L', hK', hL', ⟨f⟩⟩
    exact ⟨K.prod K', L'.prod L, hprod hK hK', hprod hL' hL, ⟨(prodAssoc G K K').symm.trans <|
      (e.prod (QuadraticMap.IsometryEquiv.refl K'.form)).trans <| (prodAssoc H L K').trans <|
      ((QuadraticMap.IsometryEquiv.refl H.form).prod
        (QuadraticMap.IsometryEquiv.prodComm L.form K'.form)).trans <|
      (prodAssoc H K' L).symm.trans <|
      (f.prod (QuadraticMap.IsometryEquiv.refl L.form)).trans (prodAssoc J L' L)⟩⟩

end MetricGroup

def WittGroup (M : Type v) [CommGroup M] : Type (max (u + 1) v) :=
  Quotient (MetricGroup.stableSetoid.{u} M)

namespace WittGroup

open MetricGroup

instance : Zero (WittGroup.{u} M) := ⟨Quotient.mk _ MetricGroup.trivial⟩

instance : Add (WittGroup.{u} M) :=
  ⟨Quotient.map₂ MetricGroup.prod fun G G' hG H H' hH => by
    obtain ⟨K, L, hK, hL, ⟨e⟩⟩ := hG
    obtain ⟨K', L', hK', hL', ⟨f⟩⟩ := hH
    refine (stableSetoid.{u} M).iseqv.trans (y := G'.prod H)
      ⟨K, L, hK, hL, ⟨?_⟩⟩ ⟨K', L', hK', hL', ⟨?_⟩⟩
    · exact (prodAssoc G H K).trans <| ((QuadraticMap.IsometryEquiv.refl G.form).prod
        (QuadraticMap.IsometryEquiv.prodComm H.form K.form)).trans <|
        (prodAssoc G K H).symm.trans <| (e.prod (QuadraticMap.IsometryEquiv.refl H.form)).trans <|
        (prodAssoc G' L H).trans <| ((QuadraticMap.IsometryEquiv.refl G'.form).prod
        (QuadraticMap.IsometryEquiv.prodComm L.form H.form)).trans (prodAssoc G' H L).symm
    · exact (prodAssoc G' H K').trans <| ((QuadraticMap.IsometryEquiv.refl G'.form).prod f).trans
        (prodAssoc G' H' L').symm⟩

instance : Neg (WittGroup.{u} M) :=
  ⟨Quotient.map MetricGroup.neg fun G H hGH => by
    have hneg : ∀ {N : Type u} [AddCommGroup N] {Q : QuadraticMap ℤ N (Additive M)},
        Q.IsHyperbolic → (-Q).IsHyperbolic := by
      open QuadraticMap in
      intro N _ Q hQ
      obtain ⟨L, hL, hL'⟩ := hQ
      have h : ∀ n x, (-Q).polarBilin n x = 0 ↔ Q.polarBilin n x = 0 := fun n x => by
        rw [polarBilin_apply_apply, polarBilin_apply_apply, FunLike.coe_neg, polar_neg,
          neg_eq_zero]
      refine ⟨L, fun x hx => ?_, le_antisymm ?_ ?_⟩
      · rw [neg_apply, hL x hx, neg_zero]
      · intro x hx
        rw [← hL']
        exact fun n hn => (h n x).mp (hx n hn)
      · intro x hx n hn
        exact (h n x).mpr ((hL'.symm ▸ hx : x ∈ Q.orthogonal L) n hn)
    obtain ⟨K, L, hK, hL, ⟨e⟩⟩ := hGH
    exact ⟨K.neg, L.neg, hneg hK, hneg hL, ⟨{ e.toLinearEquiv with
      map_app' := fun x => by
        show -H.form (e x).1 + -L.form (e x).2 = -G.form x.1 + -K.form x.2
        rw [← neg_add, ← neg_add]
        exact congrArg Neg.neg (e.map_app x) }⟩⟩⟩

instance : AddCommGroup (WittGroup.{u} M) :=
  have hsub : ∀ G : MetricGroup.{u} M, Subsingleton G.carrier → G.form.IsHyperbolic :=
    fun _ _ => ⟨⊥, fun x hx => by rw [(Submodule.mem_bot ℤ).mp hx, QuadraticMap.map_zero],
      Submodule.ext fun x => by
        rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)⟩
  have htriv : (MetricGroup.trivial.{u} : MetricGroup M).form.IsHyperbolic :=
    hsub _ (inferInstanceAs (Subsingleton PUnit))
  have htriv₂ : (MetricGroup.trivial.{u}.prod trivial : MetricGroup M).form.IsHyperbolic :=
    hsub _ (inferInstanceAs (Subsingleton (PUnit × PUnit)))
  have hiso : ∀ {G H : MetricGroup.{u} M}, G.form.IsometryEquiv H.form → StableEquiv G H :=
    fun e => ⟨trivial, trivial, htriv, htriv, ⟨e.prod (QuadraticMap.IsometryEquiv.refl _)⟩⟩
  have hdiag : ∀ G : MetricGroup.{u} M, (G.prod G.neg).form.IsHyperbolic := fun G => by
    open QuadraticMap in
    show (G.form.prod (-G.form)).IsHyperbolic
    refine ⟨LinearMap.ker (LinearMap.fst ℤ G.carrier G.carrier -
      LinearMap.snd ℤ G.carrier G.carrier), fun x hx => ?_, le_antisymm ?_ ?_⟩
    · have hx' : x.1 = x.2 := sub_eq_zero.mp hx
      rw [prod_apply, neg_apply, hx', add_neg_cancel]
    · intro x hx
      refine sub_eq_zero.mpr (G.polarNondegenerate.1 (LinearMap.ext fun a => ?_))
      have h := hx (a, a) (sub_self a)
      rw [polarBilin_apply_apply, polar_prod, FunLike.coe_neg, polar_neg, add_neg_eq_zero,
        polar_comm, polar_comm _ a] at h
      rw [LinearMap.fst_apply, LinearMap.snd_apply, polarBilin_apply_apply,
        polarBilin_apply_apply]
      exact h
    · intro x hx n hn
      have hx' : x.1 = x.2 := sub_eq_zero.mp hx
      have hn' : n.1 = n.2 := sub_eq_zero.mp hn
      rw [polarBilin_apply_apply, polar_prod, FunLike.coe_neg, polar_neg, hx', hn',
        add_neg_cancel]
  { add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun G H K =>
      Quotient.sound (hiso (prodAssoc G H K))
    zero_add := fun a => Quotient.inductionOn a fun G => Quotient.sound
      ⟨trivial, trivial.prod trivial, htriv, htriv₂,
        ⟨((QuadraticMap.IsometryEquiv.prodComm _ _).prod
          (QuadraticMap.IsometryEquiv.refl _)).trans (prodAssoc G trivial trivial)⟩⟩
    add_zero := fun a => Quotient.inductionOn a fun G => Quotient.sound
      ⟨trivial, trivial.prod trivial, htriv, htriv₂, ⟨prodAssoc G trivial trivial⟩⟩
    add_comm := fun a b => Quotient.inductionOn₂ a b fun _ _ =>
      Quotient.sound (hiso (QuadraticMap.IsometryEquiv.prodComm _ _))
    neg_add_cancel := fun a => Quotient.inductionOn a fun G => Quotient.sound
      ⟨trivial, G.prod G.neg, htriv, hdiag G,
        ⟨((QuadraticMap.IsometryEquiv.prodComm _ _).prod
          (QuadraticMap.IsometryEquiv.refl _)).trans (QuadraticMap.IsometryEquiv.prodComm _ _)⟩⟩
    nsmul := nsmulRec
    zsmul := zsmulRec }
def primary (p : ℕ) : AddSubgroup (WittGroup.{u} M) where
  carrier := {x | ∃ G : MetricGroup.{u} M, (∃ n : ℕ, Nat.card G.carrier = p ^ n) ∧
    Quotient.mk (MetricGroup.stableSetoid M) G = x}
  zero_mem' := ⟨MetricGroup.trivial, ⟨0, (Nat.card_unique (α := PUnit)).trans (pow_zero p).symm⟩,
    rfl⟩
  add_mem' := by
    rintro _ _ ⟨G, ⟨m, hG⟩, rfl⟩ ⟨H, ⟨n, hH⟩, rfl⟩
    refine ⟨G.prod H, ⟨m + n, (Nat.card_prod _ _).trans (by rw [hG, hH, pow_add])⟩, ?_⟩
    rfl
  neg_mem' := by
    rintro _ ⟨G, hG, rfl⟩
    refine ⟨G.neg, hG, ?_⟩
    rfl

end WittGroup

def Subfield.cyclotomic (k : Type v) [Field k] : Subfield k :=
  Subfield.closure {x | ∃ n : ℕ, 0 < n ∧ x ^ n = 1}

def Subfield.cyclotomicPosRat (k : Type v) [Field k] [CharZero k] :
    Subgroup (Subfield.cyclotomic k)ˣ where
  carrier := {a | ∃ r : ℚ, 0 < r ∧ ((a : Subfield.cyclotomic k) : k) = r}
  mul_mem' := fun ⟨r, hr, ha⟩ ⟨s, hs, hb⟩ => ⟨r * s, mul_pos hr hs, by
    simp only [Units.val_mul, Subfield.coe_mul, ha, hb, Rat.cast_mul]⟩
  one_mem' := ⟨1, one_pos, by simp only [Units.val_one, OneMemClass.coe_one, Rat.cast_one]⟩
  inv_mem' := fun ⟨r, hr, ha⟩ => ⟨r⁻¹, inv_pos.mpr hr, by
    simp only [Units.val_inv_eq_inv_val, Subfield.coe_inv, ha, Rat.cast_inv]⟩

noncomputable def PreMetricGroup.gaussSumClass {k : Type v} [Field k] [CharZero k]
    (G : PreMetricGroup.{u} kˣ) (ε : ℤˣ) : (Subfield.cyclotomic k)ˣ ⧸ Subfield.cyclotomicPosRat k :=
  open scoped Classical in
  if h : G.gaussSum ε = 0 then 1 else QuotientGroup.mk
    (Units.mk0 ⟨G.gaussSum ε, finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun a =>
      Subfield.subset_closure ⟨Nat.card G.carrier * Nat.card G.carrier,
        Nat.mul_pos Nat.card_pos Nat.card_pos, by
          have h := G.form.map_smul (Nat.card G.carrier : ℤ) a
          rw [natCast_zsmul, card_nsmul_eq_zero', QuadraticMap.map_zero] at h
          have h' : Additive.toMul (G.form a) ^
              ((Nat.card G.carrier * Nat.card G.carrier : ℕ) : ℤ) = 1 := by
            rw [Nat.cast_mul, ← toMul_zsmul, ← h]; rfl
          rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
            mul_comm _ ((Nat.card G.carrier * Nat.card G.carrier : ℕ) : ℤ), zpow_mul, h',
            one_zpow, Units.val_one]⟩⟩
      fun h' => h (congrArg Subtype.val h'))

noncomputable def WittGroup.gaussSum {k : Type v} [Field k] [CharZero k] (ε : ℤˣ) :
    WittGroup.{u} kˣ →+ Additive ((Subfield.cyclotomic k)ˣ ⧸ Subfield.cyclotomicPosRat k) :=
  have hlag : ∀ {G : Type u} [AddCommGroup G] [Finite G] (Q : QuadraticMap ℤ G (Additive kˣ))
      {n : ℤ}, (n = 1 ∨ n = -1) → ∀ {L : Submodule ℤ G}, Q.IsLagrangian L →
      ∑ᶠ a, ((Additive.toMul (Q a) ^ n : kˣ) : k) = Nat.card L := by
    intro G _ _ Q n hn L hL
    classical
    have := Fintype.ofFinite G
    set c : Additive kˣ → k := fun m => ((Additive.toMul m ^ n : kˣ) : k) with hc
    have hc_add : ∀ a b, c (a + b) = c a * c b := fun a b => by
      simp only [hc, toMul_add, mul_zpow, Units.val_mul]
    have hc_zero : c 0 = 1 := by simp only [hc, toMul_zero, one_zpow, Units.val_one]
    have hc_one : ∀ m, c m = 1 → m = 0 := fun m hm => by
      have h1 : Additive.toMul m ^ n = 1 := Units.val_eq_one.mp hm
      rcases hn with rfl | rfl <;> simpa only [zpow_one, zpow_neg_one, inv_eq_one, toMul_eq_one]
        using h1
    have hQ : ∀ x l, Q (x + l) = Q x + Q l + QuadraticMap.polar Q x l := fun x l => by
      rw [QuadraticMap.polar]; abel
    have hchar : ∀ x : G, ∑ l : L, c (QuadraticMap.polar Q x l) =
        if x ∈ L then (Nat.card L : k) else 0 := by
      intro x
      split_ifs with hx
      · have h1 : ∀ l : L, c (QuadraticMap.polar Q x l) = 1 := fun l => by
          rw [QuadraticMap.polar, hL.1 _ (L.add_mem hx l.2), hL.1 _ hx, hL.1 _ l.2, sub_zero,
            sub_zero, hc_zero]
        rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
      · let χ : Multiplicative L →* k :=
          { toFun := fun l => c (QuadraticMap.polar Q x ((Multiplicative.toAdd l : L) : G))
            map_one' := by
              simp only [toAdd_one, ZeroMemClass.coe_zero, QuadraticMap.polar_zero_right,
                hc_zero]
            map_mul' := fun a b => by
              simp only [toAdd_mul, Submodule.coe_add, QuadraticMap.polar_add_right, hc_add] }
        have hχ : χ ≠ 1 := by
          intro h1
          apply hx
          rw [← hL.2]
          intro l hl
          have h2 : χ (Multiplicative.ofAdd ⟨l, hl⟩) = 1 := by
            rw [h1, MonoidHom.one_apply]
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
          exact hc_one _ h2
        exact (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl).trans
          (sum_hom_units_eq_zero χ hχ)
    have hsum : (Nat.card L : k) * ∑ a, c (Q a) = Nat.card L * Nat.card L := by
      calc (Nat.card L : k) * ∑ a, c (Q a) = ∑ _l : L, ∑ a, c (Q a) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        _ = ∑ l : L, ∑ a, c (Q (a + l)) := Finset.sum_congr rfl fun l _ =>
            (Equiv.sum_comp (Equiv.addRight (l : G)) fun a => c (Q a)).symm
        _ = ∑ a, c (Q a) * ∑ l : L, c (QuadraticMap.polar Q a l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hQ, hL.1 _ l.2, add_zero, hc_add]
        _ = ∑ a, if a ∈ L then (Nat.card L : k) else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hchar]
            split_ifs with ha
            · rw [hL.1 _ ha, hc_zero, one_mul]
            · rw [mul_zero]
        _ = Nat.card L * Nat.card L := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [finsum_eq_sum_of_fintype]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hsum
  have hlag' : ∀ (P : PreMetricGroup.{u} kˣ) {L : Submodule ℤ P.carrier},
      P.form.IsLagrangian L → P.gaussSum ε = Nat.card L := fun P _ hL => by
    unfold PreMetricGroup.gaussSum
    exact hlag P.form (Int.isUnit_iff.mp (Units.isUnit _)) hL
  have hcongr : ∀ {G H : PreMetricGroup.{u} kˣ}, G.form.IsometryEquiv H.form →
      G.gaussSum ε = H.gaussSum ε := fun {G H} e => by
    unfold PreMetricGroup.gaussSum
    rw [← finsum_comp_equiv e.toLinearEquiv.toEquiv]
    refine finsum_congr fun a => ?_
    rw [show H.form (e.toLinearEquiv.toEquiv a) = G.form a from e.map_app a]
  have hprod : ∀ G H : MetricGroup.{u} kˣ,
      (G.prod H).gaussSum ε = G.gaussSum ε * H.gaussSum ε := fun G H => by
    have := Fintype.ofFinite G.carrier
    have := Fintype.ofFinite H.carrier
    unfold PreMetricGroup.gaussSum
    show ∑ᶠ a : G.carrier × H.carrier, _ = (∑ᶠ a : G.carrier, _) * ∑ᶠ b : H.carrier, _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change ((Additive.toMul (G.form a + H.form b) ^ _ : kˣ) : k) = _
    rw [toMul_add, mul_zpow, Units.val_mul]
  have htriv : (MetricGroup.trivial.{u} : MetricGroup kˣ).gaussSum ε = 1 := by
    unfold PreMetricGroup.gaussSum
    show ∑ᶠ _ : PUnit.{u + 1}, ((Additive.toMul (0 : Additive kˣ) ^ _ : kˣ) : k) = 1
    rw [finsum_unique, toMul_zero, one_zpow, Units.val_one]
  have hne : ∀ G : MetricGroup.{u} kˣ, G.gaussSum ε ≠ 0 := fun G h0 => by
    obtain ⟨K, L, _, ⟨LL, hLL⟩, ⟨e⟩⟩ := Quotient.exact
      (show (Quotient.mk _ (G.neg.prod G) : WittGroup.{u} kˣ) = Quotient.mk _ MetricGroup.trivial
        from neg_add_cancel (show WittGroup.{u} kˣ from Quotient.mk _ G))
    have h := hcongr e
    rw [hprod (G.neg.prod G) K, hprod G.neg G, hprod MetricGroup.trivial L, h0, mul_zero,
      zero_mul, htriv, one_mul, hlag' L.toPreMetricGroup hLL] at h
    exact (Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨⟨0, LL.zero_mem⟩⟩, Subtype.finite⟩)) h.symm
  have hmk : ∀ (P : PreMetricGroup.{u} kˣ) (x : (Subfield.cyclotomic k)ˣ),
      ((x : Subfield.cyclotomic k) : k) = P.gaussSum ε →
      P.gaussSumClass ε = QuotientGroup.mk x := fun P x hx => by
    have hne : P.gaussSum ε ≠ 0 := by
      rw [← hx]; exact fun h => x.ne_zero (Subtype.ext h)
    rw [PreMetricGroup.gaussSumClass, dif_neg hne]
    exact congrArg QuotientGroup.mk (Units.ext (Subtype.ext hx.symm))
  have hcls : ∀ P : PreMetricGroup.{u} kˣ, P.gaussSum ε ≠ 0 → ∃ x : (Subfield.cyclotomic k)ˣ,
      ((x : Subfield.cyclotomic k) : k) = P.gaussSum ε ∧
        P.gaussSumClass ε = QuotientGroup.mk x := fun P h => by
    rw [PreMetricGroup.gaussSumClass, dif_neg h]
    exact ⟨_, rfl, rfl⟩
  have hhyp : ∀ P : PreMetricGroup.{u} kˣ, P.form.IsHyperbolic → P.gaussSumClass ε = 1 := by
    rintro P ⟨L, hL⟩
    have hpos : 0 < Nat.card L := Nat.card_pos
    let x : (Subfield.cyclotomic k)ˣ := Units.mk0 ⟨Nat.card L, natCast_mem _ _⟩ fun h =>
      (Nat.cast_ne_zero.mpr hpos.ne') (congrArg Subtype.val h)
    rw [hmk P x (hlag' P hL).symm, QuotientGroup.eq_one_iff]
    exact ⟨Nat.card L, by positivity, (Rat.cast_natCast _).symm⟩
  have hclsprod : ∀ G H : MetricGroup.{u} kˣ,
      (G.prod H).gaussSumClass ε = G.gaussSumClass ε * H.gaussSumClass ε := fun G H => by
    obtain ⟨x, hx, hGx⟩ := hcls G.toPreMetricGroup (hne G)
    obtain ⟨y, hy, hHy⟩ := hcls H.toPreMetricGroup (hne H)
    rw [hGx, hHy, hmk (G.prod H).toPreMetricGroup (x * y) (by rw [hprod, ← hx, ← hy]; rfl),
      QuotientGroup.mk_mul]
  have hclscongr : ∀ {G H : MetricGroup.{u} kˣ}, G.form.IsometryEquiv H.form →
      G.gaussSumClass ε = H.gaussSumClass ε := fun {G H} e => by
    obtain ⟨x, hx, hGx⟩ := hcls G.toPreMetricGroup (hne G)
    rw [hGx, hmk H.toPreMetricGroup x (hx.trans (hcongr e))]
  { toFun := Quotient.lift (fun G : MetricGroup.{u} kˣ => Additive.ofMul (G.gaussSumClass ε))
      fun _ _ ⟨K, L, hK, hL, ⟨e⟩⟩ => congrArg Additive.ofMul <| by
        have h := hclscongr e
        rw [hclsprod, hclsprod, hhyp K.toPreMetricGroup hK, hhyp L.toPreMetricGroup hL] at h
        exact (mul_one (M := (Subfield.cyclotomic k)ˣ ⧸ Subfield.cyclotomicPosRat k) _).symm.trans
          (h.trans (mul_one (M := (Subfield.cyclotomic k)ˣ ⧸ Subfield.cyclotomicPosRat k) _))
    map_zero' := congrArg Additive.ofMul
      ((hmk _ 1 (by rw [htriv]; rfl)).trans (QuotientGroup.mk_one _))
    map_add' := by
      rintro ⟨G⟩ ⟨H⟩
      exact congrArg Additive.ofMul (hclsprod G H) }
