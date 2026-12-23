/-
Temperley–Lieb diagrams and planar matchings: one stacking, one Jones–Wenzl idempotent.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.StackMatrix
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl

/-!
# Diagrams as planar matchings

A diagram of `TemperleyLiebB` is a planar matching, and the two ways of stacking agree: both
products of colouring matrices count the colourings of the three lines that are constant along
the arcs.  So the coefficients of the Jones–Wenzl element in the diagrams are those of the
idempotent of planar matchings.

## Main results

* `TemperleyLiebB.Diagram.toMatching_comp`, `TemperleyLiebB.Diagram.loopCount_toMatching`
* `TemperleyLiebB.sum_repr_jonesWenzl`
-/

noncomputable section

open Function Sum CategoryTheory

namespace TemperleyLiebB.Diagram

open Canon (PlanarMatching)
open Canon.PlanarMatching (stackSetoid lowerStep upperStep outer)

variable {l m p n : ℕ}

/-- The planar matching with the arcs of a diagram. -/
def toMatching : Diagram m n ≃ PlanarMatching m n where
  toFun a := ⟨a.1, a.2.1, a.2.2.1, fun x y h => a.2.2.2 x y
    (by rcases x with x | x <;> rcases y with y | y <;> simpa [boundaryPos] using h.1)
    (by
      rcases y with y | y <;> rcases hx : a.1 x with z | z <;> rw [hx] at h <;>
        simpa [boundaryPos] using h.2.1)
    (by
      rcases hy : a.1 y with w | w <;> rcases hx : a.1 x with z | z <;> rw [hx, hy] at h <;>
        simpa [boundaryPos] using h.2.2)⟩
  invFun D := ⟨D.partner, D.partner_involutive, D.partner_ne, fun x y h₁ h₂ h₃ =>
    D.noncrossing x y ⟨by rcases x with x | x <;> rcases y with y | y <;> simpa [boundaryPos]
        using h₁,
      by rcases y with y | y <;> rcases hx : D.partner x with z | z <;> rw [hx] at h₂ <;>
        simpa [boundaryPos] using h₂,
      by rcases hy : D.partner y with w | w <;> rcases hx : D.partner x with z | z <;>
        rw [hx, hy] at h₃ <;> simpa [boundaryPos] using h₃⟩⟩

@[simp] theorem toMatching_partner (a : Diagram m n) : (toMatching a).partner = a.1 := rfl

@[simp] theorem toMatching_id : toMatching (Diagram.id n) = PlanarMatching.id n :=
  PlanarMatching.ext rfl

variable (a : Diagram l m) (b : Diagram m p)

/-- A colouring of the three lines is compatible with both diagrams when it is constant on the
classes of the stack. -/
theorem compat_iff_invariant {C : Type*} (cA : Fin l → C) (β : Fin m → C) (cC : Fin p → C) :
    Compat a.1 (Sum.elim cA β) ∧ Compat b.1 (Sum.elim β cC) ↔
      ∀ x y, (stackSetoid (toMatching a) (toMatching b)).r x y →
        Sum.elim cA (Sum.elim β cC) x = Sum.elim cA (Sum.elim β cC) y := by
  set w := Sum.elim cA (Sum.elim β cC)
  have hlow : ∀ u, w (Sum.map _root_.id inl u) = Sum.elim cA β u := by rintro (i | j) <;> rfl
  have hup : ∀ u, w (inr u) = Sum.elim β cC u := fun _ => rfl
  have hstep : ∀ u, (toMatching a).lowerStep (k := p) (Sum.map _root_.id inl u) =
      Sum.map _root_.id inl (a.1 u) := by rintro (i | j) <;> rfl
  constructor
  · rintro ⟨h₁, h₂⟩ x y hxy
    induction hxy with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel u v h =>
      rcases h with rfl | rfl
      · rcases u with i | j | q
        · exact ((hlow (inl i)).trans ((h₁ _).symm.trans (hlow _).symm)).trans
            (congrArg w (hstep (inl i))).symm
        · exact ((hlow (inr j)).trans ((h₁ _).symm.trans (hlow _).symm)).trans
            (congrArg w (hstep (inr j))).symm
        · rfl
      · rcases u with i | u
        · rfl
        · exact (hup u).trans ((h₂ u).symm.trans (hup _).symm)
  · intro h
    refine ⟨fun u => ?_, fun u => ?_⟩
    · rw [← hlow, ← hlow]
      exact (h _ _ (.rel _ _ (.inl (hstep u)))).symm
    · rw [← hup, ← hup]
      exact (h (inr u) _ (.rel _ ((toMatching b).upperStep (inr u)) (.inr rfl))).symm

variable {C : Type*} [Fintype C] [Nonempty C]

open Classical in
/-- The colourings of the middle line compatible with given outer ones. -/
theorem card_compat (cA : Fin l → C) (cC : Fin p → C) :
    (Finset.univ.filter fun β : Fin m → C =>
        Compat a.1 (Sum.elim cA β) ∧ Compat b.1 (Sum.elim β cC)).card =
      Fintype.card C ^ a.loops b *
        if Compat (a.comp b).1 (Sum.elim cA cC) then 1 else 0 := by
  have h := congrFun (congrFun (colMatrix_mul (C := C) (isPairing a) (isPairing b)) cA) cC
  simp only [Matrix.mul_apply, Matrix.smul_apply, colMatrix, wt, smul_eq_mul] at h
  rw [Diagram.loops, show (a.comp b).1 = (stack a.1 b.1).1 from rfl]
  convert h using 1
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases h₁ : Compat a.1 (Sum.elim cA β) <;> by_cases h₂ : Compat b.1 (Sum.elim β cC) <;>
    simp [h₁, h₂]

/-- Stacking of diagrams is stacking of matchings. -/
theorem toMatching_comp : toMatching (a.comp b) = (toMatching a).comp (toMatching b) := by
  classical
  refine PlanarMatching.ext (funext fun x => ?_)
  set y := ((toMatching a).comp (toMatching b)).partner x
  obtain ⟨hne, hr⟩ := (PlanarMatching.stackPartner_eq_iff (toMatching a) (toMatching b)).1
    (rfl : PlanarMatching.stackPartner (toMatching a) (toMatching b) x = y)
  let f : Fin l ⊕ Fin p → Bool := fun z => decide (z = x ∨ z = (a.comp b).1 x)
  have hf : Compat (a.comp b).1 f := fun z => by
    have hinv := (a.comp b).2.1
    refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro (e | e)
      · exact .inr ((congrArg (a.comp b).1 e).symm.trans (hinv z)).symm
      · exact .inl (by rw [← hinv z, e, hinv x])
    · rintro (e | e)
      · exact .inr (congrArg _ e)
      · exact .inl (by rw [e, hinv x])
  have hsum : f = Sum.elim (f ∘ inl) (f ∘ inr) := (Sum.elim_comp_inl_inr f).symm
  have hcard := card_compat a b (C := Bool) (f ∘ inl) (f ∘ inr)
  rw [← hsum, if_pos hf, mul_one, Fintype.card_bool] at hcard
  obtain ⟨β, hβ⟩ := Finset.card_pos.1 (hcard ▸ pow_pos two_pos _)
  have h := (compat_iff_invariant a b _ β _).1 (Finset.mem_filter.1 hβ).2 _ _ hr
  have hout : ∀ z, Sum.elim (f ∘ inl) (Sum.elim β (f ∘ inr)) (outer z) = f z := by
    rintro (i | j) <;> rfl
  rw [hout, hout] at h
  have hy : f y = true := h ▸ decide_eq_true (.inl rfl)
  exact ((of_decide_eq_true hy).resolve_left hne).symm

/-- The closed loops of the two stackings are equally many. -/
theorem loopCount_toMatching :
    (toMatching a).loopCount (toMatching b) = a.loops b := by
  classical
  let st := stackSetoid (toMatching a) (toMatching b)
  let I := {c : Quotient st // ∀ x : Fin l ⊕ Fin p, Quotient.mk st (outer x) ≠ c}
  have hcard := card_compat a b (C := Bool) (fun _ => false) (fun _ => false)
  rw [if_pos (by intro z; rcases z with z | z <;> rcases h : (a.comp b).1 _ with w | w <;> rfl),
    mul_one, Fintype.card_bool] at hcard
  have key : ({β : Fin m → Bool | Compat a.1 (Sum.elim (fun _ => false) β) ∧
      Compat b.1 (Sum.elim β fun _ => false)} : Set _).ncard = 2 ^ Nat.card I := by
    let F : (Fin m → Bool) → Fin l ⊕ (Fin m ⊕ Fin p) → Bool := fun β =>
      Sum.elim (fun _ => false) (Sum.elim β fun _ => false)
    let toFn : {β : Fin m → Bool // ∀ x y, st.r x y → F β x = F β y} → I → Bool :=
      fun β c => F β.1 c.1.out
    have hb : Bijective toFn := by
      refine ⟨fun β β' h => Subtype.ext (funext fun j => ?_), fun φ => ?_⟩
      · by_cases hj : ∀ x, Quotient.mk st (outer x) ≠ Quotient.mk st (inr (inl j))
        · have := congrFun h ⟨_, hj⟩
          simp only [toFn] at this
          rw [β.2 _ _ (Quotient.mk_out (inr (inl j))),
            β'.2 _ _ (Quotient.mk_out (inr (inl j)))] at this
          exact this
        · obtain ⟨x, hx⟩ := not_forall.1 hj
          have hx' := Quotient.exact (not_not.1 hx)
          have e := β.2 _ _ hx'
          have e' := β'.2 _ _ hx'
          rcases x with x | x <;> exact e.symm.trans e'
      · let v : Quotient st → Bool := fun c =>
          if h : ∀ x, Quotient.mk st (outer x) ≠ c then φ ⟨c, h⟩ else false
        have hv : ∀ z, F (fun j => v ⟦inr (inl j)⟧) z = v ⟦z⟧ := by
          rintro (i | j | q)
          · exact (dif_neg (t := fun h => φ ⟨_, h⟩) (e := fun _ => false)
              fun hc => hc (inl i) rfl).symm
          · rfl
          · exact (dif_neg (t := fun h => φ ⟨_, h⟩) (e := fun _ => false)
              fun hc => hc (inr q) rfl).symm
        refine ⟨⟨fun j => v ⟦inr (inl j)⟧, fun x y h => ?_⟩, funext fun c => ?_⟩
        · rw [hv, hv, Quotient.sound h]
        · simp only [toFn, hv, Quotient.out_eq]
          exact dif_pos c.2
    rw [← Nat.card_coe_set_eq, show Nat.card ({β : Fin m → Bool | _} : Set _) =
      Nat.card {β : Fin m → Bool // ∀ x y, st.r x y → F β x = F β y} from
        Nat.card_congr (Equiv.subtypeEquivRight fun β => compat_iff_invariant a b _ β _),
      Nat.card_eq_of_bijective _ hb, Nat.card_fun]
    simp
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hcard] at key
  exact (Nat.pow_right_injective le_rfl key).symm

end TemperleyLiebB.Diagram

namespace TemperleyLiebB

open Canon (PlanarMatching)

variable {k : Type} [CommRing k] {δ : k} {n : ℕ}

/-- A combination of diagrams as a combination of planar matchings. -/
def toMatchingTL : TL k δ n →ₗ[k] Canon.TemperleyLieb δ n :=
  (TL.basis k δ n).constr k fun D => End.of (Canon.TL.diagram δ (Diagram.toMatching D))

theorem toMatchingTL_basis (D : Diagram n n) :
    toMatchingTL (TL.basis k δ n D) = End.of (Canon.TL.diagram δ (Diagram.toMatching D)) := by
  rw [toMatchingTL, Module.Basis.constr_basis]

/-- The passage to matchings is multiplicative. -/
theorem toMatchingTL_mul (x y : TL k δ n) :
    toMatchingTL (x * y) = toMatchingTL x * toMatchingTL y := by
  induction (TL.basis k δ n).mem_span x using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | smul r a _ ha => rw [smul_mul_assoc, map_smul, map_smul, ha, smul_mul_assoc]
  | mem a ha =>
  obtain ⟨D, rfl⟩ := ha
  induction (TL.basis k δ n).mem_span y using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | smul r a _ ha => rw [mul_smul_comm, map_smul, map_smul, ha, mul_smul_comm]
  | mem a ha =>
  obtain ⟨E, rfl⟩ := ha
  have h : TL.basis k δ n D * TL.basis k δ n E = δ ^ E.loops D • TL.basis k δ n (E.comp D) :=
      by
    show compose δ (Finsupp.single E 1) (Finsupp.single D 1) = _
    rw [compose_single_single]
    exact (congrArg _ (by ring)).trans (Finsupp.smul_single_one _ _).symm
  rw [h, map_smul, toMatchingTL_basis, toMatchingTL_basis, toMatchingTL_basis]
  exact (Canon.TL.diagram_mul _ _).trans
    (by rw [← Diagram.loopCount_toMatching, Diagram.toMatching_comp]) |>.symm

/-- The coefficient of the identity is kept. -/
theorem idCoeff_toMatchingTL (x : TL k δ n) :
    Canon.TL.idCoeff (toMatchingTL x) = TL.eps k δ n x := by
  classical
  refine LinearMap.congr_fun (f := Canon.TL.idCoeff.comp toMatchingTL) (g := TL.eps k δ n)
    ((TL.basis k δ n).ext fun D => ?_) x
  rw [LinearMap.comp_apply, toMatchingTL_basis]
  show Canon.TL.idCoeff (Canon.TL.diagram δ (Diagram.toMatching D)) = _
  rw [Canon.TL.idCoeff_diagram, TL.eps, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    ← Diagram.toMatching_id]
  simp only [Diagram.toMatching.injective.eq_iff]

/-- **The coefficients of the two Jones–Wenzl elements agree.** -/
theorem sum_repr_jonesWenzl (hΔ : ∀ j, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    ∑ D, (TL.basis k δ n).repr (jonesWenzl k δ n) D •
        Canon.TL.diagram δ (Diagram.toMatching D) = (Canon.TL.jonesWenzl δ n).asHom := by
  have hP : Canon.TL.IsInternalClasp (toMatchingTL (jonesWenzl k δ n)) :=
    { idCoeff_eq_one := by rw [idCoeff_toMatchingTL, eps_jonesWenzl]
      mul_diagram := fun D hD => by
        obtain ⟨D, rfl⟩ := Diagram.toMatching.surjective D
        rw [← toMatchingTL_basis, ← toMatchingTL_mul, jonesWenzl_mul_basis hΔ fun h => hD (by
          rw [h, Diagram.toMatching_id]), map_zero] }
  have hQ := Canon.TL.isJonesWenzl_jonesWenzl (R := k) (δ := δ) (n := n) fun j _ h => hΔ j h
  rw [← hQ.isInternalClasp.unique hP |>.symm, toMatchingTL, Module.Basis.constr_apply_fintype]
  rfl

end TemperleyLiebB

end
