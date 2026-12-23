/-
Hilbert modules over annular Temperley–Lieb tangles.
-/
import Canon.Lemmas.Checks.AnnularTL.RoundCircles
import Canon.Lemmas.FurtherNotions.AnnularLink.Adjoint
import Canon.PlanarAlgebra.AnnularTL.Representation

/-!
# Hilbert modules over annular tangles

In a Hilbert module over the Temperley–Lieb planar algebra annular tangles act: isotopic tangles act
alike, a circle that bounds a disc counts `δ`, gluing is composition, and the tangle turned inside
out is the adjoint. The isotopies may turn the hole, so that the rotation by two of `2k` marked
points has order `k`. These modules are the Hilbert representations of the shaded diagrams.

## Main results

* `Checks.TangleModule.diagram_rotation`: the rotation tangle draws the rotation `ρ`.
* `Checks.TangleModule.exists_shadedRep_iff`: Hilbert modules are Hilbert representations.
* `Checks.TangleModule.unitarilyEquivalent_of_operators`: the representation is unique.
-/

universe u v w

namespace Checks.TangleModule

open AnnularTL PlanarAlgebraB FurtherNotions.AnnularLink Drawing

/-- The annular tangle that joins each inner marked point to the second next outer one. -/
def rotation (k : ℕ+) : AnnularTLTangle (.marked k) (.marked k) where
  left := 2
  right := 2
  above := plainCaps k 2
  below := plainCups 0 2
  above_valid := (PlainValid.caps le_rfl 2).cast rfl (by
    show (k : ℕ) + (2 + 2) = 2 + k + 2
    omega)
  below_valid := (PlainValid.cups (Nat.zero_le k) 2).cast (by
    show (k : ℕ) + (2 + 2) = 2 + k + 2
    omega) rfl
  shade_left := rfl

/-- **The rotation tangle draws the rotation `ρ`** and no circles. -/
theorem diagram_rotation (k : ℕ+) :
    diagram (rotation k) = (ShadedDiagram.rho k).1 ∧ circles (rotation k) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨k - 1, by have := k.pos; omega⟩
  let X : Drawing (ShadedObj.marked k).size := ⟨_, Diagram.id _, 0⟩
  have hX : X.1 = 2 * (j + 1) := congrArg (2 * ·) hj
  let Z := add (j + 2) (add (j + 1) X)
  have h₁ : (add (j + 1) X).1 = 2 * j + 4 := by rw [size_add (by omega)]; omega
  have h₂ : Z.1 = 2 * j + 6 := by rw [size_add (by omega), h₁]
  have h₃ := size_wrap (wrap Z)
  have h₄ := size_wrap Z
  have h₅ : join (2 * j + 6) (join (2 * j + 7) (wrap (wrap Z))) = turn 1 (turn 1 Z) := by
    rw [← wrap_join (by omega), ← h₂, join_last_wrap (by omega)]
    exact join_last_wrap (X := turn 1 Z) (by show 1 ≤ Z.1; omega)
  have h₆ : join (j + 2) (turn 1 (turn 1 Z)) = turn 1 (turn 1 (add j X)) := by
    rw [← turn_join (by show _ ≤ Z.1; omega), ← turn_join (by omega),
      join_add_of_ge le_rfl (by omega), join_add_succ (by omega)]
  have h₇ : join (j + 1) (turn 1 (turn 1 (add j X))) = turn 2 X := by
    rw [← turn_join (by show _ ≤ (add j X).1; rw [size_add (by omega)]; omega),
      turn_add (by omega), join_add_succ (by show _ ≤ X.1; omega), turn_turn]
    rfl
  have h₈ : drawing (rotation k) = turn 2 X := by
    let Y := wrap^[2] (beside k (k + 2 + 2 - 2 - k) X)
    have hY : Y = wrap (wrap Z) := by
      show wrap^[2] (beside k (k + 2 + 2 - 2 - k) X) = _
      rw [show (k : ℕ) + 2 + 2 - 2 - k = 2 by omega, hj]
      rfl
    have e : drawing (rotation k) = join k (join (k + 1) (join ((join (Y.1 - 2 - 1) Y).1 - 2 - 0)
      (join (Y.1 - 2 - 1) Y))) := rfl
    have h₉ := size_join (i := 2 * j + 7) (X := wrap (wrap Z)) (by omega)
    rw [e, hY, hj, show (wrap (wrap Z)).1 - 2 - 1 = 2 * j + 7 by omega,
      show (join (2 * j + 7) (wrap (wrap Z))).1 - 2 - 0 = 2 * j + 6 by omega, h₅, h₆, h₇]
  rw [drawing_eq] at h₈
  have h := eq_of_heq (Sigma.mk.inj h₈).2
  exact ⟨(congrArg Prod.fst h).trans (Diagram.comp_id _),
    (congrArg Prod.snd h).trans ((Nat.zero_add _).trans (Diagram.circles_id_right _))⟩

/-- If operators of shaded diagrams respect gluing, turning the hole by `2 * n` marked points is the
`n`-th power of the rotation. -/
theorem exists_eq_comp_pow {δ : ℝ} {H : ShadedObj → Type u} [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] (f : ∀ {x y : ShadedObj}, ShadedDiagram x y → H x →L[ℂ] H y)
    (hf : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      (f E).comp (f D) = (δ : ℂ) ^ E.1.circles D.1 • f ⟨E.1.comp D.1, E.2.comp D.2⟩)
    {k : ℕ+} {y : ShadedObj} (D : ShadedDiagram (.marked k) y) (n : ℕ) :
    ∃ D' : ShadedDiagram (.marked k) y, D'.1 = D.1.shiftInner (2 * n) ∧
      f D' = (f D).comp (f (ShadedDiagram.rho k) ^ n) := by
  induction n with
  | zero => exact ⟨D, (Diagram.shiftInner_zero _).symm, (ContinuousLinearMap.comp_id _).symm⟩
  | succ n ih =>
    obtain ⟨E, hE, h⟩ := ih
    obtain ⟨h₁, h₂⟩ := Diagram.comp_rotation E.1 2
    refine ⟨⟨_, E.2.comp (ShadedDiagram.rho k).2⟩, h₁.trans ?_, ?_⟩
    · rw [hE, Diagram.shiftInner_shiftInner]
      congr 1
    · have := hf E (ShadedDiagram.rho k)
      rw [show E.1.circles (ShadedDiagram.rho k).1 = 0 from h₂, pow_zero, one_smul] at this
      rw [← this, h, pow_succ]
      rfl

/-- If the rotation by two of `2 * k` marked points has order `k`, whole turns act trivially. -/
theorem eq_of_looselyEquivalent {δ : ℝ} {H : ShadedObj → Type u} [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] (f : ∀ {x y : ShadedObj}, ShadedDiagram x y → H x →L[ℂ] H y)
    (hf : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
      (f E).comp (f D) = (δ : ℂ) ^ E.1.circles D.1 • f ⟨E.1.comp D.1, E.2.comp D.2⟩)
    (hk : ∀ k : ℕ+, f (ShadedDiagram.rho k) ^ (k : ℕ) = 1) {x y : ShadedObj}
    {D D' : ShadedDiagram x y} (h : D.1.LooselyEquivalent D'.1) : f D = f D' := by
  suffices key : ∀ (D D' : ShadedDiagram x y) (n : ℕ), D.1.twist n = D'.1 → f D = f D' by
    obtain ⟨c, hc⟩ := h
    obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg
    · exact key D D' n hc
    · refine (key D' D n ?_).symm
      rw [← hc, Diagram.twist, Diagram.twist, Diagram.shiftInner_shiftInner, neg_mul,
        neg_add_cancel, Diagram.shiftInner_zero]
  intro D D' n hn
  rcases x with s | k
  · refine congrArg f (Subtype.ext (Eq.trans ?_ hn))
    show D.1 = D.1.shiftInner (n * (0 : ℕ))
    rw [Nat.cast_zero, mul_zero, Diagram.shiftInner_zero]
  · obtain ⟨E, hE, h⟩ := exists_eq_comp_pow f hf D (k * n)
    obtain rfl : E = D' := by
      refine Subtype.ext (hE.trans (Eq.trans ?_ hn))
      refine congrArg (fun c => D.1.shiftInner c) ?_
      show (2 * ((k * n : ℕ) : ℤ)) = n * ((2 * k : ℕ) : ℤ)
      push_cast
      ring
    rw [h, pow_mul, hk, one_pow]
    rfl

/-- **Hilbert modules over annular tangles are Hilbert representations.** Operators for the annular
Temperley–Lieb tangles between Hilbert spaces form a Hilbert module when isotopic tangles act alike,
a circle that bounds a disc counts `δ`, the radial tangle is the identity, gluing is composition,
the rotation of `[k]` by two marked points has order `k`, and the tangle turned inside out is the
adjoint. This is so exactly when they are the operators of a Hilbert representation. -/
theorem exists_shadedRep_iff {δ : ℝ} (H : ShadedObj → Type u) [∀ x, NormedAddCommGroup (H x)]
    [∀ x, InnerProductSpace ℂ (H x)] [∀ x, CompleteSpace (H x)]
    (a : ∀ {x y : ShadedObj}, AnnularTLTangle x y → H x →L[ℂ] H y) :
    ((∀ {x y : ShadedObj} (T T' : AnnularTLTangle x y), T.IsIsotopic T' → a T = a T') ∧
      (∀ {x y : ShadedObj} (T T' : AnnularTLTangle x y), T.IsCircleRemoval T' →
        a T = (δ : ℂ) • a T') ∧
      (∀ x : ShadedObj, a (AnnularTLTangle.id x) = ContinuousLinearMap.id ℂ (H x)) ∧
      (∀ {x y z : ShadedObj} (S : AnnularTLTangle y z) (T : AnnularTLTangle x y),
        a (S.comp T) = (a S).comp (a T)) ∧
      (∀ k : ℕ+, a (rotation k) ^ (k : ℕ) = 1) ∧
      ∀ {x y : ShadedObj} (T : AnnularTLTangle x y) (v : H x) (w : H y),
        inner ℂ (a T v) w = inner ℂ v (a T.adjoint w)) ↔
    ∃ V : ShadedRep.{u} δ, ∃ e : ∀ x, V.space x ≃ₗᵢ[ℂ] H x,
      ∀ {x y : ShadedObj} (T : AnnularTLTangle x y) (v : V.space x),
        a T (e x v) = (δ : ℂ) ^ circles T • e y (V.map ⟨diagram T, isShaded_diagram T⟩ v) := by
  constructor
  · rintro ⟨hiso, hcirc, hid, hcomp, hrot, hadj⟩
    choose t ht ht₀ using @exists_diagram_eq
    have key : ∀ {x y : ShadedObj} (T : AnnularTLTangle x y) (D : ShadedDiagram x y),
        diagram T = D.1 → a T = (δ : ℂ) ^ circles T • a (t D) := by
      intro x y T D hD
      induction hn : circles T generalizing T with
      | zero =>
        rw [pow_zero, one_smul]
        refine hiso _ _ (isIsotopic_of_drawing_eq ?_ hn)
        rw [drawing_eq, drawing_eq, hD, hn, ht, ht₀]
      | succ n ih =>
        obtain ⟨T', T'', h, h'⟩ := RoundCircles.exists_isCircleRemoval T (by omega)
        have h₁ := eq_of_isIsotopic h
        have h₂ := eq_of_isCircleRemoval h'
        rw [hiso _ _ h, hcirc _ _ h', ih T'' (h₂.1.symm.trans (h₁.1.symm.trans hD)) (by omega),
          smul_smul, pow_succ']
    have hcomp' : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y)
        (F : ShadedDiagram x z), F.1 = E.1.comp D.1 →
          (a (t E)).comp (a (t D)) = (δ : ℂ) ^ E.1.circles D.1 • a (t F) := by
      intro x y z E D F hF
      obtain ⟨h₁, h₂⟩ := diagram_comp (t E) (t D)
      rw [← hcomp, key _ F (h₁.trans (by rw [ht, ht, hF])), h₂, ht, ht, ht₀, ht₀, zero_add,
        add_zero]
    have hρ : ∀ k : ℕ+, a (t (ShadedDiagram.rho k)) ^ (k : ℕ) = 1 := fun k => by
      have h := key _ _ (diagram_rotation k).1
      rw [(diagram_rotation k).2, pow_zero, one_smul] at h
      rw [← h, hrot]
    let V : ShadedRep.{u} δ :=
      { space := H
        map := fun D => a (t D)
        map_eq_of_looselyEquivalent := fun D D' h =>
          eq_of_looselyEquivalent (fun D => a (t D)) (fun E D => hcomp' E D _ rfl) hρ h
        map_id := fun x h => by
          have := key (AnnularTLTangle.id x) ⟨_, h⟩ (diagram_id x).1
          rw [← hid, this, (diagram_id x).2, pow_zero, one_smul]
        map_comp := fun E D h => hcomp' E D _ rfl
        inner_map := fun D h v w => by
          have := key (t D).adjoint ⟨_, h⟩ ((diagram_adjoint _).1.trans (by rw [ht]))
          rw [hadj, this, (diagram_adjoint _).2, ht₀, pow_zero, one_smul] }
    refine ⟨V, fun x => LinearIsometryEquiv.refl ℂ (H x), fun T v => ?_⟩
    exact congrArg (fun A => A v) (key T ⟨diagram T, isShaded_diagram T⟩ rfl)
  · rintro ⟨V, e, h⟩
    have hext : ∀ {x y : ShadedObj} {A B : H x →L[ℂ] H y}, (∀ v, A (e x v) = B (e x v)) → A = B :=
      fun {x y A B} hv => ContinuousLinearMap.ext fun w => by
        obtain ⟨v, rfl⟩ := (e x).surjective w
        exact hv v
    refine ⟨fun T T' hT => hext fun v => ?_, fun T T' hT => hext fun v => ?_,
      fun x => hext fun v => ?_, fun S T => hext fun v => ?_, fun k => ?_, fun {x y} T v w => ?_⟩
    · obtain ⟨h₁, h₂⟩ := eq_of_isIsotopic hT
      simp only [h, h₁, h₂]
    · obtain ⟨h₁, h₂⟩ := eq_of_isCircleRemoval hT
      simp only [h, h₁, h₂, smul_apply, smul_smul, pow_succ']
    · obtain ⟨h₁, h₂⟩ := diagram_id x
      simp only [h, h₁, h₂, pow_zero, one_smul, V.map_id, ContinuousLinearMap.id_apply]
    · obtain ⟨h₁, h₂⟩ := diagram_comp S T
      have hST := DFunLike.congr_fun (V.map_comp ⟨_, isShaded_diagram S⟩
        ⟨_, isShaded_diagram T⟩ ((isShaded_diagram S).comp (isShaded_diagram T))) v
      rw [ContinuousLinearMap.comp_apply, smul_apply] at hST
      rw [ContinuousLinearMap.comp_apply, h, h, map_smul, h, hST]
      simp only [h₁, h₂, map_smul, smul_smul, pow_add]
      congr 1
      ring
    · obtain ⟨D, hD, hV⟩ := exists_eq_comp_pow V.map
        (fun E D => V.map_comp E D (E.2.comp D.2)) ⟨_, Diagram.isShaded_id (.marked k)⟩ k
      have h₁ : V.map (ShadedDiagram.rho k) ^ (k : ℕ) = 1 := by
        rw [V.map_id, ContinuousLinearMap.id_comp] at hV
        rw [← hV, ← V.map_eq_of_looselyEquivalent ⟨_, Diagram.isShaded_id _⟩ D ⟨1, ?_⟩, V.map_id]
        · rfl
        · rw [hD, Diagram.twist, one_mul]
          rfl
      have h₂ : ∀ (n : ℕ) (v : V.space (.marked k)), (a (rotation k) ^ n) (e _ v) =
          e _ ((V.map (ShadedDiagram.rho k) ^ n) v) := by
        obtain ⟨h₃, h₄⟩ := diagram_rotation k
        intro n
        induction n with
        | zero => exact fun v => rfl
        | succ n ih =>
          intro v
          rw [pow_succ, mul_apply_eq_comp, h, h₄, pow_zero, one_smul, ih, pow_succ]
          simp only [h₃]
          rfl
      exact hext fun v => by rw [h₂, h₁]; rfl
    · obtain ⟨h₁, h₂⟩ := diagram_adjoint T
      obtain ⟨v, rfl⟩ := (e x).surjective v
      obtain ⟨w, rfl⟩ := (e y).surjective w
      have := V.inner_map ⟨_, isShaded_diagram T⟩ (isShaded_diagram T).adjoint v w
      simp only [h, h₁, h₂, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
        this, map_pow, Complex.conj_ofReal]

/-- The operators of annular tangles determine the Hilbert representation. -/
theorem unitarilyEquivalent_of_operators {δ : ℝ} {H : ShadedObj → Type u}
    [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {a : ∀ {x y : ShadedObj}, AnnularTLTangle x y → H x →L[ℂ] H y} {V : ShadedRep.{v} δ}
    {W : ShadedRep.{w} δ} (e : ∀ x, V.space x ≃ₗᵢ[ℂ] H x) (f : ∀ x, W.space x ≃ₗᵢ[ℂ] H x)
    (he : ∀ {x y : ShadedObj} (T : AnnularTLTangle x y) (v : V.space x),
      a T (e x v) = (δ : ℂ) ^ circles T • e y (V.map ⟨diagram T, isShaded_diagram T⟩ v))
    (hf : ∀ {x y : ShadedObj} (T : AnnularTLTangle x y) (v : W.space x),
      a T (f x v) = (δ : ℂ) ^ circles T • f y (W.map ⟨diagram T, isShaded_diagram T⟩ v)) :
    V.UnitarilyEquivalent W := by
  refine ⟨fun x => (e x).trans (f x).symm, fun x y D v => ?_⟩
  obtain ⟨T, hT, hT₀⟩ := exists_diagram_eq D
  obtain rfl : ⟨diagram T, isShaded_diagram T⟩ = D := Subtype.ext hT
  have h₁ := he T v
  have h₂ := hf T ((f x).symm (e x v))
  rw [hT₀, pow_zero, one_smul] at h₁ h₂
  rw [LinearIsometryEquiv.apply_symm_apply, h₁] at h₂
  exact (f y).symm_apply_eq.2 h₂

end Checks.TangleModule
