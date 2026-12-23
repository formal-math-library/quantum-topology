import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagBox

/-!
# Cutting and relabelling strands beside a box

An element that commutes with a box and fixes its module cuts the box without changing the
bimodule it gives with the strands beside it.  Such descriptions of bimodules of blocks, and of
crossings inside a box, survive renaming the blocks.

## Main results

* `FloerLinks.Webster.exists_boxBeside_cut`: the cut box with strands beside it.
* `FloerLinks.Webster.exists_boxBeside_cast`, `FloerLinks.Webster.exists_crossBeside_cast`:
  the same for renamed blocks.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct RightGradedModuleCat

namespace FloerLinks.Webster

section Cut

variable {k : Type v} [Field k] {A P R : Type u} [Ring A] [Algebra k A] [Ring P] [Algebra k P]
  [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k A} {𝒟 : ℤ → Submodule k P}
  {ℛ : ℤ → Submodule k R} {ι ι' : P →ₙₐ[k] R} {e : R}
  (hι' : ∀ p, ι' p = e * ι p) (hcomm : ∀ p, e * ι p = ι p * e)

include hι' hcomm

omit hι' in
/-- The box passes the cutting element. -/
theorem map_mul_cut_mul (p : P) (r : R) : ι p * (e * r) = e * (ι p * r) := by
  rw [← mul_assoc, ← hcomm, mul_assoc]

/-- Cutting twice cuts once. -/
theorem cut_mul_cut_mul_map (p : P) (r : R) : e * (e * (ι p * r)) = e * (ι p * r) := by
  have h := map_mul ι' 1 p
  rw [one_mul, hι', hι', mul_assoc e (ι 1), map_mul_cut_mul hcomm, ← map_mul, one_mul] at h
  rw [← mul_assoc e (ι p), ← mul_assoc e (e * ι p), ← h]

/-- The strands beside the cut box, among those beside the box. -/
def uncutStrip : BesideStrip ι' →ₗ[P] BesideStrip ι where
  toFun y := BesideStrip.mk y.val (by
    have h : e * (ι 1 * y.val) = y.val := by rw [← mul_assoc, ← hι']; exact y.one_mul_val
    conv_lhs => rw [← h, map_mul_cut_mul hcomm, ← mul_assoc (ι 1), ← map_mul, one_mul]
    exact h)
  map_add' _ _ := rfl
  map_smul' p y := BesideStrip.ext (by
    have h : e * (ι 1 * y.val) = y.val := by rw [← mul_assoc, ← hι']; exact y.one_mul_val
    simp only [BesideStrip.val_mk, BesideStrip.val_smul, RingHom.id_apply, hι']
    rw [mul_assoc]
    conv_rhs => rw [← h, map_mul_cut_mul hcomm, ← mul_assoc (ι p), ← map_mul, mul_one])

/-- The strands beside the box, cut. -/
def cutStrip : BesideStrip ι →ₗ[P] BesideStrip ι' where
  toFun y := BesideStrip.mk (e * y.val) (by
    rw [hι', mul_assoc e, map_mul_cut_mul hcomm, cut_mul_cut_mul_map hι' hcomm, y.one_mul_val])
  map_add' a b := BesideStrip.ext (mul_add e a.val b.val)
  map_smul' p y := BesideStrip.ext (by
    simp only [BesideStrip.val_mk, BesideStrip.val_smul, RingHom.id_apply, hι']
    rw [mul_assoc e, map_mul_cut_mul hcomm, cut_mul_cut_mul_map hι' hcomm])

/-- Cutting does nothing beside the cut box. -/
theorem cutStrip_uncutStrip (y : BesideStrip ι') :
    cutStrip hι' hcomm (uncutStrip hι' hcomm y) = y := BesideStrip.ext (by
  have h : e * (ι 1 * y.val) = y.val := by rw [← mul_assoc, ← hι']; exact y.one_mul_val
  show e * y.val = y.val
  conv_lhs => rw [← h, cut_mul_cut_mul_map hι' hcomm]
  exact h)

/-- The strands beside the cut box are projective when those beside the box are. -/
theorem projective_besideStrip_cut [Module.Projective P (BesideStrip ι)] :
    Module.Projective P (BesideStrip ι') :=
  Module.Projective.of_split (uncutStrip hι' hcomm) (cutStrip hι' hcomm)
    (LinearMap.ext (cutStrip_uncutStrip hι' hcomm))

/-- A diagram beside the box, cut on both sides, is beside the cut box. -/
theorem cut_mul_map_comm {c : R} (hc : ∀ p, c * ι p = ι p * c) (p : P) :
    e * c * e * ι' p = ι' p * (e * c * e) := by
  have hc' : ∀ r, ι p * (c * r) = c * (ι p * r) := fun r => by
    rw [← mul_assoc, ← hc, mul_assoc]
  have h := cut_mul_cut_mul_map hι' hcomm p
  simp only [hι', mul_assoc]
  rw [show e * (e * ι p) = e * ι p by simpa using h 1, map_mul_cut_mul hcomm, hc',
    ← hcomm p]
  calc e * (c * (e * ι p)) = e * (ι p * (c * e)) := by rw [hcomm p, hc']
    _ = e * (e * (ι p * (c * e))) := (h _).symm
    _ = e * (e * (c * (e * ι p))) := by rw [hc', ← hcomm p]

variable {L : RightGradedModuleCat 𝒟 ℤ}
  {X : GradedBimodule 𝒜 ℛ ℤ}

/-- **The cut box with strands beside it.** -/
theorem exists_boxBeside_cut (hX : BoxBeside ι L X) (he : ∀ l, op e • hX.pr l = hX.pr l) :
    ∃ hX' : BoxBeside ι' L X, ∀ l, hX'.pr l = hX.pr l := by
  have hsmul : ∀ a l, hX.pr (op a • l) = op (ι' a) • hX.pr l := fun a l => by
    rw [hX.pr_smul, hι', op_mul, mul_smul, he]
  let F := BalancedTensorProduct.map (LinearMap.id : L.carrier →ₗ[Pᵐᵒᵖ] L.carrier)
    (uncutStrip hι' hcomm)
  let G := BalancedTensorProduct.map (LinearMap.id : L.carrier →ₗ[Pᵐᵒᵖ] L.carrier)
    (cutStrip hι' hcomm)
  have hF : ∀ z, boxTensor hX.pr hX.pr_smul (F z) = boxTensor hX.pr hsmul z := fun z => by
    induction z using tmul_induction with
    | zero => simp only [map_zero]
    | tmul l y => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hG : ∀ z, boxTensor hX.pr hsmul (G z) = boxTensor hX.pr hX.pr_smul z := fun z => by
    induction z using tmul_induction with
    | zero => simp only [map_zero]
    | tmul l y =>
      show op (e * y.val) • hX.pr l = op y.val • hX.pr l
      rw [op_mul, mul_smul, he]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hGF : ∀ z, G (F z) = z := fun z => by
    induction z using tmul_induction with
    | zero => simp only [map_zero]
    | tmul l y =>
      exact congrArg (tmulHom P L.carrier (BesideStrip ι') l) (cutStrip_uncutStrip hι' hcomm y)
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨⟨hX.pr, hsmul, hX.pr_mem, fun a b h => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · rw [← hGF a, hX.bijective.1 ((hF a).trans (h.trans (hF b).symm)), hGF]
  · obtain ⟨z, rfl⟩ := hX.bijective.2 x
    exact ⟨G z, hG z⟩

end Cut

section Cast

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D n n' : ℕ}
  {ls : Fin n → I → ℕ} {ls' ms' : Fin n' → I → ℕ} {ν : Multiset I}
  {P : Type max u v} [Ring P] [Algebra k P] {𝒟 : ℤ → Submodule k P}

/-- Renaming back. -/
theorem relabelEquiv_symm_relabelEquiv (h : ls' = ms') (x : TensorProductAlgebra Q ls' ν) :
    relabelEquiv Q h.symm rfl (relabelEquiv Q h rfl x) = x := by
  subst h
  rfl

/-- The cut box with strands beside it, in a renamed block below. -/
theorem exists_boxBeside_cast {ν₀ ν₁ : Multiset I} (h : ν₀ = ν₁)
    {ι₀ : P →ₙₐ[k] TensorProductAlgebra Q ls' ν₀} {ι₁ : P →ₙₐ[k] TensorProductAlgebra Q ls' ν₁}
    (e : TensorProductAlgebra Q ls' ν₀)
    (hι : ∀ p, ι₁ p = relabelEquiv Q rfl h (e * ι₀ p)) (hcomm : ∀ p, e * ι₀ p = ι₀ p * e)
    [Module.Projective P (BesideStrip ι₀)] {L : RightGradedModuleCat 𝒟 ℤ}
    {X : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν₀) ℤ} (hX : BoxBeside ι₀ L X)
    (he : ∀ l, op e • hX.pr l = hX.pr l) :
    ∃ hX' : BoxBeside ι₁ L (castBimodule rfl rfl rfl h X),
      Module.Projective P (BesideStrip ι₁) ∧
      ∀ (x : TensorProductAlgebra Q ls ν) (c : TensorProductAlgebra Q ls' ν₀),
        (∀ p, c * ι₀ p = ι₀ p * c) → (∀ l, x • hX.pr l = op c • hX.pr l) →
        (∀ p, relabelEquiv Q rfl h (e * c * e) * ι₁ p =
            ι₁ p * relabelEquiv Q rfl h (e * c * e)) ∧
          ∀ l, x • hX'.pr l = op (relabelEquiv Q rfl h (e * c * e)) • hX'.pr l := by
  subst h
  have hι' : ∀ p, ι₁ p = e * ι₀ p := hι
  obtain ⟨hX', hpr⟩ := exists_boxBeside_cut hι' hcomm hX he
  refine ⟨hX', projective_besideStrip_cut hι' hcomm, fun x c hc hx =>
    ⟨cut_mul_map_comm hι' hcomm hc, fun l => ?_⟩⟩
  show x • hX'.pr l = op (e * c * e) • hX'.pr l
  rw [hpr, op_mul, op_mul, mul_smul, mul_smul, he, ← hx, ← smul_comm x (op e), he]

variable [GradedAlgebra 𝒟] in
/-- A crossing inside a box above the empty box, in a renamed block below. -/
theorem exists_crossBeside_cast (h : ls' = ms') {m : ℕ} {ls₁ : Fin m → I → ℕ} {ν₁ : Multiset I}
    {ι : P →ₙₐ[k] TensorProductAlgebra Q ls₁ ν₁} {M : GradedModuleCatB 𝒟}
    {Y : GradedBimodule (grading C Q D ls₁ ν₁) (grading C Q D ls' ν) ℤ}
    (hY : CrossBeside ι (unitBox k (TensorProductAlgebra Q ls' ν)) (pointBimodule M) Y) :
    ∃ hY' : CrossBeside ι (unitBox k (TensorProductAlgebra Q ms' ν)) (pointBimodule M)
        (castBimodule rfl rfl h rfl Y),
      ∀ (c : TensorProductAlgebra Q ls₁ ν₁) (x : TensorProductAlgebra Q ls' ν),
        (∀ b, c • hY.κ b = op x • hY.κ b) →
        ∀ b, c • hY'.κ b = op (relabelEquiv Q h rfl x) • hY'.κ b := by
  subst h
  exact ⟨hY, fun c x hx => hx⟩

end Cast

end FloerLinks.Webster

end
