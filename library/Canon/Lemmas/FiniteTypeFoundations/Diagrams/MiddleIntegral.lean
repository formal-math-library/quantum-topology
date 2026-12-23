import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianPairingLeft
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingSum

/-!
# The integral along the middle part of a composite

A kernel `A` with the colours `R` to be integrated and two sets `G`, `H` of colours to be glued
is paired with the product of a series `z` substantial in `G` and a series `w` Gaussian along
`H`. The integral along `R` glues the integral of `A` to `w` and then to `z`.

## Main definitions and results

* `MiddleIntegral.integrand`: the pairing, on the kept colours and on `R`.
* `MiddleIntegral.integral`: the integral of the kernel.
* `MiddleIntegral.gaussianIntegralAlong_integrand`: the theorem.
* `MiddleIntegral.comp_comp_eq`: in the category, `u ∘ t ∘ v` for the integral `t` of the kernel.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

namespace MiddleIntegral

open Jacobi

variable {C D E R G H : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

/-- The colours of the kernel as kept and glued ones. -/
def gluedColours : C ⊕ ((R ⊕ G) ⊕ H) → (C ⊕ R) ⊕ (G ⊕ H) :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.map Sum.inr Sum.inl) (Sum.inr ∘ Sum.inr))

/-- The colours of the kernel with those in `G` kept. -/
def keptColours : C ⊕ ((R ⊕ G) ⊕ H) → (C ⊕ G) ⊕ (R ⊕ H) :=
  Sum.elim (Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) (Sum.inr ∘ Sum.inr))

/-- The colours of the kernel with those in `R` to be integrated. -/
def integratedColours : C ⊕ ((R ⊕ G) ⊕ H) → ((C ⊕ G) ⊕ H) ⊕ R :=
  Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl ∘ Sum.inr)) (Sum.inl ∘ Sum.inr))

/-- The pairing of the kernel with the two series, on the kept colours and on `R`. -/
def integrand (A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))) (z : JacobiSeries ℚ (D ⊕ G))
    (w : JacobiSeries ℚ (E ⊕ H)) : JacobiSeries ℚ ((C ⊕ (D ⊕ E)) ⊕ R) :=
  JacobiSeries.recolour ℚ (Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr))
    (JacobiSeries.pairing ℚ (C ⊕ R) (D ⊕ E) (G ⊕ H) (JacobiSeries.recolour ℚ gluedColours A)
      (JacobiSeries.recolour ℚ (Sum.map Sum.inl Sum.inl) z *
        JacobiSeries.recolour ℚ (Sum.map Sum.inr Sum.inr) w))

/-- The integral of the kernel along `R`. -/
def integral (L : Matrix R R ℚ) (A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))) :
    JacobiSeries ℚ ((C ⊕ G) ⊕ H) :=
  gaussianIntegralAlong L (JacobiSeries.recolour ℚ integratedColours A)

variable {L : Matrix R R ℚ} {B₁ : Matrix R G ℚ} {B₂ : Matrix R H ℚ} {Q : Matrix H H ℚ}
  {A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))} {z : JacobiSeries ℚ (D ⊕ G)}
  {w : JacobiSeries ℚ (E ⊕ H)}
variable (hA : IsGaussianAlong (fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0)
  (fromRows B₂ (0 : Matrix G H ℚ))ᵀ 0) A)
include hA

omit [DecidableEq R] [DecidableEq G] [DecidableEq H] in
/-- The kernel with the colours in `G` kept. -/
theorem isGaussianAlong_keptColours :
    IsGaussianAlong (fromBlocks L B₂ B₂ᵀ 0) (JacobiSeries.recolour ℚ keptColours A) := by
  classical
  let e : (R ⊕ G) ⊕ H ≃ G ⊕ (R ⊕ H) :=
    ((Equiv.sumComm R G).sumCongr (Equiv.refl H)).trans (Equiv.sumAssoc G R H)
  set B' : Matrix G (R ⊕ H) ℚ := fromCols B₁ᵀ 0
  set M' := fromBlocks (0 : Matrix G G ℚ) B' B'ᵀ (fromBlocks L B₂ B₂ᵀ 0) with hM'
  have hsub : M'.submatrix e e = fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0)
      (fromRows B₂ (0 : Matrix G H ℚ))ᵀ 0 := by
    ext a b
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp [hM', B', e]
  have h : IsGaussianAlong M' (JacobiSeries.recolour ℚ (Sum.map id e) A) :=
    IsGaussianAlong.recolour id e (by rw [hsub]; exact hA)
  have h' := isGaussianAlong_block h
  rw [JacobiSeries.recolour_recolour_apply] at h'
  refine (congrArg (fun f => IsGaussianAlong (fromBlocks L B₂ B₂ᵀ 0)
    (JacobiSeries.recolour ℚ f A)) (funext fun x => ?_)).mp h'
  rcases x with x | (x | x) | x <;> rfl

omit [DecidableEq R] [DecidableEq G] [DecidableEq H] in
/-- The kernel is substantial in the glued colours. -/
theorem gluedColours_mem_substantial :
    JacobiSeries.recolour ℚ gluedColours A ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  classical
  let e : (R ⊕ G) ⊕ H ≃ R ⊕ (G ⊕ H) := Equiv.sumAssoc R G H
  set B' : Matrix R (G ⊕ H) ℚ := fromCols B₁ B₂
  set M' := fromBlocks L B' B'ᵀ (0 : Matrix (G ⊕ H) (G ⊕ H) ℚ) with hM'
  have hsub : M'.submatrix e e = fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0)
      (fromRows B₂ (0 : Matrix G H ℚ))ᵀ 0 := by
    ext a b
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp [hM', B', e]
  have h : IsGaussianAlong M' (JacobiSeries.recolour ℚ (Sum.map id e) A) :=
    IsGaussianAlong.recolour id e (by rw [hsub]; exact hA)
  have h' := isGaussianAlong_zero_iff.mp (isGaussianAlong_block h)
  rw [JacobiSeries.recolour_recolour_apply] at h'
  refine (congrArg (fun f => JacobiSeries.recolour ℚ f A ∈
    JacobiSeries.substantial ℚ (Set.range Sum.inr)) (funext fun x => ?_)).mp h'
  rcases x with x | (x | x) | x <;> rfl

variable [Fintype C] [Fintype D] [Fintype E]

omit [DecidableEq G] [DecidableEq H] [Fintype D] [Fintype E] in
/-- The integral of the kernel is substantial in `H`. -/
theorem integral_mem_substantial (hB : B₂ᵀ * L⁻¹ * B₂ = 0) :
    integral L A ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
  classical
  have h := FiniteTypeFoundations.integral_mem_substantial
    (isGaussianAlong_keptColours hA) hB
  rw [JacobiSeries.recolour_recolour_apply] at h
  rw [integral]
  refine (congrArg (fun f => gaussianIntegralAlong L (JacobiSeries.recolour ℚ f A) ∈
    JacobiSeries.substantial ℚ (Set.range Sum.inr)) (funext fun x => ?_)).mp h
  rcases x with x | (x | x) | x <;> rfl

/-- The colours of the pairing of the kernel with `w` that is to be paired with `z`. -/
def firstStepColours : (C ⊕ (R ⊕ G)) ⊕ E → (C ⊕ E) ⊕ (R ⊕ G) :=
  Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)

/-- The pairing of the kernel with `w`, on the kept colours and on `R` and `G`. -/
def firstStep (A : JacobiSeries ℚ (C ⊕ ((R ⊕ G) ⊕ H))) (w : JacobiSeries ℚ (E ⊕ H)) :
    JacobiSeries ℚ ((C ⊕ E) ⊕ (R ⊕ G)) :=
  JacobiSeries.recolour ℚ firstStepColours (JacobiSeries.pairing ℚ (C ⊕ (R ⊕ G)) E H
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc C (R ⊕ G) H).symm A) w)

omit [Fintype C] [Fintype D] [Fintype E] [DecidableEq R] [DecidableEq G] [DecidableEq H] in
/-- The pairing along `G ⊕ H` is the first step paired with `z`. -/
theorem integrand_eq (hz : z ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    integrand A z w = JacobiSeries.recolour ℚ
      (Sum.map lastColours id ∘ (Equiv.sumAssoc D (C ⊕ E) R).symm)
      (JacobiSeries.pairing ℚ D ((C ⊕ E) ⊕ R) G z
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ E) R G).symm (firstStep A w))) := by
  let q : C ⊕ (R ⊕ G) → (C ⊕ R) ⊕ G := Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id)
  let p : (C ⊕ R) ⊕ E → (C ⊕ E) ⊕ R := Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr)
  have hmove := JacobiSeries.pairing_recolour_free (k := ℚ) (S := H) q id
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc C (R ⊕ G) H).symm A) w
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply]
    at hmove
  have hcol : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ R) G H).symm
      (JacobiSeries.recolour ℚ gluedColours A) = JacobiSeries.recolour ℚ
        (Sum.map q id ∘ (Equiv.sumAssoc C (R ⊕ G) H).symm) A := by
    rw [JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun f => JacobiSeries.recolour ℚ f A)
      (funext fun x => by rcases x with x | (x | x) | x <;> rfl)
  rw [integrand, JacobiSeries.pairing_sum w (gluedColours_mem_substantial hA) hz, hcol, hmove,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]
  have hfree := JacobiSeries.pairing_recolour_free (k := ℚ) (S := G) (id : D → D) p z
    (JacobiSeries.recolour ℚ (stepColours ∘ Sum.map q id)
      (JacobiSeries.pairing ℚ (C ⊕ (R ⊕ G)) E H
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc C (R ⊕ G) H).symm A) w))
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply] at hfree
  have hcolours : ((Equiv.sumAssoc (C ⊕ E) R G).symm ∘ firstStepColours :
      (C ⊕ (R ⊕ G)) ⊕ E → ((C ⊕ E) ⊕ R) ⊕ G) =
        Sum.map p id ∘ stepColours ∘ Sum.map q id := by
    funext x
    rcases x with (x | x | x) | x <;> rfl
  rw [firstStep, JacobiSeries.recolour_recolour_apply, hcolours, hfree,
    JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun x => ?_)
  rcases x with x | (x | x) | x <;> rfl

variable (hw : IsGaussianAlong Q w)
include hw

omit [Fintype D] in
/-- The first step is Gaussian along `R` and `G` together. -/
theorem isGaussianAlong_firstStep :
    IsGaussianAlong (fromBlocks (L + B₂ * Q * B₂ᵀ) B₁ B₁ᵀ 0) (firstStep A w) := by
  have h := isGaussianAlong_pairing_left hA hw
  have hm : fromBlocks L B₁ B₁ᵀ 0 + fromRows B₂ (0 : Matrix G H ℚ) * Q *
      (fromRows B₂ (0 : Matrix G H ℚ))ᵀ = fromBlocks (L + B₂ * Q * B₂ᵀ) B₁ B₁ᵀ 0 := by
    rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_add]
    simp
  rwa [hm] at h

omit [DecidableEq G] [Fintype D] in
/-- The integral of the first step. -/
theorem gaussianIntegralAlong_firstStep (hL : L.det ≠ 0) (hB : B₂ᵀ * L⁻¹ * B₂ = 0) :
    (L + B₂ * Q * B₂ᵀ).det ≠ 0 ∧
      gaussianIntegralAlong (L + B₂ * Q * B₂ᵀ)
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) (firstStep A w)) =
        JacobiSeries.recolour ℚ stepColours
          (JacobiSeries.pairing ℚ (C ⊕ G) E H (integral L A) w) := by
  obtain ⟨hg, hdet, hint⟩ := gaussianIntegralAlong_pairing_left
    (isGaussianAlong_keptColours hA) hw hL hB
  let r : C ⊕ (R ⊕ G) → (C ⊕ G) ⊕ R :=
    Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))
  have hmove := JacobiSeries.pairing_recolour_free (k := ℚ) (S := H) r id
    (JacobiSeries.recolour ℚ (Equiv.sumAssoc C (R ⊕ G) H).symm A) w
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply]
    at hmove
  have hcol : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ G) R H).symm
      (JacobiSeries.recolour ℚ keptColours A) = JacobiSeries.recolour ℚ
        (Sum.map r id ∘ (Equiv.sumAssoc C (R ⊕ G) H).symm) A := by
    rw [JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun f => JacobiSeries.recolour ℚ f A)
      (funext fun x => by rcases x with x | (x | x) | x <;> rfl)
  have hcolA : ((Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) ∘
      keptColours : C ⊕ ((R ⊕ G) ⊕ H) → ((C ⊕ G) ⊕ H) ⊕ R) = integratedColours := by
    funext x; rcases x with x | (x | x) | x <;> rfl
  rw [hcol, hmove, JacobiSeries.recolour_recolour_apply] at hg
  rw [hcol, hmove, JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
    hcolA] at hint
  refine ⟨hdet, ?_⟩
  rw [integral, ← hint]
  have hgR := gaussianIntegralAlong_recolour (L := L + B₂ * Q * B₂ᵀ)
    (stepColours : (C ⊕ G) ⊕ E → (C ⊕ E) ⊕ G) (Equiv.refl R) hg
  rw [Equiv.coe_refl, submatrix_id_id, JacobiSeries.recolour_recolour_apply] at hgR
  rw [← hgR, firstStep, JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun f => gaussianIntegralAlong (L + B₂ * Q * B₂ᵀ) (JacobiSeries.recolour ℚ f _))
    (funext fun x => ?_)
  rcases x with (x | x | x) | x <;> rfl

/-- **The integral along the middle part** is the gluing of the integral of the kernel to the two
series, in two steps. -/
theorem gaussianIntegralAlong_integrand (hL : L.det ≠ 0) (hB : B₂ᵀ * L⁻¹ * B₂ = 0)
    (hz : z ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    IsGaussianAlong (L + B₂ * Q * B₂ᵀ) (integrand A z w) ∧
      (L + B₂ * Q * B₂ᵀ).det ≠ 0 ∧
      gaussianIntegralAlong (L + B₂ * Q * B₂ᵀ) (integrand A z w) =
        JacobiSeries.recolour ℚ lastColours (JacobiSeries.pairing ℚ D (C ⊕ E) G z
          (JacobiSeries.recolour ℚ stepColours
            (JacobiSeries.pairing ℚ (C ⊕ G) E H (integral L A) w))) := by
  obtain ⟨hdet, hfirst⟩ := gaussianIntegralAlong_firstStep hA hw hL hB
  have hy := isGaussianAlong_firstStep hA hw
  have hg := isGaussianAlong_pairing hz hy
  have hint := (gaussianIntegralAlong_pairing hdet hz hy).2
  rw [hfirst] at hint
  rw [integrand_eq hA hz, ← JacobiSeries.recolour_recolour_apply]
  refine ⟨IsGaussianAlong.recolour lastColours (Equiv.refl R) hg, hdet, ?_⟩
  rw [← hint]
  exact gaussianIntegralAlong_recolour lastColours (Equiv.refl R) hg

omit hA hw

variable {g f h : ℕ} {L : Matrix R R ℚ} {B₁ B₂ : Matrix R (Fin g) ℚ}
  {Q : Matrix (Fin g) (Fin g) ℚ} {A : JacobiSeries ℚ (Empty ⊕ ((R ⊕ Fin g) ⊕ Fin g))}

omit [Fintype C] [Fintype D] [Fintype E] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] in
/-- **A composite through the kernel**: if `t` is the integral of the kernel, the integral of the
kernel paired with `u` and `v` is `u ∘ t ∘ v`. -/
theorem comp_comp_eq (hA : IsGaussianAlong (fromBlocks (fromBlocks L B₁ B₁ᵀ 0) (fromRows B₂ 0)
      (fromRows B₂ (0 : Matrix (Fin g) (Fin g) ℚ))ᵀ 0) A)
    (hL : L.det ≠ 0) (hB : B₂ᵀ * L⁻¹ * B₂ = 0) (u : TsA ℚ g f) (t : TsA ℚ g g) (v : TsA ℚ h g)
    (hv : IsGaussianAlong Q v.1)
    (ht : t.1 = JacobiSeries.recolour ℚ (Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl)
      (integral L A)) :
    JacobiSeries.recolour ℚ (Sum.elim Empty.elim Sum.swap)
        (gaussianIntegralAlong (L + B₂ * Q * B₂ᵀ)
          (integrand A (JacobiSeries.recolour ℚ Sum.swap u.1) v.1)) =
      (TsA.comp (TsA.comp u t) v).1 := by
  have hz : JacobiSeries.recolour ℚ Sum.swap u.1 ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) :=
    JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (a | a) ⟨b, hb⟩ <;> simp at hb ⊢) u.2
  rw [(gaussianIntegralAlong_integrand hA hv hL hB hz).2.2, TsA.comp_assoc]
  simp only [TsA.comp, ht, JacobiSeries.recolour_recolour_apply]
  have hcol : (Sum.swap ∘ Sum.elim (Sum.elim Empty.elim Sum.inr) Sum.inl :
      (Empty ⊕ Fin g) ⊕ Fin g → Fin g ⊕ Fin g) = Sum.map (Sum.elim Empty.elim id) id := by
    funext x
    rcases x with (x | x) | x
    · exact x.elim
    · rfl
    · rfl
  have h₁ := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Fin g)
    (Sum.elim Empty.elim id : Empty ⊕ Fin g → Fin g) (id : Fin h → Fin h) (integral L A) v.1
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at h₁
  rw [hcol, h₁, JacobiSeries.recolour_recolour_apply]
  have h₂ := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Fin g) (id : Fin f → Fin f)
    (Sum.elim Empty.elim id : Empty ⊕ Fin h → Fin h) (JacobiSeries.recolour ℚ Sum.swap u.1)
    (JacobiSeries.recolour ℚ stepColours
      (JacobiSeries.pairing ℚ (Empty ⊕ Fin g) (Fin h) (Fin g) (integral L A) v.1))
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply, JacobiSeries.recolour_recolour_apply] at h₂
  have hstep : (Sum.swap ∘ Sum.map (Sum.elim Empty.elim id) id :
      (Empty ⊕ Fin g) ⊕ Fin h → Fin h ⊕ Fin g) =
        Sum.map (Sum.elim Empty.elim id) id ∘ stepColours := by
    funext x
    rcases x with (x | x) | x
    · exact x.elim
    · rfl
    · rfl
  rw [hstep, h₂, JacobiSeries.recolour_recolour_apply]
  refine congrArg (fun c => JacobiSeries.recolour ℚ c _) (funext fun x => ?_)
  rcases x with x | x | x
  · rfl
  · exact x.elim
  · rfl

end MiddleIntegral

end FiniteTypeFoundations

end
