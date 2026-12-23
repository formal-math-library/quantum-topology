/-
The cap inside one ring.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.LoopAverage
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Resolution.Arch

/-!
# The cap inside one ring

A loop about the coupon at the end of the arch is a loop about the strand which leaves it.  So
summed over dual bases, weighted by the dimensions, with the second morphism averaged, two
morphisms joined by the arch give the cap with a ring of `A` about its descending end: from the
ring one arc leaves inwards and rises to the other top, and one leaves outwards.

## Main definitions

* `DefectTQFT.loopStrand`: a loop about a strand which ends on the ribbon of `A`.
* `DefectTQFT.ringStrand`, `DefectTQFT.ringArch`: the ring about a strand, and the cap inside it.

## Main results

* `DefectTQFT.loopStrand_comp_whiskerRight`: the loop is natural in the strand.
* `DefectTQFT.sum_fieldArch_average_right_eq`: the resolution.
-/

universe w' w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory CategoryTheory.Semisimple

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (A : C)
  [FrobeniusObj A] {U U' V V' : C}

/-- A loop of `A` about a strand, joined to the ribbon with which it ends. -/
def loopStrand {X : C} (p : V' ⟶ X ⊗ A) : V' ⟶ X ⊗ A :=
  (λ_ V').inv ≫ FrobeniusNetwork.copairing A ▷ V' ≫ (α_ A A V').hom ≫ A ◁ (β_ A V').hom ≫
    (α_ A V' A).inv ≫ (A ◁ p) ▷ A ≫ ((α_ A X A).inv ≫ (β_ X A).inv ▷ A ≫ (α_ X A A).hom) ▷ A ≫
      (X ◁ μ[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]

/-- A ring of `A` about the line of `V'`, with one leg inwards, brought to the left, and one
outwards. -/
def ringStrand (V' : C) : V' ⟶ A ⊗ V' ⊗ A :=
  (λ_ V').inv ≫ (FrobeniusNetwork.copairing A ≫ A ◁ Δ[A]) ▷ V' ≫ (α_ A (A ⊗ A) V').hom ≫
    A ◁ ((α_ A A V').hom ≫ A ◁ (β_ A V').hom) ≫ (α_ A A (V' ⊗ A)).inv ≫
      (β_ A A).inv ▷ (V' ⊗ A) ≫ (α_ A A (V' ⊗ A)).hom ≫
        A ◁ ((α_ A V' A).inv ≫ (β_ V' A).inv ▷ A ≫ (α_ V' A A).hom ≫ V' ◁ μ[A])

/-- The cap `cap` inside the ring. -/
def ringArch {V V' : C} (cap : V ⊗ V' ⟶ 𝟙_ C) : V ⊗ V' ⟶ A ⊗ A :=
  V ◁ ringStrand A V' ≫ (α_ V A (V' ⊗ A)).inv ≫ (β_ A V).inv ▷ (V' ⊗ A) ≫
    (α_ A V (V' ⊗ A)).hom ≫ A ◁ ((α_ V V' A).inv ≫ cap ▷ A ≫ (λ_ A).hom)

/-- The loop is natural in the strand. -/
theorem loopStrand_comp_whiskerRight {X Y : C} (p : V' ⟶ X ⊗ A) (x : X ⟶ Y) :
    loopStrand A (p ≫ x ▷ A) = loopStrand A p ≫ x ▷ A := by
  have h : A ◁ x ≫ (β_ Y A).inv = (β_ X A).inv ≫ x ▷ A :=
    BraidedCategory.braiding_inv_naturality_right A x
  have hμ : x ▷ (A ⊗ A) ≫ Y ◁ μ[A] = X ◁ μ[A] ≫ x ▷ A := (whisker_exchange x μ[A]).symm
  calc _ = (λ_ V').inv ≫ FrobeniusNetwork.copairing A ▷ V' ≫ (α_ A A V').hom ≫
        A ◁ (β_ A V').hom ≫ (α_ A V' A).inv ≫ (A ◁ p) ▷ A ⊗≫
        (A ◁ x ≫ (β_ Y A).inv) ▷ A ▷ A ⊗≫ (Y ◁ μ[A]) ▷ A ⊗≫ Y ◁ μ[A] := by
        rw [loopStrand]
        monoidal
    _ = (λ_ V').inv ≫ FrobeniusNetwork.copairing A ▷ V' ≫ (α_ A A V').hom ≫
        A ◁ (β_ A V').hom ≫ (α_ A V' A).inv ≫ (A ◁ p) ▷ A ⊗≫
        (β_ X A).inv ▷ A ▷ A ⊗≫ ((x ▷ (A ⊗ A) ≫ Y ◁ μ[A]) ▷ A) ⊗≫ Y ◁ μ[A] := by
        rw [h]
        monoidal
    _ = (λ_ V').inv ≫ FrobeniusNetwork.copairing A ▷ V' ≫ (α_ A A V').hom ≫
        A ◁ (β_ A V').hom ≫ (α_ A V' A).inv ≫ (A ◁ p) ▷ A ⊗≫
        (β_ X A).inv ▷ A ▷ A ⊗≫ (X ◁ μ[A] ≫ x ▷ A) ▷ A ⊗≫ Y ◁ μ[A] := by
        rw [hμ]
    _ = (λ_ V').inv ≫ FrobeniusNetwork.copairing A ▷ V' ≫ (α_ A A V').hom ≫
        A ◁ (β_ A V').hom ≫ (α_ A V' A).inv ≫ (A ◁ p) ▷ A ⊗≫
        (β_ X A).inv ▷ A ▷ A ⊗≫ (X ◁ μ[A]) ▷ A ⊗≫ (x ▷ (A ⊗ A) ≫ Y ◁ μ[A]) := by
        monoidal
    _ = _ := by
        rw [hμ, loopStrand]
        monoidal

/-- The loop about the coupon at the end of the arch is the loop about the strand. -/
theorem whiskerLeft_average_eq_loopStrand [ExactPairing U U'] (g : U' ⊗ V' ⟶ A) :
    (λ_ V').inv ≫ η_ U U' ▷ V' ≫ (α_ U U' V').hom ≫
        U ◁ TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) g =
      loopStrand A ((λ_ V').inv ≫ η_ U U' ▷ V' ≫ (α_ U U' V').hom ≫ U ◁ g) := by
  have hη : A ◁ η_ U U' ≫ (α_ A U U').inv ≫ (β_ U A).inv ▷ U' ≫ (α_ U A U').hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ η_ U U' ▷ A ≫ (α_ U U' A).hom ≫ U ◁ (β_ U' A).hom := by
    have h := BraidedCategory.braiding_inv_naturality_right A (η_ U U')
    rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at h
    rw [← cancel_mono (U ◁ (β_ U' A).inv ≫ (α_ U U' A).inv)]
    simpa using h
  rw [← FrobeniusNetwork.loopCross_comp_mul, FrobeniusNetwork.loopCross]
  calc _ = 𝟙 _ ⊗≫ η_ U U' ▷ V' ⊗≫ U ◁ U' ◁ FrobeniusNetwork.copairing A ▷ V' ⊗≫
        U ◁ ((β_ U' A).hom ▷ (A ⊗ V') ≫ (A ⊗ U') ◁ (β_ A V').hom) ⊗≫
        U ◁ ((A ◁ g) ▷ A ≫ μ[A] ▷ A ≫ μ[A]) := by
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ 𝟙_ C ≫ (U ⊗ U') ◁ FrobeniusNetwork.copairing A) ▷ V' ⊗≫
        U ◁ ((U' ⊗ A) ◁ (β_ A V').hom ≫ (β_ U' A).hom ▷ (V' ⊗ A)) ⊗≫
        U ◁ ((A ◁ g) ▷ A ≫ μ[A] ▷ A ≫ μ[A]) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫
        ((η_ U U' ▷ A) ▷ (A ⊗ V') ≫ ((U ⊗ U') ⊗ A) ◁ (β_ A V').hom) ⊗≫
        U ◁ (β_ U' A).hom ▷ V' ▷ A ⊗≫ U ◁ ((A ◁ g) ▷ A ≫ μ[A] ▷ A ≫ μ[A]) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ A ◁ (β_ A V').hom ⊗≫
        ((ρ_ A).hom ≫ (λ_ A).inv ≫ η_ U U' ▷ A ≫ (α_ U U' A).hom ≫
          U ◁ (β_ U' A).hom) ▷ V' ▷ A ⊗≫ U ◁ ((A ◁ g) ▷ A ≫ μ[A] ▷ A ≫ μ[A]) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ A ◁ (β_ A V').hom ⊗≫
        (A ◁ η_ U U') ▷ V' ▷ A ⊗≫ ((β_ U A).inv ▷ (U' ⊗ V') ≫ (U ⊗ A) ◁ g) ▷ A ⊗≫
          U ◁ (μ[A] ▷ A ≫ μ[A]) := by
        rw [← hη]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, loopStrand]
        monoidal

/-- The arch between a morphism and an averaged one, as a function of the composite of their
bends. -/
theorem fieldArch_average_right [ExactPairing U U'] [ExactPairing V V'] (f : U ⊗ V ⟶ A)
    (g : U' ⊗ V' ⟶ A) :
    fieldArch A f
        (TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) g) =
      V ◁ loopStrand A ((ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫ (α_ V' A A).inv ≫
          (rightBend A (U := U) g ≫ leftBend A f) ▷ A) ≫
        (α_ V (A ⊗ V') A).inv ≫ ((β_ (A ⊗ V') V).inv ≫ bendEval A V V') ▷ A := by
  rw [comp_whiskerRight (rightBend A g),
    reassoc_of% copairing_comp_rightBend A (U := U) (V := V) g]
  have h := loopStrand_comp_whiskerRight A
    ((λ_ V').inv ≫ η_ U U' ▷ V' ≫ (α_ U U' V').hom ≫ U ◁ g) (leftBend A (V' := V') f)
  simp only [Category.assoc] at h
  rw [h, ← whiskerLeft_average_eq_loopStrand, fieldArch]
  conv_lhs => rw [← leftBend_comp_bendEval A (V' := V') f,
    ← BraidedCategory.braiding_inv_naturality_right_assoc]
  monoidal

/-- The loop about the crossing of the resolution is the ring. -/
theorem loopStrand_crossing :
    loopStrand A ((ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫ (α_ V' A A).inv ≫
      (β_ A V').inv ▷ A) = ringStrand A V' ≫ (α_ A V' A).inv := by
  have hΔ : (λ_ A).inv ≫ FrobeniusNetwork.copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A] :=
    copairing_mul_right
  set q := (ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫ (α_ V' A A).inv ≫ (β_ A V').inv ▷ A
  have hm : q ▷ A ≫ (α_ (A ⊗ V') A A).hom ≫ (A ⊗ V') ◁ μ[A] =
      V' ◁ Δ[A] ≫ (α_ V' A A).inv ≫ (β_ A V').inv ▷ A := by
    rw [← hΔ]
    calc _ = 𝟙 _ ⊗≫ (V' ◁ FrobeniusNetwork.copairing A) ▷ A ⊗≫
          ((β_ A V').inv ▷ (A ⊗ A) ≫ (A ⊗ V') ◁ μ[A]) := by
          simp only [q]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have hn : A ◁ (β_ A V').hom ≫ A ◁ (V' ◁ Δ[A] ≫ (α_ V' A A).inv ≫ (β_ A V').inv ▷ A) =
      A ◁ (Δ[A] ▷ V' ≫ (α_ A A V').hom ≫ A ◁ (β_ A V').hom ≫ (α_ A V' A).inv) := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    congr 1
    rw [← BraidedCategory.braiding_naturality_left_assoc, braiding_tensor_left_hom]
    simp
  calc _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ A ◁ (β_ A V').hom ⊗≫ (A ◁ q) ▷ A ⊗≫
        (((β_ (A ⊗ V') A).inv ▷ (A ⊗ A)) ⊗≫ ((A ⊗ V') ◁ μ[A]) ▷ A ⊗≫ (A ⊗ V') ◁ μ[A]) := by
        rw [loopStrand]
        monoidal
    _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ A ◁ (β_ A V').hom ⊗≫ (A ◁ q) ▷ A ⊗≫
        (((β_ (A ⊗ V') A).inv ▷ (A ⊗ A) ≫ ((A ⊗ V') ⊗ A) ◁ μ[A]) ⊗≫
          (A ⊗ V') ◁ μ[A]) := by
        have e : ((A ⊗ V') ◁ μ[A]) ▷ A ≫ (α_ (A ⊗ V') A A).hom ≫ (A ⊗ V') ◁ μ[A] =
            (α_ (A ⊗ V') (A ⊗ A) A).hom ≫ (A ⊗ V') ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by
          rw [← MonObj.mul_assoc]
          monoidal
        calc _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ A ◁ (β_ A V').hom ⊗≫ (A ◁ q) ▷ A ⊗≫
              (((β_ (A ⊗ V') A).inv ▷ (A ⊗ A)) ⊗≫ (((A ⊗ V') ◁ μ[A]) ▷ A ≫
                (α_ (A ⊗ V') A A).hom ≫ (A ⊗ V') ◁ μ[A])) := by monoidal
          _ = _ := by
              rw [e]
              monoidal
    _ = 𝟙 _ ⊗≫ FrobeniusNetwork.copairing A ▷ V' ⊗≫ (A ◁ (β_ A V').hom ≫
          A ◁ (q ▷ A ≫ (α_ (A ⊗ V') A A).hom ≫ (A ⊗ V') ◁ μ[A])) ⊗≫
        (β_ (A ⊗ V') A).inv ▷ A ⊗≫ (A ⊗ V') ◁ μ[A] := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [hm, hn, ringStrand, braiding_tensor_left_inv]
        monoidal

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} [ExactPairing V V']
  (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) {I : Type w'}
  [Fintype I] {X X' : I → C} [∀ i, ExactPairing (X i) (X' i)] (D : Decomposition X (A ⊗ V'))
  (o : HomOrthogonal X) (hscal : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
  (hone : Function.Injective fun a : k => a • 𝟙 (𝟙_ C)) {d : I → k} (hd : ∀ i, d i ≠ 0)
  (hdim : ∀ i, TensorCat.ribbonDim θ (X i) = d i • 𝟙 (𝟙_ C)) {r : I → k} (hr : ∀ i, r i ≠ 0)
  (P : ∀ i, (X i ⊗ V ⟶ A) →ₗ[k] (X' i ⊗ V' ⟶ A) →ₗ[k] k)
  (hP : ∀ i f g, copairedValue f g = (r i * P i f g) • 𝟙 (𝟙_ C))
  {T : I → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  (b : ∀ i, Module.Basis (T i) k (X i ⊗ V ⟶ A)) (b' : ∀ i, T i → (X' i ⊗ V' ⟶ A))
  (hb : ∀ i a a', P i (b i a) (b' i a') = (Pi.single a 1 : T i → k) a')

include hθ hs D o hscal hone hd hdim hr hP hb

/-- **With the second averaged they give the cap inside one ring.** -/
theorem sum_fieldArch_average_right_eq :
    ∑ i, (d i / r i) • ∑ a, fieldArch A (b i a)
        (TensorCat.average (fieldCrossing A (X' i) V').hom (FrobeniusNetwork.copairing A)
          (b' i a)) =
      ringArch A (backEval θ V V') := by
  have hR : V ◁ loopStrand A ((ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫
      (α_ V' A A).inv ≫ (crossBack θ A V').hom ▷ A) ≫
      (α_ V (A ⊗ V') A).inv ≫ ((β_ (A ⊗ V') V).inv ≫ bendEval A V V') ▷ A =
      ringArch A (backEval θ V V') := by
    obtain ⟨t, ht⟩ : ∃ t : V' ⟶ V', θ.inv.app V' = t := ⟨_, rfl⟩
    have hb' : backEval θ V V' = V ◁ t ≫ (β_ V' V).inv ≫ ε_ V V' :=
      ht ▸ rfl
    have hc : (crossBack θ A V').hom = (β_ A V').inv ≫ A ◁ t := ht ▸ rfl
    have hx : (V ⊗ A) ◁ t ≫ (β_ A V).inv ▷ V' =
        (β_ A V).inv ▷ V' ≫ (A ⊗ V) ◁ t := whisker_exchange _ _
    have h := loopStrand_comp_whiskerRight A
      ((ρ_ V').inv ≫ V' ◁ FrobeniusNetwork.copairing A ≫ (α_ V' A A).inv ≫ (β_ A V').inv ▷ A)
      (A ◁ t)
    simp only [Category.assoc, ← comp_whiskerRight] at h
    rw [hc, h, loopStrand_crossing, ringArch, hb']
    calc _ = V ◁ ringStrand A V' ⊗≫ ((V ⊗ A) ◁ t ≫ (β_ A V).inv ▷ V') ▷ A ⊗≫
          (A ◁ ((β_ V' V).inv ≫ ε_ V V')) ▷ A ⊗≫ 𝟙 _ := by
          simp only [bendEval, braiding_tensor_left_inv]
          monoidal
      _ = _ := by
          rw [hx]
          monoidal
  rw [← hR, ← sum_rightBend_comp_leftBend A hθ hs D o hscal hone hd hdim hr P hP b b' hb]
  simp only [fieldArch_average_right]
  simp [loopStrand, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight, whiskerLeft_sum,
    Finset.smul_sum]

end Linear

end DefectTQFT

end
