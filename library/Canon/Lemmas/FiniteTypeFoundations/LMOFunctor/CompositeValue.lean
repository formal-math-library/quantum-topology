import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeIntegrand

/-!
# The integral of a composite

The integral of the integrand of a composite along its link, times the normalising factor of the
`g` clasps, is the composition of the integrals of the two parts through `T_g`.

## Main results

* `JacobiSeries.pairing_recolour_inl_mul`, `TsA.comp_mul_left`, `TsA.comp_mul_right`: factors
  without legs.
* `CompositeKernel.gaussianIntegralAlong_integrand`: the theorem.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

namespace JacobiSeries

variable {C C' C₀ S : Type}

/-- A diagram without glued colours paired with the empty diagram on no colours. -/
theorem pairing_recolour_inl_one {C : Type} (c : JacobiSeries ℚ C) :
    pairing ℚ C Empty Empty (recolour ℚ Sum.inl c) 1 = recolour ℚ Sum.inl c := by
  have hone : linksSeries ℚ (id : Empty → Empty) = 1 := by
    rw [linksSeries, show (⟨DiagramSpace.linkStruts ℚ (id : Empty → Empty),
      Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_degreePart _ _⟩ :
        DiagramSpace.degreePart ℚ (Empty ⊕ Empty) 1) = 0 from
      Subtype.ext (by simp [DiagramSpace.linkStruts]), map_zero, GradedCompletion.exp_zero]
  rw [← hone, pairing_linksSeries, Sum.map_id_id, recolour_id_apply]

/-- A factor without glued colours leaves the pairing. -/
theorem pairing_recolour_inl_mul (u : C₀ → C) (c : JacobiSeries ℚ C₀)
    {x : JacobiSeries ℚ (C ⊕ S)} (hx : x ∈ substantial ℚ (Set.range Sum.inr))
    (y : JacobiSeries ℚ (C' ⊕ S)) :
    pairing ℚ C C' S (recolour ℚ (Sum.inl ∘ u) c * x) y =
      recolour ℚ (Sum.inl ∘ u) c * pairing ℚ C C' S x y := by
  classical
  have h₀ := pairing_recolour_inl_one (C := C₀) c
  have hc : recolour ℚ (Sum.inl : C₀ → C₀ ⊕ Empty) c ∈ substantial ℚ (Set.range Sum.inr) :=
    recolour_mem_substantial (T := ∅) _ (by rintro z ⟨b, hb⟩; exact b.elim)
      (mem_substantial.mpr fun _ => DiagramSpace.mem_substantialPart_empty _)
  have h := pairing_mul (k := ℚ) u id (Empty.elim : Empty → C') id
    (t₁ := (Empty.elim : Empty → S)) (t₂ := (id : S → S)) (fun a => a.elim) Function.injective_id
    (fun a => a.elim) hc hx 1 y
  simp only [Sum.map_id_id, recolour_id_apply, map_one, one_mul, recolour_recolour_apply] at h
  rw [show Sum.map u (Empty.elim : Empty → S) ∘ Sum.inl = Sum.inl ∘ u from rfl] at h
  rw [h, h₀, recolour_recolour_apply]
  rfl

/-- A factor without glued colours on the right leaves the pairing. -/
theorem pairing_recolour_inl_mul_right (v : C₀ → C') (c : JacobiSeries ℚ C₀)
    {x : JacobiSeries ℚ (C ⊕ S)} (hx : x ∈ substantial ℚ (Set.range Sum.inr))
    (y : JacobiSeries ℚ (C' ⊕ S)) :
    pairing ℚ C C' S x (recolour ℚ (Sum.inl ∘ v) c * y) =
      recolour ℚ (Sum.inr ∘ v) c * pairing ℚ C C' S x y := by
  have h := pairing_mul (k := ℚ) (Empty.elim : Empty → C) id v id
    (t₁ := (Empty.elim : Empty → S)) (t₂ := (id : S → S)) (fun a => a.elim) Function.injective_id
    (fun a => a.elim) (one_mem_substantial _) hx (recolour ℚ Sum.inl c) y
  simp only [Sum.map_id_id, recolour_id_apply, map_one, one_mul, recolour_recolour_apply] at h
  rw [show Sum.map v (Empty.elim : Empty → S) ∘ Sum.inl = Sum.inl ∘ v from rfl] at h
  rw [h, pairing_comm 1, pairing_recolour_inl_one]
  simp only [recolour_recolour_apply]
  rfl

end JacobiSeries

namespace TsA

variable {g f h : ℕ}

/-- A factor without legs on the first series leaves the composition. -/
theorem comp_mul_left (a : JacobiSeries ℚ Empty) {x x' : TsA ℚ g f} (y : TsA ℚ h g)
    (hx : x'.1 = JacobiSeries.recolour ℚ Empty.elim a * x.1) :
    (comp x' y).1 = JacobiSeries.recolour ℚ Empty.elim a * (comp x y).1 := by
  change JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.pairing ℚ _ _ _
    (JacobiSeries.recolour ℚ Sum.swap x'.1) y.1) = _ * JacobiSeries.recolour ℚ Sum.swap _
  rw [hx, map_mul, JacobiSeries.recolour_recolour_apply,
    show (Sum.swap ∘ Empty.elim : Empty → Fin f ⊕ Fin g) = Sum.inl ∘ Empty.elim from
      funext fun e => e.elim,
    JacobiSeries.pairing_recolour_inl_mul _ _ (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (i | i) ⟨b, hb⟩ <;> simp at hb ⊢) x.2), map_mul,
    JacobiSeries.recolour_recolour_apply]
  exact congrArg (fun u => JacobiSeries.recolour ℚ u a * _) (funext fun e => e.elim)

/-- A factor without legs on the second series leaves the composition. -/
theorem comp_mul_right (b : JacobiSeries ℚ Empty) (x : TsA ℚ g f) {y y' : TsA ℚ h g}
    (hy : y'.1 = JacobiSeries.recolour ℚ Empty.elim b * y.1) :
    (comp x y').1 = JacobiSeries.recolour ℚ Empty.elim b * (comp x y).1 := by
  change JacobiSeries.recolour ℚ Sum.swap (JacobiSeries.pairing ℚ _ _ _
    (JacobiSeries.recolour ℚ Sum.swap x.1) y'.1) = _ * JacobiSeries.recolour ℚ Sum.swap _
  rw [hy, show (Empty.elim : Empty → Fin h ⊕ Fin g) = Sum.inl ∘ Empty.elim from
      funext fun e => e.elim,
    JacobiSeries.pairing_recolour_inl_mul_right _ _ (JacobiSeries.recolour_mem_substantial Sum.swap
      (by rintro (i | i) ⟨b, hb⟩ <;> simp at hb ⊢) x.2), map_mul,
    JacobiSeries.recolour_recolour_apply]
  exact congrArg (fun u => JacobiSeries.recolour ℚ u b * _) (funext fun e => e.elim)

end TsA

namespace TKernel

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- The glued series of `g` copies is Gaussian in all its colours. -/
theorem isGaussianAlong_genusGlued (hQ : IsGaussianAlong claspMatrix (claspSeries Φ)) (g : ℕ) :
    IsGaussianAlong (genusMatrix g) (genusGlued Φ g) := by
  refine IsGaussianAlong.recolour id (sortColours g) ?_
  rw [genusMatrix_submatrix]
  exact isGaussianAlong_prod (fun _ => id) _ fun _ => isGaussianAlong_glued hQ

end TKernel

namespace CompositeKernel

variable {g f h : ℕ} {K J : Type} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
  {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {LK : Matrix K K ℚ} {BK : Matrix K (Fin g) ℚ} {UM : Matrix (Fin g) (Fin g) ℚ}
  {LJ : Matrix J J ℚ} {BJ : Matrix J (Fin g) ℚ} {UN : Matrix (Fin g) (Fin g) ℚ}
  {GM : JacobiSeries ℚ (Fin f ⊕ (K ⊕ Fin g))} {GN : JacobiSeries ℚ (Fin h ⊕ (J ⊕ Fin g))}

/-- The matrix along the link of a composite. -/
abbrev linkMatrix (LK : Matrix K K ℚ) (BK : Matrix K (Fin g) ℚ) (UM : Matrix (Fin g) (Fin g) ℚ)
    (LJ : Matrix J J ℚ) (BJ : Matrix J (Fin g) ℚ) (UN : Matrix (Fin g) (Fin g) ℚ) :
    Matrix ((Fin 2 × Fin g) ⊕ (K ⊕ J)) ((Fin 2 × Fin g) ⊕ (K ⊕ J)) ℚ :=
  CompositeIntegral.matrix (TKernel.genusClasp g) (TKernel.genusMinus g) (TKernel.genusPlus g)
    LK BK UM LJ BJ UN

/-- **The integral of a composite** with the factor of its clasps is the composition of the
integrals of the parts through `T_g`. -/
theorem gaussianIntegralAlong_integrand
    (hQ : IsGaussianAlong TKernel.claspMatrix (claspSeries Φ))
    (hM : IsGaussianAlong (fromBlocks LK BK BKᵀ UM) GM)
    (hN : IsGaussianAlong (fromBlocks LJ BJ BJᵀ UN) GN)
    (hK : LK.det ≠ 0) (hJ : LJ.det ≠ 0) (hUM : UM - BKᵀ * LK⁻¹ * BK = 0)
    (u : TsA ℚ g f) (t : TsA ℚ g g) (v : TsA ℚ h g) (ht : t.1 = tGenus Φ g)
    (hu : JacobiSeries.recolour ℚ Sum.swap u.1 =
      gaussianIntegralAlong LK (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GM))
    (hv : v.1 =
      gaussianIntegralAlong LJ (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GN)) :
    IsGaussianAlong (linkMatrix LK BK UM LJ BJ UN)
        (CompositeIntegral.integrand (TKernel.genusGlued Φ g) GM GN) ∧
      (linkMatrix LK BK UM LJ BJ UN).det ≠ 0 ∧
      JacobiSeries.recolour ℚ Empty.elim
          ((Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) ^ g) *
        JacobiSeries.recolour ℚ (Sum.elim Empty.elim Sum.swap)
          (gaussianIntegralAlong (linkMatrix LK BK UM LJ BJ UN)
            (CompositeIntegral.integrand (TKernel.genusGlued Φ g) GM GN)) =
        (TsA.comp (TsA.comp u t) v).1 := by
  set a := (Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) ^ g with ha
  have hL := TKernel.det_genusClasp_ne_zero g
  have hB := TKernel.genusPlus_mul_inv_mul g
  have hglued := TKernel.isGaussianAlong_genusGlued hQ g
  obtain ⟨hG, hdet, -⟩ := CompositeIntegral.gaussianIntegralAlong_integrand hglued hM hN hL hB
    hK hJ hUM
  obtain ⟨-, -, hint⟩ := CompositeIntegral.gaussianIntegralAlong_integrand
    (TKernel.isGaussianAlong_genusKernel hQ g) hM hN hL hB hK hJ hUM
  refine ⟨hG, hdet, ?_⟩
  let κ : Empty → (Empty ⊕ (Fin f ⊕ Fin h)) := Sum.inl
  have hfac : CompositeIntegral.integrand (TKernel.genusKernel Φ g) GM GN =
      JacobiSeries.recolour ℚ Sum.inl (JacobiSeries.recolour ℚ κ a) *
        CompositeIntegral.integrand (TKernel.genusGlued Φ g) GM GN := by
    have hsub : JacobiSeries.recolour ℚ
        (Equiv.sumAssoc Empty (Fin 2 × Fin g) (Fin g ⊕ Fin g)).symm
        (JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumAssoc (Fin 2 × Fin g) (Fin g) (Fin g)))
          (TKernel.genusGlued Φ g)) ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
      rw [JacobiSeries.recolour_recolour_apply]
      refine (congrArg (fun w => JacobiSeries.recolour ℚ w (TKernel.genusGlued Φ g) ∈
        JacobiSeries.substantial ℚ (Set.range Sum.inr)) (funext fun x => ?_)).mp
          (MiddleIntegral.gluedColours_mem_substantial hglued)
      rcases x with x | ((x | x) | x) <;> first | exact x.elim | rfl
    rw [CompositeIntegral.integrand, CompositeIntegral.integrand, pairBoth, pairBoth,
      TKernel.genusKernel_eq, ← ha]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply] at hsub ⊢
    rw [show (Equiv.sumAssoc Empty (Fin 2 × Fin g) (Fin g ⊕ Fin g)).symm ∘
        (Sum.map id (Equiv.sumAssoc (Fin 2 × Fin g) (Fin g) (Fin g))) ∘ Sum.inl =
          (Sum.inl ∘ Sum.inl : Empty → (Empty ⊕ (Fin 2 × Fin g)) ⊕ (Fin g ⊕ Fin g)) from
      funext fun e => e.elim]
    rw [JacobiSeries.pairing_recolour_inl_mul _ _ hsub, map_mul,
      JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun w => JacobiSeries.recolour ℚ w a * _) (funext fun e => e.elim)
  have hvQ := CompositeIntegral.isGaussianAlong_integral hN
  rw [← hv] at hvQ
  rw [← TKernel.comp_tGenus_comp hQ u t v hvQ ht, hu, hv, ← hint, hfac,
    gaussianIntegralAlong_recolour_inl_mul _ hG, map_mul, JacobiSeries.recolour_recolour_apply]
  exact congrArg (fun w => JacobiSeries.recolour ℚ w a * _) (funext fun e => e.elim)

end CompositeKernel

end FiniteTypeFoundations

end
