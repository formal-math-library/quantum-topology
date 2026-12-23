/-
The homotopies on the boundary levels of a piece and of its image.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LevelHomotopy
import Canon.Diagram.MoveBound.Proofs.Tower.PieceFrame
import Canon.Diagram.MoveBound.Proofs.Tower.PieceLevels

/-!
# The rims of the two sides

The boundary tori of a piece and of its image are taken by maps with boundedly many pieces to the
levels of the cusps of one developed complex, the lifts having the same periods.  Then boundedly
many pieces give homotopies on the levels that end as bijections onto the links, the two ends
agreeing through the homeomorphism.

## Main results

* `LowDimensionalTopology.Tower.exists_rims`.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set Diagram Complex
open scoped MatrixGroups Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- A summand moves into the argument of a tower. -/
theorem iteratedExp_add_arg_le (k a b : ℕ) : iteratedExp k a + b ≤ iteratedExp k (a + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedExp_succ, iteratedExp_succ]
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) ih)
    rw [pow_add]
    calc 2 ^ iteratedExp k a + b
        ≤ 2 ^ iteratedExp k a + 2 ^ iteratedExp k a * b :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)) _
      _ = 2 ^ iteratedExp k a * (b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.lt_two_pow_self

/-- **The rims**: the homotopies on the boundary levels of both sides. -/
theorem exists_rims (C : CuspSystem S k) {q₀ : UpperHalfSpace} {Cl : Set (Fin 4 → ℝ)}
    {q : Set S.Γ → Fin 4 → ℝ}
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (h : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone Cl q)
    (hcusp : ∀ x ∈ Cl, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (C.g i)))
    (hall : ∀ i, (timeForm (cuspVector (C.g i)))⁻¹ • cuspVector (C.g i) ∈ Cl) {M : ℕ}
    (Lm : (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ) ≃L[ℝ] (Fin M → ℝ))
    {N : ℕ} (hlink : ∀ v, IsCuspVertex v → ∃ cl dl, IsTorusChart N
      (Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2)) cl dl)
    (U : Fin k → Set (EuclideanSpace ℝ (Fin 3)))
    (Tc : Fin k → Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hTc : ∀ i, U i = ⋃ s ∈ Tc i, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hTcN : ∀ i, (Tc i).card ≤ N) (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, HasPiecesOn N g (U i)) (hgH : ∀ i, EqOn g H (U i))
    (cc : Fin k → ℂ → EuclideanSpace ℝ (Fin 3)) (dd : Fin k → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hcc : ∀ i, IsTorusChart N (U i) (cc i) (dd i))
    (Lt : Fin k → C(ℂ, UpperHalfSpace)) (π : Fin k → ℤ × ℤ → S.Γ)
    (hπ : ∀ i w (p : ℤ × ℤ), Lt i (w + (p.1 + p.2 * I)) = (π i p).1 (Lt i w))
    (hπu : ∀ i (o : UpperHalfSpace) (γ : S.Γ),
      γ • labels (distanceForm S.Γ o) (cuspVector (C.g i)) =
        labels (distanceForm S.Γ o) (cuspVector (C.g i)) → ∃! p, π i p = γ)
    (φ φ' : Fin k → EuclideanSpace ℝ (Fin 3) →
      ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ)
    (hφc : ∀ i, ContinuousOn (φ i) (U i)) (hφc' : ∀ i, ContinuousOn (φ' i) (H '' U i))
    (hφN : ∀ i, HasPiecesOn N (φ i) (U i)) (hφN' : ∀ i, HasPiecesOn N (φ' i) (H '' U i))
    (hlev : ∀ i, ∃ L : C(ℂ, Fin 4 → ℝ),
      (∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧ starWeight (distanceForm S.Γ q₀) timeForm Cl q
        (labels (distanceForm S.Γ q₀) (cuspVector (C.g i))) (L w) = 1 / 2) ∧
      (∀ w, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L w) = φ i (cc i w)) ∧
      ∀ v w (γ : S.Γ), cc i w = cc i v → Lt i w = γ.1 (Lt i v) →
        L w = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (L v))
    (hlev' : ∀ i, ∃ L : C(ℂ, Fin 4 → ℝ),
      (∀ w, (L w ∈ Cl ∧ L w ∈ futureCone) ∧ starWeight (distanceForm S.Γ q₀) timeForm Cl q
        (labels (distanceForm S.Γ q₀) (cuspVector (C.g i))) (L w) = 1 / 2) ∧
      (∀ w, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (L w) = φ' i (H (cc i w))) ∧
      ∀ v w (γ : S.Γ), cc i w = cc i v → Lt i w = γ.1 (Lt i v) →
        L w = actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (L v)) :
    let B := iteratedExp 16 (N + M + 10)
    let link := fun v : ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) =>
      Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2)
    ∃ (e : Fin k ≃ {v : ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) // IsCuspVertex v})
      (G G' : Fin k → EuclideanSpace ℝ (Fin 3) × ℝ → Fin M → ℝ),
      (∀ i, ContinuousOn (G i) (U i ×ˢ Icc 0 1) ∧ MapsTo (G i) (U i ×ˢ Icc 0 1) (link (e i).1) ∧
        HasPiecesOn B (G i) (U i ×ˢ Icc 0 1) ∧ (∀ x ∈ U i, G i (x, 0) = Lm (φ i x)) ∧
        BijOn (fun x => G i (x, 1)) (U i) (link (e i).1)) ∧
      (∀ i, ContinuousOn (G' i) ((H '' U i) ×ˢ Icc 0 1) ∧
        MapsTo (G' i) ((H '' U i) ×ˢ Icc 0 1) (link (e i).1) ∧
        HasPiecesOn B (G' i) ((H '' U i) ×ˢ Icc 0 1) ∧
        (∀ x ∈ H '' U i, G' i (x, 0) = Lm (φ' i x)) ∧
        BijOn (fun x => G' i (x, 1)) (H '' U i) (link (e i).1)) ∧
      ∀ i, ∀ x ∈ U i, G' i (H x, 1) = G i (x, 1) := by
  intro B link
  have hc : S.IsCuspCoordinates C.m C.l C.g C.a C.b :=
    ⟨C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩
  obtain ⟨d, e, hde⟩ := exists_cuspVertexEquiv hc h hcusp hall
  set N₁ := iteratedExp 3 (N + N + N + 10)
  have hNN : N ≤ N₁ := le_trans (by omega) (self_le_iteratedExp 3 (N + N + N + 10))
  have hB : iteratedExp 12 (N₁ + Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + M + 10) ≤ B := by
    rw [finrank_euclideanSpace_fin, show B = iteratedExp 12 (iteratedExp (3 + 1) (N + M + 10)) from
      iteratedExp_add 12 4 _, iteratedExp_add 3 1]
    refine iteratedExp_mono_right 12 ?_
    rw [add_assoc, add_assoc]
    refine (iteratedExp_add_arg_le 3 _ _).trans (iteratedExp_mono_right 3 ?_)
    rw [iteratedExp_succ, iteratedExp_zero, show N + M + 10 = (N + M) + 10 from rfl, pow_add]
    have := (Nat.lt_two_pow_self : N + M < 2 ^ (N + M))
    omega
  have hA : ∀ i, labels (distanceForm S.Γ q₀) (cuspVector (C.g i)) ∈
      labels (distanceForm S.Γ q₀) '' Cl := fun i => by
    refine (d i).2.2.1 ?_
    rw [(hde i).1]
    exact Finset.mem_singleton_self _
  choose L hLl hLφ hLper using hlev
  choose L' hLl' hLφ' hLper' using hlev'
  have hLm : HasPiecesOn 1 (Lm : _ → Fin M → ℝ) univ :=
    hasPiecesOn_affine Lm.toLinearEquiv.toLinearMap.toAffineMap univ
  have hperiod : ∀ i (w : ℂ) (p : ℤ × ℤ), cc i (w + (p.1 + p.2 * I)) = cc i w := fun i w p =>
    ((hcc i).eq_iff _ _).2 ⟨p.1, p.2, by ring⟩
  choose cl dl hcl using fun i => hlink _ (e i).2
  have key := fun i => exists_levelHomotopy hc h hcusp (hA i) (hde i).2.2 (hde i).1 Lm
      ((hcc i).mono hNN) (((hcc i).image_homeomorph (hTc i) H (hg i) (hgH i)).mono
        (iteratedExp_mono_right 3 (by have := hTcN i; omega)))
      ((show IsTorusChart N (Lm '' cuspLink (chainComplex
        (labels (distanceForm S.Γ q₀) '' Cl)) (d i).orbit (1 / 2)) (cl i) (dl i)
          from (hde i).2.1 ▸ hcl i).mono hNN)
      (φ := fun x => Lm (φ i x)) (φ' := fun x => Lm (φ' i x))
      (Lm.continuous.comp_continuousOn (hφc i)) (Lm.continuous.comp_continuousOn (hφc' i))
      ((hLm.comp (hφN i) (mapsTo_univ _ _)).mono ((one_mul N).trans_le hNN))
      ((hLm.comp (hφN' i) (mapsTo_univ _ _)).mono ((one_mul N).trans_le hNN))
      (L i) (L' i) (hLl i) (hLl' i) (fun w => congrArg Lm (hLφ i w).symm)
      (fun w => congrArg Lm (hLφ' i w).symm) (π i) (hπu i q₀)
      (fun w p => hLper i _ _ _ (hperiod i w p) (hπ i w p))
      (fun w p => hLper' i _ _ _ (hperiod i w p) (hπ i w p))
  choose f G G' hfc hfb hfN hGc hGm hGN hG hG'c hG'm hG'N hG'0 hG'1 using key
  have hfH : ∀ i, ∀ x ∈ U i, G' i (H x, 1) = f i x := fun i x hx => by
    obtain ⟨w, rfl⟩ : x ∈ range (cc i) := (hcc i).range_eq.symm ▸ hx
    exact hG'1 i w
  have hlinkeq : ∀ i, link (e i).1 =
      Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) (d i).orbit (1 / 2) :=
    fun i => by rw [show link (e i).1 = _ from rfl, (hde i).2.1]
  refine ⟨e, G, G', fun i => ⟨hGc i, (hlinkeq i).symm ▸ hGm i, (hGN i).mono hB,
    fun x hx => (hG i x hx).1, ?_⟩, fun i => ⟨hG'c i, (hlinkeq i).symm ▸ hG'm i,
    (hG'N i).mono hB, hG'0 i, ?_⟩, fun i x hx => (hfH i x hx).trans (hG i x hx).2.symm⟩
  · rw [hlinkeq i]
    exact (hfb i).congr fun x hx => (hG i x hx).2.symm
  · rw [hlinkeq i]
    have hback : BijOn H.symm (H '' U i) (U i) :=
      ⟨fun _ ⟨x, hx, hxy⟩ => by rw [← hxy, H.symm_apply_apply]; exact hx,
        H.symm.injective.injOn, fun x hx => ⟨H x, mem_image_of_mem H hx, H.symm_apply_apply x⟩⟩
    refine ((hfb i).comp hback).congr ?_
    rintro _ ⟨x, hx, rfl⟩
    show f i (H.symm (H x)) = G' i (H x, 1)
    rw [H.symm_apply_apply, hfH i x hx]

end LowDimensionalTopology.Tower
