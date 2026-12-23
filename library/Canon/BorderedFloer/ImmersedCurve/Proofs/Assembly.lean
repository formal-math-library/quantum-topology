/-
The curve invariant from the properties of bordered Floer homology it needs.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.ReducedCollection
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.CurveTwist.Curves
import Canon.Lemmas.BorderedFloer.CurveUniqueness.DirectSum
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Transfer
import Canon.Lemmas.BorderedFloer.LoopExchange.Twist

/-!
# The immersed curve invariant, assembled

The curves of the reference parametrisation are those of every parametrisation as soon as `CFD`
exists, is extendable, depends only on the isotopy class of the parametrisation and changes under
a twist of the torus by the twist bimodule; exchanging the axes gives the other twist.

## Main statements

* `BorderedFloer.exists_immersedCurveInvariant_of_twist`: the theorem on the curve invariant from
  these properties.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus CurveUniqueness CurveTwist Knot.GenusOneFibred

/-- The action of a product of twists on the lattice. -/
abbrev latticeAction (v : FreeGroup (Fin 2)) (q : ℤ × ℤ) : ℤ × ℤ :=
  ((twistMatrix v).1 0 0 * q.1 + (twistMatrix v).1 0 1 * q.2,
    (twistMatrix v).1 1 0 * q.1 + (twistMatrix v).1 1 1 * q.2)

/-- The action on the lattice is one of groups. -/
theorem latticeAction_mul (u v : FreeGroup (Fin 2)) (q : ℤ × ℤ) :
    latticeAction (u * v) q = latticeAction u (latticeAction v q) := by
  simp only [latticeAction, _root_.map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  ext <;> ring

/-- The neutral product of twists fixes the lattice. -/
theorem latticeAction_one (q : ℤ × ℤ) : latticeAction 1 q = q := by
  simp [latticeAction]

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ₀ : ℝ × ℝ → M} {r : ℕ}
  {C : Fin r → DecoratedCurve}

/-- In a reduced collection of pulled tight curves no two are parallel. -/
theorem pairwise_not_isParallel (hC : IsReducedCollection C) (ht : ∀ c, (C c).IsPulledTight) :
    Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve := fun a b hab hp => by
  let rev : DecoratedCurve := ⟨fun t => (C b).curve (-t), (C b).rank, (C b).monodromy,
    (C b).rank_pos, isImmersedCurve_reverse (C b).isImmersed⟩
  rcases hp with h | h
  · exact (hC.2 hab).1 (CurvePosition.isRegularlyHomotopic_of_isPulledTight (ht a) (ht b) h)
  · exact (hC.2 hab).2 (CurvePosition.isRegularlyHomotopic_of_isPulledTight (c' := rev) (ht a)
      (isPulledTight_reverse (d := rev) (ht b) rfl) h)

/-- The curves `C` are those of `CFD` in the parametrisation `φ₀ ∘ H`. -/
abbrev HasCurves (bd : Set M) (φ₀ : ℝ × ℝ → M) {r : ℕ} (C : Fin r → DecoratedCurve)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) : Prop :=
  ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N → IsTypeDOfCurves N C H

/-- Parametrisations that move the lattice alike have the same curves, given that `CFD` depends
only on the isotopy class. -/
theorem hasCurves_congr
    (hex : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N)
    (hiso : ∀ H H' : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusChange H' →
      (∀ q, H (latticePoint q) = H' (latticePoint q)) → ∀ (n n' : ℕ) (N : TypeD (Fin n))
        (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N → IsCFD bd (φ₀ ∘ H') N' →
          N.IsHomotopyEquivalent N')
    {H H' : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) (hH' : IsTorusChange H')
    (e : ∀ q, H (latticePoint q) = H' (latticePoint q)) (h : HasCurves bd φ₀ C H) :
    HasCurves bd φ₀ C H' := fun n' N' hN' => by
  obtain ⟨n, N, hN⟩ := hex H hH
  exact isTypeDOfCurves_congr (isTypeDOfCurves_of_isHomotopyEquivalent
    (CurveExistence.isHomotopyEquivalent_symm (hiso H H' hH hH' e n n' N N' hN hN'))
    (h n N hN)) hH' e

/-- A change of parametrisation under which the curves of `CFD` are carried by a change `T` of the
torus keeps them, in both directions. -/
theorem hasCurves_iff_of_move
    (hex : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N)
    (hext : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N → N.IsExtendable)
    (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve)
    {H T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) (hT : IsTorusChange T)
    (hmove : ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N →
      IsCFD bd (φ₀ ∘ T.symm.trans H) N' → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve)
        (K : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTypeDOfCurves N C' K →
          IsTypeDOfCurves N' C' (T.symm.trans K)) :
    HasCurves bd φ₀ C H ↔ HasCurves bd φ₀ C (T.symm.trans H) := by
  have hTH := isTorusChange_comp (isTorusChange_symm hT) hH
  refine ⟨fun h n' N' hN' => ?_, fun h n N hN => ?_⟩
  · obtain ⟨n, N, hN⟩ := hex H hH
    exact hmove n n' N N' hN hN' r C H (h n N hN)
  · obtain ⟨n', N', hN'⟩ := hex _ hTH
    obtain ⟨r₁, C₁, hred₁, himage₁, h₁⟩ := exists_isReducedCollection_of_isExtendable N
      (hext H hH n N hN)
    have hne₁ : Pairwise fun a b => ¬ IsParallel (C₁ a).curve (C₁ b).curve :=
      pairwise_not_isParallel hred₁ fun c => (himage₁ c).1
    obtain ⟨σ, hσ⟩ := exists_equiv_of_isTypeDOfCurves₂
      (CurvePosition.not_isProperPower_of_isReducedCollection hred₁ fun c => (himage₁ c).1)
      hne₁ hper hne
      (hmove n n' N N' hN hN' r₁ C₁ _ h₁) (h n' N' hN')
    refine isTypeDOfCurves_of_equiv h₁ hH σ fun c => ?_
    obtain ⟨Λ, ⟨hfree, hconj⟩ | ⟨hfree, hconj⟩⟩ := hσ c <;> refine ⟨Λ, ?_⟩
    · refine Or.inl ⟨?_, hconj⟩
      simpa using isFreelyHomotopic_torusChange (isTorusChange_symm hT) hfree
    · refine Or.inr ⟨?_, hconj⟩
      simpa using isFreelyHomotopic_torusChange (isTorusChange_symm hT) hfree

/-- **The curves of the reference parametrisation are those of all.** -/
theorem hasCurves_of_twist
    (hex : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N)
    (hiso : ∀ H H' : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusChange H' →
      (∀ q, H (latticePoint q) = H' (latticePoint q)) → ∀ (n n' : ℕ) (N : TypeD (Fin n))
        (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N → IsCFD bd (φ₀ ∘ H') N' →
          N.IsHomotopyEquivalent N')
    (hext : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N → N.IsExtendable)
    (htwist : ∀ H T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N →
          IsCFD bd (φ₀ ∘ T.symm.trans H) N' → N'.IsHomotopyEquivalent (twist N))
    (htwistDual : ∀ H T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1 - p.2, p.2)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N →
          IsCFD bd (φ₀ ∘ T.symm.trans H) N' → N'.IsHomotopyEquivalent (twistDual N))
    (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve)
    (h₀ : HasCurves bd φ₀ C (Homeomorph.refl (ℝ × ℝ))) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hH : IsTorusChange H) : HasCurves bd φ₀ C H := by
  suffices key : ∀ (v : FreeGroup (Fin 2)) (H H' : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H →
      IsTorusChange H' →
      (∀ q, H' (latticePoint (latticeAction v q)) = H (latticePoint q)) →
        (HasCurves bd φ₀ C H ↔ HasCurves bd φ₀ C H') by
    obtain ⟨u, hu, -⟩ := exists_twistAction_holonomy_torusChange hH
    have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
      ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
    refine (key u H _ hH hrefl fun q => ?_).2 h₀
    obtain ⟨m, hm⟩ := exists_torusChange_latticePoint hH q
    have hv := hu q m hm
    rw [hm, Homeomorph.refl_apply, id]
    refine congrArg latticePoint (Prod.ext ?_ ?_)
    · simpa [latticeAction, Matrix.mulVec, dotProduct] using congrFun hv 0
    · simpa [latticeAction, Matrix.mulVec, dotProduct] using congrFun hv 1
  intro v
  induction v using FreeGroup.induction_on with
  | C1 =>
    intro H H' hH hH' e
    simp only [latticeAction_one] at e
    exact ⟨hasCurves_congr hex hiso hH hH' fun q => (e q).symm,
      hasCurves_congr hex hiso hH' hH e⟩
  | of i =>
    intro H H' hH hH' e
    fin_cases i
    · obtain ⟨T, hT, hTl⟩ := exists_isTorusChange_latticePoint
        (a := 1) (b := -1) (c := 0) (d := 1) (by norm_num)
      have hlat : ∀ p : ℤ × ℤ, T (latticePoint p) = latticePoint (p.1 - p.2, p.2) := fun p => by
        rw [hTl]
        simp [latticePoint, sub_eq_add_neg]
      have hTH' := isTorusChange_comp (isTorusChange_symm hT) hH'
      have elat : ∀ q, T.symm.trans H' (latticePoint q) = H (latticePoint q) := fun q => by
        have hq : T.symm (latticePoint q) =
            latticePoint (latticeAction (FreeGroup.of 0) q) := by
          rw [Homeomorph.symm_apply_eq, hlat]
          simp [twistMatrix]
        rw [Homeomorph.trans_apply, hq]
        exact e q
      refine Iff.symm ((hasCurves_iff_of_move hex hext hper hne hH' hT
        fun n n' N N' hN hN' r' C' K hK => ?_).trans
          ⟨hasCurves_congr hex hiso hTH' hH elat,
            hasCurves_congr hex hiso hH hTH' fun q => (elat q).symm⟩)
      exact isTypeDOfCurves_of_isHomotopyEquivalent
        (htwistDual H' T hH' hT hlat n n' N N' hN hN') (isTypeDOfCurves_twistDual hK hT hlat)
    · obtain ⟨T, hT, hTl⟩ := exists_isTorusChange_latticePoint
        (a := 1) (b := 0) (c := -1) (d := 1) (by norm_num)
      have hlat : ∀ p : ℤ × ℤ, T (latticePoint p) = latticePoint (p.1, p.2 - p.1) := fun p => by
        rw [hTl]
        simp [latticePoint]
        ring
      have hTH := isTorusChange_comp (isTorusChange_symm hT) hH
      have elat : ∀ q, T.symm.trans H (latticePoint q) = H' (latticePoint q) := fun q => by
        obtain ⟨p, rfl⟩ : ∃ p : ℤ × ℤ, (p.1, p.2 - p.1) = q := ⟨(q.1, q.2 + q.1), by simp⟩
        rw [Homeomorph.trans_apply, ← hlat, Homeomorph.symm_apply_apply, ← e p, hlat]
        simp [latticeAction, twistMatrix, sub_eq_neg_add]
      refine (hasCurves_iff_of_move hex hext hper hne hH hT
        fun n n' N N' hN hN' r' C' K hK => ?_).trans
          ⟨hasCurves_congr hex hiso hTH hH' elat,
            hasCurves_congr hex hiso hH' hTH fun q => (elat q).symm⟩
      exact isTypeDOfCurves_of_isHomotopyEquivalent
        (htwist H T hH hT hlat n n' N N' hN hN') (isTypeDOfCurves_twist hK hT hlat)
  | inv_of i ih =>
    intro H H' hH hH' e
    refine (ih H' H hH' hH fun q => ?_).symm
    rw [← e, ← latticeAction_mul, inv_mul_cancel, latticeAction_one]
  | mul u v ihu ihv =>
    intro H H' hH hH' e
    obtain ⟨L, hL, hLl⟩ := exists_isTorusChange_latticePoint
      (a := (twistMatrix v).1 0 0) (b := (twistMatrix v).1 0 1) (c := (twistMatrix v).1 1 0)
      (d := (twistMatrix v).1 1 1) (by rw [← Matrix.det_fin_two]; exact (twistMatrix v).2)
    have hlat : ∀ q, L (latticePoint q) = latticePoint (latticeAction v q) := fun q => by
      rw [hLl]
      simp [latticePoint]
    have hH'' := isTorusChange_comp (isTorusChange_symm hL) hH
    refine (ihv H _ hH hH'' fun q => ?_).trans (ihu _ H' hH'' hH' fun q => ?_)
    · rw [Homeomorph.trans_apply, ← hlat, Homeomorph.symm_apply_apply]
    · obtain ⟨p, rfl⟩ : ∃ p, latticeAction v p = q :=
        ⟨latticeAction v⁻¹ q, by rw [← latticeAction_mul, mul_inv_cancel, latticeAction_one]⟩
      rw [Homeomorph.trans_apply, ← latticeAction_mul, e, ← hlat p, Homeomorph.symm_apply_apply]

/-- **The immersed curve invariant**, from the existence, extendability and isotopy invariance of
`CFD` and its behaviour under a twist. -/
theorem exists_immersedCurveInvariant_of_twist
    (hex : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N)
    (hiso : ∀ H H' : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → IsTorusChange H' →
      (∀ q, H (latticePoint q) = H' (latticePoint q)) → ∀ (n n' : ℕ) (N : TypeD (Fin n))
        (N' : TypeD (Fin n')), IsCFD bd (φ₀ ∘ H) N → IsCFD bd (φ₀ ∘ H') N' →
          N.IsHomotopyEquivalent N')
    (hext : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N → N.IsExtendable)
    (htwist : ∀ (φ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd φ N →
          IsCFD bd (φ ∘ T.symm) N' → N'.IsHomotopyEquivalent (twist N)) :
    (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd (φ₀ ∘ H) N) ∧
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve),
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsCFD bd (φ₀ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsCFD bd (φ₀ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)}) ∧
    ∀ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve),
      (∀ c, IsReducedCollection fun _ : Fin 1 => C₁ c) → (∀ c, (C₁ c).IsImage id (C₁ c)) →
      ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
        IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
        (∀ b, DecoratedCurve.IsDirectSum (fun c : {c // f c = b} => C₁ c) (C₂ b)) ∧
        ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
          (IsTypeDOfCurves N C₁ H ↔ IsTypeDOfCurves N C₂ H) := by
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  obtain ⟨n₀, N₀, hN₀⟩ := hex _ hrefl
  obtain ⟨r, C, hred, himage, hC⟩ :=
    exists_isReducedCollection_of_isExtendable N₀ (hext _ hrefl n₀ N₀ hN₀)
  have ht : ∀ c, (C c).IsPulledTight := fun c => (himage c).1
  have h₀ : HasCurves bd φ₀ C (Homeomorph.refl (ℝ × ℝ)) := fun n N hN =>
    isTypeDOfCurves_of_isHomotopyEquivalent
      (hiso _ _ hrefl hrefl (fun _ => rfl) n n₀ N N₀ hN hN₀) hC
  have hall : ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → HasCurves bd φ₀ C H := fun H hH =>
    hasCurves_of_twist hex hiso hext
      (fun H T _ hT hlat n n' N N' hN hN' => htwist (φ₀ ∘ H) T hT hlat n n' N N' hN hN')
      (fun H T _ hT hlat n n' N N' hN hN' =>
        LoopExchange.isHomotopyEquivalent_twistDual_of_twist htwist hT hlat hN hN')
      (CurvePosition.not_isProperPower_of_isReducedCollection hred ht)
      (pairwise_not_isParallel hred ht) h₀ hH
  refine ⟨hex, ⟨r, C, hred, himage, hall, ?_⟩, exists_isReducedCollection_isDirectSum⟩
  exact fun H hH r' C' hred' himage' n N hN hN' => exists_equiv_isEquivalent_of_isPulledTight
    hred ht hred' (fun c => (himage' c).1) (hall H hH n N hN) hN'

end BorderedFloer
