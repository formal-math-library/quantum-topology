import Canon.Bridge.Proofs.Export.TQFT.KirbyColour
import Canon.Bridge.Proofs.Export.TQFT.SkeinVectorMap
import Canon.Bridge.Proofs.Export.TQFT.SurgeryColouring
import Canon.Bridge.Proofs.Export.TQFT.SurgeryRelBoundary
import Canon.Export.TQFT.VectorWithLinkEqSMul.Statements
import Canon.Lemmas.Export.Skein.CableReindex
import Canon.Lemmas.Export.Skein.ColouredLink

/-!
# Proof of the surgery axiom
-/

open scoped Manifold ContDiff
open BordismB Polynomial

namespace Export

/-- The surgery axiom.

Route: the older `exists_vector_withLink_eq_smul` of the surgery axiom, through
`Export.exists_mk_eq_sum_cable_of_isSurgeryAlong`, for the surgery inside the copies given by
`Export.IsSurgeryRelBoundary.isSurgeryAlong_openTube`, whose bands across the cores are the narrow
ones of the statement.  The linear map comes from the older skein vectors
(`Export.exists_skeinModule_toStateSpace`); the older list puts the link before the cores and
carries `η ^ n` in the scalar, so the bands are reordered and the scalar is moved into the
colour. -/
theorem exists_vector_withLink_eq_smul_proved (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M M' : ExtendedBordismB E S) [ConnectedSpace M.toBordismB.carrier] {n : ℕ}
    (κ : Fin n → ℝ × ℂ → M.toBordismB.carrier) (f : M.toBordismB.carrier → M'.toBordismB.carrier)
    (ν : Fin n → ℝ × ℂ → M'.toBordismB.carrier)
    (h : IsSurgeryRelBoundary M.toBordismB M'.toBordismB κ f ν) :
    ∃ (s : ℤ) (q : Skein.SkeinModule M.toBordismB.orientation ℂ A →ₗ[ℂ] WRT.StateSpace p A S),
      (∀ K : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier,
        q (Skein.SkeinModule.mk M.toBordismB.orientation ℂ A K) = WRT.StateSpace.mk p A M K) ∧
      ∀ (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (m : ℕ)
        (c : Fin m → ℝ × ℝ → M.toBordismB.carrier), IsBandParametrisation L c →
        (∀ (i : Fin n) (u t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
          framedCores κ i (u, t) ∉ (L : Set M.toBordismB.carrier)) →
        ∀ L' : Skein.FramedLink (𝓡∂ (2 + 1)) M'.toBordismB.carrier,
          (L' : Set M'.toBordismB.carrier) = f '' (L : Set M.toBordismB.carrier) →
          WRT.StateSpace.mk p A M' L' = levelKappa p A ^ s •
            q (colouredLink M.toBordismB.orientation A
              (Fin.append (fun _ => Polynomial.C (levelEta p A) * levelKirbyColour p A)
                fun _ => X)
              (Fin.append (framedCores κ) c)) := by
  obtain ⟨q, hq⟩ := exists_skeinModule_toStateSpace hp hA M
  obtain ⟨s, key⟩ := exists_mk_eq_sum_cable_of_isSurgeryAlong hp hA h.isSurgeryAlong_openTube
  refine ⟨s, q, hq, fun L m c hc hd L' hL' => ?_⟩
  let C₀ : Fin n → ℝ × ℝ → M.toBordismB.carrier := framedCores κ
  have hC₀ : coreBands (fun i => M.toBordismB.toOtherDiffeomorph ∘ openTube (κ i)) = C₀ := by
    funext i v
    obtain ⟨⟨⟨-, -, -, hκi⟩, -⟩, -⟩ := h
    show M.toBordismB.toOtherDiffeomorph.symm (M.toBordismB.toOtherDiffeomorph
      (openTube (κ i) (Circle.exp (2 * Real.pi * v.1), (v.2 : ℂ)))) = _
    rw [Diffeomorph.symm_apply_apply, openTube_exp fun t t' w hw he =>
      (hκi i i _ ⟨trivial, mem_closedBall_zero_iff.2 hw.le⟩ _
        ⟨trivial, mem_closedBall_zero_iff.2 hw.le⟩).2 ⟨rfl, rfl, cexp_eq_of_circleExp_eq he⟩]
    refine congrArg (fun w => κ i (2 * Real.pi * v.1, w)) ?_

    simp [Canon.BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.real_smul, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hdisj : Disjoint (Skein.bandSet c) (Skein.bandSet C₀) := Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, u, t, ht, rfl⟩ := hx'
    exact hd i u t (abs_le.1 ht) (hc.2 ▸ hx)
  rw [hC₀] at key
  have e := key c hc.1 hdisj L' (by
    rw [hL', hc.2]
    exact Set.image_congr fun u _ => by simp)
  -- the combination of cables on the right hand side
  let g : (Fin (n + m) → ℕ) → WRT.StateSpace p A S := fun k =>
    WRT.StateSpace.mk p A M (Skein.cable (𝓡∂ (2 + 1)) (Fin.append C₀ c) k)
  let P : Fin (n + m) → ℂ[X] := Fin.append (fun _ => levelKirbyColour p A) fun _ => X
  have hrhs : q (colouredLink M.toBordismB.orientation A
      (Fin.append (fun _ => Polynomial.C (levelEta p A) * levelKirbyColour p A) fun _ => X)
      (Fin.append C₀ c)) = levelEta p A ^ n • Skein.threadSum P g := by
    rw [colouredLink_eq_threadFamily _ A _ ((hC₀ ▸ isBandFamily_coreBands
      h.isSurgeryAlong_openTube).append hc.1 hdisj.symm), Skein.threadFamily, map_sum]
    simp only [map_smul, hq]
    have hP : (Fin.append (fun _ : Fin n => Polynomial.C (levelEta p A) * levelKirbyColour p A)
        fun _ : Fin m => X) =
        fun i => Polynomial.C (Fin.append (fun _ : Fin n => levelEta p A) (fun _ : Fin m => 1) i) *
          P i := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [P]
    rw [hP]
    refine (threadSum_C_mul _ P g).trans ?_
    simp [Fin.prod_univ_add]
  rw [hrhs, e, ← WRT.eta_eq_so3Eta, ← WRT.kappa_eq_bhmvKappa, smul_smul,
    mul_comm (levelKappa p A ^ s)]
  refine congrArg₂ (· • ·) rfl ?_
  -- the two orders of the bands
  have hPe : (Fin.append (fun _ : Fin m => X) fun _ : Fin n => Canon.Skein.levelKirbyColour A p) =
      fun i => P (finAddFlip i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [P, levelKirbyColour, levelKirbyColour_eq_twistedColor]
  have hbe : Fin.append c C₀ = fun i => Fin.append C₀ c (finAddFlip i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [hPe, hbe]
  refine (Skein.threadSum_comp_equiv finAddFlip P _).trans ?_
  exact congrArg (Skein.threadSum P) (funext fun k =>
    congrArg (WRT.StateSpace.mk p A M) (cable_comp_equiv finAddFlip (Fin.append C₀ c) k))

end Export
