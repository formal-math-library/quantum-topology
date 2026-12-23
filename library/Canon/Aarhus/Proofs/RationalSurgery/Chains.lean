/-
Framed chains of meridians that present a rational surgery on a knot.
-/
import Canon.Kirby.Surgery
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.ChordDiagram.Graft
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.LinearAlgebra.ChainSnoc
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.Manifold3.SlamDunk.Step
import Canon.Bordism.Basic

/-!
# Chains of meridians

A rational surgery on a knot whose coefficient is the continued fraction of a list is the surgery
on a framed link: the knot and a chain of meridians with the entries of the list as framings.
Given the value of a link with a meridian added, the integral of this framed
link is a function of the list and of the integral of the knot with framing zero.

## Main definitions

* `Aarhus.chainSeries`: the function.

## Main results

* `Aarhus.framedLinkIntegral_fin_one`: the integral of a framed knot and its framing.
* `Aarhus.exists_chainLink`: the framed link.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open ChordDiagram Kontsevich

/-- The series of a chain with framings `a` on a knot: a term `exp (a_0 θ / 2)` is joined to the
series of the knot, and every further entry grafts `H` at the last circle and joins its term
`exp (a_i θ / 2)` to the new one. -/
def chainSeries (H : Space.Completed ℂ 2) :
    {l : ℕ} → (Fin (l + 1) → ℤ) → Space.Completed ℂ 1 → Space.Completed ℂ (l + 1)
  | 0, a, x => Space.Completed.connectedSum 0 (framedIntegral.expTheta ((a 0 : ℂ) / 2)) x
  | l + 1, a, x => Space.Completed.connectedSum (Fin.last (l + 1))
      (framedIntegral.expTheta ((a (Fin.last (l + 1)) : ℂ) / 2))
      (Space.Completed.graft (Fin.last l) H (chainSeries H (Fin.init a) x))

/-- Isotopic links with the same framings have the same integral. -/
theorem framedLinkIntegral_eq_finalFramedIntegral {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    {D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : L.toLink.IsotopicB D)
    (hD : D.IsMorse) : framedLinkIntegral L = finalFramedIntegral D L.framing :=
  finalFramedIntegral_eq_of_isotopic_of_isMorse (framedLinkIntegral.morsePosition L).2.2 hD
    ((framedLinkIntegral.morsePosition L).2.1.symm.trans h) L.framing

/-- The framing of a knot joins an exponential to the integral with framing zero. -/
theorem framedLinkIntegral_fin_one (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    framedLinkIntegral ⟨K, w⟩ = Space.Completed.connectedSum 0
      (framedIntegral.expTheta ((w 0 : ℂ) / 2)) (framedLinkIntegral ⟨K, fun _ => 0⟩) := by
  obtain ⟨D, hD, hDm⟩ := K.exists_isotopic_isMorse
  rw [framedLinkIntegral_eq_finalFramedIntegral ⟨K, w⟩ hD hDm,
    framedLinkIntegral_eq_finalFramedIntegral ⟨K, fun _ => 0⟩ hD hDm,
    finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed]
  simp [List.finRange_succ, framedIntegral.expTheta_zero, Space.Completed.connectedSum_one]

/-- The knot with a chain of meridians: surgery on it with the framings `a` is the surgery with
the coefficient of the continued fraction, and its integral is `Aarhus.chainSeries`, given
the value `hI` of a link with a meridian added. -/
theorem exists_chainLink {M : BordismB.ClosedOrientedManifold 3} (H : Space.Completed ℂ 2)
    (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            Space.Completed.connectedSum (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
              (Space.Completed.graft i H (framedLinkIntegral L)))
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
    (hT : T.IsZeroFramed) {l : ℕ} (a : Fin (l + 1) → ℤ) {p q : ℤ}
    (hpq : p = Matrix.chainState a 0 0 ∧ q = Matrix.chainState a 1 0 ∨
      p = -Matrix.chainState a 0 0 ∧ q = -Matrix.chainState a 1 0)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) M.orientation) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1), L.framing = a ∧
      L.toSphere.toLink.linkingMatrix L.framing = Matrix.chain a ∧
      Kirby.IsSurgery L.toSphere M.carrier M.orientation ∧
      framedLinkIntegral L = chainSeries H a (framedLinkIntegral ⟨K, fun _ => 0⟩) := by
  have key : ∀ {l : ℕ} (a : Fin (l + 1) → ℤ) (c d : ℤ),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => Matrix.chainState (Fin.init a) 0 0 * c - Matrix.chainState (Fin.init a) 0 1 * d)
        (fun _ => Matrix.chainState (Fin.init a) 1 0 * c - Matrix.chainState (Fin.init a) 1 1 * d)
        M.orientation →
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)) (U : Knot.Tube L.toSphere),
        U.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U
          (Fin.snoc (Fin.init a) c) (Fin.snoc (fun _ => 1) d) M.orientation ∧
        L.toSphere.linkingMatrix a = Matrix.chain a ∧
        framedLinkIntegral ⟨L, a⟩ = chainSeries H a (framedLinkIntegral ⟨K, fun _ => 0⟩) := by
    intro l
    induction l with
    | zero =>
      intro a c d h
      refine ⟨K, T, hT, ?_, ?_, framedLinkIntegral_fin_one K a⟩
      · convert h using 1 <;> ext i <;> fin_cases i <;>
          simp [Fin.snoc, Matrix.chainState]
      · ext i j
        fin_cases i
        fin_cases j
        simp [Matrix.chain]
    | succ l ih =>
      intro a c d h
      set e := Fin.init a (Fin.last l) with he
      obtain ⟨L, U, hU, hLM, hLmat, hLZ⟩ := ih (Fin.init a) (e * c - d) c (by
        have hs := Matrix.chainState_snoc (Fin.init (Fin.init a)) e
        rw [Fin.snoc_init_self] at hs
        convert h using 1 <;> ext <;> rw [hs] <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
      obtain ⟨L', hiso, L₂, hmer, hZ⟩ := hI ⟨L, Fin.init a⟩ (Fin.last l) (a (Fin.last (l + 1)))
      obtain ⟨T₂, hT₂, hM₂⟩ := hLM.exists_of_hasMeridian hU (j := Fin.last l) (a := e) (c := c)
        (d := d) (Fin.snoc_last _ _) (Fin.snoc_last _ _) hiso hmer
      rw [Fin.snoc_init_self] at hZ
      refine ⟨L₂, T₂, hT₂, ?_, ?_, ?_⟩
      · convert hM₂ using 2
        · rw [Fin.update_snoc_last, Fin.snoc_init_self]
        · rw [Fin.update_snoc_last]
          ext i
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · have hold : ∀ i j : Fin (l + 1),
            L₂.linkingNumber i.castSucc j.castSucc = L.linkingNumber i j := fun i j => by
          have hsub : L₂.sublink Fin.castSuccEmb = L' := Knot.Link.ext hmer.1
          rw [hiso.linkingNumber_eq i j, ← hsub, Knot.Link.linkingNumber_sublink]
          rfl
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Knot.Link.linkingMatrix_apply_self]
          simp [Matrix.chain]
        rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Knot.Link.sphereLinkingNumber_toSphere]
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j =>
            rw [Knot.Link.linkingNumber_symm, hmer.linkingNumber_last,
              (Matrix.chain_isSymm a).apply j.castSucc, Matrix.chain_castSucc_last]
        | cast i =>
          induction j using Fin.lastCases with
          | last => rw [hmer.linkingNumber_last, Matrix.chain_castSucc_last]
          | cast j =>
            have hne : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
            rw [hold, Matrix.chain_castSucc_castSucc, ← hLmat,
              Knot.Link.linkingMatrix_apply_of_ne _ _ hne,
              Knot.Link.sphereLinkingNumber_toSphere]
      · rw [hZ, hLZ]
        rfl
  have hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => Matrix.chainState a 0 0) (fun _ => Matrix.chainState a 1 0) M.orientation :=
    hM.neg_coefficients fun _ => hpq.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => by omega
  have hs := Matrix.chainState_snoc (Fin.init a) (a (Fin.last l))
  rw [Fin.snoc_init_self] at hs
  have hcol : ∀ i, Matrix.chainState a i 0 =
      Matrix.chainState (Fin.init a) i 0 * a (Fin.last l) -
        Matrix.chainState (Fin.init a) i 1 * 1 := fun i => by
    rw [hs]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hcol, hcol] at hM'
  obtain ⟨L, U, hU, hLM, hLmat, hLZ⟩ := key a (a (Fin.last l)) 1 hM'
  have hone : (Fin.snoc (fun _ => 1) 1 : Fin (l + 1) → ℤ) = fun _ => 1 :=
    funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
  rw [hone, Fin.snoc_init_self] at hLM
  exact ⟨⟨L, a⟩, rfl, hLmat, hLM.isSurgery_toSphere hU fun _ => rfl, hLZ⟩

end Aarhus

end
