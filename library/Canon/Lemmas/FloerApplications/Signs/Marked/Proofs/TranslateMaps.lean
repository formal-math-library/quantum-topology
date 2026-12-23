/-
Lemmas only: the signed triangle map of a translate, from signed ends and base systems.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TranslateMove
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TranslateSystems
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FloerAnalysis.ISO.Step

/-!
# The triangle map of a small translate

In any two generic sets there are good paths near the complex structure at which the differentials
square to zero, and near it the top of the cores and the translate is a cycle of some system.
Systems for all tamed paths change to systems for the triangles there, so the blocked triangle map
of a regular family is the signed count of a translate.

## Main results

* `FarFloer.Signs.HasBaseTriangleSystems`, `FarFloer.Signs.HasBandTopCycle`: the inputs.
* `FarFloer.Signs.hasTranslateTriangleMaps_of_signedEnds`: the maps.
-/

open Set Function Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy FloerAnalysis.Orientation FarFloer.ContactIndependence
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

/-- Every triple of a multi-diagram has systems of orientations for all tamed paths with one for
the triangles of the families at any three paths of the data. -/
def HasBaseTriangleSystems : Prop :=
  ∀ (n : ℕ) (N : MultiDiagram n) (Δ : MultiAnalyticData N) (i j l : Fin n) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
    (Δ.pairData i j hij).IsPath Jab → (Δ.pairData j l hjl).IsPath Jbc →
    (Δ.pairData i l hil).IsPath Jac →
    ∃ (Oab : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (Obc : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J}
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (Oac : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)))
      (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)))
      (G : Set (N.Generator i j)),
      (∀ (T : ℝ) (K), 1 ≤ T → IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
        (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K → K ∈ 𝒦) ∧
      Nonempty (TriangleOrientation Oab Obc Oac Jab Jbc Jac 𝒦 G)

/-- Every generic set has paths of the cores and their small translate, as near to the complex
structure as wished, at which some system has the top as a cycle of its blocked differential. -/
def HasBandTopCycle : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η : ℝ), 0 < η →
    ∀ h : IsBandModel D (z : Set D.Surface) Q G
      ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
    IsRigid ((bandQuadruple h).pair 0 1 (by decide)) z →
    ∀ (Δ : MultiAnalyticData (bandQuadruple h))
      (Good : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop),
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath Good →
      ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∃ J ∈ O, (Δ.pairData 1 3 (by decide)).IsPath J ∧ Good J ∧
        ∃ o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d) | (Δ.pairData 1 3 (by decide)).IsPath J}
            (torus (range ∘ (bandQuadruple h).curve 1)) (torus (range ∘ (bandQuadruple h).curve 3)),
          blockedDifferential (D := (bandQuadruple h).pair 1 3 (by decide)) z o J
            (single (bandTop h 0 2) 1) = 0

/-- **The triangle maps of translates**, from signed ends, base systems, the cycle at the top and
differentials that square to zero. -/
theorem hasTranslateTriangleMaps_of_signedEnds (hends : HasSignedEnds)
    (hbase : HasBaseTriangleSystems) (hcycle : HasBandTopCycle)
    (hsq : ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z → HasBlockedSquareZero D z) :
    HasTranslateTriangleMaps := by
  intro D z Q G r φ η hη h hR₁ hR₃ Δ Good Good' hG hG' O hO
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let N := bandQuadruple h
  have hadm : N.IsAdmissible := isAdmissible_bandQuadruple h
  -- the conditions on the paths
  let P : Fin 3 → ∀ i j : Fin 4, i < j →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop :=
    fun a i j hij J => match a with
      | 0 => Δ.IsGoodPath 4 i j hij.ne J
      | 1 => (i = 0 → j = 1 → Good' J) ∧ (i = 0 → j = 3 → Good J)
      | 2 => i = 0 → (j = 1 ∨ j = 3) →
          ∀ o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d) | (Δ.pairData i j hij.ne).IsPath J}
            (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)),
            blockedDifferential (D := N.pair i j hij.ne) z o J ∘ₗ
              blockedDifferential (D := N.pair i j hij.ne) z o J = 0
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO P fun a i j hij => by
    have hall := HS.holdsForGenericPath_of_forall (Δ.pairData i j hij.ne) (P := fun _ => True)
      fun _ => trivial
    fin_cases a
    · exact Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) hij.ne
        (hadm.pair hij.ne)
    · by_cases h01 : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := h01
        obtain ⟨U, hU, hd, hUP⟩ := hG'
        exact ⟨U, hU, hd, fun J hJ => ⟨fun _ _ => hUP J hJ, fun _ e => absurd e (by decide)⟩⟩
      by_cases h03 : i = 0 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := h03
        obtain ⟨U, hU, hd, hUP⟩ := hG
        exact ⟨U, hU, hd, fun J hJ => ⟨fun _ e => absurd e (by decide), fun _ _ => hUP J hJ⟩⟩
      obtain ⟨U, hU, hd, -⟩ := hall
      exact ⟨U, hU, hd, fun J _ => ⟨fun e e' => (h01 ⟨e, e'⟩).elim,
        fun e e' => (h03 ⟨e, e'⟩).elim⟩⟩
    · by_cases hc : i = 0 ∧ (j = 1 ∨ j = 3)
      · obtain ⟨rfl, rfl | rfl⟩ := hc
        · obtain ⟨U, hU, hd, hUP⟩ := hsq (N.pair 0 1 (by decide)) z hR₁ (Δ.pairData 0 1 (by decide))
          exact ⟨U, hU, hd, fun J hJ _ _ => hUP J hJ⟩
        · obtain ⟨U, hU, hd, hUP⟩ := hsq (N.pair 0 3 (by decide)) z hR₃ (Δ.pairData 0 3 (by decide))
          exact ⟨U, hU, hd, fun J hJ _ _ => hUP J hJ⟩
      obtain ⟨U, hU, hd, -⟩ := hall
      exact ⟨U, hU, hd, fun J _ e e' => (hc ⟨e, e'⟩).elim⟩
  obtain ⟨ho₁, hp₁, hP₁⟩ := hJ 0 1 (by decide)
  obtain ⟨ho₃, hp₃, hP₃⟩ := hJ 0 3 (by decide)
  obtain ⟨J₂, ho₂, hp₂, hgood₂, obc, hobc⟩ := hcycle D z Q G r φ η hη h hR₁ Δ _
    (Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num)
      (show (1 : Fin 4) ≠ 3 by decide) (hadm.pair _)) O hO
  let L : Fin 4 → Fin 4 → N.PathOn := fun i j => if i = 1 ∧ j = 3 then J₂ else J i j
  refine ⟨L 0 1, ho₁, L 1 3, ho₂, L 0 3, ho₃, hp₁, hp₂, hp₃, (hP₁ 1).1 rfl rfl, (hP₃ 1).2 rfl rfl,
    Δ.IsRegularFamily 4 L 0 1 3,
    holdsForGenericTriangleFamily_isRegularFamily Δ (by decide) (by decide) (by decide) hp₁ hp₂
      hp₃, fun K hK => ?_⟩
  obtain ⟨Oab, Obc, Oac, 𝒦, G', h𝒦, ⟨base⟩⟩ := hbase 4 N Δ 0 1 3 (by decide) (by decide)
    (by decide) (L 0 1) (L 1 3) (L 0 3) hp₁ hp₂ hp₃
  obtain ⟨-, T, hT, hfam⟩ := id hK
  obtain ⟨oab⟩ := nonempty_pointedOrientation (Δ.pairData 0 1 (by decide))
  obtain ⟨o₁, o₂, o₃, -, h₂, ⟨o⟩⟩ := exists_triangleSystem_bandModel h
    (Δ.pairData 0 1 (by decide)) (Δ.pairData 1 3 (by decide)) (Δ.pairData 0 3 (by decide)) base
    oab obc
  obtain ⟨hcomm, hunit⟩ := blockedTriangleMap_of_regular Δ (by decide) (by decide) (by decide)
    hends hadm (z := z)
    (fun p hp => ⟨fun hc => hR₁.notMem_circleSet hp (Or.inl hc),
      fun hc => hR₁.notMem_circleSet hp (Or.inr hc),
      fun hc => hR₃.notMem_circleSet hp (Or.inr hc)⟩)
    (J := L) (hP₁ 0) hgood₂ (hP₃ 0) hK o (h𝒦 T K hT hfam) (θ := bandTop h 0 2)
    ((LinearMap.congr_fun (h₂ z (L 1 3)) _).trans hobc)
  exact ⟨o₁, o₂, o₃, 𝒦, G', o, fun x v => hunit x v, hcomm,
    (hP₁ 2) rfl (Or.inl rfl) o₁, (hP₃ 2) rfl (Or.inr rfl) o₃⟩

end FarFloer.Signs

end
