/-
Homology coloured by the Kirby colour and its halves, in terms of cabled homology.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.CobordismAction
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Value.Discharge

/-!
# Values of coloured Khovanov homology at the Kirby colour and at its halves

Coloured homology exists for every framed link and all colours.  Along any tube that frames the
link, the colours `ω_a` of given parities give the cabled homology of the class with those entries,
in the same bidegree, and the Kirby colour gives the product of these over all parities.

## Main results

* `FoamCat.KirbyColour.exists_isColouredKhR`: existence.
* `FoamCat.KirbyColour.IsColouredKhR.nonempty_equiv_cabled`: the value at halves.
* `FoamCat.KirbyColour.IsColouredKhR.exists_halves`: the value at the Kirby colour.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Lasagna
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Theory.{0} k 2}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

omit [CharZero k] in
/-- Being the cable functor of an algebra does not see how the function of degrees is written. -/
theorem exists_isCableIso_congr {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {T : Knot.Tube K} {Φ : MultilinearFunctor k n}
    {D D' : (Fin n → ℤ) → (Fin n → ℕ) → ℤ × ℤ → ℤ × ℤ} (hD : ∀ t m p, D t m p = D' t m p) :
    (∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (D t m p),
        IsCableIso A T Φ η) →
      ∃ η : ∀ t m p, Φ.toFunctor.obj (powers k t m) p ≃ₗ[k] A.space (framedCable T m) (D' t m p),
        IsCableIso A T Φ η := by
  obtain rfl : D = D' := funext fun t => funext fun m => funext fun p => hD t m p
  exact id

/-- A cabling functor of Khovanov homology is a cabling functor with no regrading. -/
theorem IsKhovanovCablingFunctor.toCablingFunctor
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K}
    {Φ : MultilinearFunctor k n} (h : IsKhovanovCablingFunctor A T Φ) :
    IsCablingFunctor A T Φ :=
  ⟨exists_isCableIso_congr (fun t m p => by simp [cableDegree]) h.exists_cableIso⟩

/-- **Every framed link has a Khovanov homology in every colour.** -/
theorem exists_isColouredKhR (hA : IsFoamKhRAlgebra A)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (X : Fin n → AnnularColour k) : ∃ H, IsColouredKhR A L X H := by
  obtain ⟨K, U, hK, hU⟩ := exists_tube_framing L
  obtain ⟨Φ, hΦ⟩ :=
    exists_isCablingFunctor_isKhRTwo (GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA) U 0
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
  have hΦ' : IsKhovanovCablingFunctor A U Φ :=
    ⟨hA, exists_isCableIso_congr (fun t m p => by simp [cableDegree]) hΦ.exists_cableIso⟩
  exact ⟨Ψ.obj X, K, U, hK, hU, Φ, Ψ, hΦ', hΦ'.actsByCobordisms, hΨ, fun _ => ⟨Iso.refl _⟩⟩

/-- **The homology coloured by halves of given parities** is, along every tube that frames the
link, the cabled homology of the class with these entries, bidegree by bidegree. -/
theorem IsColouredKhR.nonempty_equiv_cabled {a : Fin n → Fin 2}
    (hH : IsColouredKhR A L (fun l => kirbyColourPart k (a l).val) H)
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T) (p : ℤ × ℤ) :
    Nonempty (H p ≃ₗ[k] ↥(CabledHomology.gradedPiece A T (fun l => ((a l).val : ℤ)) p)) := by
  obtain ⟨K, U, hK, hU, Φ, Ψ, hΦ, -, hΨ, value⟩ := hH
  have hA := hΦ.isKhRTwo
  obtain ⟨K', T', Ξ, hK', hT', hi, hΞ⟩ := exists_spaceTube_carried L hT
  have hΦ' : IsCablingFunctor A T' Φ := hΦ.toCablingFunctor.of_linkingNumber_eq
    (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hK'.symm)) fun i => (hU i).trans (hT' i).symm
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  obtain ⟨inSpace⟩ := nonempty_halves_equiv_cabledPiece hA
    (fun q => hA.factorsThroughSymmetricGroups T'.toSphere q)
    (Theory.ignoresSweptFields_of_ignoresFraming hA.ignoresFraming T'.toSphere)
    (hasUniqueGeneratorShells_of_cap hA hcap T') hx
    (fun _ b => exists_handledShell_dot A (hA.ignoresFraming _) x 2 hcap b) hΦ' hΨ a p
  obtain ⟨moved⟩ := CabledHomology.nonempty_gradedPiece_equiv_of_isotopic A
    (fun l => ((a l).val : ℤ)) hi hΞ p
  obtain ⟨e⟩ := value p
  exact ⟨((e.toLinearEquiv.trans inSpace).trans
    (LinearEquiv.ofEq _ _ (by rw [Pi.zero_apply, sub_zero]))).trans moved.symm⟩

/-- **The homology coloured by the Kirby colour** is the product, over the parities of the
components, of homologies coloured by the halves. -/
theorem IsColouredKhR.exists_halves (hH : IsColouredKhR A L (fun _ => kirbyColour k) H) :
    ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      (∀ a, IsColouredKhR A L (fun l => kirbyColourPart k (a l).val) (G a)) ∧
      ∀ p, Nonempty (H p ≃ₗ[k] ((a : Fin n → Fin 2) → G a p)) := by
  obtain ⟨K, U, hK, hU, Φ, Ψ, hΦ, hact, hΨ, value⟩ := hH
  refine ⟨fun a => Ψ.obj fun l => kirbyColourPart k (a l).val,
    fun a => ⟨K, U, hK, hU, Φ, Ψ, hΦ, hact, hΨ, fun _ => ⟨Iso.refl _⟩⟩, fun p => ?_⟩
  obtain ⟨e⟩ := value p
  obtain ⟨sum⟩ := nonempty_kirbyValue_iso hΨ p
  exact ⟨(e ≪≫ sum).toLinearEquiv.trans (LinearEquiv.piCongrRight fun a =>
    (nonempty_partsValue_iso hΨ p fun l => (a l).val).some.symm.toLinearEquiv)⟩

end FoamCat.KirbyColour

end
