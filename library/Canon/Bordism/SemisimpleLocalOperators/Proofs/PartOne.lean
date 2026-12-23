/-
Semisimple theories on simply connected four-manifolds of one Euler characteristic, signature and
parity.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Invariants
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.PartitionFunction
import Canon.Bordism.StablyDiffeomorphic.Proofs.SemisimpleInvariance

/-!
# Euler characteristic, signature and parity decide semisimple theories

Simply connected closed four-manifolds which are stably sums of planes are stably diffeomorphic
when their Euler characteristics, signatures and parities agree: padded with planes they are sums
of equally many planes with the sphere.  Semisimple theories are invariant under stable
diffeomorphism.

## Main results

* `HandleCalculus.Wall.isStablyDiffeomorphic_of_eulerChar_eq_of_signature_eq`.
* `BordismB.TQFT.partitionFunction_eq_of_planesStable`.
-/

open Set Function Manifold AlgebraicTopology SingularHomology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {X Y : ClosedFour}

/-- **Euler characteristic, signature and parity decide stable diffeomorphism**, for manifolds
which are stably sums of planes, if the two manifolds of every pair of spheres are stably
diffeomorphic. -/
theorem isStablyDiffeomorphic_of_eulerChar_eq_of_signature_eq [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier] (hX : IsPlanesStable X) (hY : IsPlanesStable Y)
    (hχ : eulerCharacteristic X.carrier = eulerCharacteristic Y.carrier)
    (hσ : ∀ t, IsSignature 1 X.orientation t ↔ IsSignature 1 Y.orientation t)
    (hpar : HasEvenForm X ↔ HasEvenForm Y)
    (hpair : ∀ Z Z' M F F', IsSpherePair Z Z' M F F' → Z.IsStablyDiffeomorphic Z') :
    X.IsStablyDiffeomorphic Y := by
  obtain ⟨hXs, α, β, γ, δ, V, hV, hVS⟩ := hX.exists_planes
  obtain ⟨hYs, α', β', γ', δ', U, hU, hUS⟩ := hY.exists_planes
  have := simplyConnectedSpace_sphereFour
  have := hV.simplyConnectedSpace
  have := hU.simplyConnectedSpace
  set m := α + β + α' + β'
  obtain ⟨V₁, hV₁⟩ := exists_planesSum (m - α) (m - β) V
  obtain ⟨U₁, hU₁⟩ := exists_planesSum (m - α') (m - β') U
  have hVX := hV.add hV₁
  have hUY := hU.add hU₁
  rw [show α + 1 + (m - α) = 1 + m by omega, show β + 1 + (m - β) = 1 + m by omega] at hVX
  rw [show α' + 1 + (m - α') = 1 + m by omega, show β' + 1 + (m - β') = 1 + m by omega] at hUY
  have hVU : V₁.Equiv U₁ := by
    obtain ⟨r, s, -, hP, hP'⟩ := exists_planeSigns
    obtain ⟨a, b, ha⟩ := exists_hasRealForm_of_simplyConnected X
    obtain ⟨c, d, hc⟩ := exists_hasRealForm_of_simplyConnected Y
    have hab := ((hσ _).1 ha.isSignature).eq_of_compactSpace hc.isSignature
    have hV₁' := (hVX.hasRealForm hP hP' ha).isSignature
    have hU₁' := (hUY.hasRealForm hP hP' hc).isSignature
    obtain ⟨h₁, h₂⟩ := (hVS.add hV₁).eq_and_eq_of_eulerChar_eq (hUS.add hU₁)
      (by rw [hVX.eulerChar_eq, hUY.eulerChar_eq, hχ])
      (fun t ht => by
        rw [ht.eq_of_compactSpace hV₁']
        convert hU₁' using 1
        push_cast
        linarith)
    exact (hVS.add hV₁).unique (h₁ ▸ h₂ ▸ hUS.add hU₁)
  obtain ⟨X', Y', hX', hY', hXV, hYV⟩ := exists_planesPair hXs hYs hVX
    (hUY.congr (BordismB.Equiv.refl Y) (BordismB.Equiv.symm hVU))
  exact isStablyDiffeomorphic_of_planesPair hXs hpar hX' hY' hXV hYV hpair

end HandleCalculus.Wall

open HandleCalculus.Wall

namespace BordismB.TQFT

universe u

/-- **Semisimple theories see only Euler characteristic, signature and parity** on simply
connected manifolds which are stably sums of planes, if the two manifolds of every pair of spheres
are stably diffeomorphic. -/
theorem partitionFunction_eq_of_planesStable {k : Type u} [Field k]
    {Z : TQFT 3 (ModuleCat.{u} k)} (hZ : Z.IsSemisimple) (M N : ClosedFour)
    [SimplyConnectedSpace M.carrier] [SimplyConnectedSpace N.carrier]
    (hχ : eulerCharacteristic M.carrier = eulerCharacteristic N.carrier)
    (hσ : ∀ t, IsSignature 1 M.orientation t ↔ IsSignature 1 N.orientation t)
    (hpar : ∀ P Q, IsHomologyIntersectionForm M.orientation (k := 2) P →
      IsHomologyIntersectionForm N.orientation (k := 2) Q →
        ((∀ x, Even (P x x)) ↔ ∀ y, Even (Q y y)))
    (hplanes : ∀ W : ClosedFour, SimplyConnectedSpace W.carrier → IsPlanesStable W)
    (hpair : ∀ Z Z' M F F', IsSpherePair Z Z' M F F' → Z.IsStablyDiffeomorphic Z') :
    Z.partitionFunction M = Z.partitionFunction N := by
  have heven : HasEvenForm M ↔ HasEvenForm N := by
    obtain ⟨P, hP, hPu⟩ := existsUnique_form M.orientation
    obtain ⟨Q, hQ, hQu⟩ := existsUnique_form N.orientation
    refine ⟨fun h R hR => ?_, fun h R hR => ?_⟩
    · exact (hQu R hR) ▸ (hpar P Q hP hQ).1 (h P hP)
    · exact (hPu R hR) ▸ (hpar P Q hP hQ).2 (h Q hQ)
  have h := map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra Z hZ.2 M N
    (isStablyDiffeomorphic_of_eulerChar_eq_of_signature_eq (hplanes M ‹_›) (hplanes N ‹_›)
      hχ hσ heven hpair)
  unfold partitionFunction
  rw [h]

end BordismB.TQFT

end
