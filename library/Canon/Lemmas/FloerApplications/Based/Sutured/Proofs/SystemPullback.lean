/-
Systems of a capped diagram pulled back to the balanced diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedWeights
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Sutured.RealisedDomains
import Canon.Lemmas.FloerApplications.Sutured.SphereSumDomains
import Canon.Lemmas.FloerAnalysis.Orientation.Twist
import Canon.Lemmas.Sutured.Orientations.Nonempty

/-!
# The pull-back of a capped system

Let the domain of every class of a balanced diagram be that of a class with a representative in
the domain of a capping.  The ratio of a system of the diagram to one of the capped diagram is then
a sign of all classes of the diagram, by the lift of such a representative to the part inside;
it depends on the domain alone and multiplies, so it twists the system to one that gives each
counted disc the sign of its image.

## Main results

* `FarFloer.Based.Piece.exists_sign`: the ratio as a sign of all classes.
* `FarFloer.Based.exists_system_weighted`: the pulled back system.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric TopologicalSpace HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Orientation Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

open FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K)

namespace Piece

variable [Nonempty (part C)]
  {χ : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄,
    WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y → ℤˣ}

/-- A character of the part that depends only on the domain, as a sign of all classes of the
diagram, when their domains are realised in the compact set. -/
theorem exists_sign (hreal : RealisesDomains D K)
    (hmul : ∀ ⦃x y z : ↥(lowerTorus C ∩ upperTorus C)⦄
      (φ : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y)
      (φ' : WhitneyClass (lowerTorus C) (upperTorus C) (y : Space C) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hdom : ∀ ⦃x y : ↥(lowerTorus C ∩ upperTorus C)⦄
      (φ φ' : WhitneyClass (lowerTorus C) (upperTorus C) (x : Space C) y) (f f' : part C → ℤ),
      IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ f →
      IsDomain (range ∘ pieceCurves (lower_mem C)) (range ∘ pieceCurves (upper_mem C)) φ' f' →
      EqOn f f' (offCurves (range ∘ pieceCurves (lower_mem C))
        (range ∘ pieceCurves (upper_mem C))) → χ φ = χ φ') :
    ∃ κ : ∀ ⦃x y : D.Generator⦄,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 → ℤˣ,
      (∀ ⦃x y z : D.Generator⦄
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
        κ (x := x) (y := z) (juxtapose φ φ') = κ φ * κ φ') ∧
      (∀ ⦃x y : D.Generator⦄
        (φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f → κ φ = κ φ') ∧
      ∀ ⦃x y : D.Generator⦄ {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
        (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
        {u₀ : C(closedBall (0 : ℂ) 1, Space C)}
        (h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C)
          (liftPoint C y) u₀),
        (∀ z, u z = toDiagram C (u₀ z)) →
          κ (x := x) (y := y) (Quot.mk _ ⟨u, hu⟩) = χ (Quot.mk _ ⟨u₀, h₀⟩) := by
  -- lifts of two discs with one domain have one sign
  have hindep : ∀ {x y : D.Generator} {u u' : C(closedBall (0 : ℂ) 1, D.SymProduct)}
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
      (hu' : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u')
      {u₀ u₀' : C(closedBall (0 : ℂ) 1, Space C)}
      (h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C)
        (liftPoint C y) u₀)
      (h₀' : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C)
        (liftPoint C y) u₀') (f : D.Surface → ℤ),
      (∀ z, u z = toDiagram C (u₀ z)) → (∀ z, u' z = toDiagram C (u₀' z)) →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u', hu'⟩) f →
      χ (x := liftPoint C x) (y := liftPoint C y) (Quot.mk _ ⟨u₀, h₀⟩) =
        χ (Quot.mk _ ⟨u₀', h₀'⟩) := by
    intro x y u u' hu hu' u₀ u₀' h₀ h₀' f huu huu' hf hf'
    obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨u₀, h₀⟩ :
      WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y))
    obtain ⟨g', hg'⟩ := exists_isDomain (Quot.mk _ ⟨u₀', h₀'⟩ :
      WhitneyClass (lowerTorus C) (upperTorus C) (liftPoint C x : Space C) (liftPoint C y))
    exact hdom _ _ g g' hg hg' fun q hq =>
      (domain_piecePoints h₀ hu huu hf hg hq).symm.trans
        (domain_piecePoints h₀' hu' huu' hf' hg' hq)
  have hlift : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∃ (u : C(closedBall (0 : ℂ) 1, D.SymProduct))
        (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
        (u₀ : C(closedBall (0 : ℂ) 1, Space C))
        (_ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C)
          (liftPoint C y) u₀) (f : D.Surface → ℤ),
        (∀ z, u z = toDiagram C (u₀ z)) ∧ IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
          IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f := by
    intro x y φ
    obtain ⟨u, hu, f, hpts, hf, hf'⟩ := hreal x y φ
    obtain ⟨u₀, h₀, huu, -⟩ := exists_lift C hu fun z p hp => C.subset_source (hpts z p hp)
    exact ⟨u, hu, u₀, h₀, f, huu, hf, hf'⟩
  choose U hU U₀ hU₀ F hUU hF hF' using hlift
  have hread : ∀ {x y : D.Generator}
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
      {u₀ : C(closedBall (0 : ℂ) 1, Space C)}
      (h₀ : IsWhitneyDisk (lowerTorus C) (upperTorus C) (liftPoint C x : Space C)
        (liftPoint C y) u₀) (f : D.Surface → ℤ),
      (∀ z, u z = toDiagram C (u₀ z)) → IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f →
      χ (x := liftPoint C x) (y := liftPoint C y) (Quot.mk _ ⟨U₀ x y φ, hU₀ x y φ⟩) =
        χ (Quot.mk _ ⟨u₀, h₀⟩) := fun φ u hu u₀ h₀ f huu hf hf' =>
    hindep (hU _ _ φ) hu (hU₀ _ _ φ) h₀ _ (hUU _ _ φ) huu (hF' _ _ φ)
      (hf'.congr fun q hq => hf.eqOn (hF _ _ φ) hq)
  refine ⟨fun x y φ => χ (x := liftPoint C x) (y := liftPoint C y)
      (Quot.mk _ ⟨U₀ x y φ, hU₀ x y φ⟩), fun x y z φ φ' => ?_, fun x y φ φ' f hf hf' => ?_,
    fun x y u hu u₀ h₀ huu => ?_⟩
  · have hJ : ∀ p, juxtaposeDisk ⟨U x y φ, hU x y φ⟩ ⟨U y z φ', hU y z φ'⟩ p =
        toDiagram C (juxtaposeDisk ⟨U₀ x y φ, hU₀ x y φ⟩ ⟨U₀ y z φ', hU₀ y z φ'⟩ p) := fun p => by
      simp only [juxtaposeDisk, ContinuousMap.coe_mk]
      split_ifs
      exacts [hUU x y φ _, hUU y z φ' _]
    refine (hread _ (isWhitneyDisk_juxtaposeDisk ⟨U x y φ, hU x y φ⟩ ⟨U y z φ', hU y z φ'⟩)
      (isWhitneyDisk_juxtaposeDisk ⟨U₀ x y φ, hU₀ x y φ⟩ ⟨U₀ y z φ', hU₀ y z φ'⟩) _ hJ
      (isDomain_juxtapose x.2 y.2 z.2 (hF x y φ) (hF y z φ'))
      (isDomain_juxtapose x.2 y.2 z.2 (hF' x y φ) (hF' y z φ'))).trans ?_
    exact hmul (Quot.mk _ ⟨U₀ x y φ, hU₀ x y φ⟩) (Quot.mk _ ⟨U₀ y z φ', hU₀ y z φ'⟩)
  · exact hread φ (hU x y φ') (hU₀ x y φ') f (hUU x y φ') hf
      ((hF' x y φ').congr fun q hq => (hF x y φ').eqOn hf' hq)
  · obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, hu⟩ :
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    exact hread _ hu h₀ f huu hf hf

end Piece

/-- **The pulled back system**: one on the diagram that gives the counted discs the signs of their
images in the capped diagram. -/
theorem exists_system_weighted (hK : IsCompact K) (h : 0 < D.size)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
    (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ D.outerRegions) (hreal : RealisesDomains D K)
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
    (hcap : ∀ J : T.Path, C.pushPath J.1 ∈ 𝒥')
    (o' : CoherentOrientation 𝒥' (TR.lowerTorus (cappedDiagram C h))
      (TR.upperTorus (cappedDiagram C h))) :
    ∃ or : T.Orientations, Signs.HasWeightedSigns C h or o' (fun _ _ _ => 1) := by
  classical
  have : Nonempty (Piece.part C) := Piece.nonempty_part C h
  obtain ⟨or₀⟩ := _root_.Sutured.SurfaceFloerData.nonempty_orientations T
  obtain ⟨Ji, hJi, hi⟩ := T.exists_path_eq_I
  have h𝒬 : T.paths ⊆ Piece.fittingPaths K := Piece.paths_subset_fitting hV
  have hcap' : MapsTo C.pushPath T.paths 𝒥' := fun J hJ => hcap ⟨J, hJ⟩
  obtain ⟨χ, hχ, hmul, hdom⟩ := Piece.exists_character C hK h𝒬
    (fun _ h₀ _ h₁ => SurfaceFloerData.exists_joiningPath h₀ h₁) ⟨Ji, hJi, hi⟩ Subset.rfl hcap' h
    or₀ o'
  obtain ⟨κ, hκmul, hκdom, hκ⟩ := Piece.exists_sign C hreal hmul hdom
  refine ⟨twist or₀ κ (fun x y z φ φ' ψ r r' R S hr hr' hst hst' _ hS hψ => ?_)
    (fun x y φ φ' J r r' n N p v hr hr' hs => ?_), ?_⟩
  · rw [eq_juxtapose_of_isOver_glue x.2 y.2 z.2 hr hr' hst hst' hS hψ]
    exact hκmul φ φ'
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨g, hg⟩ := exists_isDomain φ'
    exact hκdom φ' φ f (hg.congr (eq_domain_of_isSphereSum hr hr' hs hf hg))
      hf
  intro J x y φ hφ u hu φ' hv
  obtain ⟨-, hW, hcls, hol⟩ := id hu
  have hus := C.forall_mem_source hV hout J hW hol (hcls.symm ▸ hφ)
  obtain ⟨u₀, h₀, huu, -, he⟩ := Piece.diskSign_eq_mul C hK h𝒬 Subset.rfl hcap' h or₀ o'
    J.2 hu hus hv (Stab.pushDisk_apply hus) hχ
  have hk : κ φ = χ (Quot.mk _ ⟨u₀, h₀⟩) := hcls ▸ hκ hW h₀ huu
  rw [Signs.diskSign_eq_mul_of_hasSignRatio (o := or₀) (ε := κ φ) (fun _ _ _ _ _ _ => rfl)
    J.1,
    he, ← hk, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one]

end FarFloer.Based

end
