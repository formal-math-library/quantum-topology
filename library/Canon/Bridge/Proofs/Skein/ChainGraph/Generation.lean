/-
Non-separating curves and the curves of Humphries generate skein algebras.
-/
import Canon.Bridge.Proofs.Skein.ChainGraph.Carries
import Canon.Bridge.Proofs.Skein.ChainGraph.Crossing
import Canon.Bridge.Proofs.Skein.ChainGraph.EvenCount
import Canon.Bridge.Proofs.Skein.ChainGraph.OddCrossing
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.GenusTwo.NonSeparating
import Canon.Bridge.Proofs.Skein.SkeinAlgebraSurjection
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.Layers.CurveSpan

/-!
# Generation of skein algebras of closed surfaces

In every positive genus the chord diagrams of the band graph of a chain generate the skein
algebra, and a connected diagram which is odd in some band is a curve crossed oddly by another.
So the non-separating curves generate over every ring and for every parameter, and so do the
curves of a Humphries system when `A² - A⁻²` is invertible.

## Main results

* `Canon.Skein.ChainGraph.adjoin_nonseparating_eq_top`: non-separating curves generate;
* `Skein.adjoin_humphriesSystem_eq_top`: the curves of a Humphries system generate.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.ChainGraph

open BandModel ChordCalculus

/-- **Non-separating curves generate** the skein algebra of a closed surface of positive genus. -/
theorem adjoin_nonseparating_eq_top {T : ClosedOrientedManifold 2} {g : ℕ} (hg : 1 ≤ g)
    (hT : IsSurfaceOfType g 0 T.carrier) (R : Type*) [CommRing R] (a : Rˣ) :
    Algebra.adjoin R {x | ∃ γ : SimpleClosedCurve (𝓡 2) T.carrier, IsPreconnected γ.rangeᶜ ∧
      x = SkeinAlgebra.mk T.orientation R a γ.flatLift} = ⊤ := by
  have := hT.connectedSpace
  have hS : homTwoCard T.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface g)
  obtain ⟨c, -, hc⟩ := T.exists_humphriesCurves hg hT
  have hmem : ∀ i, 1 ≤ i → i ≤ 2 * g → i ∈ Surface.humphriesIndices g := fun i h1 h2 => by
    unfold Surface.humphriesIndices
    split <;> simp <;> omega
  have hchain : IsTransverseChain c (2 * g) :=
    ⟨fun i h1 h2 => ((hc i (hmem i h1 (by omega)) (i + 1) (hmem _ (by omega) h2)).1
        (.inl ⟨h1, rfl⟩)).1,
    fun i h1 h2 => ((hc i (hmem i h1 (by omega)) (i + 1) (hmem _ (by omega) h2)).1
        (.inl ⟨h1, rfl⟩)).2,
    fun i j h1 h2 h3 => (hc i (hmem i h1 (by omega)) j (hmem j (by omega) h3)).2 (by omega)
      (by unfold Surface.humphriesMeets; omega)⟩
  obtain ⟨P, hcore⟩ := hchain.exists_plumbing T.orientation hg
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hG := P.isBandGraph
  set r := P.graph.sidePoint P.firstEdge (1 / 2) true
  let p : ({r}ᶜ : Set T.carrier) :=
    ⟨P.band 0 (0, 0), P.core_ne_sidePoint (Nat.zero_le _) 0⟩
  have hL := hG.one_le_length P.firstEdge
  have hspan := adjoin_diagramSkein_eq_top T.orientation R a (above := true) hE hG
    (e := P.firstEdge) (q := 1 / 2) ⟨by norm_num, by linarith⟩ (c := p)
    (P.carriesLoops_avoiding (g := g) (by omega) hS hchain hcore p)
  obtain ⟨C, hpos, hdisc, hval⟩ := hG.exists_rules (R := R) (A := a) hE
  refine eq_top_iff.2 (hspan ▸ Algebra.adjoin_le ?_)
  rintro _ ⟨l, hl, rfl⟩
  rw [← hval]
  refine C.val_mem_of_odd _ (fun s hs hcl hturn hconn hodd => ?_) (hdisc ▸ hl)
  rw [hdisc] at hs hconn
  rw [hpos] at hcl
  obtain ⟨b, hb⟩ := hodd
  obtain ⟨m, hm, hsm, hx⟩ := P.exists_odd_crossings ⟨g - 1, by omega⟩ hs hturn hb
  obtain ⟨γ, hγ, hskein⟩ :=
    hG.exists_nonseparating_of_odd_crossings R a hs hconn hcl hm hsm hx
  exact Algebra.subset_adjoin ⟨γ, hγ, by rw [hval, hskein]⟩

end Canon.Skein.ChainGraph

namespace Skein

open OtherBridge

/-- Non-separating curves generate, for a model surface. -/
private theorem adjoin_curveClass_nonseparating_eq_top {T : Canon.ClosedOrientedManifold 2}
    {g : ℕ} (hg : 1 ≤ g) (hT : Canon.IsSurfaceOfType g 0 T.carrier) (R : Type*) [CommRing R]
    (A : Rˣ) :
    Algebra.adjoin R {x | ∃ γ : Canon.SimpleClosedCurve (𝓡 2) T.carrier,
      IsPreconnected γ.rangeᶜ ∧
      x = curveClass (Manifold.Orientation.ofOther T.orientation) R A γ.range} = ⊤ := by
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨π, hπ, hπmk⟩ : ∃ π : Canon.SkeinAlgebra T.orientation R A →ₐ[R]
      SkeinAlgebra (Manifold.Orientation.ofOther T.orientation) R A, Surjective π ∧
        ∀ K U, thickeningClass K = Quotient.mk _ U →
          π (Canon.SkeinAlgebra.mk T.orientation R A K) = SkeinModule.mk
            (thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) R A U :=
    exists_algHom_surjective_of_triple (Manifold.Orientation.ofOther T.orientation) R A
      fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
        (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := hπ y
  have hx := (Canon.Skein.ChainGraph.adjoin_nonseparating_eq_top hg hT R A).ge
    (Algebra.mem_top (x := x))
  set B := Algebra.adjoin R {x | ∃ γ : Canon.SimpleClosedCurve (𝓡 2) T.carrier,
    IsPreconnected γ.rangeᶜ ∧
      x = curveClass (Manifold.Orientation.ofOther T.orientation) R A γ.range}
  change x ∈ B.comap π
  refine Algebra.adjoin_le ?_ hx
  rintro _ ⟨γ, hγ, rfl⟩
  exact Algebra.subset_adjoin ⟨γ, hγ, (hπmk γ.flatLift _ (thickeningClass_flatLift γ)).trans
    (curveClass_of_boundaryless _ R A γ.range).symm⟩

/-- The curves of a Humphries system generate, on a model surface. -/
private theorem adjoin_humphriesSystem_model_eq_top {T : Canon.ClosedOrientedManifold 2} {g : ℕ}
    (hg : 1 ≤ g) (hT : Canon.IsSurfaceOfType g 0 T.carrier)
    (hS : Surface.IsOfType T.carrier g 0 0) {R : Type*} [CommRing R] {A : Rˣ}
    (hA : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) {c : ℕ → Set T.carrier}
    (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i)) :
    Algebra.adjoin R ((fun i => curveClass (Manifold.Orientation.ofOther T.orientation) R A (c i))
      '' (Surface.humphriesIndices g : Set ℕ)) = ⊤ := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have := hT.connectedSpace
  let o := Manifold.Orientation.ofOther T.orientation
  let Sg : Surface.ClosedOriented T.carrier g := ⟨o, hS⟩
  choose γ hγ using fun i : Surface.humphriesIndices g => (hsm i i.2).exists_simpleClosedCurve
  have htw : ∀ i, i ∈ Surface.humphriesIndices g → ∃ φ, Surface.IsDehnTwist o ∅ (c i) φ := by
    intro i hi
    obtain ⟨e, he, hcore, hpos⟩ :=
      (γ ⟨i, hi⟩).exists_band T.orientation Canon.Skein.Torus.planeOrientation
    obtain ⟨φ, hφ⟩ := Surface.exists_isDehnTwist_of_band o he hpos (P := ∅) (disjoint_empty _)
    refine ⟨φ, ?_⟩
    rwa [← hγ ⟨i, hi⟩, show (γ ⟨i, hi⟩).range = Set.range (fun x : ℝ => e (x, 0)) from
      congrArg Set.range (funext hcore).symm]
  let τ : ℕ → Surface.Mod o (∅ : Set T.carrier) := fun i =>
    if hi : i ∈ Surface.humphriesIndices g then (htw i hi).choose else 1
  have hτ : ∀ i ∈ Surface.humphriesIndices g, Surface.IsDehnTwist o ∅ (c i) (τ i) := fun i hi => by
    simp only [τ, dif_pos hi]
    exact (htw i hi).choose_spec
  have htop : Subgroup.closure (Set.range fun i : Surface.humphriesIndices g => τ i) = ⊤ := by
    rw [show (Set.range fun i : Surface.humphriesIndices g => τ i) =
      τ '' (Surface.humphriesIndices g : Set ℕ) by ext; simp]
    exact Surface.DehnLickorish.closure_twists_eq_top Sg hg hc hτ
  have h12 : ∀ i, i = 1 ∨ i = 2 → i ∈ Surface.humphriesIndices g := fun i hi => by
    unfold Surface.humphriesIndices
    split <;> simp <;> omega
  rw [eq_top_iff, ← adjoin_curveClass_nonseparating_eq_top hg hT R A]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨δ, hδ, rfl⟩
  have hmem := curveClass_mem_adjoin_of_isPreconnected_diff T.orientation hA (c := γ)
    (T := fun i => τ i) (fun i => hγ i ▸ hτ i i.2) (fun i j hij => ?_) htop
    (j := ⟨1, h12 1 (.inl rfl)⟩) (k := ⟨2, h12 2 (.inr rfl)⟩) ?_
    (δ := δ) (by rwa [← compl_eq_univ_sdiff])
  · rw [show (Set.range fun i : Surface.humphriesIndices g => curveClass o R A (γ i).range) =
      (fun i => curveClass o R A (c i)) '' (Surface.humphriesIndices g : Set ℕ) by
        ext; simp [hγ]] at hmem
    exact hmem
  · rw [hγ, hγ]
    by_cases h : Surface.humphriesMeets i j
    · exact .inr (hc.crossOnce i i.2 j j.2 h)
    · exact .inl (hc.disjoint i i.2 j j.2 (fun e => hij (Subtype.ext e)) h)
  · rw [hγ, hγ]
    exact hc.crossOnce 1 (h12 1 (.inl rfl)) 2 (h12 2 (.inr rfl)) (.inl ⟨le_rfl, rfl⟩)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **The curves of Humphries generate.**  On a closed oriented surface of positive genus, with
`A² - A⁻²` invertible, the classes of the smooth curves of a Humphries system generate the skein
algebra. -/
theorem adjoin_humphriesSystem_eq_top {g : ℕ} (hg : 1 ≤ g) (Sg : Surface.ClosedOriented S g)
    {R : Type*} [CommRing R] {A : Rˣ}
    (hA : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) {c : ℕ → Set S}
    (hc : Surface.IsHumphriesSystem g c)
    (hsm : ∀ i ∈ Surface.humphriesIndices g, Surface.IsSmoothLoop (𝓡 2) (c i)) :
    Algebra.adjoin R ((fun i => curveClass Sg.orientation R A (c i))
      '' (Surface.humphriesIndices g : Set ℕ)) = ⊤ := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have h := adjoin_humphriesSystem_model_eq_top hg hT (Sg.isOfType.of_homeomorph Φ.toHomeomorph)
    hA (hc.image Φ.toHomeomorph) (fun i hi => (hsm i hi).image_diffeomorph Φ)
  let Ψ := SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ
  have himage : (fun i => Ψ.toAlgHom (curveClass Sg.orientation R A (c i))) ''
      (Surface.humphriesIndices g : Set ℕ) =
      (fun i => curveClass (Manifold.Orientation.ofOther T.orientation) R A (Φ '' c i)) ''
        (Surface.humphriesIndices g : Set ℕ) := by
    refine image_congr fun i hi => ?_
    obtain ⟨δ, hδ⟩ := (hsm i hi).exists_simpleClosedCurve
    obtain ⟨L, hL⟩ := exists_framedLink_curve δ
    rw [← hδ]
    exact SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL
  refine eq_top_iff.2 fun x _ => ?_
  have hx : Ψ.toAlgHom x ∈ Subalgebra.map Ψ.toAlgHom
      (Algebra.adjoin R ((fun i => curveClass Sg.orientation R A (c i))
        '' (Surface.humphriesIndices g : Set ℕ))) := by
    rw [AlgHom.map_adjoin, ← image_comp]
    erw [himage, h]
    exact Algebra.mem_top
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← Ψ.injective hyx]

end Skein
