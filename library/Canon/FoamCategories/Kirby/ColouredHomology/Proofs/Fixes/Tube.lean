/-
Two lasagna algebras of `gl₂` Khovanov–Rozansky homology on the parallels of a tube.
-/
import Canon.Bridge.Proofs.Lasagna.Flips.Tube
import Canon.FoamCategories.Kirby.ColouredHomology

/-!
# Two fixes of functoriality agree up to signs

Khovanov homology gives the maps of `gl₂` Khovanov–Rozansky homology up to a sign, so two lasagna
algebras of it have isomorphic spaces on the vertical mirrors of drawn links, and the shells of
cobordisms commute with the isomorphisms up to one sign each.  The end of an isotopy carries a tube
to a model tube, where the links made of its parallels are such mirrors.  So the same holds for
these links and for the collared diagrams in the cone over the tube.

## Main results

* `FoamCat.KirbyColour.exists_mirrorComparison`: vertical mirrors of drawn links.
* `FoamCat.KirbyColour.exists_tubeComparison`: links made of the parallels of a tube.
-/

open BarNatan CategoryTheory Lasagna
open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter

noncomputable section

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] {A A' : Theory.{0} k 2}

/-- **Two algebras on the mirrors of drawn links**: their spaces are isomorphic, and the shells of
cobordisms commute with the isomorphisms up to one sign each. -/
theorem exists_mirrorComparison (hA : A.IsKhRTwo) (hA' : A'.IsKhRTwo) (so : StateOrders) :
    ∃ θ : ∀ (X : DrawnRecord) (K : SphereLink), IsVerticalMirror K X.link → ∀ p,
        A.space K p ≃ₗ[k] A'.space K p,
      ∀ (X Y : DrawnRecord) (K M : SphereLink) (hK : IsVerticalMirror K X.link)
        (hM : IsVerticalMirror M Y.link) (S : Knot.LinkCobordism X.link Y.link)
        (E : Diagram (fun _ : Unit => K) M), E.IsShellOf S →
          ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ p (x : A.space K p),
            A'.evaluate E (fun _ => p) (fun _ => θ X K hK p x) =
              s • θ Y M hM _ (A.evaluate E (fun _ => p) fun _ => x) := by
  obtain ⟨e, he⟩ := hA.2.1 so
  obtain ⟨e', he'⟩ := hA'.2.1 so
  refine ⟨fun X K hK p => (e X.diagram X.frame X.shows' K hK p).trans
    (e' X.diagram X.frame X.shows' K hK p).symm, fun X Y K M hK hM S E hE => ?_⟩
  obtain ⟨m, J, hm, hJ⟩ := BarNatan.exists_movie_represents X.frame Y.frame
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows')
    ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 Y.shows') S
  obtain ⟨s, hs, h⟩ := he _ _ _ _ X.shows' Y.shows' K M hK hM S S m J E hJ hm (.refl _) hE
  obtain ⟨s', hs', h'⟩ := he' _ _ _ _ X.shows' Y.shows' K M hK hM S S m J E hJ hm (.refl _) hE
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨s' * s, by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp,
    fun p x => (e' Y.diagram Y.frame Y.shows' M hM _).injective (Subtype.ext
      (DirectSum.of_injective (β := fun h => khTotalOver k so Y.diagram h) _ ?_))⟩
  have h₁ := h' p ((e' X.diagram X.frame X.shows' K hK p).symm
    (e X.diagram X.frame X.shows' K hK p x))
  rw [LinearEquiv.apply_symm_apply] at h₁
  have h₂ := congrArg (fun v => (s' * s) • v) (h p x)
  simp only [smul_smul, mul_assoc, hss, mul_one] at h₂
  refine h₁.trans (h₂.symm.trans ?_)
  rw [LinearEquiv.map_smul, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact (DirectSum.of_smul _ _ _ _).symm

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **Two algebras on the parallels of a tube**: on the links made of parallels at real places their
spaces are isomorphic, and the collared diagrams in the cone over the tube commute with the
isomorphisms up to one sign each. -/
theorem exists_tubeComparison (hA : A.IsKhRTwo) (hA' : A'.IsKhRTwo) (so : StateOrders)
    (T : Knot.Tube L) :
    ∃ θ : ∀ K, IsFlippedPair T K K → ∀ p, A.space K p ≃ₗ[k] A'.space K p,
      ∀ K M (hK : IsFlippedPair T K K) (hM : IsFlippedPair T M M)
        (E : Diagram (fun _ : Unit => K) M), E.IsTubularShell T →
          ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ {p q : ℤ × ℤ} (x : A.space K p) (y : A.space M q),
            IsShellImage E x y → IsShellImage (A := A') E (θ K hK p x) (s • θ M hM q y) := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε₀, hε₀, hrec⟩ := W.exists_record_placed hgen hW
  obtain ⟨ε, ⟨L', T', Ξ, hi, hmod, hT⟩, hε⟩ := (hev.and (Ioo_mem_nhdsGT hε₀)).exists
  choose img himg using fun K : SphereLink => OrientedFramedLink.exists_isMappedTo K Ξ
  have hΞ := preserves_of_isotopicRefl hi
  have hdata : ∀ K, IsFlippedPair T K K → ∃ X : DrawnRecord, IsVerticalMirror (img K) X.link := by
    rintro K ⟨σ, _, cmp, place, dir, -, him, hin, hK, -⟩
    obtain ⟨X, -, -, hX⟩ := hrec ε hε T' hmod (img K) cmp place dir
      (hK.of_isMappedTo hT (himg K) hin) him
    exact ⟨X, hX⟩
  choose X hX using hdata
  obtain ⟨θ₀, hθ₀⟩ := exists_mirrorComparison hA hA' so
  refine ⟨fun K h p => (A.transport Ξ hΞ K (img K) (himg K) p).trans
    ((θ₀ (X K h) (img K) (hX K h) p).trans (A'.transport Ξ hΞ K (img K) (himg K) p).symm),
    fun K M hK hM E hE => ?_⟩
  obtain ⟨S, E₁, hS, -, hsq⟩ :=
    hE.exists_shell hmod hi hT (himg K) (himg M) (hX K hK) (hX M hM)
  obtain ⟨s, hs, hθ⟩ := hθ₀ _ _ _ _ (hX K hK) (hX M hM) S E₁ hS
  have carried (B : Theory.{0} k 2) {p q : ℤ × ℤ} (x : B.space K p) (y : B.space M q) :
      IsShellImage E₁ (B.transport Ξ hΞ K (img K) (himg K) p x)
        (B.transport Ξ hΞ M (img M) (himg M) q y) ↔ IsShellImage E x y := by
    have h := LinearMap.congr_fun (hsq B) (DirectSum.of (fun r => B.space K r) p x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Theory.transportSum_of] at h
    unfold IsShellImage
    rw [← B.totalMap_of, ← B.totalMap_of, h, ← Theory.transportSum_of,
      EmbeddingLike.apply_eq_iff_eq]
  refine ⟨s, hs, fun {p q} x y hxy => (carried A' _ _).1 ?_⟩
  have h := congrArg (DirectSum.lmap fun r => (θ₀ (X M hM) (img M) (hX M hM) r).toLinearMap)
    ((carried A x y).2 hxy)
  simp only [← DirectSum.lof_eq_of k, DirectSum.lmap_lof, LinearEquiv.coe_coe] at h
  unfold IsShellImage
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul, hθ,
    ← DirectSum.lof_eq_of k, h]

end FoamCat.KirbyColour

end
