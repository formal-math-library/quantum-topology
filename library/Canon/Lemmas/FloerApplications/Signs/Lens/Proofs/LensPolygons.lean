/-
Two bigons with the same corners have opposite signs for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.BigonDiscs
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.BandBoxes
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.PolygonBoxes
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.PolygonCounts

/-!
# Signs of two bigons with the same corners

Two bigons from one generator to another lie on the two sides of an arc of a circle between the
corners.  At the complex structure each has one disc, and coordinate systems of orientations give
the two discs opposite signs.  So it is for the two lenses of a band.

## Main results

* `FarFloer.Signs.hasDiskSign_polygonSign`: the sign of a polygon.
* `FarFloer.Signs.exists_hasDiskSign_polygonSign`: the sign of one bigon.
* `FarFloer.Signs.polygonSign_bigons`: the signs of the two.
* `FarFloer.Signs.polygonSign_lenses`: the signs for the lenses of a band.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Isotopy FloerAnalysis.Orientation
open FloerAnalysis.Degeneration (Cls)
open FloerTheory.TwistedInfinity (TamedSystem)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {x y : D.Generator} {i : Fin D.d}

/-- **The sign of a polygon is that of its disc.** -/
theorem hasDiskSign_polygonSign (A : AnalyticData D) (o : TamedSystem D) {f : D.Surface → ℤ}
    {φ ψ : Cls D.lower D.upper x y} (hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hf : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
    (hψ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexPath D.d (SymmetricProductSpace D.Surface D.d)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) :
    o.HasDiskSign (x := x) (y := y) (complexPath D.d (SymmetricProductSpace D.Surface D.d)) ψ
      {v | IsTranslate u v} (Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y f) := by
  obtain ⟨h1, h2⟩ := Sutured.polygonSign_eq (toBasedData A) (restrictPaths o ht) hφ hμ hf hψ hu
  have h3 := h1.trans (diskSign_eq_of_sign_eq (o := o) (o' := restrictPaths o ht) (x := x)
    (y := y) (φ := ψ) (ht A.isPath_complexStructurePath) A.isPath_complexStructurePath
    (fun _ _ _ _ => rfl) {v | IsTranslate u v})
  have h4 := h2.ne_zero
  rw [h3] at h4 ⊢
  unfold CoherentOrientation.diskSign at h4 ⊢
  split_ifs at h4 ⊢ with h5 h6
  exacts [h5, h6, absurd rfl h4]

/-- **The sign of a bigon is that of a disc** that moves one point in the closed bigon. -/
theorem exists_hasDiskSign_polygonSign (A : AnalyticData D) (o : TamedSystem D)
    {Q : Fin D.d → D.Surface} (hQ : SymmetricProductSpace.mk Q = x.1) {L : Set D.Surface}
    (hLc : IsClosed L) (hQL : ∀ k, k ≠ i → Q k ∉ L) {f : D.Surface → ℤ}
    {φ : Cls D.lower D.upper x y} (hφ : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hf : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
    (hL : ∀ r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f r ≠ 0 → r ∈ L)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) :
    ∃ (ψ : Cls D.lower D.upper x y)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      o.HasDiskSign (x := x) (y := y) (complexPath D.d (SymmetricProductSpace D.Surface D.d)) ψ
        {v | IsTranslate u v} (Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y f) ∧
      ∀ z, u z ∈ boxSet (update (fun k => {Q k}) i L) := by
  obtain ⟨ψ, u, hψ, hu, hC⟩ := exists_polygonDisc_boxSet (P := toBasedDiagram D) (x := x) (y := y)
    hf hQ hLc hL hQL
  exact ⟨ψ, u, hasDiskSign_polygonSign A o hφ hμ hf hψ hu ht, hC⟩

variable {f : Bool → D.Surface → ℤ} {φ : Bool → Cls D.lower D.upper x y}

/-- **Two bigons with the same corners have opposite signs**, if the closed bigons are in charts,
hold at most one point of the first generator and have at most two common points on the upper
circles. -/
theorem polygonSign_bigons (A : AnalyticData D) {o : TamedSystem D} (ho : IsCoordinateSystem o)
    (hxy : x ≠ y) {Q : Fin D.d → D.Surface} (hQ : SymmetricProductSpace.mk Q = x.1)
    {L : Bool → Set D.Surface} (hLc : ∀ s, IsClosed (L s))
    (hLχ : ∀ s, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface, L s ⊆ χ.source)
    (hQL : ∀ s k, k ≠ i → Q k ∉ L s) {p q : D.Surface}
    (hpq : ∀ r ∈ curveUnion (range ∘ D.upper), r ∈ L true → r ∈ L false → r = p ∨ r = q)
    (hφ : ∀ s, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ s) (f s))
    (hμ : ∀ s, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ s) 1)
    (hf : ∀ s, IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 (f s) ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 (f s))
    (hL : ∀ s, ∀ r ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f s r ≠ 0 → r ∈ L s)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) :
    Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y (f false) =
      -Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y (f true) := by
  choose ψ u hsign hC using fun s => exists_hasDiskSign_polygonSign A o hQ (hLc s) (hQL s)
    (hφ s) (hμ s) (hf s) (hL s) ht
  exact eq_neg_of_bigonDiscs ho hxy hQ hLc hLχ hQL hpq hsign hC

variable {ι : Type*} {G : ι → ℝ × ℝ → D.Surface} {j : ι}

/-- **The two lenses of a band have opposite signs.** -/
theorem polygonSign_lenses (A : AnalyticData D) {o : TamedSystem D} (ho : IsCoordinateSystem o)
    (hl : IsLensFamily (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) G)
    (hlow : range (D.lower i) = range fun u => G j (u, 0))
    (hup : range (D.upper i) = range fun u => G j (u, lensHeight u)) (hxy : x ≠ y)
    (hφ : ∀ s, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ s) (f s))
    (hμ : ∀ s, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ s) 1)
    (hf : ∀ s, IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 (f s) ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 (f s))
    (hL : ∀ s, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f s q ≠ 0 →
      q ∈ bandLenses (G j) s) (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) :
    Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y (f false) =
      -Sutured.polygonSign (toBasedData A) (restrictPaths o ht) x y (f true) := by
  have : PreconnectedSpace D.Surface := D.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus x.2.2
  refine polygonSign_bigons A ho hxy hτ (fun _ => isClosed_closure)
    (fun s => (hl.isBand j).exists_chart_closure_lenses s) (i := i) (fun s k hk hm => hk
      (eq_of_mem_closure hl D.isCurveFamily_lower D.isCurveFamily_upper hlow hup hm
        (Or.inr ⟨τ k, rfl⟩))) (p := G j (cornerAngle true, 0)) (q := G j (cornerAngle false, 0))
    (fun r hr h h' => ?_) hφ hμ hf (fun s q hq h => subset_closure (hL s q hq h)) ht
  obtain ⟨t, rfl⟩ := exists_corner_of_mem_closure hl h (Or.inr h') hr
  cases t
  exacts [Or.inr rfl, Or.inl rfl]

end FarFloer.Signs

end
