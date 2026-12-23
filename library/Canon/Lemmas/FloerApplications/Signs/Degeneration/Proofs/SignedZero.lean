/-
The degeneration count of a diagram with one basepoint vanishes.
-/
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.BlockedClass
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.Supplier
import Canon.Lemmas.FloerApplications.Signs.Degeneration.SignedPairs
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# The degeneration count vanishes

A regular path of a diagram with one basepoint is a realisation of the two cut systems that its
circles give, and so is every system of orientations of its tamed paths.  When the absolute value
of the count is the same at all realisations of a pair, cancels along small product triangles and
is zero on graphs, it vanishes.

## Main results

* `FarFloer.Signs.Degeneration.signedFull_eq_zero_of_laws`
-/

open Set Function Canon HeegaardFloer
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.MinusParity
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FarFloer.Signs.Degeneration

open FloerAnalysis.Degeneration (Gen FullPairs)

/-- The systems of orientations of the tamed paths of two families. -/
abbrev TamedSystem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Circle → S) :=
  CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J}
    (torus (range ∘ a)) (torus (range ∘ b))

/-- A diagram with data has a system of orientations on its tamed paths. -/
theorem nonempty_tamedSystem {D : PointedDiagram} :
    Nonempty (TamedSystem D.lower D.upper) := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  exact nonempty_coherentOrientation hF fun J hJ => hJ

/-- The families of a regular path of a diagram have such systems. -/
theorem nonempty_tamedSystem_of_isDiagramPath {n : ℕ} {C : Target}
    {a b : Fin n → Circle → C.Surface} {J : C.Path n} (h : IsDiagramPath C a b J) :
    Nonempty (TamedSystem a b) := by
  cases h with
  | intro D => exact nonempty_tamedSystem

/-- Renumbering the second family keeps the counts, the systems being those of the same tori. -/
theorem exists_signedFull_comp_perm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (σ : Equiv.Perm (Fin d)) (x : Gen α β) (x' : Gen α (β ∘ σ)) (hx : x'.1 = x.1)
    (o : TamedSystem α β) :
    ∃ o' : TamedSystem α (β ∘ σ), signedFull α (β ∘ σ) o' J x' = signedFull α β o J x := by
  let count : ∀ (T : Set (SymmetricProductSpace S d)) (O : Set S)
      (_ : SymmetricProductSpace S d → SymmetricProductSpace S d →
        C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → Prop)
      (z : SymmetricProductSpace S d) (_ : z ∈ torus (range ∘ α) ∩ T)
      (_ : CoherentOrientation {K | IsTamedPath (torus (range ∘ α)) T K} (torus (range ∘ α)) T),
      ℤ :=
    fun T O M z hz o => ∑ᶠ t : Σ χ : {χ : WhitneyClass (torus (range ∘ α)) T z z //
        ∀ p ∈ O, ∃ u h, Quot.mk _ ⟨u, h⟩ = χ ∧ HasMultiplicity SymmetricProductSpace.mk p u 1},
      Σ (y : ↥(torus (range ∘ α) ∩ T))
        (φ : {φ : WhitneyClass (torus (range ∘ α)) T (⟨z, hz⟩ : ↥(torus (range ∘ α) ∩ T)).1 y.1 //
          ∃ u h, Quot.mk _ ⟨u, h⟩ = φ ∧ M z y.1 u})
        (ψ : {ψ : WhitneyClass (torus (range ∘ α)) T y.1 z //
          (∃ u h, Quot.mk _ ⟨u, h⟩ = ψ ∧ M y.1 z u) ∧ juxtapose φ.1 ψ = χ.1}),
        ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) T z y.1 φ.1) ×
          ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ α)) T y.1 z ψ.1),
      o.diskSign (x := ⟨z, hz⟩) (y := t.2.1) J t.2.2.1.1 t.2.2.2.2.1.1 *
        o.diskSign (x := t.2.1) (y := ⟨z, hz⟩) J t.2.2.2.1.1 t.2.2.2.2.2.1
  change ∃ o' : CoherentOrientation
      {K | IsTamedPath (torus (range ∘ α)) (torus ((range ∘ β) ∘ σ)) K}
      (torus (range ∘ α)) (torus ((range ∘ β) ∘ σ)),
    count (torus ((range ∘ β) ∘ σ)) (offCurves (range ∘ α) ((range ∘ β) ∘ σ))
      (fun z z' u => HasMaslovIndex SymmetricProductSpace.mk (range ∘ α) ((range ∘ β) ∘ σ) z z' u 1)
      x'.1 x'.2 o' =
    count (torus (range ∘ β)) (offCurves (range ∘ α) (range ∘ β))
      (fun z z' u => HasMaslovIndex SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z z' u 1)
      x.1 x.2 o
  have key : ∀ {T T' O O' M M' z z'} (hz : z ∈ torus (range ∘ α) ∩ T)
      (hz' : z' ∈ torus (range ∘ α) ∩ T'), T = T' → O = O' → M = M' → z = z' →
      ∀ o, ∃ o', count T O M z hz o' = count T' O' M' z' hz' o := by
    rintro T _ O _ M _ z _ hz hz' rfl rfl rfl rfl o
    exact ⟨o, rfl⟩
  clear_value count
  refine key _ _ (torus_comp_perm (range ∘ β) σ) (offCurves_comp_perm (range ∘ α) (range ∘ β) σ)
    (funext fun z => funext fun z' => funext fun u => ?_) hx o
  exact propext (hasMaslovIndex_comp_perm_iff σ)

/-- **The degeneration count of a diagram with one basepoint vanishes**, from the independence
of its absolute value of the realisation, its cancellation along small product triangles and its
value on graphs. -/
theorem signedFull_eq_zero_of_laws [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hwd : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] {n : ℕ} (o : Canon.ManifoldOrientation (𝓡 2) F)
      (α β : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F)
      (R R' : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z)
      (s : TamedSystem R.a R.b) (s' : TamedSystem R'.a R'.b),
      (signedFull R.a R.b s R.J R.x).natAbs = (signedFull R'.a R'.b s' R'.J R'.x).natAbs)
    (htri : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}, 0 < n →
      ∀ (o : Canon.ManifoldOrientation (𝓡 2) F) (C : Target)
        (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface), IsPositive o e →
        _root_.Surface.IsOfType C.Surface n 0 0 →
      ∀ (α β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F),
        IsTransversePair α β Z → IsTransversePair β γ Z → IsTransversePair α γ Z →
        (∀ i j k, (α i).range ∩ (β j).range ∩ (γ k).range ⊆ range Z) → HasOneTurn o α β γ Z →
        ∃ (R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z)
          (R₁ : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z)
          (R₂ : Realisation (fun C a b J => IsDiagramPath C a b J) o α γ Z)
          (s : TamedSystem R.a R.b) (s₁ : TamedSystem R₁.a R₁.b) (s₂ : TamedSystem R₂.a R₂.b)
          (u v : ℤ), IsUnit u ∧ IsUnit v ∧
          signedFull R₂.a R₂.b s₂ R₂.J R₂.x =
            u * signedFull R.a R.b s R.J R.x + v * signedFull R₁.a R₁.b s₁ R₁.J R₁.x)
    (hgraph : ∀ {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] {n : ℕ} (o : Canon.ManifoldOrientation (𝓡 2) F)
      (β γ : Fin n → SimpleClosedCurve (𝓡 2) F) (Z : Fin n → F), IsGraphOver β γ Z →
      ∀ (R : Realisation (fun C a b J => IsDiagramPath C a b J) o β γ Z)
        (s : TamedSystem R.a R.b), signedFull R.a R.b s R.J R.x = 0)
    (D : PointedDiagram) (hk : D.k = 1) (A : AnalyticData D) {J : D.target.Path D.d}
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J) (s : TamedSystem D.lower D.upper)
    (x : D.Generator) : signedFull D.lower D.upper s J x = 0 := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨F, _, _, _, o, e, σ, α, β, Z, _, _, _, he, hpair, hα, hβ, hx⟩ :=
    exists_systems D ⟨0, by omega⟩ x
  have hx' : x.1 ∈ torus (range ∘ D.lower) ∩ torus (range ∘ (D.upper ∘ σ)) := by
    rw [← comp_assoc, torus_comp_perm]
    exact x.2
  let R₀ : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z :=
    { target := D.target
      e := e
      positive := he
      a := D.lower
      b := D.upper ∘ σ
      isImage_left := ⟨D.isCurveFamily_lower, hα⟩
      isImage_right := ⟨(D.renumberUpper σ).isCurveFamily_upper, hβ⟩
      crosses := (D.renumberUpper σ).crosses
      J := J
      good := .intro (D.renumberUpper σ) hk (A.renumberUpper σ) J hJ (hreg.renumberUpper σ)
      x := ⟨x.1, hx'⟩
      x_eq := hx }
  have hgenus : D.genus = D.d := by have := D.d_add_one; omega
  -- the absolute count at a chosen system
  let V : ∀ (C : Target) (a b : Fin D.d → Circle → C.Surface), C.Path D.d → Gen a b → ℕ :=
    fun C a b J x =>
      if h : Nonempty (TamedSystem a b) then (signedFull a b h.some J x).natAbs else 0
  have hsys : ∀ {α β : Fin D.d → SimpleClosedCurve (𝓡 2) F} {Z : Fin D.d → F}
      (R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z),
      Nonempty (TamedSystem R.a R.b) := fun R => nonempty_tamedSystem_of_isDiagramPath R.good
  have hV : ∀ {α β : Fin D.d → SimpleClosedCurve (𝓡 2) F} {Z : Fin D.d → F}
      (R : Realisation (fun C a b J => IsDiagramPath C a b J) o α β Z) (t : TamedSystem R.a R.b),
      V R.target R.a R.b R.J R.x = (signedFull R.a R.b t R.J R.x).natAbs := fun R t => by
    simp only [V, dif_pos (hsys R)]
    exact hwd o _ _ _ R R _ t
  obtain ⟨s', hs'⟩ := exists_signedFull_comp_perm (J := J) σ x ⟨x.1, hx'⟩ rfl s
  have h : V R₀.target R₀.a R₀.b R₀.J R₀.x = 0 := by
    refine value_eq_zero_of_realisations V (fun α β Z R R' => ?_)
      (fun α β γ Z hab hbc hac hpts hturn => ?_) (fun β γ Z _ hg R => ?_) hpair R₀
    · obtain ⟨t⟩ := hsys R
      obtain ⟨t'⟩ := hsys R'
      rw [hV R t, hV R' t']
      exact hwd o α β Z R R' t t'
    · obtain ⟨R, R₁, R₂, t, t₁, t₂, u, v, hu, hv, hsum⟩ :=
        htri D.d_pos o D.target e he (hgenus ▸ D.isOfType) α β γ Z hab hbc hac hpts hturn
      have habs : ∀ z : ℤ, ∃ w : ℤ, IsUnit w ∧ z = w * z.natAbs := fun z => by
        rcases Int.natAbs_eq z with h | h
        · exact ⟨1, isUnit_one, by rw [one_mul]; exact h⟩
        · exact ⟨-1, isUnit_one.neg, by rw [neg_one_mul]; exact h⟩
      obtain ⟨w₂, hw₂, h₂⟩ := habs (signedFull R₂.a R₂.b t₂ R₂.J R₂.x)
      obtain ⟨w, hw, h₀⟩ := habs (signedFull R.a R.b t R.J R.x)
      obtain ⟨w₁, hw₁, h₁⟩ := habs (signedFull R₁.a R₁.b t₁ R₁.J R₁.x)
      refine ⟨R, R₁, R₂, w₂ * u * w, w₂ * v * w₁, (hw₂.mul hu).mul hw, (hw₂.mul hv).mul hw₁, ?_⟩
      rw [hV R t, hV R₁ t₁, hV R₂ t₂]
      have hsq : w₂ * w₂ = 1 := by rcases Int.isUnit_iff.1 hw₂ with rfl | rfl <;> rfl
      rw [h₂, h₀, h₁] at hsum
      linear_combination w₂ * hsum -
        ((signedFull R₂.a R₂.b t₂ R₂.J R₂.x).natAbs : ℤ) * hsq
    · obtain ⟨t⟩ := hsys R
      rw [hV R t, hgraph o β γ Z hg R t, Int.natAbs_zero]
  rw [hV R₀ s', Int.natAbs_eq_zero] at h
  exact hs'.symm.trans h

end FarFloer.Signs.Degeneration

end
