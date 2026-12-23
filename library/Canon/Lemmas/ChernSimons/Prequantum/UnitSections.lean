/-
Smooth unit sections of the Chern–Simons lines along smooth families of connections.
-/
import Canon.Lemmas.ChernSimons.PrequantumConnection

/-!
# Smooth frames of the Chern–Simons lines

For a compact group the two-form of Atiyah and Bott exists, the cylinder transports have it as
curvature, and so every smooth family of connections has a smooth section of unit norm: the lines
form a smooth Hermitian line bundle on the space of connections, whatever the universal data.

## Main results

* `ChernSimons.exists_smooth_unitSection`
* `ChernSimons.isSmoothHermitianLineBundle_lines`
* `ChernSimons.isSmoothSection_of_isTransport`: transports carry smooth sections to smooth ones.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (P : SurfaceBundle I G)

/-- **Smooth frames.** Along every smooth family of connections there is a smooth section of the
lines of unit norm. -/
theorem exists_smooth_unitSection {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ σ, (∀ v, IsUnitVector D (σ v)) ∧ IsSmoothSection D P γ σ := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨d, hd, hdsmooth⟩ := SurfaceBundle.exists_hasVariation hγ
  obtain ⟨σ, -, hσ, hσs, -⟩ := exists_radialSection w hw.apply_self
    (fun c hc => And.intro (connection_clauses D P c hc).1
      (And.intro (connection_clauses D P c hc).2.1 (connection_clauses D P c hc).2.2.1))
    (fun _ hΓ => exists_square_transport (D := D) hw hΓ) γ hγ (fun v u => d v u) hd
    (fun x y => hw.contDiff (hdsmooth x) (hdsmooth y))
    (fun v x y z => hw.cyclic_fderiv_eq_zero hγ hd v x y z)
  exact ⟨σ, hσ, hσs⟩

/-- **The lines form a smooth Hermitian line bundle on the connections.** -/
theorem isSmoothHermitianLineBundle_lines :
    P.IsSmoothHermitianLineBundle (fun A => D.line (P.field A).surface.orientation
        (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation
          (P.field A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) :=
  isSmoothHermitianLineBundle_lineOf D P fun _ _ _ _ _ hγ => exists_smooth_unitSection D P hγ

variable {D P}

/-- Transports along a smooth family of paths take smooth sections to smooth sections. -/
theorem isSmoothSection_of_isTransport {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Γ : V × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ)
    {σ : ∀ v, D.line (P.field (Γ (v, 0))).surface.orientation (P.field (Γ (v, 0))).connection}
    {τ : ∀ v, D.line (P.field (Γ (v, 1))).surface.orientation (P.field (Γ (v, 1))).connection}
    (hτ : ∀ v T, IsTransport D P (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v)
    (hσ : IsSmoothSection D P (fun v => Γ (v, 0)) σ) :
    IsSmoothSection D P (fun v => Γ (v, 1)) τ := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  exact isSmoothSection_of_transport w hw.apply_self
    (fun _ _ _ _ _ _ ha hb => hw.contDiff ha hb)
    (fun _ _ _ _ _ _ hγ hd v x y z => hw.cyclic_fderiv_eq_zero hγ hd v x y z)
    (fun _ hΓ => exists_square_transport (D := D) hw hΓ) Γ hΓ σ τ hτ hσ

end ChernSimons

end
