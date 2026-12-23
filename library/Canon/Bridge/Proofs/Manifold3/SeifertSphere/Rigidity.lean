/-
Finitely many representations in SU(2) and three exceptional fibres.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.Presentation
import Canon.Lemmas.Gauge.SeifertRigid.Classes

/-!
# Three exceptional fibres

A closed oriented 3-manifold with a Seifert fibration over the sphere, whose representations in
`SU(2)` fall into finitely many conjugacy classes and include one with an image which is not
abelian, has exactly three exceptional fibres, and its group has no homomorphism onto the
integers.

## Main results

* `Manifold3.SeifertFibration.encard_compl_regularPart_eq_three`: both statements.
-/

open Set Topology FundamentalGroup Matrix
open scoped Manifold OnePoint

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- **Three exceptional fibres.**  Over the sphere finitely many classes of representations in
`SU(2)`, one of them not abelian, force exactly three exceptional fibres; then the integers are
not a quotient of the fundamental group. -/
theorem SeifertFibration.encard_compl_regularPart_eq_three (S : SeifertFibration M)
    (o : Manifold.Orientation (𝓡 3) M) (hB : Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ)) {x : M}
    (hfin : ∃ T : Finset (FundamentalGroup M x →* specialUnitaryGroup (Fin 2) ℂ),
      ∀ φ : FundamentalGroup M x →* _, ∃ ψ ∈ T, ∃ g, ∀ a, φ a = g * ψ a * g⁻¹)
    (hirr : ∃ φ : FundamentalGroup M x →* specialUnitaryGroup (Fin 2) ℂ,
      ∃ a c, ¬ Commute (φ a) (φ c)) :
    S.regularPartᶜ.encard = 3 ∧
      ∀ f : FundamentalGroup M x →* Multiplicative ℤ, f = 1 := by
  classical
  have hfin' := hfin
  obtain ⟨x₀, h, xs, L, b, hlen, hL, hgen, hrel, hprod, hlift⟩ :=
    S.exists_presentation_of_sphere o hB
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x₀)
  obtain ⟨T, hT⟩ := hfin
  obtain ⟨φ₀, a₀, c₀, hne⟩ := hirr
  obtain ⟨h3, -⟩ := Gauge.length_eq_three_of_finite_representations hL hgen hrel hprod
    (fun H Xs h1 h2 => hlift H Xs h1 h2)
    ⟨T.image fun ψ => ψ.comp e.symm.toMonoidHom, fun φ => by
      obtain ⟨ψ, hψ, g, hg⟩ := hT (φ.comp e.toMonoidHom)
      refine ⟨_, Finset.mem_image_of_mem _ hψ, g, fun a => ?_⟩
      simpa using hg (e.symm a)⟩
    ⟨φ₀.comp e.symm.toMonoidHom, e a₀, e c₀, by simpa using hne⟩
  exact ⟨by rw [← hlen, h3]; rfl, fun f => by_contra fun hf =>
    Gauge.not_finite_representations_of_hom_int hf hfin'⟩

end Manifold3
