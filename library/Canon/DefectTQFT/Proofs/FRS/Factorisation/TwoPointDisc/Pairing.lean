/-
The two-point function of boundary fields on the disc exists and is perfect.
-/
import Canon.DefectTQFT.FRS.TwoPoint
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcCarried
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.ArcColour
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Carried
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Column
import Canon.DefectTQFT.Proofs.FRS.Factorisation.TwoPointDisc.Existence
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Rules
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.TwoPointValue

/-!
# The two-point function on the disc

The correlator of a two-point disc is the vector of the network of the disc, which is the vector
of the straight arc with the value of the loop through the two fields on its coupon.  The value
is a multiple of the isomorphism of the two colours, by a perfect pairing.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.correlator_eq_discPairing_smul`: the multiple.
* `DefectTQFT.FRS.isBoundaryPairing_discPairing`: it is the two-point function on the disc.
* `DefectTQFT.FRS.exists_boundaryPairing`: the pairing exists and is perfect.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DGGPR Set
open DefectTQFT.FrobeniusNetwork
open scoped Manifold ContDiff Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) (hθ : TensorCat.IsModular k θ)
  (hd : d ^ 2 = TensorCat.premodularDim k θ) {A : C} [FrobeniusObj A]
  (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x) {M N : Mod C A}
  {U U' : C} [Simple U] (e : U ≅ (U'ᘁ : C))

namespace TwoPointDisc

variable {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

omit [IsAlgClosed k] [Simple U] in
/-- A ball with an arc gives a filling which carries the network of the disc. -/
theorem exists_isFRSCobordism (T : TwoPointDisc A M N U U' ψ ψ') {D : Double T.sheet}
    {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)} (hco : IsDiscDoubleCoord T D coord)
    {B : DecoratedCobordism DecoratedSurface.empty D.surface} {f : U ⟶ U'ᘁ}
    (hB : IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => f) B) :
    ∃ B₀, IsFRSCobordism D B₀ := by
  obtain ⟨δ, hδ, hcar⟩ := T.exists_isCarried_arcNet hco hB
  obtain ⟨B₀, hB₀⟩ := T.exists_isCarried_discNet hδ hcar
  exact ⟨B₀, isFRSCobordism_iff.2 ⟨T.discNet, T.isFRS_discNet D, hB₀⟩⟩

variable [TensorCat.IsLocallyFinite k C]

include hθ hd hW in
/-- **The correlator of a two-point disc** is the pairing of its fields times the vector of the
ball with the straight arc. -/
theorem correlator_eq_discPairing_smul (T : TwoPointDisc A M N U U' ψ ψ') {D : Double T.sheet}
    {v : Z.obj D.surface} (hv : IsCorrelator Z D v)
    {coord : D.surface.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ)} (hco : IsDiscDoubleCoord T D coord)
    {B : DecoratedCobordism DecoratedSurface.empty D.surface}
    (hB : IsArcBalls coord (fun _ b => bif b then U else U') (fun _ => e.hom) B) :
    v = discPairing k θ M N e ψ ψ' • fillingVector Z.map Z.unit B := by
  obtain ⟨δ, hδ, hcar⟩ := T.exists_isCarried_arcNet hco hB
  obtain ⟨B₀, hB₀⟩ := T.exists_isCarried_discNet hδ hcar
  have h₀ : IsCorrelator Z D (fillingVector Z.map Z.unit B₀) :=
    ⟨B₀, isFRSCobordism_iff.2 ⟨T.discNet, T.isFRS_discNet D, hB₀⟩, rfl⟩
  obtain ⟨B₁, hB₁, hvec⟩ := T.exists_isCarried_smul hδ Z hcar (discPairing k θ M N e ψ ψ')
  rw [(hW T.sheet D).unique hv h₀, ← hvec]
  exact T.fillingVector_discNet_eq Z hθ hd hδ (discComposite_eq e ψ ψ') hB₀ hB₁

end TwoPointDisc

variable [TensorCat.IsLocallyFinite k C]

include hθ hd hW in
/-- **The multiples of the loop through two fields are the two-point function on the disc.** -/
theorem isBoundaryPairing_discPairing : IsBoundaryPairing Z e (discPairing k θ M N e) := by
  refine fun ψ ψ' => ⟨?_, ?_⟩
  · obtain ⟨T, D, coord, B, hco, hB, hne⟩ :=
      TwoPointDisc.exists_arcBall_ne_zero Z hθ hd e ψ ψ'
    obtain ⟨B₀, hB₀⟩ := T.exists_isFRSCobordism hco hB
    exact ⟨D.surface, fillingVector Z.map Z.unit B₀, fillingVector Z.map Z.unit B,
      ⟨T, D, _, coord, B, ⟨B₀, hB₀, rfl⟩, hco, hB, rfl⟩, hne⟩
  · rintro i v w ⟨T, D, v', coord, B, hv, hco, hB, he⟩
    cases he
    exact T.correlator_eq_discPairing_smul Z hθ hd hW e hv hco hB

omit [TensorCat.IsLocallyFinite k C] in
include hθ hd hW in
/-- **The two-point function on the disc exists and is perfect.** -/
theorem exists_boundaryPairing (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A)
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) :
    ∃ P : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k,
      IsBoundaryPairing Z e P ∧ P.IsPerfPair := by
  have := hθ.1.1
  exact ⟨_, isBoundaryPairing_discPairing Z hθ hd hW e, isPerfPair_discPairing e hA hμΔ⟩

end DefectTQFT.FRS

end
