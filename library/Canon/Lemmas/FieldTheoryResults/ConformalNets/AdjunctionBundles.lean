/-
The adjunctions of a finite conformal net as bundled defects and sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionWitnesses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ReadingDefect

/-!
# The two adjunctions on bundled defects and sectors

The evaluation and the coevaluation of a finite conformal net, their fusions, units and counits
form defects and sectors of finite nets on separable spaces, and a reading of these in a
bicategory sends the triangle identities to the zigzag identities.

## Main results

* `FieldTheoryResults.ConformalNets.DefectReading.rightZigzag_of_separableTriangle`,
  `FieldTheoryResults.ConformalNets.DefectReading.leftZigzag_of_separableTriangle`: the zigzag identities.
* `FieldTheoryResults.ConformalNets.DefectReading.exists_adjunction_of_separableTriangles`: the adjunction.
* `FieldTheoryResults.ConformalNets.exists_adjunctionBundles`: the bundled adjunctions of a finite net.
-/

open CategoryTheory Bicategory TopologicalSpace VonNeumannAlgebra ConformalNet

universe w v u

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace DefectReading

variable {W : Type u} [Bicategory.{w, v} W] (R : DefectReading W) {A B : FiniteNet}
  {F : Defect A B} {G : Defect B A} {FG : Defect A A} {GF : Defect B B}
  {φ : BicolouredNet.Fusion F.net G.net FG.net} {ψ : BicolouredNet.Fusion G.net F.net GF.net}
  {η : DefectSector (Defect.identity B) GF} {ε : DefectSector FG (Defect.identity A)}

/-- A separable triangle identity on the first defect becomes the right zigzag identity. -/
theorem rightZigzag_of_separableTriangle
    (h : SatisfiesSeparableTriangle φ ψ η.sector ε.sector) :
    rightZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (ρ_ (R.one F)).hom ≫ (λ_ (R.one F)).inv := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, J, U₁, U₂, V, l, r, ⟨hX, hP, hQ, hY⟩,
    ⟨hHs, hJs, hU₁s, hU₂s, hVs, hls, hrs⟩, hα, hH, hJ, h₁, h₂, hV, hl, hr, hlr⟩ := h
  exact R.rightZigzag_eq φ ψ η ε (X := ⟨X, hX.1, hX.2⟩) (P := ⟨P, hP.1, hP.2⟩)
    (Q := ⟨Q, hQ.1, hQ.2⟩) (Y := ⟨Y, hY.1, hY.2⟩) a b c d α ⟨H, hHs⟩ ⟨J, hJs⟩ ⟨U₁, hU₁s⟩
    ⟨U₂, hU₂s⟩ ⟨V, hVs⟩ ⟨l, hls⟩ ⟨r, hrs⟩ hα hH hJ h₁ h₂ hV hl hr hlr

/-- A separable triangle identity on the second defect becomes the left zigzag identity. -/
theorem leftZigzag_of_separableTriangle
    (h : SatisfiesSeparableTriangle' φ ψ η.sector ε.sector) :
    leftZigzag (R.unitCell ψ η) (R.counitCell φ ε) =
      (λ_ (R.one G)).hom ≫ (ρ_ (R.one G)).inv := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, J, U₁, U₂, V, l, r, ⟨hX, hP, hQ, hY⟩,
    ⟨hHs, hJs, hU₁s, hU₂s, hVs, hls, hrs⟩, hα, hH, hJ, h₁, h₂, hV, hl, hr, hlr⟩ := h
  exact R.leftZigzag_eq φ ψ η ε (X := ⟨X, hX.1, hX.2⟩) (P := ⟨P, hP.1, hP.2⟩)
    (Q := ⟨Q, hQ.1, hQ.2⟩) (Y := ⟨Y, hY.1, hY.2⟩) a b c d α ⟨H, hHs⟩ ⟨J, hJs⟩ ⟨U₁, hU₁s⟩
    ⟨U₂, hU₂s⟩ ⟨V, hVs⟩ ⟨l, hls⟩ ⟨r, hrs⟩ hα hH hJ h₁ h₂ hV hl hr hlr

/-- **Two separable triangle identities give an adjunction in the bicategory**, with the unit and
the counit read in it. -/
theorem exists_adjunction_of_separableTriangles
    (h : SatisfiesSeparableTriangle φ ψ η.sector ε.sector)
    (h' : SatisfiesSeparableTriangle' φ ψ η.sector ε.sector) :
    ∃ adj : Bicategory.Adjunction (R.one G) (R.one F),
      adj.unit = R.unitCell ψ η ∧ adj.counit = R.counitCell φ ε :=
  R.exists_adjunction φ ψ η ε (R.rightZigzag_of_separableTriangle h)
    (R.leftZigzag_of_separableTriangle h')

end DefectReading

/-- **The two adjunctions of a finite net on bundled defects and sectors.** When the tensor
products of a finite net `A` with its opposite are finite, there are a finite such product `T`,
the evaluation `r` and coevaluation `s`, their fusions and dualisable units and counits with all
witnesses of the four triangle identities separable. -/
theorem exists_adjunctionBundles (A : FiniteNet)
    (hfin : ∀ T : Net, T.IsConformal → Nonempty (Net.TensorProduct A.net A.net.reverse T) →
      T.IsFinite) :
    ∃ (T : FiniteNet) (τ : Net.TensorProduct A.net A.net.reverse T.net)
      (r : Defect T FiniteNet.trivial) (s : Defect FiniteNet.trivial T) (F₁ : Defect T T)
      (G : Defect FiniteNet.trivial FiniteNet.trivial)
      (φF : BicolouredNet.Fusion r.net s.net F₁.net)
      (φG : BicolouredNet.Fusion s.net r.net G.net)
      (η : DefectSector (Defect.identity FiniteNet.trivial) G)
      (ε : DefectSector F₁ (Defect.identity T))
      (η' : DefectSector (Defect.identity T) F₁)
      (ε' : DefectSector G (Defect.identity FiniteNet.trivial)),
      (Net.IsEvaluation τ r.net ∧ Net.IsCoevaluation τ.swap s.net) ∧
      (η.sector.IsDualizable ∧ ε.sector.IsDualizable ∧ η'.sector.IsDualizable ∧
        ε'.sector.IsDualizable) ∧
      SatisfiesSeparableTriangle φF φG η.sector ε.sector ∧
        SatisfiesSeparableTriangle' φF φG η.sector ε.sector ∧
        SatisfiesSeparableTriangle φG φF η'.sector ε'.sector ∧
        SatisfiesSeparableTriangle' φG φF η'.sector ε'.sector := by
  obtain ⟨T, τ, r, s, F₁, G, φF, φG, η, ε, η', ε', ⟨hr, hs, hT⟩, ⟨hr', hs', hF, hG⟩, hd,
    ⟨h₁, h₂, h₃, h₄⟩, ht⟩ := exists_separable_adjunctions A.isConformal A.isFinite
  exact ⟨⟨T, hT, hfin T hT ⟨τ⟩⟩, τ, ⟨r, hr'.1, hr'.2⟩, ⟨s, hs'.1, hs'.2⟩, ⟨F₁, hF.1, hF.2⟩,
    ⟨G, hG.1, hG.2⟩, φF, φG, ⟨η, h₁⟩, ⟨ε, h₂⟩, ⟨η', h₃⟩, ⟨ε', h₄⟩, ⟨hr, hs⟩, hd, ht⟩

end FieldTheoryResults.ConformalNets
