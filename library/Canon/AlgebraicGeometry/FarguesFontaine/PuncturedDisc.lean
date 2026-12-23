import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Canon.AlgebraicGeometry.FarguesFontaine.GIsocrystal
import Canon.Lemmas.AdicSpace.AdicTopology
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The punctured open unit disc over an affinoid perfectoid space

For an affinoid perfectoid space `S = Spa(R, R⁺)` over `𝔽_q` and a pseudo-uniformizer `ϖ ∈ R⁺`,
the punctured open unit disc `D*_S` with coordinate `t` is the open subset of the adic spectrum
`Spa R⁺⟦t⟧` of the `(t, ϖ)`-adic ring `R⁺⟦t⟧` on which `t` and `ϖ` are invertible.

## Main definitions

* `FarguesFontaine.openPuncturedDisc`: the punctured open unit disc `D*_S ⊆ Spa R⁺⟦t⟧`.
* `FarguesFontaine.puncturedDiscs`: the same disc together with its analogue in mixed
  characteristic, the open subset of `Spa W_{O_E}(R⁺)` on which `π` and `[ϖ]` are invertible.
-/

open TopologicalSpace

universe u

/-- The Huber pair `(A, A)` of a ring `A` with the `I`-adic topology of a finitely generated
ideal `I`: the ring is a ring of definition of itself, and every element is power-bounded. -/
def HuberPair.ofAdic {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG) :
    @HuberPair A _ I.adicTopology :=
  letI := I.adicTopology
  { isHuberRing := I.isHuberRing_adicTopology hI
    plus := ⊤
    isRingOfIntegralElements := I.isRingOfIntegralElements_top_adicTopology }

/-- The open subset of the adic spectrum `Spa(A, A⁺)` on which `f` is invertible: the points `x`
with `|f(x)| ≠ 0`. -/
def Spa.nonzeroLocus {A : Type u} [CommRing A] [TopologicalSpace A] (P : HuberPair A) (f : A) :
    Opens (Spa P) :=
  ⟨{x | ¬ x.1.vle f 0}, TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨(f, f), Set.ext fun x => and_iff_right ((x.1.vle_total f f).elim id id)⟩⟩

namespace FarguesFontaine

/-- The punctured open unit disc `D*_S = Spa(R, R⁺) ×_{Spa 𝔽_q} Spa 𝔽_q((t))` over an affinoid
perfectoid space `S = Spa(R, R⁺)` over `𝔽_q`, with coordinate `t`: inside the adic spectrum
`Spa R⁺⟦t⟧` of the ring of power series over `R⁺`, with its `(t, ϖ)`-adic topology for a
pseudo-uniformizer `ϖ ∈ R⁺` of `R`, the open subset on which both `t` and `ϖ` are invertible.
Here `O` is the ring `R⁺`.

See more: fargues-scholze-geometrization p.12
Convention: the disc of the page's item (1), as an open subset of `Spa R⁺⟦t⟧`; `O` stands for `R⁺` and may be any commutative ring with any element `ϖ` (the page: the integral elements of a perfectoid Tate `𝔽_q`-algebra and a pseudo-uniformizer); for `ϖ = 0` the disc is empty. -/
noncomputable def openPuncturedDisc {O : Type u} [CommRing O] (ϖ : O) :
    Opens (@Spa (PowerSeries O) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :=
  letI := (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
  Spa.nonzeroLocus _ PowerSeries.X ⊓ Spa.nonzeroLocus _ (PowerSeries.C ϖ)

section MixedCharacteristic

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] (O : Type) [CommRing O]
  [Algebra (WittVector p k₀) O] (π : O) {R : Type} [CommRing R] [Algebra k₀ R]

attribute [local instance] WittVector.algebraOfAlgebra

/-- The image of the uniformizer `π` of `O_E` in the ramified Witt vectors `W_{O_E}(R⁺)`. -/
noncomputable def uniformizerImage : WittVector.RamifiedWittVector p k₀ O π R :=
  algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (π ⊗ₜ 1)

/-- The ideal `(π, [ϖ])` of the ramified Witt vectors `W_{O_E}(R⁺)` that defines their topology:
`[ϖ]` is the Teichmüller representative of `ϖ`. -/
noncomputable def wittIdeal (ϖ : R) : Ideal (WittVector.RamifiedWittVector p k₀ O π R) :=
  Ideal.span {uniformizerImage p k₀ O π, WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ}

/-- The two punctured open unit discs over an affinoid perfectoid space `S = Spa(R, R⁺)` over
`𝔽_q`, for a pseudo-uniformizer `ϖ ∈ R⁺`.

* The first component is the disc `D*_S = S ×_{Spa 𝔽_q} Spa 𝔽_q((t))` in equal characteristic:
  the open subset of `Spa R⁺⟦t⟧`, for the `(t, ϖ)`-adic topology, on which `t` and `ϖ` are
  invertible (`FarguesFontaine.openPuncturedDisc`).
* The second is its analogue `S ×˙ Spa E` in mixed characteristic, for a local field `E` with
  ring of integers `O_E`, uniformizer `π` and residue field `𝔽_q`: the open subset of the adic
  spectrum of the ramified Witt vectors `W_{O_E}(R⁺)`, for the `(π, [ϖ])`-adic topology, on which
  `π` and the Teichmüller representative `[ϖ]` are both invertible.

See more: fargues-scholze-geometrization p.12
See more: fargues-scholze-geometrization p.13
See more: fargues-scholze-geometrization p.12
See more: fargues-scholze-geometrization p.13
Convention: `R` stands for `R⁺`, an algebra over `k₀ = 𝔽_q`, and `ϖ` for the pseudo-uniformizer; `O` stands for `O_E`, an algebra over `W(𝔽_q)`, and `π` for its uniformizer; the definition makes sense for any such rings and elements. `W_{O_E}(R⁺)` is `WittVector.RamifiedWittVector`, the `π`-adic completion of `O_E ⊗_{W(𝔽_q)} W(R⁺)`. -/
noncomputable def puncturedDiscs (ϖ : R) :
    Opens (@Spa (PowerSeries R) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries R)).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) ×
    Opens (@Spa (WittVector.RamifiedWittVector p k₀ O π R) _
      (wittIdeal p k₀ O π ϖ).adicTopology
      (HuberPair.ofAdic _ (Submodule.fg_span (Set.toFinite _)))) :=
  letI := (wittIdeal p k₀ O π ϖ).adicTopology
  (openPuncturedDisc ϖ,
    Spa.nonzeroLocus _ (uniformizerImage p k₀ O π) ⊓
      Spa.nonzeroLocus _ (WittVector.RamifiedWittVector.teichmuller p k₀ O π R ϖ))

end MixedCharacteristic

end FarguesFontaine
