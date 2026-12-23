import Canon.AlgebraicTopology.Spectrum.OmegaSpectrum
import Canon.Lemmas.ComplementaryLemmas.WSpace.Instances

namespace OmegaSpectrumWidening.HomotopyFunctor

open CategoryTheory PointedTop Topology

universe u

/-- The based spaces whose underlying space is locally compact. -/
def IsLocallyCompact : ObjectProperty PointedTop.{u} := fun Z => LocallyCompactSpace Z

/-- The real line, based at `0`. -/
def realLine : PointedTop.{0} := ⟨ℝ, 0⟩

/-- The inclusion `P → T` of a full subcategory of based spaces, as a continuous functor. -/
def inclusionOn (P : ObjectProperty PointedTop.{u}) : ContinuousFunctorOn.{u, u} P where
  toFunctor := ObjectProperty.ι _
  continuous_map _ _ _ _ _ _ _ hf := hf
  map_const _ _ := rfl

/-- The inclusion of locally compact based spaces into `T`. -/
def inclusionLC : ContinuousFunctorOn.{u, u} IsLocallyCompact.{u} := inclusionOn IsLocallyCompact

/-- The inclusion of `W` into `T`, built by the same construction. -/
def inclusionW : ContinuousFunctorOn.{u, u} IsFiniteCW.{u} := inclusionOn IsFiniteCW

/-- The inclusion of any full subcategory of based spaces is a homotopy functor: `X(f) = f`.
Catalogue: ht-def-homotopy-functor-2. -/
theorem isHomotopyFunctor_inclusionOn (P : ObjectProperty PointedTop.{u}) :
    (inclusionOn P).IsHomotopyFunctor :=
  fun _ _ _ hf => hf

/-- Widening witness. (1) The inclusion of locally compact based spaces is a homotopy functor;
(2) its domain holds the real line based at `0`, sent by it to the real line, and the real line
is not in `W` (it admits no finite CW structure): the source's standing assumption `P = W` fails
of this instance.
Catalogue: ht-def-homotopy-functor-2. -/
theorem isHomotopyFunctor_inclusionLC_and_not_isFiniteCW :
    inclusionLC.{0}.IsHomotopyFunctor ∧
      ∃ h : IsLocallyCompact realLine,
        inclusionLC.{0}.obj ⟨realLine, h⟩ = realLine ∧ ¬ IsFiniteCW realLine := by
  refine ⟨isHomotopyFunctor_inclusionOn _,
    (inferInstance : LocallyCompactSpace ℝ), rfl, fun h => ?_⟩
  have : CompactSpace ℝ := ComplementaryLemmas.compactSpace_finiteCW ⟨realLine, h⟩
  exact noncompact_univ ℝ isCompact_univ

/-- The domains part: `IsLocallyCompact` is not `IsFiniteCW`.
Catalogue: ht-def-homotopy-functor-2. -/
theorem isLocallyCompact_ne_isFiniteCW : IsLocallyCompact.{0} ≠ IsFiniteCW.{0} := fun h =>
  isHomotopyFunctor_inclusionLC_and_not_isFiniteCW.2.elim fun hR hR' =>
    hR'.2 (h ▸ hR)

/-- The printed case back: the inclusion `W → T` is a homotopy functor.
Catalogue: ht-def-homotopy-functor-2. -/
theorem isHomotopyFunctor_inclusionW : inclusionW.{u}.IsHomotopyFunctor :=
  isHomotopyFunctor_inclusionOn _

end OmegaSpectrumWidening.HomotopyFunctor
