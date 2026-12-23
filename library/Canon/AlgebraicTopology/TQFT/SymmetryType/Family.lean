import Canon.AlgebraicTopology.TQFT.SymmetryType.Pin
import Canon.AlgebraicTopology.Bordism.TwistedStructure
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Topology.Homotopy.HSpaces

universe u v w

open ContinuousMap Matrix

noncomputable section

/-- The reduced class `V̄ = [V] − (rank V)·[1]` of `V` in the Grothendieck group of a monoid `M` of
bundles under `⊕` (`one` the trivial line, `rank` additive); for vector spaces, `M = ℕ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.2, p. 134, unnumbered.
Catalogue: qt-not-reduced-virtual-vector-bundle-notation-v. -/
def Algebra.GrothendieckAddGroup.reduced {M : Type*} [AddCommMonoid M] (one : M) (rank : M →+ ℕ)
    (V : M) : Algebra.GrothendieckAddGroup M :=
  of V - rank V • of one

namespace SymmetryType

variable {H : Type*} [Group H]

/-- `Hₘ = Hₙ ×_{Oₙ} Oₘ` (`n = j + m`): pairs `(h, A)` with `ρₙ h = diag(I_j, A)`, the pullback of
`ρₙ` along the standard embedding `Oₘ ↪ Oₙ`; `j = 0` is allowed and gives back `Hₙ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Remark 2.21.
Catalogue: qt-con-extending-the-family-hm-to-m-n-by-a-pullback. -/
def restrictedGroup (j m : ℕ) (ρ : H →* orthogonalGroup (Fin (j + m)) ℝ) :
    Subgroup (H × orthogonalGroup (Fin m) ℝ) :=
  MonoidHom.eqLocus (ρ.comp (MonoidHom.fst _ _))
    ((orthogonalGroup.blockEmbedding j m).comp (MonoidHom.snd _ _))

/-- `ρₘ : Hₘ → Oₘ`, the second projection of the pullback `Hₘ = Hₙ ×_{Oₙ} Oₘ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Remark 2.21.
Catalogue: qt-con-extending-the-family-hm-to-m-n-by-a-pullback. -/
def restrictedHom (j m : ℕ) (ρ : H →* orthogonalGroup (Fin (j + m)) ℝ) :
    restrictedGroup j m ρ →* orthogonalGroup (Fin m) ℝ :=
  (MonoidHom.snd _ _).comp (restrictedGroup j m ρ).subtype

end SymmetryType

/-- A left, pointed `BSpin`-module: a space `BH` with basepoint `0` and an action
`BSpin × BH → BH`, `(V, W) ↦ V ⊕ W`, fixing `(0, 0)`, unital up to homotopy relative to `0` (as for
Mathlib's `HSpace`) and associative up to homotopy. `BSpin` is any H-space here.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-def-pointed-bspin-module. -/
structure PointedBSpinModule (BSpin : Type u) [TopologicalSpace BSpin] [HSpace BSpin] where
  /-- The space `BH`. -/
  carrier : Type v
  [topologicalSpace : TopologicalSpace carrier]
  /-- The basepoint `0 ∈ BH`. -/
  zero : carrier
  /-- The action `(V, W) ↦ V ⊕ W`. -/
  act : C(BSpin × carrier, carrier)
  act_e_zero : act (HSpace.e, zero) = zero
  e_act : (act.comp ((const carrier HSpace.e).prodMk (ContinuousMap.id carrier))).HomotopicRel
    (ContinuousMap.id carrier) {zero}
  act_assoc : (act.comp (HSpace.hmul.prodMap (ContinuousMap.id carrier))).Homotopic
    ⟨fun x : (BSpin × BSpin) × carrier => act (x.1.1, act (x.1.2, x.2)), by fun_prop⟩

attribute [instance] PointedBSpinModule.topologicalSpace

/-- A `BSpin`-module map `p : BH → BO`, `BO` a module by `(V, X) ↦ i V ⊕ X`: pointed, and
`p (V ⊕ W) ≃ i V ⊕ p W` up to homotopy.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-def-pointed-bspin-module. -/
structure PointedBSpinModule.BOMap {BSpin : Type u} [TopologicalSpace BSpin] [HSpace BSpin]
    (M : PointedBSpinModule.{u, v} BSpin) (BO : Type w) [TopologicalSpace BO] [HSpace BO]
    (i : C(BSpin, BO)) where
  /-- The map `p : BH → BO`. -/
  toContinuousMap : C(M.carrier, BO)
  map_zero : toContinuousMap M.zero = HSpace.e
  map_act : (toContinuousMap.comp M.act).Homotopic (HSpace.hmul.comp (i.prodMap toContinuousMap))

namespace ContinuousMap.HomotopyPullback

variable {X Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z]

/-- `Y' ×ʰ_X Z → Y ×ʰ_X Z`, `(γ, y', z) ↦ (k(−, y') · γ, σ y', z)`, induced by `σ : Y' → Y` and a
homotopy `k : p ∘ σ ≃ p'`: the track of `k` at `y'` followed by `γ`.
See more: freed-hopkins-reflection-positivity-invertible-phases, §E.3, p. 136-137, unnumbered.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-con-the-equivalence-1-b-n-3-b-n-1-and-the-resulting-pullback-squ. -/
def mapOfHomotopy {p : C(Y, X)} {p' : C(Y', X)} (q : C(Z, X)) (σ : C(Y', Y))
    (k : Homotopy (p.comp σ) p') : C(HomotopyPullback p' q, HomotopyPullback p q) :=
  let γ : ∀ x : HomotopyPullback p' q, Path (p (σ x.1.2.1)) (q x.1.2.2) := fun x =>
    (⟨⟨fun t => k (t, x.1.2.1), by fun_prop⟩, k.apply_zero _, k.apply_one _⟩ :
      Path _ (p' x.1.2.1)).trans ⟨x.1.1, x.2.1, x.2.2⟩
  have hγ : Continuous ↿γ := Path.trans_continuous_family _
    (k.continuous.comp (continuous_snd.prodMk (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))))) _
    (continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd))
  ⟨fun x => ⟨((ContinuousMap.mk ↿γ hγ).curry x, σ x.1.2.1, x.1.2.2), (γ x).source, (γ x).target⟩,
    ((ContinuousMap.mk ↿γ hγ).curry.continuous.prodMk (by fun_prop)).subtype_mk _⟩

end ContinuousMap.HomotopyPullback

namespace HSpace

variable {X : Type*} [TopologicalSpace X] [HSpace X]

/-- `k · x = x ⊕ (x ⊕ ⋯ (x ⊕ 0))` (`k` summands), `0 · x = 0`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.2, p. 134, unnumbered.
Catalogue: qt-con-the-m-indexed-family-of-group-extensions-n-m. -/
def nsmulMap : ℕ → C(X, X)
  | 0 => const X e
  | k + 1 => hmul.comp ((ContinuousMap.id X).prodMk (nsmulMap k))

/-- `m · x` for `m ∈ ℤ`: `nsmulMap` for `m ≥ 0` and `neg ∘ nsmulMap |m|` for `m < 0`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.2, p. 134, unnumbered.
Catalogue: qt-con-the-m-indexed-family-of-group-extensions-n-m. -/
def zsmulMap (neg : C(X, X)) : ℤ → C(X, X)
  | .ofNat k => nsmulMap k
  | .negSucc k => neg.comp (nsmulMap (k + 1))

end HSpace

namespace PointedBSpinModule.BOMap

variable {BSpin : Type u} [TopologicalSpace BSpin] [HSpace BSpin]
  {M : PointedBSpinModule.{u, v} BSpin} {BO : Type w} [TopologicalSpace BO] [HSpace BO]
  {i : C(BSpin, BO)} (p : M.BOMap BO i) {BOn : Type*} [TopologicalSpace BOn] (ιn : C(BOn, BO))

/-- `BHₙ = BH ×ʰ_{BO} BOₙ`, the homotopy pullback of `p : BH → BO` and `ιₙ : BOₙ → BO`.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
abbrev rankPiece : Type _ := HomotopyPullback p.toContinuousMap ιn

/-- `BHₙ → BOₙ`, the projection of the pullback square.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
def rankPiece.toBOn : C(p.rankPiece ιn, BOn) :=
  ⟨fun x => x.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- `BHₙ → BH`, the projection of the pullback square.
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
def rankPiece.toBH : C(p.rankPiece ιn, M.carrier) :=
  ⟨fun x => x.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- `BSpinₙ = BSpin ×ʰ_{BO} BOₙ → BHₙ`, induced by `V ↦ V ⊕ 0` and a homotopy
`k : p(V ⊕ 0) ≃ i V` (which exists by the module laws).
See more: freed-hopkins-reflection-positivity-invertible-phases, Appendix E.1, p. 134, unnumbered.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
def spinLift
    (k : Homotopy (p.toContinuousMap.comp (M.act.comp ((ContinuousMap.id BSpin).prodMk
      (const BSpin M.zero)))) i) :
    C(HomotopyPullback i ιn, HomotopyPullback p.toContinuousMap ιn) :=
  HomotopyPullback.mapOfHomotopy ιn _ k

end PointedBSpinModule.BOMap
