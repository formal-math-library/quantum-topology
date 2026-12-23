/-
Classes of bundles as homotopy classes of colourings.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.ClassifyingBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.Pairing
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.FiniteGauge.EquivariantHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy

/-!
# Classes of bundles as colours

Every group has a principal bundle over a CW complex with weakly contractible total space.  Every
class of bundles on a compact Hausdorff space locally homeomorphic to `ℝ^d` is its pull-back
along some map to the base, and two maps that give one class are homotopic.

## Main results

* `FusionFieldTheory.exists_colourBundleBase`: the bundle of colours.
* `FusionFieldTheory.exists_classPullback_eq`, `FusionFieldTheory.homotopic_of_classPullback_eq`.
-/

open CategoryTheory FiniteGauge FiniteGauge.PrincipalBundleB Topology unitInterval

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {B S S' : Type} [TopologicalSpace B] [TopologicalSpace S]
  [TopologicalSpace S']

/-- **The bundle of colours.** Every group has a principal bundle over a CW complex with weakly
contractible total space. -/
theorem exists_colourBundleBase (G : Type) [Group G] :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : T2Space B)
      (_ : CWComplex (Set.univ : Set B)) (W : FiniteGauge.PrincipalBundleB G B),
      Nonempty W.TotalSpace ∧
        ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  obtain ⟨B, Y, i₁, i₂, i₃, i₄, i₅, pr, hpr, hne, hY⟩ :=
    CobordismGeneral.StructureGroup.exists_classifyingBase G
  let ψ : Gᵐᵒᵖ ≃* G := (MulEquiv.inv' G).symm
  let _ : MulAction Gᵐᵒᵖ Y := MulAction.compHom Y ψ.toMonoidHom
  exact ⟨B, i₁, i₂, i₃, ⟨Y, pr, hpr.isQuotientCoveringMap.comp_mulEquiv ψ⟩, hne, hY⟩

variable {d : ℕ}

/-- Every class of bundles is pulled back from a bundle with weakly contractible total space. -/
theorem exists_classPullback_eq [T2Space S] [CompactSpace S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S (Fin d → ℝ), x ∈ e.source)
    (W : FiniteGauge.PrincipalBundleB G B) [Nonempty W.TotalSpace]
    (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
    (P : BundleClass G S) : ∃ c : C(S, B), classPullback c ⟦W⟧ = P := by
  let _ : TopologicalSpace Gᵐᵒᵖ := ⊥
  have : DiscreteTopology Gᵐᵒᵖ := ⟨rfl⟩
  have : IsTopologicalGroup Gᵐᵒᵖ :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have : ContinuousSMul Gᵐᵒᵖ W.TotalSpace := W.isQuotientCoveringMap.isPrincipalBundle.continuousSMul
  induction P using Quotient.inductionOn with
  | h P =>
    obtain ⟨F, hF⟩ := exists_continuousMap_smul_of_subsingleton_homotopyGroup
      P.isQuotientCoveringMap.isPrincipalBundle hS hW
    obtain ⟨hb, hhb⟩ := P.exists_continuousMap_proj_eq W (T := PUnit.{1})
      (F.comp ⟨Prod.snd, continuous_snd⟩) fun g _ q => hF g q
    let c : C(S, B) := hb.comp ⟨fun y => (PUnit.unit, y), by fun_prop⟩
    have hc : ∀ q, W.proj (F q) = c (P.proj q) := fun q => hhb PUnit.unit q
    let φ : P ⟶ W.pullback c :=
      { toFun := fun q => (⟨(P.proj q, F q), (hc q).symm⟩ :
          {z : S × W.TotalSpace // c z.1 = W.proj z.2})
        continuous_toFun := (P.isQuotientCoveringMap.continuous.prodMk F.continuous).subtype_mk _
        map_smul' := fun g q => Subtype.ext
          (Prod.ext (P.isQuotientCoveringMap.map_smul g) (hF g q))
        proj_toFun := fun _ => rfl }
    exact ⟨c, Quotient.sound ⟨(asIso φ).symm⟩⟩

/-- Two maps that pull the bundle with weakly contractible total space back to one class are
homotopic. -/
theorem homotopic_of_classPullback_eq [T2Space S] [CompactSpace S]
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S (Fin d → ℝ), x ∈ e.source)
    (W : FiniteGauge.PrincipalBundleB G B) [Nonempty W.TotalSpace]
    (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w))
    {c c' : C(S, B)}
    (h : classPullback c (⟦W⟧ : BundleClass G B) = classPullback c' ⟦W⟧) : c.Homotopic c' := by
  let _ : TopologicalSpace Gᵐᵒᵖ := ⊥
  have : DiscreteTopology Gᵐᵒᵖ := ⟨rfl⟩
  have : IsTopologicalGroup Gᵐᵒᵖ :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have : ContinuousSMul Gᵐᵒᵖ W.TotalSpace := W.isQuotientCoveringMap.isPrincipalBundle.continuousSMul
  obtain ⟨e⟩ := Quotient.exact h
  let F : C((W.pullback c).TotalSpace, W.TotalSpace) :=
    ⟨fun z => (show {z : S × W.TotalSpace // c z.1 = W.proj z.2} from z).1.2,
      continuous_snd.comp continuous_subtype_val⟩
  let F' : C((W.pullback c).TotalSpace, W.TotalSpace) :=
    ⟨fun z => (show {z : S × W.TotalSpace // c' z.1 = W.proj z.2} from e.hom.toFun z).1.2,
      (continuous_snd.comp continuous_subtype_val).comp e.hom.continuous_toFun⟩
  have hF : ∀ (g : Gᵐᵒᵖ) z, F (g • z) = g • F z := fun _ _ => rfl
  have hF' : ∀ (g : Gᵐᵒᵖ) z, F' (g • z) = g • F' z := fun g z =>
    congrArg (fun w : {z : S × W.TotalSpace // c' z.1 = W.proj z.2} => w.1.2) (e.hom.map_smul' g z)
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_equivariant_homotopy
    (W.pullback c).isQuotientCoveringMap.isPrincipalBundle hS hW F F' hF hF'
  obtain ⟨k, hk⟩ := (W.pullback c).exists_continuousMap_proj_eq W (T := I)
    (K.comp ⟨Prod.swap, continuous_swap⟩) fun g t q => hK g q t
  refine ⟨⟨k, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (W.pullback c).isQuotientCoveringMap.surjective x
    exact (hk 0 q).symm.trans ((congrArg W.proj (hK₀ q)).trans q.2.symm)
  · obtain ⟨q, rfl⟩ := (W.pullback c).isQuotientCoveringMap.surjective x
    exact (hk 1 q).symm.trans ((congrArg W.proj (hK₁ q)).trans
      ((e.hom.toFun q).2.symm.trans (congrArg c' (e.hom.proj_toFun q))))

end FusionFieldTheory
