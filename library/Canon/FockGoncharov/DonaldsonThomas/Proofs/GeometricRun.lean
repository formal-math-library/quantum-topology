/-
The composite of rotation, longest Weyl elements and duality as one run of mutations.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun
import Canon.FockGoncharov.HigherTeichmuller.FramingActions
import Canon.GarsideBaxter.BirationalAgreement

/-!
# The map `* ∘ W₀ ∘ R` by runs of mutations

When the rotation of the special points, the longest element at every puncture and the involution
are each given generically by a run of mutations from a seed to itself, so is their composite.  A
relation given by a run is the birational map of that run in the chart.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isSystemRun_dual_weyl_rotation`: the composite is a run.
* `GarsideBaxter.DonaldsonThomas.isBirationallyEqual_of_imageAt`: images with generically given
  coordinates, as a birational map.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {m : ℕ} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **The composite `* ∘ W₀ ∘ R` is a run** when its three factors are. -/
theorem isSystemRun_dual_weyl_rotation
    (hrot : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) => IsRotationImage T L L')
    (hweyl : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) =>
      IsWeylImage (fun _ => Fin.revPerm) L L')
    (hdual : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) => IsDualSystem L L') :
    IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) =>
      ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
        IsDualSystem L₂ L' :=
  ((hrot.comp hweyl).comp hdual).congr fun _ _ _ _ _ _ _ =>
    ⟨fun ⟨L₂, ⟨L₁, h₁, h₂⟩, h₃⟩ => ⟨L₁, L₂, h₁, h₂, h₃⟩,
      fun ⟨L₁, L₂, h₁, h₂, h₃⟩ => ⟨L₂, ⟨L₁, h₁, h₂⟩, h₃⟩⟩

omit [Fintype F] in
/-- A relation whose images have generically the coordinates `f x`, for a birational map `f` of
the torus, is the birational map `f`. -/
theorem isBirationallyEqual_of_imageAt [CompactSpace M] [T2Space M] {Φ : SystemRel m P}
    (hm : 0 < m)
    {f : ∀ (K : Type) [Field K], (InnerVertex T.side m → K) → InnerVertex T.side m → K}
    (hf : GarsideBaxter.IsBirationalSelfMap f)
    (h : HoldsGenerically fun K _ _ x => ImageAt T T Φ K x (f K x)) :
    GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
      (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
      (fun K _ => Φ K) f := by
  obtain ⟨q, hq, hval⟩ := h
  refine ⟨hf, q, hq, fun K _ _ x hx hqx => ⟨exists_hasInnerCoordinates (T := T) hm hx,
    fun a b y ha hb => isIsomorphic_iff_eq_of_hasInnerCoordinates hm ha hb, fun a ha => ?_⟩⟩
  obtain ⟨hex, hall⟩ := hval K x hx hqx a ha
  exact ⟨hex, hall,
    fun b b' hb hb' => isIsomorphic_of_hasInnerCoordinates hm (hall b hb) (hall b' hb')⟩

end GarsideBaxter.DonaldsonThomas
