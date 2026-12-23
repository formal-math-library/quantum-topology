import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun
import Canon.GarsideBaxter.GroupImage
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylAction

/-!
# The action of mapping classes, the Weyl groups and the involution by runs

An element of `Γ_S × W ^ n × Out(PGL_m)` acts on framed local systems as a composite: transport by
the homeomorphism, the Weyl groups at the punctures, the involution. When each of the three is
given generically by runs of mutations, so is the element, and it moves the positions on the
boundary intervals as the homeomorphism and the involution do.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.groupImage`: the action of an element of the group.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isTrackedRun_groupImage`: an element of the group is a run.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_weyl_one`: the trivial Weyl element is a run.
-/

open FockGoncharov Cluster Surface

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {m : ℕ}

/-- The action of the element `(h, w, dual)` of `Γ_S × W ^ n × Out(PGL_m)`, over every field. -/
def groupImage (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P) (w : P → Equiv.Perm (Fin m))
    (dual : Bool) : SystemRel m P := fun _ _ L L' =>
  IsGroupImage h hh w dual L L'

variable {F E : Type*} [Fintype F] {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **An element of the group is a run** when transport by the homeomorphism, the Weyl image and
the involution are. -/
theorem isTrackedRun_groupImage {h : M ≃ₜ M} {hh : ∀ p, h p ∈ P ↔ p ∈ P}
    {w : P → Equiv.Perm (Fin m)} {dual : Bool}
    (hpush : IsTrackedRun T T (fun key => (h ⁻¹' key.1, key.2)) (SystemRel.pushforward m h hh))
    (hweyl : IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L')
    (hdual : IsTrackedRun T T (fun key => (key.1, m - key.2))
      fun _ _ (L L' : FramedLocalSystem _ m P) => IsDualSystem L L') :
    IsTrackedRun T T (fun key => (h ⁻¹' key.1, if dual then m - key.2 else key.2))
      (groupImage h hh w dual) := by
  cases dual with
  | false =>
    exact (hpush.comp hweyl).congr fun K _ _ _ L _ L' => by
      simp [SystemRel.comp, SystemRel.pushforward, groupImage, IsGroupImage]
  | true =>
    exact ((hpush.comp hweyl).comp hdual).congr fun K _ _ _ L _ L' => by
      simp [SystemRel.comp, SystemRel.pushforward, groupImage, IsGroupImage]

/-- The trivial element of the Weyl groups is the empty run. -/
theorem isTrackedRun_weyl_one [CompactSpace M] [T2Space M] (hm : 0 < m) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage 1 L L' :=
  (isTrackedRun_id T).mono fun _ _ _ _ _ hxy L hL =>
    ⟨⟨L, isWeylImage_one L⟩, fun _ h => hasInnerCoordinates_of_isIsomorphic hm
      ((hxy L hL).2 L rfl) (isIsomorphic_of_isWeylImage_one h)⟩

end GarsideBaxter.DonaldsonThomas
