/-
Weyl images as runs of mutations.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GroupAction
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerCycle
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.WeylAction

/-!
# The Weyl group at the punctures by runs

The monodromies at the punctures being regular outside a polynomial, the elements of the product
of the Weyl groups that are runs form a monoid; so all are runs when the simple transpositions at
single punctures are.

* `GarsideBaxter.DonaldsonThomas.hasRegularMonodromies`: the monodromies are generically regular.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_weyl`: every element from the generators.
-/

open Cluster FockGoncharov Surface

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

variable [CompactSpace M] [T2Space M]

variable (T m) in
/-- Outside a polynomial the systems with given coordinates have regular monodromies. -/
def HasRegularMonodromies : Prop :=
  HoldsGenerically fun K _ _ x => ∀ L : FramedLocalSystem K m P, HasInnerCoordinates T L x →
    ∃ A G, (∀ f i, IsCornerFlag T L f i triangleCentre (G f i)) ∧ IsRegularFamily T L A G

omit [Fintype F] in
/-- **Generic regularity of the monodromies at the punctures.** -/
theorem hasRegularMonodromies [ChartedSpace (EuclideanHalfSpace 2) M] (hm : 0 < m) :
    HasRegularMonodromies m T := by
  obtain ⟨q, hq, h⟩ := exists_polynomial_isRegularFamily (T := T) m hm
  refine ⟨q, hq, fun K _ _ x hx hqx L hL => ?_⟩
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  exact ⟨cornerLoop T L, G, hG, h K x hx hqx L hL G hG⟩

/-- A product of runs is a run. -/
theorem IsTrackedRun.weyl_mul (hreg : HasRegularMonodromies m T)
    {v w : P → Equiv.Perm (Fin m)}
    (hv : IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage v L L')
    (hw : IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L') :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage (v * w) L L' := by
  obtain ⟨ks, e, hε, hrun⟩ := hv.comp hw
  refine ⟨ks, e, hε, (hrun.and hreg).mono fun K _ _ x _ h L hL => ?_⟩
  obtain ⟨A, G, hG, hA⟩ := h.2 L hL
  have key : ∀ L', IsWeylImage (v * w) L L' ↔
      ∃ L₁, IsWeylImage v L L₁ ∧ IsWeylImage w L₁ L' := fun L' =>
    ⟨fun h' => hA.exists_of_isWeylImage_mul hG h',
      fun ⟨_, h₁, h₂⟩ => (hA.isWeylImage_mul_iff hG h₁).1 h₂⟩
  obtain ⟨⟨L', hL'⟩, hall⟩ := h.1 L hL
  exact ⟨⟨L', (key L').2 hL'⟩, fun N hN => hall N ((key N).1 hN)⟩

/-- **Every element of the product of the Weyl groups is a run** once the simple transpositions at
single punctures are. -/
theorem isTrackedRun_weyl [DecidableEq P] (hm : 0 < m) (hreg : HasRegularMonodromies m T)
    (hswap : ∀ (p : P) (i j : Fin m), (i : ℕ) + 1 = j →
      IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) =>
        IsWeylImage (Pi.mulSingle p (Equiv.swap i j)) L L')
    (w : P → Equiv.Perm (Fin m)) :
    IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L' :=
  forall_of_mulSingle_swap
    (Q := fun w =>
      IsTrackedRun T T id fun _ _ (L L' : FramedLocalSystem _ m P) => IsWeylImage w L L')
    (isTrackedRun_weyl_one hm) (fun _ _ hv hw => hv.weyl_mul hreg hw) hswap w

end GarsideBaxter.DonaldsonThomas
