/-
Products of connected smooth schemes over an algebraically closed field.
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Connected.Clopen

/-!
# Products over an algebraically closed field

Over an algebraically closed field the product of two connected schemes, the first locally of
finite type, is connected: the fibres over closed points are copies of the second factor.  For smooth factors it is integral.

## Main results

* `AlgebraicGeometry.connectedSpace_pullback_of_isAlgClosed`: the product is connected.
* `AlgebraicGeometry.Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk`: connected schemes
  with domains as local rings are integral.
* `AlgebraicGeometry.isIntegral_pullback_of_smooth`: the product of smooth factors is integral.
-/

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (g : Y ⟶ Spec (.of k))

/-- The product of two connected schemes over an algebraically closed field is connected. -/
theorem connectedSpace_pullback_of_isAlgClosed [LocallyOfFiniteType f] [ConnectedSpace X]
    [ConnectedSpace Y] :
    ConnectedSpace ↥(pullback f g) := by
  let p := pullback.fst f g
  have hopen : IsOpenMap p := p.isOpenMap
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hfib : ∀ x : X, IsClosed ({x} : Set X) → _root_.IsConnected (p ⁻¹' {x}) := by
    intro x hx
    let a := pointOfClosedPoint f x hx
    let s : Y ⟶ pullback f g := pullback.lift (g ≫ a) (𝟙 Y) (by
      rw [Category.assoc, pointOfClosedPoint_comp, Category.comp_id, Category.id_comp])
    have hs : IsPullback s g p a :=
      IsPullback.of_right (h₁₂ := pullback.snd f g) (h₂₂ := f)
        (by rw [pullback.lift_snd, pointOfClosedPoint_comp]; exact IsPullback.of_id_fst)
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f g).flip
    have hrange : Set.range s = p ⁻¹' {x} := by
      have ha : Set.range a = {x} := by
        refine Set.eq_singleton_iff_unique_mem.2
          ⟨⟨IsLocalRing.closedPoint k, pointOfClosedPoint_apply f x hx _⟩, ?_⟩
        rintro _ ⟨q, rfl⟩
        exact pointOfClosedPoint_apply f x hx q
      rw [← ha, ← Scheme.Pullback.range_fst (f := p) (g := a)]
      rw [← hs.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
        hs.isoPullback.hom.surjective.range_comp]
    rw [← hrange]
    exact isConnected_range s.continuous
  have hne : Nonempty ↥(pullback f g) := by
    obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := X) (Set.univ_nonempty)
      isClosed_univ.isLocallyClosed
    obtain ⟨z, -⟩ := (hfib x hx).nonempty
    exact ⟨z⟩
  refine connectedSpace_iff_clopen.2 ⟨hne, fun s hs => ?_⟩
  by_contra! h
  have hsurj : Set.range p = Set.univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
      isClosed_closure.isLocallyClosed
    obtain ⟨z, hz⟩ := (hfib y hyc).nonempty
    exact (specializes_iff_mem_closure.2 hy).mem_open hopen.isOpen_range ⟨z, hz⟩
  have hcover : p '' s ∪ p '' sᶜ = Set.univ := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hsurj]
  obtain ⟨z, hz⟩ := h.1
  obtain ⟨z', hz'⟩ := (Set.ne_univ_iff_exists_notMem s).1 h.2
  obtain ⟨x, hxs, hxs'⟩ := isPreconnected_univ (p '' s) (p '' sᶜ) (hopen _ hs.isOpen)
    (hopen _ hs.compl.isOpen) hcover.ge ⟨p z, trivial, z, hz, rfl⟩ ⟨p z', trivial, z', hz', rfl⟩
  obtain ⟨y, ⟨⟨a, ha, hay⟩, b, hb, hby⟩, hyc⟩ := nonempty_inter_closedPoints
    (Z := p '' s ∩ p '' sᶜ) ⟨x, hxs'⟩
    ((hopen _ hs.isOpen).inter (hopen _ hs.compl.isOpen)).isLocallyClosed
  obtain ⟨w, -, hw, hw'⟩ := (hfib y hyc).isPreconnected s sᶜ hs.isOpen hs.compl.isOpen
    (fun w _ => em (w ∈ s)) ⟨a, hay, ha⟩ ⟨b, hby, hb⟩
  exact hw' hw

namespace Scheme

/-- A connected locally Noetherian scheme whose local rings are domains is integral. -/
theorem isIntegral_of_connectedSpace_of_isDomain_stalk {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [ConnectedSpace Z] (h : ∀ z : Z, IsDomain (Z.presheaf.stalk z)) : IsIntegral Z := by
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  have hc : IsClopen (irreducibleComponent z) :=
    ⟨isClosed_irreducibleComponent,
      isOpen_of_mem_irreducibleComponents_of_isDomain_stalk h
        (irreducibleComponent_mem_irreducibleComponents z)⟩
  have hu := hc.eq_univ ⟨z, mem_irreducibleComponent⟩
  have : IrreducibleSpace Z := (irreducibleSpace_def Z).2 (by
    rw [Set.top_eq_univ, ← hu]; exact isIrreducible_irreducibleComponent)
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end Scheme

/-- The product of two connected smooth schemes over an algebraically closed field is integral. -/
theorem isIntegral_pullback_of_smooth [Smooth f] [Smooth g] [ConnectedSpace X] [ConnectedSpace Y] :
    IsIntegral (pullback f g) := by
  have := connectedSpace_pullback_of_isAlgClosed f g
  have : Smooth (pullback.fst f g ≫ f) := inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f g ≫ f)
  exact Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth (pullback.fst f g ≫ f))

end AlgebraicGeometry
