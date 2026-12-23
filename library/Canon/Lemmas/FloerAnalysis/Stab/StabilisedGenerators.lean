/-
The generators of a stabilised diagram over those of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Generators of a stabilised diagram

A map forming the connected sum with the torus carries the circles of a diagram to all circles of
the stabilised one but the two new ones, which meet in one point.  So below every generator of the
stabilised diagram there is exactly one generator of the diagram, the one whose points the map
carries to points of it (Ozsváth and Szabó, Holomorphic disks, Section 10).

## Main results

* `FloerAnalysis.PointedDiagram.IsStabilisationMap.existsUnique_over`: the generator below.
-/

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.PointedDiagram

open SymmetricProductSpace HeegaardFloer

variable {D D' : PointedDiagram} {p : D.Surface}
  {f : OpenPartialHomeomorph D.Surface D'.Surface}

/-- **Below a generator of a stabilised diagram** there is exactly one generator of the diagram
with points carried to points of it. -/
theorem IsStabilisationMap.existsUnique_over (h : IsStabilisationMap D D' p f)
    (y : D'.Generator) : ∃! x : D.Generator, ∀ a ∈ points x.1, f a ∈ points y.1 := by
  obtain ⟨a, b, c, hp, -, hsrc, htgt, -, -, -, hl, hu⟩ := h
  obtain ⟨q, hq, hyq⟩ := y.2.1
  obtain ⟨q', hq', hyq'⟩ := y.2.2
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff q' q).1 (hyq'.trans hyq.symm)
  have hqu : ∀ i, q i ∈ range (D'.upper (σ i)) := fun i => by
    rw [congrFun hσ i]
    exact hq' (σ i)
  have hsl : ∀ j t, D.lower j t ∈ f.source := fun j t => hsrc ▸ fun e =>
    hp (Or.inl (Or.inl (mem_iUnion.2 ⟨j, t, e⟩)))
  have hsu : ∀ j t, D.upper j t ∈ f.source := fun j t => hsrc ▸ fun e =>
    hp (Or.inl (Or.inr (mem_iUnion.2 ⟨j, t, e⟩)))
  have hne : ∀ {z}, z ∈ f.source → f z ∉ range (D'.lower a) ∪ range (D'.upper b) := fun hz =>
    (htgt ▸ f.map_source hz :)
  -- the old lower circle under a new one
  have hex : ∀ j, ∃ i, range (D'.lower i) = range (f ∘ D.lower j) := fun j =>
    hl.ge (mem_insert_of_mem _ (mem_range_self j))
  choose ι hι using hex
  -- the crossing on it comes from a crossing of the diagram
  have hpt : ∀ j, ∃ (t : Circle) (l : Fin D.d), f (D.lower j t) = q (ι j) ∧
      D.lower j t ∈ range (D.upper l) ∧ range (D'.upper (σ (ι j))) = range (f ∘ D.upper l) := by
    intro j
    obtain ⟨t, ht⟩ : q (ι j) ∈ range (f ∘ D.lower j) := hι j ▸ hq (ι j)
    have hmem : range (D'.upper (σ (ι j))) ∈
        insert (range (D'.upper b)) (range fun l => range (f ∘ D.upper l)) :=
      hu ▸ ⟨σ (ι j), rfl⟩
    rcases hmem with e | ⟨l, hl'⟩
    · have hb : f (D.lower j t) ∈ range (D'.upper b) := by
        rw [← e, show f (D.lower j t) = q (ι j) from ht]
        exact hqu (ι j)
      exact absurd (Or.inr hb) (hne (hsl j t))
    · obtain ⟨s, hs⟩ : q (ι j) ∈ range (f ∘ D.upper l) :=
        (show range (f ∘ D.upper l) = range (D'.upper (σ (ι j))) from hl') ▸ hqu (ι j)
      exact ⟨t, l, ht, ⟨s, f.injOn (hsu l s) (hsl j t) (hs.trans ht.symm)⟩, hl'.symm⟩
  choose t l ht htl hlr using hpt
  set r : Fin D.d → D.Surface := fun j => D.lower j (t j)
  have hinj : Injective l := by
    intro j j' e
    have e₁ : σ (ι j) = σ (ι j') := Transport.injective_range_of_disjoint D'.upper_disjoint
      ((hlr j).trans ((e ▸ (hlr j').symm :)))
    have e₂ : D.lower j (t j) = D.lower j' (t j') :=
      f.injOn (hsl _ _) (hsl _ _) ((ht j).trans ((congrArg q (σ.injective e₁)).trans (ht j').symm))
    by_contra hjj
    exact disjoint_left.1 (D.lower_disjoint hjj) ⟨t j, rfl⟩ ⟨t j', e₂.symm⟩
  set π : Equiv.Perm (Fin D.d) := Equiv.ofBijective l (Finite.injective_iff_bijective.1 hinj)
  refine ⟨⟨SymmetricProductSpace.mk r, ⟨r, fun j => mem_range_self _, rfl⟩, r ∘ π.symm,
    fun k => ?_, ?_⟩, ?_, ?_⟩
  · have := htl (π.symm k)
    rwa [show l (π.symm k) = k from π.apply_symm_apply k] at this
  · exact ((mk_eq_mk_iff _ _).2 ⟨π.symm, rfl⟩).symm
  · intro z hz
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hz
    exact hyq ▸ mem_points_mk.2 ⟨ι j, (ht j).symm⟩
  · intro x' hx'
    obtain ⟨r', hr', hxr'⟩ := x'.2.1
    refine Subtype.ext (hxr'.symm.trans (congrArg SymmetricProductSpace.mk (funext fun j => ?_)))
    obtain ⟨s, hs⟩ := hr' j
    obtain ⟨i, hi⟩ := mem_points_mk.1
      (hyq ▸ hx' (r' j) (hxr' ▸ mem_points_mk.2 ⟨j, rfl⟩) :
        f (r' j) ∈ points (SymmetricProductSpace.mk q))
    have hij : i = ι j := by
      by_contra hij
      exact disjoint_left.1 (D'.lower_disjoint hij) (hq i)
        (hi.symm ▸ (hι j).symm ▸ ⟨s, congrArg f hs⟩)
    exact f.injOn (hs ▸ hsl j s) (hsl _ _) (hi.symm.trans ((congrArg q hij).trans (ht j).symm))

end FloerAnalysis.PointedDiagram
