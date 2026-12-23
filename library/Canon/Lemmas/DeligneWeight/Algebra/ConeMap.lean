/-
The cone of a map of twisted products, and maps of cones.
-/
import Canon.Lemmas.DeligneWeight.Algebra.Cone
import Canon.Lemmas.DeligneWeight.Algebra.TwistedProduct

/-!
# Cones of maps of twisted products

The cone of a map of twisted products is a twisted product of all their components.  So a map of
cones is a quasi-isomorphism if it is one on each component.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.TwistedProduct.cone`: the cone as a twisted product.
* `FurtherNotions.DeligneWeight.FilteredComplex.coneMap`: the map of the cones that a commutative square
  gives.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.IsDegenerate.of_retract`: a retract of a complex whose
  weight spectral sequence degenerates has the same property.
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u u' v v' w w'

/-- The **cone** of a map of twisted products, as a twisted product. -/
def TwistedProduct.cone {K : FilteredComplex.{u}} {ι : Type w} {P : ι → FilteredComplex.{v}}
    {s : ι → ℤ} (T : TwistedProduct K P s) {L : FilteredComplex.{u'}} {κ : Type w'}
    {Q : κ → FilteredComplex.{v}} {t : κ → ℤ} (T' : TwistedProduct L Q t) (f : Hom K L) :
    TwistedProduct (FilteredComplex.cone f) (Sum.elim P Q) (Sum.elim (fun i => s i - 1) t) where
  proj
    | .inl i => (T.proj i).comp (AddMonoidHom.fst K L)
    | .inr j => (T'.proj j).comp (AddMonoidHom.snd K L)
  exists_proj_eq x := by
    obtain ⟨y, hy⟩ := T.exists_proj_eq fun i => x (.inl i)
    obtain ⟨z, hz⟩ := T'.exists_proj_eq fun j => x (.inr j)
    exact ⟨(y, z), Sum.rec hy hz⟩
  mem_weight_iff {n m x} := by
    refine (and_congr T.mem_weight_iff T'.mem_weight_iff).trans (Iff.trans ?_ Sum.forall.symm)
    refine and_congr (forall_congr' fun i => ?_) Iff.rfl
    change _ ↔ T.proj i x.1 ∈ (P i).weight (n - (s i - 1)) (m + (s i - 1))
    rw [show n - (s i - 1) = n + 1 - s i by omega, show m + (s i - 1) = m - 1 + s i by omega]
  sign := Sum.elim (fun i => -T.sign i) T'.sign
  proj_d {n m} := by
    rintro ⟨x, y⟩ hx (i | j)
    · have h : -(T.proj i (K.d x) - T.sign i • (P i).d (T.proj i x)) ∈
        (P i).weight (n + 1 - (s i - 1)) (m - 1 + (s i - 1)) := by
        rw [show n + 1 - (s i - 1) = n + 1 + 1 - s i by omega,
          show m - 1 + (s i - 1) = m - 1 - 1 + s i by omega]
        exact neg_mem (T.proj_d hx.1 i)
      rw [neg_sub', ← map_neg, ← Units.neg_smul] at h
      exact h
    · have h := add_mem (T'.mem_weight_iff.1 (f.map_mem hx.1) j) (T'.proj_d hx.2 j)
      rw [← add_sub_assoc, ← map_add] at h
      exact h

section

variable {K : FilteredComplex.{u}} {L : FilteredComplex.{v}} {K' : FilteredComplex.{u'}}
  {L' : FilteredComplex.{v'}} {f : Hom K L} {f' : Hom K' L'}

/-- The **map of the cones** that a commutative square gives. -/
def coneMap (α : Hom K K') (β : Hom L L') (h : ∀ x, β (f x) = f' (α x)) :
    Hom (cone f) (cone f') where
  toFun := α.toFun.prodMap β.toFun
  map_d' x := Prod.ext (by
    change α (-K.d x.1) = -K'.d (α x.1)
    rw [map_neg, α.map_d]) (by
    change β (f x.1 + L.d x.2) = f' (α x.1) + L'.d (β x.2)
    rw [map_add, h, β.map_d])
  map_mem' hx := ⟨α.map_mem hx.1, β.map_mem hx.2⟩

end

/-- A **retract** of a complex whose weight spectral sequence degenerates has the same property. -/
theorem IsDegenerate.of_retract {K : FilteredComplex.{u}} {L : FilteredComplex.{v}}
    (hL : L.IsDegenerate) (f : Hom K L) (g : Hom L K) (h : ∀ x, g (f x) = x) : K.IsDegenerate := by
  intro n m l x hx
  obtain ⟨y, hy, h'⟩ := mem_secondCoboundaries.1 (hL n m l (f x) (f.map_mem_cocycles hx))
  refine mem_secondCoboundaries.2 ⟨g y, g.map_mem_cocycles hy, ?_⟩
  have := g.map_mem h'
  rwa [map_sub, g.map_d, g.map_d, h] at this

end FurtherNotions.DeligneWeight.FilteredComplex
