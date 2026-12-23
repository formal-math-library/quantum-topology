/-
Local quasi-isomorphisms from the sections over open sets.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Germs

/-!
# Complexes of sections with local conditions

The elements of a complex with local conditions that belong to a step below `0` over an open set `V`
are often those that vanish over `V`.  Then the quotient by them is the complex of the sections over
`V`.  A map that is bijective on the cohomology of the sections over each open set is a local
quasi-isomorphism.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.ofDegree`: a complex as a filtered complex with one
  step.
* `FurtherNotions.DeligneWeight.LocalComplex.sectionComplex F V`: the complex of the elements with the
  conditions over `V`.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isLocalQuasiIso_of_isOpen`
-/

open Topology TopologicalSpace

namespace FurtherNotions.DeligneWeight

universe u v v'

namespace FilteredComplex

section

variable {A : Type v} [AddCommGroup A] {d : A →+ A} {degree : ℤ → AddSubgroup A}
  {d_d : ∀ a, d (d a) = 0} {d_mem : ∀ {n a}, a ∈ degree n → d a ∈ degree (n + 1)} {n m : ℤ} {a : A}

variable (d degree d_d d_mem) in
/-- A complex as a **filtered complex with one step**: all elements belong to the step `0`, and only
zero belongs to the steps below. -/
abbrev ofDegree : FilteredComplex.{v} where
  carrier := A
  d := d
  weight n m :=
    { carrier := {a | a ∈ degree n ∧ (m < 0 → a = 0)}
      zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, fun h => by rw [ha.2 h, neg_zero]⟩ }
  d_d := d_d
  monotone_weight _ _ _ h _ ha := ⟨ha.1, fun hm => ha.2 (h.trans_lt hm)⟩
  d_mem ha := ⟨d_mem ha.1, fun hm => by rw [ha.2 hm, map_zero]⟩

/-- The definition of the steps. -/
theorem mem_ofDegree : a ∈ (ofDegree d degree d_d d_mem).weight n m ↔
    a ∈ degree n ∧ (m < 0 → a = 0) := Iff.rfl

end

variable {K : FilteredComplex.{v}} {L : FilteredComplex.{v'}} {l m : ℤ}

/-- A surjective map is bijective on cohomology above a step that it reflects. -/
theorem Hom.bijectiveBetween_of_surjective {f : Hom K L}
    (h : ∀ n, ∀ y ∈ L.weight n m, ∃ x ∈ K.weight n m, f x = y)
    (h' : ∀ n, ∀ x ∈ K.weight n m, f x ∈ L.weight n l → x ∈ K.weight n l) :
    f.BijectiveBetween l m where
  mem_coboundaries n x hx hfx := by
    obtain ⟨y, hy, hxy⟩ := FilteredComplex.mem_coboundaries.1 hfx
    obtain ⟨a, ha, rfl⟩ := h _ y hy
    exact FilteredComplex.mem_coboundaries.2 ⟨a, ha, h' n _ (sub_mem hx.1 (d_mem_of_sub_one ha)) (by
      rwa [map_sub, f.map_d])⟩
  exists_lift n y hy := by
    obtain ⟨x, hx, rfl⟩ := h n y hy.1
    exact ⟨x, ⟨hx, h' _ _ (K.d_mem hx) (by simpa [f.map_d] using hy.2)⟩, by
      rw [sub_self]
      exact zero_mem _⟩

end FilteredComplex

namespace LocalComplex

variable {X : Type u}

/-- The complex of the elements with **the conditions over a subset** as filtration. -/
abbrev sectionComplex (F : LocalComplex.{u, v} X) (V : Set X) : FilteredComplex where
  carrier := F.A
  d := F.d
  weight := F.P V
  d_d := F.d_d
  monotone_weight _ _ _ h _ := F.mono h
  d_mem := F.d_mem

variable {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X}

/-- The map of the complexes with the conditions over a subset. -/
def Hom.sectionHom (φ : F.Hom G) (V : Set X) :
    FilteredComplex.Hom (F.sectionComplex V) (G.sectionComplex V) where
  toFun := φ.f
  map_d' := φ.f_d
  map_mem' := φ.f_mem

/-- A map that is bijective on cohomology over each open set is a local quasi-isomorphism. -/
theorem Hom.isLocalQuasiIso_of_isOpen [TopologicalSpace X] {φ : F.Hom G} {m : ℤ}
    (h : ∀ V, IsOpen V → (φ.sectionHom V).BijectiveBetween (m - 1) m) : φ.IsLocalQuasiIso m := by
  intro x N hN n c hc hdc
  have hd : -F.d c.1 ∈ F.P N (n + 1 + 1) (m - 1) := hdc.1
  obtain ⟨a, ha, b, hb, h₁, h₂⟩ := FilteredComplex.Hom.bijectiveBetween_iff.1
    (h _ (isOpen_interior (s := N))) n c.1 c.2 ⟨F.anti interior_subset hc.1,
      F.anti interior_subset (neg_mem_iff.1 hd)⟩ (G.anti interior_subset hc.2)
        (G.anti interior_subset hdc.2)
  refine ⟨interior N, interior_mem_nhds.2 hN, (a, b), ⟨?_, hb⟩, ?_, h₂⟩
  · rwa [sub_add_cancel]
  · change c.1 - -F.d a ∈ F.P _ _ _
    rwa [sub_neg_eq_add]

end LocalComplex

end FurtherNotions.DeligneWeight
