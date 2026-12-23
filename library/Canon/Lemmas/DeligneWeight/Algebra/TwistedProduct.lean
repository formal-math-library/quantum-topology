/-
Complexes with weight filtrations whose graded pieces are products.
-/
import Canon.Lemmas.DeligneWeight.Algebra.Hodge
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Order

/-!
# Twisted products of complexes with weight filtrations

The total complex of a hypercovering consists of complexes on its levels.  The maps from one level
to the next lower the weight, so the graded pieces are products.  The same is true of the cone of a
map of such complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.TwistedProduct K P s`: the complex `K` is a product of
  the complexes `P i` in the columns `s i`, up to a part of the differential that lowers the weight.

* `FurtherNotions.DeligneWeight.FilteredComplex.SpectralEquiv.IsProduct`: an isomorphism of the spectral
  sequences of twisted products is given on the components.
* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeFiltration.ofProduct`: the Hodge filtration of a
  twisted product.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.TwistedProduct.isQuasiIso`: a map of twisted products is
  a quasi-isomorphism if its components are.
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u u' u'' v v' v'' w

/-- The complex `K` is a **twisted product** of the complexes `P i`.  The elements of `P i` of
degree `n - s i` and weight at most `m + s i` have in it degree `n` and weight at most `m`, and the
differential differs from those of the `P i`, up to signs, by a map that lowers the weight. -/
structure TwistedProduct (K : FilteredComplex.{u}) {ι : Type w} (P : ι → FilteredComplex.{v})
    (s : ι → ℤ) where
  /-- The components of an element. -/
  proj : ∀ i, K →+ P i
  exists_proj_eq : ∀ x : (∀ i, P i), ∃ y, ∀ i, proj i y = x i
  mem_weight_iff : ∀ {n m x}, x ∈ K.weight n m ↔ ∀ i, proj i x ∈ (P i).weight (n - s i) (m + s i)
  /-- The signs of the differentials. -/
  sign : ι → ℤˣ
  proj_d : ∀ {n m x}, x ∈ K.weight n m → ∀ i,
    proj i (K.d x) - sign i • (P i).d (proj i x) ∈ (P i).weight (n + 1 - s i) (m - 1 + s i)

/-- A sign does not change the elements of a subgroup. -/
theorem units_smul_mem_iff {G : Type*} [AddCommGroup G] {H : AddSubgroup G} (ε : ℤˣ) {x : G} :
    ε • x ∈ H ↔ x ∈ H := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- An additive map commutes with signs. -/
theorem map_units_smul {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (ε : ℤˣ)
    (x : G) : f (ε • x) = ε • f x := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

namespace TwistedProduct

variable {K : FilteredComplex.{u}} {ι : Type w} {P : ι → FilteredComplex.{v}} {s : ι → ℤ}
  (T : TwistedProduct K P s) {n m : ℤ} {x : K}

include T

/-- A component of the differential drops by one weight if the differential of the component does
so. -/
theorem proj_d_mem_iff (hx : x ∈ K.weight n m) (i : ι) :
    T.proj i (K.d x) ∈ (P i).weight (n + 1 - s i) (m - 1 + s i) ↔
      (P i).d (T.proj i x) ∈ (P i).weight (n - s i + 1) (m + s i - 1) := by
  have h := T.proj_d hx i
  rw [← units_smul_mem_iff (T.sign i) (x := (P i).d _), show n - s i + 1 = n + 1 - s i by omega,
    show m + s i - 1 = m - 1 + s i by omega]
  exact ⟨fun h' => by simpa using sub_mem h' h, fun h' => by simpa using add_mem h h'⟩

/-- An element is a cocycle of a graded piece if and only if its components are cocycles. -/
theorem mem_cocycles_iff : x ∈ K.cocycles n m (m - 1) ↔
    ∀ i, T.proj i x ∈ (P i).cocycles (n - s i) (m + s i) (m + s i - 1) := by
  constructor
  · exact fun h i => mem_cocycles.2 ⟨T.mem_weight_iff.1 h.1 i,
      (T.proj_d_mem_iff h.1 i).1 (T.mem_weight_iff.1 h.2 i)⟩
  · intro h
    have hx : x ∈ K.weight n m := T.mem_weight_iff.2 fun i => (h i).1
    exact ⟨hx, T.mem_weight_iff.2 fun i => (T.proj_d_mem_iff hx i).2 (h i).2⟩

/-- An element is a differential up to weight `m - 1` if its components are. -/
theorem sub_d_mem_iff {y : K} (hy : y ∈ K.weight n m) : x - K.d y ∈ K.weight (n + 1) (m - 1) ↔
    ∀ i, T.proj i x - (P i).d (T.sign i • T.proj i y) ∈
      (P i).weight (n + 1 - s i) (m + s i - 1) := by
  rw [T.mem_weight_iff]
  refine forall_congr' fun i => ?_
  have h := T.proj_d hy i
  rw [show m + s i - 1 = m - 1 + s i by omega, map_sub, map_units_smul]
  exact ⟨fun h' => by simpa using add_mem h' h, fun h' => by simpa using sub_mem h' h⟩

/-- An element is a coboundary of a graded piece if and only if its components are coboundaries. -/
theorem mem_coboundaries_iff : x ∈ K.coboundaries n m (m - 1) ↔
    ∀ i, T.proj i x ∈ (P i).coboundaries (n - s i) (m + s i) (m + s i - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro h i
    obtain ⟨y, hy, h⟩ := mem_coboundaries.1 h
    rw [add_sub_cancel_right] at hy
    refine mem_coboundaries.2 ⟨_, (units_smul_mem_iff _).2 ?_, (T.sub_d_mem_iff hy).1 h i⟩
    rw [show n + 1 - s i - 1 = n - s i by omega]
    exact T.mem_weight_iff.1 hy i
  · intro h
    choose y hy h using fun i => mem_coboundaries.1 (h i)
    obtain ⟨z, hz⟩ := T.exists_proj_eq fun i => T.sign i • y i
    have hz' : z ∈ K.weight n m := T.mem_weight_iff.2 fun i => by
      rw [hz, units_smul_mem_iff, show n - s i = n + 1 - s i - 1 by omega]
      exact hy i
    refine mem_coboundaries.2
      ⟨z, by rwa [add_sub_cancel_right], (T.sub_d_mem_iff hz').2 fun i => ?_⟩
    rw [hz]
    rcases Int.units_eq_one_or (T.sign i) with h' | h' <;> simpa [h'] using h i

omit T in
/-- A map of twisted products is a quasi-isomorphism if its components are. -/
theorem isQuasiIso {L : FilteredComplex.{u'}} {Q : ι → FilteredComplex.{v'}}
    (T : TwistedProduct K P s) (T' : TwistedProduct L Q s) (f : Hom K L)
    (g : ∀ i, Hom (P i) (Q i)) (hfg : ∀ x i, T'.proj i (f x) = g i (T.proj i x))
    (hg : ∀ i, (g i).IsQuasiIso) : f.IsQuasiIso := fun m =>
  { mem_coboundaries := fun n x hx h => T.mem_coboundaries_iff.2 fun i =>
      (hg i (m + s i)).mem_coboundaries _ _ (T.mem_cocycles_iff.1 hx i) <| by
        rw [← hfg]
        exact T'.mem_coboundaries_iff.1 h i
    exists_lift := fun n y hy => by
      choose x hx h using fun i =>
        (hg i (m + s i)).exists_lift _ _ (T'.mem_cocycles_iff.1 hy i)
      obtain ⟨z, hz⟩ := T.exists_proj_eq x
      refine ⟨z, T.mem_cocycles_iff.2 fun i => ?_, T'.mem_coboundaries_iff.2 fun i => ?_⟩
      · rw [hz]
        exact hx i
      · rw [map_sub, hfg, hz]
        exact h i }

end TwistedProduct

variable {ι : Type w} {s : ι → ℤ} {K : FilteredComplex.{u}} {P : ι → FilteredComplex.{v}}
  {L : FilteredComplex.{u'}} {Q : ι → FilteredComplex.{v'}}

/-- An isomorphism of the spectral sequences of twisted products **is the product** of the given
isomorphisms of their components. -/
def SpectralEquiv.IsProduct (S : SpectralEquiv K L) (T : TwistedProduct K P s)
    (T' : TwistedProduct L Q s) (R : ∀ i, SpectralEquiv (P i) (Q i)) : Prop :=
  ∀ n m x y, (x, y) ∈ S.rel n m ↔
    ∀ i, (T.proj i x, T'.proj i y) ∈ (R i).rel (n - s i) (m + s i)

namespace SpectralEquiv

variable {T : TwistedProduct K P s} {T' : TwistedProduct L Q s} {S : SpectralEquiv K L}
  {R : ∀ i, SpectralEquiv (P i) (Q i)}

/-- The inverse of a product of isomorphisms is the product of the inverses. -/
theorem IsProduct.symm (h : S.IsProduct T T' R) : S.symm.IsProduct T' T fun i => (R i).symm :=
  fun n m x y => h n m y x

/-- The composite of products of isomorphisms is the product of the composites. -/
theorem IsProduct.trans {M : FilteredComplex.{u''}} {O : ι → FilteredComplex.{v''}}
    {T'' : TwistedProduct M O s} {S' : SpectralEquiv L M} {R' : ∀ i, SpectralEquiv (Q i) (O i)}
    (h : S.IsProduct T T' R) (h' : S'.IsProduct T' T'' R') :
    (S.trans S').IsProduct T T'' fun i => (R i).trans (R' i) := by
  intro n m x z
  constructor
  · rintro ⟨y, hxy, hyz⟩ i
    exact ⟨T'.proj i y, (h n m x y).1 hxy i, (h' n m y z).1 hyz i⟩
  · intro hxz
    choose y hxy hyz using hxz
    obtain ⟨y, hy⟩ := T'.exists_proj_eq y
    exact ⟨y, (h n m x y).2 fun i => by simpa [hy] using hxy i,
      (h' n m y z).2 fun i => by simpa [hy] using hyz i⟩

/-- The isomorphism that a quasi-isomorphism of twisted products gives is the product of those that
its components give. -/
theorem isProduct_ofHom (T : TwistedProduct K P s) (T' : TwistedProduct L Q s) {f : Hom K L}
    {g : ∀ i, Hom (P i) (Q i)} (hfg : ∀ x i, T'.proj i (f x) = g i (T.proj i x))
    (hf : f.IsQuasiIso) (hg : ∀ i, (g i).IsQuasiIso) :
    (ofHom f hf).IsProduct T T' fun i => ofHom (g i) (hg i) := by
  intro n m x y
  refine mem_graph.trans ?_
  rw [T.mem_cocycles_iff, T'.mem_coboundaries_iff, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [map_sub, hfg]
  exact mem_graph.symm

end SpectralEquiv

/-- Hodge filtrations of the components give one of a twisted product, if its differential respects
them. -/
def HodgeFiltration.ofProduct [Finite ι] (T : TwistedProduct K P s) {S : SpectralEquiv K K}
    {R : ∀ i, SpectralEquiv (P i) (P i)} (hS : S.IsProduct T T R) (H : ∀ i, HodgeFiltration (R i))
    (hd : ∀ a x, (∀ i, T.proj i x ∈ (H i).F a) → ∀ i, T.proj i (K.d x) ∈ (H i).F a) :
    HodgeFiltration S where
  F a := ⨅ i, ((H i).F a).comap (T.proj i)
  antitone_F a b h := iInf_mono fun i => AddSubgroup.comap_mono ((H i).antitone_F h)
  d_mem_F {a x} hx := AddSubgroup.mem_iInf.2 (hd a x (AddSubgroup.mem_iInf.1 hx))
  exists_weight_le n m := by
    choose a ha using fun i => (H i).exists_weight_le (n - s i) (m + s i)
    obtain ⟨b, hb⟩ := Finite.exists_ge a
    exact ⟨b, fun x hx => AddSubgroup.mem_iInf.2 fun i =>
      (H i).antitone_F (hb i) (ha i (T.mem_weight_iff.1 hx i))⟩
  exists_d_eq {a n m x} hx hx' := by
    choose y hy hxy using fun i =>
      (H i).exists_d_eq (n := n - s i) (AddSubgroup.mem_iInf.1 hx i) <| by
        rw [← add_sub_right_comm]
        exact T.mem_coboundaries_iff.1 hx' i
    obtain ⟨z, hz⟩ := T.exists_proj_eq fun i => T.sign i • y i
    have hz' : z ∈ K.weight n m := T.mem_weight_iff.2 fun i => by
      rw [hz, units_smul_mem_iff]
      exact (hy i).2
    refine ⟨z, ⟨AddSubgroup.mem_iInf.2 fun i => ?_, hz'⟩, (T.sub_d_mem_iff hz').2 fun i => ?_⟩
    · rw [AddSubgroup.mem_comap, hz, units_smul_mem_iff]
      exact (hy i).1
    · have := hxy i
      rw [← add_sub_right_comm] at this
      rw [hz]
      rcases Int.units_eq_one_or (T.sign i) with h' | h' <;> simpa [h'] using this
  exists_rel {a b n m x} hab hx := by
    choose y hy z hz hyz using fun i => (H i).exists_rel (a := a) (b := b) (by omega)
      (T.mem_cocycles_iff.1 hx i)
    obtain ⟨y', hy'⟩ := T.exists_proj_eq y
    obtain ⟨z', hz'⟩ := T.exists_proj_eq z
    refine ⟨y', ⟨AddSubgroup.mem_iInf.2 fun i => ?_, T.mem_cocycles_iff.2 fun i => ?_⟩,
      z', ⟨AddSubgroup.mem_iInf.2 fun i => ?_, T.mem_cocycles_iff.2 fun i => ?_⟩,
      (hS ..).2 fun i => ?_⟩
    · rw [AddSubgroup.mem_comap, hy']
      exact (hy i).1
    · rw [hy']
      exact (hy i).2
    · rw [AddSubgroup.mem_comap, hz']
      exact (hz i).1
    · rw [hz']
      exact (hz i).2
    · rw [map_sub, hy', hz']
      exact hyz i
  mem_coboundaries_of_rel {a b n m x y} hab hx hy hxy := T.mem_coboundaries_iff.2 fun i =>
    (H i).mem_coboundaries_of_rel (a := a) (b := b) (by omega)
      ⟨AddSubgroup.mem_iInf.1 hx.1 i, T.mem_cocycles_iff.1 hx.2 i⟩
      ⟨AddSubgroup.mem_iInf.1 hy.1 i, T.mem_cocycles_iff.1 hy.2 i⟩ ((hS ..).1 hxy i)

end FurtherNotions.DeligneWeight.FilteredComplex
