/-
The constants on a disjoint union.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Constants
import Canon.Lemmas.DeligneWeight.Comparison.DirectImage
import Canon.Lemmas.DeligneWeight.Comparison.Product
import Mathlib.Topology.LocalAtTarget

/-!
# The constants on a disjoint union

Let the space `X` be the disjoint union of open subspaces `Y i`, and `C` a subset of `X`.  Maps from
the constants on the parts of `C` to complexes on the `Y i` give a map from the constants on `C` to
the product of these complexes.  It is a local quasi-isomorphism if the maps are.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.diagonal`: the map to the product.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isLocalQuasiIso_diagonal`
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v v' w

variable {X : Type u} {ι : Type w} {Y : ι → Type u'} {j : ∀ i, Y i → X} {C : Set X} {G : Type v}
  [AddCommGroup G] {F : ∀ i, LocalComplex.{u', v'} (Y i)}

/-- The conditions of a product on the subset `C`. -/
theorem mem_restrict_product {V : Set C} {n m : ℤ} {a : ∀ i, (F i).A} :
    a ∈ ((product j F).restrict C).P V n m ↔
      ∀ i, a i ∈ ((F i).restrict (j i ⁻¹' C)).P (C.restrictPreimage (j i) ⁻¹' V) n m := by
  refine forall_congr' fun i => ?_
  have h : Subtype.val '' (C.restrictPreimage (j i) ⁻¹' V) = j i ⁻¹' (Subtype.val '' V) := by
    ext y
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, congrArg (j i) h⟩, fun ⟨x, hx, h⟩ => ?_⟩
    have hy : j i y ∈ C := h ▸ x.2
    obtain rfl : x = ⟨j i y, hy⟩ := Subtype.ext h
    exact ⟨⟨y, hy⟩, hx, rfl⟩
  change _ ↔ a i ∈ (F i).P (Subtype.val '' (C.restrictPreimage (j i) ⁻¹' V)) n m
  rw [h]

/-- The constants on a part of `C`. -/
theorem mem_constants_preimage {V : Set C} {n m : ℤ} {g : G} (h : g ∈ (constants C G).P V n m)
    (i : ι) : g ∈ (constants (j i ⁻¹' C) G).P (C.restrictPreimage (j i) ⁻¹' V) n m :=
  mem_constants.2 ⟨(mem_constants.1 h).1, fun hm ⟨_, hy⟩ => (mem_constants.1 h).2 hm ⟨_, hy⟩⟩

variable (φ : ∀ i, (constants (j i ⁻¹' C) G).Hom ((F i).restrict (j i ⁻¹' C)))

/-- The map from the constants on `C` to a product of complexes with local conditions, given by maps
from the constants on the parts of `C`. -/
def Hom.diagonal : (constants C G).Hom ((LocalComplex.product j F).restrict C) where
  f := AddMonoidHom.mk' (fun g i => (φ i).f g) fun _ _ => funext fun _ => map_add _ _ _
  f_d g := funext fun i => (φ i).f_d g
  f_mem hg := mem_restrict_product.2 fun i => (φ i).f_mem (mem_constants_preimage hg i)

variable {φ} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)] {m : ℤ}

/-- The map to the product is a local quasi-isomorphism if the given maps are. -/
theorem Hom.isLocalQuasiIso_diagonal (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) (h : ∀ i, (φ i).IsLocalQuasiIso m) :
    (Hom.diagonal φ).IsLocalQuasiIso m := by
  classical
  rintro ⟨x, hx⟩ N hN n ⟨g, a⟩ ⟨hg, ha⟩ ⟨hdg, hda⟩
  obtain ⟨i, y, rfl⟩ := hs x
  have hji : IsOpenEmbedding (C.restrictPreimage (j i)) :=
    (hj.comp .sigmaMk).restrictPreimage C
  obtain ⟨N', hN', ⟨g', b⟩, ⟨hg', hb⟩, h1, h2⟩ := h i ⟨y, hx⟩ (C.restrictPreimage (j i) ⁻¹' N)
    (hji.continuous.continuousAt hN) n (g, a i)
    ⟨mem_constants_preimage hg i, mem_restrict_product.1 ha i⟩
    ⟨mem_constants_preimage hdg i, mem_restrict_product.1 hda i⟩
  have hV : C.restrictPreimage (j i) '' N' ∩ N ∈ 𝓝 (⟨j i y, hx⟩ : C) :=
    Filter.inter_mem (hji.isOpenMap.image_mem_nhds hN') hN
  have hmem {g : G} {n m : ℤ} (h : g ∈ (constants (j i ⁻¹' C) G).P N' n m) :
      g ∈ (constants C G).P (C.restrictPreimage (j i) '' N' ∩ N) n m :=
    mem_constants.2 ⟨(mem_constants.1 h).1, fun hm ⟨_, ⟨z, hz, _⟩, _⟩ =>
      (mem_constants.1 h).2 hm ⟨z, hz⟩⟩
  have hi : C.restrictPreimage (j i) ⁻¹' (C.restrictPreimage (j i) '' N' ∩ N) ⊆ N' :=
    fun z ⟨⟨w, hw, hwz⟩, _⟩ => hji.injective hwz ▸ hw
  have hne {i' : ι} (h : i' ≠ i) :
      C.restrictPreimage (j i') ⁻¹' (C.restrictPreimage (j i) '' N' ∩ N) = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨⟨w, _, hwz⟩, _⟩ => h (congrArg Sigma.fst
      (hj.injective (a₁ := ⟨i', z.1⟩) (a₂ := ⟨i, w.1⟩) (congrArg Subtype.val hwz).symm))
  obtain ⟨c, rfl, hc⟩ : ∃ c : ∀ i, (F i).A, c i = b ∧ ∀ i' ≠ i, c i' = 0 :=
    ⟨_, Pi.single_eq_same (M := fun i => (F i).A) i b, fun _ h => Pi.single_eq_of_ne h _⟩
  refine ⟨_, hV, (g', c), ⟨hmem hg', mem_restrict_product.2 fun i' => ?_⟩, hmem h1,
    mem_restrict_product.2 fun i' => ?_⟩ <;> rcases eq_or_ne i' i with rfl | h
  · exact ((F i').restrict _).anti hi hb
  · change c i' ∈ _
    rw [hc i' h]
    exact zero_mem _
  · exact ((F i').restrict _).anti hi h2
  · change a i' - ((φ i').f g' + (F i').d (c i')) ∈ _
    have h3 := (φ i').f_mem (mem_constants_preimage (hmem hg') i')
    rw [sub_add_cancel] at h3
    rw [hc i' h, map_zero, add_zero]
    rw [hne h] at h3 ⊢
    exact ((F i').restrict _).mem_empty (sub_mem (((F i').restrict (j i' ⁻¹' C)).anti
      (empty_subset _) (mem_restrict_product.1 ha i')) h3) _

end FurtherNotions.DeligneWeight.LocalComplex
