/-
Complexes with local conditions on disjoint unions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Mathlib.Data.Fintype.Order

/-!
# Complexes with local conditions on disjoint unions

Let the space `X` be the disjoint union of open subspaces `Y i`.  Complexes with local conditions on
these give one on `X`, their product.  It is exact at the points, or fine, if they are.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.product j F`: the product of the complexes `F i` along the
  maps `j i : Y i → X`.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.product j φ`: the product of maps.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.IsPointwiseExact.of_proj`: exactness at the points.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isLocalQuasiIso_product`
* `FurtherNotions.DeligneWeight.LocalComplex.isFine_product`
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' v v' w

variable {X : Type u} {ι : Type w} {Y : ι → Type u'} (j : ∀ i, Y i → X)

/-- The **product** of complexes with local conditions on the spaces `Y i`, as a complex on a space
to which they map. -/
def product (F : ∀ i, LocalComplex.{u', v} (Y i)) : LocalComplex.{u, max v w} X where
  A := ∀ i, (F i).A
  d := AddMonoidHom.mk' (fun a i => (F i).d (a i)) fun _ _ => funext fun _ => map_add _ _ _
  P V n m :=
    { carrier := {a | ∀ i, a i ∈ (F i).P (j i ⁻¹' V) n m}
      zero_mem' := fun _ => zero_mem _
      add_mem' := fun ha hb i => add_mem (ha i) (hb i)
      neg_mem' := fun ha i => neg_mem (ha i) }
  d_d a := funext fun i => (F i).d_d (a i)
  anti h _ _ _ ha i := (F i).anti (preimage_mono h) (ha i)
  mono h _ ha i := (F i).mono h (ha i)
  d_mem ha i := (F i).d_mem (ha i)
  mem_empty ha m' i := (F i).mem_empty (ha i) m'

variable {F : ∀ i, LocalComplex.{u', v} (Y i)} {G : ∀ i, LocalComplex.{u', v'} (Y i)}

/-- The product of maps. -/
def Hom.product (φ : ∀ i, (F i).Hom (G i)) :
    (LocalComplex.product j F).Hom (LocalComplex.product j G) where
  f := AddMonoidHom.mk' (fun a i => (φ i).f (a i)) fun _ _ => funext fun _ => map_add _ _ _
  f_d a := funext fun i => (φ i).f_d (a i)
  f_mem ha i := (φ i).f_mem (ha i)

/-- A finite product of complexes that are bounded below is bounded below. -/
theorem isBoundedBelow_product [Finite ι] (h : ∀ i, (F i).IsBoundedBelow) :
    (product j F).IsBoundedBelow := fun m => by
  choose k hk using fun i => h i m
  obtain ⟨l, hl⟩ := Finite.exists_ge k
  exact ⟨l, fun _ n hn _ ha i => hk i _ n (hn.trans_le (hl i)) _ (ha i)⟩

variable {j} [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]

/-- Let `X` be the disjoint union of the spaces `Y i`.  A complex on `X` whose conditions are those
of complexes on the `Y i` is exact at the points if they are. -/
theorem IsPointwiseExact.of_proj (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) {K : LocalComplex.{u, v} X} {L : ∀ i, LocalComplex.{u', v'} (Y i)}
    (π : ∀ i, K.A →+ (L i).A) (hd : ∀ i a, π i (K.d a) = (L i).d (π i a))
    (hP : ∀ {V n m a}, a ∈ K.P V n m ↔ ∀ i, π i a ∈ (L i).P (j i ⁻¹' V) n m)
    (hπ : ∀ i c, ∃ a, π i a = c ∧ ∀ i', i' ≠ i → π i' a = 0) {m : ℤ}
    (h : ∀ i, (L i).IsPointwiseExact m) : K.IsPointwiseExact m := by
  intro x N hN n a ha hda
  obtain ⟨i, y, rfl⟩ := hs x
  have hji : IsOpenEmbedding (j i) := hj.comp .sigmaMk
  obtain ⟨N', hN', c, hc, hac⟩ := h i y (j i ⁻¹' N) (hji.continuous.continuousAt hN) n (π i a)
    (hP.1 ha i) (hd i a ▸ hP.1 hda i)
  obtain ⟨b, rfl, hb⟩ := hπ i c
  have hi : j i ⁻¹' (j i '' N' ∩ N) ⊆ N' := fun z ⟨⟨w, hw, hwz⟩, _⟩ => hji.injective hwz ▸ hw
  have hne {i'} (h : i' ≠ i) : j i' ⁻¹' (j i '' N' ∩ N) = ∅ :=
    eq_empty_of_forall_notMem fun z ⟨⟨w, _, hwz⟩, _⟩ => h (congrArg Sigma.fst
      (hj.injective (a₁ := ⟨i', z⟩) (a₂ := ⟨i, w⟩) hwz.symm))
  refine ⟨j i '' N' ∩ N, Filter.inter_mem (hji.isOpenMap.image_mem_nhds hN') hN, b,
    hP.2 fun i' => ?_, hP.2 fun i' => ?_⟩
  · rcases eq_or_ne i' i with rfl | h
    · exact (L i').anti hi hc
    · rw [hb i' h]
      exact zero_mem _
  · rw [map_sub, hd]
    rcases eq_or_ne i' i with rfl | h
    · exact (L i').anti hi hac
    · rw [hb i' h, map_zero, sub_zero]
      have := hP.1 (K.anti (inter_subset_right (s := j i '' N')) ha) i'
      rw [hne h] at this ⊢
      exact (L i').mem_empty this _

/-- The product of local quasi-isomorphisms is a local quasi-isomorphism. -/
theorem Hom.isLocalQuasiIso_product (hj : IsOpenEmbedding fun y : Σ i, Y i => j y.1 y.2)
    (hs : ∀ x, ∃ i y, j i y = x) {φ : ∀ i, (F i).Hom (G i)} {m : ℤ}
    (h : ∀ i, (φ i).IsLocalQuasiIso m) : (Hom.product j φ).IsLocalQuasiIso m := by
  classical
  refine IsPointwiseExact.of_proj hj hs (K := (Hom.product j φ).cone) (L := fun i => (φ i).cone)
    (fun i => (Pi.evalAddMonoidHom _ i).prodMap (Pi.evalAddMonoidHom _ i)) (fun _ _ => rfl)
    forall_and.symm (fun i c => ⟨(Pi.single i c.1, Pi.single i c.2), ?_, fun i' hi' => ?_⟩) h
  · exact Prod.ext (Pi.single_eq_same (M := fun i => (F i).A) i c.1)
      (Pi.single_eq_same (M := fun i => (G i).A) i c.2)
  · exact Prod.ext (Pi.single_eq_of_ne (M := fun i => (F i).A) hi' c.1)
      (Pi.single_eq_of_ne (M := fun i => (G i).A) hi' c.2)

/-- A product of fine complexes is fine. -/
theorem isFine_product (hj : ∀ i, Continuous (j i)) (h : ∀ i, (F i).IsFine) :
    (product j F).IsFine := by
  intro N hN
  choose s hs hsP using fun i => h i (fun y => j i ⁻¹' N (j i y)) fun y =>
    (hj i).continuousAt (hN _)
  exact ⟨AddMonoidHom.mk' (fun a i => s i fun y => a (j i y) i) fun a b => funext fun i =>
    map_add (s i) _ _, fun a => funext fun i => hs i (a i), fun V hV n m a ha i =>
      hsP i _ (hV.preimage (hj i)) n m _ fun y => ha (j i y) i⟩

end FurtherNotions.DeligneWeight.LocalComplex
