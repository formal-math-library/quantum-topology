/-
Lemmas only: slope one over the corner from slope one over the layers.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Devissage
import Canon.FoamCategories.Webster.Proofs.OneRed.Juxtaposition
import Mathlib.Data.Finsupp.Antidiagonal

/-!
# Resolutions over the corner from resolutions over the layers

The triples whose rightmost strand is black lie in the layers with a strand on the right, so the
corner is glued from them.

## Main results

* `FloerLinks.Webster.OneRed.hasCornerResolutions_of_hasLayerResolutions`
-/

noncomputable section

universe u v

open CategoryTheory
open scoped Classical TensorProduct

attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- The splittings of the black strands with a strand on the right of the red one. -/
abbrev Split : Type u :=
  {p : (I →₀ ℕ) × (I →₀ ℕ) // p ∈ (Finset.HasAntidiagonal.antidiagonal ν).filter fun p => p.2 ≠ 0}

variable {ν}

/-- The two parts of a splitting make up the black strands. -/
lemma Split.add_eq (p : Split ν) : p.1.1 + p.1.2 = ν :=
  Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_filter.1 p.2).1

/-- The idempotent of the triples ending black absorbs those of such triples. -/
lemma endsBlack_mul_e {w : Triple ν 1} (hw : w.1.getLast? ≠ some none) :
    endsBlack P lam ν * StendhalAlgebra.e P lam w = StendhalAlgebra.e P lam w ∧
      StendhalAlgebra.e P lam w * endsBlack P lam ν = StendhalAlgebra.e P lam w := by
  rw [endsBlack, Finset.sum_mul, Finset.mul_sum]
  constructor <;> rw [Finset.sum_eq_single w]
  all_goals first
    | exact StendhalAlgebra.e_mul_self P lam w
    | exact fun z _ hz => StendhalAlgebra.e_mul_of_ne P lam hz
    | exact fun z _ hz => StendhalAlgebra.e_mul_of_ne P lam hz.symm
    | exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩) h

/-- Juxtaposition with a strand on the right lies in the corner. -/
lemma endsBlack_mul_juxtaposeRight {ν₀ ν₁ : I →₀ ℕ} (hν₁ : ν₁ ≠ 0)
    (z : LayerRing P lam ν₀ ν₁) :
    endsBlack P lam (ν₀ + ν₁) * juxtaposeRight P lam ν₀ ν₁ z *
      endsBlack P lam (ν₀ + ν₁) = juxtaposeRight P lam ν₀ ν₁ z := by
  have h : endsBlack P lam (ν₀ + ν₁) * juxtaposeRight P lam ν₀ ν₁ 1 =
        juxtaposeRight P lam ν₀ ν₁ 1 ∧
      juxtaposeRight P lam ν₀ ν₁ 1 * endsBlack P lam (ν₀ + ν₁) =
        juxtaposeRight P lam ν₀ ν₁ 1 := by
    have hlast : ∀ (a : Triple ν₀ 1) (t : KLR.Seq ν₁),
        (appendTriple ν₀ ν₁ a t).1.getLast? ≠ some none := fun a t => by
      have hne : t.1 ≠ [] := fun h0 => hν₁ (Function.LeftInverse.injective
        Finsupp.toMultiset_toFinsupp (by rw [← t.2, h0, map_zero]; rfl))
      show (a.1 ++ t.1.map some).getLast? ≠ some none
      rw [List.getLast?_append_of_ne_nil _ (by simpa using hne), List.getLast?_map]
      rcases t.1.getLast? with _ | i <;> simp
    rw [Algebra.TensorProduct.one_def, ← StendhalAlgebra.sum_e P lam, ← KLR.sum_e P (ν := ν₁)]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, juxtaposeRight_e,
      Finset.sum_mul, Finset.mul_sum (a := endsBlack P lam _), endsBlack_mul_e P lam (hlast _ _),
      and_self]
  calc _ = endsBlack P lam (ν₀ + ν₁) * juxtaposeRight P lam ν₀ ν₁ (1 * z * 1) *
        endsBlack P lam (ν₀ + ν₁) := by rw [one_mul, mul_one]
    _ = _ := by
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h.1, mul_assoc, h.2, ← map_mul, ← map_mul,
        one_mul, mul_one]

/-- Juxtaposition with a strand on the right, into the corner. -/
def juxtaposeCorner {ν₀ ν₁ : I →₀ ℕ} (hν₁ : ν₁ ≠ 0) :
    LayerRing P lam ν₀ ν₁ →ₙ+* CornerRing P lam (ν₀ + ν₁) where
  toFun z := IsIdempotentElem.Corner.mk' (isIdempotentElem_endsBlack P lam (ν₀ + ν₁))
    (juxtaposeRight P lam ν₀ ν₁ z)
  map_zero' := IsIdempotentElem.Corner.val_injective (by
    rw [IsIdempotentElem.Corner.val_mk', endsBlack_mul_juxtaposeRight P lam hν₁, map_zero,
      IsIdempotentElem.Corner.val_zero])
  map_add' a b := IsIdempotentElem.Corner.val_injective (by
    rw [IsIdempotentElem.Corner.val_add, IsIdempotentElem.Corner.val_mk',
      IsIdempotentElem.Corner.val_mk', IsIdempotentElem.Corner.val_mk',
      endsBlack_mul_juxtaposeRight P lam hν₁, endsBlack_mul_juxtaposeRight P lam hν₁,
      endsBlack_mul_juxtaposeRight P lam hν₁, map_add])
  map_mul' a b := IsIdempotentElem.Corner.val_injective (by
    rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_mk',
      IsIdempotentElem.Corner.val_mk', IsIdempotentElem.Corner.val_mk',
      endsBlack_mul_juxtaposeRight P lam hν₁, endsBlack_mul_juxtaposeRight P lam hν₁,
      endsBlack_mul_juxtaposeRight P lam hν₁, map_mul])

/-- Juxtaposition into the corner. -/
def cornerJuxtapose (p : Split ν) :
    LayerRing P lam p.1.1 p.1.2 →ₙ+* CornerRing P lam ν :=
  cast (congrArg (fun μ => LayerRing P lam p.1.1 p.1.2 →ₙ+* CornerRing P lam μ) p.add_eq)
    (juxtaposeCorner P lam (Finset.mem_filter.1 p.2).2)

variable (ν) in
/-- A triple lies in the layer of a splitting. -/
def InLayer (p : Split ν) (w : Triple ν 1) : Prop :=
  ∃ (z : Triple p.1.1 1) (t : KLR.Seq p.1.2), z.1.getLast? = some none ∧
    w.1 = z.1 ++ t.1.map some

/-- The idempotent of a triple ending black, as an element of the corner. -/
def cornerIdem (w : Triple ν 1) : CornerRing P lam ν :=
  IsIdempotentElem.Corner.mk' (isIdempotentElem_endsBlack P lam ν) (StendhalAlgebra.e P lam w)

/-- The value in the algebra. -/
lemma val_cornerIdem {w : Triple ν 1} (hw : w.1.getLast? ≠ some none) :
    (cornerIdem P lam w).val = StendhalAlgebra.e P lam w := by
  show endsBlack P lam ν * StendhalAlgebra.e P lam w * endsBlack P lam ν = _
  rw [(endsBlack_mul_e P lam hw).1, (endsBlack_mul_e P lam hw).2]

/-- The tail of a juxtaposition is at least the part on the right. -/
lemma le_tailLength_appendTriple {ν₀ ν₁ : I →₀ ℕ} (z : Triple ν₀ 1) (t : KLR.Seq ν₁) :
    KLR.size ν₁ ≤ tailLength (appendTriple ν₀ ν₁ z t).1 ∧
      (z.1.getLast? ≠ some none → KLR.size ν₁ < tailLength (appendTriple ν₀ ν₁ z t).1) := by
  show _ ≤ tailLength (z.1 ++ t.1.map some) ∧ (_ → _ < tailLength (z.1 ++ t.1.map some))
  rw [tailLength_append_map_some, t.length_eq]
  refine ⟨Nat.le_add_right _ _, fun hz => ?_⟩
  obtain ⟨l, a, hl⟩ := List.eq_nil_or_concat z.1 |>.resolve_left fun h => by
    have := z.length_eq
    rw [h, List.length_nil] at this
    omega
  obtain _ | i := a
  · exact absurd (by rw [hl, List.concat_eq_append, List.getLast?_append]; rfl) hz
  · rw [hl, List.concat_eq_append, show [some i] = ([i].map some : List (Option I)) from rfl,
      tailLength_append_map_some]
    simp

/-- Every triple ending black lies in a layer, given by its black tail. -/
lemma exists_inLayer {w : Triple ν 1} (hw : w.1.getLast? ≠ some none) :
    ∃ p : Split ν, InLayer ν p w ∧ KLR.size p.1.2 = tailLength w.1 := by
  have hmem : (none : Option I) ∈ w.1 := by
    rw [← Multiset.mem_coe, w.2]
    simp
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, w.1.reverse = A ++ none :: B ∧ none ∉ A :=
    List.eq_append_cons_of_mem (List.mem_reverse.2 hmem)
  obtain ⟨t, ht⟩ : ∃ t : List I, A.reverse = t.map some := by
    obtain ⟨t, h⟩ : A.reverse ∈ Set.range (List.map (some : I → Option I)) := by
      rw [Set.range_list_map]
      rintro (_ | i) hi
      · exact absurd (List.mem_reverse.1 hi) hA
      · exact ⟨i, rfl⟩
    exact ⟨t, h.symm⟩
  set L := B.reverse ++ [none]
  have hw' : w.1 = L ++ t.map some := by
    rw [← ht, ← w.1.reverse_reverse, hAB]
    simp [L]
  have hL : ((L.filterMap id : List I) : Multiset I) + (t : Multiset I) =
      Finsupp.toMultiset ν := by
    have := congrArg (Multiset.filterMap id) w.2
    rw [hw'] at this
    simp [List.filterMap_append, Multiset.filterMap_add, Multiset.filterMap_map] at this ⊢
    rw [this, add_eq_left]
    exact Multiset.filterMap_cons_none none 0 rfl
  let ν₀ : I →₀ ℕ := Multiset.toFinsupp ((L.filterMap id : List I) : Multiset I)
  let ν₁ : I →₀ ℕ := Multiset.toFinsupp (t : Multiset I)
  have ht1 : ((t : List I) : Multiset I) = Finsupp.toMultiset ν₁ :=
    (Multiset.toFinsupp_toMultiset _).symm
  have hL1 : (L : Multiset (Option I)) = (Finsupp.toMultiset ν₀).map some +
      Multiset.replicate 1 none := by
    rw [Multiset.toFinsupp_toMultiset]
    have h := w.2
    rw [hw', ← Multiset.coe_add, ← hL, Multiset.map_add, Multiset.map_coe, Multiset.map_coe,
      add_right_comm] at h
    exact add_right_cancel h
  have hp : (ν₀, ν₁) ∈ (Finset.HasAntidiagonal.antidiagonal ν).filter fun p => p.2 ≠ 0 := by
    refine Finset.mem_filter.2 ⟨Finset.HasAntidiagonal.mem_antidiagonal.2 ?_, fun h0 => hw ?_⟩
    · exact Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
        (by rw [map_add, Multiset.toFinsupp_toMultiset, Multiset.toFinsupp_toMultiset, hL])
    · have : t = [] := by
        have h1 : ν₁ = 0 := h0
        rw [h1, map_zero, Multiset.coe_eq_zero] at ht1
        exact ht1
      simp [hw', this, L]
  refine ⟨⟨(ν₀, ν₁), hp⟩, ⟨⟨L, hL1⟩, ⟨t, ht1⟩, by simp [L], hw'⟩, ?_⟩
  rw [hw', tailLength_append_map_some, show L = B.reverse ++ none :: ([] : List I).map some from
    rfl, tailLength_append_none]
  simp [KLR.size, ← ht1, ν₁]

/-- A triple lies in at most one layer of each rank. -/
lemma eq_of_inLayer {p p' : Split ν} {w : Triple ν 1} (hp : InLayer ν p w)
    {z : Triple p'.1.1 1} {t : KLR.Seq p'.1.2} (hw : w.1 = z.1 ++ t.1.map some)
    (hsize : KLR.size p'.1.2 = KLR.size p.1.2) : p' = p := by
  obtain ⟨z₀, t₀, -, hw₀⟩ := hp
  obtain ⟨-, ht⟩ := List.append_inj' (hw₀.symm.trans hw)
    (by simp [t.length_eq, t₀.length_eq, hsize])
  have h2 : p'.1.2 = p.1.2 := Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
    (by rw [← t.2, ← t₀.2, List.map_injective_iff.2 (Option.some_injective I) ht])
  have h3 : p'.1.1 + p'.1.2 = p.1.1 + p.1.2 := p'.add_eq.trans p.add_eq.symm
  rw [h2] at h3
  exact Subtype.ext (Prod.ext (add_right_cancel h3) h2)

/-- Juxtaposition into the corner keeps degrees and scalars, splits on the right, and meets the
triples with enough black strands on the right in juxtapositions. -/
lemma cornerJuxtapose_spec (p : Split ν) :
    (∀ n, ∀ a ∈ layerDegree P lam p.1.1 p.1.2 n,
      cornerJuxtapose P lam p a ∈ cornerDegree P lam ν n) ∧
    (∀ (r : k) a, cornerJuxtapose P lam p (r • a) = r • cornerJuxtapose P lam p a) ∧
    (∃ (ι : Type u) (_ : Fintype ι) (u : ι → CornerRing P lam ν)
        (c : CornerRing P lam ν →+ ι →₀ LayerRing P lam p.1.1 p.1.2),
      (∀ j, ∃ d, u j ∈ cornerDegree P lam ν d) ∧ IsRightSplit (cornerJuxtapose P lam p) u c) ∧
    (∃ S : Finset (Triple ν 1), cornerJuxtapose P lam p 1 = ∑ w ∈ S, cornerIdem P lam w ∧
      ∀ w ∈ S, w.1.getLast? ≠ some none ∧ KLR.size p.1.2 ≤ tailLength w.1 ∧
        ∃ (z : Triple p.1.1 1) (t : KLR.Seq p.1.2), w.1 = z.1 ++ t.1.map some) ∧
    (∀ w, InLayer ν p w → cornerIdem P lam w * cornerJuxtapose P lam p 1 = cornerIdem P lam w) ∧
    (∀ z : Triple p.1.1 1, z.1.getLast? ≠ some none → ∀ q,
      ∃ S : Finset (Triple ν 1), (∀ w ∈ S, w.1.getLast? ≠ some none ∧
        KLR.size p.1.2 < tailLength w.1) ∧
        cornerJuxtapose P lam p ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q) =
          (∑ w ∈ S, cornerIdem P lam w) * cornerJuxtapose P lam p q) ∧
    ∀ w : Triple ν 1, w.1.getLast? ≠ some none → KLR.size p.1.2 ≤ tailLength w.1 →
      ∀ y, ∃ a, cornerIdem P lam w * y * cornerJuxtapose P lam p 1 - cornerJuxtapose P lam p a ∈
        AddSubgroup.closure {x | ∃ b z q, z.1.getLast? ≠ some none ∧
          x = b * cornerJuxtapose P lam p ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q)} ∧
        (¬InLayer ν p w → a = 0) := by
  obtain ⟨⟨ν₀, ν₁⟩, hp⟩ := p
  obtain rfl : ν₀ + ν₁ = ν := Split.add_eq ⟨(ν₀, ν₁), hp⟩
  have hν₁ : ν₁ ≠ 0 := (Finset.mem_filter.1 hp).2
  set φ := cornerJuxtapose P lam (⟨(ν₀, ν₁), hp⟩ : Split (ν₀ + ν₁)) with hφ
  have hval : ∀ z, (φ z).val = juxtaposeRight P lam ν₀ ν₁ z := fun z => by
    rw [hφ, cornerJuxtapose, cast_eq]
    exact endsBlack_mul_juxtaposeRight P lam hν₁ z
  have hlast : ∀ (a : Triple ν₀ 1) (t : KLR.Seq ν₁),
      (appendTriple ν₀ ν₁ a t).1.getLast? ≠ some none := fun a t h => by
    have hne : t.1 ≠ [] := fun h0 => hν₁ (Function.LeftInverse.injective
      Finsupp.toMultiset_toFinsupp (by rw [← t.2, h0, map_zero]; rfl))
    change (a.1 ++ t.1.map some).getLast? = some none at h
    rw [List.getLast?_append_of_ne_nil _ (by simpa using hne), List.getLast?_map] at h
    rcases t.1.getLast? with _ | i <;> simp at h
  refine ⟨fun n a ha => ?_, fun r a => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_cornerPiece, hval]
    exact juxtaposeRight_mem_degreePiece ha
  · refine IsIdempotentElem.Corner.val_injective ?_
    rw [hval, map_smul]
    exact (congrArg (r • ·) (hval a).symm).trans (IsIdempotentElem.Corner.val_smul r (φ a)).symm
  · obtain ⟨ι, hι, u, c, hu, hc, hsum⟩ := exists_juxtaposeRight_split P lam ν₀ ν₁
    refine ⟨ι, hι, fun j => IsIdempotentElem.Corner.mk' _ (u j),
      c.toAddMonoidHom.comp ⟨⟨IsIdempotentElem.Corner.val, IsIdempotentElem.Corner.val_zero⟩,
        IsIdempotentElem.Corner.val_add⟩, fun j => ?_, fun y a j => ?_, fun y => ?_⟩
    · obtain ⟨d, hd⟩ := hu j
      refine ⟨d, ?_⟩
      have h0 := endsBlack_mem_degreePiece P lam (ν₀ + ν₁)
      rw [mem_cornerPiece, IsIdempotentElem.Corner.val_mk']
      simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 hd) h0
    · show c (y * φ a).val j = c y.val j * a
      rw [IsIdempotentElem.Corner.val_mul, hval]
      exact hc y.val a j
    · refine IsIdempotentElem.Corner.val_injective ?_
      show ((c y.val).sum fun j a => IsIdempotentElem.Corner.mk' _ (u j) * φ a).val = _
      rw [Finsupp.sum, IsIdempotentElem.Corner.val_sum, IsIdempotentElem.Corner.val_mul, hval,
        show y.val * juxtaposeRight P lam ν₀ ν₁ 1 = endsBlack P lam _ *
          (y.val * juxtaposeRight P lam ν₀ ν₁ 1) by
          rw [← mul_assoc, IsIdempotentElem.Corner.mul_val],
        show y.val * juxtaposeRight P lam ν₀ ν₁ 1 = _ from (hsum y.val).symm, Finsupp.sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      show endsBlack P lam _ * u j * endsBlack P lam _ * (φ (c y.val j)).val =
        endsBlack P lam _ * (u j * juxtaposeRight P lam ν₀ ν₁ (c y.val j))
      rw [hval, mul_assoc, mul_assoc]
      refine congrArg (fun x => endsBlack P lam _ * (u j * x)) ?_
      conv_lhs => rw [← endsBlack_mul_juxtaposeRight P lam hν₁ (c y.val j)]
      rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_endsBlack P lam _).eq]
      exact endsBlack_mul_juxtaposeRight P lam hν₁ _
  · refine ⟨Finset.univ.image fun p : Triple ν₀ 1 × KLR.Seq ν₁ => appendTriple ν₀ ν₁ p.1 p.2,
      IsIdempotentElem.Corner.val_injective ?_, ?_⟩
    · rw [hval, Algebra.TensorProduct.one_def, ← StendhalAlgebra.sum_e P lam,
        ← KLR.sum_e P (ν := ν₁), IsIdempotentElem.Corner.val_sum]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, juxtaposeRight_e]
      rw [Finset.sum_image fun x _ y _ h => Prod.ext (Triple.append_injective h).1
          (Triple.ofSeq_bijective.injective (Triple.append_injective h).2),
        ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ =>
        (val_cornerIdem P lam (hlast z t)).symm
    · intro w hw
      obtain ⟨⟨z, t⟩, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨hlast z t, (le_tailLength_appendTriple z t).1, z, t, rfl⟩
  · rintro w ⟨z, t, hz, hw⟩
    obtain rfl : w = appendTriple ν₀ ν₁ z t := Triple.ext hw
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [IsIdempotentElem.Corner.val_mul, val_cornerIdem P lam (hlast z t), hval,
      ← juxtaposeRight_e, ← map_mul, mul_one]
  · intro z hz q
    refine ⟨Finset.univ.image fun t => appendTriple ν₀ ν₁ z t, fun w hw => ?_,
      IsIdempotentElem.Corner.val_injective ?_⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨hlast z t, (le_tailLength_appendTriple z t).2 hz⟩
    · rw [IsIdempotentElem.Corner.val_mul, hval, hval, map_mul, IsIdempotentElem.Corner.val_sum]
      refine congrArg (· * juxtaposeRight P lam ν₀ ν₁ q) ?_
      rw [← KLR.sum_e P (ν := ν₁), TensorProduct.tmul_sum, map_sum,
        Finset.sum_image fun t _ t' _ h => Triple.ofSeq_bijective.injective
          (Triple.append_injective h).2]
      exact Finset.sum_congr rfl fun t _ => by
        rw [juxtaposeRight_e, val_cornerIdem P lam (hlast z t)]
  · intro w hw hsize y
    obtain ⟨a, ha, ha0⟩ := exists_e_mul_juxtaposeRight_sub_mem P lam ν₀ ν₁ w hsize y.val
    refine ⟨a, ?_, fun h => ha0 fun z t hz hzw => h ⟨z, t, hz, by rw [← hzw]; rfl⟩⟩
    have hx : ∀ x ∈ AddSubgroup.closure {x | ∃ b z q, z.1.getLast? ≠ some none ∧
        x = b * juxtaposeRight P lam ν₀ ν₁ ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q)},
        IsIdempotentElem.Corner.mk' (isIdempotentElem_endsBlack P lam (ν₀ + ν₁)) x ∈
          AddSubgroup.closure {x | ∃ b z q, z.1.getLast? ≠ some none ∧
            x = b * φ ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q)} := fun x hx => by
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨b, z, q, hz, rfl⟩ := hx
        refine AddSubgroup.subset_closure
          ⟨IsIdempotentElem.Corner.mk' _ b, z, q, hz, IsIdempotentElem.Corner.val_injective ?_⟩
        rw [IsIdempotentElem.Corner.val_mul, hval, IsIdempotentElem.Corner.val_mk',
          IsIdempotentElem.Corner.val_mk']
        set x := juxtaposeRight P lam ν₀ ν₁ ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q) with hx
        have h := endsBlack_mul_juxtaposeRight P lam hν₁ ((StendhalAlgebra.e P lam z ⊗ₜ 1) * q)
        rw [← hx] at h
        have h1 : endsBlack P lam _ * x = x := by
          conv_lhs => rw [← h]
          rw [← mul_assoc, ← mul_assoc, (isIdempotentElem_endsBlack P lam _).eq, h]
        have h2 : x * endsBlack P lam _ = x := by
          conv_lhs => rw [← h]
          rw [mul_assoc, (isIdempotentElem_endsBlack P lam _).eq, h]
        simp only [mul_assoc, h1, h2]
      | zero =>
        have h0 : IsIdempotentElem.Corner.mk' (isIdempotentElem_endsBlack P lam (ν₀ + ν₁)) 0 =
            (0 : CornerRing P lam (ν₀ + ν₁)) := IsIdempotentElem.Corner.val_injective (by simp)
        rw [h0]
        exact zero_mem _
      | add x y _ _ hx hy =>
        convert add_mem hx hy using 1
        exact IsIdempotentElem.Corner.val_injective (by simp [mul_add, add_mul])
      | neg x _ hx =>
        convert neg_mem hx using 1
        refine IsIdempotentElem.Corner.val_injective ?_
        show _ = -((IsIdempotentElem.Corner.mk' _ x).val)
        simp
    convert hx _ ha using 1
    refine IsIdempotentElem.Corner.val_injective ?_
    rw [IsIdempotentElem.Corner.val_mk', mul_sub, sub_mul,
      endsBlack_mul_juxtaposeRight P lam hν₁]
    simp only [IsIdempotentElem.Corner.val_sub, IsIdempotentElem.Corner.val_mul, hval,
      val_cornerIdem P lam hw]
    rw [← mul_assoc (endsBlack P lam _), ← mul_assoc (endsBlack P lam _),
      (endsBlack_mul_e P lam hw).1]
    rw [mul_assoc (_ * _) _ (endsBlack P lam _)]
    congr 2
    have h := endsBlack_mul_juxtaposeRight P lam hν₁ (1 : LayerRing P lam ν₀ ν₁)
    conv_rhs => rw [← h]
    rw [mul_assoc _ _ (endsBlack P lam _), (isIdempotentElem_endsBlack P lam _).eq, h]

variable (ν) in
/-- **Slope one over the corner from the layers.** -/
theorem hasCornerResolutions_of_hasLayerResolutions {s : ℤ}
    (h : ∀ ν₀ ν₁ : I →₀ ℕ, ν₀ + ν₁ = ν → ν₁ ≠ 0 → HasLayerResolutions P lam ν₀ ν₁ s) :
    HasCornerResolutions P lam ν s := by
  choose hdeg hk hsplit hone hlayer hkilled hgen using
    fun p : Split ν => cornerJuxtapose_spec P lam p
  choose ι hι u c hu hsplit using hsplit
  choose S hS hSw using hone
  let killed := fun p : Split ν => {x : LayerRing P lam p.1.1 p.1.2 |
    ∃ (z : Triple p.1.1 1) (q : LayerRing P lam p.1.1 p.1.2), z.1.getLast? ≠ some none ∧
      x = (StendhalAlgebra.e P lam z ⊗ₜ[k] (1 : KLR.KLRAlgebra P p.1.2)) * q}
  refine exists_forall_isResolvable (k := k) (E := CornerRing P lam ν)
    (ℰ := cornerDegree P lam ν) (fun p : Split ν => KLR.size p.1.2)
    (L := fun p => LayerRing P lam p.1.1 p.1.2) (ℒ := fun p => layerDegree P lam p.1.1 p.1.2)
    (cornerJuxtapose P lam) (κ := ι) (u := u) (c := c) killed hdeg hk ?_ hsplit hu
    (fun i j hij y => ?_) (fun i x hx => ?_) fun p => ?_
  · have hone : (1 : CornerRing P lam ν) =
        ∑ w ∈ Finset.univ.filter (fun w : Triple ν 1 => w.1.getLast? ≠ some none),
          cornerIdem P lam w := by
      refine IsIdempotentElem.Corner.val_injective ?_
      rw [IsIdempotentElem.Corner.val_one, IsIdempotentElem.Corner.val_sum]
      exact Finset.sum_congr rfl fun w hw =>
        (val_cornerIdem P lam (Finset.mem_filter.1 hw).2).symm
    rw [hone]
    refine sum_mem fun w hw => ?_
    obtain ⟨p, hp, -⟩ := exists_inLayer (Finset.mem_filter.1 hw).2
    exact AddSubgroup.subset_closure ⟨p, cornerIdem P lam w, 1,
      by rw [mul_one, hlayer p w hp]⟩
  · have hw : ∀ w ∈ S j, ∃ a, cornerIdem P lam w * y * cornerJuxtapose P lam i 1 -
        cornerJuxtapose P lam i a ∈
          AddSubgroup.closure {z | ∃ b, ∃ q ∈ killed i, z = b * cornerJuxtapose P lam i q} ∧
        (j ≠ i → a = 0) := fun w hw => by
      obtain ⟨h1, h2, z, t, hzt⟩ := hSw j w hw
      obtain ⟨a, ha, ha0⟩ := hgen i w h1 (hij.trans h2) y
      refine ⟨a, AddSubgroup.closure_mono ?_ ha, fun hji => ha0 fun hin => hji ?_⟩
      · rintro _ ⟨b, z, q, hz, rfl⟩
        exact ⟨b, _, ⟨z, q, hz, rfl⟩, rfl⟩
      · refine eq_of_inLayer hin hzt (le_antisymm ?_ hij)
        obtain ⟨z₀, t₀, hz₀, hw₀⟩ := hin
        obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hz₀
        refine h2.trans (le_of_eq ?_)
        rw [hw₀, hl, List.append_assoc, List.singleton_append, tailLength_append_none,
          t₀.length_eq]
    choose! a ha ha0 using hw
    refine ⟨∑ w ∈ S j, a w, ?_, fun hji => Finset.sum_eq_zero fun w hw => ha0 w hw hji⟩
    rw [hS, Finset.sum_mul, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem ha
  · obtain ⟨z, q, hz, rfl⟩ := hx
    obtain ⟨T, hT, heq⟩ := hkilled i z hz q
    rw [heq, Finset.sum_mul]
    refine sum_mem fun w hw => ?_
    obtain ⟨h1, h2⟩ := hT w hw
    obtain ⟨p, hp, hsize⟩ := exists_inLayer h1
    exact AddSubgroup.subset_closure ⟨p, cornerIdem P lam w, cornerJuxtapose P lam i q,
      hsize ▸ h2, by rw [hlayer p w hp]⟩
  · obtain ⟨c₀, hc⟩ := h p.1.1 p.1.2 p.add_eq (Finset.mem_filter.1 p.2).2
    exact ⟨c₀, fun m W hW hkill hm => hc m W hW
      (fun z hz x => hkill _ ⟨z, 1, hz, (mul_one _).symm⟩ x) hm⟩

end FloerLinks.Webster.OneRed

end
