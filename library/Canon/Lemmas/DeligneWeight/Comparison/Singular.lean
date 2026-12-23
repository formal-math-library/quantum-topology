/-
The singular cochains of a space as complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.PullBack
import Canon.Lemmas.DeligneWeight.Comparison.Truncation
import Canon.Lemmas.Duality.Support

/-!
# Singular cochains as complexes with local conditions

A singular cochain of a space `U` vanishes over a subset `V` if it is zero on the simplices inside
`V`.  It vanishes locally over `V` if each point of `V` has a neighbourhood in `V` over which it
vanishes.  So the singular cochains give two complexes with local conditions.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.singular U G`: the singular cochains of all degrees with
  values in `G`, with the cochains that vanish over a subset.
* `FurtherNotions.DeligneWeight.LocalComplex.locallySingular U G`: the same cochains, with those that
  vanish locally over a subset.
-/

open AlgebraicTopology Topology

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v

variable (U : Type u) [TopologicalSpace U] (G : Type v) [AddCommGroup G]

/-- The coboundary of the families of singular cochains of all degrees. -/
def singularD : (∀ q, singularCochain U G q) →+ ∀ q, singularCochain U G q where
  toFun a
    | 0 => 0
    | q + 1 => singularCoboundary ℤ U G q (a q)
  map_zero' := by
    funext q
    cases q with
    | zero => rfl
    | succ q => exact map_zero _
  map_add' a b := by
    funext q
    cases q with
    | zero => exact (add_zero 0).symm
    | succ q => exact map_add _ _ _

/-- The families of singular cochains with a cochain in the degree `n` only. -/
def singularDegree (n : ℤ) : AddSubgroup (∀ q, singularCochain U G q) where
  carrier := {a | ∀ q : ℕ, (q : ℤ) ≠ n → a q = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb q hq := by rw [Pi.add_apply, ha q hq, hb q hq, add_zero]
  neg_mem' ha q hq := by rw [Pi.neg_apply, ha q hq, neg_zero]

variable {U G}

@[simp] theorem singularD_zero (a : ∀ q, singularCochain U G q) : singularD U G a 0 = 0 := rfl

theorem singularD_succ (a : ∀ q, singularCochain U G q) (q : ℕ) :
    singularD U G a (q + 1) = singularCoboundary ℤ U G q (a q) := rfl

theorem singularD_singularD (a : ∀ q, singularCochain U G q) :
    singularD U G (singularD U G a) = 0 := by
  funext q
  rcases q with _ | _ | q
  · rfl
  · exact map_zero (singularCoboundary ℤ U G 0)
  · exact singularCoboundary_singularCoboundary (R := ℤ) q (a q)

theorem singularD_mem {n : ℤ} {a : ∀ q, singularCochain U G q} (ha : a ∈ singularDegree U G n) :
    singularD U G a ∈ singularDegree U G (n + 1) := fun q hq => by
  cases q with
  | zero => rfl
  | succ q =>
    rw [singularD_succ, ha q fun h => hq (by rw [← h, Nat.cast_succ]), map_zero]

variable (U G)

/-- The families of cochains that vanish over `V`. -/
def singularVanishing (V : Set U) : AddSubgroup (∀ q, singularCochain U G q) where
  carrier := {a | ∀ q, IsVanishingOn (a q) V}
  zero_mem' q := isVanishingOn_zero q V
  add_mem' ha hb q := (ha q).add (hb q)
  neg_mem' ha q σ hσ := by rw [Pi.neg_apply, Pi.neg_apply, ha q σ hσ, neg_zero]

/-- The families of cochains that vanish over a neighbourhood in `V` of each point of `V`. -/
def locallyVanishing (V : Set U) : AddSubgroup (∀ q, singularCochain U G q) where
  carrier := {a | ∀ q, ∀ x ∈ V, ∃ N ∈ 𝓝[V] x, IsVanishingOn (a q) N}
  zero_mem' q _ _ := ⟨Set.univ, Filter.univ_mem, isVanishingOn_zero q _⟩
  add_mem' ha hb q x hx := by
    obtain ⟨N, hN, h⟩ := ha q x hx
    obtain ⟨N', hN', h'⟩ := hb q x hx
    exact ⟨N ∩ N', Filter.inter_mem hN hN',
      (h.mono Set.inter_subset_left).add (h'.mono Set.inter_subset_right)⟩
  neg_mem' ha q x hx := by
    obtain ⟨N, hN, h⟩ := ha q x hx
    exact ⟨N, hN, fun σ hσ => by rw [Pi.neg_apply, Pi.neg_apply, h σ hσ, neg_zero]⟩

variable {U G} {V : Set U} {n m : ℤ} {a : ∀ q, singularCochain U G q}

theorem singularD_mem_singularVanishing (ha : a ∈ singularVanishing U G V) :
    singularD U G a ∈ singularVanishing U G V := fun q => by
  cases q with
  | zero => exact isVanishingOn_zero 0 V
  | succ q => exact (ha q).singularCoboundary ℤ

theorem singularD_mem_locallyVanishing (ha : a ∈ locallyVanishing U G V) :
    singularD U G a ∈ locallyVanishing U G V := fun q x hx => by
  cases q with
  | zero => exact ⟨Set.univ, Filter.univ_mem, isVanishingOn_zero 0 _⟩
  | succ q =>
    obtain ⟨N, hN, h⟩ := ha q x hx
    exact ⟨N, hN, h.singularCoboundary ℤ⟩

variable (U G)

/-- The **singular cochains** of the space `U` with values in `G`, as a complex with local
conditions. -/
abbrev singular : LocalComplex.{u, max u v} U :=
  ofVanishing (singularD U G) (singularDegree U G) (singularVanishing U G) singularD_singularD
    singularD_mem (fun _ _ h _ ha q => (ha q).mono h) singularD_mem_singularVanishing
    (eq_top_iff.2 fun _ _ _ _ hσ => (hσ (stdSimplex.vertex 0)).elim)

/-- The **singular cochains up to those that vanish locally**, as a complex with local
conditions. -/
abbrev locallySingular : LocalComplex.{u, max u v} U :=
  ofVanishing (singularD U G) (singularDegree U G) (locallyVanishing U G) singularD_singularD
    singularD_mem (fun _ _ h _ ha q x hx =>
      let ⟨N, hN, h'⟩ := ha q x (h hx)
      ⟨N, nhdsWithin_mono x h hN, h'⟩)
    singularD_mem_locallyVanishing (eq_top_iff.2 fun _ _ _ _ hx => hx.elim)

variable {U G}

theorem mem_singular : a ∈ (singular U G).P V n m ↔
    a ∈ singularDegree U G n ∧ (m < 0 → a ∈ singularVanishing U G V) :=
  mem_ofVanishing (d_vanish := singularD_mem_singularVanishing)

theorem mem_locallySingular : a ∈ (locallySingular U G).P V n m ↔
    a ∈ singularDegree U G n ∧ (m < 0 → a ∈ locallyVanishing U G V) :=
  mem_ofVanishing (d_vanish := singularD_mem_locallyVanishing)

variable (U G)

/-- Cochains that vanish over a subset vanish there locally. -/
abbrev singularToLocally : (singular U G).Hom (locallySingular U G) where
  f := AddMonoidHom.id _
  f_d _ := rfl
  f_mem {V _ _ _} ha := mem_locallySingular.2 <| (mem_singular.1 ha).imp_right fun h hm q _ _ =>
    ⟨V, self_mem_nhdsWithin, h hm q⟩

variable {U}

/-- The **pull-back of singular cochains** along a continuous map. -/
def singularPullBack {U' : Type u} [TopologicalSpace U'] (f : C(U', U)) :
    PullBack f (singular U G) (singular U' G) where
  f := AddMonoidHom.mk' (fun a q => singularCochainMap ℤ G q f (a q)) fun a b =>
    funext fun q => map_add _ _ _
  f_d a := funext fun q => by
    cases q with
    | zero => rfl
    | succ q => exact singularCochainMap_singularCoboundary ℤ G q f (a q)
  f_mem ha := mem_singular.2 ⟨fun q hq =>
    (congrArg (singularCochainMap ℤ G q f) ((mem_singular.1 ha).1 q hq)).trans (map_zero _),
    fun hm q => ((mem_singular.1 ha).2 hm q).singularCochainMap ℤ f⟩

end FurtherNotions.DeligneWeight.LocalComplex
