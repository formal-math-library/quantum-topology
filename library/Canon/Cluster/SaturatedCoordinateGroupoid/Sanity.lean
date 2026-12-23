import Canon.Cluster.SaturatedCoordinateGroupoid
import Canon.Cluster.SaturatedModularGroup.Sanity
import Mathlib.CategoryTheory.Conj
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Tests for the saturated coordinate groupoid

* Equivalence of feeds: it is reflexive, symmetric and transitive, closed under mutations and
  feed isomorphisms, the same as being joined by a morphism of the saturated cluster modular
  groupoid, and it keeps the values of the multipliers (`range_d_eq_of_isEquivalent`), so that
  the feed of type `B₂` is not equivalent to a feed with multipliers `1`, `1`
  (`not_isEquivalent_feedB2_zeroFeed`).
* Objects: they are the classes `mk i f hf` of the feeds equivalent to `i` (`exists_eq_mk`), two
  of which agree exactly when the feeds are isomorphic (`mk_eq_mk_iff`); the representative of a
  class lies in the class (`mk_representative`, `representative_mk`). The two feeds of type `B₂`
  related by a mutation are different objects (`mk_feedB2_ne`), and a one-point feed gives one
  object (`eq_base_pointFeed`).
* Morphisms: they are the morphisms of the saturated cluster modular groupoid between the
  representatives (`toModular_map_bijective`), all invertible (`groupoid`), and any two objects
  are joined by one (`nonempty_hom`).
* The automorphism group of the class of `i` is the saturated cluster modular group
  (`nonempty_aut_base_mulEquiv`): it has two elements for a one-point feed and an element of
  order `5` for the feed of type `A₂`.
* Other representatives give an isomorphic groupoid (`exists_functor_of_representatives`), and
  the feeds equivalent to a feed with integer multipliers have integer multipliers
  (`exists_nat_of_isEquivalent`).
-/

namespace Cluster

namespace SaturatedCoordinateGroupoid

universe u

open CategoryTheory SaturatedTests

/-! ### Equivalent feeds -/

section Equivalent

/-- A feed is equivalent to itself. -/
theorem isEquivalent_refl (i : IndexedFeed.{u}) : IsEquivalent i i :=
  ⟨𝟙 _⟩

/-- A feed isomorphic to a feed equivalent to `i` is equivalent to `i`. -/
theorem isEquivalent_of_isIsomorphism {i f g : IndexedFeed.{u}} (hf : IsEquivalent i f)
    (σ : f.1 ≃ g.1) (h : f.2.IsIsomorphism g.2 σ) : IsEquivalent i g :=
  hf.elim fun p => ⟨p ≫ isoPath σ h⟩

/-- A mutation of a feed equivalent to `i` is equivalent to `i`. -/
theorem isEquivalent_of_isMutation {i f g : IndexedFeed.{u}} (hf : IsEquivalent i f) (k : f.1)
    (μ : f.1 ≃ g.1) (h : f.2.IsMutation g.2 k μ) : IsEquivalent i g :=
  hf.elim fun p => ⟨p ≫ mutationPath k μ h⟩

/-- A feed is equivalent to `i` exactly when the saturated cluster modular groupoid has a
morphism from `i` to it. -/
theorem isEquivalent_iff_nonempty_hom (i f : IndexedFeed.{u}) :
    IsEquivalent i f ↔
      Nonempty (SaturatedModularGroupoid.of i ⟶ SaturatedModularGroupoid.of f) :=
  ⟨fun ⟨p⟩ => ⟨(Quotient.functor SaturatedRel).map p⟩,
    fun ⟨φ⟩ => ⟨(Quotient.functor SaturatedRel).preimage φ⟩⟩

/-- Equivalence of feeds is symmetric. -/
theorem IsEquivalent.symm {i f : IndexedFeed.{u}} (h : IsEquivalent i f) : IsEquivalent f i := by
  obtain ⟨φ⟩ := (isEquivalent_iff_nonempty_hom i f).1 h
  have := isIso_hom φ
  exact (isEquivalent_iff_nonempty_hom f i).2 ⟨inv φ⟩

/-- Equivalence of feeds is transitive. -/
theorem IsEquivalent.trans {i f g : IndexedFeed.{u}} (h : IsEquivalent i f)
    (h' : IsEquivalent f g) : IsEquivalent i g :=
  h.elim fun p => h'.elim fun q => ⟨p ≫ q⟩

/-- The one-point feeds with multipliers `1` and `2` are not equivalent. -/
theorem not_isEquivalent_pointFeed : ¬IsEquivalent (pointFeed 0) (pointFeed 1) :=
  fun h => isEmpty_hom_pointFeed.false ((isEquivalent_iff_nonempty_hom _ _).1 h).some

/-- The multipliers of a feed equivalent to `i` take the same values as those of `i`. -/
theorem range_d_eq_of_isEquivalent {i f : IndexedFeed.{u}} (h : IsEquivalent i f) :
    Set.range f.2.d = Set.range i.2.d := by
  obtain ⟨φ⟩ := (isEquivalent_iff_nonempty_hom i f).1 h
  exact range_d_eq_of_hom φ

end Equivalent

/-! ### The objects -/

section Objects

variable {i : IndexedFeed.{u}}

/-- The isomorphism class of a feed equivalent to `i`, an object of the saturated coordinate
groupoid of `i`. -/
def mk (i f : IndexedFeed.{u}) (hf : IsEquivalent i f) : SaturatedCoordinateGroupoid i :=
  Quotient.mk (isomorphic i) ⟨f, hf⟩

/-- The class of the feed `i` itself. -/
def base (i : IndexedFeed.{u}) : SaturatedCoordinateGroupoid i :=
  mk i i (isEquivalent_refl i)

/-- Two feeds equivalent to `i` have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {f g : IndexedFeed.{u}} (hf : IsEquivalent i f) (hg : IsEquivalent i g) :
    mk i f hf = mk i g hg ↔ ∃ σ : f.1 ≃ g.1, f.2.IsIsomorphism g.2 σ :=
  Quotient.eq (r := isomorphic i)

/-- Every object of the saturated coordinate groupoid is the class of a feed equivalent to
`i`. -/
theorem exists_eq_mk (c : SaturatedCoordinateGroupoid i) :
    ∃ (f : IndexedFeed.{u}) (hf : IsEquivalent i f), c = mk i f hf :=
  Quotient.inductionOn (s := isomorphic i) c fun f => ⟨f.1, f.2, rfl⟩

/-- The representative of a class is a feed equivalent to `i`. -/
theorem isEquivalent_representative (c : SaturatedCoordinateGroupoid i) :
    IsEquivalent i (representative c) :=
  (Quotient.out (s := isomorphic i) c).2

/-- The representative of a class is a feed of this class. -/
theorem mk_representative (c : SaturatedCoordinateGroupoid i)
    (h : IsEquivalent i (representative c)) : mk i (representative c) h = c :=
  Quotient.out_eq (s := isomorphic i) c

/-- The representative of the class of a feed is isomorphic to the feed. -/
theorem representative_mk {f : IndexedFeed.{u}} (hf : IsEquivalent i f) :
    ∃ σ : (representative (mk i f hf)).1 ≃ f.1,
      (representative (mk i f hf)).2.IsIsomorphism f.2 σ :=
  Quotient.exact (s := isomorphic i) (Quotient.out_eq (mk i f hf))

end Objects

/-! ### The morphisms -/

section Morphisms

variable {i : IndexedFeed.{u}}

/-- The functor from the saturated coordinate groupoid of `i` to the saturated cluster modular
groupoid on all feeds: it sends a class to its representative and a morphism to itself. -/
noncomputable def toModular (i : IndexedFeed.{u}) :
    SaturatedCoordinateGroupoid i ⥤ SaturatedModularGroupoid.{u} :=
  inducedFunctor _

/-- The functor to the saturated cluster modular groupoid is fully faithful. -/
noncomputable def fullyFaithfulToModular (i : IndexedFeed.{u}) : (toModular i).FullyFaithful :=
  fullyFaithfulInducedFunctor _

/-- The functor to the saturated cluster modular groupoid sends a class to its
representative. -/
theorem toModular_obj (c : SaturatedCoordinateGroupoid i) :
    (toModular i).obj c = SaturatedModularGroupoid.of (representative c) :=
  rfl

/-- The morphisms between two classes are the morphisms of the saturated cluster modular
groupoid between their representatives. -/
theorem toModular_map_bijective (c c' : SaturatedCoordinateGroupoid i) :
    Function.Bijective ((toModular i).map : (c ⟶ c') → _) :=
  (fullyFaithfulToModular i).map_bijective c c'

/-- The functor to the saturated cluster modular groupoid sends the class of a feed to a feed
isomorphic to it in that groupoid: its image is the part of the groupoid on the feeds
equivalent to `i`, up to isomorphism. -/
theorem nonempty_iso_toModular_obj_mk {f : IndexedFeed.{u}} (hf : IsEquivalent i f) :
    Nonempty ((toModular i).obj (mk i f hf) ≅ SaturatedModularGroupoid.of f) := by
  obtain ⟨σ, h⟩ := representative_mk hf
  exact ⟨@asIso _ _ _ _ (isoHom σ h) (isIso_hom _)⟩

/-- Every morphism of the saturated coordinate groupoid is invertible. -/
theorem isIso_hom_of_saturatedCoordinateGroupoid {c c' : SaturatedCoordinateGroupoid i}
    (φ : c ⟶ c') : IsIso φ :=
  @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (fullyFaithfulToModular i) _ _ φ
    (isIso_hom _)

/-- The saturated coordinate groupoid is a groupoid. -/
@[reducible]
noncomputable def groupoid (i : IndexedFeed.{u}) : Groupoid (SaturatedCoordinateGroupoid i) :=
  Groupoid.ofIsIso isIso_hom_of_saturatedCoordinateGroupoid

/-- Any two objects of the saturated coordinate groupoid are joined by a morphism. -/
theorem nonempty_hom (c c' : SaturatedCoordinateGroupoid i) : Nonempty (c ⟶ c') := by
  obtain ⟨φ⟩ := (isEquivalent_iff_nonempty_hom _ _).1 (isEquivalent_representative c)
  obtain ⟨ψ⟩ := (isEquivalent_iff_nonempty_hom _ _).1 (isEquivalent_representative c')
  have := isIso_hom φ
  exact ⟨InducedCategory.homMk (inv φ ≫ ψ)⟩

end Morphisms

/-! ### The saturated cluster modular group -/

section Group

/-- The automorphism group of the class of `i` in the saturated coordinate groupoid of `i` is
the saturated cluster modular group of `i`. -/
theorem nonempty_aut_base_mulEquiv (i : IndexedFeed.{u}) :
    Nonempty (Aut (base i) ≃* saturatedModularGroup i) := by
  obtain ⟨e⟩ := nonempty_iso_toModular_obj_mk (isEquivalent_refl i)
  exact ⟨((fullyFaithfulToModular i).autMulEquivOfFullyFaithful (base i)).trans
    (e.conjAut.trans (toAut i).symm)⟩

/-- The automorphism group of the class of a one-point feed has two elements: the identity and
the class of the mutation. -/
theorem card_aut_base_pointFeed (n : ℕ) : Nat.card (Aut (base (pointFeed n))) = 2 := by
  obtain ⟨e⟩ := nonempty_aut_base_mulEquiv (pointFeed n)
  rw [Nat.card_congr e.toEquiv, card_saturatedModularGroup_pointFeed]

/-- The automorphism group of the class of the feed of type `A₂` has an element of order `5`,
given by the pentagon relation. -/
theorem exists_orderOf_eq_five_base_feedA2 : ∃ x : Aut (base feedA2), orderOf x = 5 := by
  obtain ⟨e⟩ := nonempty_aut_base_mulEquiv feedA2
  obtain ⟨x, hx⟩ := exists_orderOf_eq_five_feedA2
  exact ⟨e.symm x, by rw [MulEquiv.orderOf_eq, hx]⟩

end Group

/-! ### Examples -/

section Examples

/-- Every feed equivalent to a one-point feed is isomorphic to it: the saturated coordinate
groupoid of a one-point feed has one object. -/
theorem eq_base_pointFeed (n : ℕ) (c : SaturatedCoordinateGroupoid (pointFeed n)) :
    c = base (pointFeed n) := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk c
  obtain ⟨φ⟩ := (isEquivalent_iff_nonempty_hom _ _).1 hf
  refine ((mk_eq_mk_iff (isEquivalent_refl _) hf).2 ?_).symm
  obtain ⟨σ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hom_pointFeed_eq n φ
  · exact ⟨σ, h⟩
  · exact ⟨σ, fun a b => (h.2.1 a b (Or.inl rfl)).trans (neg_zero : -(0 : ℤ) = 0), h.1⟩

/-- The feed of type `B₂` with the matrix `(0, 2; -1, 0)` and the multipliers `1`, `2`. -/
def feedB2 : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := !![0, 2; -1, 0]
      d := ![1, 2]
      d_pos := fun k => by fin_cases k <;> simp
      skew := fun k l => by fin_cases k <;> fin_cases l <;> norm_num }⟩

/-- The feed of type `B₂` with the matrix `(0, -2; 1, 0)` and the multipliers `1`, `2`. -/
def feedB2' : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := !![0, -2; 1, 0]
      d := ![1, 2]
      d_pos := fun k => by fin_cases k <;> simp
      skew := fun k l => by fin_cases k <;> fin_cases l <;> norm_num }⟩

/-- The second feed of type `B₂` is the mutation of the first in the direction `0`. -/
theorem isMutation_feedB2 : feedB2.2.IsMutation feedB2'.2 (0 : Fin 2) (Equiv.refl (Fin 2)) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · change ∀ a b : Fin 2, a = 0 ∨ b = 0 →
      (![![0, -2], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
        -(![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b
    decide
  · change ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 →
      (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a 0 *
        (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b ≤ 0 →
      (![![0, -2], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
        (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b
    decide
  · change ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 →
      0 < (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a 0 *
        (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b →
      (![![0, -2], ![1, 0]] : Fin 2 → Fin 2 → ℤ) a b =
        (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b +
          |(![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a 0| *
            (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) 0 b
    decide

/-- The two feeds of type `B₂` are equivalent. -/
theorem isEquivalent_feedB2 : IsEquivalent feedB2 feedB2' :=
  isEquivalent_of_isMutation (isEquivalent_refl _) (0 : Fin 2) (Equiv.refl (Fin 2))
    isMutation_feedB2

/-- The two feeds of type `B₂` are not isomorphic. -/
theorem not_isIsomorphism_feedB2 (σ : Fin 2 ≃ Fin 2) :
    ¬feedB2.2.IsIsomorphism feedB2'.2 σ := by
  rintro ⟨hε, hd⟩
  have key : ∀ a b : Fin 2, (![1, 2] : Fin 2 → ℚ) a = (![1, 2] : Fin 2 → ℚ) b → a = b := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  have h : (![![0, -2], ![1, 0]] : Fin 2 → Fin 2 → ℤ) (σ 0) (σ 1) =
      (![![0, 2], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) 0 1 := hε (0 : Fin 2) (1 : Fin 2)
  have h0 : σ 0 = 0 := key (σ 0) 0 (hd (0 : Fin 2))
  have h1 : σ 1 = 1 := key (σ 1) 1 (hd (1 : Fin 2))
  rw [h0, h1] at h
  exact absurd h (by decide)

/-- The feed on two indices with the zero matrix and the multipliers `1`, `1`. -/
def zeroFeed : IndexedFeed.{0} :=
  ⟨FintypeCat.of (Fin 2),
    { ε := 0
      d := ![1, 1]
      d_pos := fun k => by fin_cases k <;> simp
      skew := fun k l => by simp }⟩

/-- A feed cluster transformation keeps the values of the multipliers: the feed of type `B₂`
is not equivalent to the feed with the zero matrix and the multipliers `1`, `1` on the same
index set. -/
theorem not_isEquivalent_feedB2_zeroFeed : ¬IsEquivalent feedB2 zeroFeed := fun h => by
  have h2 : (2 : ℚ) ∈ Set.range feedB2.2.d := ⟨(1 : Fin 2), rfl⟩
  rw [← range_d_eq_of_isEquivalent h] at h2
  obtain ⟨a, ha⟩ := h2
  have key : ∀ b : Fin 2, (![1, 1] : Fin 2 → ℚ) b ≠ 2 := by
    intro b
    fin_cases b <;> norm_num
  exact key a ha

/-- The classes of the two feeds of type `B₂` are different objects of the saturated
coordinate groupoid: equivalent feeds need not be isomorphic. -/
theorem mk_feedB2_ne (h₁ : IsEquivalent feedB2 feedB2) (h₂ : IsEquivalent feedB2 feedB2') :
    mk feedB2 feedB2 h₁ ≠ mk feedB2 feedB2' h₂ := fun h => by
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff h₁ h₂).1 h
  exact not_isIsomorphism_feedB2 σ hσ

end Examples

/-! ### The choice of the representatives and the multipliers -/

section Choice

variable {i : IndexedFeed.{u}}

/-- Another choice of representatives gives an isomorphic groupoid. Let `r c` be a feed
isomorphic to the representative of `c`, for every class `c`. Then there is a functor from the
saturated coordinate groupoid to the category with the same objects, whose morphisms are the
morphisms of the saturated cluster modular groupoid between the feeds `r c`, which is the
identity on objects and bijective on morphisms. -/
theorem exists_functor_of_representatives
    (r : SaturatedCoordinateGroupoid i → IndexedFeed.{u})
    (hr : ∀ c, ∃ σ : (representative c).1 ≃ (r c).1,
      (representative c).2.IsIsomorphism (r c).2 σ) :
    ∃ F : SaturatedCoordinateGroupoid i ⥤
        InducedCategory SaturatedModularGroupoid.{u}
          fun c : SaturatedCoordinateGroupoid i => SaturatedModularGroupoid.of (r c),
      (∀ c, F.obj c = c) ∧
        ∀ c c', Function.Bijective (F.map : (c ⟶ c') → (F.obj c ⟶ F.obj c')) := by
  choose σ hσ using hr
  let e : ∀ c : SaturatedCoordinateGroupoid i,
      (toModular i).obj c ≅ SaturatedModularGroupoid.of (r c) :=
    fun c => @asIso _ _ _ _ (isoHom (σ c) (hσ c)) (isIso_hom _)
  refine ⟨{ obj := fun c => c
            map := fun {c c'} φ => InducedCategory.homMk
              ((e c).inv ≫ (toModular i).map φ ≫ (e c').hom)
            map_id := fun c => InducedCategory.hom_ext (by simp)
            map_comp := fun φ ψ => InducedCategory.hom_ext (by simp) }, fun _ => rfl,
    fun c c' => ⟨fun φ ψ h => ?_, fun ψ => ?_⟩⟩
  · have h' := congrArg InducedCategory.Hom.hom h
    simp only [InducedCategory.homMk_hom, Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right]
      at h'
    exact (toModular_map_bijective c c').1 h'
  · obtain ⟨φ, hφ⟩ := (toModular_map_bijective c c').2 ((e c).hom ≫ ψ.hom ≫ (e c').inv)
    exact ⟨φ, InducedCategory.hom_ext (by simp [hφ])⟩

/-- The feeds equivalent to a feed with integer multipliers, a feed of the source, have integer
multipliers. -/
theorem exists_nat_of_isEquivalent {f : IndexedFeed.{u}} (h : IsEquivalent i f)
    (hi : ∀ a, ∃ n : ℕ, i.2.d a = n) (b : f.1) : ∃ n : ℕ, f.2.d b = n := by
  have hb : f.2.d b ∈ Set.range i.2.d := range_d_eq_of_isEquivalent h ▸ Set.mem_range_self b
  obtain ⟨a, ha⟩ := hb
  obtain ⟨n, hn⟩ := hi a
  exact ⟨n, ha ▸ hn⟩

end Choice

end SaturatedCoordinateGroupoid

end Cluster
