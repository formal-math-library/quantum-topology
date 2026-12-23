/-
Gluing classes that are fixed by their values at points, over an arbitrary open cover.
-/
import Canon.Lemmas.OpenCochains.Glue
import Canon.Lemmas.OpenCochains.Transfer
import Mathlib.Order.Zorn
import Mathlib.Topology.Sets.Opens

/-!
# Gluing over arbitrary covers

`OpenCochains.CochainSystem.PointTests.good_univ` glues over countable covers.  For the singular
cochains of a pair over a base the same holds for every open cover: among the solutions over the
open subsets of the base, ordered by extension, one is maximal by Zorn's lemma, as a simplex over
the union of a chain lies over one of its members, and a maximal one is a solution everywhere.

## Main results

* `Checks.ThomClass.exists_top`: a solution over the whole base.
* `Checks.ThomClass.exists_primitive`, `Checks.ThomClass.exists_cocycle`: the uniqueness and the
  existence of a class with a given value at every point.
-/

open AlgebraicTopology OpenCochains Set TopologicalSpace

namespace Checks.ThomClass

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  {f : C(W, B)} {D : Set W} {N : ℕ}

/-- A cochain over an open set extends another one. -/
def Extends (f : C(W, B)) (p q : Opens B × relativeCochains R W R D N) : Prop :=
  p.1 ≤ q.1 ∧ q.2 - p.2 ∈ pairVanish R f D p.1 N

/-- Extensions of extensions are extensions. -/
theorem Extends.trans {p q r : Opens B × relativeCochains R W R D N} (h₁ : Extends f p q)
    (h₂ : Extends f q r) : Extends f p r := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  rw [← sub_add_sub_cancel r.2 q.2 p.2]
  exact add_mem ((pair R f D).mono h₁.1 N h₂.2) h₁.2

variable {c : Set (Opens B × relativeCochains R W R D N)}

/-- The cochains over the members of a chain are given by one cochain. -/
theorem exists_forall_sub_mem (hc : IsChain (Extends f) c) :
    ∃ y, ∀ p ∈ c, y - p.2 ∈ pairVanish R f D p.1 N := by
  classical
  let y : singularCochain W R N := fun σ =>
    if h : ∃ p ∈ c, ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' (p.1 : Set B) then
      (h.choose.2 : singularCochain W R N) σ else 0
  have hy : y ∈ relativeCochains R W R D N := mem_relativeCochains_iff_forall.2 fun σ hσ => by
    dsimp only [y]
    split_ifs with h
    · exact mem_relativeCochains_iff_forall.1 h.choose.2.2 σ hσ
    · rfl
  refine ⟨⟨y, hy⟩, fun p hp => mem_pairVanish_iff.2 fun σ hσ => ?_⟩
  change y σ - (p.2 : singularCochain W R N) σ = 0
  have h : ∃ p ∈ c, ∀ s, SingularSimplex.toMap σ s ∈ f ⁻¹' (p.1 : Set B) := ⟨p, hp, hσ⟩
  dsimp only [y]
  rw [dif_pos h]
  obtain ⟨hq, hqσ⟩ := h.choose_spec
  rcases eq_or_ne h.choose p with he | he
  · rw [he, sub_self]
  rcases hc hq hp he with h' | h'
  · rw [← neg_sub, neg_eq_zero]
    exact mem_pairVanish_iff.1 h'.2 σ hqσ
  · exact mem_pairVanish_iff.1 h'.2 σ hσ

/-- A cochain vanishing over every member of a chain vanishes over the union. -/
theorem mem_pairVanish_iSup (hc : IsChain (Extends f) c) {M : ℕ} {x : relativeCochains R W R D M}
    (h : ∀ p ∈ c, x ∈ pairVanish R f D p.1 M) :
    x ∈ pairVanish R f D (⨆ p : c, p.1.1 : Opens B) M := by
  refine mem_pairVanish_iff.2 fun σ hσ => ?_
  rw [Opens.coe_iSup] at hσ
  obtain ⟨p, -⟩ := mem_iUnion.1 (hσ (stdSimplex.vertex 0))
  have : Nonempty c := ⟨p⟩
  have hK : IsCompact (range fun s => f (SingularSimplex.toMap σ s)) :=
    isCompact_range (f.continuous.comp (SingularSimplex.toMap σ).continuous)
  obtain ⟨q, hq⟩ := hK.elim_directed_cover (fun p : c => (p.1.1 : Set B)) (fun p => p.1.1.isOpen)
    (range_subset_iff.2 hσ) fun a b => by
      rcases eq_or_ne a.1 b.1 with e | e
      · exact ⟨b, (congrArg (fun q => (q.1 : Set B)) e).le, subset_rfl⟩
      rcases hc a.2 b.2 e with h' | h'
      · exact ⟨b, h'.1, subset_rfl⟩
      · exact ⟨a, subset_rfl, h'.1⟩
  exact mem_pairVanish_iff.1 (h q.1 q.2) σ fun s => hq ⟨s, rfl⟩

/-- **A solution over the whole base.**  If a property of cochains over open sets passes to the
unions of chains, and every solution extends to a neighbourhood of every further point, then
there is a solution over the whole base. -/
theorem exists_top {P : Opens B → relativeCochains R W R D N → Prop}
    (hchain : ∀ c : Set (Opens B × relativeCochains R W R D N), IsChain (Extends f) c →
      (∀ p ∈ c, P p.1 p.2) → ∀ y, (∀ p ∈ c, y - p.2 ∈ pairVanish R f D p.1 N) →
        P (⨆ p : c, p.1.1) y)
    (hext : ∀ (U : Opens B) (a : relativeCochains R W R D N), P U a → ∀ b ∉ U,
      ∃ V a', b ∈ V ∧ U ≤ V ∧ a' - a ∈ pairVanish R f D U N ∧ P V a') : ∃ y, P ⊤ y := by
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded
    (r := fun p q : {p : Opens B × relativeCochains R W R D N // P p.1 p.2} => Extends f p.1 q.1)
    (fun c hc => by
      have hc' : IsChain (Extends f) (Subtype.val '' c) := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hc ha hb fun h => hab (congrArg _ h)
      obtain ⟨y, hy⟩ := exists_forall_sub_mem hc'
      refine ⟨⟨(_, y), hchain _ hc' (by rintro _ ⟨a, -, rfl⟩; exact a.2) y hy⟩, fun a ha => ?_⟩
      exact ⟨le_iSup (fun p : ↥(Subtype.val '' c) => p.1.1) ⟨a.1, a, ha, rfl⟩,
        hy a.1 ⟨a, ha, rfl⟩⟩) fun h₁ h₂ => h₁.trans h₂
  have htop : m.1.1 = ⊤ := by
    refine eq_top_iff.2 fun b _ => ?_
    by_contra hb
    obtain ⟨V, a', hbV, hle, ha, hP⟩ := hext m.1.1 m.1.2 m.2 b hb
    exact hb ((hm ⟨(V, a'), hP⟩ ⟨hle, ha⟩).1 hbV)
  exact ⟨m.1.2, htop ▸ m.2⟩

/-- A primitive over `U` of a cochain with a primitive over `V` extends to the union, if closed
cochains over `U ∩ V` are exact. -/
theorem exists_primitive_extending {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (hUV : (pair R f D).IsExactAt (U ∩ V) n) {x : relativeCochains R W R D (n + 1)}
    (hx : pairD R D (n + 1) x ∈ pairVanish R f D (U ∪ V) (n + 2))
    {a : relativeCochains R W R D n} (ha : x - pairD R D n a ∈ pairVanish R f D U (n + 1))
    {b : relativeCochains R W R D n} (hb : x - pairD R D n b ∈ pairVanish R f D V (n + 1)) :
    ∃ y, y - a ∈ pairVanish R f D U n ∧
      x - pairD R D n y ∈ pairVanish R f D (U ∪ V) (n + 1) := by
  let S := pair R f D
  have hd : S.d n (a - b) ∈ S.vanish (U ∩ V) (n + 1) := by
    have h := sub_mem (S.mono inter_subset_right _ hb) (S.mono inter_subset_left _ ha)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h
  obtain ⟨b', hb', hab⟩ : ∃ b', x - S.d n b' ∈ S.vanish V (n + 1) ∧
      a - b' ∈ S.vanish (U ∩ V) n := by
    cases n with
    | zero => exact ⟨b, hb, hUV _ hd⟩
    | succ m =>
      obtain ⟨z, hz⟩ := hUV _ hd
      refine ⟨b + S.d m z, ?_, ?_⟩
      · rwa [map_add, S.d_d, add_zero]
      · rwa [← sub_sub]
  obtain ⟨c, hcU, hcV⟩ := CochainSystem.exists_glue (S := S) hab
  have hxU : x - S.d n c ∈ S.vanish U (n + 1) := by
    have h := sub_mem ha (S.d_mem U n _ hcU)
    rwa [map_sub, sub_sub, add_sub_cancel] at h
  have hxV : x - S.d n c ∈ S.vanish V (n + 1) := by
    have h := sub_mem hb' (S.d_mem V n _ hcV)
    rwa [map_sub, sub_sub, add_sub_cancel] at h
  obtain ⟨y, hy, -, hy'⟩ := S.small_succ hU hV n _ hxU hxV (by
    rw [map_sub, S.d_d, sub_zero]
    exact hx)
  refine ⟨c + y, ?_, ?_⟩
  · rw [add_sub_right_comm]
    exact add_mem hcU hy
  · have h := hy'
    rwa [sub_sub, ← map_add] at h

variable {k : ℕ} {T : CochainSystem.PointTests.{0, 0, 0, 0} (pair R f D) k} {v : T.Value}
  (hloc : ∀ b : B, ∃ U : Opens B, b ∈ U ∧ ∀ V : Opens B, V ≤ U → T.Good v V)

include hloc

/-- **Uniqueness.**  If the property of the tests holds in the open subsets of a neighbourhood of
every point, a cocycle with value zero at every point is a coboundary. -/
theorem exists_primitive (x : relativeCochains R W R D (k + 1)) (hx : pairD R D (k + 1) x = 0)
    (h0 : ∀ j, T.test j x = 0) : ∃ y, pairD R D k y = x := by
  have hmem : ∀ V : Set B, pairD R D (k + 1) x ∈ pairVanish R f D V (k + 2) := fun V => by
    rw [hx]
    exact zero_mem _
  obtain ⟨y, hy⟩ := exists_top (f := f)
    (P := fun U y => x - pairD R D k y ∈ pairVanish R f D U (k + 1))
    (fun c hc hP y hy => mem_pairVanish_iSup hc fun p hp => by
      have h := sub_mem (hP p hp) ((pair R f D).d_mem p.1 k _ (hy p hp))
      rwa [map_sub, sub_sub, add_sub_cancel] at h)
    fun U a ha b _ => by
      obtain ⟨V, hb, hV⟩ := hloc b
      obtain ⟨a', ha'⟩ := (hV V le_rfl).2.1 x (hmem V) fun j _ => h0 j
      obtain ⟨y, hya, hy⟩ := exists_primitive_extending U.isOpen V.isOpen
        ((hV (U ⊓ V) inf_le_right).1 k le_rfl) (hmem _) ha ha'
      exact ⟨U ⊔ V, y, Or.inr hb, le_sup_left, hya, hy⟩
  exact ⟨y, (sub_eq_zero.1 (Subtype.ext (mem_pairVanish_univ_iff.1 hy))).symm⟩

/-- **Existence.**  If the property of the tests holds in the open subsets of a neighbourhood of
every point, some cocycle has the given value at every point. -/
theorem exists_cocycle : ∃ a : relativeCochains R W R D (k + 1), pairD R D (k + 1) a = 0 ∧
    ∀ j, T.test j a = v := by
  obtain ⟨a, ha, hav⟩ := exists_top (f := f)
    (P := fun U a => pairD R D (k + 1) a ∈ pairVanish R f D U (k + 2) ∧
      ∀ j, T.point j ∈ U → T.test j a = v)
    (fun c hc hP y hy => ⟨mem_pairVanish_iSup hc fun p hp => by
        have h := add_mem ((pair R f D).d_mem p.1 _ _ (hy p hp)) (hP p hp).1
        rwa [map_sub, sub_add_cancel] at h, fun j hj => by
      rw [← SetLike.mem_coe, Opens.coe_iSup] at hj
      obtain ⟨p, hp⟩ := mem_iUnion.1 hj
      have h := T.test_vanish j _ hp _ (hy p.1 p.2)
      rw [map_sub, sub_eq_zero] at h
      exact h.trans ((hP p.1 p.2).2 j hp)⟩)
    fun U a ha b _ => by
      obtain ⟨V, hb, hV⟩ := hloc b
      obtain ⟨-, -, b', hb', hbv⟩ := hV V le_rfl
      obtain ⟨z, hz⟩ := (hV (U ⊓ V) inf_le_right).2.1 (a - b') (by
          rw [map_sub]
          exact sub_mem ((pair R f D).mono inter_subset_left _ ha.1)
            ((pair R f D).mono inter_subset_right _ hb'))
        fun j hj => by rw [map_sub, ha.2 j hj.1, hbv j hj.2, sub_self]
      obtain ⟨x, hx, hxa, hxb⟩ := CochainSystem.exists_cocycle_union (S := pair R f D)
        U.isOpen V.isOpen ha.1 hb' hz
      refine ⟨U ⊔ V, x, Or.inr hb, le_sup_left, hxa, hx, fun j hj => hj.elim (fun hj => ?_)
        fun hj => (CochainSystem.PointTests.test_eq_of_sub_mem hxb hj).trans (hbv j hj)⟩
      exact (CochainSystem.PointTests.test_eq_of_sub_mem (y := 0)
        (by rwa [map_zero, add_zero]) hj).trans (ha.2 j hj)
  exact ⟨a, Subtype.ext (mem_pairVanish_univ_iff.1 ha), fun j => hav j trivial⟩

end Checks.ThomClass
