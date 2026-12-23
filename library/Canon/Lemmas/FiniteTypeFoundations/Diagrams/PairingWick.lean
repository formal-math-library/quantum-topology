import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GlueExpProduct

/-!
# The pairing as a weighted gluing

The pairing of two diagrams glues all legs of their disjoint union that have colours in two
copies of `S`, a pair being allowed when it joins a colour to its own copy.

## Main definitions and results

* `DiagramSpace.crossWeight`: the weight of the pairs.
* `DiagramSpace.pairing_eq_wick`: the pairing is this gluing.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

/-- A graph with named legs and colours on the left keeps them. -/
theorem keepLeft_ofSpace {L : Type} [Fintype L] [DecidableEq L] (col : L → C) (x : Space k L) :
    keepLeft k (ofSpace k (fun l => (Sum.inl (col l) : C ⊕ S)) x) = ofSpace k col x := by
  rw [show (fun l => (Sum.inl (col l) : C ⊕ S)) = Sum.inl ∘ col from rfl, ← recolour_ofSpace,
    keepLeft_recolour_inl]

/-- A graph with named legs and a colour on the right is forgotten. -/
theorem keepLeft_ofSpace_inr {L : Type} [Fintype L] [DecidableEq L] (col : L → C ⊕ S) {l : L}
    {s : S} (h : col l = Sum.inr s) (x : Space k L) : keepLeft k (ofSpace k col x) = 0 := by
  refine LinearMap.congr_fun (f := (keepLeft k).toLinearMap.comp (ofSpace k col)) (g := 0)
    (Space.hom_ext fun n G => ?_) x
  rw [LinearMap.comp_apply, ofSpace_of, AlgHom.toLinearMap_apply, keepLeft_of_inr G col h]
  rfl

variable (k S) in
open Classical in
/-- The weight that allows a pair of legs when its colours are the two copies of one colour. -/
def crossWeight : Sym2 (S ⊕ S) → k :=
  Sym2.lift ⟨fun a b => if Sum.swap a = b then 1 else 0, fun a b => by
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> simp [← h]⟩

open Classical in
theorem crossWeight_mk (a b : S ⊕ S) :
    crossWeight k S s(a, b) = if Sum.swap a = b then 1 else 0 := rfl

/-- The colours of the first factor of a pairing. -/
def pairingInl : C ⊕ S → (C ⊕ C') ⊕ (S ⊕ S) := Sum.map Sum.inl Sum.inl

/-- The colours of the second factor of a pairing. -/
def pairingInr : C' ⊕ S → (C ⊕ C') ⊕ (S ⊕ S) := Sum.map Sum.inr Sum.inr

variable {L M : Type} {c : L → C ⊕ S} {d : M → C' ⊕ S}

/-- The glued leg of the first family and its partner. -/
theorem ColourBijection.matching_inl (φ : ColourBijection c d) (a : GlueLeg c) :
    φ.matching (Sum.inl a.1) = Sum.inr (φ.1 a).1 := by
  simp [ColourBijection.matching, a.2]

/-- The glued leg of the second family and its partner. -/
theorem ColourBijection.matching_inr (φ : ColourBijection c d) (b : GlueLeg d) :
    φ.matching (Sum.inr b.1) = Sum.inl (φ.1.symm b).1 := by
  simp [ColourBijection.matching, b.2]

/-- The pairing of all legs given by a way of gluing. -/
def ColourBijection.legPairs (φ : ColourBijection c d) : LegPairs (L ⊕ M) :=
  ⟨φ.matching, φ.matching_matching⟩

/-- Different ways of gluing give different pairings. -/
theorem ColourBijection.legPairs_injective :
    Function.Injective (ColourBijection.legPairs (c := c) (d := d)) := by
  intro φ ψ h
  refine Subtype.ext (Equiv.ext fun a => Subtype.ext ?_)
  have := congrFun (congrArg Subtype.val h) (Sum.inl a.1)
  simp only [ColourBijection.legPairs, ColourBijection.matching_inl] at this
  exact Sum.inr_injective this

/-- The colours of all legs before the gluing. -/
theorem pairingColour_apply (φ : ColourBijection c d)
    (x : {z : L ⊕ M // φ.matching z = z}) :
    Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) x.1 = Sum.inl (φ.colour x) := by
  rcases x with ⟨a | b, h⟩
  · rcases hc : c a with z | s
    · simp [pairingInl, ColourBijection.colour, hc]
    · exact absurd (by simp [hc]) (φ.not_isRight_of_inl h)
  · rcases hd : d b with z | s
    · simp [pairingInr, ColourBijection.colour, hd]
    · exact absurd (by simp [hd]) (φ.not_isRight_of_inr h)

variable [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- A pairing of a way of gluing has weight one. -/
theorem pairWeight_legPairs (φ : ColourBijection c d) :
    pairWeight (fun z => rightWeight (C := C ⊕ C') (crossWeight k S)
      (z.map (Sum.elim (pairingInl ∘ c) (pairingInr ∘ d)))) φ.legPairs.1 = 1 := by
  classical
  refine Finset.prod_eq_one fun z hz => ?_
  induction z using Sym2.ind with
  | _ p q =>
    obtain ⟨hpq, hne⟩ := (mk_mem_movedPairs_iff φ.legPairs p q).mp hz
    subst hpq
    rcases p with a | b
    · have ha : (c a).isRight := by
        by_contra h
        exact hne (by simp [ColourBijection.legPairs, ColourBijection.matching, h])
      have hcol := φ.2 ⟨a, ha⟩
      obtain ⟨s, hs⟩ := Sum.isRight_iff.mp ha
      obtain ⟨t, ht⟩ := Sum.isRight_iff.mp (φ.1 ⟨a, ha⟩).2
      simp only [hs, ht, Sum.getRight?_inr, Option.some.injEq] at hcol
      have hm := φ.matching_inl ⟨a, ha⟩
      simp [ColourBijection.legPairs, hm, pairingInl, pairingInr, hs, ht, crossWeight_mk, hcol]
    · have hb : (d b).isRight := by
        by_contra h
        exact hne (by simp [ColourBijection.legPairs, ColourBijection.matching, h])
      have hcol := φ.2 (φ.1.symm ⟨b, hb⟩)
      rw [Equiv.apply_symm_apply] at hcol
      obtain ⟨s, hs⟩ := Sum.isRight_iff.mp (φ.1.symm ⟨b, hb⟩).2
      obtain ⟨t, ht⟩ := Sum.isRight_iff.mp hb
      simp only [hs, ht, Sum.getRight?_inr, Option.some.injEq] at hcol
      have hm := φ.matching_inr ⟨b, hb⟩
      simp [ColourBijection.legPairs, hm, pairingInl, pairingInr, hs, ht, crossWeight_mk, hcol]

omit [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- A pairing that glues every leg of a colour in `S` to a leg of its copy is a way of gluing. -/
theorem exists_legPairs (m : LegPairs (L ⊕ M))
    (hfix : ∀ z, m.1 z = z →
      ∃ y, Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z = (Sum.inl y : (C ⊕ C') ⊕ (S ⊕ S)))
    (hmove : ∀ z, m.1 z ≠ z → ∃ s, Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z =
      (Sum.inr s : (C ⊕ C') ⊕ (S ⊕ S)) ∧
      Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) (m.1 z) = Sum.inr (Sum.swap s)) :
    ∃ φ : ColourBijection c d, φ.legPairs = m := by
  have hL : ∀ a : GlueLeg c, ∃ b : GlueLeg d, m.1 (Sum.inl a.1) = Sum.inr b.1 ∧
      (d b.1).getRight? = (c a.1).getRight? := by
    rintro ⟨a, ha⟩
    obtain ⟨s, hs⟩ := Sum.isRight_iff.mp ha
    have hne : m.1 (Sum.inl a) ≠ Sum.inl a := fun h => by
      obtain ⟨y, hy⟩ := hfix _ h
      simp [pairingInl, hs] at hy
    obtain ⟨t, ht, ht'⟩ := hmove _ hne
    simp only [Sum.elim_inl, Function.comp_apply, hs, pairingInl, Sum.map_inr,
      Sum.inr.injEq] at ht
    subst ht
    rcases hm : m.1 (Sum.inl a) with a' | b <;> rw [hm] at ht'
    · rcases hc : c a' with z | z <;> simp [pairingInl, hc] at ht'
    · rcases hd : d b with z | z <;> simp [pairingInr, hd] at ht'
      exact ⟨⟨b, by simp [hd]⟩, rfl, by simp [hd, hs, ht']⟩
  have hR : ∀ b : GlueLeg d, ∃ a : GlueLeg c, m.1 (Sum.inr b.1) = Sum.inl a.1 := by
    rintro ⟨b, hb⟩
    obtain ⟨s, hs⟩ := Sum.isRight_iff.mp hb
    have hne : m.1 (Sum.inr b) ≠ Sum.inr b := fun h => by
      obtain ⟨y, hy⟩ := hfix _ h
      simp [pairingInr, hs] at hy
    obtain ⟨t, ht, ht'⟩ := hmove _ hne
    simp only [Sum.elim_inr, Function.comp_apply, hs, pairingInr, Sum.map_inr,
      Sum.inr.injEq] at ht
    subst ht
    rcases hm : m.1 (Sum.inr b) with a | b' <;> rw [hm] at ht'
    · rcases hc : c a with z | z <;> simp [pairingInl, hc] at ht'
      exact ⟨⟨a, by simp [hc]⟩, rfl⟩
    · rcases hd : d b' with z | z <;> simp [pairingInr, hd] at ht'
  choose f hf hfc using hL
  choose g hg using hR
  have hgf : ∀ a, g (f a) = a := fun a =>
    Subtype.ext (Sum.inl_injective (β := M) (by rw [← hg, ← hf, m.2]))
  have hfg : ∀ b, f (g b) = b := fun b =>
    Subtype.ext (Sum.inr_injective (α := L) (by rw [← hf, ← hg, m.2]))
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hfc⟩, Subtype.ext (funext fun z => ?_)⟩
  rcases z with a | b
  · by_cases ha : (c a).isRight
    · exact (ColourBijection.matching_inl _ ⟨a, ha⟩).trans (hf ⟨a, ha⟩).symm
    · have h : m.1 (Sum.inl a) = Sum.inl a := not_not.mp fun h => by
        obtain ⟨s, hs, -⟩ := hmove _ h
        rcases hc : c a with z | z <;> simp [pairingInl, hc] at hs ha
      simp [ColourBijection.legPairs, ColourBijection.matching, ha, h]
  · by_cases hb : (d b).isRight
    · exact (ColourBijection.matching_inr _ ⟨b, hb⟩).trans (hg ⟨b, hb⟩).symm
    · have h : m.1 (Sum.inr b) = Sum.inr b := not_not.mp fun h => by
        obtain ⟨s, hs, -⟩ := hmove _ h
        rcases hd : d b with z | z <;> simp [pairingInr, hd] at hs hb
      simp [ColourBijection.legPairs, ColourBijection.matching, hb, h]

omit [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] in
/-- **The pairing is a weighted gluing of the disjoint union.** -/
theorem pairing_eq_wick (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S x y =
      wick 0 (crossWeight k S) (recolour k pairingInl x * recolour k pairingInr y) := by
  classical
  have h : pairing k C C' S = ((mulHom k ((C ⊕ C') ⊕ (S ⊕ S))).compl₁₂
      (recolour k pairingInl).toLinearMap (recolour k pairingInr).toLinearMap).compr₂
        (wick 0 (crossWeight k S)) := by
    refine hom_ext fun n L _ _ G c => hom_ext fun n' M _ _ H d => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
      recolour_of, mulHom_of_of, wick_apply, glueExp_of, glueExpAt_apply, map_sum, map_smul]
    rw [pairing, lift_of, LinearMap.flip_apply, lift_of, LinearMap.flip_apply, glueAll,
      LinearMap.sum_apply, LinearMap.sum_apply]
    refine Fintype.sum_of_injective ColourBijection.legPairs ColourBijection.legPairs_injective
      _ _ (fun m hm => ?_) fun φ => ?_
    · by_cases hfix : ∀ z, m.1 z = z → ∃ y, Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z =
          (Sum.inl y : (C ⊕ C') ⊕ (S ⊕ S))
      · obtain ⟨z, hz, hcol⟩ : ∃ z, m.1 z ≠ z ∧ ∀ s,
            Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z =
              (Sum.inr s : (C ⊕ C') ⊕ (S ⊕ S)) →
            Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) (m.1 z) ≠ Sum.inr (Sum.swap s) := by
          by_contra hne
          push Not at hne
          exact hm (exists_legPairs m hfix hne)
        rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs hz) ?_, zero_smul]
        rw [Sym2.map_mk]
        rcases h1 : Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z with y | s
        · exact rightWeight_inl _ _ _
        rcases h2 : Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) (m.1 z) with y | t
        · exact rightWeight_inl' _ _ _
        rw [rightWeight_inr, crossWeight_mk, if_neg]
        exact fun e => hcol s h1 (h2.trans (congrArg Sum.inr e.symm))
      · push Not at hfix
        obtain ⟨z, hz, hcol⟩ := hfix
        rcases h1 : Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) z with y | s
        · exact absurd h1 (hcol y)
        rw [keepLeft_ofSpace_inr _ (l := ⟨z, hz⟩) h1, smul_zero]
    · rw [pairWeight_legPairs φ, one_smul,
        show (fun y : {z : L ⊕ M // φ.legPairs.1 z = z} =>
          Sum.elim (pairingInl ∘ c) (pairingInr ∘ d) y.1) = fun y => Sum.inl (φ.colour y) from
          funext (pairingColour_apply φ), ← Space.union_cls_cls]
      exact (keepLeft_ofSpace φ.colour (Space.contract k 0 φ.matching φ.matching_matching
        (Space.union k (G.cls k) (H.cls k)))).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

end DiagramSpace

end FiniteTypeFoundations

end
