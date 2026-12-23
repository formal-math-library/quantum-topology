import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.ClosedGraphs
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.PointFunctions
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness

/-!
# Endomorphisms of the unit of the diagrammatic category

In the diagrammatic Bott–Samelson category of a realization the multiples of the identity of an
object by different scalars are different. For a finite Coxeter group with two or three simple
reflections every endomorphism of the unit object is a scalar multiple of the identity, and the
morphisms from the unit object to its shifts are the boxes.
-/

noncomputable section

open Module CategoryTheory CoxeterMatrix CoxeterMatrix.Realization
open CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {hb : P.IsBalanced} {hd : P.IsDemazureSurjective}

/-- A multiple of the identity is the class of the multiple of the empty graph. -/
theorem smul_id_eq (X : DiagrammaticBottSamelsonCategory P cs hb hd) (t : k) :
    t • 𝟙 X = homMk X X (t • 1) (Submodule.smul_mem _ t (by
      rw [sub_self]; exact one_mem_graphCombinations X.word)) :=
  rfl

/-- Different scalars give different multiples of the identity. -/
theorem smul_id_injective (X : DiagrammaticBottSamelsonCategory P cs hb hd) :
    Function.Injective fun t : k => t • 𝟙 X := by
  intro t t' ht
  simp only [smul_id_eq] at ht
  have h1 := matrixEntry_eq_zero_of_mem_relationCombinations hd (homMk_eq_homMk_iff.1 ht)
    (e := List.replicate X.word.length false) (f := List.replicate X.word.length false)
    (by simp) (by simp)
  rw [map_sub, map_smul, map_smul, ← word_nil, matrixEntry_word, sub_eq_zero, wordEntry, if_pos rfl,
    Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
    IsScalarTower.algebraMap_apply k (SymmetricAlgebra k (Dual k h)),
    IsScalarTower.algebraMap_apply k (SymmetricAlgebra k (Dual k h))] at h1
  exact (SymmetricAlgebra.algebraMap_leftInverse _).injective (IsFractionRing.injective _ _ h1)

/-- The identity of an object is not zero. -/
theorem id_ne_zero (X : DiagrammaticBottSamelsonCategory P cs hb hd) : 𝟙 X ≠ 0 := fun h =>
  one_ne_zero (smul_id_injective X (a₁ := (1 : k)) (a₂ := 0) (by simp [h]))

omit [IsDomain k] [Module.Free k h] [Module.Finite k h] in
/-- The polynomials of degree zero are the constants. -/
theorem exists_algebraMap_eq {p : SymmetricAlgebra k (Dual k h)}
    (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) 0) :
    ∃ t : k, algebraMap k _ t = p := by
  have h1 : SymmetricAlgebra.doubledIntGrading k (Dual k h) 0 ≤ 1 :=
    iSup₂_le fun n hn => by
      obtain rfl : n = 0 := by omega
      rw [pow_zero]
  exact Submodule.mem_one.1 (h1 hp)

/-- Combinations of closed graphs with the same localization matrix define the same morphism, for a
finite Coxeter group with two or three simple reflections. -/
theorem sub_mem_relationCombinations [Finite W] (hd : P.IsDemazureSurjective)
    (hB : Nat.card B = 2 ∨ Nat.card B = 3) {n : ℤ} {c d : P.LayerAlgebra}
    (hc : c ∈ P.graphCombinations [] [] n) (hc' : d ∈ P.graphCombinations [] [] n)
    (h : matrixEntry cs [] [] c = matrixEntry cs [] [] d) :
    c - d ∈ P.relationCombinations cs [] [] n := by
  classical
  have := Fintype.ofFinite B
  refine relation_mem_relationCombinations (IsDefiningRelation.multiColour Finset.univ
    (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]) inferInstance
    (fun s _ => hd.root_ne_zero s) (by simp) (by simp) ?_ ?_)
  · have h1 : {ls : List P.Layer | IsGraph ls [] [] n} ⊆
        {ls | IsGraph ls [] [] n ∧ UsesColours Finset.univ ls} :=
      fun ls hls => ⟨hls, fun a _ s _ => Finset.mem_univ s⟩
    exact Submodule.span_mono (Set.image_mono h1) (sub_mem hc hc')
  · intro e f he hf
    obtain rfl := List.length_eq_zero_iff.1 he
    obtain rfl := List.length_eq_zero_iff.1 hf
    rw [map_sub, h, sub_self]

/-- For a finite Coxeter group with two or three simple reflections the morphisms between the shifts
of the unit object are the boxes. -/
theorem exists_box_eq [Finite W] (hB : Nat.card B = 2 ∨ Nat.card B = 3)
    (hF : ∀ s t : B, s ≠ t → M s t ≠ 0 → HasPointFunction P cs s t) {a b : ℤ}
    (φ : (mk [] a : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] b) :
    ∃ p : SymmetricAlgebra.doubledIntGrading k (Dual k h) (b - a),
      φ = homMk (mk [] a) (mk [] b) (Realization.word [⟨[], .box (b - a) p, []⟩])
        (word_mem (IsGraph.single (⟨[], .box (b - a) p, []⟩ : P.Layer))) := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk φ
  obtain ⟨p, hp, h1⟩ := exists_matrixEntry_eq (preservesCoordinates hd hF) hc
  refine ⟨⟨p, hp⟩, homMk_eq_homMk_iff.2 (sub_mem_relationCombinations hd hB hc
    (word_mem (IsGraph.single (⟨[], .box (b - a) ⟨p, hp⟩, []⟩ : P.Layer))) ?_)⟩
  rw [h1, matrixEntry_word]
  simp [wordEntry, Layer.top, Generator.top, bitLists, Layer.entry_box, Generator.entry,
    subexpression, fractionAction_one]

/-- For a finite Coxeter group with two or three simple reflections every endomorphism of the unit
object is a scalar multiple of the identity. -/
theorem exists_eq_smul_id [Finite W] (hB : Nat.card B = 2 ∨ Nat.card B = 3)
    (hF : ∀ s t : B, s ≠ t → M s t ≠ 0 → HasPointFunction P cs s t) {n : ℤ}
    (φ : (mk [] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] n) :
    ∃ t : k, φ = t • 𝟙 _ := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk φ
  obtain ⟨p, hp, h1⟩ := exists_matrixEntry_eq (preservesCoordinates hd hF) hc
  rw [shift_mk, sub_self] at hp
  obtain ⟨t, rfl⟩ := exists_algebraMap_eq hp
  refine ⟨t, ?_⟩
  rw [smul_id_eq, homMk_eq_homMk_iff]
  refine sub_mem_relationCombinations hd hB hc (Submodule.smul_mem _ t (by
    rw [sub_self]; exact one_mem_graphCombinations _)) ?_
  rw [h1, map_smul, ← word_nil, matrixEntry_word]
  simp [wordEntry, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

omit [Finite B] in
/-- For Coxeter systems with all `m_st` at most `3` the condition on the vertices holds as soon as
for any two colours there is a linear form with the values `0` and `1` at their coroots. -/
theorem hasPointFunction_of_le_three (hb : P.IsBalanced) (hd : P.IsDemazureSurjective) {s t : B}
    (hst : s ≠ t) (hm : M s t ≠ 0) (h3 : M s t ≤ 3)
    (hϖ : ∀ s t : B, s ≠ t → ∃ ϖ : Dual k h, ϖ (P.coroot s) = 0 ∧ ϖ (P.coroot t) = 1) :
    HasPointFunction P cs s t := by
  refine hasPointFunction hd hm (hϖ s t hst) (hϖ t s hst.symm) fun j h0 hj => ?_
  have h1 := hb s t hst hm (Set.mem_univ _)
  obtain rfl | ⟨rfl, h2⟩ : j = 1 ∨ j = 2 ∧ M s t = 3 := by omega
  · exact ⟨isUnit_one, isUnit_one⟩
  · rw [h2] at h1
    rw [h1]
    exact ⟨isUnit_one, isUnit_one⟩

/-- For a finite Coxeter group with two or three simple reflections and all `m_st` at most `3` every
endomorphism of the unit object is a scalar multiple of the identity, as soon as for any two colours
there is a linear form with the values `0` and `1` at their coroots. -/
theorem exists_eq_smul_id_of_le_three [Finite W] (hB : Nat.card B = 2 ∨ Nat.card B = 3)
    (h3 : ∀ s t : B, M s t ≤ 3)
    (hϖ : ∀ s t : B, s ≠ t → ∃ ϖ : Dual k h, ϖ (P.coroot s) = 0 ∧ ϖ (P.coroot t) = 1) {n : ℤ}
    (φ : (mk [] n : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] n) :
    ∃ t : k, φ = t • 𝟙 _ :=
  exists_eq_smul_id hB
    (fun s t hst hm => hasPointFunction_of_le_three hb hd hst hm (h3 s t) hϖ) φ

end ComplementaryLemmas.DiagrammaticUnit
