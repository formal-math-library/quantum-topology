/-
Decorated complexes with points of walls put on lines.
-/
import Canon.Lemmas.AdditionalLemmas.RTDefect.FramedLine
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureSet

/-!
# Lines through points of walls

A line at which a wall meets itself, as it would without the line, can be put through every point of
this wall.

## Main results

* `AdditionalLemmas.RTDefect.isDefectSphere_pierce_wall`: on a sphere any point of the wall can be put on
  the line.
* `AdditionalLemmas.RTDefect.fold_framedLine`: a line in a transparent wall is of this kind.
-/

open CategoryTheory TensorCat Finset DefectTQFT DefectTQFT.RTDefect DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace AdditionalLemmas.RTDefect

/-- The word of a circle with two points of one wall, of different signs. -/
theorem word_isRotated_of_hasTwoPoints {L : Fin 4 → Type u} {U : StratifiedComplex L 2}
    (C : CyclicOrder U) {w : L 2} (h : U.HasTwoPoints ⟨2, w⟩)
    (hw : ∀ u y, U.label {u} = some ⟨2, y⟩ → y = w) : C.word ~r [(w, 1), (w, -1)] := by
  obtain ⟨a, b, hab, hl, ho⟩ := h
  obtain ⟨l, -, hn, hm, -, hf⟩ := FurtherNotions.RTDefect.exists_list_word C (r := fun _ _ => True)
    fun _ => trivial
  let f := FurtherNotions.RTDefect.wallLetter U
  have hfa {u : ℕ} (hu : u = a ∨ u = b) : f u = some (w, U.orient {u}) :=
    FurtherNotions.RTDefect.wallLetter_eq_some.2 ⟨(hl u).2 hu, rfl⟩
  have hfn {u : ℕ} (hu : ¬ (u = a ∨ u = b)) : f u = none := by
    by_contra h
    obtain ⟨⟨y, s⟩, hy⟩ := Option.ne_none_iff_exists'.1 h
    have hy := (FurtherNotions.RTDefect.wallLetter_eq_some.1 hy).1
    obtain rfl := hw u y hy
    exact hu ((hl u).1 hy)
  have hfl : l.filterMap f = (l.filter fun u => u = a ∨ u = b).filterMap f := by
    rw [List.filterMap_filter]
    refine List.filterMap_congr fun u _ => ?_
    by_cases hu : u = a ∨ u = b
    · simp [hu]
    · simp [hu, hfn hu]
  have hp : (l.filter fun u => u = a ∨ u = b).Perm [a, b] := by
    refine (List.perm_ext_iff_of_nodup (hn.filter _) (by simp [hab])).2 fun u => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
      and_iff_right_iff_imp]
    exact fun hu => (hm u).2 (mem_faces.2 (by rw [(hl u).2 hu]; rfl))
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, l.filterMap f = [(w, s), (w, -s)] := by
    have key {x y : ℕ} (hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
        ∃ s : ℤˣ, [x, y].filterMap f = [(w, s), (w, -s)] := by
      refine ⟨U.orient {x}, ?_⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hfa, ho]
      · simp [hfa, ho]
    rw [hfl]
    generalize (l.filter fun u => u = a ∨ u = b) = m at hp
    match m, hp.length_eq with
    | [x, y], _ =>
      have hx := hp.mem_iff (a := x)
      have hy := hp.mem_iff (a := y)
      have hne : x ≠ y := fun e => by
        have := hp.nodup_iff.2 (by simp [hab])
        simp [e] at this
      refine key ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, true_or, or_true, true_iff] at hx hy
      grind
  have hf' := congrArg (fun l => (l.reverse).map fun p : L 2 × ℤˣ => (p.1, -p.2)) (hf.symm.trans hs)
  have hC : C.word = [(w, s), (w, -s)] := by
    simpa [Function.comp_def] using hf'
  rw [hC]
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact .refl _
  · simpa using List.isRotated_append (l := [(w, (-1 : ℤˣ))]) (l' := [(w, 1)])

variable {D : DefectTQFT.DefectData.{u} 3} {P : StratifiedComplex D.Label 1} {v : ℕ} {w : D.Label 2}

/-- Around a point of a wall on a decorated sphere there are two points of this wall, of different
signs, and no others. -/
theorem hasTwoPoints_link (hP : IsModelledAt D.adjacency P v) (hw : P.label {v} = some ⟨2, w⟩) :
    (P.link v).HasTwoPoints ⟨2, w⟩ ∧ ∀ u y, (P.link v).label {u} = some ⟨2, y⟩ → y = w := by
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, -, -, -, -, ⟨e⟩⟩⟩ := hP
  · exact absurd (congrArg (fun y : Σ i, D.Label i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hw))) (by rw [hl]; norm_num)
  obtain ⟨rfl, hy⟩ : j = 2 ∧ HEq y w := by
    obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hw))
    exact ⟨Fin.castSucc_injective _ h, h'⟩
  obtain rfl := eq_of_heq hy
  refine ⟨(hasTwoPoints_joinSphere (x := (⟨2, y⟩ : Σ i, D.Label i)) o K rfl).of_iso e rfl,
    fun u c hc => ?_⟩
  obtain ⟨t, ht⟩ := Equivalent.exists_label ⟨e⟩ ⟨_, hc⟩
  obtain ⟨-, -, -, ⟨-, h⟩ | ⟨hne, h⟩⟩ := label_joinSphere_eq ht
  · exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm
  · exact absurd (K.card_le h) (by simpa using hne)

/-- If a wall meets itself at a line, any point of this wall on a decorated sphere can be put on the
line. -/
theorem isDefectSphere_pierce_wall (A : AdjacencyReading D)
    (hP : IsDefectSphere D.adjacency (i := 0) P) (hv : v ∈ P.vertices)
    (hw : P.label {v} = some ⟨2, w⟩) {x : D.Label 1}
    (hx : A.fold x = .inr ([(w, 1), (w, -1)] : List (D.Label 2 × ℤˣ))) (ε : ℤˣ) :
    IsDefectSphere D.adjacency (i := 0) (pierce P hv x ε) := by
  refine ⟨fun u hu => ?_, underlying_pierce hv x ε ▸ hP.2⟩
  rcases eq_or_ne v u with rfl | hne
  swap
  · have hne' : ({u} : Finset ℕ) ≠ {v} := fun h => hne (singleton_injective h).symm
    obtain ⟨y, o, hy, hc, hm⟩ := hP.1 u (show {u} ∈ P.faces from faces_pierce hv x ε ▸ hu)
    refine ⟨y, o, (pierce_of_ne hv x ε hne').1.trans hy, hc, ?_⟩
    rwa [(pierce_of_ne hv x ε hne').2, link_pierce]
  obtain ⟨S, hS, a, l, hl, ⟨ψ⟩⟩ := A.line_sphere x
  have hl' : l ~r [(w, 1), (w, -1)] := by
    rw [hl] at hx
    split_ifs at hx
    exact Cycle.coe_eq_coe.1 (Sum.inr.inj hx)
  have hL := isDefectSphere_link hP hv
  obtain ⟨Q⟩ := exists_cyclicOrder hL A.adjacency_surface
  have hQ : Q.IsColoured A.source A.target := Q.label_cases hL.1 A.adjacency_surface
  obtain ⟨h₂, hw'⟩ := hasTwoPoints_link (hP.1 v hv) hw
  have hne : l ≠ [] := fun h => by simp [h] at hl'
  have hword := (word_isRotated_of_hasTwoPoints Q h₂ hw').trans hl'.symm
  have hrev : Q.reverse.word ~r l := by
    rw [Q.word_reverse]
    refine .trans ?_ hl'.symm
    simpa using ((word_isRotated_of_hasTwoPoints Q h₂ hw').map fun p => (p.1, -p.2)).reverse
  obtain ⟨em, -⟩ := exists_iso_map S (f := (2 * · + 1)) fun a _ b _ h => by simpa using h
  have hmap : Equivalent S (joinSphere 2 ⟨1, x⟩ (-1) S) :=
    (joinSphere_line_eq_map x S).symm ▸ ⟨em⟩
  refine ⟨⟨1, x⟩, ε, (pierce_self hv x ε).1, le_rfl, .inr ⟨1, x, 1, S, rfl, hS, fun _ => ?_,
    fun _ => rfl, fun h0 => absurd h0 (by norm_num), ?_⟩⟩
  · rw [mul_one, (pierce_self hv x ε).2]
  · rw [link_pierce]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have h := (Q.reverse.equivalent_of_chart (Q.isColoured_reverse hQ) ψ hrev fun h =>
        absurd h hne).map Iso.reverse
      have h' := equivalence_equivalent.trans h (hmap.map Iso.reverse)
      rwa [involutive_reverse, reverse_joinSphere, neg_neg] at h'
    · exact equivalence_equivalent.trans (Q.equivalent_of_chart hQ ψ hword fun h => absurd h hne)
        hmap

section Lines

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- At a line in the transparent wall of a region this wall meets itself. -/
theorem fold_framedLine (A : AdjacencyReading (higherData P E)) {r : ι} (X : C r)
    (h : IsRibbon (regionProduct E (insideRegions r 2)).twist) :
    let w : (higherData P E).Label 2 :=
      (transparentWall P (mem_insideRegions r 2) (mem_insideRegions r 2)).1
    A.fold (framedLine P E r X h) =
      .inr ([(w, 1), (w, -1)] : List ((higherData P E).Label 2 × ℤˣ)) := by
  intro w
  let x := framedLine P E r X h
  refine (DefectFold.fold_reversedCircle A (fun i => ((x.wall i).1, x.sign i))
    (fun j => x.region (Fin.ofNat _ (j + 1))) x rfl
    (isDefectSphere_lineCircle _ _ _ x).reverse).trans ((if_neg two_ne_zero).trans ?_)
  exact congrArg Sum.inr (Cycle.coe_eq_coe.2
    (List.isRotated_append (l := [(w, (-1 : ℤˣ))]) (l' := [(w, 1)])))

end Lines

end AdditionalLemmas.RTDefect

end
