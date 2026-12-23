import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.FareySet.CornerQuotient
import Canon.Lemmas.FareySet.Faces

/-!
# Every lifted triangulation with finitely many edges lies over a triangulated surface

A family of labelled pairs of cusps with the laws of `FareySet.IdealTriangulation` other than the
last, and finitely many indices, lies over an ideal triangulation of a space in the sense of
`FareySet.IdealTriangulation.HasCornerMap`: the faces of the lifted triangulation, modulo the
group, are finitely many triangles, and the space glued from them along the sides with the same
index is the one that is covered.

## Main results

* `FareySet.IdealTriangulation.exists_hasCornerMap_of_laws`: a family of labelled pairs of cusps
  with the laws of an ideal triangulation and finitely many indices lies over an ideal
  triangulation of some space.
* `FareySet.IdealTriangulation.finite_index`: an ideal triangulation has finitely many edges.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

/-- A corner is determined by its first two cusps, when pairs with an index do not cross: a face
is determined by one of its sides and the side of it on which it lies. -/
theorem IsCorner.unique {label : Sym2 C → Option ι}
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    {v x y y' : C} (h : IsCorner label v x y) (h' : IsCorner label v x y') : y = y' :=
  face_unique_of_label not_crosses h.1.cyclic_left h'.1.cyclic_left h.2.2.1 h.2.2.2 h'.2.2.1
    h'.2.2.2

/-- Every index is the index of the first side of a corner, for a labelling with the laws of an
ideal triangulation. -/
theorem exists_isCorner_label {label : Sym2 C → Option ι}
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) (i : ι) :
    ∃ v x y, IsCorner label v x y ∧ label s(v, x) = some i := by
  obtain ⟨s, hs⟩ := exists_label_eq i
  induction s using Sym2.ind with
  | _ a b =>
    have hedge : (label s(a, b)).isSome := by rw [hs]; rfl
    have hab : a ≠ b := by
      rintro rfl
      rw [label_eq_none_of_isDiag s(a, a) (Sym2.mk_isDiag_iff.mpr rfl)] at hs
      exact Option.some_ne_none i hs.symm
    obtain ⟨c, hca, hcb⟩ : ∃ c, c ≠ a ∧ c ≠ b := by
      obtain ⟨p, q, r, hpq, hqr, hpr⟩ := exists_three
      by_contra hcon
      push Not at hcon
      have key : ∀ c : C, c = a ∨ c = b := fun c => by
        by_cases h : c = a
        · exact Or.inl h
        · exact Or.inr (hcon c h)
      rcases key p with hp | hp <;> rcases key q with hq | hq <;> rcases key r with hr | hr
      · exact hpq (hp.trans hq.symm)
      · exact hpq (hp.trans hq.symm)
      · exact hpr (hp.trans hr.symm)
      · exact hqr (hq.trans hr.symm)
      · exact hqr (hq.trans hr.symm)
      · exact hpr (hp.trans hr.symm)
      · exact hpq (hp.trans hq.symm)
      · exact hpq (hp.trans hq.symm)
    rcases sbtw_or_sbtw (o := a) (a := c) (b := b) hca.symm hab hcb with h | h
    · obtain ⟨z, hz, h1, h2⟩ :=
        exists_face_of_label not_crosses finite_crosses exists_crosses hedge h
      refine ⟨b, a, z, ⟨hz.cyclic_right, ?_, h1, h2⟩, ?_⟩
      · rw [Sym2.eq_swap]
        exact hedge
      · rwa [Sym2.eq_swap]
    · have hedge' : (label s(b, a)).isSome := by rwa [Sym2.eq_swap]
      obtain ⟨z, hz, h1, h2⟩ :=
        exists_face_of_label not_crosses finite_crosses exists_crosses hedge' h.cyclic_left
      exact ⟨a, b, z, ⟨hz.cyclic_right, hedge, h1, h2⟩, hs⟩

/-- **A lifted triangulation with finitely many indices lies over a triangulated surface.**
Let `label` give indices in a finite set to pairs of cusps, with the laws of an ideal
triangulation other than the last.  Then the faces of the lifted triangulation modulo the group
are finitely many triangles, and the space glued from them along the sides with the same index
carries an ideal triangulation whose faces are the lifted faces modulo the group. -/
theorem exists_hasCornerMap_of_laws [Finite ι] (label : Sym2 C → Option ι)
    (eq_one_of_smul_eq : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)
    (eq_one_of_pow_eq_one : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1)
    (btw_smul : ∀ (g : G) (a b c : C), btw a b c → btw (g • a) (g • b) (g • c))
    (label_smul : ∀ (g : G) (s : Sym2 C), label (Sym2.map (fun x => g • x) s) = label s)
    (exists_smul_eq : ∀ (s t : Sym2 C) (i : ι), label s = some i → label t = some i →
      ∃ g : G, Sym2.map (fun x => g • x) s = t)
    (exists_label_eq : ∀ i : ι, ∃ s : Sym2 C, label s = some i)
    (label_eq_none_of_isDiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) :
    ∃ (S : Type) (_ : TopologicalSpace S), HasCornerMap S G label := by
  have hcorner := exists_isCorner_label exists_label_eq label_eq_none_of_isDiag not_crosses
    finite_crosses exists_crosses exists_three
  -- there is an index, the index of an edge between two of three cusps or of one crossing them
  obtain ⟨i⟩ : Nonempty ι := by
    obtain ⟨a, b, -, hab, -, -⟩ := exists_three
    cases h : label s(a, b) with
    | some i => exact ⟨i⟩
    | none =>
      obtain ⟨u, v, huv, -, -⟩ := exists_isSome_crosses exists_crosses hab h
      obtain ⟨i, -⟩ := Option.isSome_iff_exists.mp huv
      exact ⟨i⟩
  obtain ⟨v, x, y, h, -⟩ := hcorner i
  obtain ⟨S, _, h⟩ := exists_surface_of_corners label btw_smul eq_one_of_smul_eq
    eq_one_of_pow_eq_one label_smul exists_smul_eq ⟨v, x, y, h⟩
    (fun _ _ _ _ h h' => IsCorner.unique not_crosses h h') hcorner
  exact ⟨S, _, h⟩

/-- An ideal triangulation has finitely many edges: they are the sides of the finitely many
faces of the triangulation of the surface of which it is the lift. -/
theorem finite_index (T : IdealTriangulation G p cusp ι) : Finite ι := by
  obtain ⟨n, T₀, -⟩ := T.hasCornerMap
  exact Finite.of_surjective (fun p : Fin n × Fin 3 => T₀.side p.1 p.2) fun i => by
    obtain ⟨f, k, h⟩ := T₀.side_surjective i
    exact ⟨(f, k), h⟩

end IdealTriangulation

end FareySet
