/-
The pieces of wall of a sphere and their strands.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.Ribbonisation
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique
import Canon.Lemmas.FurtherNotions.RTDefect.RowColours

/-!
# The strands across the pieces of wall

## Main results

* `DefectTQFT.RTDefect.IsPieceDrawing.unique`: every piece of wall has one strand.
* `DefectTQFT.RTDefect.exists_pieceDrawings`: the strands of all pieces.
* `DefectTQFT.RTDefect.mem_pieceDrawings`: they are all strands across pieces.
-/

open ComplementaryLemmas.RTDefect BordismPresentation.ModularFunctor CategoryTheory FurtherNotions.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- A wall is met once at a puncture. -/
theorem nodup_around (b : Bool) (i : Fin (d.marks b).length) : (d.around b i).Nodup := by
  obtain ⟨star, hs, hn, -⟩ := (d.isPuncture b i).isAround.2
  exact (List.nodup_cons.1 (hn.sublist hs)).2

variable [LeftRigidCategory (regionProduct E d.regions).carrier] {h : IsEquator d left right back}

/-- Every piece of wall has one strand. -/
theorem IsPieceDrawing.unique {l : List ℕ} {e e' : RibbonDiagramB _ _ _}
    (he : IsPieceDrawing h l e) (he' : IsPieceDrawing h l e') : e = e' := by
  obtain ⟨b, c, i, j, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi, hj, rfl⟩ := he
  obtain ⟨b', c', i', j', m', n', u', t', w', s', x, x', hm', hn', hx, hx', -, hi', hj', rfl⟩ := he'
  have hfirst {l : List ℕ} {x y x' y' : ℕ} (h : [x, y] <+: l) (h' : [x', y'] <+: l) :
      x = x' ∧ y = y' := by
    obtain ⟨r, rfl⟩ := h
    obtain ⟨r', h⟩ := h'
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨h.1.symm, h.2.1.symm⟩
  obtain ⟨h₁, rfl⟩ := hfirst hi hi'
  obtain ⟨rfl, h₁⟩ := eq_of_marks_eq h.toEquatorialSphere h₁
  obtain rfl := Fin.ext h₁
  obtain ⟨h₁, rfl⟩ := hfirst hj hj'
  obtain ⟨rfl, h₁⟩ := eq_of_marks_eq h.toEquatorialSphere h₁
  obtain rfl := Fin.ext h₁
  have hnth {l : List ℕ} (hl : l.Nodup) {m m' u : ℕ} (h : l[m]? = some u) (h' : l[m']? = some u) :
      m = m' := by
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨hm', h'⟩ := List.getElem?_eq_some_iff.1 h'
    exact (hl.getElem_inj_iff.1 h').symm
  obtain rfl := hnth (nodup_around b i) hm hm'
  obtain rfl := hnth (nodup_around c j) hn hn'
  cases Option.some.inj (ha.symm.trans hx)
  cases Option.some.inj (ha'.symm.trans hx')
  rfl

variable (h) in
/-- There are finitely many pieces of wall. -/
theorem finite_pieces : {l | ∃ e, IsPieceDrawing h l e}.Finite := by
  classical
  let q (b) (i : Fin (d.marks b).length) (u : ℕ) (l : List ℕ) : Prop :=
    IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks b)[i], u] <+: l
  let f (x : Σ b, Σ i : Fin (d.marks b).length, Fin (d.around b i).length) : List ℕ :=
    if hx : ∃ l, q x.1 x.2.1 (d.around x.1 x.2.1)[x.2.2] l then hx.choose else []
  refine (Set.finite_range f).subset ?_
  rintro l ⟨e, b, c, i, j, m, n, u, t, w, s, a, a', hm, -, -, -, hl, hi, -⟩
  obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
  have hx : ∃ l, q b i (d.around b i)[m] l := ⟨l, hl, hi⟩
  have hM (v : ℕ) (x) (hv : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨_, d.mem_marks v x hv⟩
  refine ⟨⟨b, i, m, hm'⟩, (dif_pos hx).trans ?_⟩
  exact eq_of_isPiece (isDefectSphere_sphere h.toEquatorialSphere).1 hM hx.choose_spec.1 hl
    hx.choose_spec.2.isInfix hi.isInfix

variable (h) in
/-- The pieces of wall with their strands. -/
theorem exists_pieceDrawings : ∃ (ls : List (List ℕ)) (es : List (RibbonDiagramB _ _ _)),
    ls.Nodup ∧ (∀ l, l ∈ ls ↔ ∃ e, IsPieceDrawing h l e) ∧ ls.Forall₂ (IsPieceDrawing h) es := by
  have : Nonempty (RibbonDiagramB (regionProduct E d.regions).carrier
      (wordRow (List.ofFn (endRow d))) (wordRow (List.ofFn (endRow d)))) := ⟨.id _⟩
  choose! g hg using fun l (hl : ∃ e, IsPieceDrawing h l e) => hl
  refine ⟨(finite_pieces h).toFinset.toList, _, Finset.nodup_toList _, fun l => by simp,
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun l hl => hg l ?_)⟩
  simpa using hl

/-- The strands of the pieces of wall are all strands across pieces. -/
theorem mem_pieceDrawings {ls : List (List ℕ)} {es : List (RibbonDiagramB _ _ _)}
    (hl : ∀ l, l ∈ ls ↔ ∃ e, IsPieceDrawing h l e) (hf : ls.Forall₂ (IsPieceDrawing h) es)
    {e : RibbonDiagramB _ _ _} : e ∈ es ↔ ∃ l, IsPieceDrawing h l e := by
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, hf.get (hf.length_eq ▸ hi) hi⟩
  · rintro ⟨l, he⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl l).2 ⟨e, he⟩)
    rw [he.unique (hf.get hi (hf.length_eq ▸ hi))]
    exact List.get_mem _ _

end DefectTQFT.RTDefect

end
