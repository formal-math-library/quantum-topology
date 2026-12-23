/-
The values of the strands across pieces of wall.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.EquatorStrands
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.PieceDrawings
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# The values of the strands across pieces of wall

The strand of a piece of wall is drawn beside the row of all punctures.  Its value changes the
states of the sphere as the cylinder over the sphere does along this piece.

## Main definitions

* `DefectTQFT.RTDefect.IsValue d e p`: the drawing `e` changes the states as `p` does.

## Main results

* `DefectTQFT.RTDefect.IsPieceDrawing.exists_isPieceStrand`: the strand of a piece of wall.
* `DefectTQFT.RTDefect.exists_pieceStrands`: the strands of all pieces of wall.
-/

open ComplementaryLemmas.RTDefect BordismPresentation.ModularFunctor CategoryTheory MonoidalCategory
  FurtherNotions.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  [LeftRigidCategory (regionProduct E d.regions).carrier] {h : IsEquator d left right back}

open MappingCylinder

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj wallFrobenius

variable (d) in
/-- The value of the drawing `e` on the row of punctures changes the states as `p` does. -/
def IsValue (e : RibbonDiagramB (regionProduct E d.regions).carrier
      (wordRow (List.ofFn (endRow d))) (wordRow (List.ofFn (endRow d))))
    (p : ((orderedTensor fun i => (d.strand false i).obj) ⟶
        orderedTensor fun i => (d.strand true i).obj) →
      ((orderedTensor fun i => (d.strand false i).obj) ⟶
        orderedTensor fun i => (d.strand true i).obj)) : Prop :=
  ∀ u, equatorEquiv d (p u) ≫ eqToHom (obj_wordRow_ofFn _).symm =
    (equatorEquiv d u ≫ eqToHom (obj_wordRow_ofFn _).symm) ≫
      e.eval (regionProduct E d.regions).twist

section Piece

open MonObj ComonObj

variable {b c : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length} {l : List ℕ}
  {m n u t : ℕ} {w : WallAmong P d.regions} {s : ℤˣ}
  {a : (w.mon E).X ⊗ (d.strand b i).obj ⟶ (d.strand b i).obj}
  {a' : (w.mon E).X ⊗ (d.strand c j).obj ⟶ (d.strand c j).obj}

/-- The value of the strand of a piece of wall. -/
theorem isValue_strandDiagram (hm : (d.around b i)[m]? = some u) (hn : (d.around c j)[n]? = some t)
    (ha : (d.strand b i).actions[m]? = some ⟨w, if b then -1 else 1, a⟩)
    (ha' : (d.strand c j).actions[n]? = some ⟨w, s, a'⟩)
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks b)[i], u] <+: l)
    (hj : [(d.marks c)[j], t] <+: l.reverse) {p : Module.End k _}
    (hp : ⇑p = alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist
      (η ≫ Δ[(w.mon E).X]) (h.toEquatorialSphere.back b i) m n b c i j a a') :
    IsValue d (strandDiagram (m < back b i) (η ≫ Δ[(w.mon E).X]) (endRow d) (place ⟨b, i⟩)
      (place ⟨c, j⟩) (rowTurn (regionProduct E d.regions).twist (m < back b i) (place ⟨b, i⟩)
        (place ⟨c, j⟩) (if b then m else n) (if b then n else m) (w.mon E).X ▷ _ ≫
          endAct d (m < back b i) (if b then -1 else 1) ⟨b, i⟩ a)
      (endAct d (m < back b i) s ⟨c, j⟩ a')) p := by
  intro f
  let d' := h.toEquatorialSphere
  have hb : decide (m < back b i) = decide (m < d'.back b i) := by
    simp [d', EquatorialSphere.back, (List.getElem?_eq_some_iff.1 hm).1]
  have hs : s = if c then 1 else -1 := by
    have h₁ := mem_ends_iff_getElem? (d := d').2 ⟨m, hm, ha, rfl⟩
    have h₂ := mem_ends_iff_getElem? (d := d').2 ⟨n, hn, ha', rfl⟩
    rw [← behind_eq_of_isPiece d' hl hi hj (List.of_mem_zip h₁).1 (List.of_mem_zip h₂).1] at h₂
    exact sign_of_isPiece h₁ h₂ rfl hl hi hj
  have hmn : (⟨b, i⟩ : Puncture d.marks) = ⟨c, j⟩ → m ≠ n := by
    rintro h rfl
    cases h
    obtain rfl := Option.some.inj (hm.symm.trans hn)
    exact iff_not_self (isInward_of_isPiece d' hl hi hj)
  refine (congrArg (· ≫ eqToHom _) ((congrArg (equatorEquiv d) (congrFun hp f)).trans
    (equatorEquiv_alongWall hmn rfl hs ha ha' (d'.back b i) _ f))).trans ?_
  rw [eval_strandDiagram _ _ _ _ _ _ _ _
    ((obj_wordRow_ofFn _).trans (orderedTensor_eq_chargeObj _).symm), hb]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end Piece

/-- The strand of a piece of wall changes the states as the cylinder over the sphere does along this
piece. -/
theorem IsPieceDrawing.exists_isPieceStrand {l : List ℕ} {e : RibbonDiagramB _ _ _}
    (he : IsPieceDrawing h l e) :
    ∃ p : Module.End k _, IsPieceStrand h.toEquatorialSphere p ∧ IsValue d e p := by
  obtain ⟨b, c, i, j, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi, hj, rfl⟩ := he
  let d' := h.toEquatorialSphere
  let r := decide (if i.1 = j.1 then m < n else i.1 < j.1 ↔ decide (m < d'.back b i) = false) ^^
    decide (m < d'.back b i)
  have hp := alongWall_eq_alongPiece k (X := d'.obj) (regionProduct E d.regions).twist (r := r) rfl
    (m := m) (m' := n) (back := d'.back b i) (i := i) (j := j) (fun _ => by simp [r]) a a'
  have hp := funext fun f => (hp f).symm
  exact ⟨_, isPieceStrand_iff.2 ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi,
    hj, hp⟩, isValue_strandDiagram hm hn ha ha' hl hi hj hp⟩

/-- Every strand of the cylinder over the sphere is that of a piece of wall. -/
theorem exists_isPieceDrawing {p : Module.End k _} (hp : IsPieceStrand h.toEquatorialSphere p) :
    ∃ l e, IsPieceDrawing h l e ∧ IsValue d e p := by
  obtain ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi, hj, hp⟩ :=
    isPieceStrand_iff.1 hp
  exact ⟨l, _, ⟨b, c, i, j, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi, hj, rfl⟩,
    isValue_strandDiagram hm hn ha ha' hl hi hj hp⟩

/-- **The strands of all pieces of wall** change the states as the cylinder over the sphere does.
The drawing `T` comes after them. -/
theorem exists_pieceStrands {ls : List (List ℕ)} {es : List (RibbonDiagramB _ _ _)}
    (hl : ∀ l, l ∈ ls ↔ ∃ e, IsPieceDrawing h l e) (hf : ls.Forall₂ (IsPieceDrawing h) es) :
    ∃ ps : List (Module.End k _), (∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) ∧
      ∀ T q, IsValue d T q → IsValue d (es.foldr .comp T) fun u => q (ps.prod u) := by
  choose! p hp hv using fun e (he : ∃ l, IsPieceDrawing h l e) =>
    he.choose_spec.exists_isPieceStrand
  have hmem {e} := mem_pieceDrawings hl hf (e := e)
  refine ⟨(es.map p).reverse, fun q => ?_, fun T q hT => ?_⟩
  · simp only [List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact hp e (hmem.1 he)
    · intro hq
      obtain ⟨l, e, he, hq⟩ := exists_isPieceDrawing hq
      exact ⟨e, hmem.2 ⟨l, he⟩, LinearMap.ext fun u => (equatorEquiv d).injective
        ((cancel_mono _).1 ((hv e ⟨l, he⟩ u).trans (hq u).symm))⟩
  · have key : ∀ es' : List (RibbonDiagramB _ _ _), (∀ e ∈ es', e ∈ es) →
        IsValue d (es'.foldr .comp T) fun u => q ((es'.map p).reverse.prod u) := by
      intro es'
      induction es' with
      | nil => exact fun _ => hT
      | cons e es' ih =>
        intro he u
        have h₁ := ih (fun e' he' => he e' (List.mem_cons_of_mem _ he')) (p e u)
        have h₂ : ((e :: es').map p).reverse.prod u = (es'.map p).reverse.prod (p e u) := by
          simp
        refine (congrArg (fun x => equatorEquiv d (q x) ≫ eqToHom _) h₂).trans (h₁.trans ?_)
        rw [hv e (hmem.1 (he e List.mem_cons_self)) u]
        exact Category.assoc _ _ _
    exact key es fun _ => id

end DefectTQFT.RTDefect

end
