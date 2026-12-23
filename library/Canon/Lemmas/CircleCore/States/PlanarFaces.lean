/-
The values of planar surfaces.
-/
import Canon.Lemmas.CircleCore.Geometry.PlanarCells
import Canon.Lemmas.CircleCore.States.CellValues

/-!
# The values of planar surfaces

A face of the value of some disjoint planar surfaces selects lines and levels and unites surfaces.

## Main results

* `AdditionalLemmas.CircleCore.ArePlanar.face_cell`: faces of the value of planar surfaces.
* `AdditionalLemmas.CircleCore.ArePlanar.face_eq_face`: common faces.
* `AdditionalLemmas.CircleCore.ArePlanar.face_eq_unitObj`: faces without surfaces.
* `AdditionalLemmas.CircleCore.ArePlanar.liesBetween`: surfaces between lines.
* `AdditionalLemmas.CircleCore.Colouring.bordism_congr`,
  `AdditionalLemmas.CircleCore.Colouring.bordism_eq_cell`: chains of the same surfaces.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

theorem CutGrid.select_congr {a b a' b' : ℕ} (G : CutGrid a b) {α α' : Fin (a' + 1) →o Fin (a + 1)}
    {β β' : Fin (b' + 1) →o Fin (b + 1)} (hα : ∀ j, α j = α' j := by decide)
    (hβ : ∀ j, β j = β' j := by decide) : G.select α β = G.select α' β' :=
  congrArg₂ G.select (OrderHom.ext _ _ (funext hα)) (OrderHom.ext _ _ (funext hβ))

theorem CutGrid.select_eq_select {a b a₁ b₁ a₂ b₂ a' b' : ℕ} (G : CutGrid a b)
    {α₁ : Fin (a₁ + 1) →o Fin (a + 1)} {β₁ : Fin (b₁ + 1) →o Fin (b + 1)}
    {α₂ : Fin (a₂ + 1) →o Fin (a + 1)} {β₂ : Fin (b₂ + 1) →o Fin (b + 1)}
    {α : Fin (a' + 1) →o Fin (a₁ + 1)} {β : Fin (b' + 1) →o Fin (b₁ + 1)}
    {α' : Fin (a' + 1) →o Fin (a₂ + 1)} {β' : Fin (b' + 1) →o Fin (b₂ + 1)}
    (hα : ∀ j, α₁ (α j) = α₂ (α' j) := by decide) (hβ : ∀ j, β₁ (β j) = β₂ (β' j) := by decide) :
    (G.select α₁ β₁).select α β = (G.select α₂ β₂).select α' β' :=
  CutGrid.ext (funext fun j => congrArg G.line (hα j)) (funext fun j => congrArg G.level (hβ j))

namespace ArePlanar

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {m m' m₁ a a' a₁ b b' b₁ : ℕ} {G : CutGrid a b} {G' : CutGrid a' b'} {h : Fin m → ℝ × ℝ → ℝ}
  {h' : Fin m' → ℝ × ℝ → ℝ} (H : ArePlanar G h) (H' : ArePlanar G' h')

/-- **A face selects lines and levels and unites surfaces.** -/
theorem face_cell (s : gridObj m a b ⟶ gridObj m' a' b') :
    (cellValue f H.cell).face s = cellValue f (StableStrTuple.gamma s.1.hom.toFun
      (H.select s.2.1.unop.toOrderHom s.2.2.unop.toOrderHom).cell) := by
  have h₁ := face_cellValue_column (f := f) H.cell s.2.1.unop rfl
  rw [H.reindex_column] at h₁
  have h₂ := face_cellValue_level (f := f) (H.select s.2.1.unop.toOrderHom .id).cell s.2.2.unop rfl
  rw [reindex_level] at h₂
  have h₃ := face_cellValue_label (f := f) ((H.select s.2.1.unop.toOrderHom .id).select .id
    s.2.2.unop.toOrderHom).cell s.1 rfl
  rw [← h₂, ← h₁, Cell.face_face, Cell.face_face] at h₃
  refine Eq.trans (congrArg (cellValue f H.cell).face (Prod.ext ?_ (Prod.ext ?_ ?_))) h₃
  · exact (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  · exact ((Category.comp_id _).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.id_comp _)).symm

/-- Faces as values of planar surfaces. -/
theorem face_eq {γ : Fin m → Fin (m' + 1)} {α : Fin (a' + 1) → Fin (a + 1)}
    {β : Fin (b' + 1) → Fin (b + 1)} {hα hβ} (hG : G.select ⟨α, hα⟩ ⟨β, hβ⟩ = G')
    (hh : ∀ j q t, (q, t) ∈ G'.box → (h' j q = t ↔ ∃ i, γ i = j.succ ∧ h i q = t)) :
    (cellValue f H.cell).face (gridFace m' γ α β hα hβ) = cellValue f H'.cell :=
  (H.face_cell _).trans (congrArg (cellValue f) ((H.select _ _).eq_gamma H' rfl (SegalGamma.ofFun γ)
    hG fun j q t hq => hh j q t (by rwa [← hG])).symm)

/-- Selected lines and levels. -/
theorem face_select (s : gridObj m a b ⟶ gridObj m a' b') (hs : s.1 = 𝟙 _) :
    (cellValue f H.cell).face s =
      cellValue f (H.select s.2.1.unop.toOrderHom s.2.2.unop.toOrderHom).cell :=
  (H.face_cell s).trans (congrArg (cellValue f)
    ((congrArg (fun γ => StableStrTuple.gamma γ.hom.toFun _) hs).trans (StableStrTuple.gamma_id _)))

theorem face_eq_of_select {G' : CutGrid a' b'} (H' : ArePlanar G' h)
    (s : gridObj m a b ⟶ gridObj m a' b')
    (hG : G.select s.2.1.unop.toOrderHom s.2.2.unop.toOrderHom = G')
    (hs : s.1 = 𝟙 _ := by exact SegalGamma.hom_ext (by decide)) :
    (cellValue f H.cell).face s = cellValue f H'.cell := by
  subst hG
  exact H.face_select s hs

/-- **Common faces**: the second one unites surfaces. -/
theorem face_eq_face {γ' : Fin m' → Fin (m' + 1)} {γ : Fin m → Fin (m' + 1)}
    {α : Fin (a₁ + 1) → Fin (a + 1)} {β : Fin (b₁ + 1) → Fin (b + 1)}
    {α' : Fin (a₁ + 1) → Fin (a' + 1)} {β' : Fin (b₁ + 1) → Fin (b' + 1)} {hα hβ hα' hβ'}
    (hG : G.select ⟨α, hα⟩ ⟨β, hβ⟩ = G'.select ⟨α', hα'⟩ ⟨β', hβ'⟩)
    (hh : ∀ j q t, (q, t) ∈ (G'.select ⟨α', hα'⟩ ⟨β', hβ'⟩).box →
      (h' j q = t ↔ ∃ i, γ i = j.succ ∧ h i q = t)) (hγ : ∀ i, γ' i = i.succ := by decide) :
    (cellValue f H'.cell).face (gridFace m' γ' α' β' hα' hβ') =
      (cellValue f H.cell).face (gridFace m' γ α β hα hβ) :=
  (H'.face_select (gridFace m' γ' α' β' hα' hβ') (SegalGamma.hom_ext (Fin.cases rfl hγ))).trans
    (H.face_eq (H'.select ⟨α', hα'⟩ ⟨β', hβ'⟩) hG hh).symm

/-- Common lines and levels. -/
theorem face_congr {G' : CutGrid a' b'} (H' : ArePlanar G' h) {γ : Fin m → Fin (m + 1)}
    {α : Fin (a₁ + 1) → Fin (a + 1)} {β : Fin (b₁ + 1) → Fin (b + 1)}
    {α' : Fin (a₁ + 1) → Fin (a' + 1)} {β' : Fin (b₁ + 1) → Fin (b' + 1)} {hα hβ hα' hβ'}
    (hG : G'.select ⟨α', hα'⟩ ⟨β', hβ'⟩ = G.select ⟨α, hα⟩ ⟨β, hβ⟩)
    (hγ : ∀ i, γ i = i.succ := by decide) :
    (cellValue f H.cell).face (gridFace m γ α β hα hβ) =
      (cellValue f H'.cell).face (gridFace m γ α' β' hα' hβ') :=
  H'.face_eq_face H hG (fun j q t _ => by simp only [hγ, Fin.succ_inj, exists_eq_left]) hγ

/-- **Faces without surfaces.** -/
theorem face_eq_unitObj (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (s : gridObj m a b ⟶ gridObj m' a' b') (hh : ∀ i : Fin m, s.1.hom.toFun i.succ ≠ 0 →
      ∀ q, (q, h i q) ∉ (G.select s.2.1.unop.toOrderHom s.2.2.unop.toOrderHom).box) :
    (cellValue f H.cell).face s = unitObj h₀ _ := by
  refine (H.face_cell s).trans (cellValue_eq_unitObj h₀ fun j => ?_)
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨i, hi, hz⟩ := (mem_gamma_iff _ _ j z).1 hz
  exact Set.notMem_empty z ((H.select _ _).eq_empty (hh i (hi ▸ Fin.succ_ne_zero j)) ▸ hz)

/-- Faces of faces without surfaces. -/
theorem face_face_eq_unitObj (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    {s : gridObj m a b ⟶ gridObj m₁ a₁ b₁} {t : gridObj m₁ a₁ b₁ ⟶ gridObj m' a' b'}
    (hh : ∀ i : Fin m, (s ≫ t).1.hom.toFun i.succ ≠ 0 → ∀ q, (q, h i q) ∉
      (G.select (s ≫ t).2.1.unop.toOrderHom (s ≫ t).2.2.unop.toOrderHom).box) :
    ((cellValue f H.cell).face s).face t = unitObj h₀ _ :=
  (Cell.face_face _ s t).trans (H.face_eq_unitObj h₀ _ hh)

end ArePlanar

/-- **Surfaces between lines.** -/
theorem ArePlanar.liesBetween {m a b : ℕ} {G : CutGrid a b} {h : Fin m → ℝ × ℝ → ℝ}
    (H : ArePlanar G h) {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)}
    (hs : ∀ β q, (q, h β q) ∈ G.box → q.2 ∈ Ioo (1 / 4) (3 / 4) ∧ ∀ j,
      ((s β).toOrderHom j = 0 → (G.line j).2 < q.2) ∧
        ((s β).toOrderHom j = 1 → q.2 < (G.line j).1)) : LiesBetween H.cell s where
  avoids β z hz j := by
    obtain ⟨q, hq, e⟩ := H.exists_of_mem hz
    exact e ▸ (hs β q hq).2 j
  avoids_outer β z hz j := by
    obtain ⟨q, hq, e⟩ := H.exists_of_mem hz
    have h' := (hs β q hq).1
    rw [← e]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · change (outerLines 0).b ((s β).toOrderHom j) z.1.1.2.2 < q.2
      rw [hj]
      exact h'.1
    · change q.2 < (outerLines 0).a ((s β).toOrderHom j) z.1.1.2.2
      rw [hj]
      exact h'.2

/-- Chains with the same levels and surfaces. -/
theorem Colouring.bordism_congr {m b l : ℕ} {Z Z' : Stack b} {Y : Colouring Z m}
    {Y' : Colouring Z' m}
    (hc : Z.c = Z'.c) (h : ∀ β q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
      ((Y.stack β).M q = t ↔ (Y'.stack β).M q = t)) : Y.bordism l = Y'.bordism l := by
  have hI : levelCuts Z.c Z.mono l = levelCuts Z'.c Z'.mono l := by
    congr 1
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  exact (and_congr_left fun hx => h β _ _ (hx 1)).trans
    (and_congr_right fun _ => iff_of_eq (congrArg (fun I => x.2 ∈ boxFamily I) hI))

/-- Chains of surfaces as planar cells with the lines of the bounding circle. -/
theorem Colouring.bordism_eq_cell {m b : ℕ} {Z : Stack b} {Y : Colouring Z m} {G : CutGrid 1 b}
    {h : Fin m → ℝ × ℝ → ℝ} (H : ArePlanar G h) (hG : G.line = ![(0, 1 / 4), (3 / 4, 1)])
    (hc : G.level = Z.c) (hh : ∀ β q, ∀ t ∈ Ioo (Z.c 0) (Z.c (Fin.last b) + 1),
      ((Y.stack β).M q = t ↔ h β q = t)) : Y.bordism 0 = H.cell := by
  have hI : levelCuts Z.c Z.mono 0 = G.cuts := by
    funext i
    match i with
    | 0 =>
      refine IntSimplex.ext (funext fun j => funext fun _ => ?_)
        (funext fun j => funext fun _ => ?_)
      · refine Eq.trans ?_ (congrArg (fun d => (d j).1) hG).symm
        fin_cases j <;> rfl
      · refine Eq.trans ?_ (congrArg (fun d => (d j).2) hG).symm
        fin_cases j <;> rfl
    | 1 =>
      exact IntSimplex.ext (funext fun j => funext fun _ => (congrFun hc j).symm)
        (funext fun j => funext fun _ => congrArg (· + 1) (congrFun hc j).symm)
    | 2 => rfl
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => ?_
  exact (and_congr_left fun hx => hh β _ _ (hx 1)).trans
    (and_congr_right fun _ => iff_of_eq (congrArg (fun I => x.2 ∈ boxFamily I) hI))

end AdditionalLemmas.CircleCore

end
