/-
Planar surfaces in several colours, cut along lines and at levels.
-/
import Canon.Lemmas.CircleCore.Labels.Values

/-!
# Planar cells

Disjoint planar surfaces `t₁ = h (x, t₀)` in several colours, cut along lines `t₀ = const` and at
levels `t₁ = const`, form a cell of the framed bordisms.

## Main definitions

* `AdditionalLemmas.CircleCore.CutGrid a b`: lines and levels.
* `AdditionalLemmas.CircleCore.IsPlanar`: heights of surfaces that can be cut there.
* `AdditionalLemmas.CircleCore.ArePlanar.cell`: disjoint surfaces as framed bordisms.

## Main results

* `AdditionalLemmas.CircleCore.ArePlanar.reindex_column`,
  `AdditionalLemmas.CircleCore.ArePlanar.reindex_level`: selected lines and levels.
* `AdditionalLemmas.CircleCore.ArePlanar.eq_gamma`: unions of colours.
* `AdditionalLemmas.CircleCore.IsPlanar.isPlain`: plain sheets.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion Set

open scoped ContDiff Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a a' b b' m m' : ℕ}

/-- A monotone map, given by its values. -/
def pick (f : Fin (a' + 1) → Fin (a + 1)) (hf : ∀ i j, i ≤ j → f i ≤ f j := by decide) :
    Fin (a' + 1) →o Fin (a + 1) :=
  ⟨f, fun _ _ h => hf _ _ h⟩

/-- **Lines and levels** at which planar surfaces are cut: from `(line j).1` to `(line j).2` in the
direction `t₀` and from `level j` to `level j + 1` in the direction `t₁`. -/
@[ext]
structure CutGrid (a b : ℕ) where
  /-- The lines. -/
  line : Fin (a + 1) → ℝ × ℝ
  /-- The levels. -/
  level : Fin (b + 1) → ℝ
  lt j : (line j).1 < (line j).2
  mono : Monotone line
  mono_level : Monotone level

namespace CutGrid

variable (G : CutGrid a b)

/-- Selected lines and levels. -/
@[simps]
def select (α : Fin (a' + 1) →o Fin (a + 1)) (β : Fin (b' + 1) →o Fin (b + 1)) : CutGrid a' b' where
  line j := G.line (α j)
  level j := G.level (β j)
  lt j := G.lt (α j)
  mono := G.mono.comp α.monotone
  mono_level := G.mono_level.comp β.monotone

theorem select_select {a'' b'' : ℕ} (α : Fin (a' + 1) →o Fin (a + 1))
    (β : Fin (b' + 1) →o Fin (b + 1)) (α' : Fin (a'' + 1) →o Fin (a' + 1))
    (β' : Fin (b'' + 1) →o Fin (b' + 1)) {α'' : Fin (a'' + 1) →o Fin (a + 1)}
    {β'' : Fin (b'' + 1) →o Fin (b + 1)} (hα : ∀ j, α (α' j) = α'' j)
    (hβ : ∀ j, β (β' j) = β'' j) : (G.select α β).select α' β' = G.select α'' β'' :=
  CutGrid.ext (funext fun j => congrArg G.line (hα j)) (funext fun j => congrArg G.level (hβ j))

/-- The points between the outer lines and levels. -/
def box : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.2 ∈ Ioo (G.line 0).1 (G.line (Fin.last a)).2 ∧
    p.2 ∈ Ioo (G.level 0) (G.level (Fin.last b) + 1)}

theorem box_select_subset (α : Fin (a' + 1) →o Fin (a + 1)) (β : Fin (b' + 1) →o Fin (b + 1)) :
    (G.select α β).box ⊆ G.box := fun _ hp =>
  ⟨⟨(G.mono (Fin.zero_le _)).1.trans_lt hp.1.1, hp.1.2.trans_le (G.mono (Fin.le_last _)).2⟩,
    (G.mono_level (Fin.zero_le _)).trans_lt hp.2.1,
      hp.2.2.trans_le (add_le_add_left (G.mono_level (Fin.le_last _)) 1)⟩

/-- The cuts of the bordisms. -/
def cuts : ∀ i : Fin 3, IntSimplex (steps a b i) 0
  | 0 =>
    { a j _ := (G.line j).1
      b j _ := (G.line j).2
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt j _ := G.lt j
      a_mono _ _ h _ := (G.mono h).1
      b_mono _ _ h _ := (G.mono h).2 }
  | 1 =>
    { a j _ := G.level j
      b j _ := G.level j + 1
      smooth_a _ := ExtSimplex.isSmooth_const _
      smooth_b _ := ExtSimplex.isSmooth_const _
      lt _ _ := lt_add_one _
      a_mono _ _ h _ := G.mono_level h
      b_mono _ _ h _ := add_le_add_left (G.mono_level h) 1 }
  | 2 => IntSimplex.const 0 0 0 1 one_pos

variable {G} in
theorem mem_box {t : Fin 3 → ℝ} {s : ExtSimplex 0} (ht : (t, s) ∈ boxFamily G.cuts) (x : ℝ) :
    ((x, t 0), t 1) ∈ G.box :=
  ⟨ht 0, ht 1⟩

end CutGrid

/-- The height `h` of a planar surface that can be cut along the lines and at the levels of `G`. -/
structure IsPlanar (G : CutGrid a b) (h : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  bounded : ∃ R : ℝ, ∀ q, (q, h q) ∈ G.box → |q.1| ≤ R
  line j q : (q, h q) ∈ G.box → q.2 ∈ Icc (G.line j).1 (G.line j).2 → fderiv ℝ h q (1, 0) ≠ 0
  level j q : (q, h q) ∈ G.box → h q ∈ Icc (G.level j) (G.level j + 1) → ∃ v, fderiv ℝ h q v ≠ 0

theorem IsPlanar.select {G : CutGrid a b} {h : ℝ × ℝ → ℝ} (H : IsPlanar G h)
    (α : Fin (a' + 1) →o Fin (a + 1)) (β : Fin (b' + 1) →o Fin (b + 1)) :
    IsPlanar (G.select α β) h where
  contDiff := H.contDiff
  bounded := H.bounded.imp fun _ hR q hq => hR q (G.box_select_subset α β hq)
  line j q hq := H.line (α j) q (G.box_select_subset α β hq)
  level j q hq := H.level (β j) q (G.box_select_subset α β hq)

theorem IsPlanar.reselect {a'' b'' : ℕ} {G : CutGrid a b} {h : ℝ × ℝ → ℝ}
    {α : Fin (a' + 1) →o Fin (a + 1)} {β : Fin (b' + 1) →o Fin (b + 1)}
    (H : IsPlanar (G.select α β) h) (α' : Fin (a'' + 1) →o Fin (a' + 1))
    (β' : Fin (b'' + 1) →o Fin (b' + 1)) {α'' : Fin (a'' + 1) →o Fin (a + 1)}
    {β'' : Fin (b'' + 1) →o Fin (b + 1)} (hα : ∀ j, α (α' j) = α'' j := by decide)
    (hβ : ∀ j, β (β' j) = β'' j := by decide) : IsPlanar (G.select α'' β'') h :=
  G.select_select α β α' β' hα hβ ▸ H.select α' β'

/-- **The heights `h` of disjoint planar surfaces** that can be cut along the lines and at the
levels of `G`. -/
structure ArePlanar (G : CutGrid a b) (h : Fin m → ℝ × ℝ → ℝ) : Prop where
  isPlanar β : IsPlanar G (h β)
  disjoint β β' q : (q, h β q) ∈ G.box → h β q = h β' q → β = β'

/-- One more surface beside some others. -/
theorem ArePlanar.cons {G : CutGrid a b} {f : ℝ × ℝ → ℝ} {h : Fin m → ℝ × ℝ → ℝ}
    (H : ArePlanar G h) (hf : IsPlanar G f) (hd : ∀ β q, (q, f q) ∈ G.box → f q ≠ h β q) :
    ArePlanar G (Matrix.vecCons f h) where
  isPlanar := Fin.cases hf H.isPlanar
  disjoint := by
    refine Fin.cases (Fin.cases (fun _ _ _ => rfl) fun β' q hq e => (hd β' q hq e).elim) fun β =>
      Fin.cases (fun q hq e => (hd β q ?_ e.symm).elim) fun β' q hq e =>
        congrArg Fin.succ (H.disjoint β β' q hq e)
    exact (congrArg (fun t => (q, t) ∈ G.box) e).mp hq

theorem IsPlanar.arePlanar {G : CutGrid a b} {h : ℝ × ℝ → ℝ} (H : IsPlanar G h) :
    ArePlanar G ![h] :=
  ArePlanar.cons ⟨fun β => β.elim0, fun β => β.elim0⟩ H fun β => β.elim0

namespace ArePlanar

variable {G : CutGrid a b} {h : Fin m → ℝ × ℝ → ℝ} (H : ArePlanar G h)

include H in
theorem select (α : Fin (a' + 1) →o Fin (a + 1)) (β : Fin (b' + 1) →o Fin (b + 1)) :
    ArePlanar (G.select α β) h where
  isPlanar i := (H.isPlanar i).select α β
  disjoint i i' q hq := H.disjoint i i' q (G.box_select_subset α β hq)

/-- The surfaces as a family of bordisms over the point. -/
def family (H : ArePlanar G h) : PlanarFamily m (steps a b) 0 where
  I := G.cuts
  h β y := h β y.2
  contDiff β := (H.isPlanar β).contDiff.comp contDiff_snd
  bounded := by
    choose R hR using fun β => (H.isPlanar β).bounded
    refine ⟨∑ β, |R β|, fun β _ x t ht e => ?_⟩
    refine (hR β (x, t 0) (by rw [e]; exact CutGrid.mem_box ht x)).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun β => |R β|) (fun i _ => abs_nonneg _) (Finset.mem_univ β)
  disjoint β β' _ x t ht e e' := H.disjoint β β' (x, t 0) (by
    rw [e]
    exact CutGrid.mem_box ht x) (e.trans e'.symm)
  cut_zero β j _ x t ht e := (H.isPlanar β).line j (x, t 0) (by
    rw [e]
    exact CutGrid.mem_box ht x)
  cut_one β j _ x t ht e hj := (H.isPlanar β).level j (x, t 0) (by
    rw [e]
    exact CutGrid.mem_box ht x) (by
    rw [e]
    exact hj)

/-- **The surfaces as framed bordisms.** -/
def cell (H : ArePlanar G h) : BordFamily m a b 0 :=
  H.family.toTuple

/-- Selected lines. -/
theorem reindex_column (α : ⦋a'⦌ ⟶ ⦋a⦌) : StableStrTuple.reindex (columnMap α b) H.cell =
    (H.select α.toOrderHom .id).cell := by
  have hI : (H.family.reindex (columnMap α b)).I = (H.select α.toOrderHom .id).family.I :=
    funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  exact (PlanarFamily.toTuple_reindex H.family _).trans
    (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr Iff.rfl (by rw [hI]))

/-- Selected levels. -/
theorem reindex_level (β : ⦋b'⦌ ⟶ ⦋b⦌) : StableStrTuple.reindex (levelMap a β) H.cell =
    (H.select .id β.toOrderHom).cell := by
  have hI : (H.family.reindex (levelMap a β)).I = (H.select .id β.toOrderHom).family.I :=
    funext fun | 0 => rfl | 1 => rfl | 2 => rfl
  exact (PlanarFamily.toTuple_reindex H.family _).trans
    (PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr Iff.rfl (by rw [hI]))

variable {G' : CutGrid a b} {h' : Fin m' → ℝ × ℝ → ℝ} (H' : ArePlanar G' h')

/-- **Unions of colours.** -/
theorem eq_gamma {x : BordFamily m' a b 0} (hx : x = H'.cell) (γ : @Quiver.Hom SegalGamma _ m m')
    (hG : G = G') (hh : ∀ j q t, (q, t) ∈ G.box →
      (h' j q = t ↔ ∃ β : Fin m, γ.hom.toFun β.succ = j.succ ∧ h β q = t)) :
    x = StableStrTuple.gamma γ.hom.toFun H.cell := by
  subst hG hx
  refine (PlanarFamily.toTuple_gamma H.family _ H'.family rfl fun j => Set.ext fun x => ?_).symm
  rw [mem_iUnion₂]
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨β, hβ, e⟩ := (hh j _ _ (CutGrid.mem_box hx' _)).1 hx
    exact ⟨β, hβ, e, hx'⟩
  · rintro ⟨β, hβ, hx, hx'⟩
    exact ⟨(hh j _ _ (CutGrid.mem_box hx' _)).2 ⟨β, hβ, hx⟩, hx'⟩

/-- A single colour. -/
theorem gamma_segalMorphism (i : Fin m) :
    StableStrTuple.gamma (SegalGamma.segalMorphism m i).hom.toFun H.cell =
      (H.isPlanar i).arePlanar.cell := by
  refine (H.eq_gamma (H.isPlanar i).arePlanar rfl (SegalGamma.segalMorphism m i) rfl
    fun j q t _ => ?_).symm
  obtain rfl := Fin.fin_one_eq_zero j
  refine ⟨fun e => ⟨i, if_pos rfl, e⟩, ?_⟩
  rintro ⟨β, hβ, e⟩
  obtain rfl : β = i := by
    by_contra h
    exact absurd ((if_neg fun h' => h (Fin.succ_injective _ (Fin.ext h'))).symm.trans hβ)
      (Fin.succ_ne_zero _).symm
  exact e

/-- The points of a surface. -/
theorem exists_of_mem {β : Fin m} {z} (hz : z ∈ H.cell.1.2 β) :
    ∃ q, (q, h β q) ∈ G.box ∧ q.2 = z.1.1.2.1 0 := by
  obtain ⟨x, u, ⟨⟨hx, hx'⟩, -⟩, rfl⟩ := H.family.mem_graphInf.1 hz
  refine ⟨(x.1 0, x.2.1 0), ?_, rfl⟩
  have hx : h β (x.1 0, x.2.1 0) = x.2.1 1 := hx
  rw [hx]
  exact CutGrid.mem_box hx' _

theorem eq_empty {β : Fin m} (hβ : ∀ q, (q, h β q) ∉ G.box) : H.cell.1.2 β = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hz => (H.exists_of_mem hz).elim fun q hq => hβ q hq.1

/-- Cells with the same cuts and surfaces. -/
theorem eq_of_iff {h' : Fin m → ℝ × ℝ → ℝ} {x y : BordFamily m a b 0} (H' : ArePlanar G' h')
    (hx : x = H.cell) (hy : y = H'.cell) (hG : G = G')
    (hh : ∀ β q t, (q, t) ∈ G.box → (h β q = t ↔ h' β q = t)) : x = y := by
  subst hG hx hy
  exact PlanarFamily.toTuple_eq rfl fun β => Set.ext fun x =>
    and_congr_left fun hx => hh β _ _ (CutGrid.mem_box hx _)

end ArePlanar

/-! ### Plain sheets -/

/-- The sheet `t₁ = c - r x` with given cuts. -/
def CutGrid.sheet (G : CutGrid a b) (c : ℝ) {r : ℝ} (hr : 0 < r) : Sheet (steps a b) 0 where
  I := G.cuts
  m _ := c
  r _ := r
  isSmooth := ExtSimplex.isSmooth_const c
  isSmooth_r := ExtSimplex.isSmooth_const r
  pos _ := hr
  bounded := by
    refine ⟨max ((c - G.level 0) / r) ((G.level (Fin.last b) + 1 - c) / r), fun _ => ?_⟩
    exact ⟨(div_le_iff₀ hr).1 (le_max_left _ _), (div_le_iff₀ hr).1 (le_max_right _ _)⟩

/-- **Planar surfaces that are plain sheets.** -/
theorem IsPlanar.isPlain {G : CutGrid a b} {h : ℝ × ℝ → ℝ} (H : IsPlanar G h) (c : ℝ) {r : ℝ}
    (hr : 0 < r) (hh : ∀ q t, (q, t) ∈ G.box → (c - r * q.1 = t ↔ h q = t)) :
    IsPlain (a := a) (b := b) (𝟙 _) H.arePlanar.cell := by
  refine ⟨G.sheet c hr, (StableStrTuple.gamma_id _).trans ?_⟩
  refine PlanarFamily.toTuple_eq rfl fun β => Set.ext fun x => and_congr_left fun hx => ?_
  obtain rfl := Fin.fin_one_eq_zero β
  exact (Eq.congr_left ((G.sheet c hr).height_apply _ _)).trans (hh _ _ (CutGrid.mem_box hx _))

/-- A plain sheet beside a surface that is not there. -/
theorem ArePlanar.isPlain_insertion {G : CutGrid a b} {h g : ℝ × ℝ → ℝ} (H : ArePlanar G ![h, g])
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hh : ∀ q t, (q, t) ∈ G.box → (c - r * q.1 = t ↔ h q = t))
    (hg : ∀ q t, (q, t) ∈ G.box → g q ≠ t) :
    IsPlain (a := a) (b := b) (SegalGamma.insertion 0) H.cell := by
  obtain ⟨S, hS⟩ := (H.isPlanar 0).isPlain c hr hh
  refine ⟨S, ?_⟩
  rw [← StableStrTuple.gamma_id S.toFamily.toTuple]
  refine (congrArg (StableStrTuple.gamma _) hS).trans
    ((H.isPlanar 0).arePlanar.eq_gamma H rfl (SegalGamma.insertion 0) rfl fun j q t hq => ?_).symm
  fin_cases j
  · exact ⟨fun e => ⟨0, rfl, e⟩, fun ⟨β, _, e⟩ => by
      obtain rfl := Fin.fin_one_eq_zero β
      exact e⟩
  · refine iff_of_false (hg q t hq) ?_
    rintro ⟨β, hβ, -⟩
    obtain rfl := Fin.fin_one_eq_zero β
    exact absurd hβ (by decide)

end AdditionalLemmas.CircleCore

end
