import Canon.FactorizationHomology.Models.FirstLabel
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.InfinityCat.CoCartesianPreserve

/-!
# The first label as an algebra over the little intervals

The monoid `Option Bool` whose product keeps the first factor that is not `none` is not
commutative.  It is an algebra over the little intervals in sets with the cartesian product: a
union of intervals goes to the labellings of its intervals, and a rectilinear embedding labels
an interval of the target with the label of the leftmost labelled interval inside it.

## Main definitions and results

* `FactorizationHomology.FirstLabel.cubesFunctor`: this rule on the families of intervals.
* `FactorizationHomology.FirstLabel.algebra`: the algebra over the little intervals.
* `FactorizationHomology.FirstLabel.isSymMonFunctor_algebra`: it is symmetric monoidal.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FactorizationHomology

namespace FirstLabel

noncomputable section

open scoped Classical

/-- The number of cubes of a piece, `0` for a framed manifold. -/
def numCubes (P : Piece 1) : ℕ := Sum.elim id (fun _ => 0) P

/-- The intervals of all members of a family. -/
abbrev Intervals (X : FrFam.{1} 1) : Type :=
  Σ i : Fin X.card, Fin (numCubes (X.piece i))

/-- The middle of the interval `(-1, 1)`. -/
def middle : Cube 1 := ⟨0, fun _ => by simp⟩

/-- Where an embedding of intervals in intervals sends the middle of an interval. -/
def land {P Q : Piece 1} : Emb1 P Q → Fin (numCubes P) → Option (Fin (numCubes Q) × ℝ) :=
  match P, Q with
  | Sum.inl _, Sum.inl _ => fun e c =>
      some ((e.map (c, middle)).1, ((e.map (c, middle)).2 : Fin 1 → ℝ) 0)
  | _, _ => fun _ _ => none

variable {X Y : FrFam.{1} 1}

/-- The interval of the target in which an interval of the source lies, with the image of its
middle. -/
def landing (f : X ⟶ Y) (p : Intervals X) : Option (Intervals Y × ℝ) :=
  Sum.elim (fun _ => none) (fun s => (land s.2 p.2).map fun r => (⟨s.1, r.1⟩, r.2)) (f.1 p.1)

/-- The interval of the target in which an interval of the source lies. -/
def target (f : X ⟶ Y) (p : Intervals X) : Option (Intervals Y) :=
  (landing f p).map Prod.fst

/-- The image of the middle of an interval of the source. -/
def centre (f : X ⟶ Y) (p : Intervals X) : ℝ :=
  ((landing f p).map Prod.snd).getD 0

theorem landing_of_inl {f : X ⟶ Y} {p : Intervals X} {u : PUnit.{1}}
    (h : f.1 p.1 = Sum.inl u) : landing f p = none := by
  rw [landing, h]
  rfl

theorem landing_of_inr {f : X ⟶ Y} {p : Intervals X} {j : Fin Y.card}
    {e : Emb1 (X.piece p.1) (Y.piece j)} (h : f.1 p.1 = Sum.inr ⟨j, e⟩) :
    landing f p = (land e p.2).map fun r => (⟨j, r.1⟩, r.2) := by
  rw [landing, h]
  rfl

theorem index_of_target {f : X ⟶ Y} {p : Intervals X} {q : Intervals Y}
    (h : target f p = some q) : FrFam.Hom.index f p.1 = some q.1 := by
  change (f.1 p.1).index = _
  obtain ⟨⟨q', x⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [landing] at h1
  rcases hf : f.1 p.1 with u | s
  · rw [hf] at h1
    cases h1
  · rw [hf] at h1
    obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.1 h1
    cases hr
    rfl

/-- The labels of the intervals of the source that lie in the interval `q` of the target. -/
def labels (f : X ⟶ Y) (q : Intervals Y)
    (x : ∀ i, FrFam.Hom.index f i = some q.1 → Fin (numCubes (X.piece i)) → Option Bool)
    (p : Intervals X) : Option Bool :=
  if h : target f p = some q then x p.1 (index_of_target h) p.2 else none

theorem labels_of_target {f : X ⟶ Y} {q : Intervals Y}
    {x : ∀ i, FrFam.Hom.index f i = some q.1 → Fin (numCubes (X.piece i)) → Option Bool}
    {p : Intervals X} (h : target f p = some q) :
    labels f q x p = x p.1 (index_of_target h) p.2 :=
  dif_pos h

theorem labels_of_target_ne {f : X ⟶ Y} {q : Intervals Y}
    {x : ∀ i, FrFam.Hom.index f i = some q.1 → Fin (numCubes (X.piece i)) → Option Bool}
    {p : Intervals X} (h : target f p ≠ some q) : labels f q x p = none :=
  dif_neg h

theorem target_of_labels_ne_none {f : X ⟶ Y} {q : Intervals Y}
    {x : ∀ i, FrFam.Hom.index f i = some q.1 → Fin (numCubes (X.piece i)) → Option Bool}
    {p : Intervals X} (h : labels f q x p ≠ none) : target f p = some q :=
  by_contra fun hn => h (dif_neg hn)

section Rect

variable {m l r : ℕ} {k : Fin m → ℕ} {N : Fin l → ℕ} {K : Fin r → ℕ}

theorem target_of_inl {F : (RectFam.cubesFam.{1} (n := 1) k : FrFam.{1} 1) ⟶ RectFam.cubesFam N}
    {i : Fin m} {u : PUnit.{1}} (h : F.1 i = Sum.inl u) (c : Fin (k i)) :
    target F ⟨i, c⟩ = none :=
  congrArg (Option.map Prod.fst)
    (landing_of_inl (p := (⟨i, c⟩ : Intervals (RectFam.cubesFam.{1} (n := 1) k))) h)

theorem target_of_inr {F : (RectFam.cubesFam.{1} (n := 1) k : FrFam.{1} 1) ⟶ RectFam.cubesFam N}
    {i : Fin m} {j : Fin l} {e : Emb1 (Sum.inl (k i) : Piece 1) (Sum.inl (N j))}
    (h : F.1 i = Sum.inr ⟨j, e⟩) (c : Fin (k i)) :
    target F ⟨i, c⟩ = some ⟨j, (e.map (c, middle)).1⟩ :=
  congrArg (Option.map Prod.fst)
    (landing_of_inr (p := (⟨i, c⟩ : Intervals (RectFam.cubesFam.{1} (n := 1) k))) h)

theorem centre_of_inr {F : (RectFam.cubesFam.{1} (n := 1) k : FrFam.{1} 1) ⟶ RectFam.cubesFam N}
    {i : Fin m} {j : Fin l} {e : Emb1 (Sum.inl (k i) : Piece 1) (Sum.inl (N j))}
    (h : F.1 i = Sum.inr ⟨j, e⟩) (c : Fin (k i)) :
    centre F ⟨i, c⟩ = ((e.map (c, middle)).2 : Fin 1 → ℝ) 0 :=
  congrArg (fun o => (o.map Prod.snd).getD (0 : ℝ))
    (landing_of_inr (p := (⟨i, c⟩ : Intervals (RectFam.cubesFam.{1} (n := 1) k))) h)

/-- The embedding of an interval of the source in its target interval is rectilinear. -/
theorem exists_rectMap {f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N}
    {p : Intervals (RectFam.cubesFam k)} {q : Intervals (RectFam.cubesFam N)}
    (h : target f.1 p = some q) :
    ∃ (e : Emb1 (Sum.inl (k p.1) : Piece 1) (Sum.inl (N q.1))) (ρ : RectMap 1),
      f.1.1 p.1 = Sum.inr ⟨q.1, e⟩ ∧ centre f.1 p = ρ.shift 0 ∧
        ∀ y, e.map (p.2, y) = (q.2, ρ.apply y) := by
  obtain ⟨i, c⟩ := p
  have h2 := f.2 i
  rcases hf : f.1.1 i with u | ⟨j, e⟩
  · exact absurd ((target_of_inl hf c).symm.trans h) nofun
  · rw [hf] at h2
    change IsRectPair e.map e.path at h2
    obtain ⟨c', ρ, hρ⟩ := (isRectPair_iff.1 h2).2 c
    have he := fun y => (hρ y).1
    obtain rfl := Option.some.inj ((target_of_inr hf c).symm.trans h)
    refine ⟨e, ρ, rfl, (centre_of_inr hf c).trans
      ((congrArg (fun z : Fin (N j) × Cube 1 => (z.2 : Fin 1 → ℝ) 0) (he middle)).trans ?_),
      fun y => (he y).trans (Prod.ext (congrArg Prod.fst (he middle)).symm rfl)⟩
    change ρ.scale 0 * (0 : ℝ) + ρ.shift 0 = _
    rw [mul_zero, zero_add]

/-- An interval of a member sent to the member `j` lies in an interval of that member. -/
theorem exists_target (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N) {i : Fin m}
    {j : Fin l} (h : FrFam.Hom.index f.1 i = some j) (c : Fin (k i)) :
    ∃ c' : Fin (N j), target f.1 ⟨i, c⟩ = some ⟨j, c'⟩ := by
  change (f.1.1 i).index = some j at h
  rcases hf : f.1.1 i with u | ⟨j', e⟩
  · rw [hf] at h
    cases h
  · rw [hf] at h
    cases h
    exact ⟨_, target_of_inr hf c⟩

/-- Two intervals whose images meet are equal. -/
theorem eq_of_apply_eq {f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N}
    {p p' : Intervals (RectFam.cubesFam k)} {j : Fin l}
    {e : Emb1 (Sum.inl (k p.1) : Piece 1) (Sum.inl (N j))}
    {e' : Emb1 (Sum.inl (k p'.1) : Piece 1) (Sum.inl (N j))} (h : f.1.1 p.1 = Sum.inr ⟨j, e⟩)
    (h' : f.1.1 p'.1 = Sum.inr ⟨j, e'⟩) {y y' : Cube 1}
    (hy : e.map (p.2, y) = e'.map (p'.2, y')) : p = p' := by
  obtain ⟨i, c⟩ := p
  obtain ⟨i', c'⟩ := p'
  by_cases hi : i = i'
  · subst hi
    obtain rfl : e = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (h.symm.trans h'))).2
    exact congrArg (Sigma.mk i) (Prod.mk.inj (e.injective_map hy)).1
  · exact absurd ⟨_, hy.symm⟩
      (Set.disjoint_left.1 (f.1.2 i i' j e e' hi h h') ⟨(c, y), rfl⟩)

/-- Two intervals in one interval with the same middle are equal. -/
theorem eq_of_centre_eq {f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N}
    {p p' : Intervals (RectFam.cubesFam k)} {q : Intervals (RectFam.cubesFam N)}
    (h : target f.1 p = some q) (h' : target f.1 p' = some q)
    (hc : centre f.1 p = centre f.1 p') : p = p' := by
  obtain ⟨e, ρ, he, hρc, hρ⟩ := exists_rectMap h
  obtain ⟨e', ρ', he', hρc', hρ'⟩ := exists_rectMap h'
  refine eq_of_apply_eq he he' (y := middle) (y' := middle) ?_
  rw [hρ, hρ']
  refine Prod.ext rfl (Subtype.ext (funext fun d => ?_))
  obtain rfl := Subsingleton.elim d 0
  change ρ.scale 0 * (0 : ℝ) + ρ.shift 0 = ρ'.scale 0 * (0 : ℝ) + ρ'.shift 0
  rw [mul_zero, mul_zero, ← hρc, ← hρc', hc]

theorem isSeparated_labels (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N)
    (q : Intervals (RectFam.cubesFam N))
    (x : ∀ i, FrFam.Hom.index f.1 i = some q.1 → Fin (k i) → Option Bool) :
    IsSeparated (centre f.1) (labels f.1 q x) := fun p p' hp hp' hc => by
  rw [eq_of_centre_eq (target_of_labels_ne_none hp) (target_of_labels_ne_none hp') hc]

/-- Composition of the landings. -/
theorem target_comp (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N)
    (g : RectFam.cubes.{1} (n := 1) N ⟶ RectFam.cubes K)
    (p : Intervals (RectFam.cubesFam k)) :
    target (f.1 ≫ g.1) p = (target f.1 p).bind (target g.1) := by
  obtain ⟨i, c⟩ := p
  have hv := FrFam.comp_val f.1 g.1 i
  rcases hf : f.1.1 i with u | ⟨j, e⟩
  · exact (target_of_inl (hv.trans ((congrArg (FrFam.Slot.comp g.1.1) hf).trans
      (FrFam.Slot.comp_inl g.1.1 u))) c).trans
        (congrArg (fun o => o.bind (target g.1)) (target_of_inl hf c)).symm
  · refine Eq.trans ?_ (congrArg (fun o => o.bind (target g.1)) (target_of_inr hf c)).symm
    rcases hg : g.1.1 j with u | ⟨s, e'⟩
    · exact (target_of_inl (hv.trans ((congrArg (FrFam.Slot.comp g.1.1) hf).trans
        (FrFam.Slot.comp_inr_inl g.1.1 j e hg))) c).trans (target_of_inl hg _).symm
    · refine (target_of_inr (hv.trans ((congrArg (FrFam.Slot.comp g.1.1) hf).trans
        (FrFam.Slot.comp_inr_inr g.1.1 j e hg))) c).trans
        (Eq.trans ?_ (target_of_inr hg _).symm)
      have h2 := g.2 j
      rw [hg] at h2
      change IsRectPair e'.map e'.path at h2
      obtain ⟨c'', ρ, hρ⟩ := (isRectPair_iff.1 h2).2 (e.map (c, middle)).1
      exact congrArg (fun z => some (⟨s, z⟩ : Intervals (RectFam.cubesFam K)))
        ((congrArg Prod.fst (hρ (e.map (c, middle)).2).1).trans
          (congrArg Prod.fst (hρ middle).1).symm)

/-- The centre of a composite is the affine image of the centre. -/
theorem exists_centre_comp (g : RectFam.cubes.{1} (n := 1) N ⟶ RectFam.cubes K)
    {q : Intervals (RectFam.cubesFam N)} {s : Intervals (RectFam.cubesFam K)}
    (hg : target g.1 q = some s) :
    ∃ ρ : RectMap 1, centre g.1 q = ρ.shift 0 ∧ ∀ {m : ℕ} {k : Fin m → ℕ}
      (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N) (p : Intervals (RectFam.cubesFam k)),
      target f.1 p = some q →
        centre (f.1 ≫ g.1) p = ρ.scale 0 * centre f.1 p + ρ.shift 0 := by
  obtain ⟨e', ρ', he', hc', hρ'⟩ := exists_rectMap hg
  refine ⟨ρ', hc', fun f p hf => ?_⟩
  obtain ⟨e, ρ, he, hc, hρ⟩ := exists_rectMap hf
  rw [hc]
  refine (centre_of_inr ((FrFam.comp_val f.1 g.1 p.1).trans
    ((congrArg (FrFam.Slot.comp g.1.1) he).trans (FrFam.Slot.comp_inr_inr g.1.1 q.1 e he')))
      p.2).trans ?_
  refine (congrArg (fun z : Fin (K s.1) × Cube 1 => (z.2 : Fin 1 → ℝ) 0)
    ((congrArg e'.map (hρ middle)).trans (hρ' _))).trans ?_
  change ρ'.scale 0 * (ρ.scale 0 * (0 : ℝ) + ρ.shift 0) + ρ'.shift 0 = _
  rw [mul_zero, zero_add]

/-- Different intervals in one interval are in order: if the middle of the first is left of that
of the second, so is all of the first. -/
theorem lt_of_centre_lt {f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N}
    {p p' : Intervals (RectFam.cubesFam k)} {q : Intervals (RectFam.cubesFam N)}
    {ρ ρ' : RectMap 1}
    (hρ : centre f.1 p = ρ.shift 0) (hρ' : centre f.1 p' = ρ'.shift 0)
    (hs : ∀ y, ∃ e, f.1.1 p.1 = Sum.inr ⟨q.1, e⟩ ∧ e.map (p.2, y) = (q.2, ρ.apply y))
    (hs' : ∀ y, ∃ e, f.1.1 p'.1 = Sum.inr ⟨q.1, e⟩ ∧ e.map (p'.2, y) = (q.2, ρ'.apply y))
    (hlt : centre f.1 p < centre f.1 p') {u u' : ℝ} (hu : |u| < 1) (hu' : |u'| < 1) :
    ρ.scale 0 * u + ρ.shift 0 < ρ'.scale 0 * u' + ρ'.shift 0 := by
  have ha := ρ.scale_pos 0
  have ha' := ρ'.scale_pos 0
  rw [abs_lt] at hu hu'
  suffices hsep : ρ.shift 0 + ρ.scale 0 ≤ ρ'.shift 0 - ρ'.scale 0 by nlinarith
  by_contra hne
  rw [hρ, hρ'] at hlt
  obtain ⟨z, hz1, hz2⟩ := exists_between (show
    max (ρ.shift 0 - ρ.scale 0) (ρ'.shift 0 - ρ'.scale 0) <
      min (ρ.shift 0 + ρ.scale 0) (ρ'.shift 0 + ρ'.scale 0) by
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [not_le.1 hne])
  rw [max_lt_iff] at hz1
  rw [lt_min_iff] at hz2
  have key : ∀ τ : RectMap 1, τ.shift 0 - τ.scale 0 < z → z < τ.shift 0 + τ.scale 0 →
      ∃ y : Cube 1, (τ.apply y : Fin 1 → ℝ) 0 = z := by
    intro τ h1 h2
    refine ⟨⟨fun _ => (z - τ.shift 0) / τ.scale 0, fun _ => ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos (τ.scale_pos 0), div_lt_one (τ.scale_pos 0), abs_lt]
      constructor <;> linarith
    · have h0 := (τ.scale_pos 0).ne'
      change τ.scale 0 * ((z - τ.shift 0) / τ.scale 0) + τ.shift 0 = z
      field_simp
      ring
  obtain ⟨y, hy⟩ := key ρ hz1.1 hz2.1
  obtain ⟨y', hy'⟩ := key ρ' hz1.2 hz2.2
  obtain ⟨e, he, hey⟩ := hs y
  obtain ⟨e', he', hey'⟩ := hs' y'
  have hyy : ρ.apply y = ρ'.apply y' :=
    Subtype.ext (funext fun d => by rw [Subsingleton.elim d 0]; exact hy.trans hy'.symm)
  have hpp : p = p' :=
    eq_of_apply_eq he he' (hey.trans ((congrArg (Prod.mk q.2) hyy).trans hey'.symm))
  subst hpp
  rw [← hρ, ← hρ'] at hlt
  exact (lt_irrefl _ hlt).elim

theorem abs_centre_lt (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N)
    {p : Intervals (RectFam.cubesFam k)} {q : Intervals (RectFam.cubesFam N)}
    (h : target f.1 p = some q) : |centre f.1 p| < 1 := by
  obtain ⟨e, ρ, -, hc, -⟩ := exists_rectMap h
  rw [hc]
  have h1 : |ρ.shift 0| + ρ.scale 0 ≤ 1 := (ρ.2 0).2
  linarith [ρ.scale_pos 0]

/-- The first label of the first labels is the first label. -/
theorem firstLabel_comp (f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N)
    (g : RectFam.cubes.{1} (n := 1) N ⟶ RectFam.cubes K) (s : Intervals (RectFam.cubesFam K))
    (x : ∀ i, FrFam.Hom.index (f.1 ≫ g.1) i = some s.1 → Fin (k i) → Option Bool)
    (hx : ∀ j i, FrFam.Hom.index g.1 j = some s.1 → FrFam.Hom.index f.1 i = some j →
      FrFam.Hom.index (f.1 ≫ g.1) i = some s.1) :
    firstLabel (centre g.1) (labels g.1 s fun j hj c => firstLabel (centre f.1)
      (labels f.1 ⟨j, c⟩ fun i hi => x i (hx j i hj hi))) =
        firstLabel (centre (f.1 ≫ g.1)) (labels (f.1 ≫ g.1) s x) := by
  have hlab : ∀ q p, target f.1 p = some q →
      target (f.1 ≫ g.1) p = target g.1 q := fun q p h =>
    (target_comp f g p).trans (congrArg (fun o => o.bind (target g.1)) h)
  refine firstLabel_bind (pos₁ := centre f.1) (target f.1) (fun q => ?_) (fun p hp => ?_)
    (fun p p' q hp _ hb hb' hle => ?_) (fun p p' q q' hp hp' hb hb' hle => ?_) (fun q => ?_)
    (isSeparated_labels g s _) (isSeparated_labels (k := k) (N := K) ⟨f.1 ≫ g.1,
      f.2.comp g.2⟩ s x)
  · by_cases hq : target g.1 q = some s
    · refine (labels_of_target hq).trans
        (congrArg (firstLabel (centre f.1)) (funext fun p => ?_))
      by_cases hp : target f.1 p = some q
      · exact (labels_of_target hp).trans
          ((labels_of_target ((hlab q p hp).trans hq)).symm.trans (if_pos hp).symm)
      · exact (labels_of_target_ne hp).trans (if_neg hp).symm
    · refine (labels_of_target_ne hq).trans (firstLabel_eq_none fun p => ?_).symm
      by_cases hp : target f.1 p = some q
      · exact (if_pos hp).trans
          (labels_of_target_ne fun hn => hq ((hlab q p hp).symm.trans hn))
      · exact if_neg hp
  · have h := target_of_labels_ne_none hp
    obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.1 ((target_comp f g p).symm.trans h)
    exact ⟨q, hq⟩
  · have hq : target g.1 q = some s := (hlab q p hb).symm.trans (target_of_labels_ne_none hp)
    obtain ⟨ρ, -, hρ⟩ := exists_centre_comp g hq
    rw [hρ f p hb, hρ f p' hb'] at hle
    nlinarith [ρ.scale_pos 0]
  · have hq : target g.1 q = some s := (hlab q p hb).symm.trans (target_of_labels_ne_none hp)
    have hq' : target g.1 q' = some s :=
      (hlab q' p' hb').symm.trans (target_of_labels_ne_none hp')
    by_contra hn
    obtain ⟨e, ρ, he, hc, hρ⟩ := exists_rectMap hq
    obtain ⟨e', ρ', he', hc', hρ'⟩ := exists_rectMap hq'
    obtain ⟨σ, hσ, hf⟩ := exists_centre_comp g hq
    obtain ⟨σ', hσ', hf'⟩ := exists_centre_comp g hq'
    obtain ⟨e₁, ρ₁, h₁, hc₁, hρ₁⟩ := exists_rectMap hb
    obtain ⟨e₂, ρ₂, h₂, hc₂, hρ₂⟩ := exists_rectMap hb'
    have key := lt_of_centre_lt hc' hc (fun y => ⟨e', he', hρ' y⟩)
      (fun y => ⟨e, he, hρ y⟩) (not_le.1 hn) (abs_centre_lt f hb') (abs_centre_lt f hb)
    have e3 : centre (f.1 ≫ g.1) p = ρ.scale 0 * centre f.1 p + ρ.shift 0 := by
      rw [hc₁]
      refine (centre_of_inr ((FrFam.comp_val f.1 g.1 p.1).trans
        ((congrArg (FrFam.Slot.comp g.1.1) h₁).trans
          (FrFam.Slot.comp_inr_inr g.1.1 q.1 e₁ he))) p.2).trans ?_
      refine (congrArg (fun z : Fin (K s.1) × Cube 1 => (z.2 : Fin 1 → ℝ) 0)
        ((congrArg e.map (hρ₁ middle)).trans (hρ _))).trans ?_
      change ρ.scale 0 * (ρ₁.scale 0 * (0 : ℝ) + ρ₁.shift 0) + ρ.shift 0 = _
      rw [mul_zero, zero_add]
    have e4 : centre (f.1 ≫ g.1) p' = ρ'.scale 0 * centre f.1 p' + ρ'.shift 0 := by
      rw [hc₂]
      refine (centre_of_inr ((FrFam.comp_val f.1 g.1 p'.1).trans
        ((congrArg (FrFam.Slot.comp g.1.1) h₂).trans
          (FrFam.Slot.comp_inr_inr g.1.1 q'.1 e₂ he'))) p'.2).trans ?_
      refine (congrArg (fun z : Fin (K s.1) × Cube 1 => (z.2 : Fin 1 → ℝ) 0)
        ((congrArg e'.map (hρ₂ middle)).trans (hρ' _))).trans ?_
      change ρ'.scale 0 * (ρ₂.scale 0 * (0 : ℝ) + ρ₂.shift 0) + ρ'.shift 0 = _
      rw [mul_zero, zero_add]
    rw [e3, e4] at hle
    linarith
  · intro p p' hp hp' hc
    have hb : ∀ {p}, blockLabels (target f.1) (labels (f.1 ≫ g.1) s x) q p ≠ none →
        target f.1 p = some q := fun h => by_contra fun hn => h (if_neg hn)
    rw [eq_of_centre_eq (hb hp) (hb hp') hc]

end Rect

/-- The rule of the first label on the families of unions of intervals. -/
def cubesFunctor : RectFam.{1} 1 ⥤ TypeProd where
  obj a := ⟨a.1.card, fun i => Fin (numCubes (a.1.piece i)) → Option Bool⟩
  map f := ⟨FrFam.Hom.index f.1, fun j x c =>
    firstLabel (centre f.1) (labels f.1 ⟨j, c⟩ x)⟩
  map_id a := by
    obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
    refine TypeProd.hom_ext rfl fun j x => funext fun c => ?_
    have h : ∀ p, target (𝟙 (RectFam.cubesFam.{1} (n := 1) k)) p = some p := fun p => rfl
    refine (firstLabel_single (p := (⟨j, c⟩ : Intervals (RectFam.cubesFam k)))
      fun p hp => ?_).trans ?_
    · exact labels_of_target_ne fun hn => hp (Option.some.inj ((h p).symm.trans hn))
    · exact labels_of_target (h _)
  map_comp {a b c} f g := by
    obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
    obtain ⟨l, N, rfl⟩ := RectFam.exists_eq_cubes b
    obtain ⟨r, K, rfl⟩ := RectFam.exists_eq_cubes c
    refine TypeProd.hom_ext ((FrFam.indexFunctor 1).map_comp f.1 g.1) fun j x =>
      funext fun c => ?_
    exact (firstLabel_comp f g ⟨j, c⟩ x fun j' i hj hi =>
      (congrFun ((FrFam.indexFunctor 1).map_comp f.1 g.1) i).trans (by
        change (FrFam.Hom.index f.1 i).bind _ = _
        rw [hi]
        exact hj)).symm

/-- The landing depends continuously on the morphism. -/
theorem continuous_landing {m l : ℕ} {k : Fin m → ℕ} {N : Fin l → ℕ}
    (p : Intervals (RectFam.cubesFam k)) :
    (IsLocallyConstant fun f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N => target f.1 p) ∧
      Continuous fun f : RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N => centre f.1 p := by
  let g : (RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N) →
      PUnit.{1} ⊕ Σ j : Fin l, Fin (N j) × Cube 1 := fun f =>
    Sum.map id (fun s : Σ j : Fin l, Emb1 (Sum.inl (k p.1) : Piece 1) (Sum.inl (N j)) =>
      ⟨s.1, s.2.map (p.2, middle)⟩) (f.1.1 p.1)
  have hg : Continuous g := (continuous_id.sumMap (continuous_sigma fun j =>
    (continuous_sigmaMk (σ := fun j : Fin l => Fin (N j) × Cube 1) (i := j)).comp
      ((continuous_eval_const (p.2, middle)).comp (Emb1.continuous_map _ _)))).comp
        (RectFam.continuous_slot (a := RectFam.cubes.{1} (n := 1) k) (b := RectFam.cubes N) p.1)
  constructor
  · let _ : TopologicalSpace (Option (Intervals (RectFam.cubesFam.{1} (n := 1) N))) := ⊥
    have hd : DiscreteTopology (Option (Intervals (RectFam.cubesFam.{1} (n := 1) N))) := ⟨rfl⟩
    refine (@IsLocallyConstant.iff_continuous _
      (Option (Intervals (RectFam.cubesFam.{1} (n := 1) N)))
      _ _ hd _).2 ?_
    have h : Continuous fun z : PUnit.{1} ⊕ Σ j : Fin l, Fin (N j) × Cube 1 =>
        (Sum.elim (fun _ => none) (fun s => some ⟨s.1, s.2.1⟩) z :
          Option (Intervals (RectFam.cubesFam.{1} (n := 1) N))) :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j =>
        (continuous_of_discreteTopology (f := fun c : Fin (N j) =>
          (some ⟨j, c⟩ : Option (Intervals (RectFam.cubesFam.{1} (n := 1) N))))).comp
            continuous_fst⟩
    refine (h.comp hg).congr fun f => ?_
    simp only [Function.comp_apply, g, target, landing]
    rcases f.1.1 p.1 with u | s <;> rfl
  · have h : Continuous fun z : PUnit.{1} ⊕ Σ j : Fin l, Fin (N j) × Cube 1 =>
        Sum.elim (fun _ => (0 : ℝ)) (fun s => (s.2.2 : Fin 1 → ℝ) 0) z :=
      continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j =>
        (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)⟩
    refine (h.comp hg).congr fun f => ?_
    simp only [Function.comp_apply, g, centre, landing]
    rcases f.1.1 p.1 with u | s <;> rfl

/-- A path of embeddings does not change the order of intervals, so it does not change the first
labels. -/
theorem isConstantOnEdges_cubesFunctor : CoherentNerve.IsConstantOnEdges cubesFunctor := by
  intro a b e
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes a
  obtain ⟨l, N, rfl⟩ := RectFam.exists_eq_cubes b
  have hidx := RectFam.isConstantOnEdges_index e
  rw [RectFam.homEquiv'_symm_eq, RectFam.homEquiv'_symm_eq] at hidx ⊢
  let T := TopCat.of (RectFam.cubes.{1} (n := 1) k ⟶ RectFam.cubes N)
  let φ : C(stdSimplex ℝ (Fin 2), T) := TopCat.toSSetObjEquiv T (op ⦋1⦌) e
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have key : ∀ (s t : stdSimplex ℝ (Fin 2)) j
      (x : ∀ i, FrFam.Hom.index (φ s).1 i = some j → Fin (k i) → Option Bool)
      (hi : ∀ i, FrFam.Hom.index (φ t).1 i = some j → FrFam.Hom.index (φ s).1 i = some j)
      (c : Fin (N j)),
      firstLabel (centre (φ s).1) (labels (φ s).1 ⟨j, c⟩ x) =
        firstLabel (centre (φ t).1) (labels (φ t).1 ⟨j, c⟩ fun i h => x i (hi i h)) := by
    intro s t j x hi c
    have htar : ∀ p, target (φ s).1 p = target (φ t).1 p := fun p =>
      ((continuous_landing p).1.comp_continuous φ.continuous).apply_eq_of_preconnectedSpace s t
    have hlab : ∀ p, labels (φ t).1 ⟨j, c⟩ (fun i h => x i (hi i h)) p =
        labels (φ s).1 ⟨j, c⟩ x p := fun p => by
      by_cases h : target (φ s).1 p = some ⟨j, c⟩
      · exact (labels_of_target ((htar p).symm.trans h)).trans (labels_of_target h).symm
      · exact (labels_of_target_ne fun h' => h ((htar p).trans h')).trans
          (labels_of_target_ne h).symm
    refine (firstLabel_congr id hlab (fun p _ => ⟨p, rfl⟩) (fun p p' hp hp' => ?_)
      (isSeparated_labels _ _ _)).symm
    have h1 := target_of_labels_ne_none hp
    have h2 := target_of_labels_ne_none hp'
    by_cases hpp : p = p'
    · subst hpp
      exact iff_of_true le_rfl le_rfl
    let d : stdSimplex ℝ (Fin 2) → ℝ := fun u => centre (φ u).1 p - centre (φ u).1 p'
    have hd : Continuous d := ((continuous_landing p).2.comp φ.continuous).sub
      ((continuous_landing p').2.comp φ.continuous)
    have hne : ∀ u, d u ≠ 0 := fun u h0 => hpp (eq_of_centre_eq
      ((((continuous_landing p).1.comp_continuous φ.continuous).apply_eq_of_preconnectedSpace
        u s).trans h1)
      ((((continuous_landing p').1.comp_continuous φ.continuous).apply_eq_of_preconnectedSpace
        u s).trans h2) (sub_eq_zero.1 h0))
    have hsign : ∀ u u', d u ≤ 0 → d u' ≤ 0 := fun u u' hu => by
      by_contra hu'
      obtain ⟨v, hv⟩ := intermediate_value_univ u u' hd ⟨hu, (not_le.1 hu').le⟩
      exact hne v hv
    simp only [id]
    rw [← sub_nonpos, ← sub_nonpos (b := centre (φ t).1 p')]
    exact ⟨hsign s t, hsign t s⟩
  refine TypeProd.hom_ext hidx fun j x => funext fun c => ?_
  exact key _ _ j x (fun i h => (congrFun hidx i).trans h) c

/-- The map of nerves given by the rule of the first label. -/
def nerveLabel : SimplicialNerve (RectFam.{1} 1) ⟶ nerve TypeProd where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_cubesFunctor d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_cubesFunctor g.unop S

/-- The first label as an algebra over the little intervals in sets. -/
def algebra : (cubeFamilies.{1} 1 : SSet.{1}) ⟶ nerve TypeProd :=
  RectFam.nerveIso.inv ≫ nerveLabel

theorem nerveIso_hom_comp_algebra : RectFam.nerveIso.hom ≫ algebra = nerveLabel :=
  Iso.hom_inv_id_assoc _ _

theorem nerveLabel_app_edge {a b : RectFam.{1} 1} (f : a ⟶ b) :
    nerveLabel.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{1} 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (cubesFunctor.map f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_cubesFunctor 1 _).trans
    (CoherentNerve.mk₁_comp f cubesFunctor)

/-- The algebra of the first label is symmetric monoidal. -/
theorem isSymMonFunctor_algebra :
    IsSymMonFunctor (cubeFamilies.proj 1) TypeProd.proj algebra := by
  have hover : algebra ≫ TypeProd.proj = cubeFamilies.proj 1 := by
    rw [← cancel_epi RectFam.nerveIso.hom, ← Category.assoc, nerveIso_hom_comp_algebra,
      RectFam.nerveIso_hom_comp_proj]
    ext d S
    rfl
  refine ⟨hover, ?_⟩
  rintro ⟨e, hm⟩ he
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  obtain ⟨⟨m⟩, P⟩ := X
  obtain ⟨k, hk⟩ : ∃ k : Fin m → ℕ, P = fun i => Sum.inl (k i) := by
    choose k hk using hX
    exact ⟨k, funext hk⟩
  subst hk
  let α : Fin m → Option (Fin Y.card) := FrFam.Hom.index f
  let ε := fun j => Fintype.equivFin (Σ i : {i // α i = some j}, Fin (k i))
  let u := RectFam.unionHom.{1} (n := 1) (α := α) (k := k) ε
  refine isCoCartesianEdge_app_of_edge TypeProd.index (q := cubeFamilies.proj 1)
    algebra hover he (u := ⟨_, RectFam.unionHom_mem_cubeFamilies _⟩)
    (RectFam.isCoCartesianEdge_unionHom ε) ?_ ?_ ?_
  · exact Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ u.1).trans
      (FrOp.δ_one_ofNerve_app_mk₁ f).symm)
  · refine (FrOp.proj_app_edge u.1).trans (Eq.trans ?_ (FrOp.proj_app_edge f).symm)
    exact congrArg (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of Y.card))
      (RectFam.index_unionHom _)
  · have h1 : RectFam.nerveIso.hom.app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (RectFam.{1} 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ u)) =
        (⟨_, RectFam.unionHom_mem_cubeFamilies ε⟩ : (cubeFamilies.{1} 1 : SSet.{1}) _⦋1⦌) :=
      Subtype.ext (RectFam.nerveMap_app_edge u)
    have h2 : algebra.app (op ⦋1⦌)
        (⟨_, RectFam.unionHom_mem_cubeFamilies ε⟩ : (cubeFamilies.{1} 1 : SSet.{1}) _⦋1⦌) =
        ComposableArrows.mk₁ (cubesFunctor.map u) := by
      rw [← h1, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, nerveIso_hom_comp_algebra]
      exact nerveLabel_app_edge u
    refine (congrArg (IsCoCartesianEdge TypeProd.proj) h2).mpr
      (TypeProd.isCoCartesianEdge_of_bijective _ fun j => ?_)
    have hu : ∀ (i : {i // α i = some j}) (a : Fin (k i)),
        target u.1 ⟨i.1, a⟩ = some ⟨j, ε j ⟨i, a⟩⟩ := fun i a => by
      rw [target, landing]
      change ((Sum.elim _ _ (RectFam.unionSlot ε i.1) : Option _)).map Prod.fst = _
      rw [RectFam.unionSlot_of_some ε i.2]
      rfl
    have key : ∀ (x : ∀ i, FrFam.Hom.index u.1 i = some j → Fin (k i) → Option Bool)
        (i : {i // α i = some j}) (a : Fin (k i)),
        (cubesFunctor.map u).map j x (ε j ⟨i, a⟩) =
          x i.1 ((congrFun (RectFam.index_unionHom ε) i.1).trans i.2) a := by
      intro x i a
      refine (firstLabel_single (p := (⟨i.1, a⟩ : Intervals (RectFam.cubesFam k)))
        fun p hp => ?_).trans ?_
      swap
      · exact labels_of_target (hu i a)
      · refine labels_of_target_ne fun hn => hp ?_
        obtain ⟨i', a'⟩ := p
        have hi' : α i' = some j :=
          (congrFun (RectFam.index_unionHom ε) i').symm.trans (index_of_target hn)
        have h3 := Option.some.inj ((hu ⟨i', hi'⟩ a').symm.trans hn)
        have h4 := (ε j).injective (eq_of_heq (Sigma.mk.inj h3).2)
        cases h4
        rfl
    refine ⟨fun x y h => funext fun i => funext fun hi => funext fun a => ?_, fun y => ?_⟩
    · have hi' : α i = some j := (congrFun (RectFam.index_unionHom ε) i).symm.trans hi
      exact (key x ⟨i, hi'⟩ a).symm.trans ((congrFun h _).trans (key y ⟨i, hi'⟩ a))
    · refine ⟨fun i hi a => y (ε j ⟨⟨i,
        (congrFun (RectFam.index_unionHom ε) i).symm.trans hi⟩, a⟩), funext fun c => ?_⟩
      obtain ⟨⟨i, a⟩, rfl⟩ := (ε j).surjective c
      exact key _ i a

end

end FirstLabel

end FactorizationHomology
