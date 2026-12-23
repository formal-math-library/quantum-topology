import Canon.AlgebraicTopology.FactorizationHomology.MarkedConfiguration

open CategoryTheory Opposite Operad

namespace MarkedConfigurationSanity

/-- A little cube `c` maps the open unit cube onto its open box. -/
theorem mem_openBox_iff {n : ℕ} (c : LittleCube n) (x : Fin n → ℝ) :
    x ∈ c.openBox ↔ ∃ t ∈ (LittleCube.unit : LittleCube n).openBox, c.toFun t = x := by
  constructor
  · intro hx
    refine ⟨fun i ↦ (x i - c.lo i) / (c.hi i - c.lo i), Set.mem_univ_pi.2 fun i ↦ ?_, ?_⟩
    · have h : c.lo i < x i ∧ x i < c.hi i := Set.mem_univ_pi.1 hx i
      have hw := sub_pos.2 (c.lo_lt_hi i)
      show (0 : ℝ) < (x i - c.lo i) / (c.hi i - c.lo i) ∧ (x i - c.lo i) / (c.hi i - c.lo i) < 1
      exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
    · funext i
      show (c.hi i - c.lo i) * ((x i - c.lo i) / (c.hi i - c.lo i)) + c.lo i = x i
      rw [mul_div_cancel₀ _ (sub_pos.2 (c.lo_lt_hi i)).ne']
      ring
  · rintro ⟨t, ht, rfl⟩
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    have h : (0 : ℝ) < t i ∧ t i < 1 := Set.mem_univ_pi.1 ht i
    have hw := sub_pos.2 (c.lo_lt_hi i)
    show c.lo i < (c.hi i - c.lo i) * t i + c.lo i ∧ (c.hi i - c.lo i) * t i + c.lo i < c.hi i
    constructor <;> nlinarith [h.1, h.2]

/-- A little cube is injective on `ℝⁿ`. -/
theorem toFun_injective {n : ℕ} (c : LittleCube n) : Function.Injective c.toFun :=
  fun t t' h ↦ funext fun i ↦ by
    have h' : (c.hi i - c.lo i) * t i + c.lo i = (c.hi i - c.lo i) * t' i + c.lo i := congrFun h i
    exact mul_left_cancel₀ (sub_pos.2 (c.lo_lt_hi i)).ne' (by linarith)

/-- A little cube's open box lies in the open unit cube. -/
theorem openBox_subset_unit {n : ℕ} (c : LittleCube n) :
    c.openBox ⊆ (LittleCube.unit : LittleCube n).openBox := fun x hx ↦
  Set.mem_univ_pi.2 fun i ↦ by
    have h : c.lo i < x i ∧ x i < c.hi i := Set.mem_univ_pi.1 hx i
    show (0 : ℝ) < x i ∧ x i < 1
    exact ⟨(c.zero_le_lo i).trans_lt h.1, h.2.trans_le (c.hi_le_one i)⟩

/-- Remark 5.1.3.10 for `Û`: the projection `Û(E, ρ) → U^a(E, ρ)` has image the `f` with
`p(r) ∈ f({ρ(r)} × 2^k)` for every `r`.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem uHat_range {k a : ℕ} (p : Fin a → Fin k → ℝ) (X : LittleCubesTensor.Marked k a) :
    Set.range (fun x : LittleCubesTensor.Marked.uHat p X ↦ x.1.1) =
      {f | ∀ r, ∃ j c, f.hom.1 (X.mark r) = some (j, c) ∧ p r ∈ c.openBox} := by
  ext f
  constructor
  · rintro ⟨⟨⟨f, q⟩, hx⟩, rfl⟩ r
    obtain ⟨⟨j, c⟩, hjc, he⟩ := Option.map_eq_some_iff.1 (hx r)
    have he' : c.toFun (q r) = p r := he
    exact ⟨j, c, hjc, by rw [← he']; exact (mem_openBox_iff c _).2 ⟨_, (q r).2, rfl⟩⟩
  · intro hf
    choose j c hjc hp using hf
    choose t ht htx using fun r ↦ (mem_openBox_iff (c r) (p r)).1 (hp r)
    exact ⟨⟨(f, fun r ↦ ⟨t r, ht r⟩), fun r ↦ by
      simp only [hjc r, Option.map_some, htx r]⟩, rfl⟩

/-- The projection `Û(E, ρ) → U^a(E, ρ)` is injective: the point `q` of the fibre is determined by
`f` (with `uHat_range`, `Û(E, ρ)` is Remark 5.1.3.10's subset of `U^a(E, ρ)`).
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem uHat_proj_injective {k a : ℕ} (p : Fin a → Fin k → ℝ)
    (X : LittleCubesTensor.Marked k a) :
    Function.Injective (fun x : LittleCubesTensor.Marked.uHat p X ↦ x.1.1) := by
  intro x y hxy
  obtain ⟨⟨f, q⟩, hx⟩ := x
  obtain ⟨⟨f', q'⟩, hy⟩ := y
  change f = f' at hxy
  subst hxy
  refine Subtype.ext (Prod.ext rfl (funext fun r ↦ Subtype.ext ?_))
  obtain ⟨⟨j, c⟩, hjc, he⟩ := Option.map_eq_some_iff.1 (hx r)
  have hjc' : f.hom.1 (X.mark r) = some (j, c) := hjc
  have h2 : (f.hom.1 (X.mark r)).map (fun c ↦ c.2.toFun (q' r).1) = some (p r) := hy r
  rw [hjc', Option.map_some] at h2
  have he' : c.toFun (q r) = p r := he
  have h2' : c.toFun (q' r) = p r := Option.some.inj h2
  exact toFun_injective c (he'.trans h2'.symm)

/-- The cube `[0, 1/2] ⊆ 2¹`. -/
noncomputable def halfCube : LittleCube 1 :=
  ⟨0, fun _ ↦ 1 / 2, fun _ ↦ le_rfl, fun _ ↦ by show (0 : ℝ) < 1 / 2; norm_num,
    fun _ ↦ by show (1 : ℝ) / 2 ≤ 1; norm_num⟩

/-- The object `(⟨1⟩, id)` of `E_1` with `a = 1`. -/
abbrev markedOne : LittleCubesTensor.Marked 1 1 := ⟨1, Function.Embedding.refl _⟩

/-- The endomorphism of `(⟨1⟩, id)` shrinking `2¹` onto `[0, 1/2]`. -/
noncomputable def halfHom : markedOne ⟶ markedOne :=
  ⟨⟨fun _ ↦ some (0, halfCube), fun a b _ _ _ h _ _ ↦ absurd (Subsingleton.elim a b) h⟩,
    ⟨Equiv.refl _, fun _ ↦ congrArg some (Subsingleton.elim _ _)⟩,
    fun _ ↦ congrArg some (Subsingleton.elim _ _)⟩

/-- The identity embedding, a point of `U^1(⟨1⟩, id)`. -/
def idU : (LittleCubesTensor.Marked.uFunctor 1 1).obj (op markedOne) :=
  𝟙 (⟨(1 : ℕ)⟩ : LittleCubesTensor.Envelope 1)

/-- Non-instance: `Û` is not a subfunctor of `U^a`. For `p = 3/4` and the identity `f` (whose
marked cube contains `p`), precomposing with the shrinking `[0, 1/2] ↪ 2¹` leaves the fibre.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem uHat_not_functorial :
    ∃ (X : LittleCubesTensor.Marked 1 1) (α : X ⟶ X)
      (f : (LittleCubesTensor.Marked.uFunctor 1 1).obj (op X)),
      f ∈ Set.range (fun x : LittleCubesTensor.Marked.uHat (fun _ _ ↦ 3 / 4) X ↦ x.1.1) ∧
      (LittleCubesTensor.Marked.uFunctor 1 1).map α.op f ∉
        Set.range (fun x : LittleCubesTensor.Marked.uHat (fun _ _ ↦ 3 / 4) X ↦ x.1.1) := by
  refine ⟨markedOne, halfHom, idU, ?_, ?_⟩
  · rw [uHat_range, Set.mem_ofPred_eq]
    intro r
    refine ⟨r, LittleCube.unit, rfl, Set.mem_univ_pi.2 fun i ↦ ?_⟩
    show (0 : ℝ) < 3 / 4 ∧ (3 : ℝ) / 4 < 1
    constructor <;> norm_num
  · rw [uHat_range, Set.mem_ofPred_eq]
    intro h
    obtain ⟨j, c, hjc, hp⟩ := h 0
    have hc : c = LittleCube.unit.comp halfCube := (Prod.mk.inj (Option.some.inj hjc.symm)).2
    subst hc
    have h2 : (3 : ℝ) / 4 < (1 - 0) * (1 / 2) + 0 := (Set.mem_univ_pi.1 hp 0).2
    norm_num at h2

/-- Degenerate case: if some marked point `p r` lies outside the open unit cube, `Û(E, ρ)` is empty
(every marked cube of `f` lies in the unit cube).
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem uHat_isEmpty_of_not_mem {k a : ℕ} (p : Fin a → Fin k → ℝ)
    (X : LittleCubesTensor.Marked k a) (r : Fin a)
    (hp : p r ∉ (LittleCube.unit : LittleCube k).openBox) :
    IsEmpty (LittleCubesTensor.Marked.uHat p X) := by
  refine ⟨fun ⟨⟨f, q⟩, hx⟩ ↦ hp ?_⟩
  obtain ⟨⟨j, c⟩, -, he⟩ := Option.map_eq_some_iff.1 (hx r)
  have he' : c.toFun (q r) = p r := he
  exact openBox_subset_unit c (he' ▸ (mem_openBox_iff c _).2 ⟨_, (q r).2, rfl⟩)

/-- Degenerate case `a = 0`: with no marked points there is no condition, and the projection
`Û(E, ρ) → U^0(E, ρ)`, `(f, q) ↦ f`, is onto.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem uHat_zero_proj_surjective {k : ℕ} (p : Fin 0 → Fin k → ℝ)
    (X : LittleCubesTensor.Marked k 0) :
    Function.Surjective (fun x : LittleCubesTensor.Marked.uHat p X ↦ x.1.1) :=
  fun f ↦ ⟨⟨(f, finZeroElim), fun r ↦ r.elim0⟩, rfl⟩

/-- Remark 5.1.3.10 for `T̂`: the projection `T̂(W, ρ) → T^a(W, ρ)` has image the `f` with `p(r)`
in the cube `f({ρ(r)} × 2^{k+1})` (inner cube × outer interval) for every `r`.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem tHat_range {k a : ℕ} (p : Fin a → Fin (k + 1) → ℝ) (X : WreathModel.Marked 1 k a) :
    Set.range (fun x : WreathModel.Marked.tHat p X ↦ x.1.1) =
      {f | ∀ r, ∃ q, f.hom.1 (X.mark r).1 = some q ∧ ∃ l d,
        q.2.2.1 (X.mark r).2 = some (l, d) ∧ p r ∈ (d.prod q.2.1).openBox} := by
  ext f
  constructor
  · rintro ⟨⟨⟨f, t⟩, hx⟩, rfl⟩ r
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 (hx r)
    obtain ⟨⟨l, d⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
    have he' : (d.prod q.2.1).toFun (t r) = p r := he
    exact ⟨q, hq, l, d, hd, by rw [← he']; exact (mem_openBox_iff _ _).2 ⟨_, (t r).2, rfl⟩⟩
  · intro hf
    choose q hq l d hd hp using hf
    choose t ht htx using fun r ↦ (mem_openBox_iff _ (p r)).1 (hp r)
    exact ⟨⟨(f, fun r ↦ ⟨t r, ht r⟩), fun r ↦ by
      simp only [hq r, Option.bind_some, hd r, Option.map_some, htx r]⟩, rfl⟩

/-- The projection `T̂(W, ρ) → T^a(W, ρ)` is injective (with `tHat_range`, `T̂(W, ρ)` is Remark
5.1.3.10's subset of `T^a(W, ρ)`).
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem tHat_proj_injective {k a : ℕ} (p : Fin a → Fin (k + 1) → ℝ)
    (X : WreathModel.Marked 1 k a) :
    Function.Injective (fun x : WreathModel.Marked.tHat p X ↦ x.1.1) := by
  intro x y hxy
  obtain ⟨⟨f, t⟩, hx⟩ := x
  obtain ⟨⟨f', t'⟩, hy⟩ := y
  change f = f' at hxy
  subst hxy
  refine Subtype.ext (Prod.ext rfl (funext fun r ↦ Subtype.ext ?_))
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 (hx r)
  obtain ⟨⟨l, d⟩, hd, he⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨q', hq', h'⟩ := Option.bind_eq_some_iff.1 (hy r)
  obtain ⟨⟨l', d'⟩, hd', he''⟩ := Option.map_eq_some_iff.1 h'
  obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans hd'))
  have e1 : (d.prod q.2.1).toFun (t r) = p r := he
  have e2 : (d.prod q.2.1).toFun (t' r) = p r := he''
  exact toFun_injective _ (e1.trans e2.symm)

/-- Degenerate case: if some marked point `p r` lies outside the open unit cube, `T̂(W, ρ)` is empty
(every cube `f({ρ(r)} × 2^{k+1})` lies in the unit cube).
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem tHat_isEmpty_of_not_mem {k a : ℕ} (p : Fin a → Fin (k + 1) → ℝ)
    (X : WreathModel.Marked 1 k a) (r : Fin a)
    (hp : p r ∉ (LittleCube.unit : LittleCube (k + 1)).openBox) :
    IsEmpty (WreathModel.Marked.tHat p X) := by
  refine ⟨fun ⟨⟨f, t⟩, hx⟩ ↦ hp ?_⟩
  obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 (hx r)
  obtain ⟨⟨l, d⟩, -, he⟩ := Option.map_eq_some_iff.1 h
  have he' : (d.prod q.2.1).toFun (t r) = p r := he
  exact openBox_subset_unit _ (he' ▸ (mem_openBox_iff _ _).2 ⟨_, (t r).2, rfl⟩)

/-- Degenerate case `a = 0`: with no marked points there is no condition, and the projection
`T̂(W, ρ) → T^0(W, ρ)`, `(f, q) ↦ f`, is onto.
Catalogue: qt-con-fiberwise-functors-t-and-over-a-marked-configuration-point-p. -/
theorem tHat_zero_proj_surjective {k : ℕ} (p : Fin 0 → Fin (k + 1) → ℝ)
    (X : WreathModel.Marked 1 k 0) :
    Function.Surjective (fun x : WreathModel.Marked.tHat p X ↦ x.1.1) :=
  fun f ↦ ⟨⟨(f, finZeroElim), fun r ↦ r.elim0⟩, rfl⟩

/-- The empty sequence `()`, the unit object of `W₀`. -/
def emptySeq (k k' : ℕ) : WreathModel.Active₀ k k' := ⟨⟨0, Fin.elim0⟩⟩

/-- For `n = 0` there is no active map to `⟨0⟩` out of a sequence with a nonzero entry, so
`T(W) = ∅` (not all of `Map_W(W, ⟨0⟩)`, and not `T` at another `n`).
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
theorem tDiagram_zero_isEmpty (k k' : ℕ) (W : WreathModel.Active₀ k k') (i : Fin W.obj.len)
    (hi : W.obj.obj i ≠ 0) : IsEmpty ((WreathModel.tDiagram k k' 0).obj (op W)) := by
  refine ⟨fun (f : (⟨W.obj⟩ : WreathModel.Active k k') ⟶ ⟨WreathModel.single k k' 0⟩) ↦ ?_⟩
  obtain ⟨q, -, hq⟩ := f.property i
  apply hq ⟨0, Nat.pos_of_ne_zero hi⟩
  cases h : q.2.2.1 ⟨0, Nat.pos_of_ne_zero hi⟩ with
  | none => rfl
  | some x => exact x.1.elim0

/-- Degenerate case: `T(()) = Map^act_W((), ⟨n⟩)` is a single point (the empty embedding).
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
theorem tDiagram_empty_unique (k k' n : ℕ) :
    Nonempty (Unique ((WreathModel.tDiagram k k' n).obj (op (emptySeq k k')))) :=
  ⟨{ default := (⟨⟨fun i ↦ i.elim0, fun a ↦ a.elim0⟩, fun i ↦ i.elim0⟩ :
        (⟨(emptySeq k k').obj⟩ : WreathModel.Active k k') ⟶ ⟨WreathModel.single k k' n⟩)
     uniq := fun _ ↦ InducedWideCategory.Hom.ext (Subtype.ext (funext fun i ↦ i.elim0)) }⟩

/-- For `n = 0` and `E = ⟨m⟩` with `m ≠ 0`, `U(E) = Map^act(⟨m⟩, ⟨0⟩) = ∅`.
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
theorem uDiagram_zero_isEmpty (k : ℕ) (E : LittleCubesTensor.Envelope₀ k) (a : Fin (E.obj : ℕ)) :
    IsEmpty ((LittleCubesTensor.uDiagram k 0).obj (op E)) := by
  refine ⟨fun (f : (⟨E.obj⟩ : LittleCubesTensor.Envelope k) ⟶ ⟨(0 : ℕ)⟩) ↦ ?_⟩
  apply f.property a
  cases h : f.hom.1 a with
  | none => rfl
  | some x => exact x.1.elim0

/-- Degenerate case: `U(⟨0⟩) = Map^act(⟨0⟩, ⟨n⟩)` is a single point (the empty embedding).
Catalogue: qt-con-the-functors-t-u-identifying-both-sides-of-via-unstraighteni. -/
theorem uDiagram_zero_unique (k n : ℕ) :
    Nonempty (Unique ((LittleCubesTensor.uDiagram k n).obj
      (op (⟨(0 : ℕ)⟩ : LittleCubesTensor.Envelope₀ k)))) :=
  ⟨{ default := (⟨⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0⟩ :
        (⟨(0 : ℕ)⟩ : LittleCubesTensor.Envelope k) ⟶ ⟨(n : ℕ)⟩)
     uniq := fun _ ↦ InducedWideCategory.Hom.ext (Subtype.ext (funext fun a ↦ a.elim0)) }⟩

end MarkedConfigurationSanity
