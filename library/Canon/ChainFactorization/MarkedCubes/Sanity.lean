import Canon.ChainFactorization.CubeNerve.Sanity
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FurtherTheory.MarkedCubes.AtMostOne
import Canon.Lemmas.FurtherTheory.SingleCubeHom
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap

/-!
# Tests for disks and pairs `ℝ^d ⊂ ℝ^n`

* There are two basic pieces.
* For the pair `ℝ ⊂ ℝ^2`: the submanifold is the slice of the marked cube, and an unmarked cube
  has none; scaling about the centre is a morphism of the pair, a move off the line is not; the
  plain disk embeds in the pair off the line but not over it; the pair maps to no plain disk; a
  homotopy of framings that tilts the line at an intermediate time is not allowed, while off the
  line it is free.
* Families of morphisms are continuous when the embeddings and the homotopies of framings are.
* Members that go to the same index are embedded disjointly; for `d = 0` no two pairs embed in one.
* Two rectilinear embeddings of the disk in the pair `ℝ ⊂ ℝ^2` are homotopic if and only if they lie
  on the same side of the line.
* The structure map and the maps from unions of cubes lie over pointed finite sets, send cubes to
  plain and to marked pieces, and embeddings to themselves and to their product extensions.
* The extension of slices gives the given embedding back on the slice, its image is a product
  with the normal cube, it is faithful, and for `d = n` it changes nothing.
* The map from unions of `d`-cubes sends a rectilinear map of the cube to the rectilinear map of
  the pair with the same scale factors and translations in the first `d` coordinates, and `1` and
  `0` in the others.
* The structure map records which member goes where and which is discarded; on the families with
  at most one pair in all it is an inner fibration with all coCartesian lifts.
* Both maps are symmetric monoidal: they send coCartesian edges to coCartesian edges, so that an
  algebra over disks and pairs restricts to an algebra over `n`-cubes and to one over `d`-cubes.
-/

noncomputable section

namespace ChainFactorization.MarkedCubesSanity

open CategoryTheory Topology Simplicial Opposite InfinityCat FactorizationHomology
open scoped unitInterval ContDiff

/-- The pair `ℝ ⊂ ℝ^2`. -/
abbrev pair : MarkedCubes 1 2 := ⟨1, fun _ => true⟩

/-- The disk `ℝ^2`. -/
abbrev disk : MarkedCubes 1 2 := ⟨1, fun _ => false⟩

/-- The disk and the pair are two different pieces. -/
theorem disk_ne_pair : disk ≠ pair := fun h => Bool.false_ne_true
  (congrArg (fun a : MarkedCubes 1 2 => decide (∃ i, a.marked i = true)) h |>.trans (by decide))

/-- There are no more than two basic pieces: of three unions of one piece two are equal. -/
theorem two_basic_pieces : ∀ a b c : MarkedCubes 1 2,
    a.card = 1 → b.card = 1 → c.card = 1 → a = b ∨ a = c ∨ b = c := by
  rintro ⟨m, f⟩ ⟨m', g⟩ ⟨m'', k⟩ (rfl : m = 1) (rfl : m' = 1) (rfl : m'' = 1)
  have ext : ∀ u v : Fin 1 → Bool, u 0 = v 0 →
      (⟨1, u⟩ : MarkedCubes 1 2) = ⟨1, v⟩ := fun u v h =>
    congrArg _ (funext fun i => by rwa [Subsingleton.elim i 0])
  rcases hf : f 0 <;> rcases hg : g 0 <;> rcases hk : k 0 <;>
    first
      | exact Or.inl (ext f g (hf.trans hg.symm))
      | exact Or.inr (Or.inl (ext f k (hf.trans hk.symm)))
      | exact Or.inr (Or.inr (ext g k (hg.trans hk.symm)))

/-- A point of the cube. -/
abbrev point (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) : Cube 2 :=
  ⟨![a, b], fun i => by fin_cases i <;> simpa⟩

theorem on_line_mem_submanifold (a : ℝ) (ha : |a| < 1) :
    ((0 : Fin 1), point a 0 ha (by simp)) ∈ pair.submanifold := by
  refine ⟨rfl, fun i hi => ?_⟩
  fin_cases i
  · simp at hi
  · rfl

theorem off_line_not_mem_submanifold : ∀ z : Cube 2, (z : Fin 2 → ℝ) 1 ≠ 0 →
    ((0 : Fin 1), z) ∉ (⟨1, fun _ => true⟩ : MarkedCubes 1 2).submanifold :=
  fun _ hz h => hz (h.2 1 le_rfl)

theorem not_mem_submanifold_disk (p : disk.pts) : p ∉ disk.submanifold :=
  fun h => Bool.false_ne_true h.1

theorem mem_axis_pair_iff (v : Fin 2 → ℝ) : v ∈ axis 1 2 ↔ v 1 = 0 :=
  ⟨fun h => h 1 le_rfl, fun h i hi => by fin_cases i <;> simp_all⟩

theorem twist_mapsTo_axis (ρ : RectMap 2) (t : ℝ) :
    Set.MapsTo ((ρ.twist t : GLn 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (axis 1 2) (axis 1 2) := by
  intro v hv i hi
  change RectMap.diagCLM _ v i = 0
  rw [RectMap.diagCLM_apply, hv i hi, mul_zero]

/-- Scaling about the centre is a morphism of the pair. -/
theorem half_isMarked : MarkedCubes.IsMarkedEmbedding pair pair (Emb1.ofRect RectMap.half) := by
  refine ⟨fun p => and_congr Iff.rfl ?_, fun p _ t => twist_mapsTo_axis _ _⟩
  rw [mem_axis_pair_iff, mem_axis_pair_iff, Emb1.ofRect_map_apply, RectMap.half,
    RectMap.apply_homothety]
  constructor <;> intro h <;> linarith

/-- A move off the line is no morphism of the pair. -/
theorem upper_not_isMarked :
    ¬ MarkedCubes.IsMarkedEmbedding pair pair (Emb1.ofRect RectMap.upper) := fun h => by
  have h₁ := ((h.1 ((0 : Fin 1), point 0 0 (by simp) (by simp))).2
    (on_line_mem_submanifold 0 (by simp))).2
  rw [mem_axis_pair_iff, Emb1.ofRect_map_apply] at h₁
  exact (RectMap.apply_upper_pos _ 1).ne' h₁

/-- The disk embeds in the pair off the line. -/
theorem disk_upper_isMarked :
    MarkedCubes.IsMarkedEmbedding disk pair (Emb1.ofRect RectMap.upper) := by
  refine ⟨fun p => ⟨fun h => ?_, fun h => (not_mem_submanifold_disk p h).elim⟩,
    fun p hp => (not_mem_submanifold_disk p hp).elim⟩
  have h₁ := (mem_axis_pair_iff _).1 h.2
  exact absurd h₁ (RectMap.apply_upper_pos _ 1).ne'

/-- A rectilinear embedding of the disk in the pair is one that misses the line. -/
theorem disk_isMarked_iff (ρ : RectMap 2) :
    MarkedCubes.IsMarkedEmbedding disk pair (Emb1.ofRect ρ) ↔ ρ.scale 1 ≤ |ρ.shift 1| := by
  have h₀ := ρ.scale_pos 1
  constructor
  · intro h
    by_contra! h₁
    have h₂ : |-ρ.shift 1 / ρ.scale 1| < 1 := by
      rwa [abs_div, abs_neg, abs_of_pos h₀, div_lt_one h₀]
    refine not_mem_submanifold_disk _ ((h.1 ((0 : Fin 1), point 0 _ (by simp) h₂)).1 ⟨rfl, ?_⟩)
    rw [mem_axis_pair_iff]
    change ρ.scale 1 * (-ρ.shift 1 / ρ.scale 1) + ρ.shift 1 = 0
    field_simp
    ring
  · intro h
    refine ⟨fun p => iff_of_false (fun hp => ?_) (not_mem_submanifold_disk p), fun p hp =>
      (not_mem_submanifold_disk p hp).elim⟩
    have h₁ : ρ.scale 1 * (p.2 : Fin 2 → ℝ) 1 + ρ.shift 1 = 0 := (mem_axis_pair_iff _).1 hp.2
    have h₂ := mul_lt_mul_of_pos_left (p.2.2 1) h₀
    rw [← abs_of_pos h₀, ← abs_mul, eq_neg_of_add_eq_zero_left h₁, abs_neg, abs_of_pos h₀,
      mul_one] at h₂
    exact h₂.not_ge h

/-- The complement of the line has to go to the complement. -/
theorem disk_over_line_not_isMarked :
    ¬ MarkedCubes.IsMarkedEmbedding (d := 1) ⟨1, fun _ => false⟩ ⟨1, fun _ => true⟩
      (Emb1.id (Sum.inl 1 : Piece 2)) := fun h =>
  not_mem_submanifold_disk ((0 : Fin 1), point 0 0 (by simp) (by simp))
    ((h.1 _).1 (on_line_mem_submanifold 0 (by simp)))

/-- Each piece has its own kind: a pair next to a disk. -/
theorem exists_mixed : ∃ (a : MarkedCubes 1 2) (p q : a.pts),
    p.2 = q.2 ∧ p ∈ a.submanifold ∧ q ∉ a.submanifold :=
  ⟨⟨2, fun i => i == 0⟩, ((0 : Fin 2), point 0 0 (by simp) (by simp)),
    ((1 : Fin 2), point 0 0 (by simp) (by simp)), rfl,
    ⟨rfl, (on_line_mem_submanifold 0 (by simp)).2⟩, fun h => Bool.false_ne_true h.1⟩

/-- The pair has no morphism to the disk. -/
theorem isEmpty_pair_hom_disk : IsEmpty (pair ⟶ disk) :=
  ⟨fun f => not_mem_submanifold_disk _
    ((f.2.1 ((0 : Fin 1), point 0 0 (by simp) (by simp))).2
      (on_line_mem_submanifold 0 (by simp)))⟩

/-- The vector `(0, 1)` times the first coordinate. -/
abbrev shearPart : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight ![0, 1]

theorem shearPart_sq : shearPart * shearPart = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_apply_eq_comp]

/-- The shear by `s`. -/
abbrev shear (s : ℝ) : GLn 2 where
  val := 1 + s • shearPart
  inv := 1 - s • shearPart
  val_inv := by simp [add_mul, mul_sub, shearPart_sq]
  inv_val := by simp [mul_add, sub_mul, shearPart_sq]

theorem continuous_shear : Continuous shear :=
  Units.continuous_iff.2 ⟨by fun_prop, by fun_prop⟩

/-- The identity of the cube has a homotopy of framings through the shears by `t (1 - t) a`. -/
theorem exists_tilt (a : C(Cube 2, ℝ)) : ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
    e.map = ContinuousMap.id _ ∧
      ∀ (p : Fin 1 × Cube 2) (t : I), e.path (p, t) = shear ((t : ℝ) * (1 - t) * a p.2) := by
  let γ : C((Fin 1 × Cube 2) × I, GLn 2) :=
    ⟨fun q => shear ((q.2 : ℝ) * (1 - q.2) * a q.1.2), continuous_shear.comp (by fun_prop)⟩
  have hγ : ∀ q : (Fin 1 × Cube 2) × I, (q.2 : ℝ) * (1 - q.2) = 0 → γ q = 1 :=
    fun q hq => Units.ext (by simp [γ, hq])
  refine ⟨⟨(ContinuousMap.id _, γ), ?_⟩, rfl, fun _ _ => rfl⟩
  obtain ⟨ho, -, hc⟩ := isEmb1_inl_iff.1 (isEmb1_id (Sum.inl 1 : Piece 2))
  refine isEmb1_inl_iff.2 ⟨ho, fun p => hγ _ (by simp), fun c => ?_⟩
  obtain ⟨r, f, hf, hF⟩ := hc c
  refine ⟨r, f, hf, fun y => ⟨(hF y).1, fun v => ?_⟩⟩
  rw [show γ ((c, y), 1) = 1 from hγ _ (by simp)]
  exact (hF y).2 v

/-- Morphisms with the same embedding and different homotopies of framings are separated: the
spaces of morphisms are spaces of framed embeddings. -/
theorem t2Space_hom (a b : MarkedCubes 1 2) : T2Space (a ⟶ b) := by
  have : T2Space (Piece.pts (Sum.inl b.card : Piece 2)) :=
    inferInstanceAs (T2Space (Fin b.card × Cube 2))
  have : T2Space (Emb1 (Sum.inl a.card : Piece 2) (Sum.inl b.card)) :=
    inferInstanceAs (T2Space (Subtype _))
  exact inferInstanceAs (T2Space (Subtype _))

/-- A shear by an angle that is not zero tilts the line. -/
theorem not_mapsTo_shear {s : ℝ} (hs : s ≠ 0) :
    ¬ Set.MapsTo ((shear s : GLn 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (axis 1 2) (axis 1 2) :=
  fun h => by
    have h₁ := (mem_axis_pair_iff _).1 (h (x := ![1, 0]) ((mem_axis_pair_iff _).2 rfl))
    simp [hs] at h₁

/-- The identity of the cube with a homotopy of framings that tilts the line halfway is a framed
embedding, and no morphism of the pair. -/
theorem tilting_not_isMarked : ∃ e : Emb1 (Sum.inl 1 : Piece 2) (Sum.inl 1),
    e.map = ContinuousMap.id _ ∧
      ¬ MarkedCubes.IsMarkedEmbedding (d := 1) ⟨1, fun _ => true⟩ ⟨1, fun _ => true⟩ e := by
  obtain ⟨e, he, hp⟩ := exists_tilt 1
  refine ⟨e, he, fun h => not_mapsTo_shear (s := 1 / 2 * (1 - 1 / 2) * 1) (by norm_num) ?_⟩
  have h₁ := h.2 _ (on_line_mem_submanifold 0 (by simp)) ⟨1 / 2, by norm_num⟩
  rwa [hp] at h₁

/-- Off the line the homotopy of framings is free: the identity with a homotopy that tilts the
direction of the line at the points off the line, and not on it, is a morphism of the pair. -/
theorem exists_tilting_off_line :
    ∃ (g : Quiver.Hom (V := MarkedCubes 1 2) ⟨1, fun _ => true⟩ ⟨1, fun _ => true⟩)
      (p : Fin 1 × Cube 2) (t : I), g.1.map = ContinuousMap.id _ ∧
      ¬ Set.MapsTo ((g.1.path (p, t) : GLn 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (axis 1 2)
        (axis 1 2) := by
  obtain ⟨e, he, hp⟩ := exists_tilt ⟨fun y => (y : Fin 2 → ℝ) 1,
    (continuous_apply 1).comp continuous_subtype_val⟩
  refine ⟨⟨e, fun p => by rw [he]; rfl, fun p hpl t v hv => ?_⟩,
    ((0 : Fin 1), point 0 (1 / 2) (by simp) (by norm_num)), ⟨1 / 2, by norm_num⟩, he, ?_⟩
  · rw [hp, mem_axis_pair_iff]
    have h₁ : (p.2 : Fin 2 → ℝ) 1 = 0 := (mem_axis_pair_iff _).1 hpl.2
    simpa [h₁] using (mem_axis_pair_iff v).1 hv
  · rw [hp]
    exact not_mapsTo_shear (by norm_num)

/-! ### The ∞-category -/

variable {d n : ℕ}

/-- A family of morphisms varies continuously exactly when its embeddings and its homotopies of
framings do. -/
theorem continuous_family_iff {T : Type} [TopologicalSpace T] {a b : MarkedCubes d n}
    (F : T → (a ⟶ b)) :
    Continuous F ↔ Continuous (fun s => (F s).1.map) ∧ Continuous fun s => (F s).1.path :=
  (IsInducing.subtypeVal.continuous_iff.trans IsInducing.subtypeVal.continuous_iff).trans
    continuous_prodMk

theorem proj_pt (a : MarkedCubes d n) :
    (markedDiskOp.proj d n).app _
        (OperadicNerve.pt (MarkedCubes.points d n) MarkedCubes.continuous_comp a) = NFin.pt 1 :=
  OperadicNerve.proj_pt _ _ a

theorem proj_edge {X Y : OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp}
    (F : X ⟶ Y) :
    (markedDiskOp.proj d n).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} X.1) (X₁ := FinPtd.of.{1} Y.1)
        (OperadicNerve.Fam.Hom.index F) :=
  (OperadicNerve.proj_ofNerve (MarkedCubes.points d n) MarkedCubes.continuous_comp (op ⦋1⦌)
    (ComposableArrows.mk₁ F)).trans (CoherentNerve.mk₁_comp F _)

/-- The family of `k` copies of a union of pieces. -/
abbrev copies (k : ℕ) (a : MarkedCubes d n) :
    OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp :=
  ⟨k, fun _ => a⟩

/-- Members that go to the same index are embedded disjointly: no morphism takes two disks to one
by the identity each. -/
theorem not_exists_both_id : ¬ ∃ F : copies 2 disk ⟶ copies 1 disk,
    ∀ i, F.1 i = Sum.inr ⟨0, 𝟙 disk⟩ := by
  rintro ⟨F, hF⟩
  exact Set.disjoint_left.1 (F.2.2 0 1 0 _ _ zero_ne_one (hF 0) (hF 1))
    ⟨((0 : Fin 1), point 0 0 (by simp) (by simp)), rfl⟩
    ⟨((0 : Fin 1), point 0 0 (by simp) (by simp)), rfl⟩

/-- Two rectilinear embeddings that miss the line on the same side are joined by such ones. -/
theorem exists_path_off_line (ρ τ : RectMap 2) (hρ : ρ.scale 1 ≤ |ρ.shift 1|)
    (hτ : τ.scale 1 ≤ |τ.shift 1|) (h : 0 < ρ.shift 1 * τ.shift 1) :
    ∃ γ : Path ρ τ, ∀ t, (γ t).scale 1 ≤ |(γ t).shift 1| := by
  have hle : ∀ (t : I) {a b a' b' : ℝ}, a ≤ a' → b ≤ b' →
      (1 - t : ℝ) * a + (t : ℝ) * b ≤ (1 - t : ℝ) * a' + (t : ℝ) * b' := fun t _ _ _ _ h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 t.2.2))
      (mul_le_mul_of_nonneg_left h' t.2.1)
  let γ : I → RectMap 2 := fun t =>
    ⟨((1 - t : ℝ) • ρ.scale + (t : ℝ) • τ.scale, (1 - t : ℝ) • ρ.shift + (t : ℝ) • τ.shift),
      fun i => ⟨convex_Ioi (0 : ℝ) (ρ.scale_pos i) (τ.scale_pos i) (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _), by
          have h₁ := hle t (ρ.2 i).2 (τ.2 i).2
          have h₂ := abs_add_le ((1 - t : ℝ) * ρ.shift i) ((t : ℝ) * τ.shift i)
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 t.2.2), abs_of_nonneg t.2.1] at h₂
          change |(1 - t : ℝ) * ρ.shift i + (t : ℝ) * τ.shift i| +
            ((1 - t : ℝ) * ρ.scale i + (t : ℝ) * τ.scale i) ≤ 1
          change (1 - t : ℝ) * (|ρ.shift i| + ρ.scale i) + (t : ℝ) * (|τ.shift i| + τ.scale i) ≤
            _ at h₁
          linarith⟩⟩
  refine ⟨⟨⟨γ, Continuous.subtype_mk (by fun_prop) _⟩, RectMap.ext ?_ ?_, RectMap.ext ?_ ?_⟩,
    fun t => ?_⟩
  · simp [γ, RectMap.scale]
  · simp [γ, RectMap.shift]
  · simp [γ, RectMap.scale]
  · simp [γ, RectMap.shift]
  · change (1 - t : ℝ) * ρ.scale 1 + (t : ℝ) * τ.scale 1 ≤
      |(1 - t : ℝ) * ρ.shift 1 + (t : ℝ) * τ.shift 1|
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_pos h₁] at hρ
      rw [abs_of_pos h₂] at hτ
      exact (hle t hρ hτ).trans (le_abs_self _)
    · rw [abs_of_neg h₁] at hρ
      rw [abs_of_neg h₂] at hτ
      exact (hle t hρ hτ).trans ((by ring : _ = _).trans_le (neg_le_abs _))

/-- The spaces of morphisms carry the topology of the spaces of embeddings: two rectilinear
embeddings of the disk in the pair `ℝ ⊂ ℝ^2` are homotopic if and only if they lie on the same side
of the line. -/
theorem homotopic_iff_same_side :
    ∀ (F G : Quiver.Hom (V := OperadicNerve.Fam (MarkedCubes.points 1 2) MarkedCubes.continuous_comp)
        ⟨1, fun _ => ⟨1, fun _ => false⟩⟩ ⟨1, fun _ => ⟨1, fun _ => true⟩⟩)
      (f g : Quiver.Hom (V := MarkedCubes 1 2) ⟨1, fun _ => false⟩ ⟨1, fun _ => true⟩)
      (ρ τ : RectMap 2), F.1 0 = Sum.inr ⟨0, f⟩ → G.1 0 = Sum.inr ⟨0, g⟩ →
      f.1 = Emb1.ofRect ρ → g.1 = Emb1.ofRect τ →
      ((∃ S : (markedDiskOp 1 2) _⦋2⦌,
          (markedDiskOp 1 2).δ 0 S = OperadicNerve.edge (𝟙 (OperadicNerve.Fam.singleObj
            (MarkedCubes.points 1 2) MarkedCubes.continuous_comp ⟨1, fun _ => true⟩)) ∧
          (markedDiskOp 1 2).δ 1 S = OperadicNerve.edge F ∧
          (markedDiskOp 1 2).δ 2 S = OperadicNerve.edge G) ↔ 0 < ρ.shift 1 * τ.shift 1) := by
  intro (F : copies 1 disk ⟶ copies 1 pair) (G : copies 1 disk ⟶ copies 1 pair)
  rintro ⟨f, hf⟩ ⟨g, hg⟩ ρ τ hF hG (rfl : f = _) (rfl : g = _)
  constructor
  · intro h
    obtain ⟨e, h₁, h₀⟩ := (CoherentNerve.exists_two_simplex_iff F G).1 h
    let c : Fin 1 × Cube 2 := (0, ⟨0, fun _ => by simp⟩)
    let s : (copies 1 disk ⟶ copies 1 pair) → ℝ := fun H =>
      Sum.elim (fun _ => 1) (fun p => ((p.2.1.map c).2 : Fin 2 → ℝ) 1) (H.1 0)
    have h₂ : Continuous fun f : disk ⟶ pair => f.1 := continuous_subtype_val
    have h₃ : Continuous fun f : disk ⟶ pair => ((f.1.map c).2 : Fin 2 → ℝ) 1 :=
      (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp (continuous_snd.comp
        ((continuous_eval_const c).comp (continuous_fst.comp (continuous_subtype_val.comp h₂)))))
    have hs : Continuous s :=
      (continuous_const.sumElim (continuous_sigma fun _ => h₃)).comp
        ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)
    have hs₀ : ∀ H, s H ≠ 0 := fun H => by
      change Sum.elim _ _ (H.1 0) ≠ _
      rcases H.1 0 with _ | ⟨j, f⟩
      · exact one_ne_zero
      · exact fun h => not_mem_submanifold_disk c ((f.2.1 c).1 ⟨rfl, (mem_axis_pair_iff _).2 h⟩)
    have hv : ∀ (H : copies 1 disk ⟶ copies 1 pair) (i : Fin 2),
        (SimplicialCategory.sHom _ _).δ i e = SimplicialCategory.homEquiv' _ _ H →
          s H ∈ Set.range fun t => s (OperadicNerve.Fam.simplexMap e t) := fun H i hi => by
      refine ⟨stdSimplex.map (SimplexCategory.δ i) default, congrArg s ?_⟩
      refine (congrArg (OperadicNerve.Fam.simplexMap · default) hi).trans ?_
      rw [OperadicNerve.Fam.homEquiv'_eq]
      rfl
    have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
    obtain ⟨x, hx⟩ := hv F 1 h₁
    obtain ⟨y, hy⟩ := hv G 0 h₀
    have hsF : s F = ρ.shift 1 := by
      change Sum.elim _ _ (F.1 0) = _
      rw [hF]
      exact (congrArg (· + ρ.shift 1) (mul_zero _)).trans (zero_add _)
    have hsG : s G = τ.shift 1 := by
      change Sum.elim _ _ (G.1 0) = _
      rw [hG]
      exact (congrArg (· + τ.shift 1) (mul_zero _)).trans (zero_add _)
    rw [← hsF, ← hsG, ← hx, ← hy]
    by_contra! hn
    have hc := hs.comp (OperadicNerve.Fam.simplexMap e).continuous
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ Set.range (s ∘ OperadicNerve.Fam.simplexMap e) := by
      rcases mul_nonpos_iff.1 hn with ⟨h, h'⟩ | ⟨h, h'⟩
      exacts [mem_range_of_exists_le_of_exists_ge hc ⟨y, h'⟩ ⟨x, h⟩,
        mem_range_of_exists_le_of_exists_ge hc ⟨x, h⟩ ⟨y, h'⟩]
    exact hs₀ _ ht
  · intro h
    obtain ⟨γ, hγ⟩ := exists_path_off_line ρ τ ((disk_isMarked_iff ρ).1 hf)
      ((disk_isMarked_iff τ).1 hg) h
    have hc : Continuous fun t : I =>
        (⟨Emb1.ofRect (γ t), (disk_isMarked_iff _).2 (hγ t)⟩ : disk ⟶ pair) :=
      (Emb1.continuous_ofRect.comp γ.continuous).subtype_mk _
    have hm := @continuous_sigmaMk (Fin 1) (fun _ => (disk ⟶ pair)) _ 0
    let H : Path F G := {
      toFun := fun t => ⟨fun _ => Sum.inr ⟨0, ⟨Emb1.ofRect (γ t), (disk_isMarked_iff _).2 (hγ t)⟩⟩,
        fun _ _ f _ => f.1.injective_map, fun i i' _ _ _ h => (h (Subsingleton.elim i i')).elim⟩
      continuous_toFun := (continuous_pi fun _ => continuous_inr.comp (hm.comp hc)).subtype_mk _
      source' := Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [hF, γ.source])
      target' := Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp only [hG, γ.target]) }
    exact ⟨OperadicNerve.homotopy H, OperadicNerve.δ_zero_homotopy H,
      OperadicNerve.δ_one_homotopy H, OperadicNerve.δ_two_homotopy H⟩

/-- For `d = 0` no two pairs embed in one: both marked points would go to the marked point. -/
theorem exists_discarded_of_zero (n : ℕ)
    (F : copies 2 (⟨1, fun _ => true⟩ : MarkedCubes 0 n) ⟶ copies 1 ⟨1, fun _ => true⟩) :
    ∃ i, OperadicNerve.Fam.Hom.index F i = none := by
  by_contra! h
  have key : ∀ i, ∃ f, F.1 i = Sum.inr ⟨0, f⟩ := fun i => by
    rcases hF : F.1 i with _ | ⟨j, f⟩
    · exact (h i (by simp [OperadicNerve.Fam.Hom.index, hF])).elim
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨f, rfl⟩
  obtain ⟨f, hf⟩ := key 0
  obtain ⟨g, hg⟩ := key 1
  let c : Fin 1 × Cube n := (0, ⟨0, fun _ => by simp⟩)
  have hc : ∀ u : Quiver.Hom (V := MarkedCubes 0 n) ⟨1, fun _ => true⟩ ⟨1, fun _ => true⟩,
      u.1.map c = c := fun u => by
    have h₁ := ((u.2.1 c).2 ⟨rfl, fun _ _ => rfl⟩).2
    exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => h₁ i (Nat.zero_le _)))
  exact Set.disjoint_left.1 (F.2.2 0 1 0 f g zero_ne_one hf hg) ⟨c, hc f⟩ ⟨c, hc g⟩

/-- The disks and pairs under disjoint union are a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal_proj (d n : ℕ) : IsSymmetricMonoidal (markedDiskOp.proj d n) :=
  isSymmetricMonoidal_markedDiskOp d n

theorem plainCubes_comp_proj (d n : ℕ) :
    plainCubes d n ≫ markedDiskOp.proj d n = cubeFamilies.proj n := by
  refine ((Category.assoc _ _ _).trans (congrArg ((cubesAsNerve n).hom ≫ ·)
    (operadicNerveMap_comp_proj (keepsDisjoint_plainFunctor d n)
      (continuous_plainFunctor_map d n)))).trans ?_
  exact CubeNerveSanity.cubesAsNerve_comp_proj _

theorem markedSlices_comp_proj (h : d ≤ n) :
    markedSlices h ≫ markedDiskOp.proj d n = cubeFamilies.proj d := by
  refine ((Category.assoc _ _ _).trans (congrArg ((cubesAsNerve d).hom ≫ ·)
    (operadicNerveMap_comp_proj (keepsDisjoint_sliceEmbedding h)
      (continuous_sliceEmbedding_map h)))).trans ?_
  exact CubeNerveSanity.cubesAsNerve_comp_proj _

/-- Cubes go to plain pieces, as many as before. -/
theorem plainCubes_vertex (v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) (i) :
    ((OperadicNerve.family ((plainCubes d n).app _ v)).2 i).marked = (fun _ => false) ∧
      ((OperadicNerve.family ((plainCubes d n).app _ v)).2 i).card =
        ((OperadicNerve.family ((cubesAsNerve n).hom.app _ v)).2 i).down :=
  ⟨rfl, rfl⟩

/-- `d`-cubes go to marked pieces, as many as before. -/
theorem markedSlices_vertex (h : d ≤ n) (v : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌) (i) :
    ((OperadicNerve.family ((markedSlices h).app _ v)).2 i).marked = (fun _ => true) ∧
      ((OperadicNerve.family ((markedSlices h).app _ v)).2 i).card =
        ((OperadicNerve.family ((cubesAsNerve d).hom.app _ v)).2 i).down :=
  ⟨rfl, rfl⟩

/-- The images of unions of cubes carry no submanifold at all, for all `d` and `n`. -/
theorem plainCubes_disjoint_submanifold (v : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌) (i) :
    ((OperadicNerve.family ((plainCubes d n).app _ v)).2 i).submanifold = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hp => Bool.false_ne_true hp.1

/-- The unions without a marked piece, those of the bottom stage of the filtration by marked
pieces, are exactly the images of unions of cubes. -/
theorem exists_plain_iff (a : MarkedCubes d n) :
    (∃ c : CubeObj n, (plainFunctor d n).obj c = a) ↔ a.submanifold = ∅ := by
  constructor
  · rintro ⟨c, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.2 fun _ hp => Bool.false_ne_true hp.1
  · intro h
    obtain ⟨m, f⟩ := a
    refine ⟨⟨m⟩, ?_⟩
    have hf : f = fun _ => false := funext fun i => by
      cases hi : f i
      · rfl
      · exact absurd (show ((i, (⟨0, fun _ => by simp⟩ : Cube n)) : Fin m × Cube n) ∈
          MarkedCubes.submanifold ⟨m, f⟩ from ⟨hi, fun _ _ => rfl⟩) (by rw [h]; exact id)
    subst hf
    rfl

/-- Between unions without marked pieces every framed embedding is a morphism, so that the bottom
stage is `Disk^fr_n`, and the rectilinear ones are exactly the images of the maps of cubes. -/
theorem exists_plain_map (a b : CubeObj n) (e : Emb1 (Sum.inl a.down : Piece n) (Sum.inl b.down)) :
    ∃ g : (plainFunctor d n).obj a ⟶ (plainFunctor d n).obj b, g.1 = e ∧
      ((∃ f : a ⟶ b, (plainFunctor d n).map f = g) ↔ e.IsRect) :=
  ⟨⟨e, fun _ => ⟨fun h => (Bool.false_ne_true h.1).elim, fun h => (Bool.false_ne_true h.1).elim⟩,
    fun _ h => (Bool.false_ne_true h.1).elim⟩, rfl,
    ⟨fun ⟨f, hf⟩ => (show f.1 = e from congrArg Subtype.val hf) ▸ f.2,
      fun he => ⟨⟨e, he⟩, Subtype.ext rfl⟩⟩⟩

/-- In the image of unions of `d`-cubes each piece is a pair `ℝ^d ⊂ ℝ^n`: its submanifold is the
slice, which contains the centre. -/
theorem markedSlices_submanifold (h : d ≤ n) (v : (cubeFamilies.{1} d : SSet.{1}) _⦋0⦌) (i) (p) :
    p ∈ ((OperadicNerve.family ((markedSlices h).app _ v)).2 i).submanifold ↔
      (p.2 : Fin n → ℝ) ∈ axis d n :=
  ⟨fun hp => hp.2, fun hp => ⟨rfl, hp⟩⟩

/-- The extension of a rectilinear embedding is rectilinear; that of an identity is the identity,
and that of a composite the composite. -/
theorem sliceEmbedding_laws (h : d ≤ n) {a b c : CubeObj d} (f : a ⟶ b) (g : b ⟶ c) :
    ((sliceEmbedding h).map f).1.IsRect ∧
      ((sliceEmbedding h).map (𝟙 a)).1 = Emb1.id _ ∧
      ((sliceEmbedding h).map (f ≫ g)).1 =
        ((sliceEmbedding h).map g).1.comp ((sliceEmbedding h).map f).1 :=
  ⟨SliceExtension.isRectPair_extend h f.2, congrArg Subtype.val ((sliceEmbedding h).map_id a),
    congrArg Subtype.val ((sliceEmbedding h).map_comp f g)⟩

/-- The map from `n`-cubes sends the edge of a morphism of families to the edge of a morphism
with the same embeddings. -/
theorem plainCubes_edge {X Y : CubeObj.Families n} (F : X ⟶ Y) :
    ∃ G : familyObj (U' := MarkedCubes.points d n) (hC' := MarkedCubes.continuous_comp)
        (plainFunctor d n) X ⟶ familyObj (plainFunctor d n) Y,
      (plainCubes d n).app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
        (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
      ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
        ∃ g : (plainFunctor d n).obj (X.2 i) ⟶ (plainFunctor d n).obj (Y.2 j),
          G.1 i = Sum.inr ⟨j, g⟩ ∧ g.1 = f.1 := by
  refine ⟨(familyFunctor (hC' := MarkedCubes.continuous_comp)
    (keepsDisjoint_plainFunctor d n)).map F, ?_,
    fun i j f hf => ⟨(plainFunctor d n).map f, ?_, rfl⟩⟩
  · refine (congrArg ((operadicNerveMap (keepsDisjoint_plainFunctor d n)
      (continuous_plainFunctor_map d n)).app _) (CubeNerveSanity.cubesAsNerve_edge F _)).trans ?_
    refine (mapOfEnriched_app_edge _ F).trans ?_
    rw [underlying_familyEnrichedFunctor_map]
    rfl
  · change componentMap (plainFunctor d n) (F.1 i) = _
    rw [hf]
    rfl

/-- The map from `d`-cubes sends the edge of a morphism of families to the edge of the product
extensions of its embeddings. -/
theorem markedSlices_edge (h : d ≤ n) {X Y : CubeObj.Families d} (F : X ⟶ Y) :
    ∃ G : familyObj (U' := MarkedCubes.points d n) (hC' := MarkedCubes.continuous_comp)
        (sliceEmbedding h) X ⟶ familyObj (sliceEmbedding h) Y,
      (markedSlices h).app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
        (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
      ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
        ∃ g : (sliceEmbedding h).obj (X.2 i) ⟶ (sliceEmbedding h).obj (Y.2 j),
          G.1 i = Sum.inr ⟨j, g⟩ ∧ g.1 = ((sliceEmbedding h).map f).1 := by
  refine ⟨(familyFunctor (hC' := MarkedCubes.continuous_comp)
    (keepsDisjoint_sliceEmbedding h)).map F, ?_, fun i j f hf =>
      ⟨(sliceEmbedding h).map f, ?_, rfl⟩⟩
  · refine (congrArg ((operadicNerveMap (keepsDisjoint_sliceEmbedding h)
      (continuous_sliceEmbedding_map h)).app _) (CubeNerveSanity.cubesAsNerve_edge F _)).trans ?_
    refine (mapOfEnriched_app_edge _ F).trans ?_
    rw [underlying_familyEnrichedFunctor_map]
    rfl
  · change componentMap (sliceEmbedding h) (F.1 i) = _
    rw [hf]
    rfl

/-- Plain cubes send every coCartesian edge to a coCartesian edge. -/
theorem plainCubes_isSymMonFunctor (d n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj n) (markedDiskOp.proj d n) (plainCubes d n) :=
  isSymMonFunctor_plainCubes d n

/-- Marked slices send every coCartesian edge to a coCartesian edge. -/
theorem markedSlices_isSymMonFunctor (h : d ≤ n) :
    IsSymMonFunctor (cubeFamilies.proj d) (markedDiskOp.proj d n) (markedSlices h) :=
  isSymMonFunctor_markedSlices h

/-- An algebra over disks and pairs restricts, naturally, to an algebra over `n`-cubes and to one
over `d`-cubes. -/
theorem exists_restrictions (h : d ≤ n) {V : SSet.{1}} (q : V ⟶ NFin.{1}) :
    (∃ R, IsRestrictionAlong (cubeFamilies.proj n) (markedDiskOp.proj d n) q (plainCubes d n) R) ∧
      ∃ R, IsRestrictionAlong (cubeFamilies.proj d) (markedDiskOp.proj d n) q (markedSlices h) R :=
  ⟨⟨_, SSet.Subcomplex.lift_ι _ (range_pre_le_funTensor (plainCubes_isSymMonFunctor d n) q)⟩,
    ⟨_, SSet.Subcomplex.lift_ι _ (range_pre_le_funTensor (markedSlices_isSymMonFunctor h) q)⟩⟩

/-- The product extension keeps the other coordinates and extends the map. -/
theorem sliceEmbedding_map (h : d ≤ n) {a b : CubeObj d} (f : a ⟶ b) (c : Fin a.down)
    (y : Cube n) :
    (((sliceEmbedding h).map f).1.map (c, y)).1 =
        (f.1.map (c, ⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩)).1 ∧
      (∀ i : Fin n, d ≤ (i : ℕ) → (((sliceEmbedding h).map f).1.map (c, y)).2.1 i = y.1 i) ∧
      ∀ j : Fin d, (((sliceEmbedding h).map f).1.map (c, y)).2.1 (Fin.castLE h j) =
        (f.1.map (c, ⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩)).2.1 j := by
  refine ⟨rfl, fun i hi => ?_, fun j => ?_⟩
  on_goal 1 => change ((SliceExtension.extendEmb h f).map (c, y)).2.1 i = y.1 i
  on_goal 2 => change ((SliceExtension.extendEmb h f).map (c, y)).2.1 (Fin.castLE h j) = _
  all_goals rw [SliceExtension.extendEmb_map_apply]
  all_goals simp only [SliceExtension.cubeJoin, Pi.add_apply, SliceExtension.pad_apply,
      SliceExtension.rest_apply]
  · simp [not_lt.2 hi]
  · simp [j.is_lt]
    rfl

/-- The path of the product extension fixes the vectors normal to the slice. -/
theorem sliceEmbedding_path (h : d ≤ n) {a b : CubeObj d} (f : a ⟶ b) (c : Fin a.down)
    (y : Cube n) (t : I) (v : Fin n → ℝ) (hv : ∀ j : Fin d, v (Fin.castLE h j) = 0) :
    ((((sliceEmbedding h).map f).1.path ((c, y), t) : GLn n) :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = v := by
  have h₁ : SliceExtension.restrict h v = 0 := funext hv
  change SliceExtension.extendCLM h _ v = v
  rw [SliceExtension.extendCLM_apply, h₁, map_zero, map_zero, zero_add]
  conv_rhs => rw [← SliceExtension.pad_restrict_add_rest h v, h₁, map_zero, zero_add]

/-- One interval. -/
abbrev interval : CubeObj 1 :=
  ULift.up 1

/-- Halving the interval scales the line of the extension to the plane gradually. -/
theorem sliceEmbedding_half_path (p : Fin 1 × Cube 2) (t : I) (v : Fin 2 → ℝ) :
    ((((sliceEmbedding (n := 2) one_le_two).map
      (⟨Emb1.ofRect RectMap.half, Emb1.isRect_ofRect _⟩ : interval ⟶ interval)).1.path (p, t) :
        GLn 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) v = ![(1 / 2 : ℝ) ^ (t : ℝ) * v 0, v 1] := by
  change SliceExtension.extendCLM one_le_two _ v = _
  rw [SliceExtension.extendCLM_apply, Emb1.ofRect_path_apply, RectMap.twist_val]
  funext i
  fin_cases i <;>
    simp [RectMap.diagCLM_apply, RectMap.half, RectMap.scale_homothety, SliceExtension.pad_apply,
      SliceExtension.rest_apply, SliceExtension.restrict_apply]

/-- On the slice the extension gives the embedding back: the point `(z, 0)` goes to `(f z, 0)`. -/
theorem sliceEmbedding_on_slice (h : d ≤ n) {a b : CubeObj d} (f : a ⟶ b) (c : Fin a.down)
    (z : Cube d) (y : Cube n) (hz : ∀ j : Fin d, y.1 (Fin.castLE h j) = z.1 j)
    (hy : (y : Fin n → ℝ) ∈ axis d n) :
    (((sliceEmbedding h).map f).1.map (c, y)).1 = (f.1.map (c, z)).1 ∧
      (((sliceEmbedding h).map f).1.map (c, y)).2.1 ∈ axis d n ∧
      ∀ j : Fin d, (((sliceEmbedding h).map f).1.map (c, y)).2.1 (Fin.castLE h j) =
        (f.1.map (c, z)).2.1 j := by
  have e : (⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩ : Cube d) = z :=
    Subtype.ext (funext hz)
  obtain ⟨h₁, h₂, h₃⟩ := sliceEmbedding_map h f c y
  exact ⟨h₁.trans (by rw [e]), fun i hi => (h₂ i hi).trans (hy i hi),
    fun j => (h₃ j).trans (by rw [e])⟩

/-- Sending an interval to its upper half sends the square to its right half. -/
theorem sliceEmbedding_upper_value : ∀ y : Cube 2,
    (((sliceEmbedding (n := 2) one_le_two).map
      (⟨Emb1.ofRect RectMap.upper, Emb1.isRect_ofRect _⟩ :
        Quiver.Hom (V := CubeObj 1) (ULift.up 1) (ULift.up 1))).1.map ((0 : Fin 1), y)).2.1 =
      ![(y.1 0 + 1) / 2, y.1 1] := fun y => by
  obtain ⟨-, h₂, h₃⟩ := sliceEmbedding_map (n := 2) one_le_two
    (⟨Emb1.ofRect RectMap.upper, Emb1.isRect_ofRect _⟩ : interval ⟶ interval) (0 : Fin 1) y
  funext i
  fin_cases i
  · refine (h₃ 0).trans ?_
    rw [Emb1.ofRect_map_apply]
    simp [RectMap.upper, RectMap.homothety, RectMap.apply, RectMap.affine, RectMap.scale,
      RectMap.shift]
    ring
  · exact h₂ 1 le_rfl

/-- The coordinates keep their order: in `ℝ^2 ⊂ ℝ^3` each of the first two moves by its own
factor and translation, and the third not at all. -/
theorem sliceEmbedding_coordinates : ∀ (h : 2 ≤ 3) (ρ : RectMap 2) (y : Cube 3),
    (((sliceEmbedding h).map (⟨Emb1.ofRect ρ, Emb1.isRect_ofRect _⟩ :
      Quiver.Hom (V := CubeObj 2) (ULift.up 1) (ULift.up 1))).1.map ((0 : Fin 1), y)).2.1 =
      ![ρ.scale 0 * y.1 0 + ρ.shift 0, ρ.scale 1 * y.1 1 + ρ.shift 1, y.1 2] := fun h ρ y => by
  obtain ⟨-, h₂, h₃⟩ := sliceEmbedding_map h (⟨Emb1.ofRect ρ, Emb1.isRect_ofRect _⟩ :
    Quiver.Hom (V := CubeObj 2) (ULift.up 1) (ULift.up 1)) (0 : Fin 1) y
  funext i
  fin_cases i
  · exact (h₃ 0).trans (by rw [Emb1.ofRect_map_apply]; rfl)
  · exact (h₃ 1).trans (by rw [Emb1.ofRect_map_apply]; rfl)
  · exact h₂ 2 le_rfl

/-- The image of the extension is the image of the embedding times the cube of the other
coordinates. -/
theorem sliceEmbedding_range (h : d ≤ n) {a b : CubeObj d} (f : a ⟶ b) (q : Fin b.down × Cube n) :
    q ∈ Set.range ((sliceEmbedding h).map f).1.map ↔
      (q.1, (⟨fun j => q.2.1 (Fin.castLE h j), fun _ => q.2.2 _⟩ : Cube d)) ∈
        Set.range f.1.map := by
  constructor
  · rintro ⟨⟨c, y⟩, rfl⟩
    refine ⟨(c, ⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩), ?_⟩
    obtain ⟨h₁, -, h₃⟩ := sliceEmbedding_map h f c y
    exact Prod.ext h₁.symm (Subtype.ext (funext fun j => (h₃ j).symm))
  · rintro ⟨⟨c, z⟩, hz⟩
    obtain ⟨y, hy₁, hy₂⟩ : ∃ y : Cube n, (∀ j : Fin d, y.1 (Fin.castLE h j) = z.1 j) ∧
        ∀ i : Fin n, d ≤ (i : ℕ) → y.1 i = q.2.1 i := by
      refine ⟨⟨fun i => if hi : (i : ℕ) < d then z.1 ⟨i, hi⟩ else q.2.1 i, fun i => ?_⟩,
        fun j => dif_pos j.is_lt, fun i hi => dif_neg (not_lt.2 hi)⟩
      dsimp only
      split
      exacts [z.2 _, q.2.2 i]
    have e : (⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩ : Cube d) = z :=
      Subtype.ext (funext hy₁)
    obtain ⟨h₁, h₂, h₃⟩ := sliceEmbedding_map h f c y
    rw [e, hz] at h₁ h₃
    refine ⟨(c, y), Prod.ext h₁ (Subtype.ext (funext fun i => ?_))⟩
    by_cases hi : (i : ℕ) < d
    · exact h₃ ⟨i, hi⟩
    · exact (h₂ i (not_lt.1 hi)).trans (hy₂ i (not_lt.1 hi))

/-- Different embeddings have different extensions. -/
theorem sliceEmbedding_map_injective (h : d ≤ n) {a b : CubeObj d} {f g : a ⟶ b}
    (hfg : ((sliceEmbedding h).map f).1.map = ((sliceEmbedding h).map g).1.map) :
    f.1.map = g.1.map := by
  refine ContinuousMap.ext fun ⟨c, z⟩ => ?_
  let y : Cube n := ⟨fun i => if hi : (i : ℕ) < d then z.1 ⟨i, hi⟩ else 0, fun i => by
    dsimp only
    split
    exacts [z.2 _, by simp]⟩
  have e : (⟨fun j => y.1 (Fin.castLE h j), fun _ => y.2 _⟩ : Cube d) = z :=
    Subtype.ext (funext fun j => dif_pos j.is_lt)
  obtain ⟨h₁, -, h₃⟩ := sliceEmbedding_map h f c y
  obtain ⟨k₁, -, k₃⟩ := sliceEmbedding_map h g c y
  rw [e] at h₁ h₃ k₁ k₃
  exact Prod.ext (h₁.symm.trans ((by rw [hfg] : _ = _).trans k₁))
    (Subtype.ext (funext fun j => (h₃ j).symm.trans ((by rw [hfg] : _ = _).trans (k₃ j))))

/-- For `d = n` the slice is the whole cube and the extension is the embedding itself, with its
path. -/
theorem sliceEmbedding_self {a b : CubeObj n} (f : a ⟶ b) :
    ((sliceEmbedding (le_refl n)).map f).1 = f.1 := by
  refine Emb1.ext (ContinuousMap.ext fun ⟨c, y⟩ => ?_)
    (ContinuousMap.ext fun ⟨⟨c, y⟩, t⟩ => Units.ext (ContinuousLinearMap.ext fun v => ?_))
  · obtain ⟨h₁, -, h₃⟩ := sliceEmbedding_map (le_refl n) f c y
    exact Prod.ext h₁ (Subtype.ext (funext fun i => h₃ i))
  · change SliceExtension.extendCLM (le_refl n)
      ((f.1.path ((c, y), t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = _
    funext i
    simp [SliceExtension.extendCLM_apply, SliceExtension.pad_apply, SliceExtension.rest_apply,
      i.is_lt]
    rfl

/-- The family of one pair `ℝ^d ⊂ ℝ^n`. -/
abbrev pairFamily (d n : ℕ) :
    OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp :=
  ⟨1, fun _ => ⟨1, fun _ => true⟩⟩

/-- A rectilinear embedding `ρ` of the `d`-cube goes to the rectilinear embedding of the pair
`ℝ^d ⊂ ℝ^n` that moves the first `d` coordinates as `ρ` does and keeps the others, with its own
path of diagonal matrices. -/
theorem markedSlices_ofRect : ∀ {d n : ℕ} (h : d ≤ n) (ρ : RectMap d) (τ : RectMap n),
    (∀ j : Fin d, τ.scale (Fin.castLE h j) = ρ.scale j ∧ τ.shift (Fin.castLE h j) = ρ.shift j) →
    (∀ i : Fin n, d ≤ (i : ℕ) → τ.scale i = 1 ∧ τ.shift i = 0) →
    ∃ (F : pairFamily d n ⟶ pairFamily d n)
      (g : Quiver.Hom (V := MarkedCubes d n) ⟨1, fun _ => true⟩ ⟨1, fun _ => true⟩),
      (markedSlices h).app _ ((cubesAsNerve d).inv.app _
          (OperadicNerve.edge (FurtherTheory.singleCubeHom ρ))) = OperadicNerve.edge F ∧
        F.1 0 = Sum.inr ⟨0, g⟩ ∧ g.1 = Emb1.ofRect τ := by
  intro d n h ρ τ hτ hτ'
  refine ⟨(familyFunctor (hC' := MarkedCubes.continuous_comp)
    (keepsDisjoint_sliceEmbedding h)).map (FurtherTheory.singleCubeHom ρ),
    (sliceEmbedding h).map ⟨Emb1.ofRect ρ, Emb1.isRect_ofRect ρ⟩, ?_, rfl, ?_⟩
  · refine (congrArg ((operadicNerveMap (keepsDisjoint_sliceEmbedding h)
      (continuous_sliceEmbedding_map h)).app _)
        (ConcreteCategory.congr_hom ((cubesAsNerve d).inv_hom_id_app (op ⦋1⦌)) _)).trans ?_
    refine (mapOfEnriched_app_edge _ _).trans ?_
    rw [underlying_familyEnrichedFunctor_map]
    rfl
  · refine Emb1.eq_of_isRect_of_map_eq (SliceExtension.isRectPair_extend h (Emb1.isRect_ofRect ρ))
      (Emb1.isRect_ofRect τ) (ContinuousMap.ext fun ⟨c, y⟩ => Prod.ext rfl (Subtype.ext ?_))
    obtain ⟨-, h₂, h₃⟩ := sliceEmbedding_map h (⟨Emb1.ofRect ρ, Emb1.isRect_ofRect ρ⟩ :
      Quiver.Hom (V := CubeObj d) (ULift.up 1) (ULift.up 1)) c y
    funext i
    change _ = τ.scale i * y.1 i + τ.shift i
    by_cases hi : (i : ℕ) < d
    · exact (h₃ ⟨i, hi⟩).trans (congrArg₂ (fun a b : ℝ => a * y.1 i + b)
        (hτ ⟨i, hi⟩).1 (hτ ⟨i, hi⟩).2).symm
    · rw [(hτ' i (not_lt.1 hi)).1, (hτ' i (not_lt.1 hi)).2, one_mul, add_zero]
      exact h₂ i (not_lt.1 hi)

/-! ### The structure map -/

/-- The family of a disk and a pair. -/
abbrev diskAndPair :
    OperadicNerve.Fam (MarkedCubes.points 1 2) MarkedCubes.continuous_comp :=
  OperadicNerve.Fam.ofFn _ _ ![disk, pair]

/-- The family of one pair. -/
abbrev onePair : OperadicNerve.Fam (MarkedCubes.points 1 2) MarkedCubes.continuous_comp :=
  OperadicNerve.Fam.ofFn _ _ fun _ : Fin 1 => pair

/-- Forget the disk and keep the pair. -/
abbrev keepPair : diskAndPair ⟶ onePair :=
  ⟨Fin.cons (Sum.inl PUnit.unit) (Fin.cons (Sum.inr ⟨0, 𝟙 pair⟩) fun i => i.elim0), by
    refine ⟨fun i j f hf => f.1.injective_map, fun i i' j f f' hii' hf hf' => ?_⟩
    fin_cases i <;> fin_cases i'
    exacts [(hii' rfl).elim, (Sum.inl_ne_inr hf).elim, (Sum.inl_ne_inr hf').elim,
      (hii' rfl).elim]⟩

/-- The structure map records that the first member is discarded and that the second goes to
the only member of the target. -/
theorem proj_keepPair :
    (markedDiskOp.proj 1 2).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ keepPair)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} 2) (X₁ := FinPtd.of.{1} 1) ![none, some 0] := by
  refine (proj_edge keepPair).trans (congrArg ComposableArrows.mk₁ (funext fun i => ?_))
  fin_cases i <;> rfl

/-- On the families with at most one pair in all the structure map is an inner fibration, and
every map of pointed sets has a coCartesian lift at such a family. -/
theorem atMostOne_fibration (d n : ℕ) :
    SSet.InnerFibration ((FurtherTheory.DiskPairs.atMostOne d n).ι ≫ markedDiskOp.proj d n) ∧
      IsCoCartesianFibration
        ((FurtherTheory.DiskPairs.atMostOne d n).ι ≫ markedDiskOp.proj d n) :=
  ⟨FurtherTheory.DiskPairs.innerFibration_atMostOne d n,
    FurtherTheory.DiskPairs.innerFibration_atMostOne d n, fun x f hf =>
      FurtherTheory.DiskPairs.exists_isCoCartesianEdge_atMostOne x f hf⟩

end ChainFactorization.MarkedCubesSanity

end
