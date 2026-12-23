/-
Unions of half open cubes as unions of tubes and collars.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DefectPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.HalfCubes
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.TubeMaps

/-!
# Half open cubes as tubes, open cubes as collars

A half open cube stands for the tube around the subspace with the subspace marked and an open
cube for the collar, that is the tube without the subspace.  A rectilinear embedding keeping the
ends is an embedding of these, so unions of half open cubes map to formal unions of pieces with a
marked subset, continuously and keeping disjointness.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.tubePiece h`: the tube with the subspace marked.
* `FieldTheoryResults.DefectTriple.collarUnions h`: the functor, with `keepsDisjoint_collarUnions` and
  `continuous_collarUnions_map`.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat
open ChainFactorization.SliceExtension ChainFactorization.Collar
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (h : d < n)

/-- The tube with the subspace marked. -/
abbrev tubePiece : DefectPiece d n :=
  ⟨Sum.inr (tube h.le), {p | rest d n (coord p) = 0}, true, false, ⟨⟨(0, 0),
    mem_support_openPart.2 ⟨rfl, fun _ => by simp, by simp [radiusSq, normalInner]⟩⟩⟩⟩

/-- The piece of a cube, half open or not. -/
abbrev atomOf : Bool → DefectPiece d n
  | true => tubePiece h
  | false => DefectPiece.collarPiece h

/-- A rectilinear map that takes the end, where there is one, to the end. -/
abbrev AtomMap (d : ℕ) (m m' : Bool) : Type :=
  {ρ : RectMap (d + 1) // m = true → m' = true ∧ ρ.scale 0 + ρ.shift 0 = 1}

/-- A map of the tube keeps the subspace. -/
theorem isAdmissible_tubeScale (ρ : RectMap (d + 1)) :
    DefectPiece.IsAdmissible (tubePiece h) (tubePiece h) (tubeScale h.le ρ) := by
  refine ⟨fun p => ?_, fun p _ t v hv i hi => ?_, fun hf => absurd hf Bool.false_ne_true⟩
  · change rest d n ((extendHalf ρ).affine (coord p)) = 0 ↔ rest d n (coord p) = 0
    rw [rest_extendHalf_affine, smul_eq_zero]
    exact or_iff_right (ρ.scale_pos 0).ne'
  · change (((extendHalf ρ : RectMap n).twist (t : ℝ) : GLn n) :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v i = 0
    simp [hv i hi]

/-- A map of the collar is admissible. -/
theorem isAdmissible_collarScale (ρ : RectMap (d + 1)) :
    DefectPiece.IsAdmissible (DefectPiece.collarPiece h) (DefectPiece.collarPiece h)
      (collarScale h.le ρ) :=
  ⟨fun _ => Iff.rfl, fun _ hp => hp.elim, fun _ => ⟨rfl, rfl⟩⟩

/-- A map of the collar into the tube misses the subspace. -/
theorem isAdmissible_collarToTube (ρ : RectMap (d + 1)) :
    DefectPiece.IsAdmissible (DefectPiece.collarPiece h) (tubePiece h)
      ((collarToTube h.le).comp (collarScale h.le ρ)) :=
  ⟨fun p => iff_of_false (rest_collarToTube_ne_zero h.le ((collarScale h.le ρ).map p)) id,
    fun _ hp => hp.elim, fun hf => absurd hf Bool.false_ne_true⟩

/-- The embedding of pieces of a rectilinear map. -/
def atomHom : ∀ m m', AtomMap d m m' → (atomOf h m ⟶ atomOf h m')
  | false, false, ρ => ⟨collarScale h.le ρ.1, isAdmissible_collarScale h ρ.1⟩
  | false, true, ρ =>
    ⟨(collarToTube h.le).comp (collarScale h.le ρ.1), isAdmissible_collarToTube h ρ.1⟩
  | true, true, ρ => ⟨tubeScale h.le ρ.1, isAdmissible_tubeScale h ρ.1⟩
  | true, false, ρ => absurd (ρ.2 rfl).1 Bool.false_ne_true

/-- The composite of two maps keeping the end keeps it. -/
def AtomMap.comp {m m' m'' : Bool} (ρ : AtomMap d m m') (ρ' : AtomMap d m' m'') :
    AtomMap d m m'' :=
  ⟨ρ'.1.comp ρ.1, fun hm => by
    obtain ⟨h₁, h₂⟩ := ρ.2 hm
    obtain ⟨h₃, h₄⟩ := ρ'.2 h₁
    refine ⟨h₃, ?_⟩
    rw [RectMap.scale_comp, RectMap.shift_comp]
    linear_combination ρ'.1.scale 0 * h₂ + h₄⟩

/-- Maps of the collar compose. -/
theorem collarScale_comp (ρ ρ' : RectMap (d + 1)) :
    collarScale h.le (ρ.comp ρ') = (collarScale h.le ρ).comp (collarScale h.le ρ') := by
  rw [collarScale, Emb1.ofRect_comp, emb_comp]
  rfl

/-- The embeddings of pieces compose. -/
theorem atomHom_comp {m m' m'' : Bool} (ρ : AtomMap d m m') (ρ' : AtomMap d m' m'') :
    atomHom h m m'' (ρ.comp ρ') = atomHom h m m' ρ ≫ atomHom h m' m'' ρ' := by
  cases m <;> cases m' <;> cases m''
  · exact Subtype.ext (collarScale_comp h ρ'.1 ρ.1)
  · refine Subtype.ext (Eq.trans ?_ (Emb1.comp_assoc _ _ _).symm)
    exact congrArg (Emb1.comp (collarToTube h.le)) (collarScale_comp h ρ'.1 ρ.1)
  · exact absurd (ρ'.2 rfl).1 Bool.false_ne_true
  · refine Subtype.ext ?_
    change (collarToTube h.le).comp (collarScale h.le (ρ'.1.comp ρ.1)) =
      (tubeScale h.le ρ'.1).comp ((collarToTube h.le).comp (collarScale h.le ρ.1))
    rw [collarScale_comp h, ← Emb1.comp_assoc, ← Emb1.comp_assoc,
      tubeScale_comp_collarToTube h.le (ρ'.2 rfl).2]
  · exact absurd (ρ.2 rfl).1 Bool.false_ne_true
  · exact absurd (ρ.2 rfl).1 Bool.false_ne_true
  · exact absurd (ρ'.2 rfl).1 Bool.false_ne_true
  · exact Subtype.ext (tubeScale_comp h.le ρ'.1 ρ.1)

/-- The embedding of pieces of the identity. -/
theorem atomHom_one (m : Bool) (ρ : AtomMap d m m) (hρ : ρ.1 = RectMap.one) :
    atomHom h m m ρ = 𝟙 _ := by
  cases m
  · refine Subtype.ext ?_
    change collarEmbedding h.le (Emb1.ofRect ρ.1) = Emb1.id _
    rw [hρ, Emb1.ofRect_one, emb_id]
  · refine Subtype.ext ?_
    change tubeScale h.le ρ.1 = Emb1.id _
    rw [hρ, tubeScale_one]

/-- The embeddings of pieces depend continuously on the coefficients. -/
theorem continuous_atomHom : ∀ m m' : Bool, Continuous (atomHom h (d := d) m m')
  | false, false => (((continuous_emb h.le).comp Emb1.continuous_ofRect).comp
      continuous_subtype_val).subtype_mk _
  | false, true => ((Emb1.continuous_comp _ _ _).comp (continuous_const.prodMk
      (((continuous_emb h.le).comp Emb1.continuous_ofRect).comp
        continuous_subtype_val))).subtype_mk _
  | true, true => ((continuous_tubeScale h.le).comp continuous_subtype_val).subtype_mk _
  | true, false =>
    have : IsEmpty (AtomMap d true false) := ⟨fun ρ => Bool.false_ne_true (ρ.2 rfl).1⟩
    continuous_of_discreteTopology

/-! ### The cube under a point -/

/-- The point of the half open cube that a point of a piece stands for. -/
def atomCoord : ∀ m : Bool, (atomOf h m).piece.pts → (Fin (d + 1) → ℝ)
  | true => fun p =>
      Fin.cons (1 - 2 * Real.sqrt (radiusSq d (coord p))) (SliceExtension.restrict h.le (coord p))
  | false => fun p => coords h.le (Collar.val h.le 1 p)

/-- The point lies in the half open cube. -/
theorem atomCoord_mem : ∀ (m : Bool) (p : (atomOf h m).piece.pts),
    -1 < atomCoord h m p 0 ∧ atomCoord h m p 0 ≤ 1 ∧ (m = false → atomCoord h m p 0 < 1) ∧
      ∀ j : Fin d, |atomCoord h m p j.succ| < 1
  | true, p => by
    have h₁ := Real.sqrt_lt_sqrt (by
      rw [radiusSq, normalInner]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (coord_mem p).2
    rw [Real.sqrt_one] at h₁
    refine ⟨?_, ?_, fun hm => Bool.noConfusion hm, fun j => ?_⟩ <;> simp only [atomCoord,
      Fin.cons_zero, Fin.cons_succ]
    · linarith
    · linarith [Real.sqrt_nonneg (radiusSq d (coord p))]
    · exact (coord_mem p).1 j
  | false, p => by
    have hw := coords_mem_cube h.le p
    exact ⟨(abs_lt.1 (hw 0)).1, (abs_lt.1 (hw 0)).2.le, fun _ => (abs_lt.1 (hw 0)).2,
      fun j => hw j.succ⟩

/-- The point under the collar in the tube. -/
theorem atomCoord_collarToTube (p : (collarPart h.le).support) :
    atomCoord h true ((collarToTube h.le).map p) = atomCoord h false p := by
  have hx : rest d n (coord p) ≠ 0 := (coord_mem p).1
  have hw := (abs_lt.1 (coords_mem_cube h.le p 0)).2
  change Fin.cons (1 - 2 * Real.sqrt (radiusSq d (toTube h.le (coord p))))
    (SliceExtension.restrict h.le (toTube h.le (coord p))) = coords h.le (coord p)
  funext j
  induction j using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, ← exp_two_logRadius (x := toTube h.le (coord p)) (rest_place_ne_zero _ hx),
      two_mul (logRadius d _), Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le,
      logRadius_toTube h.le hx, Real.exp_log (half_pos (sub_pos.2 hw))]
    ring
  | succ j =>
    have e := congrFun (coords_place h.le (endCoord (coords h.le (coord p))) hx) j.succ
    simp only [coords, Fin.cons_succ, endCoord, Fin.tail] at e ⊢
    exact e

/-- The point under a map of the collar. -/
theorem atomCoord_collarScale (ρ : RectMap (d + 1)) (p : (collarPart h.le).support) :
    atomCoord h false ((collarScale h.le ρ).map p) = ρ.affine (atomCoord h false p) := by
  change coords h.le (Collar.val h.le 1 (Collar.map (Emb1.ofRect ρ).map p)) = _
  refine (congrArg (coords h.le) (val_mk _ p)).trans
    ((coords_place h.le _ (rest_val_ne_zero p)).trans ?_)
  refine (congrArg (· + _) (shift_zero _)).trans ((zero_add _).trans ?_)
  exact congrArg ρ.affine (cubePoint_collarPart h.le p)

/-- **The embedding of pieces moves the point of the half open cube by the rectilinear map.** -/
theorem atomCoord_atomHom : ∀ (m m' : Bool) (ρ : AtomMap d m m') (p : (atomOf h m).piece.pts),
    atomCoord h m' ((atomHom h m m' ρ).1.map p) = ρ.1.affine (atomCoord h m p)
  | false, false, ρ, p => atomCoord_collarScale h ρ.1 p
  | false, true, ρ, p => (atomCoord_collarToTube h _).trans (atomCoord_collarScale h ρ.1 p)
  | true, false, ρ, _ => absurd (ρ.2 rfl).1 Bool.false_ne_true
  | true, true, ρ, p => by
    have hρ := (ρ.2 rfl).2
    change Fin.cons (α := fun _ => ℝ)
      (1 - 2 * Real.sqrt (radiusSq d ((extendHalf ρ.1).affine (coord p))))
      (SliceExtension.restrict h.le ((extendHalf ρ.1).affine (coord p))) = _
    funext j
    induction j using Fin.cases with
    | zero =>
      have h₁ : radiusSq d ((extendHalf ρ.1).affine (coord p)) =
          ρ.1.scale 0 ^ 2 * radiusSq d (coord p) := by
        simp only [radiusSq, normalInner, rest_extendHalf_affine, Finset.mul_sum, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [Fin.cons_zero, h₁, RectMap.affine, atomCoord,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ρ.1.scale_pos 0).le]
      linear_combination -hρ
    | succ j => simp [restrict_extendHalf_affine, RectMap.affine, atomCoord]

/-- Two points of half open cubes with one image under maps keeping the ends give two points of
open cubes with one image. -/
theorem exists_cube_affine_eq {m₁ m₂ m' : Bool} (ρ₁ : AtomMap d m₁ m') (ρ₂ : AtomMap d m₂ m')
    (p₁ : (atomOf h m₁).piece.pts) (p₂ : (atomOf h m₂).piece.pts)
    (e : ρ₁.1.affine (atomCoord h m₁ p₁) = ρ₂.1.affine (atomCoord h m₂ p₂)) :
    ∃ u₁ u₂ : Cube (d + 1), ρ₁.1.apply u₁ = ρ₂.1.apply u₂ := by
  obtain ⟨a₁, b₁, c₁, t₁⟩ := atomCoord_mem h m₁ p₁
  obtain ⟨a₂, b₂, c₂, t₂⟩ := atomCoord_mem h m₂ p₂
  generalize atomCoord h m₁ p₁ = w₁ at e a₁ b₁ c₁ t₁
  generalize atomCoord h m₂ p₂ = w₂ at e a₂ b₂ c₂ t₂
  have e₀ : ρ₁.1.scale 0 * w₁ 0 + ρ₁.1.shift 0 = ρ₂.1.scale 0 * w₂ 0 + ρ₂.1.shift 0 := congrFun e 0
  have s₁ := ρ₁.1.scale_pos 0
  have s₂ := ρ₂.1.scale_pos 0
  have l₁ := (le_abs_self (ρ₁.1.shift 0)).trans (le_sub_iff_add_le.2 (ρ₁.1.2 0).2)
  have l₂ := (le_abs_self (ρ₂.1.shift 0)).trans (le_sub_iff_add_le.2 (ρ₂.1.2 0).2)
  change ρ₁.1.shift 0 ≤ 1 - ρ₁.1.scale 0 at l₁
  change ρ₂.1.shift 0 ≤ 1 - ρ₂.1.scale 0 at l₂
  by_cases hw : w₁ 0 < 1 ∧ w₂ 0 < 1
  · exact ⟨⟨w₁, Fin.forall_fin_succ.2 ⟨abs_lt.2 ⟨a₁, hw.1⟩, t₁⟩⟩,
      ⟨w₂, Fin.forall_fin_succ.2 ⟨abs_lt.2 ⟨a₂, hw.2⟩, t₂⟩⟩, Subtype.ext e⟩
  have hb : w₁ 0 = 1 ∧ w₂ 0 = 1 := by
    rcases b₁.lt_or_eq with h₁ | h₁ <;> rcases b₂.lt_or_eq with h₂ | h₂
    · exact absurd ⟨h₁, h₂⟩ hw
    · have hm : m₂ = true := by
        cases m₂
        · exact absurd (c₂ rfl) h₂.not_lt
        · rfl
      exfalso
      rw [h₂, mul_one, (ρ₂.2 hm).2] at e₀
      nlinarith
    · have hm : m₁ = true := by
        cases m₁
        · exact absurd (c₁ rfl) h₁.not_lt
        · rfl
      exfalso
      rw [h₁, mul_one, (ρ₁.2 hm).2] at e₀
      nlinarith
    · exact ⟨h₁, h₂⟩
  let ε := min (ρ₁.1.scale 0) (ρ₂.1.scale 0)
  have hε : 0 < ε := lt_min s₁ s₂
  let move : ∀ (ρ : RectMap (d + 1)) (w : Fin (d + 1) → ℝ), ε ≤ ρ.scale 0 →
      (∀ j : Fin d, |w j.succ| < 1) → Cube (d + 1) := fun ρ w hρ t =>
    ⟨Fin.cons (1 - ε / ρ.scale 0) (Fin.tail w), Fin.forall_fin_succ.2 ⟨by
      have h₀ : 0 < ε / ρ.scale 0 := div_pos hε (ρ.scale_pos 0)
      have h₁ : ε / ρ.scale 0 ≤ 1 := (div_le_one (ρ.scale_pos 0)).2 hρ
      rw [Fin.cons_zero, abs_lt]
      constructor <;> linarith, fun j => by simpa [Fin.tail] using t j⟩⟩
  refine ⟨move ρ₁.1 w₁ (min_le_left _ _) t₁, move ρ₂.1 w₂ (min_le_right _ _) t₂,
    Subtype.ext (funext fun j => ?_)⟩
  induction j using Fin.cases with
  | zero =>
    change ρ₁.1.scale 0 * Fin.cons (α := fun _ => ℝ) (1 - ε / ρ₁.1.scale 0) (Fin.tail w₁) 0 +
      ρ₁.1.shift 0 = ρ₂.1.scale 0 *
        Fin.cons (α := fun _ => ℝ) (1 - ε / ρ₂.1.scale 0) (Fin.tail w₂) 0 + ρ₂.1.shift 0
    rw [hb.1, hb.2] at e₀
    rw [Fin.cons_zero, Fin.cons_zero, mul_sub, mul_sub, mul_div_cancel₀ _ s₁.ne',
      mul_div_cancel₀ _ s₂.ne']
    linarith
  | succ j => simpa [RectMap.apply, RectMap.affine, move, Fin.tail] using congrFun e j.succ

/-! ### The functor -/

/-- The coefficients of a morphism at a cube, keeping the end. -/
def atomPart {a b : HalfCubes d} (f : a ⟶ b) (c : Fin a.card) :
    AtomMap d (a.marked c) (b.marked (HalfCubes.target f c)) :=
  ⟨HalfCubes.part f c, fun hc => ⟨HalfCubes.marked_target f hc, HalfCubes.part_end f hc⟩⟩

/-- The union of tubes and collars of a union of half open cubes. -/
abbrev collarUnionsObj (a : HalfCubes d) : DefectUnion d n :=
  ⟨a.card, fun c => atomOf h (a.marked c)⟩

/-- The target piece and the embedding of each piece. -/
def collarUnionsData {a b : HalfCubes d} (f : a ⟶ b) :
    FormalUnion.Data (collarUnionsObj h a) (collarUnionsObj h b) :=
  fun c => ⟨HalfCubes.target f c, atomHom h _ _ (atomPart f c)⟩

/-- Points with one image come from points of open cubes with one image. -/
theorem exists_points_map_eq {a a' b : HalfCubes d} (f : a ⟶ b) (g : a' ⟶ b)
    (p : (collarUnionsObj h a).Pts) (q : (collarUnionsObj h a').Pts)
    (e : FormalUnion.mapPts (collarUnionsData h f) p =
      FormalUnion.mapPts (collarUnionsData h g) q) :
    ∃ u u', f.1.map (p.1, u) = g.1.map (q.1, u') := by
  obtain ⟨c, x⟩ := p
  obtain ⟨c', x'⟩ := q
  let coordOf : (collarUnionsObj h b).Pts → Fin b.card × (Fin (d + 1) → ℝ) :=
    fun r => (r.1, atomCoord h (b.marked r.1) r.2)
  have e' := congrArg coordOf e
  obtain ⟨ht, hx⟩ := Prod.mk.inj e'
  change HalfCubes.target f c = HalfCubes.target g c' at ht
  change atomCoord h _ ((atomHom h _ _ (atomPart f c)).1.map x) =
    atomCoord h _ ((atomHom h _ _ (atomPart g c')).1.map x') at hx
  replace hx := ((atomCoord_atomHom h _ _ (atomPart f c) x).symm.trans hx).trans
    (atomCoord_atomHom h _ _ (atomPart g c') x')
  obtain ⟨u, u', hu⟩ := exists_cube_affine_eq h (m' := b.marked (HalfCubes.target f c))
    (atomPart f c)
    ⟨HalfCubes.part g c', fun hc => ⟨ht ▸ HalfCubes.marked_target g hc, HalfCubes.part_end g hc⟩⟩
    x x' hx
  exact ⟨u, u', (HalfCubes.map_points f c u).trans
    ((congrArg₂ Prod.mk ht hu).trans (HalfCubes.map_points g c' u').symm)⟩

/-- The data of a morphism are injective on points. -/
theorem injective_mapPts_collarUnionsData {a b : HalfCubes d} (f : a ⟶ b) :
    Function.Injective (FormalUnion.mapPts (collarUnionsData h f)) := by
  intro p q e
  obtain ⟨u, u', hu⟩ := exists_points_map_eq h f f p q e
  obtain ⟨c, x⟩ := p
  obtain ⟨c', x'⟩ := q
  obtain rfl : c = c' := congrArg Prod.fst (f.1.injective_map hu)
  exact congrArg (Sigma.mk c)
    ((atomHom h _ _ (atomPart f c)).1.injective_map (eq_of_heq (Sigma.mk.inj e).2))

/-- Equal targets and coefficients give equal data. -/
theorem sigma_atomHom_ext (b : HalfCubes d) {m : Bool} {j j' : Fin b.card} (hj : j = j')
    (ρ : AtomMap d m (b.marked j)) (ρ' : AtomMap d m (b.marked j')) (hρ : ρ.1 = ρ'.1) :
    (⟨j, atomHom h _ _ ρ⟩ : Σ k : Fin b.card, (atomOf h m ⟶ atomOf h (b.marked k))) =
      ⟨j', atomHom h _ _ ρ'⟩ := by
  subst hj
  rw [Subtype.ext hρ]

/-- **Unions of half open cubes as unions of tubes and collars.** -/
def collarUnions : HalfCubes d ⥤ DefectUnion d n where
  obj := collarUnionsObj h
  map f := ⟨collarUnionsData h f, injective_mapPts_collarUnionsData h f⟩
  map_id a := Subtype.ext (funext fun c =>
    (sigma_atomHom_ext h a (HalfCubes.target_id a c) (atomPart (𝟙 a) c)
      ⟨RectMap.one, fun hc => ⟨hc, by simp⟩⟩ (HalfCubes.part_id a c)).trans
      (congrArg (Sigma.mk c) (atomHom_one h _ _ rfl)))
  map_comp f g := Subtype.ext (funext fun c =>
    (sigma_atomHom_ext h _ (HalfCubes.target_comp f g c) (atomPart (f ≫ g) c)
      ((atomPart f c).comp (atomPart g (HalfCubes.target f c)))
      (HalfCubes.part_comp f g c)).trans
      (congrArg (Sigma.mk _) (atomHom_comp h _ _)))

/-- The functor is continuous on morphisms. -/
theorem continuous_collarUnions_map (a b : HalfCubes d) :
    Continuous fun f : a ⟶ b => (collarUnions h).map f := by
  refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
  refine continuous_iff_continuousAt.2 fun f₀ => ?_
  let U : Set (a ⟶ b) := {f | HalfCubes.target f c = HalfCubes.target f₀ c}
  have hU : IsOpen U := (isOpen_discrete {HalfCubes.target f₀ c}).preimage
    (HalfCubes.continuous_target c)
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds rfl)
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  let ρ : U → AtomMap d (a.marked c) (b.marked (HalfCubes.target f₀ c)) := fun f =>
    ⟨HalfCubes.part f.1 c, fun hc => ⟨f.2 ▸ HalfCubes.marked_target f.1 hc,
      HalfCubes.part_end f.1 hc⟩⟩
  have hρ : Continuous ρ :=
    ((HalfCubes.continuous_part c).comp continuous_subtype_val).subtype_mk _
  let j₀ : Fin b.card := HalfCubes.target f₀ c
  let T : Fin b.card → Type := fun k => atomOf h (a.marked c) ⟶ atomOf h (b.marked k)
  let mk₀ : T j₀ → Σ k : Fin b.card, T k := fun g => ⟨j₀, g⟩
  have hmk : Continuous mk₀ := continuous_sigmaMk
  exact (hmk.comp ((continuous_atomHom h _ _).comp hρ)).congr fun f =>
    (sigma_atomHom_ext h b f.2 (atomPart f.1 c) (ρ f) rfl).symm

/-- The functor keeps disjointness. -/
theorem keepsDisjoint_collarUnions :
    KeepsDisjoint (HalfCubes.points d) (FormalUnion.points (DefectPiece.points d n))
      (collarUnions h) := by
  refine ⟨fun f _ => ((collarUnions h).map f).2, fun f g hfg => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain ⟨u, u', hu⟩ := exists_points_map_eq h g f q p hq
  exact Set.disjoint_left.1 hfg ⟨(p.1, u'), rfl⟩ ⟨(q.1, u), hu⟩

end FieldTheoryResults.DefectTriple

end
