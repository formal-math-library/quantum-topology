/-
The collar in the tube is isotopic to the collar in the cube, off the subspace.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarSqueeze
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.TubeCube

/-!
# The collar in the tube, inside the cube

A rectilinear map of the collar followed by the passage into the tube differs from the embedding
of the collar in the cube by an increasing change of the radial coordinate and of those along the
subspace.  The segment between the two changes is a motion of the points through injective maps
off the subspace, so both embeddings give homotopic maps on configurations of centres: composition
with either is a homotopy equivalence from cubes in the collar to plain cubes in a marked cube.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main results

* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_of_collarIsotopy`: the criterion.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_collarToTube`: the collar in the tube.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension ChainFactorization.Collar
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

section Criterion

variable (h : d ≤ n) {k : ℕ}

/-- **An embedding of the collar isotopic on points, off the axis, to the one in the window is a
homotopy equivalence on plain cubes.** -/
theorem exists_homotopyEquiv_of_collarIsotopy
    (c : Emb1 (Sum.inr (collar h 1) : Piece n) (Sum.inl 1))
    (H : C(I × (collar h 1).support, Fin 1 × Cube n))
    (hinj : ∀ t, Function.Injective fun p => H (t, p)) (hoff : ∀ z, (H z).2.1 ∉ axis d n)
    (h₀ : ∀ p, H (0, p) = (collarEmb h).map p) (h₁ : ∀ p, H (1, p) = c.map p) :
    ∃ E : ContinuousMap.HomotopyEquiv (Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)))
        (plainUnion d n k ⟶ markedOne d n), ∀ g, (E.toFun g).1 = c.comp g := by
  have hc : ∀ (g : Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1))) (p : Fin k × Cube n),
      ((c.comp g).map p).2.1 ∉ axis d n := fun g p => by
    rw [show (c.comp g).map p = c.map (g.map p) from rfl, ← h₁ (g.map p)]
    exact hoff _
  let Φ : C(Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)),
      plainUnion d n k ⟶ markedOne d n) :=
    ⟨fun g => ⟨c.comp g, fun p => iff_of_false (fun hp => hc g p hp.2)
        fun hp => Bool.false_ne_true hp.1, fun _ hp => absurd hp.1 Bool.false_ne_true⟩,
      ((Emb1.continuous_comp _ _ _).comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨E₀, hE₀⟩ := exists_homotopyEquiv_collarEmb (k := k) h
  obtain ⟨eM, heM⟩ := exists_homotopyEquiv_configs (plainUnion d n k) (markedOne d n)
  let move : I × Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)) →
      configs (plainUnion d n k) (markedOne d n) := fun q =>
    ⟨fun i => H (q.1, q.2.map (i, CubeDeformation.origin)),
      fun i j hij => congrArg Prod.fst (q.2.injective_map (hinj q.1 hij)),
      fun i => iff_of_false (fun hp => hoff _ hp.2) Bool.false_ne_true⟩
  have hmove : Continuous move := by
    refine continuous_induced_rng.2 (continuous_pi fun i => H.continuous.comp
      (continuous_fst.prodMk ?_))
    exact (continuous_eval_const _).comp ((Emb1.continuous_map _ _).comp continuous_snd)
  have hM : (eM.toFun.comp (inMarkedCube h)).Homotopic (eM.toFun.comp Φ) :=
    ⟨{ toFun := move
       continuous_toFun := hmove
       map_zero_left := fun g => by
         refine Eq.trans ?_ (heM _).symm
         exact Subtype.ext (funext fun i => h₀ _)
       map_one_left := fun g => by
         refine Eq.trans ?_ (heM _).symm
         exact Subtype.ext (funext fun i => h₁ _) }⟩
  have key : ∀ f : C(Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h 1)),
      plainUnion d n k ⟶ markedOne d n), ((eM.invFun.comp eM.toFun).comp f).Homotopic f := fun f =>
    by simpa only [ContinuousMap.id_comp] using eM.left_inv.comp (ContinuousMap.Homotopic.refl f)
  have hΦ : E₀.toFun.Homotopic Φ := by
    rw [show E₀.toFun = inMarkedCube h from ContinuousMap.ext hE₀]
    exact (key _).symm.trans
      (((ContinuousMap.Homotopic.refl eM.invFun).comp hM).trans (key _))
  exact ⟨⟨Φ, E₀.invFun, (((ContinuousMap.Homotopic.refl E₀.invFun).comp hΦ.symm).trans E₀.left_inv),
    ((hΦ.symm.comp (.refl E₀.invFun)).trans E₀.right_inv)⟩, fun _ => rfl⟩

end Criterion

variable (h : d < n)

include h in
/-- The point of the cube with given radial coordinates and direction. -/
theorem place_mem_cube {W : Fin (d + 1) → ℝ} {x : Fin n → ℝ} (hx : rest d n x ≠ 0)
    (h₀ : 0 < W 0) (hW : ∀ j : Fin d, |W j.succ| < 1) : place W x ∈ Cube n := by
  refine tubeRegion_subset_cube h.le ⟨fun j => ?_, ?_⟩
  · have e := congrFun (coords_place h.le W hx) j.succ
    simp only [coords, Fin.cons_succ] at e
    rw [e]
    exact hW j
  · rw [← exp_two_logRadius (x := place W x) (rest_place_ne_zero _ hx), Real.exp_lt_one_iff,
      logRadius_place _ hx]
    linarith

/-- The changes of the radial coordinates between those of the collar in the window and in the
tube after a rectilinear map. -/
def radialPath (ρ : RectMap (d + 1)) (t : I) (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons ((1 - (t : ℝ)) * (w 0 + 1) + t * endCoord (ρ.affine w) 0)
    fun j => (1 - (t : ℝ)) * w j.succ + t * ρ.affine w j.succ

/-- The radial coordinates of the motion stay in the tube's. -/
theorem radialPath_mem (ρ : RectMap (d + 1)) (t : I) {w : Fin (d + 1) → ℝ}
    (hw : w ∈ Cube (d + 1)) :
    0 < radialPath ρ t w 0 ∧ ∀ j : Fin d, |radialPath ρ t w j.succ| < 1 := by
  have h₁ : 0 < w 0 + 1 := by linarith [(abs_lt.1 (hw 0)).1]
  have hu := abs_lt.1 (ρ.affine_mem_cube hw 0)
  have h₂ : 0 < endCoord (ρ.affine w) 0 := by
    simp only [endCoord, Fin.cons_zero, neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  refine ⟨?_, fun j => ?_⟩
  · rw [radialPath, Fin.cons_zero]
    exact convex_Ioi (0 : ℝ) h₁ h₂ (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  · rw [radialPath, Fin.cons_succ]
    exact abs_lt.2 (combination_mem_Ioo t (abs_lt.1 (hw j.succ))
      (abs_lt.1 (ρ.affine_mem_cube hw j.succ)))

/-- The motion is injective. -/
theorem radialPath_injOn (ρ : RectMap (d + 1)) (t : I) :
    InjOn (radialPath ρ t) (Cube (d + 1)) := by
  intro w hw w' hw' e
  have mono : ∀ a b : ℝ, a < b → ∀ c : ℝ, 0 < c →
      (1 - (t : ℝ)) * a + t * (c * a) < (1 - (t : ℝ)) * b + t * (c * b) := fun a b hab c hc => by
    have : 0 < (1 - (t : ℝ)) + t * c :=
      convex_Ioi (0 : ℝ) (mem_Ioi.2 one_pos) (show c ∈ Ioi 0 from hc)
        (sub_nonneg.2 t.2.2) t.2.1 (by ring) |>.trans_eq (by simp)
    nlinarith
  funext j
  induction j using Fin.cases with
  | zero =>
    have e₀ := congrFun e 0
    simp only [radialPath, Fin.cons_zero, endCoord, RectMap.affine] at e₀
    have lt : ∀ a b : ℝ, a < b → |a| < 1 → |b| < 1 →
        (1 - (t : ℝ)) * (a + 1) + t * -Real.log ((1 - (ρ.scale 0 * a + ρ.shift 0)) / 2) <
          (1 - (t : ℝ)) * (b + 1) + t * -Real.log ((1 - (ρ.scale 0 * b + ρ.shift 0)) / 2) := by
      intro a b hab ha hb
      have hb₂ : ρ.scale 0 * b + ρ.shift 0 < 1 := by
        have h₂ : |ρ.shift 0| + ρ.scale 0 ≤ 1 := (ρ.2 0).2
        have := mul_lt_of_lt_one_right (ρ.scale_pos 0) (abs_lt.1 hb).2
        linarith [le_abs_self (ρ.shift 0)]
      have hab' := mul_lt_mul_of_pos_left hab (ρ.scale_pos 0)
      have hl := Real.log_lt_log (by linarith : (0 : ℝ) < (1 - (ρ.scale 0 * b + ρ.shift 0)) / 2)
        (show (1 - (ρ.scale 0 * b + ρ.shift 0)) / 2 < (1 - (ρ.scale 0 * a + ρ.shift 0)) / 2 by
          linarith)
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left hl ht, t.2.2]
    rcases lt_trichotomy (w 0) (w' 0) with hlt | heq | hgt
    · exact absurd e₀ (lt _ _ hlt (hw 0) (hw' 0)).ne
    · exact heq
    · exact absurd e₀ (lt _ _ hgt (hw' 0) (hw 0)).ne'
  | succ j =>
    have e₁ := congrFun e j.succ
    simp only [radialPath, Fin.cons_succ, RectMap.affine] at e₁
    rcases lt_trichotomy (w j.succ) (w' j.succ) with hlt | heq | hgt
    · have := mono _ _ hlt _ (ρ.scale_pos j.succ)
      exact absurd e₁ (by nlinarith [t.2.1])
    · exact heq
    · have := mono _ _ hgt _ (ρ.scale_pos j.succ)
      exact absurd e₁ (by nlinarith [t.2.1])

/-- The motion is continuous. -/
theorem continuous_radialPath (ρ : RectMap (d + 1)) :
    Continuous fun q : I × Cube (d + 1) => radialPath ρ q.1 q.2.1 := by
  have ht : Continuous fun q : I × Cube (d + 1) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hw : ∀ j, Continuous fun q : I × Cube (d + 1) => q.2.1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have ha : ∀ j, Continuous fun q : I × Cube (d + 1) => ρ.affine q.2.1 j := fun j =>
    (continuous_const.mul (hw j)).add continuous_const
  refine Continuous.finCons ?_ (continuous_pi fun j =>
    ((continuous_const.sub ht).mul (hw j.succ)).add (ht.mul (ha j.succ)))
  refine ((continuous_const.sub ht).mul ((hw 0).add continuous_const)).add (ht.mul ?_)
  refine (Continuous.log ((continuous_const.sub (ha 0)).div_const _) fun q => ?_).neg
  exact (half_pos (sub_pos.2 (abs_lt.1 (ρ.affine_mem_cube q.2.2 0)).2)).ne'

/-- **Composition with a map of the collar into the tube is a homotopy equivalence from cubes in
the collar to plain cubes in the marked cube.** -/
theorem exists_homotopyEquiv_collarToTube (ρ : AtomMap d false true) (k : ℕ) :
    ∃ E : ContinuousMap.HomotopyEquiv (Emb1 (Sum.inl k : Piece n) (Sum.inr (collar h.le 1)))
        (plainUnion d n k ⟶ markedOne d n),
      ∀ g, (E.toFun g).1 = (atomHom h false true ρ ≫ tubeToCube h).1.comp g := by
  have hw : ∀ p : (collar h.le 1).support, coords h.le (Collar.val h.le 1 p) ∈ Cube (d + 1) :=
    fun p => coords_mem_cube h.le p
  have hmem : ∀ z : I × (collar h.le 1).support,
      place (radialPath ρ.1 z.1 (coords h.le (Collar.val h.le 1 z.2))) (Collar.val h.le 1 z.2) ∈
        Cube n := fun z => place_mem_cube h (Collar.rest_val_ne_zero z.2)
          (radialPath_mem ρ.1 z.1 (hw z.2)).1 (radialPath_mem ρ.1 z.1 (hw z.2)).2
  let H : C(I × (collar h.le 1).support, Fin 1 × Cube n) :=
    ⟨fun z => (0, ⟨_, hmem z⟩), continuous_const.prodMk (Continuous.subtype_mk (by
      refine continuousOn_place.comp_continuous (f := fun z : I × (collar h.le 1).support =>
        (radialPath ρ.1 z.1 (coords h.le (Collar.val h.le 1 z.2)), Collar.val h.le 1 z.2))
        (Continuous.prodMk ?_ (Collar.continuous_val.comp continuous_snd))
        fun z => Collar.rest_val_ne_zero z.2
      exact (continuous_radialPath ρ.1).comp (continuous_fst.prodMk
        (((continuousOn_coords h.le).comp_continuous (Collar.continuous_val.comp continuous_snd)
          fun z => Collar.rest_val_ne_zero z.2).subtype_mk fun z => hw z.2))) _)⟩
  refine exists_homotopyEquiv_of_collarIsotopy h.le (atomHom h false true ρ ≫ tubeToCube h).1 H
    (fun t p q hpq => ?_) (fun z hz => ?_) (fun p => ?_) fun p => ?_
  · have e : place (radialPath ρ.1 t (coords h.le (Collar.val h.le 1 p))) (Collar.val h.le 1 p) =
        place (radialPath ρ.1 t (coords h.le (Collar.val h.le 1 q))) (Collar.val h.le 1 q) :=
      congrArg (fun z : Fin 1 × Cube n => z.2.1) hpq
    have hp := Collar.rest_val_ne_zero p
    have hq := Collar.rest_val_ne_zero q
    have hW := (coords_place h.le _ hp).symm.trans
      ((congrArg (coords h.le) e).trans (coords_place h.le _ hq))
    have hw' := radialPath_injOn ρ.1 t (hw p) (hw q) hW
    refine Collar.ext_val ?_
    rw [← place_coords h.le (Collar.val h.le 1 p), ← place_coords h.le (Collar.val h.le 1 q), hw',
      ← place_place _ (radialPath ρ.1 t (coords h.le (Collar.val h.le 1 p))) hp,
      ← place_place _ (radialPath ρ.1 t (coords h.le (Collar.val h.le 1 q))) hq]
    exact congrArg (place _) e
  · exact rest_place_ne_zero _ (Collar.rest_val_ne_zero z.2) ((mem_axis_iff _).1 hz)
  · refine Prod.ext rfl (Subtype.ext ?_)
    have hx := Collar.rest_val_ne_zero p
    change place (radialPath ρ.1 0 (coords h.le _)) _ = scaleCLM d n (-1) (Collar.val h.le 1 p)
    rw [scaleCLM_apply, place, radialPath]
    simp only [Fin.cons_zero, Fin.cons_succ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul,
      add_zero, coords, sub_smul, one_smul]
    rw [show -(-logRadius d (Collar.val h.le 1 p) + 1) - logRadius d (Collar.val h.le 1 p) = -1 by
      ring, show (fun j => SliceExtension.restrict h.le (Collar.val h.le 1 p) j) =
        SliceExtension.restrict h.le (Collar.val h.le 1 p) from rfl]
    conv_rhs => arg 1; rw [← pad_restrict_add_rest h.le (Collar.val h.le 1 p)]
    abel
  · refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext ?_)
    have hx := Collar.rest_val_ne_zero p
    let y := (collarScale h.le ρ.1).map p
    obtain ⟨W, hW⟩ : ∃ W, Collar.val h.le 1 y = place W (Collar.val h.le 1 p) := ⟨_, val_mk _ p⟩
    have hc : coords h.le (Collar.val h.le 1 y) = ρ.1.affine (coords h.le (Collar.val h.le 1 p)) :=
      atomCoord_collarScale h ρ.1 p
    change place (radialPath ρ.1 1 (coords h.le _)) _ = toTube h.le (Collar.val h.le 1 y)
    rw [toTube, hc, hW, place_place _ _ hx]
    congr 1
    funext j
    induction j using Fin.cases <;> simp [radialPath, endCoord, Fin.tail]

end FieldTheoryResults.DefectTriple

end
