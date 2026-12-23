import Canon.CobordismGeneral.Values.Proofs.CapBoundary.PatchFields
import Canon.CobordismProgram.Wall.Proofs.Continuous.Side

/-!
# Sheets crossing the wall

A sheet is the graph of a function of the times in the coordinate of the wall, with a frame of the
times.  Where the function vanishes the last vector of the frame is to raise it, and over the
intervals of a direction some earlier time is to change it.  These are the bordisms with a domain
wall which have a single leaf over the times; the half-interval is one of them.

## Main definitions

* `HigherFusion.Sheets.Sheet k l`: sheets over a grid and a simplex of parameters.
* `HigherFusion.Sheets.Sheet.family`: the framed family of a sheet.

## Main results

* `HigherFusion.Sheets.Sheet.isAdmissible_family`: it has the side condition of the wall.
* `HigherFusion.Sheets.Sheet.family_reindex`, `family_congr`: naturality and extensionality.
-/

open CategoryTheory Set Function Canon Canon.Bordism
open CobordismLow (Patches MovingGrid)
open CobordismLow.Opens (value)
open CobordismGeneral.Values (patchField value_patchField)
open CobordismProgram.Excision (IsAdmissible)
open CobordismProgram.Wall (wallSide)

noncomputable section

namespace HigherFusion.Sheets

variable {n : ℕ} {k k' : Fin n → ℕ} {l : ℕ} {a b : SimplexCategory}

/-- A sheet: a grid, a height over the box, bounded and smooth along the fibres, and a frame of
the times whose last vector raises the height where it vanishes, such that over the intervals of a
direction an earlier time changes the height there. -/
structure Sheet (k : Fin n → ℕ) (l : ℕ) where
  /-- The grid. -/
  grid : IntervalGrid k l
  /-- The height over the box. -/
  height : (Fin n → ℝ) × TopologicalSimplex l → ℝ
  /-- The frame of the times. -/
  frame : (Fin n → ℝ) × TopologicalSimplex l → Fin n → Fin n → ℝ
  smooth : IsSmoothAlongFibres height grid.box
  bounded : ∃ C, ∀ x ∈ grid.box, |height x| ≤ C
  continuousOn_frame : ContinuousOn frame grid.box
  frame_indep : ∀ x ∈ grid.box, LinearIndependent ℝ (frame x)
  inward : ∀ x ∈ grid.box, height x = 0 → ∀ c : Fin n, (c : ℕ) + 1 = n →
    0 < fibreDeriv height x (frame x c)
  crosses : ∀ x ∈ grid.box, height x = 0 → ∀ i j,
    x.1 i ∈ Icc ((grid i).lo j x.2) ((grid i).hi j x.2) →
      ∃ c < i, fibreDeriv height x (Pi.single c 1) ≠ 0

namespace Sheet

section Family

variable (S : Sheet k a.len)

/-- The intervals of a sheet over the parameters. -/
def movingGrid : MovingGrid (TopologicalSimplex a.len) k where
  lo r j := ⟨fun s ↦ (S.grid r).lo j s, (S.grid r).continuous_lo j⟩
  hi r j := ⟨fun s ↦ (S.grid r).hi j s, (S.grid r).continuous_hi j⟩
  lo_lt_hi r j s := (S.grid r).lo_lt_hi j s
  monotone_lo r s := (S.grid r).monotone_lo s
  monotone_hi r s := (S.grid r).monotone_hi s

/-- The only patch of a sheet. -/
abbrev patches : Patches (TopologicalSimplex a.len) n 1 where
  num := 1
  coords := 1
  label := id
  dom _ := S.grid.box
  param _ x := (fun _ ↦ S.height x, x.1)
  frame _ := S.frame

/-- The derivative of the patch of a sheet. -/
theorem deriv_patches (i : Fin 1) {x : (Fin n → ℝ) × TopologicalSimplex a.len}
    (hx : x ∈ S.grid.box) (v : Fin n → ℝ) :
    S.patches.deriv i x v = (fun _ ↦ fibreDeriv S.height x v, v) := by
  have h := HasFDerivAt.prodMk (hasFDerivAt_pi.2 fun _ : Fin 1 ↦ S.smooth.hasFDerivAt hx)
    (hasFDerivAt_id (𝕜 := ℝ) x.1)
  exact DFunLike.congr_fun h.fderiv v

/-- The patch of a sheet is placed in its grid. -/
theorem isPlaced_patches : S.patches.IsPlaced S.movingGrid where
  isOpen _ := S.grid.isOpen_box
  smooth _ := by
    have h : IsSmoothAlongFibres
        (fun x : (Fin n → ℝ) × TopologicalSimplex a.len ↦ fun _ : Fin 1 ↦ S.height x)
        S.grid.box := IsSmoothAlongFibres.pi (f := fun _ x ↦ S.height x) fun _ ↦ S.smooth
    exact h.prodMk (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id)
  continuousOn_frame _ := S.continuousOn_frame
  inj {s i i' u u'} _ _ e := ⟨Subsingleton.elim (α := Fin 1) i i', congrArg Prod.snd e⟩
  injective_deriv {i q} hq v w e := by
    simpa [S.deriv_patches i hq] using congrArg Prod.snd e
  frame_indep := S.frame_indep _
  mem_span hq := hq
  proper i K hK hbox := by
    refine (congrArg IsCompact (Set.ext fun q ↦ ?_)).mp hK
    exact ⟨fun h ↦ ⟨hbox q h, h⟩, fun h ↦ h.2⟩
  bounded _ := by
    obtain ⟨C, hC⟩ := S.bounded
    refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun _ ↦
      le_max_of_le_left (hC x hx))
  regular {i q} hq r j _ w := ⟨w, fun r' _ ↦ by rw [S.deriv_patches i hq]⟩

/-- The vectors of the frame of a sheet in the ambient space. -/
def frameVec (x : (Fin n → ℝ) × TopologicalSimplex a.len) :
    Fin n → Ambient n :=
  fun c ↦ inclLinear n 1 (fun _ ↦ fibreDeriv S.height x (S.frame x c), S.frame x c)

/-- The vectors of the frame of a sheet vary continuously over the box. -/
theorem continuousOn_frameVec : ContinuousOn S.frameVec S.grid.box :=
  continuousOn_pi.2 fun c ↦ (inclLinear n 1).continuous.comp_continuousOn <|
    ContinuousOn.prodMk (continuousOn_pi.2 fun _ ↦
      ((S.smooth.fibreDeriv S.grid.isOpen_box).continuousOn.clm_apply
        ((continuous_apply c).comp_continuousOn S.continuousOn_frame)))
      ((continuous_apply c).comp_continuousOn S.continuousOn_frame)

/-- The frame is a frame of the tangent spaces of the patch. -/
theorem isAdmissible_frameVec {x : (Fin n → ℝ) × TopologicalSimplex a.len}
    (hx : x ∈ S.grid.box) :
    (frameType n n).IsAdmissible
      ((LinearMap.range (S.patches.deriv (0 : Fin 1) x).toLinearMap).map
        (inclLinear n 1).toLinearMap) (S.frameVec x) := by
  refine ⟨LinearIndependent.of_comp (LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ)) ?_, fun c ↦ ?_⟩
  · exact S.frame_indep x hx
  · exact ⟨_, ⟨S.frame x c, S.deriv_patches 0 hx _⟩, rfl⟩

/-- The framed family of a sheet. -/
def family : StructuredFamily (fieldStructure (frameType n n)) 1 k a :=
  patchField S.isPlaced_patches (v := fun _ x ↦ S.frameVec x)
    (fun _ ↦ S.continuousOn_frameVec)
    (fun i x hx ↦ by obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
                     exact S.isAdmissible_frameVec hx)
    (ContinuousMap.id _)

/-- The intervals of the family of a sheet. -/
theorem intervals_family : S.family.family.intervals = S.grid := rfl

/-- The points of the family of a sheet: the graph of the height over the box. -/
theorem mem_part_family {β : Fin 1} {p : Point n a.len} :
    p ∈ S.family.family.part β ↔
      timeParam p ∈ S.grid.box ∧ inclLinear n 1 (fun _ ↦ S.height (timeParam p), p.1.2) =
        p.1 := by
  refine (S.patches.mem_piece_iff (ContinuousMap.id _) (fun i ↦ S.patches.label i = β) p).trans
    ⟨?_, fun h ↦ ⟨(0 : Fin 1), p.1.2, Subsingleton.elim (α := Fin 1) _ _, h.1, h.2⟩⟩
  rintro ⟨i, u, -, hu, he⟩
  obtain rfl : u = p.1.2 := congrArg Prod.snd he
  exact ⟨hu, he⟩

/-- A point of the family of a sheet is the one over its times. -/
theorem mem_total_family {p : Point n a.len} (hp : p ∈ S.family.family.total) :
    timeParam p ∈ S.grid.box ∧
      inclLinear n 1 (fun _ ↦ S.height (timeParam p), p.1.2) = p.1 := by
  obtain ⟨β, h⟩ := mem_iUnion.1 hp
  exact S.mem_part_family.1 h

/-- The first coordinate of a point of a sheet is the height. -/
theorem fst_zero_eq_height {p : Point n a.len} (hp : p ∈ S.family.family.total) :
    p.1.1 0 = S.height (timeParam p) := by
  conv_lhs => rw [← (S.mem_total_family hp).2]
  simp [inclLinear]

/-- The vectors at a point of a sheet. -/
theorem value_family (p : S.family.family.total) :
    value S.family p = S.frameVec (timeParam p.1) :=
  value_patchField S.isPlaced_patches _ _ _ p (i := (0 : Fin 1)) (S.mem_total_family p.2).1
    (S.mem_total_family p.2).2

/-- The vectors over the times of a point are tangent to a sheet there. -/
theorem inclLinear_mem_verticalTangent {p : Point n a.len}
    (hp : p ∈ S.family.family.total) (v : Fin n → ℝ) :
    inclLinear n 1 (fun _ ↦ fibreDeriv S.height (timeParam p) v, v) ∈
      verticalTangent S.family.family.total p := by
  rw [show S.family.family.total = _ from S.isPlaced_patches.total_family (ContinuousMap.id _),
    S.isPlaced_patches.verticalTangent_piece (ContinuousMap.id _) _ (i := (0 : Fin 1)) trivial
      (S.mem_total_family hp).1 (S.mem_total_family hp).2]
  exact ⟨_, ⟨v, S.deriv_patches 0 (S.mem_total_family hp).1 v⟩, rfl⟩

end Family

/-- A sheet read along maps of interval indices and of parameters. -/
@[simps]
def reindex (S : Sheet k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    Sheet k' a.len where
  grid := S.grid.reindex g u
  height x := S.height (x.1, TopologicalSimplex.map u x.2)
  frame x := S.frame (x.1, TopologicalSimplex.map u x.2)
  smooth := (S.smooth.pullback (TopologicalSimplex.map u).continuous).mono fun _ hx ↦
    S.grid.mapsTo_box_reindex g u hx
  bounded := S.bounded.imp fun _ hC _ hx ↦ hC _ (S.grid.mapsTo_box_reindex g u hx)
  continuousOn_frame := S.continuousOn_frame.comp
    (continuous_fst.prodMk ((TopologicalSimplex.map u).continuous.comp continuous_snd)).continuousOn
    (S.grid.mapsTo_box_reindex g u)
  frame_indep _ hx := S.frame_indep _ (S.grid.mapsTo_box_reindex g u hx)
  inward _ hx := S.inward _ (S.grid.mapsTo_box_reindex g u hx)
  crosses _ hx h0 i j hj := S.crosses _ (S.grid.mapsTo_box_reindex g u hx) h0 i (g i j) hj

/-- The families of sheets with the same grid, and the same heights and frames over the box, are
equal. -/
theorem family_congr {S T : Sheet k a.len} (hgrid : S.grid = T.grid)
    (hh : EqOn S.height T.height S.grid.box) (hf : EqOn S.frame T.frame S.grid.box) :
    S.family = T.family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext hgrid (funext fun β ↦ Set.ext fun p ↦
    ?_)) fun p hp hp' ↦ ?_
  · rw [mem_part_family, mem_part_family, ← hgrid]
    exact and_congr_right fun hb ↦ by rw [hh hb]
  · have hb := (S.mem_total_family hp).1
    have hev : (fun e ↦ S.height (e, p.2)) =ᶠ[nhds p.1.2] fun e ↦ T.height (e, p.2) :=
      Filter.eventually_of_mem ((S.grid.isOpen_box.preimage
        (Continuous.prodMk_left p.2)).mem_nhds hb) fun e he ↦ hh he
    refine (S.value_family ⟨p, hp⟩).trans (Eq.trans ?_ (T.value_family ⟨p, hp'⟩).symm)
    have hd : fibreDeriv S.height (timeParam p) = fibreDeriv T.height (timeParam p) :=
      hev.fderiv_eq
    show S.frameVec (timeParam p) = T.frameVec (timeParam p)
    funext c
    simp only [frameVec, hd, hf hb]

/-- The family of a sheet read along maps is the family read along them. -/
theorem family_reindex (S : Sheet k b.len) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (u : a ⟶ b) : (S.reindex g u).family = S.family.reindex some g u := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    ?_)) fun p hp hp' ↦ ?_
  · refine (S.reindex g u).mem_part_family.trans ⟨fun h ↦ ?_, ?_⟩
    · have hb : timeParam p ∈ (S.grid.reindex g u).box := h.1
      have hb' : timeParam (p.1, TopologicalSimplex.map u p.2) ∈ S.grid.box :=
        S.grid.mapsTo_box_reindex g u (x := timeParam p) hb
      exact ⟨hb, β, rfl, S.mem_part_family.2 ⟨hb', h.2⟩⟩
    · rintro ⟨h, β', -, hp⟩
      exact ⟨h, (S.mem_part_family.1 hp).2⟩
  · let q := CobordismLow.Opens.basePoint S.family some g u ⟨p, hp'⟩
    have hq : value S.family q = S.frameVec (timeParam q.1) := S.value_family q
    have e : timeParam q.1 = (p.1.2, TopologicalSimplex.map u p.2) := rfl
    rw [e] at hq
    refine ((S.reindex g u).value_family ⟨p, hp⟩).trans (Eq.trans ?_ hq.symm)
    rfl

/-- **A sheet has the side condition of the wall.** -/
theorem isAdmissible_family {N : ℕ} {k : Fin (N + 1) → ℕ} (S : Sheet k a.len) :
    IsAdmissible (wallSide N) S.family := by
  refine ⟨fun p hp ↦ ?_, fun i j p hp h0 c w ↦ ?_⟩
  · rw [S.fst_zero_eq_height p.2] at hp
    rw [S.value_family p]
    simpa [frameVec, inclLinear] using S.inward _ (S.mem_total_family p.2).1 hp (Fin.last N) rfl
  · rw [S.fst_zero_eq_height p.2] at h0
    obtain ⟨d, hd, hne⟩ := S.crosses _ (S.mem_total_family p.2).1 h0 i j hp
    let L := fibreDeriv S.height (timeParam p.1)
    let u : Fin (N + 1) → ℝ := fun r ↦ if i ≤ r then w r else 0
    refine ⟨_, S.inclLinear_mem_verticalTangent p.2
      (u + ((c - L u) / L (Pi.single d 1)) • Pi.single d 1), ?_, fun r hr ↦ ?_⟩
    · show (inclLinear (N + 1) 1 _).1 0 = c
      simp only [inclLinear, map_add, map_smul, L] at hne ⊢
      simp [div_mul_cancel₀ _ hne]
    · show (inclLinear (N + 1) 1 _).2 r = w r
      simp [inclLinear, u, hr, (lt_of_lt_of_le hd hr).ne']

end Sheet

end HigherFusion.Sheets
