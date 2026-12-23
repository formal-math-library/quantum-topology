import Canon.CobordismGeneral.Generation.Proofs.Star.NewPoints
import Canon.CobordismProgram.Wall.Proofs.Collar.Centres
import Canon.CobordismProgram.Wall.Proofs.Relative.StarPart

/-!
# The star part of a step of births along the wall

In a collared family with a chart of a star the collar moves the last time and no other, so near
the wall it is across the fold and the points of the fold there are on the wall.  The fold is
connected, so it is on the wall as soon as one of its points is.  So the collared stars with all
centres on the wall have their fold on the wall, or no critical point; the pairs among them have
it on the wall.

## Main definitions

* `CobordismProgram.Transfer.foldOnWallSub j`: all fold points are on the wall.
* `CobordismProgram.Transfer.foldStarPart p d`: the collared stars with their fold on the wall.

## Main results

* `CobordismProgram.Transfer.eventually_fold_eq_zero`: near the wall the fold is on the wall.
* `CobordismProgram.Transfer.wallStarPart_le_foldStarPart_sup`: the other stars have no critical
  point.
* `CobordismProgram.Transfer.wallPairPart_le_foldStarPart`: the pairs.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (Sub)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (BirthChart foldPoints axisLine axisSet filtration)
open CobordismProgram.Collar (HasCollar collarSub collarVec)
open scoped Topology

noncomputable section

namespace CobordismProgram.Transfer

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}

/-! ### The fold of a collared star near the wall -/

/-- All fold points are on the wall. -/
def FoldOnWall (σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a) : Prop :=
  ∀ s, ∀ e ∈ foldPoints σ.family.total s, e.1 0 = 0

/-- So it is on pieces. -/
theorem FoldOnWall.piece {m' : ℕ} {k' : Fin (j + 2) → ℕ} {b : SimplexCategory}
    {τ : StructuredFamily (fieldStructure (labelType (j + 2))) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)} {i : ℕ}
    (h : FoldOnWall σ) (hτ : Stage.IsPiece i σ τ u) : FoldOnWall τ :=
  fun s e he ↦ h (u s) e ⟨hτ.mem_total _ he.1, fun hs ↦ he.2 (by
    rwa [Strata.verticalTangent_eq_of_isAlikeAt (Tower.isAlikeAt_of_isPiece hτ ⟨_, he.1⟩)])⟩

/-- The bordisms with all fold points on the wall. -/
def foldOnWallSub (j : ℕ) : Sub (fieldBord (labelType (j + 2))) :=
  Sub.ofMem
    (fun {_ _} σ ↦ FoldOnWall (σ : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- With a chart it is a condition on the axis. -/
theorem foldOnWall_iff (C : BirthChart p Q σ) :
    FoldOnWall σ ↔ ∀ s, ∀ X ∈ C.foldSet s, (C.axisPoint (X, s)).1 0 = 0 :=
  ⟨fun h s X hX ↦ h s _ (C.mem_foldPoints_iff.2 ⟨X, hX, rfl⟩), fun h s e he ↦ by
    obtain ⟨X, hX, rfl⟩ := C.mem_foldPoints_iff.1 he
    exact h s X hX⟩

/-- **The axis is across the collar**: an axis point in a collar has first position zero. -/
theorem axisPoint_eq_zero_of_collarVec (C : BirthChart p Q σ) {s : Canon.TopologicalSimplex a.len}
    {X : ℝ} (hX : X ∈ C.foldSet s)
    (h : collarVec (j + 1) ((C.axisPoint (X, s)).1 0) ∈
      verticalTangent σ.family.total (C.axisPoint (X, s), s)) :
    (C.axisPoint (X, s)).1 0 = 0 := by
  have hq : ((C.axisPoint (X, s), s) : Point (j + 2) a.len) =
      inclPoint C.size (C.map (axisLine p (X, s), s), s) :=
    Prod.ext rfl (by simp [inclPoint_eq])
  rw [hq, C.isPatch.verticalTangent_eq (q := (axisLine p (X, s), s)) hX] at h
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h
  obtain ⟨hpen, hlast⟩ := C.isPatch.fibreDeriv_lastTwo C.smooth C.time_axis C.time_last
    (q := (axisLine p (X, s), s)) hX v
  have h₀ : v p = 0 := hpen.symm.trans
    ((congrArg (fun e : Bordism.Ambient (j + 2) ↦ e.2 (Fin.last j).castSucc) hv).trans
      (Pi.single_eq_of_ne (Fin.castSucc_lt_last _).ne _))
  have h₁ := (congrArg (fun e : Bordism.Ambient (j + 2) ↦ e.2 (Fin.last (j + 1))) hv.symm).trans
    (hlast.trans ((C.axis s).fderiv_single
      ((CobordismGeneral.Generation.contDiff_member C.smooth s).differentiable (by simp)) X v))
  simp only [h₀, collarVec, Pi.single_eq_same] at h₁
  linarith

/-- **Near a point of the wall of a collared family the fold is on the wall.** -/
theorem eventually_fold_eq_zero (C : BirthChart p Q σ) (hcol : HasCollar σ)
    (x : σ.family.total) (hx : x.1.1.1 0 = 0) :
    ∀ᶠ z in 𝓝 (x : Point (j + 2) a.len), z.1 ∈ foldPoints σ.family.total z.2 → z.1.1 0 = 0 := by
  filter_upwards [(hcol.product x hx).eventually_nhds] with z hz he
  obtain ⟨X, hX, hXe⟩ := C.mem_foldPoints_iff.1 he
  have h := Collar.collarVec_mem_verticalTangent (q := z) he.1 hz
  rw [← hXe]
  refine axisPoint_eq_zero_of_collarVec C hX ?_
  rw [hXe]
  exact h

/-- **The fold is on the wall when one of its points is.** -/
theorem foldOnWall_of_exists (C : BirthChart p Q σ) (hcol : HasCollar σ)
    {s₀ : Canon.TopologicalSimplex a.len} {X₀ : ℝ} (hX₀ : X₀ ∈ C.foldSet s₀)
    (h₀ : (C.axisPoint (X₀, s₀)).1 0 = 0) : FoldOnWall σ := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  set J : Set (ℝ × Canon.TopologicalSimplex a.len) := axisSet C.dom (axisLine p) with hJ
  have hJo : IsOpen J := C.isFoldCurve.isOpen
  set f : ℝ × Canon.TopologicalSimplex a.len → ℝ := fun z ↦ (C.axisPoint z).1 0 with hf
  have hax : ContinuousOn (fun z : ℝ × Canon.TopologicalSimplex a.len ↦
      ((C.axisPoint z, z.2) : Point (j + 2) a.len)) J := by
    refine (ContinuousOn.congr ((continuous_inclPoint C.size).comp_continuousOn
      ((C.isPatch.smooth.continuousOn.comp
        (f := fun z : ℝ × Canon.TopologicalSimplex a.len ↦ (axisLine p z, z.2))
        ((CobordismGeneral.Generation.continuous_axisLine p).prodMk continuous_snd).continuousOn
        fun z hz ↦ hz).prodMk continuousOn_snd)) fun z _ ↦ ?_)
    exact Prod.ext rfl (by simp [inclPoint_eq])
  have hfc : ContinuousOn f J :=
    ((continuous_apply 0).comp continuous_fst).comp_continuousOn
      (continuous_fst.comp_continuousOn hax)
  have hnear : ∀ z ∈ J, f z = 0 → ∀ᶠ w in 𝓝 z, f w = 0 := fun z hz h0 ↦ by
    have hzm : ((C.axisPoint z, z.2) : Point (j + 2) a.len) ∈ σ.family.total :=
      (C.mem_foldPoints_iff.2 ⟨z.1, hz, rfl⟩).1
    filter_upwards [(hax.continuousAt (hJo.mem_nhds hz)).eventually
      (eventually_fold_eq_zero C hcol ⟨_, hzm⟩ h0), hJo.mem_nhds hz] with w hw hwJ
    exact hw (C.mem_foldPoints_iff.2 ⟨w.1, hwJ, rfl⟩)
  set O : Set (ℝ × Canon.TopologicalSimplex a.len) := J ∩ {z | f z = 0}
  set O' : Set (ℝ × Canon.TopologicalSimplex a.len) := J ∩ f ⁻¹' {0}ᶜ
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz ↦
    inter_mem (hJo.mem_nhds hz.1) (hnear z hz.1 hz.2)
  have hO' : IsOpen O' := hfc.isOpen_inter_preimage hJo isOpen_compl_singleton
  have hfib : ∀ s, ∀ X ∈ C.foldSet s, f (X, s) = 0 → ∀ Y ∈ C.foldSet s, f (Y, s) = 0 := by
    intro s X hX hX0 Y hY
    obtain ⟨u, v, -, hI, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth_profile s
    have hpre : _root_.IsPreconnected (C.foldSet s) := by rw [hI]; exact isPreconnected_Ioo
    by_contra hne
    obtain ⟨W, -, hW, hW'⟩ := hpre _ _ (hO.preimage (Continuous.prodMk_left s))
      (hO'.preimage (Continuous.prodMk_left s))
      (fun W hW ↦ (em (f (W, s) = 0)).imp (fun h ↦ ⟨hW, h⟩) fun h ↦ ⟨hW, h⟩)
      ⟨X, hX, hX, hX0⟩ ⟨Y, hY, hY, hne⟩
    exact hW'.2 hW.2
  have hne : ∀ s, (C.foldSet s).Nonempty := fun s ↦ by
    obtain ⟨u, v, huv, hI, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth_profile s
    rw [hI]
    exact nonempty_Ioo.2 huv
  have hB : IsClosed (Prod.snd '' O) := by
    have e : (Prod.snd '' O)ᶜ = Prod.snd '' O' := by
      ext s
      refine ⟨fun hs ↦ ?_, ?_⟩
      · obtain ⟨X, hX⟩ := hne s
        exact ⟨(X, s), ⟨hX, fun h ↦ hs ⟨(X, s), ⟨hX, h⟩, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨X, t⟩, ⟨hX, hX0⟩, rfl⟩ ⟨⟨Y, t'⟩, ⟨hY, hY0⟩, rfl⟩
        exact hX0 (hfib _ Y hY hY0 X hX)
    rw [← isOpen_compl_iff, e]
    exact isOpenMap_snd _ hO'
  have huniv := IsClopen.eq_univ ⟨hB, isOpenMap_snd _ hO⟩ ⟨s₀, (X₀, s₀), ⟨hX₀, h₀⟩, rfl⟩
  refine (foldOnWall_iff C).2 fun s X hX ↦ ?_
  obtain ⟨⟨Y, t⟩, ⟨hY, hY0⟩, rfl⟩ : s ∈ Prod.snd '' O := huniv ▸ mem_univ s
  exact hfib _ Y hY hY0 X hX

/-- The centres of a star with its fold on the wall are on the wall. -/
theorem centresOnWall_of_foldOnWall (h : FoldOnWall σ) : Relative.CentresOnWall σ :=
  fun q hq ↦ h q.1.2 q.1.1 ⟨hq.1, fun hs ↦ hq.2 fun w ↦ (hs w).imp fun _ he ↦
    ⟨he.1, fun r hr ↦ he.2 r ((Fin.le_last _).trans hr)⟩⟩

/-! ### The part -/

variable (p) {d : Local.Index (j + 2)} {L : SimplexCategoryᵒᵖ}

/-- The collared stars with their fold on the wall. -/
def foldStarPart (d : Local.Index (j + 2)) :
    ((fieldBord (labelType (j + 2))).obj d).Subcomplex :=
  Relative.wallStarPart p (collarSub (j + 1)) d ⊓ (foldOnWallSub j).set d

/-- The collared stars with all centres on the wall have their fold on it or no critical point. -/
theorem wallStarPart_le_foldStarPart_sup :
    Relative.wallStarPart p (collarSub (j + 1)) d ≤
      foldStarPart p d ⊔ (Relative.wallStarPart p (collarSub (j + 1)) d ⊓
        (filtration (j + 1) 0).set d) := fun L z hz ↦ by
  by_cases h0 : (filtration (j + 1) 0).Mem z
  · exact Or.inr ⟨hz, h0⟩
  refine Or.inl ⟨hz, ?_⟩
  obtain ⟨⟨⟨C⟩, -⟩, hcol, hwall⟩ := hz
  obtain ⟨x, hx⟩ := not_forall.1 h0
  have hc := CobordismGeneral.Generation.isCentre_of_not_isCriticalIn hx
  obtain ⟨X, hX, hXe, -, -⟩ := C.exists_fold_of_isCentre hc
  exact foldOnWall_of_exists C hcol hX (by rw [hXe]; exact hwall x hc)

/-- **A pair has its fold on the wall.** -/
theorem wallPairPart_le_foldStarPart :
    Relative.wallPairPart p (collarSub (j + 1)) d ≤ foldStarPart p d := fun L z hz ↦ by
  obtain ⟨hzS, hmid, hnot⟩ := (Relative.mem_wallPairPart_iff p z).1 hz
  refine (wallStarPart_le_foldStarPart_sup p L hzS).elim id fun h ↦ ?_
  exact absurd ⟨fun q _ ↦ CobordismGeneral.Generation.monotone_filtration (Nat.zero_le _) z h.2 q,
    hzS.2.1⟩ hnot

end CobordismProgram.Transfer
