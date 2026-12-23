import Canon.CobordismProgram.Wall.Proofs.Planar.HeightFamilies
import Canon.CobordismProgram.Wall.Proofs.Planar.RaisedHeights

/-!
# Families of heights made regular

Over finitely many simplices a family of bounded heights is joined to a regular one: the centres
of the intervals of each direction increase strictly and the height increases in the last time
everywhere.  The centres are moved apart inside their intervals, and then the height is raised by
a large constant on a compact part of the box.

## Main definitions

* `CobordismProgram.Walls.Planar.BoundedHeight.IsRegular`: regular bounded heights.

## Main results

* `CobordismProgram.Walls.Planar.HeightFamily.exists_joined_isRegular`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter Canon Canon.Bordism Topology

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {a b : SimplexCategory} {l : ℕ}

/-- The times between bounds continuous in the parameter form a compact set. -/
theorem isCompact_setOf_mem_Icc {n : ℕ} {f g : Fin n → TopologicalSimplex l → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsCompact ({z | ∀ i, z.1 i ∈ Icc (f i z.2) (g i z.2)} :
      Set ((Fin n → ℝ) × TopologicalSimplex l)) := by
  choose m hm using fun i ↦ (isCompact_range (hf i)).bddBelow
  choose M hM using fun i ↦ (isCompact_range (hg i)).bddAbove
  refine (isCompact_Icc (a := m) (b := M) |>.prod isCompact_univ).of_isClosed_subset ?_
    fun z hz ↦ ⟨⟨fun i ↦ (hm i (mem_range_self _)).trans (hz i).1,
      fun i ↦ (hz i).2.trans (hM i (mem_range_self _))⟩, mem_univ _⟩
  simp only [mem_Icc, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun i ↦ (isClosed_le ((hf i).comp continuous_snd) (by fun_prop)).inter
    (isClosed_le (by fun_prop) ((hg i).comp continuous_snd))

/-- A raised height depends only on the height over the box. -/
theorem raisedHeight_congr {k : Fin 2 → ℕ} {I : IntervalGrid k l} {c : TopologicalSimplex l → ℝ}
    (hc : ∀ s, c s ∈ Ioo ((I 1).lo 0 s) ((I 1).hi (Fin.last _) s))
    {F G : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ} (h : EqOn F G I.box)
    (K : TopologicalSimplex l → ℝ) : EqOn (raisedHeight c F K) (raisedHeight c G K) I.box :=
  fun z hz ↦ by
    have e : timePrimitive c F z = timePrimitive c G z := by
      refine congrArg (_ * ·) (intervalIntegral.integral_congr fun u hu ↦ ?_)
      rw [uIcc_of_le zero_le_one] at hu
      exact h (segment_mem_box hc hz hu)
    simp only [raisedHeight, e, h hz]

namespace BoundedHeight

/-- **Regular bounded heights**: the centres increase strictly and the height increases in the
last time everywhere. -/
structure IsRegular (X : BoundedHeight q a) : Prop where
  strictMono_mid : ∀ i s, StrictMono fun j ↦ (X.grid i).mid j s
  timeSlope_pos : ∀ z ∈ X.grid.box, 0 < timeSlope 1 X.height z

/-- The centres at a pulled back parameter. -/
theorem Same.mid_eq {X : BoundedHeight q b} {Y : BoundedHeight q a} {f : a ⟶ b}
    (h : (X.pull f).Same Y) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex a.len) :
    (Y.grid i).mid j s = (X.grid i).mid j (TopologicalSimplex.map f s) := by
  rw [← h.grid_eq]
  rfl

/-- The centres moved apart by multiples of a step. -/
def spreadMid (X : BoundedHeight q a) (δ : ℝ) (i : Fin 2) (j : Fin ((q.unop i).len + 1))
    (s : TopologicalSimplex a.len) : ℝ :=
  (X.grid i).mid j s + δ * (j : ℕ)

/-- The moved centres are continuous. -/
theorem continuous_spreadMid (X : BoundedHeight q a) (δ : ℝ) (i : Fin 2)
    (j : Fin ((q.unop i).len + 1)) : Continuous (X.spreadMid δ i j) :=
  ((X.grid i).continuous_mid j).add continuous_const

/-- The moved centres increase strictly. -/
theorem strictMono_spreadMid (X : BoundedHeight q a) {δ : ℝ} (hδ : 0 < δ) (i : Fin 2)
    (s : TopologicalSimplex a.len) : StrictMono fun j ↦ X.spreadMid δ i j s := fun _ _ h ↦
  add_lt_add_of_le_of_lt ((X.grid i).monotone_mid s h.le)
    (mul_lt_mul_of_pos_left (Nat.cast_lt.2 h) hδ)

/-- The step is small enough for the intervals about the moved centres to stay inside. -/
def IsSmallStep (X : BoundedHeight q a) (δ : ℝ) : Prop :=
  ∀ i j s, (X.grid i).lo j s ≤ X.spreadMid δ i j s - δ ∧
    X.spreadMid δ i j s + δ ≤ (X.grid i).hi j s

/-- All small steps are small enough. -/
theorem eventually_isSmallStep (X : BoundedHeight q a) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), X.IsSmallStep δ := by
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    ((?_ : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set (TopologicalSimplex a.len)),
      (X.grid i).lo j s ≤ X.spreadMid δ i j s - δ ∧
        X.spreadMid δ i j s + δ ≤ (X.grid i).hi j s).filter_mono nhdsWithin_le_nhds).mono
      fun δ h s ↦ h s (mem_univ s)
  refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ ?_
  have hlo := (X.grid i).continuous_lo j
  have hhi := (X.grid i).continuous_hi j
  have hmid := (X.grid i).continuous_mid j
  have hopen : IsOpen ({x | (X.grid i).lo j x.2 < (X.grid i).mid j x.2 + x.1 * (j : ℕ) - x.1 ∧
      (X.grid i).mid j x.2 + x.1 * (j : ℕ) + x.1 < (X.grid i).hi j x.2} :
        Set (ℝ × TopologicalSimplex a.len)) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
  filter_upwards [hopen.mem_nhds (x := ((0 : ℝ), s))
    (by simpa using (X.grid i).mid_mem_Ioo j s)] with x hx
  exact ⟨hx.1.le, hx.2.le⟩

/-- The closed box of half a step about the moved centres. -/
def innerBox (X : BoundedHeight q a) (δ : ℝ) : Set ((Fin 2 → ℝ) × TopologicalSimplex a.len) :=
  {z | ∀ i, z.1 i ∈ Icc (X.spreadMid δ i 0 z.2 - δ / 2)
    (X.spreadMid δ i (Fin.last _) z.2 + δ / 2)}

/-- The inner box lies in the box. -/
theorem innerBox_subset {X : BoundedHeight q a} {δ : ℝ} (h : X.IsSmallStep δ) (hδ : 0 < δ) :
    X.innerBox δ ⊆ X.grid.box := fun z hz i ↦
  ⟨by linarith [(h i 0 z.2).1, (hz i).1], by linarith [(h i (Fin.last _) z.2).2, (hz i).2]⟩

/-- A rate high enough to make the slope in the last time positive on the inner box. -/
def IsHighRate (X : BoundedHeight q a) (δ K : ℝ) : Prop :=
  ∀ z ∈ X.innerBox δ, ∀ v, K ≤ v → 0 < timeSlope 1 X.height z + v * X.height z ^ 2

/-- All large rates are high enough. -/
theorem eventually_isHighRate {X : BoundedHeight q a} {δ : ℝ} (h : X.IsSmallStep δ)
    (hδ : 0 < δ) : ∀ᶠ K in atTop, X.IsHighRate δ K := by
  have hc : ∀ s, (X.grid 1).mid 0 s ∈
      Ioo ((X.grid 1).lo 0 s) ((X.grid 1).hi (Fin.last _) s) := fun s ↦
    mid_mem_span (X.grid 1) 0 s
  filter_upwards [eventually_timeSlope_one_raisedHeight_pos X.isSheetHeight
    ((X.grid 1).continuous_mid 0) hc
    (isCompact_setOf_mem_Icc (fun i ↦ (X.continuous_spreadMid δ i 0).sub continuous_const)
      fun i ↦ (X.continuous_spreadMid δ i (Fin.last _)).add continuous_const)
    (innerBox_subset h hδ)] with K hK z hz v hv
  have := hK (fun _ ↦ v) z hz hv
  rw [timeSlope_one_raisedHeight X.isSheetHeight.smooth ((X.grid 1).continuous_mid 0) hc _
    (innerBox_subset h hδ hz)] at this
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 this

end BoundedHeight

namespace HeightFamily

/-- All bounded heights of a family are regular. -/
def IsRegular {S : SSet.{0}} (D : HeightFamily q S) : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), (D.value z).IsRegular

open BoundedHeight in
/-- **Over finitely many simplices every family is joined to a regular one.** -/
theorem exists_joined_isRegular {S : SSet.{0}} [S.Finite] (D : HeightFamily q S) :
    ∃ E : HeightFamily q S, Relation.EqvGen Joined D E ∧ E.IsRegular := by
  have hmid : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) (δ : ℝ) i j s,
      (D.value (S.map f z)).spreadMid δ i j s =
        (D.value z).spreadMid δ i j (TopologicalSimplex.map f.unop s) :=
    fun f z δ i j s ↦ by rw [spreadMid, spreadMid, (D.same_map f z).mid_eq]
  have hin : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) {δ : ℝ},
      MapsTo (Prod.map id (TopologicalSimplex.map f.unop))
        ((D.value (S.map f z)).innerBox δ) ((D.value z).innerBox δ) := fun f z δ w hw i ↦ by
    have := hw i
    rwa [hmid, hmid] at this
  obtain ⟨δ, hstep, hδ⟩ := ((eventually_forall_simplices (S := S) (l := 𝓝[>] (0 : ℝ))
    (fun z δ ↦ (D.value z).IsSmallStep δ) (fun f z δ h i j s ↦ by
      rw [hmid, ← (D.same_map f z).grid_eq]
      exact h i j (TopologicalSimplex.map f.unop s))
    fun z ↦ (D.value z).eventually_isSmallStep).and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨K, hrate⟩ := (eventually_forall_simplices (S := S) (l := atTop)
    (fun z K ↦ 0 < δ → (D.value z).IsSmallStep δ → (D.value z).IsHighRate δ K)
    (fun f z K h hδ hs w hw v hv ↦ by
      have hbox := innerBox_subset hs hδ hw
      have e := (D.same_map f z).eqOn
      rw [← timeSlope_congr (IntervalGrid.isOpen_box _) e 1
        ((D.same_map f z).grid_eq ▸ hbox), ← e ((D.same_map f z).grid_eq ▸ hbox)]
      exact h hδ (hstep _ z) _ (hin f z hw) v hv)
    fun z ↦ ((eventually_isHighRate (hstep _ z) hδ).mono fun _ h _ _ ↦ h)).exists
  let J : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → ∀ {r : ℝ}, 0 < r →
      IntervalGrid (fun i ↦ (q.unop i).len) L.unop.len := fun {L} z {r} hr ↦
    centredGrid ((D.value z).spreadMid δ) ((D.value z).continuous_spreadMid δ)
      (fun i s ↦ ((D.value z).strictMono_spreadMid hδ i s).monotone) hr
  have hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : S.obj L) {r : ℝ} (hr : 0 < r),
      (J z hr).reindex (fun _ ↦ OrderHom.id) f.unop = J (S.map f z) hr := fun f z r hr ↦ by
    funext i
    ext j s <;> simp [J, centredGrid, IntervalGrid.reindex, IntervalFamily.reindex, hmid]
  have hsub : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (J z hδ).box ⊆ (D.value z).grid.box := fun z w hw i ↦
    ⟨(hstep _ z i 0 w.2).1.trans_lt (hw i).1, (hw i).2.trans_le (hstep _ z i _ w.2).2⟩
  -- the centres moved apart
  let D₁ : HeightFamily q S :=
    { value := fun z ↦ ⟨J z hδ, (D.value z).height,
        (D.value z).isSheetHeight.mono (fun i j s ↦ (hstep _ z i j s).1)
          (fun i j s ↦ (hstep _ z i j s).2), (D.value z).isBounded.subset (image_mono (hsub z))⟩
      same_map := fun f z ↦ ⟨hJ f z hδ, fun w hw ↦ (D.same_map f z).eqOn
        ((D.same_map f z).grid_eq ▸ hsub _ (hJ f z hδ ▸ hw))⟩ }
  have h₁ : D.Joined D₁ := joined_of_refines fun z ↦
    ⟨fun i j s ↦ (hstep _ z i j s).1, fun i j s ↦ (hstep _ z i j s).2, eqOn_refl _ _⟩
  -- the height raised
  let c : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → TopologicalSimplex L.unop.len → ℝ :=
    fun z ↦ (D.value z).spreadMid δ 1 0
  have hc : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) s,
      c z s ∈ Ioo ((J z hδ 1).lo 0 s) ((J z hδ 1).hi (Fin.last _) s) := fun z s ↦ by
    have := (((D.value z).strictMono_spreadMid hδ 1 s).monotone (Fin.zero_le (Fin.last _)))
    simp only [J, centredGrid, c, mem_Ioo] at this ⊢
    exact ⟨by linarith, by linarith⟩
  have hhalf : δ / 2 ≤ δ := by linarith
  have hlo : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) i j s,
      (J z hδ i).lo j s ≤ (J z (half_pos hδ) i).lo j s ∧
        (J z (half_pos hδ) i).hi j s ≤ (J z hδ i).hi j s := fun z i j s ↦ by
    simp only [J, centredGrid]
    exact ⟨by linarith, by linarith⟩
  have hsub' : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (J z (half_pos hδ)).box ⊆ (D.value z).innerBox δ := fun z w hw i ↦
    ⟨(hw i).1.le, (hw i).2.le⟩
  have hinner : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (D.value z).innerBox δ ⊆ (J z hδ).box := fun z w hw i ↦ by
    have := hw i
    simp only [J, centredGrid, mem_Icc, mem_Ioo] at this ⊢
    exact ⟨by linarith, by linarith⟩
  have hu : ∀ {l : ℕ} (u : C(TopologicalSimplex l, unitInterval)),
      Continuous fun s ↦ K * (u s : ℝ) := fun u ↦
    continuous_const.mul (continuous_subtype_val.comp u.continuous)
  let H : HeightFamily q (S ⊗ Δ[1]) :=
    { value := fun x ↦ ⟨J x.1 (half_pos hδ),
        raisedHeight (c x.1) (D.value x.1).height fun s ↦ K * edgeParam x.2 s,
        ((D₁.value x.1).isSheetHeight.raise ((D.value x.1).continuous_spreadMid δ 1 0) (hc x.1)
          (hu _)).mono (fun i j s ↦ (hlo x.1 i j s).1) fun i j s ↦ (hlo x.1 i j s).2,
        ((isCompact_setOf_mem_Icc
          (fun i ↦ ((D.value x.1).continuous_spreadMid δ i 0).sub continuous_const)
          fun i ↦ ((D.value x.1).continuous_spreadMid δ i (Fin.last _)).add continuous_const
          ).image_of_continuousOn
            ((isSmoothAlongFibres_raisedHeight (D₁.value x.1).isSheetHeight.smooth
              ((D.value x.1).continuous_spreadMid δ 1 0) (hc x.1) (hu _)).continuousOn.mono
                (hinner x.1))).isBounded.subset (image_mono (hsub' x.1))⟩
      same_map := fun f x ↦ ⟨hJ f x.1 (half_pos hδ), fun w hw ↦ by
        have hw' : w ∈ (J (S.map f x.1) hδ).box :=
          hinner _ (hsub' _ (hJ f x.1 (half_pos hδ) ▸ hw))
        have hc' : c x.1 ∘ TopologicalSimplex.map f.unop = c (S.map f x.1) :=
          funext fun s ↦ (hmid f x.1 δ 1 0 s).symm
        have hK : (fun s ↦ K * (edgeParam x.2 s : ℝ)) ∘ TopologicalSimplex.map f.unop =
            fun s ↦ K * (edgeParam ((Δ[1] : SSet.{0}).map f x.2) s : ℝ) := by
          rw [edgeParam_map]
          rfl
        refine Eq.trans (raisedHeight_pullback (TopologicalSimplex.map f.unop) (c x.1)
          (D.value x.1).height (fun s ↦ K * (edgeParam x.2 s : ℝ)) w).symm ?_
        rw [hc', hK]
        exact raisedHeight_congr (hc (S.map f x.1)) (fun v hv ↦ (D.same_map f x.1).eqOn
          ((D.same_map f x.1).grid_eq ▸ hsub _ hv)) _ hw'⟩ }
  have h₂ : D₁.Joined (H.comp SSet.ι₀) := joined_of_refines fun z ↦
    ⟨fun i j s ↦ (hlo z i j s).1, fun i j s ↦ (hlo z i j s).2, fun w _ ↦ by
      change raisedHeight (c z) (D.value z).height
        (fun s ↦ K * edgeParam ((SSet.ι₀ : S ⟶ _).app _ z).2 s) w = (D.value z).height w
      rw [show (fun s ↦ K * (edgeParam ((SSet.ι₀ : S ⟶ _).app _ z).2 s : ℝ)) = fun _ ↦ 0 from
        funext fun s ↦ (congrArg (K * ·) (edgeParam_ι₀ z s)).trans (mul_zero K), raisedHeight_zero]⟩
  refine ⟨H.comp SSet.ι₁, .trans _ _ _ (.rel _ _ h₁) (.trans _ _ _ (.rel _ _ h₂)
    (.rel _ _ ⟨H, fun z ↦ .refl _, fun z ↦ .refl _⟩)), fun z ↦ ⟨fun i s ↦ ?_, fun w hw ↦ ?_⟩⟩
  · intro j j' hj
    change (J z (half_pos hδ) i).mid j s < (J z (half_pos hδ) i).mid j' s
    simp only [J, mid_centredGrid]
    exact (D.value z).strictMono_spreadMid hδ i s hj
  · have hw' := hsub' z hw
    change 0 < timeSlope 1 (raisedHeight (c z) (D.value z).height
      fun s ↦ K * edgeParam ((SSet.ι₁ : S ⟶ _).app _ z).2 s) w
    rw [timeSlope_one_raisedHeight (D₁.value z).isSheetHeight.smooth
      ((D.value z).continuous_spreadMid δ 1 0) (hc z) _ (hinner z hw')]
    refine mul_pos (Real.exp_pos _) (hrate _ z hδ (hstep _ z) w hw' _ ?_)
    exact ((congrArg (K * ·) (edgeParam_ι₁ z w.2)).trans (mul_one K)).ge

end HeightFamily

end CobordismProgram.Walls.Planar
