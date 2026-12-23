import Canon.CobordismProgram.BaseChange.Proofs.ThomMap
import Canon.CobordismProgram.Theta.Proofs.NormalTransport
import Canon.CobordismProgram.Theta.Proofs.StageEmbedding
import Canon.CobordismProgram.BaseChange.Proofs.SideHomotopy

/-!
# Moving families of points of Thom spaces along paths in the base

A lifting problem against the map of Thom spaces of a map of bases is solved after suspensions
when the points of the base of its short vectors are joined by paths to points of the source,
compatibly with the lift given on the boundary: the vectors are stretched by two, so that only the
short ones are left off the base point, and these are carried along the planes of the paths once
all these planes lie in the ambient space of the stage.

## Main results

* `CobordismProgram.MadsenTillmann.exists_normalVector`: carrying orthogonal vectors along paths.
* `CobordismProgram.MadsenTillmann.solvable_of_paths`: the lifting.
-/

open CategoryTheory Set Topology SequentialSpectrum CobordismProgram.StableGluing
  CobordismProgram.Submanifolds
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d))

/-- A vector orthogonal to the planes at the starts of paths in a stage is carried along the paths,
orthogonal to their planes and of the same length. -/
theorem exists_normalVector {K : Type} [PseudoMetricSpace K] [CompactSpace K] {n : ℕ}
    (D : C(K × I, X)) (hD : ∀ q, D q ∈ stage θ n) (v : C(K, EuclideanSpace ℝ (Fin n)))
    (hv : ∀ z, ∀ u ∈ (θ (D (z, 0))).1, ∑ i : Fin n, v z i * u i = 0) (hv' : ∀ z, ‖v z‖ ≤ 1) :
    ∃ w : C(K × I, EuclideanSpace ℝ (Fin n)),
      (∀ q, ∀ u ∈ (θ (D q)).1, ∑ i : Fin n, w q i * u i = 0) ∧ (∀ q, ‖w q‖ = ‖v q.1‖) ∧
        ∀ z, w (z, 0) = v z := by
  let R : C(K × I, RealGrassmannian d (EuclideanSpace ℝ (Fin n))) :=
    (planeMap θ _).comp ((stageValue θ n).comp
      ⟨fun q => ⟨D q, hD q⟩, D.continuous.subtype_mk _⟩)
  obtain ⟨w, hw, hn, hw₀, -⟩ := Theta.exists_normalTransport R v fun z =>
    planeMap_stageValue_apply θ n ⟨(D (z, 0), v z), hD (z, 0), hv z, hv' z⟩
  refine ⟨w, fun q => ?_, hn, hw₀⟩
  let z : NormalDisc (planeMap θ (EuclideanSpace ℝ (Fin n))) :=
    ⟨(stageValue θ n ⟨D q, hD q⟩, w q), hw q, (hn q).trans_le (hv' q.1)⟩
  obtain ⟨p, hp⟩ := (mem_range_stageNormalDisc (q := z)).2 ⟨hD q, rfl⟩
  have hx : p.1.1 = D q := congrArg (fun a => (a.1.1.1 : X × _).1) hp
  have hvec : p.1.2 = w q := congrArg (fun a => a.1.2) hp
  exact hx ▸ hvec ▸ p.2.2.1

/-- Two homotopies one after the other. -/
def joinHomotopy {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z] (A B : C(I × K, Z))
    (h : ∀ x, A (1, x) = B (0, x)) : C(I × K, Z) where
  toFun p := if (p.1 : ℝ) ≤ 1 / 2 then A (projIcc 0 1 zero_le_one (2 * p.1), p.2)
    else B (projIcc 0 1 zero_le_one (2 * p.1 - 1), p.2)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact A.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
    · exact B.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
    · rw [hp]
      norm_num
      exact h p.2

/-- The start of two homotopies one after the other. -/
theorem joinHomotopy_zero {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    (A B : C(I × K, Z)) (h : ∀ x, A (1, x) = B (0, x)) (x : K) :
    joinHomotopy A B h (0, x) = A (0, x) := by
  simp [joinHomotopy]

/-- The end of two homotopies one after the other. -/
theorem joinHomotopy_one {K Z : Type*} [TopologicalSpace K] [TopologicalSpace Z]
    (A B : C(I × K, Z)) (h : ∀ x, A (1, x) = B (0, x)) (x : K) :
    joinHomotopy A B h (1, x) = B (1, x) := by
  simp [joinHomotopy]
  norm_num

/-- A continuous family of vectors over a subset gives one in the part over it. -/
def partFamily {K : Type} [TopologicalSpace K] {j k : ℕ} {T : Set X} (g : K → Disc θ (j + k))
    (hg : Continuous g) (hT : ∀ z, (g z).1.1 ∈ T) : C(K, (partSpectrum θ j T).space k) :=
  (⟨fun z => ⟨ThomSpace.mk θ (g z), Or.inl (hT z)⟩,
    (continuous_quot_mk.comp (continuous_inl.comp hg)).subtype_mk _⟩ : C(K, part θ T (j + k)))

variable (f : C(Y, X)) {S : Set Y} {T : Set X} (hST : MapsTo f S T) (j : ℕ)

/-- The parameters of the short vectors of a family. -/
abbrev Short {m k : ℕ} (H : (Fin m → I) → (partSpectrum θ j T).space k) : Type :=
  {z : Fin m → I // radius θ (j + k) (H z).1 ≤ 1 / 2}

/-- The parameters of the short vectors on the boundary of the cube. -/
abbrev ShortSide {m k : ℕ} (H : (Fin m → I) → (partSpectrum θ j T).space k) : Type :=
  {z : Short θ j H // z.1 ∈ Cube.boundary (Fin m)}

variable {θ f j} {m k : ℕ}

/-- The point of the disc bundle of a short vector. -/
abbrev shortPoint (H : (Fin m → I) → (partSpectrum θ j T).space k) (z : Short θ j H) :
    Disc θ (j + k) :=
  openPoint θ (j + k) ⟨(H z.1).1, z.2.trans_lt one_half_lt_one⟩

/-- The lift of the short vectors on the boundary is short too. -/
theorem radius_lift {γ : (Fin m → I) → (partSpectrum (θ.comp f) j S).space k}
    {H : (Fin m → I) → (partSpectrum θ j T).space k}
    (hfac : ∀ x ∈ Cube.boundary (Fin m), Hom.app (partMap θ f j hST) k (γ x) = H x)
    {x : Fin m → I} (hx : x ∈ Cube.boundary (Fin m)) :
    radius (θ.comp f) (j + k) (γ x).1 = radius θ (j + k) (H x).1 :=
  (radius_thomMap θ f _).symm.trans (congrArg (fun z => radius θ (j + k) (Subtype.val z))
    (hfac x hx))

variable (θ j)

open Classical in
/-- **Lifting along paths.** A lifting problem against the map of the parts over subsets is solved
after suspensions when the points of the short vectors are joined, inside the target, to the
images of points of the source, along paths lifted on the boundary, and the planes of all these
paths lie over one `ℝ^M`. -/
theorem solvable_of_paths {M : ℕ} (N : ℕ) : ∀ (k m : ℕ)
    (γ : (Fin m → I) → (partSpectrum (θ.comp f) j S).space k)
    (H : (Fin m → I) → (partSpectrum θ j T).space k),
    ContinuousOn γ (Cube.boundary (Fin m)) → Continuous H →
    ∀ (hfac : ∀ x ∈ Cube.boundary (Fin m), Hom.app (partMap θ f j hST) k (γ x) = H x)
    (y : C(Short θ j H, Y)) (D : C(Short θ j H × I, X)) (ys : C(ShortSide θ j H × I, Y)),
    (∀ z, D (z, 0) = (shortPoint H z).1.1) → (∀ z, D (z, 1) = f (y z)) → (∀ z, y z ∈ S) →
    (∀ q, D q ∈ T) → (∀ q, D q ∈ stage θ M) →
    (∀ z : ShortSide θ j H, ys (z, 0) = (openPoint (θ.comp f) (j + k)
      ⟨(γ z.1.1).1, (radius_lift hST hfac z.2).trans_lt (z.1.2.trans_lt one_half_lt_one)⟩).1.1) →
    (∀ z, ys (z, 1) = y z.1) → (∀ q, f (ys q) = D (q.1.1, q.2)) → (∀ q, ys q ∈ S) →
    M ≤ j + k + N → Solvable (partMap θ f j hST) (fun _ => univ) k m γ H := by
  induction N with
  | zero =>
    intro k m γ H hγ hH hfac y D ys hD₀ hD₁ hy hDT hDM hys₀ hys₁ hfys hysS hM
    replace hDM : ∀ q, D q ∈ stage θ (j + k) := fun q => stage_mono θ (by omega) (hDM q)
    let r : (Fin m → I) → ℝ := fun z => radius θ (j + k) (H z).1
    have hr : Continuous r := (continuous_radius θ _).comp ((partVal θ j T k).continuous.comp hH)
    have : CompactSpace (Short θ j H) :=
      isCompact_iff_compactSpace.1 (isClosed_le hr continuous_const).isCompact
    have hp : Continuous (shortPoint H) :=
      (openPoint θ (j + k)).continuous.comp
        ((((partVal θ j T k).continuous.comp hH).comp continuous_subtype_val).subtype_mk _)
    have hpn : ∀ z, ‖(shortPoint H z).1.2‖ = r z.1 := fun z => norm_openPoint _
    obtain ⟨w, hw, hwn, hw₀⟩ := exists_normalVector θ D hDM
      ⟨fun z => (2 : ℝ) • (shortPoint H z).1.2,
        ((continuous_snd.comp (continuous_subtype_val.comp hp))).const_smul (2 : ℝ)⟩
      (fun z u hu => by
        have h := (shortPoint H z).2.2.1 u (hD₀ z ▸ hu)
        simp only [ContinuousMap.coe_mk, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          h, mul_zero])
      fun z => by
        simp only [ContinuousMap.coe_mk, norm_smul, hpn, Real.norm_two]
        linarith [z.2]
    have hwle : ∀ q, ‖w q‖ = 2 * r q.1.1 := fun q => by
      rw [hwn]
      simp only [ContinuousMap.coe_mk, norm_smul, hpn, Real.norm_two]
    have hw1 : ∀ q, ‖w q‖ ≤ 1 := fun q => by rw [hwle]; linarith [q.1.2]
    have hhalf : ∀ q, r q.1.1 = 1 / 2 → ‖w q‖ = 1 := fun q h => by rw [hwle, h]; norm_num
    let bS : (partSpectrum (θ.comp f) j S).space k := (partSpectrum (θ.comp f) j S).base k
    let bT : (partSpectrum θ j T).space k := (partSpectrum θ j T).base k
    -- the end
    let endDisc : Short θ j H → Disc (θ.comp f) (j + k) := fun z =>
      ⟨(y z, w (z, 1)), show f (y z) ∈ stage θ (j + k) from hD₁ z ▸ hDM (z, 1),
        fun u hu => hw (z, 1) u ((hD₁ z).symm ▸ hu), hw1 _⟩
    obtain ⟨g, hg, hgb⟩ := exists_glue hr (1 / 2)
      (partFamily (θ.comp f) endDisc ((y.continuous.prodMk
        (w.continuous.comp (Continuous.prodMk_left 1))).subtype_mk _) hy :
        C({z // r z ≤ 1 / 2}, (partSpectrum (θ.comp f) j S).space k)) bS
      fun z h => Subtype.ext (ThomSpace.mk_eq_base _ (hhalf (z, 1) h))
    -- the paths
    let pathDisc : Short θ j H × I → Disc θ (j + k) := fun q =>
      ⟨(D q, w q), hDM q, hw q, hw1 q⟩
    have hpath : Continuous pathDisc := (D.continuous.prodMk w.continuous).subtype_mk _
    obtain ⟨Φ, hΦ, hΦb⟩ := exists_glue (K := I × (Fin m → I)) (hr.comp continuous_snd) (1 / 2)
      (partFamily θ (K := {q : I × (Fin m → I) // (r ∘ Prod.snd) q ≤ 1 / 2})
        (fun q => pathDisc (⟨q.1.2, q.2⟩, q.1.1))
        (hpath.comp
          (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_fst.comp continuous_subtype_val))) fun _ => hDT _) bT
      fun q h => Subtype.ext (ThomSpace.mk_eq_base _ (hhalf (⟨q.1.2, q.2⟩, q.1.1) h))
    -- the paths on the boundary
    let sidePt : {q : I × Cube.boundary (Fin m) // r q.2.1 ≤ 1 / 2} → ShortSide θ j H × I :=
      fun q => (⟨⟨q.1.2.1, q.2⟩, q.1.2.2⟩, q.1.1)
    have hsidePt : Continuous sidePt :=
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _).prodMk (continuous_fst.comp continuous_subtype_val)
    let sideDisc : ShortSide θ j H × I → Disc (θ.comp f) (j + k) := fun q =>
      ⟨(ys q, w (q.1.1, q.2)), show f (ys q) ∈ stage θ (j + k) from hfys q ▸ hDM _,
        fun u hu => hw (q.1.1, q.2) u ((hfys q) ▸ hu), hw1 _⟩
    have hsideDisc : Continuous sideDisc :=
      (ys.continuous.prodMk (w.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
    obtain ⟨side, hside, hsideb⟩ := exists_glue (K := I × Cube.boundary (Fin m))
      (hr.comp (continuous_subtype_val.comp continuous_snd)) (1 / 2)
      (partFamily (θ.comp f) (fun q => sideDisc (sidePt q)) (hsideDisc.comp hsidePt)
        fun _ => hysS _) bS
      fun q h => Subtype.ext (ThomSpace.mk_eq_base _ (hhalf ((sidePt q).1.1, (sidePt q).2) h))
    -- stretching
    let l : I → {l : ℝ // 1 ≤ l} := fun t => ⟨1 + t, le_add_of_nonneg_right t.2.1⟩
    have hl : Continuous l := (continuous_const.add continuous_subtype_val).subtype_mk _
    let A : C(I × (Fin m → I), (partSpectrum θ j T).space k) :=
      ⟨fun p => ⟨stretch θ (l p.1, (H p.2).1), stretch_mem_part θ _ (H p.2).2⟩,
        ((continuous_stretch θ).comp ((hl.comp continuous_fst).prodMk
          ((partVal θ j T k).continuous.comp (hH.comp continuous_snd)))).subtype_mk _⟩
    let As : C(I × Cube.boundary (Fin m), (partSpectrum (θ.comp f) j S).space k) :=
      ⟨fun p => ⟨stretch (θ.comp f) (l p.1, (γ p.2.1).1), stretch_mem_part _ _ (γ p.2.1).2⟩,
        ((continuous_stretch (θ.comp f)).comp ((hl.comp continuous_fst).prodMk
          ((partVal (θ.comp f) j S k).continuous.comp
            ((continuousOn_iff_continuous_domRestrict.1 hγ).comp
            continuous_snd)))).subtype_mk _⟩
    have hl1 : l 1 = ⟨2, one_le_two⟩ := Subtype.ext (by show (1 : ℝ) + 1 = 2; norm_num)
    have hA : ∀ x, A (1, x) = Φ (0, x) := fun x => by
      refine Subtype.ext ?_
      change stretch θ (l 1, (H x).1) = _
      rw [hl1]
      by_cases hx : r x ≤ 1 / 2
      · rw [hΦ ⟨(0, x), hx⟩]
        conv_lhs => rw [← mk_openPoint ⟨(H x).1, hx.trans_lt one_half_lt_one⟩]
        refine congrArg (ThomSpace.mk θ) (Subtype.ext (Prod.ext ?_ ?_))
        · exact (hD₀ ⟨x, hx⟩).symm
        · refine Eq.trans ?_ (hw₀ ⟨x, hx⟩).symm
          show stretchFactor 2 ‖(shortPoint H ⟨x, hx⟩).1.2‖ • _ = _
          rw [stretchFactor, hpn, max_eq_left (by linarith), div_one]
          rfl
      · rw [hΦb (0, x) (le_of_not_ge hx)]
        exact stretch_two_eq_base (le_of_not_ge hx)
    have hAs : ∀ x, As (1, x) = side (0, x) := fun x => by
      refine Subtype.ext ?_
      change stretch (θ.comp f) (l 1, (γ x.1).1) = _
      have hrx := radius_lift hST hfac x.2
      rw [hl1]
      by_cases hx : r x.1 ≤ 1 / 2
      · rw [hside ⟨(0, x), hx⟩]
        conv_lhs => rw [← mk_openPoint ⟨(γ x.1).1, hrx.trans_lt (hx.trans_lt one_half_lt_one)⟩]
        refine congrArg (ThomSpace.mk _) (Subtype.ext (Prod.ext ?_ ?_))
        · exact (hys₀ ⟨⟨x.1, hx⟩, x.2⟩).symm
        · refine Eq.trans ?_ (hw₀ ⟨x.1, hx⟩).symm
          have hvec : (openPoint (θ.comp f) (j + k)
              ⟨(γ x.1).1, hrx.trans_lt (hx.trans_lt one_half_lt_one)⟩).1.2 =
              (shortPoint H ⟨x.1, hx⟩).1.2 := by
            refine congrArg (fun q : Disc θ (j + k) => q.1.2) ((openPoint_thomMap (θ := θ) f
              ⟨(γ x.1).1, hrx.trans_lt (hx.trans_lt one_half_lt_one)⟩).symm.trans
                (congrArg (openPoint θ (j + k)) (Subtype.ext ?_)))
            show thomMap θ f (j + k) (γ x.1).1 = (H x.1).1
            exact congrArg (fun v => Subtype.val v) (hfac x.1 x.2)
          show stretchFactor 2 ‖(openPoint (θ.comp f) (j + k)
            ⟨(γ x.1).1, hrx.trans_lt (hx.trans_lt one_half_lt_one)⟩).1.2‖ •
              (openPoint (θ.comp f) (j + k)
                ⟨(γ x.1).1, hrx.trans_lt (hx.trans_lt one_half_lt_one)⟩).1.2 = _
          rw [hvec, stretchFactor, hpn, max_eq_left (by linarith), div_one]
          rfl
      · rw [hsideb (0, x) (le_of_not_ge hx)]
        exact stretch_two_eq_base ((le_of_not_ge hx).trans hrx.ge)
    refine solvable_of_homotopy _ (joinHomotopy A Φ hA) (fun x => ?_) g (fun x => ?_)
      (joinHomotopy As side hAs) (fun x => ?_) (fun x => ?_) fun p => ?_
    · rw [joinHomotopy_zero]
      exact Subtype.ext ((congrArg (fun s => stretch θ (s, (H x).1))
        (Subtype.ext (by simp [l] : ((l 0 : {l : ℝ // 1 ≤ l}) : ℝ) = 1))).trans (stretch_one θ _))
    · rw [joinHomotopy_one]
      by_cases hx : r x ≤ 1 / 2
      · rw [hΦ ⟨(1, x), hx⟩, hg ⟨x, hx⟩]
        exact Subtype.ext (congrArg (ThomSpace.mk θ)
          (Subtype.ext (Prod.ext (hD₁ ⟨x, hx⟩).symm rfl)))
      · rw [hΦb (1, x) (le_of_not_ge hx), hgb x (le_of_not_ge hx)]
        exact (partMap θ f j hST).app_base k
    · rw [joinHomotopy_zero]
      exact Subtype.ext ((congrArg (fun s => stretch (θ.comp f) (s, (γ x.1).1))
        (Subtype.ext (by simp [l] : ((l 0 : {l : ℝ // 1 ≤ l}) : ℝ) = 1))).trans (stretch_one _ _))
    · rw [joinHomotopy_one]
      by_cases hx : r x.1 ≤ 1 / 2
      · rw [hside ⟨(1, x), hx⟩, hg ⟨x.1, hx⟩]
        exact Subtype.ext (congrArg (ThomSpace.mk _)
          (Subtype.ext (Prod.ext (hys₁ ⟨⟨x.1, hx⟩, x.2⟩) rfl)))
      · rw [hsideb (1, x) (le_of_not_ge hx), hgb x.1 (le_of_not_ge hx)]
    · obtain ⟨t, x⟩ := p
      simp only [joinHomotopy, ContinuousMap.coe_mk]
      split_ifs with ht
      · refine Subtype.ext ?_
        exact (thomMap_stretch θ f _ _).trans
          (congrArg (fun z => stretch θ (_, z)) (congrArg Subtype.val (hfac x.1 x.2)))
      · generalize projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = u
        by_cases hx : r x.1 ≤ 1 / 2
        · rw [hside ⟨(u, x), hx⟩, hΦ ⟨(u, x.1), hx⟩]
          exact Subtype.ext (congrArg (ThomSpace.mk θ)
            (Subtype.ext (Prod.ext (hfys (⟨⟨x.1, hx⟩, x.2⟩, u)) rfl)))
        · rw [hsideb (u, x) (le_of_not_ge hx), hΦb (u, x.1) (le_of_not_ge hx)]
          exact (partMap θ f j hST).app_base k
  | succ N ih =>
    intro k m γ H hγ hH hfac y D ys hD₀ hD₁ hy hDT hDM hys₀ hys₁ hfys hysS hM
    refine .suspended ?_
    let tail : (Fin (m + 1) → I) → Fin m → I := fun z i => z i.succ
    have htail : Continuous tail := continuous_pi fun i => continuous_apply i.succ
    have hγ' : ContinuousOn (suspend γ) (Cube.boundary (Fin (m + 1))) :=
      suspendSet_boundary (m := m) ▸ continuousOn_suspend (isClosed_cubeBoundary m) hγ
    have hH' : Continuous (suspend H) := ((partSpectrum θ j T).structMap k).continuous.comp
      ((continuous_apply 0).prodMk (hH.comp htail))
    have hfac' : ∀ z ∈ Cube.boundary (Fin (m + 1)),
        Hom.app (partMap θ f j hST) (k + 1) (suspend γ z) = suspend H z := fun z hz => by
      rw [app_suspend]
      rw [← suspendSet_boundary] at hz
      rcases hz with h | h | h
      · exact (suspend_end _ (Or.inl h)).trans (suspend_end _ (Or.inl h)).symm
      · exact (suspend_end _ (Or.inr h)).trans (suspend_end _ (Or.inr h)).symm
      · exact congrArg (fun v => (partSpectrum θ j T).structMap k (z 0, v)) (hfac _ h)
    have hshort : ∀ z : Short θ j (suspend H),
        radius θ (j + k) (H (tail z.1)).1 ≤ 1 / 2 := fun z =>
      (openPoint_structFun (z.1 0) (H (tail z.1)).1
        (z.2.trans_lt one_half_lt_one)).choose_spec.1.trans z.2
    have hbd : ∀ z : ShortSide θ j (suspend H), tail z.1.1 ∈ Cube.boundary (Fin m) := fun z => by
      have hz : z.1.1 ∈ suspendSet (Cube.boundary (Fin m)) :=
        (suspendSet_boundary (m := m)).symm ▸ z.2
      rcases hz with h | h | h
      · exact absurd z.1.2 (by
          rw [suspend_end H (Or.inl h)]; exact not_le.2 one_half_lt_one)
      · exact absurd z.1.2 (by
          rw [suspend_end H (Or.inr h)]; exact not_le.2 one_half_lt_one)
      · exact h
    let π₀ : C(Short θ j (suspend H), Short θ j H) :=
      ⟨fun z => ⟨tail z.1, hshort z⟩, (htail.comp continuous_subtype_val).subtype_mk _⟩
    let π₁ : C(ShortSide θ j (suspend H), ShortSide θ j H) :=
      ⟨fun z => ⟨π₀ z.1, hbd z⟩, (π₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ih (k + 1) (m + 1) (suspend γ) (suspend H) hγ' hH' hfac' (y.comp π₀)
      (D.comp (π₀.prodMap (ContinuousMap.id I))) (ys.comp (π₁.prodMap (ContinuousMap.id I)))
      (fun z => ?_) (fun z => hD₁ _) (fun z => hy _) (fun q => hDT _) (fun q => hDM _)
      (fun z => ?_) (fun z => hys₁ _) (fun q => hfys _) (fun q => hysS _) (by omega)
    · exact (hD₀ (π₀ z)).trans (openPoint_structFun (z.1 0) (H (tail z.1)).1
        (z.2.trans_lt one_half_lt_one)).choose_spec.2.symm
    · exact (hys₀ (π₁ z)).trans (openPoint_structFun (z.1.1 0) (γ (tail z.1.1)).1
        ((radius_lift hST hfac' z.2).trans_lt
          (z.1.2.trans_lt one_half_lt_one))).choose_spec.2.symm

end CobordismProgram.MadsenTillmann
