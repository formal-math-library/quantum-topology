/-
The front side of the walls of a complex.
-/
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.FieldTheoryResults.RTDefect.HalfBalls
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallChart

/-!
# The front side of the walls of a complex

Near a point of a wall the models at the vertices of its simplex agree on the side to which the
wall points, and an isomorphism of complexes keeps it.  So the walls of a complex have a set that
near them is their front side, in charts the half-space of a positive first coordinate.

## Main results

* `FieldTheoryResults.RTDefect.WallModel.exists_top_near`: top simplices of a wall are dense in it.
* `FieldTheoryResults.RTDefect.WallModel.agree_of_iso`: an isomorphism keeps the side.
* `FieldTheoryResults.RTDefect.frontSet`: the front side.
* `FieldTheoryResults.RTDefect.WallModel.eventually_mem_frontSet_iff`: it is the positive side of each model.
* `FieldTheoryResults.RTDefect.exists_chart_frontSet`: charts with the walls as hyperplanes.
* `FieldTheoryResults.RTDefect.eventually_mem_frontSet_iso`: isomorphisms carry front side to front side.
-/

open Finset Set Topology Filter

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c} {v : ℕ} {y : L 2}
  {la lb : L 3}

/-- Near a point every support contains that of the point. -/
theorem eventually_support_subset (x : P.Space) :
    ∀ᶠ w in 𝓝 x, P.support x.1 ⊆ P.support w.1 := by
  have h : ∀ p ∈ P.support x.1, ∀ᶠ w in 𝓝 x, w.1 p ≠ 0 := fun p hp =>
    (((continuous_apply p).comp continuous_subtype_val).continuousAt).eventually_ne
      ((ne_zero_iff_mem_support x p).2 hp)
  filter_upwards [(eventually_all_finset _).2 h] with w hw p hp
  exact (ne_zero_iff_mem_support w p).1 (hw p hp)

/-- A simplex that holds all nearby points of a hyperplane of a chart has enough vertices. -/
theorem lt_card_of_hyperplane {R : StratifiedComplex L c} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → R.Space} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hne : U.Nonempty) (hg : ContinuousOn g U) (hinj : InjOn g U) {ρ : Finset ℕ}
    (hρ : ∀ z ∈ U, R.support (g z).1 = ρ) : n < ρ.card := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  have hρf : ρ ∈ R.faces := hρ z₀ hz₀ ▸ (g z₀).2.2.2.1
  obtain ⟨q₀, hq₀⟩ := nonempty_of_mem_faces hρf
  by_contra hle
  set m := (ρ.erase q₀).card
  have hm : m < n := by
    have := card_erase_add_one hq₀
    omega
  let e : Fin n → ℕ := fun j => if h : (j : ℕ) < m then (ρ.erase q₀).orderEmbOfFin rfl ⟨j, h⟩ else 0
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    WithLp.toLp 2 fun j => if (j : ℕ) < m then (g z).1 (e j) else 0
  have hfc : ContinuousOn f U := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).comp_continuousOn
      (continuousOn_pi.2 fun j => ?_)
    by_cases h : (j : ℕ) < m
    · simp only [if_pos h]
      exact ((continuous_apply _).comp continuous_subtype_val).comp_continuousOn hg
    · simp only [if_neg h]
      exact continuousOn_const
  have hfi : InjOn f U := fun z hz z' hz' hzz => by
    have hcoord : ∀ p ∈ ρ.erase q₀, (g z).1 p = (g z').1 p := fun p hp => by
      obtain ⟨i, rfl⟩ : ∃ i, (ρ.erase q₀).orderEmbOfFin rfl i = p :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hp)
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨i, i.2.trans hm⟩) hzz
      have hi : (i : ℕ) < m := i.2
      simpa [f, e, hi] using this
    refine hinj hz hz' (Subtype.ext (funext fun p => ?_))
    by_cases hp : p ∈ ρ.erase q₀
    · exact hcoord p hp
    by_cases hpq : p = q₀
    · have h1 := sum_eq_one R (g z) (subset_vertexFinset hρf) (hρ z hz).le
      have h2 := sum_eq_one R (g z') (subset_vertexFinset hρf) (hρ z' hz').le
      rw [← add_sum_erase _ _ hq₀] at h1 h2
      rw [Finset.sum_congr rfl hcoord] at h1
      subst hpq
      linarith
    · have hpr : p ∉ ρ := fun h => hp (mem_erase.2 ⟨hpq, h⟩)
      rw [eq_zero_of_support_subset (g z) (hρ z hz).le hpr,
        eq_zero_of_support_subset (g z') (hρ z' hz').le hpr]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (Port.isOpen_image_of_continuousOn_injOn hU hfc hfi) _ (mem_image_of_mem f hz₀)
  obtain ⟨z, -, hz⟩ := hball (show f z₀ + (ε / 2) • EuclideanSpace.single (⟨m, hm⟩ : Fin n) (1 : ℝ)
      ∈ Metric.ball (f z₀) ε by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [abs_of_pos hε, hε])
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨m, hm⟩) hz
  simp [f] at this
  linarith

/-- The open star of a vertex is open. -/
theorem isOpen_star (v : ℕ) : IsOpen {w : P.Space | 0 < w.1 v} :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- Whether the vertex has a model of a wall. -/
def IsWallVertex (P : StratifiedComplex L c) (v : ℕ) : Prop :=
  ∃ y la lb, Nonempty (WallModel P v y la lb)

namespace WallModel

variable (M : WallModel P v y la lb)

/-- The first coordinate of the model. -/
def height (w : P.Space) : ℝ := M.coord w 0

theorem continuousOn_height : ContinuousOn M.height {w | 0 < w.1 v} :=
  (PiLp.continuous_apply 2 _ 0).comp_continuousOn M.continuousOn_coord

/-- In the open star the wall is where the height vanishes. -/
theorem height_eq_zero_iff {w : P.Space} (hw : 0 < w.1 v) :
    M.height w = 0 ↔ P.labelAt w = some ⟨2, y⟩ := by
  rcases M.labelAt_coord w hw with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact iff_of_true h h'
  · refine iff_of_false h.ne fun e => ?_
    rw [h'] at e
    simp at e
  · refine iff_of_false h.ne' fun e => ?_
    rw [h'] at e
    simp at e

include M in
/-- Arbitrarily close to a point of the wall are points whose simplices in two subdivisions are
top in the wall. -/
theorem exists_top_near {R : StratifiedComplex L c} (h : R.Space ≃ₜ P.Space)
    (hlab : ∀ z, P.labelAt (h z) = R.labelAt z) {x : P.Space} (hx : 0 < x.1 v)
    (hxy : P.labelAt x = some ⟨2, y⟩) {s : Set P.Space} (hs : s ∈ 𝓝 x) :
    ∃ p ∈ s, 0 < p.1 v ∧ P.support x.1 ⊆ P.support p.1 ∧ P.labelAt p = some ⟨2, y⟩ ∧
      (P.support p.1).card + c = 3 ∧ (R.support (h.symm p).1).card + c = 3 := by
  classical
  obtain ⟨O, hOs, hO, hxO⟩ := _root_.mem_nhds_iff.1
    (inter_mem hs ((eventually_support_subset x).and ((isOpen_star _).mem_nhds hx)))
  have hdim := M.dim_eq
  set N : P.Space → ℕ := fun p => (P.support p.1).card + (R.support (h.symm p).1).card
  have hbound : ∀ p, P.labelAt p = some ⟨2, y⟩ → N p ≤ 6 := fun p hp => by
    have h1 : (P.support p.1).card + c ≤ 2 + 1 := P.card_le hp
    have h2 : (R.support (h.symm p).1).card + c ≤ 2 + 1 := R.card_le (((hlab _).symm.trans (by rw [h.apply_symm_apply])).trans hp :
      R.labelAt (h.symm p) = _)
    simp only [N]
    omega
  have hfin : (N '' {p | p ∈ O ∧ P.labelAt p = some ⟨2, y⟩}).Finite :=
    (Set.finite_Iic 6).subset fun n ⟨p, hp, e⟩ => e ▸ hbound p hp.2
  obtain ⟨-, ⟨p, ⟨hpO, hpy⟩, rfl⟩, hn⟩ :=
    Set.exists_max_image _ id hfin ⟨N x, x, ⟨hxO, hxy⟩, rfl⟩
  have hmax : ∀ q, q ∈ O ∧ P.labelAt q = some ⟨2, y⟩ → N q ≤ N p := fun q hq =>
    hn _ ⟨q, hq, rfl⟩
  obtain ⟨hps, hpx, hpv⟩ := hOs hpO
  refine ⟨p, hps, hpv, hpx, hpy, ?_⟩
  have hpv' : 0 < p.1 v := hpv
  obtain ⟨φ, hsrc, hφ⟩ := M.exists_chart (half_pos hpv')
  have hpsrc : p ∈ φ.source := by
    rw [hsrc]; exact half_lt_self hpv'
  obtain ⟨W, hWsub, hW, hpW⟩ := _root_.mem_nhds_iff.1 (inter_mem (hO.mem_nhds hpO)
    ((eventually_support_subset p).and ((h.symm.continuous.continuousAt).eventually
      (eventually_support_subset (h.symm p)))))
  let ι : EuclideanSpace ℝ (Fin M.dim) → EuclideanSpace ℝ (Fin (M.dim + 1)) :=
    fun z => WithLp.toLp 2 (Fin.cons 0 fun j => z j)
  have hι : Continuous ι := (PiLp.continuous_toLp 2 fun _ : Fin (M.dim + 1) => ℝ).comp
    (continuous_pi fun i => by refine i.cases ?_ fun j => ?_ <;> simp <;> fun_prop)
  have hιi : Function.Injective ι := fun z z' e => by
    ext j
    simpa [ι] using congrArg (fun v : EuclideanSpace ℝ (Fin (M.dim + 1)) => v j.succ) e
  set U : Set (EuclideanSpace ℝ (Fin M.dim)) := ι ⁻¹' (φ.target ∩ φ.symm ⁻¹' W) with hUdef
  have hU : IsOpen U := (φ.isOpen_inter_preimage_symm hW).preimage hι
  have hp0 : φ p 0 = 0 := by
    rw [hφ]
    exact (M.height_eq_zero_iff hpv').2 hpy
  have hz₀ : WithLp.toLp 2 (fun j : Fin M.dim => φ p j.succ) ∈ U := by
    have e : ι (WithLp.toLp 2 fun j : Fin M.dim => φ p j.succ) = φ p := by
      ext i
      refine i.cases ?_ fun j => ?_ <;> simp [ι, hp0]
    rw [hUdef, Set.mem_preimage, e]
    exact ⟨φ.map_source hpsrc, by rw [Set.mem_preimage, φ.left_inv hpsrc]; exact hpW⟩
  have hwall : ∀ z ∈ U, P.labelAt (φ.symm (ι z)) = some ⟨2, y⟩ := fun z hz => by
    have hsr := φ.map_target hz.1
    rw [hsrc] at hsr
    refine (M.height_eq_zero_iff ((half_pos hpv').trans hsr)).1 ?_
    rw [height, ← hφ, φ.right_inv hz.1]
    simp [ι]
  have hsame : ∀ z ∈ U, P.support (φ.symm (ι z)).1 = P.support p.1 ∧
      R.support (h.symm (φ.symm (ι z))).1 = R.support (h.symm p).1 := fun z hz => by
    obtain ⟨hq, hq1, hq2⟩ := hWsub hz.2
    have hle := hmax _ ⟨hq, hwall z hz⟩
    have h1 := Finset.card_le_card hq1
    have h2 := Finset.card_le_card hq2
    simp only [N] at hle
    exact ⟨(eq_of_subset_of_card_le hq1 (by omega)).symm,
      (eq_of_subset_of_card_le hq2 (by omega)).symm⟩
  have hgc : ContinuousOn (φ.symm ∘ ι) U :=
    φ.continuousOn_symm.comp hι.continuousOn fun z hz => hz.1
  have hgi : InjOn (φ.symm ∘ ι) U := fun z hz z' hz' e =>
    hιi (φ.symm.injOn hz.1 hz'.1 e)
  have k1 := lt_card_of_hyperplane hU ⟨_, hz₀⟩ hgc hgi fun z hz => (hsame z hz).1
  have k2 := lt_card_of_hyperplane hU ⟨_, hz₀⟩ (h.symm.continuous.comp_continuousOn hgc)
    (fun z hz z' hz' e => hgi hz hz' (h.symm.injective e)) fun z hz => (hsame z hz).2
  have l1 : (P.support p.1).card + c ≤ 2 + 1 := P.card_le hpy
  have l2 : (R.support (h.symm p).1).card + c ≤ 2 + 1 := R.card_le (((hlab _).symm.trans (by rw [h.apply_symm_apply])).trans hpy :
    R.labelAt (h.symm p) = _)
  constructor <;> omega

/-- Off the wall near a point whose simplex is top in the wall the simplices have one vertex
more. -/
theorem exists_eq_insert {R : StratifiedComplex L c} {p w : R.Space} {z : L 3}
    (hpy : R.labelAt p = some ⟨2, y⟩) (hpc : (R.support p.1).card + c = 3)
    (hsub : R.support p.1 ⊆ R.support w.1) (hw : R.labelAt w = some ⟨3, z⟩) :
    ∃ d, d ∉ R.support p.1 ∧ R.support w.1 = insert d (R.support p.1) := by
  classical
  have hne : R.support w.1 ≠ R.support p.1 := fun e => by
    rw [labelAt, e] at hw
    rw [labelAt, hw] at hpy
    simp at hpy
  have h1 := R.card_le hw
  have h2 := Finset.card_lt_card (lt_of_le_of_ne hsub (Ne.symm hne) :
    R.support p.1 ⊂ R.support w.1)
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  obtain ⟨d, hd, hdp⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hsub (Ne.symm hne) :
    R.support p.1 ⊂ R.support w.1)
  refine ⟨d, hdp, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hd hsub) ?_).symm⟩
  rw [card_insert_of_notMem hdp]
  simp only at *
  omega

/-- **An isomorphism keeps the side**: near a point of a wall the heights of models at vertices of
its simplex and of that of its image are positive at the same points. -/
theorem agree_of_iso (hc : c ≤ 1) (e : Iso P Q) {u : ℕ} {y' : L 2} {la' lb' : L 3}
    (M' : WallModel Q u y' la' lb') {x : P.Space} (hx : 0 < x.1 v)
    (hxy : P.labelAt x = some ⟨2, y⟩) (hu : 0 < (e.toHomeomorph x).1 u) :
    Agree (fun w => M'.height (e.toHomeomorph w)) M.height x := by
  classical
  obtain rfl : y' = y := by
    rcases M'.labelAt_coord _ hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [e.labelAt_eq, hxy] at h <;> simp at h
    exact h.symm
  obtain ⟨R, g, g', C, HP, HQ⟩ := e.exists_linearCharts
  obtain ⟨φ, hsrc, hφ⟩ := M.exists_chart (half_pos hx)
  have hV : {w : P.Space | 0 < w.1 v ∧ 0 < (e.toHomeomorph w).1 u} ∈ 𝓝 x :=
    inter_mem ((isOpen_star _).mem_nhds hx)
      (e.toHomeomorph.continuous.continuousAt.preimage_mem_nhds ((isOpen_star _).mem_nhds hu))
  refine Agree.of_frequently (φ := φ) (g := M.height) (fun w _ => by rw [hφ]; rfl)
    (by rw [hsrc]; exact half_lt_self hx) hV
    (M'.continuousOn_height.comp e.toHomeomorph.continuous.continuousOn fun w hw => hw.2)
    (fun w hw hne h0 => hne ((M.height_eq_zero_iff hw.1).2
      ((e.labelAt_eq w).symm.trans ((M'.height_eq_zero_iff hw.2).1 h0)))) ?_
  rw [frequently_iff]
  intro s hs
  obtain ⟨p, ⟨hps, -, hpu⟩, hpv, -, hpy, hpc, hρc⟩ :=
    M.exists_top_near C HP.labelAt_eq hx hxy (inter_mem hs hV)
  refine ⟨p, hps, (M.height_eq_zero_iff hpv).2 hpy, ?_⟩
  set r := P.support p.1
  set ρ := R.support (C.symm p).1
  have hρy : R.label ρ = some ⟨2, y'⟩ := by
    have := HP.labelAt_eq (C.symm p)
    rwa [C.apply_symm_apply, hpy, eq_comm] at this
  have hr' : imageSimplex P g ρ = r := by rw [← HP.support_apply, C.apply_symm_apply]
  have hep : Q.support (e.toHomeomorph p).1 = imageSimplex Q g' ρ := by
    rw [← HQ.support_apply]
    simp
  have hQc : (Q.support (e.toHomeomorph p).1).card + c = 3 := by
    rw [hep, card_imageSimplex_of_top HQ hρy (by simpa using hρc)]
    exact hρc
  have hey : Q.labelAt (e.toHomeomorph p) = some ⟨2, y'⟩ := (e.labelAt_eq p).trans hpy
  have hvr : v ∈ r := (ne_zero_iff_mem_support p v).1 hpv.ne'
  have hur : u ∈ imageSimplex Q g' ρ := hep ▸ (ne_zero_iff_mem_support _ u).1 hpu.ne'
  filter_upwards [eventually_support_subset p,
    C.symm.continuous.continuousAt.eventually (eventually_support_subset (C.symm p)),
    e.toHomeomorph.continuous.continuousAt.eventually
      (eventually_support_subset (e.toHomeomorph p)),
    (isOpen_star _).mem_nhds hpv] with w hw1 hw2 hw3 hwv hne
  obtain ⟨z, hz⟩ : ∃ z, P.labelAt w = some ⟨3, z⟩ := by
    rcases M.labelAt_coord w hwv with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h hne
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨d, hd, hwd⟩ := exists_eq_insert hpy hpc hw1 hz
  have hzR : R.labelAt (C.symm w) = some ⟨3, z⟩ := by
    rw [← HP.labelAt_eq, C.apply_symm_apply, hz]
  obtain ⟨d₀, hd₀, hwd₀⟩ := exists_eq_insert hρy hρc hw2 hzR
  have hzQ : Q.labelAt (e.toHomeomorph w) = some ⟨3, z⟩ := (e.labelAt_eq w).trans hz
  obtain ⟨d', hd', hwd'⟩ := exists_eq_insert hey hQc hw3 hzQ
  have hT : imageSimplex P g (insert d₀ ρ) = insert d r := by
    rw [← hwd₀, ← HP.support_apply, C.apply_symm_apply, hwd]
  have hT' : imageSimplex Q g' (insert d₀ ρ) = insert d' (imageSimplex Q g' ρ) := by
    rw [← hwd₀, ← HQ.support_apply, ← hep, ← hwd']
    simp
  rw [hep] at hd' hwd'
  have hzl : R.label (insert d₀ ρ) = some ⟨3, z⟩ := hwd₀ ▸ hzR
  have k1 := M.coord_pos_iff hvr hpy hpc hc hd (z := z) (by rw [← hwd]; exact hz) hwd
  have k2 := M'.coord_pos_iff hur (by rw [← hep]; exact hey) (hep ▸ hQc) hc hd' (z := z) (by rw [← hwd']; exact hzQ) hwd'
  have hs1 := sideSign_eq_of_linearChart HP hρy (by simpa using hρc) hd₀ hzl
    (by simp; omega) (hr'.symm ▸ hd) (hr'.symm ▸ hT)
  have hs2 := sideSign_eq_of_linearChart HQ hρy (by simpa using hρc) hd₀ hzl
    (by simp; omega) hd' hT'
  rw [hr'] at hs1
  show 0 < M'.coord _ 0 ↔ 0 < M.coord w 0
  rw [k2, k1, hs2, hs1]

/-- Models at two vertices of one simplex of a wall see the same side. -/
theorem agree (hc : c ≤ 1) {u : ℕ} {y' : L 2} {la' lb' : L 3} (M' : WallModel P u y' la' lb')
    {x : P.Space} (hx : 0 < x.1 v) (hxy : P.labelAt x = some ⟨2, y⟩) (hu : 0 < x.1 u) :
    Agree M'.height M.height x :=
  M.agree_of_iso hc (Iso.refl P) M' hx hxy hu

end WallModel

/-- The model chosen at a wall vertex. -/
def theModel {u : ℕ} (h : IsWallVertex P u) :
    WallModel P u h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose :=
  h.choose_spec.choose_spec.choose_spec.some

/-- The front side of the walls: the points on the positive side at the heaviest of their wall
vertices. -/
def frontSet (P : StratifiedComplex L c) : Set P.Space :=
  {w | ∃ u, 0 < w.1 u ∧ (∀ u', IsWallVertex P u' → w.1 u' ≤ w.1 u) ∧
    ∃ h : IsWallVertex P u, 0 < (theModel h).height w}

/-- **The front side is the positive side of every model** near the wall. -/
theorem WallModel.eventually_mem_frontSet_iff (M : WallModel P v y la lb) (hc : c ≤ 1)
    {x : P.Space} (hx : 0 < x.1 v) (hxy : P.labelAt x = some ⟨2, y⟩) :
    ∀ᶠ w in 𝓝 x, w ∈ frontSet P ↔ 0 < M.height w := by
  classical
  set S := P.support x.1
  have hpos : ∀ u ∈ S, 0 < x.1 u := fun u hu =>
    (x.2.1 u).lt_of_ne' ((ne_zero_iff_mem_support x u).2 hu)
  have hy : ∀ u ∈ S, ∀ h : IsWallVertex P u, h.choose = y := fun u hu h => by
    rcases (theModel h).labelAt_coord x (hpos u hu) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;>
      rw [hxy] at e <;> simp at e
    exact e.symm
  have hsame : ∀ᶠ w in 𝓝 x, ∀ u ∈ S, ∀ h : IsWallVertex P u,
      M.height w ≠ 0 → (0 < (theModel h).height w ↔ 0 < M.height w) := by
    refine (eventually_all_finset _).2 fun u hu => ?_
    by_cases h : IsWallVertex P u
    · exact (M.agree hc (theModel h) hx hxy (hpos u hu)).mono fun w hw _ => hw
    · exact Eventually.of_forall fun w h' => absurd h' h
  have hsmall : ∀ᶠ w in 𝓝 x, 0 < w.1 v ∧ ∀ p ∈ P.vertexFinset, p ∉ S → w.1 p < w.1 v := by
    have h1 : ∀ p ∈ P.vertexFinset, ∀ᶠ w in 𝓝 x, p ∉ S → w.1 p < w.1 v := fun p _ => by
      by_cases hp : p ∈ S
      · exact Eventually.of_forall fun _ h => absurd hp h
      · have h0 : x.1 p = 0 := eq_zero_of_support_subset x subset_rfl hp
        have := (isOpen_lt ((continuous_apply p).comp continuous_subtype_val)
          ((continuous_apply v).comp continuous_subtype_val)).mem_nhds
            (show x ∈ {w : P.Space | w.1 p < w.1 v} by simpa [h0] using hx)
        filter_upwards [this] with w hw _ using hw
    have h0 : ∀ᶠ w in 𝓝 x, 0 < w.1 v := (isOpen_star v).mem_nhds hx
    exact h0.and ((eventually_all_finset _).2 h1)
  have hxv : IsWallVertex P v := ⟨y, la, lb, ⟨M⟩⟩
  filter_upwards [hsame, hsmall] with w hw ⟨hwv, hwS⟩
  constructor
  · rintro ⟨u, hu, hmax, hu', hM'⟩
    have huS : u ∈ S := by_contra fun h => by
      have := hwS u (subset_vertexFinset w.2.2.2.1 ((ne_zero_iff_mem_support w u).1 hu.ne')) h
      exact absurd (hmax v hxv) (not_le.2 this)
    refine (hw u huS hu' fun h0 => hM'.ne' (((theModel hu').height_eq_zero_iff hu).2 ?_)).1 hM'
    rw [hy u huS hu']
    exact (M.height_eq_zero_iff hwv).1 h0
  · intro hM
    obtain ⟨u, hu, hmax⟩ := (P.vertexFinset.filter fun u => IsWallVertex P u).exists_max_image
      (fun u => w.1 u) ⟨v, mem_filter.2 ⟨subset_vertexFinset x.2.2.2.1
        ((ne_zero_iff_mem_support x v).1 hx.ne'), hxv⟩⟩
    have hge : ∀ u', IsWallVertex P u' → w.1 u' ≤ w.1 u := fun u' hu' => by
      by_cases hm : u' ∈ P.vertexFinset
      · exact hmax u' (mem_filter.2 ⟨hm, hu'⟩)
      · rw [w.2.2.1 u' hm]
        exact w.2.1 u
    have huS : u ∈ S := by_contra fun h => not_lt.2 (hge v hxv) (hwS u (mem_filter.1 hu).1 h)
    exact ⟨u, hwv.trans_le (hge v hxv), hge, (mem_filter.1 hu).2,
      (hw u huS (mem_filter.1 hu).2 hM.ne').2 hM⟩

/-- A point of the front side is no point of a wall. -/
theorem notMem_frontSet {w : P.Space} {y : L 2} (h : P.labelAt w = some ⟨2, y⟩) :
    w ∉ frontSet P := by
  rintro ⟨u, hu, -, hu', hM'⟩
  rcases (theModel hu').labelAt_coord w hu with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h'⟩
  · exact hM'.ne' h'
  · exact lt_asymm hM' h'
  · rw [h] at h'
    simp at h'

/-- An isomorphism carries the front side to the front side near the walls. -/
theorem eventually_mem_frontSet_iso (hc : c ≤ 1) (e : Iso P Q) {x : P.Space}
    (hxy : P.labelAt x = some ⟨2, y⟩) (hP : ∃ v, 0 < x.1 v ∧ IsWallVertex P v)
    (hQ : ∃ u, 0 < (e.toHomeomorph x).1 u ∧ IsWallVertex Q u) :
    ∀ᶠ w in 𝓝 x, e.toHomeomorph w ∈ frontSet Q ↔ w ∈ frontSet P := by
  obtain ⟨v, hv, y₁, la, lb, ⟨M⟩⟩ := hP
  obtain ⟨u, hu, y₂, la', lb', ⟨M'⟩⟩ := hQ
  obtain rfl : y₁ = y := by
    rcases M.labelAt_coord x hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hxy] at h <;> simp at h
    exact h.symm
  obtain rfl : y₂ = y₁ := by
    rcases M'.labelAt_coord _ hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [e.labelAt_eq, hxy] at h <;> simp at h
    exact h.symm
  filter_upwards [M.eventually_mem_frontSet_iff hc hv hxy, M.agree_of_iso hc e M' hv hxy hu,
    e.toHomeomorph.continuous.continuousAt.eventually
      (M'.eventually_mem_frontSet_iff hc hu ((e.labelAt_eq x).trans hxy)),
    (isOpen_star _).mem_nhds hv,
    e.toHomeomorph.continuous.continuousAt.preimage_mem_nhds ((isOpen_star _).mem_nhds hu)]
    with w h1 h2 h3 hwv hwu
  rw [h1, h3]
  by_cases h0 : M.height w = 0
  · have : M'.height (e.toHomeomorph w) = 0 :=
      (M'.height_eq_zero_iff hwu).2 ((e.labelAt_eq w).trans ((M.height_eq_zero_iff hwv).1 h0))
    simp [h0, this]
  · exact h2 h0

/-- **Charts along the walls**: near a point of a wall with a wall vertex the complex is a
Euclidean space, the wall the hyperplane of vanishing first coordinate, its front side where that
coordinate is positive. -/
theorem exists_chart_frontSet (hc : c ≤ 1) {n : ℕ} [NeZero n] (hn : n + c = 3) {x : P.Space}
    (hxy : P.labelAt x = some ⟨2, y⟩) (hP : ∃ v, 0 < x.1 v ∧ IsWallVertex P v) :
    ∃ φ : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin n)), x ∈ φ.source ∧
      ∀ w ∈ φ.source, (P.labelAt w = some ⟨2, y⟩ ↔ φ w 0 = 0) ∧
        ((∃ y', P.labelAt w = some ⟨2, y'⟩) → P.labelAt w = some ⟨2, y⟩) ∧
        (0 < φ w 0 → w ∈ frontSet P) ∧ (φ w 0 < 0 → w ∉ frontSet P) := by
  obtain ⟨v, hv, y₁, la, lb, ⟨M⟩⟩ := hP
  obtain rfl : y₁ = y := by
    rcases M.labelAt_coord x hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hxy] at h <;> simp at h
    exact h.symm
  obtain rfl : n = M.dim + 1 := by have := M.dim_eq; omega
  obtain ⟨φ, hsrc, hφ⟩ := M.exists_chart (half_pos hv)
  obtain ⟨W, hWsub, hW, hxW⟩ := _root_.mem_nhds_iff.1 (M.eventually_mem_frontSet_iff hc hv hxy)
  refine ⟨φ.restrOpen W hW, ⟨by rw [hsrc]; exact half_lt_self hv, hxW⟩, fun w ⟨hw, hwW⟩ => ?_⟩
  rw [hsrc] at hw
  have hwv : 0 < w.1 v := (half_pos hv).trans hw
  have hh : φ.restrOpen W hW w 0 = M.height w := by
    show φ w 0 = _
    rw [hφ]
    rfl
  rw [hh]
  refine ⟨(M.height_eq_zero_iff hwv).symm, ?_, fun h => (hWsub hwW).2 h,
    fun h hw' => lt_asymm h ((hWsub hwW).1 hw')⟩
  rintro ⟨y', hy'⟩
  rcases M.labelAt_coord w hwv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hy'] at h <;> simp at h
  rw [hy', h]

end FieldTheoryResults.RTDefect
