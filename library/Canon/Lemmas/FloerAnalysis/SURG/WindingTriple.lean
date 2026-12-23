/-
The triple diagrams of a winding frame.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame

/-!
# The triple diagrams of a winding frame

The lower circles, the winding family and the cores form a triple diagram with either of the two
basepoints.  Its pair of the lower circles and the cores is the diagram of the knot with that
basepoint, and that of the lower circles and the winding family the diagram of the surgery, in
which the two basepoints lie in one region.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.tripleAt`: the triple with the basepoint at a height of
  the middle radius.
* `FloerAnalysis.Surgery.WindingFrame.tripleW`, `tripleZ`: the two triples.
* `FloerAnalysis.Surgery.WindingFrame.theta`: the distinguished point of the winding family and
  the cores.
* `FloerAnalysis.Surgery.WindingFrame.coreGrading`: the level of the knot's generators.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isPreconnected_winding`: the winding family does not
  disconnect the surface.
* `FloerAnalysis.Surgery.WindingFrame.mem_connectedComponentIn_zPoint`: the two basepoints lie in
  one region of the lower circles and the winding family.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Winding does not disconnect: the winding family is the image of the translates with the
longitude under the twist. -/
theorem isPreconnected_winding [T2Space S] (F : WindingFrame S d) (a b : ℕ) :
    IsPreconnected (circleSet (F.winding a b))ᶜ := by
  set e := (F.isBand F.μ).shiftDiffeomorph
    (isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b) with he
  have hcoe : ⇑e = bandShift (F.band F.μ) (windingShift (1 / 2) (1 / 4) a b) := rfl
  have hw : ∀ j, F.winding a b j = e ∘ F.longFamily j := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [winding_self, longFamily, update_self, hcoe]
      rfl
    · refine funext fun u => ?_
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      have hl : F.longFamily j (Circle.exp s) = F.band j (s, translateHeight s) := by
        rw [longFamily, update_of_ne hj]
        exact Manifold.circleDescent_exp
          ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
      rw [comp_apply, hcoe, F.winding_exp a b hj, hl, bandShift_of_notMem]
      exact fun p hp h => hj (F.band_disjoint j F.μ _ p
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp h.symm)
  have himg : circleSet (F.winding a b) = e '' circleSet F.longFamily := by
    simp only [circleSet, image_iUnion, hw, range_comp]
  rw [himg, ← image_compl_eq (f := ⇑e) e.bijective]
  exact F.long_isPreconnected.image _ e.continuous.continuousOn

/-- The two basepoints lie in one region of the lower circles and the winding family. -/
theorem mem_connectedComponentIn_zPoint (F : WindingFrame S d) (a b : ℕ) :
    F.wPoint ∈
      connectedComponentIn (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ F.zPoint := by
  set seg : Set S := (fun t => F.band F.μ (F.s₀, t)) '' Icc (-(1 / 4) : ℝ) (1 / 4)
  have hseg : IsPreconnected seg := isPreconnected_Icc.image _
    ((F.isBand _).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hsub : seg ⊆ (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ h
    have ht' : |t| ≤ 1 / 4 := abs_le.2 ht
    exact h.elim (F.notMem_lower (ht'.trans_lt (by norm_num))) (F.notMem_winding a b ht')
  exact hseg.subset_connectedComponentIn ⟨1 / 4, by norm_num, rfl⟩ hsub ⟨-(1 / 4), by norm_num, rfl⟩

/-- The angles of the distinguished common point of the winding family and the cores: the middle
of the band of the meridian and the angle `π` in the other bands. -/
def thetaAngle (F : WindingFrame S d) (j : Fin d) : ℝ :=
  if j = F.μ then 0 else π

/-- The distinguished common point `Θ` of the tori of the winding family and of the cores. -/
def theta (F : WindingFrame S d) (a b : ℕ) : SymmetricProductSpace S d :=
  SymmetricProductSpace.mk fun j => F.winding a b j (Circle.exp (F.thetaAngle j))

/-- The distinguished point is on both tori. -/
theorem theta_mem (F : WindingFrame S d) (a b : ℕ) :
    F.theta a b ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core) := by
  refine ⟨⟨_, fun j => mem_range_self _, rfl⟩, ⟨_, fun j => ?_, rfl⟩⟩
  simp only [comp_apply, thetaAngle]
  split_ifs with h
  · subst h
    refine ⟨Circle.exp (F.s₀ + windingShift (1 / 2) (1 / 4) a b 0), ?_⟩
    rw [F.core_exp, winding_self,
      F.isRadius.windingCurve_exp (F.isBand _) a b (θ := 0) (by norm_num)]
  · refine ⟨Circle.exp π, ?_⟩
    rw [F.core_exp, F.winding_exp a b h]
    simp [translateHeight]

/-- The Alexander level of a point of the torus of the cores, read by the lifts `Hb` of the map
along the cores. -/
def coreGrading (F : WindingFrame S d) (Hb : Fin d → ℝ → ℝ) (v : SymmetricProductSpace S d) : ℤ :=
  -baseTurns F.s₀ F.μ Hb (torusParam F.core v)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (F : WindingFrame S d)

/-- The triple diagram with the basepoint at the height `t ≠ 0` of the middle radius. -/
def tripleAt (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0) : MultiDiagram 3 where
  two_le := by norm_num
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := F.μ.pos
  Surface := S
  isOfType := F.isOfType
  curve := ![F.lower, F.winding a b, F.core]
  w := fun _ => F.band F.μ (F.s₀, t)
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, F.isSmoothEmbedding_winding a b, F.isSmoothEmbedding_core]
  curve_disjoint := by
    intro i
    fin_cases i
    exacts [F.lower_disjoint, (F.isCurveFamily_winding a b).disjoint,
      F.isCurveFamily_core.disjoint]
  transverse := by
    have hflip : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
      fun h => by
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        exact fun h' => h (by linarith)
    intro i j hij m m' s u he
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, F.crosses_lower_winding a b m m' s u he,
      F.crosses_lower_core m m' s u he, hflip (F.crosses_lower_winding a b m' m u s he.symm),
      absurd rfl hij, F.crosses_winding_core a b m m' s u he,
      hflip (F.crosses_lower_core m' m u s he.symm),
      hflip (F.crosses_winding_core a b m' m u s he.symm), absurd rfl hij]
  no_triple_point := by
    intro i j l hij hjl hil m m' m''
    have key : ∀ m m' m'' x, x ∈ range (F.lower m) → x ∈ range (F.winding a b m') →
        x ∉ range (F.core m'') := by
      rintro m m' m'' x ⟨s, rfl⟩ ⟨u, hu⟩ ⟨v, hv⟩
      exact F.notMem_three a b (hu.trans hv.symm) hv.symm
    refine eq_empty_of_forall_notMem fun x hx => ?_
    fin_cases i <;> fin_cases j <;> fin_cases l
    all_goals first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | exact key _ _ _ x hx.1.1 hx.1.2 hx.2
      | exact key _ _ _ x hx.1.1 hx.2 hx.1.2
      | exact key _ _ _ x hx.1.2 hx.1.1 hx.2
      | exact key _ _ _ x hx.1.2 hx.2 hx.1.1
      | exact key _ _ _ x hx.2 hx.1.1 hx.1.2
      | exact key _ _ _ x hx.2 hx.1.2 hx.1.1
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => by
    fin_cases i
    exacts [F.notMem_lower (ht.trans_lt (by norm_num)), F.notMem_winding a b ht,
      F.notMem_core (ht.trans_lt (by norm_num)) h0]
  component := by
    intro i p hp
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hw : ∀ C : Set S, IsPreconnected Cᶜ → p ∉ C → F.band F.μ (F.s₀, t) ∉ C →
        F.band F.μ (F.s₀, t) ∈ connectedComponentIn Cᶜ p := fun C hC hp hq =>
      hC.subset_connectedComponentIn hp subset_rfl hq
    fin_cases i
    exacts [hw _ F.lower_isPreconnected hp (F.notMem_lower (ht.trans_lt (by norm_num))),
      hw _ (F.isPreconnected_winding a b) hp (F.notMem_winding a b ht),
      hw _ F.core_isPreconnected hp (F.notMem_core (ht.trans_lt (by norm_num)) h0)]

/-- The triple with the basepoint `w`. -/
abbrev tripleW (a b : ℕ) : MultiDiagram 3 :=
  F.tripleAt a b (t := -(1 / 4)) (by norm_num) (by norm_num)

/-- The triple with the basepoint `z`. -/
abbrev tripleZ (a b : ℕ) : MultiDiagram 3 :=
  F.tripleAt a b (t := 1 / 4) (by norm_num) (by norm_num)

end WindingFrame

end FloerAnalysis.Surgery
