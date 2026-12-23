/-
The regions on the torus of two families of the auxiliary quadruple.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxMeets
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses

/-!
# The torus regions of a pair

In the squeezed coordinates two families are two sets of parallel lines.  A cell that holds a
translate of the middle of the unit square reaches outside the cross, so it is joined to the
basepoint.  All cells of five of the six pairs are of this kind; of the auxiliary and the middle
family half of them are, and the others lie in the bands and hold the first label point.

## Main definitions

* `FloerAnalysis.Surgery.auxOuter`: the cells that reach outside.
* `FloerAnalysis.Surgery.TriangleFrame.auxMarked`: the marked points of a pair.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.base_mem_component_of_auxOuter`: they are joined to the
  basepoint.
* `FloerAnalysis.Surgery.TriangleFrame.exists_auxMarked_mem_component`: every point of the inner
  cross off a pair is joined to a marked point.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The integer part of the four forms at the middle of the unit square moved by `(i, k)`. -/
def auxMiddleLevel (a : Fin 4) (i k : ℤ) : ℤ :=
  ![i - k - 1, i, i + k, k] a

/-- The cell of the lines `a` and `b` at the middle of a translate of the square. -/
def auxOuterCell (a b : Fin 4) (i k : ℤ) : Set (ℝ × ℝ) :=
  {p | ∀ c, c = a ∨ c = b → auxAlong c * p.1 + auxAcross c * p.2 ∈
    Ioo (auxOffset c + auxMiddleLevel c i k) (auxOffset c + auxMiddleLevel c i k + 1)}

/-- The cells that reach outside. -/
def auxOuter (a b : Fin 4) : Set (ℝ × ℝ) :=
  {p | ∃ i k, p ∈ auxOuterCell a b i k}

/-- A form is linear. -/
theorem continuous_auxForm (a : Fin 4) :
    Continuous fun p : ℝ × ℝ => auxAlong a * p.1 + auxAcross a * p.2 := by
  fun_prop

/-- These cells are open. -/
theorem isOpen_auxOuter (a b : Fin 4) : IsOpen (auxOuter a b) := by
  have h : ∀ i k, IsOpen (auxOuterCell a b i k) := fun i k => by
    simp only [auxOuterCell, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun c => isOpen_iInter_of_finite fun _ =>
      isOpen_Ioo.preimage (continuous_auxForm c)
  rw [show auxOuter a b = ⋃ i, ⋃ k, auxOuterCell a b i k by ext; simp [auxOuter]]
  exact isOpen_iUnion fun i => isOpen_iUnion fun k => h i k

/-- A cell is convex. -/
theorem convex_auxOuterCell (a b : Fin 4) (i k : ℤ) : Convex ℝ (auxOuterCell a b i k) := by
  simp only [auxOuterCell, Set.ofPred_forall]
  exact convex_iInter fun c => convex_iInter fun _ => (convex_Ioo _ _).linear_preimage
    (auxAlong c • LinearMap.fst ℝ ℝ ℝ + auxAcross c • LinearMap.snd ℝ ℝ ℝ)

/-- A cell holds the middle of its square. -/
theorem middle_mem_auxOuterCell (a b : Fin 4) (i k : ℤ) {w : ℝ} (hw : w ∈ Ioo (3 / 8 : ℝ) (5 / 8)) :
    (w + i, w + k) ∈ auxOuterCell a b i k := by
  intro c _
  obtain ⟨h1, h2⟩ := hw
  fin_cases c <;> constructor <;>
    simp [auxAlong, auxAcross, auxOffset, auxMiddleLevel] <;> linarith

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ}

/-- The marked points of a pair: the basepoint, and for the auxiliary and the middle family also
the first label point. -/
def auxMarked (ε : ℝ) (a b : Fin 4) : Set S :=
  insert F.base {x | (a = 0 ∧ b = 2) ∧ x = F.labelPoint ε 0}

/-- The marked points are on the torus or the basepoint. -/
theorem auxMarked_subset (hε : 0 < ε) (hr : ε ≤ F.radius) (a b : Fin 4) :
    F.auxMarked ε a b ⊆ F.torus '' cross F.radius ∪ {F.base} := by
  rintro x (rfl | ⟨-, rfl⟩)
  · exact Or.inr rfl
  · exact Or.inl (mem_image_of_mem F.torus (squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_coord (p := labelCoord 0) (Or.inl rfl))))

variable (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
include hε hε' hε4 hr

/-- The outside of the inner bands and the inner cross is off every pair. -/
theorem outside_subset_auxOffCurves (a b : Fin 4) :
    ((⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2))ᶜ ⊆
      offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b) :=
  F.outside_subset_offCurves (abs_auxGraphs_lt hε hε4 a) (abs_auxGraphs_lt hε hε4 b)
    (F.range_auxFamilies_last_subset_half hε hε' (by linarith) hr a)
    (F.range_auxFamilies_last_subset_half hε hε' (by linarith) hr b)
    (F.circleSet_auxFamilies hε hε' a) (F.circleSet_auxFamilies hε hε' b)

/-- **The cells that reach outside** are joined to the basepoint. -/
theorem base_mem_component_of_auxOuter {a b : Fin 4} {p : ℝ × ℝ}
    (hp : squeezePair ε p ∈ cross F.radius) (hpj : p ∈ auxOuter a b) :
    F.base ∈ connectedComponentIn
      (offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b))
      (F.squeezedTorus ε p) := by
  set e := squeezeHomeo (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) hε hε'
  set G : ℝ × ℝ → ℝ × ℝ := fun z => (e.symm z.1, e.symm z.2) with hG
  have hGs : ∀ q, G (squeezePair ε q) = q := fun q =>
    Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  have hsG : ∀ z, squeezePair ε (G z) = z := fun z =>
    Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
  have hGc : Continuous G := (e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)
  refine F.base_mem_component_torus (F.outside_subset_auxOffCurves hε hε' hε4 hr a b)
    (Z := {z | G z ∉ auxOuter a b}) ?_ (fun z hz hzZ => ?_) (fun z hz => ?_) hp
    (fun h => h (by rw [hGs]; exact hpj))
  · exact ((isOpen_auxOuter a b).preimage hGc).isClosed_compl
  · obtain ⟨i, k, hik⟩ := not_not.1 hzZ
    show F.torus z ∈ (circleSet (F.auxFamilies hε hε' a) ∪ circleSet (F.auxFamilies hε hε' b))ᶜ
    rw [← hsG z] at hz ⊢
    have key : ∀ c, c = a ∨ c = b →
        F.squeezedTorus ε (G z) ∉ circleSet (F.auxFamilies hε hε' c) := fun c hc hm => by
      obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' (by linarith) hr hz c).1 hm
      exact ne_add_intCast_of_mem_Ioo _ (hik c hc) m hm
    rintro (h | h)
    exacts [key a (Or.inl rfl) h, key b (Or.inr rfl) h]
  · obtain ⟨i, k, hik⟩ := not_not.1 hz
    refine ⟨squeezePair ε '' auxOuterCell a b i k,
      (convex_auxOuterCell a b i k).isPreconnected.image _ contDiff_squeezePair.continuous.continuousOn,
      ⟨_, hik, hsG z⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ hn
      exact hn (by rw [hGs]; exact ⟨i, k, hq⟩)
    · obtain ⟨w, hw⟩ := surjective_squeeze (η := 1 / 8) (ε := ε) (by norm_num) (by norm_num) (1 / 2)
      have hw' : w ∈ Ioo (3 / 8 : ℝ) (5 / 8) := by
        have hmono := strictMono_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
        refine ⟨hmono.lt_iff_lt.1 ?_, hmono.lt_iff_lt.1 ?_⟩ <;> rw [hw,
          squeeze_eq (by norm_num) (by norm_num) (m := 0) ⟨by norm_num, by norm_num⟩]
        · rw [middleStep_eq_zero (by norm_num) (by norm_num)]
          push_cast
          linarith
        · rw [middleStep_eq_one (by norm_num) (by norm_num)]
          push_cast
          linarith
      refine ⟨_, mem_image_of_mem _ (middle_mem_auxOuterCell a b i k hw'), fun h => ?_⟩
      have hfar : ∀ n m : ℤ, F.radius / 2 ≤ |squeeze (1 / 8) ε (w + n) - m| := fun n m => by
        have := F.radius_pos
        have := F.radius_lt
        rw [squeeze_add_intCast, hw]
        rcases le_or_gt m n with h | h
        · have : (m : ℝ) ≤ n := by exact_mod_cast h
          exact le_trans (by linarith) (le_abs_self _)
        · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
          exact le_trans (by linarith) (neg_le_abs _)
      rcases mem_cross.1 h with ⟨m, hm⟩ | ⟨m, hm⟩
      exacts [(hfar i m).not_gt hm, (hfar k m).not_gt hm]

/-- **Every point of the inner cross off a pair** is joined to a marked point. -/
theorem exists_auxMarked_mem_component {a b : Fin 4} (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ cross (F.radius / 2))
    (hoff : F.torus z ∈
      offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)) :
    ∃ x ∈ F.auxMarked ε a b, x ∈ connectedComponentIn
      (offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b))
      (F.torus z) := by
  obtain ⟨p, rfl⟩ := exists_squeezePair_eq ε z
  have hp := F.cross_half_subset hz
  have hoff' : F.squeezedTorus ε p ∉
      circleSet (F.auxFamilies hε hε' a) ∪ circleSet (F.auxFamilies hε hε' b) := hoff
  set L : Fin 4 → ℤ := fun c => ⌊auxAlong c * p.1 + auxAcross c * p.2 - auxOffset c⌋
  have hL : ∀ c, c = a ∨ c = b → auxAlong c * p.1 + auxAcross c * p.2 ∈
      Ioo (auxOffset c + L c) (auxOffset c + L c + 1) := fun c hc => by
    have h1 := Int.floor_le (auxAlong c * p.1 + auxAcross c * p.2 - auxOffset c)
    have h2 := Int.lt_floor_add_one (auxAlong c * p.1 + auxAcross c * p.2 - auxOffset c)
    refine ⟨lt_of_le_of_ne (by linarith) fun e => hoff' ?_, by linarith⟩
    have := (F.squeezedTorus_mem_auxFamilies_iff hε hε' (by linarith) hr hp c).2 ⟨L c, e.symm⟩
    rcases hc with rfl | rfl
    exacts [Or.inl this, Or.inr this]
  have houter : ∀ i k, L a = auxMiddleLevel a i k → L b = auxMiddleLevel b i k →
      ∃ x ∈ F.auxMarked ε a b, x ∈ connectedComponentIn
        (offCurves (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b))
        (F.torus (squeezePair ε p)) := fun i k ea eb =>
    ⟨F.base, mem_insert _ _, F.base_mem_component_of_auxOuter hε hε' hε4 hr hp
      ⟨i, k, fun c hc => by
        rcases hc with rfl | rfl
        exacts [ea ▸ hL c (Or.inl rfl), eb ▸ hL c (Or.inr rfl)]⟩⟩
  fin_cases a <;> fin_cases b <;> simp at hab
  · refine houter (L 1) (L 1 - L 0 - 1) ?_ ?_ <;> simp [auxMiddleLevel]
    omega
  · obtain ⟨n, hn | hn⟩ := Int.even_or_odd' (L 0 + L 2)
    swap
    · refine houter (n + 1) (L 2 - n - 1) ?_ ?_ <;> simp [auxMiddleLevel]
      omega
    -- the cell in the bands holds a translate of the label point
    set i := n + 1
    set k := L 2 - n
    refine ⟨F.labelPoint ε 0, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
    set D : Set (ℝ × ℝ) := {q | auxAlong 0 * q.1 + auxAcross 0 * q.2 ∈
        Ioo (auxOffset 0 + L 0) (auxOffset 0 + L 0 + 1) ∧ auxAlong 2 * q.1 + auxAcross 2 * q.2 ∈
        Ioo (auxOffset 2 + L 2) (auxOffset 2 + L 2 + 1)} with hD
    have hDc : Convex ℝ D :=
      ((convex_Ioo _ _).linear_preimage
          (auxAlong 0 • LinearMap.fst ℝ ℝ ℝ + auxAcross 0 • LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Ioo _ _).linear_preimage
          (auxAlong 2 • LinearMap.fst ℝ ℝ ℝ + auxAcross 2 • LinearMap.snd ℝ ℝ ℝ))
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ : auxAlong 0 = 1 ∧ auxAcross 0 = -1 ∧ auxOffset 0 = 7 / 20 ∧
        auxAlong 2 = 1 ∧ auxAcross 2 = 1 ∧ auxOffset 2 = 3 / 10 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hk : (L 0 : ℝ) = i - k - 1 ∧ (L 2 : ℝ) = i + k - 1 := by
      constructor <;> norm_cast <;> omega
    have hband : ∀ q ∈ D, q ∈ TorusModel.bands (1 / 8) := by
      rintro ⟨u, v⟩ ⟨⟨a0, a1⟩, b0, b1⟩
      simp only [e₀, e₁, e₂, e₃, e₄, e₅, hk.1, hk.2] at a0 a1 b0 b1
      by_contra hq
      simp only [TorusModel.bands, mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hq
      have hu := hq.1 i
      have hv := hq.2 k
      cases abs_cases (u - (i : ℝ)) <;> cases abs_cases (v - (k : ℝ)) <;> linarith
    have hmem : (3 / 20 + (i : ℝ), 7 / 50 + (k : ℝ)) ∈ D := by
      simp only [hD, mem_ofPred_eq, e₀, e₁, e₂, e₃, e₄, e₅, hk.1, hk.2]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have hsub : F.squeezedTorus ε '' D ⊆
        offCurves (range ∘ F.auxFamilies hε hε' 0) (range ∘ F.auxFamilies hε hε' 2) := by
      rintro _ ⟨q, hq, rfl⟩
      show F.squeezedTorus ε q ∈
        (circleSet (F.auxFamilies hε hε' 0) ∪ circleSet (F.auxFamilies hε hε' 2))ᶜ
      have hq' := squeezePair_mem_cross hε (r := F.radius) (by linarith) (hband q hq)
      rintro (h | h)
      · obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' (by linarith) hr hq' 0).1 h
        exact ne_add_intCast_of_mem_Ioo _ hq.1 m hm
      · obtain ⟨m, hm⟩ := (F.squeezedTorus_mem_auxFamilies_iff hε hε' (by linarith) hr hq' 2).1 h
        exact ne_add_intCast_of_mem_Ioo _ hq.2 m hm
    refine (hDc.isPreconnected.image (F.squeezedTorus ε) fun q hq =>
      (F.squeezedTorus_pos hε hε' (squeezePair_mem_cross hε (by linarith) (hband q hq))).1
        |>.contMDiffAt.continuousAt.continuousWithinAt).subset_connectedComponentIn
      ⟨p, ⟨hL 0 (Or.inl rfl), hL 2 (Or.inr rfl)⟩, rfl⟩ hsub ⟨_, hmem, ?_⟩
    rw [labelPoint, labelCoord_values.1, ← F.squeezedTorus_periodic (ε := ε) (3 / 20, 7 / 50) i k]
  · refine houter (L 0 + L 3 + 1) (L 3) ?_ ?_ <;> simp [auxMiddleLevel]
    omega
  · refine houter (L 1) (L 2 - L 1) ?_ ?_ <;> simp [auxMiddleLevel]
  · refine houter (L 1) (L 3) ?_ ?_ <;> simp [auxMiddleLevel]
  · refine houter (L 2 - L 3) (L 3) ?_ ?_ <;> simp [auxMiddleLevel]

/-- **The second label point** is in the region of the basepoint of the auxiliary and the middle
family. -/
theorem base_mem_component_labelPoint_one :
    F.base ∈ connectedComponentIn
      (offCurves (range ∘ F.auxFamilies hε hε' 0) (range ∘ F.auxFamilies hε hε' 2))
      (F.labelPoint ε 1) := by
  refine F.base_mem_component_of_auxOuter hε hε' hε4 hr
    (squeezePair_mem_cross hε (by linarith) (mem_bands_of_coord (Or.inl rfl))) ⟨0, 0, fun a ha => ?_⟩
  rw [labelCoord_values.2.1]
  obtain ⟨e₀, e₁, e₂, e₃⟩ : auxAlong 2 = 1 ∧ auxAcross 2 = 1 ∧ auxOffset 2 = 3 / 10 ∧
      auxMiddleLevel 2 0 0 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rcases ha with rfl | rfl
  · constructor <;> norm_num [auxAlong, auxAcross, auxOffset, auxMiddleLevel]
  · rw [e₀, e₁, e₂, e₃]
    constructor <;> norm_num

end TriangleFrame

end FloerAnalysis.Surgery

end
