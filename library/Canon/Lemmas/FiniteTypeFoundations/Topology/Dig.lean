/-
Digging along a bottom-top tangle gives a cobordism which it presents.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleSwap
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior

/-!
# Every bottom-top tangle presents a cobordism

The exterior of the tangle is the cobordism: its bottom is the evident parametrisation of the dug
bottom face, and its top is that of the dug top face composed with the homeomorphism exchanging
meridian and parallel of each handle.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.presents_of_faceMaps`: the criterion.
* `FiniteTypeFoundations.BottomTopTangle.exists_presents`.
-/

open Set Topology TopManifold
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

/-- The point of the top or bottom face under a point of a standard surface. -/
def faceUnder {n : ℕ} (top : Bool) (x : standardSurface n) : modelSurface 0 0 :=
  facePoint top ((x : Space) 0) ((x : Space) 1)

theorem continuous_faceUnder {n : ℕ} (top : Bool) : Continuous (faceUnder (n := n) top) :=
  (continuous_facePoint top).comp
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val))

theorem coe_faceUnder {n : ℕ} (top : Bool) (x : standardSurface n) :
    (faceUnder top x : Space) = !₂[(x : Space) 0, (x : Space) 1, faceHeight top] :=
  coe_facePoint top (abs_le.1 x.2.1) (abs_le.1 x.2.2.1)

/-- The point of a face over the point of disc coordinate `w` of a foot of handle `j`, the foot
at the parameter `0` of the handle or that at `1`. -/
def footFacePoint {n : ℕ} (top : Bool) (j : Fin n) (atLeft : Bool) (w : ℂ) : modelSurface 0 0 :=
  facePoint top (handlePoint j ((if atLeft then -1 else 1) * (1 / 4 + w.im / 12)) 0 0 0)
    (-(w.re / 12))

theorem endPoint_inl {g f : ℕ} (j : Fin g) (e : Bool) (w : ℂ) :
    endPoint (f := f) (.inl j) e w = footFacePoint true j (!e) w := by
  have : ((g : ℝ) + 1) ≠ 0 := by positivity
  simp only [endPoint, footFacePoint, ArcIndex.isTop, ArcIndex.endX, ArcIndex.rightEnd,
    ArcIndex.footWidth, pairPoint, handlePoint]
  congr 1
  cases e <;> simp <;> field_simp <;> ring

theorem endPoint_inr {g f : ℕ} (j : Fin f) (e : Bool) (w : ℂ) :
    endPoint (g := g) (.inr j) e w = footFacePoint false j e w := by
  have : ((f : ℝ) + 1) ≠ 0 := by positivity
  simp only [endPoint, footFacePoint, ArcIndex.isTop, ArcIndex.endX, ArcIndex.rightEnd,
    ArcIndex.footWidth, pairPoint, handlePoint]
  congr 1
  cases e <;> simp <;> field_simp <;> ring

theorem coe_footFacePoint {n : ℕ} (top : Bool) (j : Fin n) (l : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (footFacePoint top j l w : Space) = handlePoint j ((if l then -1 else 1) * (1 / 4 + w.im / 12))
      (-(w.re / 12)) (faceHeight top) := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have hX : |(if l then -1 else 1) * (1 / 4 + w.im / 12)| ≤ 1 := by
    cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [abs_le] <;> constructor <;> linarith
  rw [footFacePoint, coe_facePoint top (abs_le.1 (abs_handlePoint_zero_le j hX 0 0))
    ⟨by linarith, by linarith⟩]
  rfl

/-- A point of the square within the tube of handle `j` is over one of its open feet. -/
theorem exists_foot_of_coreDistSq_lt {n : ℕ} (j : Fin n) {x y : ℝ}
    (h : coreDistSq n j !₂[x, y, 0] < (1 / 12) ^ 2) :
    ∃ (l : Bool) (w : ℂ), ‖w‖ < 1 ∧
      handlePoint j ((if l then -1 else 1) * (1 / 4 + w.im / 12)) (-(w.re / 12)) 0 =
        !₂[x, y, 0] := by
  set X := handleCoord n j !₂[x, y, 0] with hXdef
  have h' : (|X| - 1 / 4) ^ 2 + y ^ 2 < (1 / 12) ^ 2 := by
    rw [coreDistSq] at h
    simpa [Real.sqrt_sq_eq_abs, ← hXdef] using h
  refine ⟨decide (X < 0), ⟨-(12 * y), 12 * (|X| - 1 / 4)⟩, ?_, ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_lt' one_pos]
    nlinarith
  · refine Eq.trans ?_ (handlePoint_handleCoord j !₂[x, y, 0])
    rw [← hXdef]
    congr 1
    · by_cases hX : X < 0
      · simp [hX, abs_of_neg hX]
      · simp [hX, abs_of_nonneg (not_lt.1 hX)]
    · simp
      ring

namespace BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- A parameter on a side as one of the tube. -/
def sideParam (t : I) (ζ : Circle) : TubeDomain :=
  TubeDomain.of t ζ (by rw [Circle.norm_coe]; norm_num)

theorem tube_end (a : ArcIndex g f) (e : Bool) (w : Metric.closedBall (0 : ℂ) 2) :
    T.tube a (if e then 1 else 0, w) = T.param (endPoint a e w) := by
  cases e
  · exact T.tube_zero a w
  · exact T.tube_one a w

/-- A point of the boundary in an open tube is one of an open foot. -/
theorem exists_endPoint_of_notMem {q : modelSurface 0 0} (h : T.param q ∉ T.exterior) :
    ∃ (a : ArcIndex g f) (e : Bool) (w : Metric.closedBall (0 : ℂ) 2),
      ‖(w : ℂ)‖ < 1 ∧ q = endPoint a e w := by
  obtain ⟨a, ⟨t, w⟩, hw, hy⟩ := mem_iUnion.1 (not_not.1 h)
  have hb : T.tube a (t, w) ∈ boundary 3 T.carrier := by
    show _ ∈ manifoldBoundary 3 T.carrier
    rw [hy, ← T.range_param]; exact mem_range_self q
  rcases (T.tube_mem_boundary_iff a (t, w)).1 hb with h0 | h0
  · exact ⟨a, false, w, hw, T.isEmbedding_param.injective (hy.symm.trans
      (by rw [show t = 0 from h0]; exact T.tube_zero a w))⟩
  · exact ⟨a, true, w, hw, T.isEmbedding_param.injective (hy.symm.trans
      (by rw [show t = 1 from h0]; exact T.tube_one a w))⟩

theorem side_mem_exterior (p : sideFaces) : T.side p ∈ T.exterior := by
  by_contra hc
  obtain ⟨a, e, w, hw, hq⟩ := T.exists_endPoint_of_notMem hc
  have key : ∀ {n : ℕ} (j : Fin n) (top l : Bool), modelSide 0 0 p = footFacePoint top j l w →
      False := by
    intro n j top l h
    have h' : (p : Space) = _ := (congrArg Subtype.val h).trans
      (coe_footFacePoint top j l (by linarith))
    have hi := abs_lt.1 ((Complex.abs_im_le_norm (w : ℂ)).trans_lt hw)
    have hr := abs_lt.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_lt hw)
    have h1 : |(p : Space) 1| < 1 := by
      rw [h']; show |-((w : ℂ).re / 12)| < 1
      rw [abs_lt]; constructor <;> linarith
    have h0 : |(p : Space) 0| < 1 := by
      refine abs_zero_lt_one (i := j) ?_
      rw [h', handleCoord_handlePoint, sub_self, add_zero]
      cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [abs_lt] <;> constructor <;> linarith
    exact (max_lt h0 h1).ne p.2.1
  rcases a with j | j
  · exact key j true (!e) (hq.trans (endPoint_inl j e w))
  · exact key j false e (hq.trans (endPoint_inr j e w))

/-- The arcs `a` of the face `top`, numbered as the handles and run by `τ` along them. -/
structure IsFaceArcs {n : ℕ} (T : BottomTopTangle g f) (top : Bool) (a : Fin n → ArcIndex g f)
    (τ : I ≃ₜ I) : Prop where
  injective : Function.Injective a
  isTop : ∀ j, ArcIndex.isTop (a j) = top
  exists_eq : ∀ b, ArcIndex.isTop b = top → ∃ j, b = a j
  tube_eq : ∀ (j : Fin n) (l : Bool) (w : Metric.closedBall (0 : ℂ) 2),
    T.tube (a j) (τ (if l then 1 else 0), w) = T.param (footFacePoint top j l w)
  ends : ∀ t, (τ t = 0 ∨ τ t = 1) → t = 0 ∨ t = 1

/-- A foot seen on the flat part of the surface. -/
theorem faceUnder_handleTube {n : ℕ} (top : Bool) (j : Fin n) (l : Bool) (ζ : Circle) :
    faceUnder top (handleTube n (j, if l then 1 else 0, ζ)) = footFacePoint top j l ζ := by
  show facePoint top (tubePoint j _ ζ 0) (tubePoint j _ ζ 1) = facePoint top _ _
  congr 1
  cases l <;> simp [tubePoint, handlePoint]

/-- A flat point is not over an open foot of its surface. -/
theorem one_le_norm_of_footFacePoint {n : ℕ} {top top' : Bool} (x : standardSurface n)
    (hx : x ∈ flatPart n) {j : Fin n} {l : Bool} {w : ℂ} (hw : ‖w‖ ≤ 2)
    (h : faceUnder top x = footFacePoint top' j l w) : 1 ≤ ‖w‖ := by
  have h' : !₂[(x : Space) 0, (x : Space) 1, faceHeight top] = _ :=
    (coe_faceUnder top x).symm.trans ((congrArg Subtype.val h).trans
      (coe_footFacePoint top' j l hw))
  have h0 : (x : Space) 0 = _ := (congrArg (fun q : Space => q 0) h' :)
  have h1 : (x : Space) 1 = -(w.re / 12) := (congrArg (fun q : Space => q 1) h' :)
  have hX : handleCoord n j x = (if l then -1 else 1) * (1 / 4 + w.im / 12) := by
    rw [show handleCoord n j (x : Space) = handleCoord n j (handlePoint j
      ((if l then -1 else 1) * (1 / 4 + w.im / 12)) (-(w.re / 12)) (faceHeight top')) by
        simp only [handleCoord]; rw [h0], handleCoord_handlePoint, sub_self, add_zero]
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have habs : |handleCoord n j x| = 1 / 4 + w.im / 12 := by
    rw [hX]; cases l <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, abs_neg] <;>
      exact abs_of_nonneg (by linarith)
  have hfoot : (1 / 12 : ℝ) ^ 2 ≤ coreDistSq n j x := by
    rcases x.2.2.2.2 with ⟨-, hh⟩ | ⟨k, hk⟩
    · exact hh j
    · rcases eq_or_ne k j with rfl | hne
      · exact hk.ge
      · exact absurd hk (lt_coreDistSq_of_ne hne (by rw [habs]; linarith)).ne'
  rw [coreDistSq, show (x : Space) 2 = 0 from hx, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq_eq_abs, habs, h1] at hfoot
  have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg w]

theorem faceUnder_apply_two {n : ℕ} (top : Bool) (x : standardSurface n) :
    (faceUnder top x : Space) 2 = faceHeight top :=
  facePoint_apply_two top _ _

theorem eq_of_faceHeight_eq {top top' : Bool} (h : faceHeight top = faceHeight top') : top = top' := by
  cases top <;> cases top' <;> first | rfl | (norm_num [faceHeight] at h)

/-- A flat point of the surface of a face is in the exterior. -/
theorem IsFaceArcs.faceUnder_mem_exterior {n : ℕ} {top : Bool} {a : Fin n → ArcIndex g f}
    {τ : I ≃ₜ I} (h : T.IsFaceArcs top a τ) (x : standardSurface n) (hx : x ∈ flatPart n) :
    T.param (faceUnder top x) ∈ T.exterior := by
  by_contra hc
  obtain ⟨b, e, w, hw, hq⟩ := T.exists_endPoint_of_notMem hc
  have htop : ArcIndex.isTop b = top := by
    have := congrArg (fun q : modelSurface 0 0 => (q : Space) 2) hq
    simp only [faceUnder_apply_two, endPoint, facePoint_apply_two] at this
    exact (eq_of_faceHeight_eq this).symm
  obtain ⟨j, rfl⟩ := h.exists_eq b htop
  have hq' : T.param (faceUnder top x) = T.tube (a j) (if e then 1 else 0, w) := by
    rw [hq, T.tube_end]
  obtain ⟨s, hs⟩ := τ.surjective (if e then 1 else 0)
  obtain ⟨l, rfl⟩ : ∃ l : Bool, s = if l then 1 else 0 := by
    rcases h.ends s (by rw [hs]; cases e <;> simp) with r | r
    · exact ⟨false, r⟩
    · exact ⟨true, r⟩
  rw [← hs, h.tube_eq] at hq'
  exact (lt_irrefl (1 : ℝ)) ((one_le_norm_of_footFacePoint x hx (by linarith)
    (T.isEmbedding_param.injective hq')).trans_lt hw)

/-- **The dug face is parametrised by the surface.** -/
theorem IsFaceArcs.exists_map {n : ℕ} {top : Bool} {a : Fin n → ArcIndex g f}
    {τ : I ≃ₜ I} (h : T.IsFaceArcs top a τ) :
    ∃ D : C(standardSurface n, T.exterior), Function.Injective D ∧
      (∀ x ∈ flatPart n, (D x : T.carrier) = T.param (faceUnder top x)) ∧
      (∀ j t ζ, (D (handleTube n (j, t, ζ)) : T.carrier) = T.tube (a j) (sideParam (τ t) ζ)) ∧
      (∀ x q, (D x : T.carrier) = T.param q → x ∈ flatPart n ∧ q = faceUnder top x) ∧
      range (fun x => (D x : T.carrier)) = T.dugFace top := by
  let u : Fin n × I × Circle → T.carrier := fun p => T.tube (a p.1) (sideParam (τ p.2.1) p.2.2)
  have hu : Continuous u := continuous_prod_of_discrete_left.2 fun j => (T.tube (a j)).continuous.comp
    ((τ.continuous.comp continuous_fst).prodMk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_snd) _))
  have hend : ∀ (j : Fin n) (l : Bool) (ζ : Circle), u (j, if l then 1 else 0, ζ) =
      T.param (faceUnder top (handleTube n (j, if l then 1 else 0, ζ))) := fun j l ζ => by
    rw [faceUnder_handleTube]
    exact h.tube_eq j l ⟨ζ, by rw [mem_closedBall_zero_iff, Circle.norm_coe]; norm_num⟩
  obtain ⟨D, hD, hDf⟩ := exists_map_standardSurface (v := T.param ∘ faceUnder top)
    (T.param.continuous.comp (continuous_faceUnder top)).continuousOn hu fun ⟨j, t, ζ⟩ hp => by
    rcases (handleTube_mem_flatPart_iff j t ζ).1 hp with rfl | rfl
    · exact hend j false ζ
    · exact hend j true ζ
  have hmem : ∀ x, D x ∈ T.exterior := fun x => by
    rcases (range_handleTube_union_flatPart n).symm.subset (mem_univ x) with ⟨p, rfl⟩ | hx
    · rw [hD]; exact T.tube_mem_exterior _ _ (Circle.norm_coe _).ge
    · rw [hDf x hx]; exact h.faceUnder_mem_exterior T x hx
  have hread : ∀ x q, D x = T.param q → x ∈ flatPart n ∧ q = faceUnder top x := fun x q e => by
    have hx : x ∈ flatPart n := by
      rcases (range_handleTube_union_flatPart n).symm.subset (mem_univ x) with ⟨⟨j, t, ζ⟩, rfl⟩ | hx
      · rw [hD] at e
        have hb : u (j, t, ζ) ∈ boundary 3 T.carrier := by
          show _ ∈ manifoldBoundary 3 T.carrier
          rw [e, ← T.range_param]; exact mem_range_self q
        exact (handleTube_mem_flatPart_iff j t ζ).2
          (h.ends t ((T.tube_mem_boundary_iff _ _).1 hb))
      · exact hx
    exact ⟨hx, T.isEmbedding_param.injective (e.symm.trans (hDf x hx))⟩
  refine ⟨⟨fun x => ⟨D x, hmem x⟩, D.continuous.subtype_mk _⟩, fun x y e => ?_, hDf,
    fun j t ζ => hD (j, t, ζ), hread, ?_⟩
  · have e' : D x = D y := congrArg Subtype.val e
    have flat : ∀ x y, x ∈ flatPart n → D x = D y → x = y := fun x y hx e => by
      obtain ⟨hy, hq⟩ := hread y _ (e.symm.trans (hDf x hx))
      have hc := congrArg Subtype.val hq
      rw [coe_faceUnder, coe_faceUnder] at hc
      refine Subtype.ext (eq_iff_coord.2 ⟨(congrArg (fun q : Space => q 0) hc :),
        (congrArg (fun q : Space => q 1) hc :), hx.trans hy.symm⟩)
    by_cases hx : x ∈ flatPart n
    · exact flat x y hx e'
    by_cases hy : y ∈ flatPart n
    · exact (flat y x hy e'.symm).symm
    obtain ⟨⟨j, t, ζ⟩, rfl⟩ := ((range_handleTube_union_flatPart n).symm.subset
      (mem_univ x)).resolve_right hx
    obtain ⟨⟨k, s, η⟩, rfl⟩ := ((range_handleTube_union_flatPart n).symm.subset
      (mem_univ y)).resolve_right hy
    rw [hD, hD] at e'
    obtain ⟨ea, ep⟩ := Prod.mk.inj (T.isEmbedding_tube.injective
      (a₁ := (a j, sideParam (τ t) ζ)) (a₂ := (a k, sideParam (τ s) η)) e')
    obtain rfl := h.injective ea
    obtain ⟨et, ew⟩ := Prod.mk.inj ep
    obtain rfl := τ.injective et
    rw [show ζ = η from Circle.ext (congrArg Subtype.val ew :)]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      rcases (range_handleTube_union_flatPart n).symm.subset (mem_univ x) with ⟨p, rfl⟩ | hx
      · exact Or.inr (mem_iUnion₂.2 ⟨a p.1, h.isTop _, _, Circle.norm_coe p.2.2, (hD p).symm⟩)
      · exact Or.inl ⟨⟨_, faceUnder_apply_two top x, (hDf x hx).symm⟩, hmem x⟩
    · rintro (⟨⟨q, hq, rfl⟩, hqE⟩ | hy)
      · have hqc : (q : Space) 2 = faceHeight top := hq
        have habs : |(q : Space) 0| ≤ 1 ∧ |(q : Space) 1| ≤ 1 := by
          rcases modelSurface_cases' q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
          · obtain ⟨c0, c1, -⟩ := coe_modelTop (f := 0) x
            rw [c0, c1]; exact ⟨x.2.1, x.2.2.1⟩
          · exact ⟨(le_max_left _ _).trans y.2.1.le, (le_max_right _ _).trans y.2.1.le⟩
          · obtain ⟨c0, c1, -⟩ := coe_modelBottom (g := 0) x
            rw [c0, c1]; exact ⟨x.2.1, x.2.2.1⟩
        have hout : ∀ j : Fin n, (1 / 12 : ℝ) ^ 2 ≤
            coreDistSq n j !₂[(q : Space) 0, (q : Space) 1, 0] := by
          intro j
          by_contra hc
          obtain ⟨l, w, hw, he⟩ := exists_foot_of_coreDistSq_lt j (not_le.1 hc)
          let wB : Metric.closedBall (0 : ℂ) 2 := ⟨w, by rw [mem_closedBall_zero_iff]; linarith⟩
          have hq' : q = footFacePoint top j l wB := by
            refine Subtype.ext ?_
            rw [coe_footFacePoint top j l (by linarith [show ‖(wB : ℂ)‖ < 1 from hw])]
            obtain ⟨e0, e1, -⟩ := eq_iff_coord.1 he
            exact eq_iff_coord.2 ⟨e0.symm, e1.symm, hqc⟩
          rw [hq', ← h.tube_eq] at hqE
          exact absurd ((T.tube_mem_exterior_iff _ _).1 hqE) (not_le.2 hw)
        refine ⟨⟨!₂[(q : Space) 0, (q : Space) 1, 0], habs.1, habs.2, le_refl _, Or.inl ⟨rfl, hout⟩⟩, ?_⟩
        refine (hDf _ rfl).trans (congrArg T.param (Subtype.ext ?_))
        rw [coe_faceUnder]
        exact eq_iff_coord.2 ⟨rfl, rfl, hqc.symm⟩
      · obtain ⟨b, hb, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨j, rfl⟩ := h.exists_eq b hb
        refine ⟨handleTube n (j, τ.symm t, ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw⟩), ?_⟩
        refine (hD _).trans ?_
        simp [u, sideParam, TubeDomain.of]

/-- Based loops homotopic in the surface give loops homotopic within the dug face. -/
theorem homotopicWithin_of_homotopic {n : ℕ} {D : C(standardSurface n, T.exterior)} {S : Set T.carrier}
    (hD : ∀ x, (D x : T.carrier) ∈ S) {x : standardSurface n} {P R : Path x x}
    (h : P.Homotopic R) {γ₀ γ₁ : I → T.carrier} {y : T.carrier} (hy : (D x : T.carrier) = y)
    (h₀ : ∀ s, γ₀ s = D (P s)) (h₁ : ∀ s, γ₁ s = D (R s)) : HomotopicWithin S y γ₀ γ₁ := by
  obtain ⟨F⟩ := h
  refine ⟨⟨fun p => (D (F p) : T.carrier), by fun_prop⟩, fun s => ?_, fun s => ?_,
    fun t => ⟨?_, ?_⟩, fun p => hD _⟩
  · show (D (F (0, s)) : T.carrier) = _
    rw [F.apply_zero, h₀]
    rfl
  · show (D (F (1, s)) : T.carrier) = _
    rw [F.apply_one, h₁]
    rfl
  · show (D (F (t, 0)) : T.carrier) = _
    rw [F.source, hy]
  · show (D (F (t, 1)) : T.carrier) = _
    rw [F.target, hy]

/-- The top components, run backwards. -/
theorem isFaceArcs_top : T.IsFaceArcs true Sum.inl unitInterval.symmHomeomorph := by
  refine ⟨Sum.inl_injective, fun _ => rfl, ?_, fun j l w => ?_, ?_⟩
  · rintro (j | j) h
    · exact ⟨j, rfl⟩
    · simp [ArcIndex.isTop] at h
  · cases l
    · rw [show unitInterval.symmHomeomorph (if false = true then (1 : I) else 0) = 1 by
        simp [unitInterval.symmHomeomorph], T.tube_one, endPoint_inl]
      rfl
    · rw [show unitInterval.symmHomeomorph (if true = true then (1 : I) else 0) = 0 by
        simp [unitInterval.symmHomeomorph], T.tube_zero, endPoint_inl]
      rfl
  · intro t ht
    simpa [unitInterval.symmHomeomorph, or_comm] using ht

/-- The bottom components. -/
theorem isFaceArcs_bottom : T.IsFaceArcs false Sum.inr (Homeomorph.refl I) := by
  refine ⟨Sum.inr_injective, fun _ => rfl, ?_, fun j l w => ?_, fun t h => h⟩
  · rintro (j | j) h
    · simp [ArcIndex.isTop] at h
    · exact ⟨j, rfl⟩
  · cases l
    · exact (T.tube_zero _ w).trans (congrArg T.param (endPoint_inr j false w))
    · exact (T.tube_one _ w).trans (congrArg T.param (endPoint_inr j true w))

/-- **Criterion of presentation**: the exterior is embedded with its bottom the evident one and
its top the parametrised dug face composed with a homeomorphism exchanging the based loops. -/
theorem presents_of_faceMaps (M : Cobordism g f) (j : C(M.carrier, T.carrier)) (hj : IsEmbedding j)
    (hr : range j = T.exterior) (hside : ∀ p, j (M.side p) = T.side p)
    {H : standardSurface g ≃ₜ standardSurface g}
    (hHbase : H (surfaceBasepoint g) = surfaceBasepoint g)
    (hloops : ∀ i : Fin g,
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (alphaLoop i s)) → P.Homotopic
            (((footApproach i false).trans (handleParallel i).symm).trans
              (footApproach i true).symm)) ∧
        (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
          (∀ s, P s = H (betaLoop i s)) → P.Homotopic
            (((footApproach i true).trans (footCircleRight i)).trans
              (footApproach i true).symm)))
    (htf : ∀ x ∈ flatPart g, j (M.top (H.symm x)) = T.param (faceUnder true x))
    (htt : ∀ k t ζ, j (M.top (H.symm (handleTube g (k, t, ζ)))) =
      T.tube (.inl k) (sideParam (σ t) ζ))
    (hbf : ∀ x ∈ flatPart f, j (M.bottom x) = T.param (faceUnder false x))
    (hbt : ∀ k t ζ, j (M.bottom (handleTube f (k, t, ζ))) = T.tube (.inr k) (sideParam t ζ)) :
    T.Presents M := by
  obtain ⟨Dt, -, hDtf, hDtt, -, hDtR⟩ := T.isFaceArcs_top.exists_map T
  have htop : ∀ x, j (M.top x) = Dt (H x) := fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, x = H.symm y := ⟨H x, (H.symm_apply_apply x).symm⟩
    rw [H.apply_symm_apply]
    rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ y) with ⟨⟨k, t, ζ⟩, rfl⟩ | hy
    · rw [htt, hDtt]; rfl
    · rw [htf y hy, hDtf y hy]
  refine ⟨j, hj, hr, hside, fun q q' e => ?_, fun i t θ q e => ?_, ?_, fun i => ?_⟩
  · have h2 : (q : Space) 2 = 0 := by
      rcases q'.2.2.2.2 with ⟨h, -⟩ | ⟨k, -⟩
      · rwa [← e]
      · exact k.elim0
    show j (M.bottom q) = T.param (modelBottom 0 0 q')
    rw [hbf q h2]
    refine congrArg T.param (Subtype.ext ?_)
    rw [coe_faceUnder]
    obtain ⟨c0, c1, c2⟩ := coe_modelBottom (g := 0) q'
    refine eq_iff_coord.2 ⟨?_, ?_, ?_⟩
    · rw [c0, e]; rfl
    · rw [c1, e]; rfl
    · rw [c2, e, h2, zero_sub]; rfl
  · show j (M.bottom q) = _
    have hq : q = handleTube f (i, t, Circle.exp θ) := by
      rw [handleTube_exp]; exact Subtype.ext (e.trans (coe_tubeStrip i t.2 θ).symm)
    rw [hq, hbt]
    rfl
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      show j (M.top x) ∈ _
      rw [htop]
      exact hDtR.subset ⟨H x, rfl⟩
    · obtain ⟨x, hx⟩ := hDtR.symm.subset hy
      refine ⟨H.symm x, ?_⟩
      show j (M.top (H.symm x)) = y
      rw [htop, H.apply_symm_apply]
      exact hx
  · obtain ⟨hα, hβ⟩ := hloops i
    have hS : ∀ x, (Dt x : T.carrier) ∈ T.dugFace true := fun x => hDtR.subset ⟨x, rfl⟩
    have hb : (Dt (surfaceBasepoint g) : T.carrier) = (T.basePoint (.inl i) : T.carrier) := by
      rw [hDtf _ (show (surfaceBasepoint g : Space) 2 = 0 by simp [surfaceBasepoint])]
      show T.param (facePoint true _ _) = T.param (facePoint true 0 (-1))
      simp [surfaceBasepoint]
    have happ : ∀ right s, (T.approach (.inl i) right s : T.carrier) =
        Dt (footApproach i right s) := fun right s => by
      rw [hDtf _ (show (footApproach i right s : Space) 2 = 0 by simp [footApproach])]
      rfl
    have htube : ∀ t θ, (Dt (tubeStrip i (((t : I) : ℝ), θ)) : T.carrier) =
        T.tube (.inl i) (sideParam (σ t) (Circle.exp θ)) := fun t θ => by
      rw [← handleTube_exp, hDtt]
      rfl
    constructor
    · let P := pushedPath H (alphaLoop i) hHbase hHbase
      refine T.homotopicWithin_of_homotopic hS (hα P fun _ => rfl) hb
        (fun s => htop _) fun s => ?_
      simp only [longitude, Path.trans_apply]
      split_ifs
      · exact happ false _
      · show T.tube (.inl i) (TubeDomain.of _ 1) = _
        rw [Path.symm_apply, Function.comp_apply, lifts_handleParallel, lineMap_two]
        simp only [mul_zero, add_zero, mul_one, zero_add]
        rw [htube, Circle.exp_zero, unitInterval.symm_symm]
        rfl
      · exact happ true _
    · let P := pushedPath H (betaLoop i) hHbase hHbase
      refine T.homotopicWithin_of_homotopic hS (hβ P fun _ => rfl) hb
        (fun s => htop _) fun s => ?_
      simp only [meridian, Path.trans_apply]
      split_ifs
      · exact happ true _
      · show T.tube (.inl i) (TubeDomain.of 1 _ (by rw [Circle.norm_coe]; norm_num)) = _
        rw [lifts_footCircleRight, lineMap_two]
        simp only [mul_zero, add_zero, zero_add]
        rw [show ((0 : ℝ), _) = (((0 : I) : ℝ), _) from rfl, htube, unitInterval.symm_zero,
          mul_comm (2 * π)]
        rfl
      · exact happ true _


/-- **Every bottom-top tangle presents a cobordism**: the one obtained by digging along it. -/
theorem exists_presents : ∃ M : Cobordism g f, T.Presents M := by
  obtain ⟨H, hH, hHbase, hloops⟩ := exists_handleSwap g
  obtain ⟨Dt, hDti, hDtf, hDtt, hDtr, hDtR⟩ := T.isFaceArcs_top.exists_map T
  obtain ⟨Db, hDbi, hDbf, hDbt, hDbr, hDbR⟩ := T.isFaceArcs_bottom.exists_map T
  let Sd : C(sideFaces, T.exterior) :=
    ⟨fun p => ⟨T.side p, T.side_mem_exterior p⟩, T.side.continuous.subtype_mk _⟩
  have hrim : ∀ {n : ℕ} (x : standardSurface n) (y : sideFaces), (x : Space) 0 = (y : Space) 0 →
      (x : Space) 1 = (y : Space) 1 →
      x ∈ flatPart n ∧ max |(x : Space) 0| |(x : Space) 1| = 1 := fun x y e0 e1 => by
    have hm : max |(x : Space) 0| |(x : Space) 1| = 1 := by rw [e0, e1]; exact y.2.1
    exact ⟨apply_two_eq_zero_of_rim x.2 hm, hm⟩
  have hface : ∀ {n : ℕ} (top : Bool) (x : standardSurface n) (y : sideFaces),
      (x : Space) 0 = (y : Space) 0 → (x : Space) 1 = (y : Space) 1 →
      (y : Space) 2 = faceHeight top → faceUnder top x = modelSide 0 0 y := fun top x y e0 e1 e2 =>
    Subtype.ext (by rw [coe_faceUnder]; exact eq_iff_coord.2 ⟨e0, e1, e2.symm⟩)
  obtain ⟨m, hmt, hms, hmb⟩ := exists_map_modelSurface (Dt.comp ⟨H, H.continuous⟩) Sd Db
    (fun x y e0 e1 e2 => Subtype.ext (by
      obtain ⟨hx, hm⟩ := hrim x y e0 e1
      show (Dt (H x) : T.carrier) = T.param (modelSide 0 0 y)
      rw [hH x hx hm, hDtf x hx, hface true x y e0 e1 e2]))
    (fun x y e0 e1 e2 => Subtype.ext (by
      show (Db x : T.carrier) = T.param (modelSide 0 0 y)
      rw [hDbf x (hrim x y e0 e1).1, hface false x y e0 e1 e2]))
  have hsm : ∀ x (y : sideFaces), Dt (H x) = Sd y →
      modelTop g f x = modelSide g f y := fun x y e => by
    obtain ⟨hx, hq⟩ := hDtr (H x) _ (congrArg Subtype.val e)
    have hc := congrArg Subtype.val hq
    rw [coe_faceUnder] at hc
    have e0 : (y : Space) 0 = (H x : Space) 0 := (congrArg (fun q : Space => q 0) hc :)
    have e1 : (y : Space) 1 = (H x : Space) 1 := (congrArg (fun q : Space => q 1) hc :)
    have e2 : (y : Space) 2 = 1 := (congrArg (fun q : Space => q 2) hc :)
    have hxx := (H.injective (hH _ hx (by rw [← e0, ← e1]; exact y.2.1))).symm
    rw [← hxx] at e0 e1
    exact modelTop_eq_modelSide_iff.2 ⟨e0.symm, e1.symm, e2⟩
  have hbm : ∀ x (y : sideFaces), Db x = Sd y → modelBottom g f x = modelSide g f y := fun x y e => by
    obtain ⟨-, hq⟩ := hDbr x _ (congrArg Subtype.val e)
    have hc := congrArg Subtype.val hq
    rw [coe_faceUnder] at hc
    exact modelBottom_eq_modelSide_iff.2 ⟨((congrArg (fun q : Space => q 0) hc :)).symm,
      ((congrArg (fun q : Space => q 1) hc :)).symm, (congrArg (fun q : Space => q 2) hc :)⟩
  have htb : ∀ x y, Dt x ≠ Db y := fun x y e => by
    have e' : (Dt x : T.carrier) = Db y := congrArg Subtype.val e
    by_cases hy : y ∈ flatPart f
    · obtain ⟨-, hq⟩ := hDtr x _ (e'.trans (hDbf y hy))
      have := congrArg (fun q : modelSurface 0 0 => (q : Space) 2) hq
      simp only [faceUnder_apply_two] at this
      exact Bool.false_ne_true (eq_of_faceHeight_eq this)
    obtain ⟨⟨k, s, η⟩, rfl⟩ := ((range_handleTube_union_flatPart f).symm.subset
      (mem_univ y)).resolve_right hy
    by_cases hx : x ∈ flatPart g
    · exact hy (hDbr _ _ (e'.symm.trans (hDtf x hx))).1
    obtain ⟨⟨j, t, ζ⟩, rfl⟩ := ((range_handleTube_union_flatPart g).symm.subset
      (mem_univ x)).resolve_right hx
    rw [hDtt, hDbt] at e'
    exact Sum.inl_ne_inr (Prod.mk.inj (T.isEmbedding_tube.injective
      (a₁ := (Sum.inl j, sideParam _ ζ)) (a₂ := (Sum.inr k, sideParam _ η)) e')).1
  have hinj : Function.Injective m := fun p q e => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [hmt, hms, hmb, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at e
    · rw [H.injective (hDti e)]
    · exact hsm x y e
    · exact absurd e (htb _ _)
    · exact (hsm y x e.symm).symm
    · exact congrArg _ (Subtype.ext (congrArg (fun q : modelSurface 0 0 => (q : Space))
        (T.isEmbedding_param.injective (congrArg Subtype.val e :)) :))
    · exact (hbm y x e.symm).symm
    · exact absurd e.symm (htb _ _)
    · exact hbm x y e
    · rw [hDbi e]
  have hrange : range m = manifoldBoundary 3 T.exterior := by
    show _ = boundary 3 T.exterior
    rw [T.boundary_exterior]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, rfl⟩
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
      · rw [hmt]
        rcases hDtR.subset ⟨H x, rfl⟩ with ⟨h, -⟩ | h
        · obtain ⟨q, -, e⟩ := h
          refine Or.inl (show (Dt (H x) : T.carrier) ∈ manifoldBoundary 3 T.carrier from ?_)
          rw [show (Dt (H x) : T.carrier) = T.param q from e.symm, ← T.range_param]
          exact mem_range_self q
        · obtain ⟨a, -, h⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion.2 ⟨a, h⟩)
      · rw [hms]; exact Or.inl (T.range_param ▸ mem_range_self (modelSide 0 0 y))
      · rw [hmb]
        rcases hDbR.subset ⟨x, rfl⟩ with ⟨h, -⟩ | h
        · obtain ⟨q, -, e⟩ := h
          refine Or.inl (show (Db x : T.carrier) ∈ manifoldBoundary 3 T.carrier from ?_)
          rw [show (Db x : T.carrier) = T.param q from e.symm, ← T.range_param]
          exact mem_range_self q
        · obtain ⟨a, -, h⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion.2 ⟨a, h⟩)
    have hdug : ∀ top, (z : T.carrier) ∈ T.dugFace top → z ∈ range m := fun top hd => by
      cases top
      · obtain ⟨x, hx⟩ := hDbR.symm.subset hd
        exact ⟨modelBottom g f x, (hmb x).trans (Subtype.ext hx)⟩
      · obtain ⟨x, hx⟩ := hDtR.symm.subset hd
        refine ⟨modelTop g f (H.symm x), (hmt _).trans (Subtype.ext ?_)⟩
        show (Dt (H (H.symm x)) : T.carrier) = _
        rw [H.apply_symm_apply]; exact hx
    rcases hz with hz | hz
    · rw [← T.range_param] at hz
      obtain ⟨q, hq⟩ := hz
      have hqE : T.param q ∈ T.exterior := hq.symm ▸ z.2
      have flat : ∀ x : standardSurface 0, (x : Space) 2 = 0 := fun x => by
        rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨i, -⟩
        exacts [h, i.elim0]
      rcases modelSurface_cases' q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
      · refine hdug true (hq ▸ Or.inl ⟨⟨_, ?_, rfl⟩, hqE⟩)
        show _ = (1 : ℝ)
        rw [(coe_modelTop x).2.2, flat x, zero_add]
      · exact ⟨modelSide g f y, (hms y).trans (Subtype.ext hq)⟩
      · refine hdug false (hq ▸ Or.inl ⟨⟨_, ?_, rfl⟩, hqE⟩)
        show _ = (-1 : ℝ)
        rw [(coe_modelBottom x).2.2, flat x, zero_sub]
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      exact hdug (ArcIndex.isTop a) (Or.inr (mem_iUnion₂.2 ⟨a, rfl, ha⟩))
  have hm : IsEmbedding m := (m.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation T.isTopologicalManifold_exterior hm hrange
    T.nonempty_orientation_exterior
  let M : Cobordism g f :=
    { carrier := T.exterior
      isTopologicalManifold := T.isTopologicalManifold_exterior
      compactSpace := inferInstance
      connectedSpace := T.connectedSpace_exterior
      orientation := o
      param := m
      isEmbedding_param := hm
      range_param := hrange
      preservesBoundaryOrientation := ho }
  have htop : ∀ x, (M.top x : T.exterior) = Dt (H x) := hmt
  have hbot : ∀ x, (M.bottom x : T.exterior) = Db x := hmb
  refine ⟨M, T.presents_of_faceMaps M ⟨Subtype.val, continuous_subtype_val⟩ IsEmbedding.subtypeVal
    Subtype.range_coe (fun p => congrArg Subtype.val (hms p)) hHbase hloops
    (fun x hx => (congrArg Subtype.val (htop _)).trans (by rw [H.apply_symm_apply, hDtf x hx]))
    (fun j t ζ => (congrArg Subtype.val (htop _)).trans (by rw [H.apply_symm_apply, hDtt]; rfl))
    (fun x hx => (congrArg Subtype.val (hbot x)).trans (hDbf x hx))
    fun i t ζ => (congrArg Subtype.val (hbot _)).trans (hDbt i t ζ)⟩

end BottomTopTangle

end FiniteTypeFoundations
