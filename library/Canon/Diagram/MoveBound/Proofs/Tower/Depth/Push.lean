/-
A manifold in space pushed into its interior.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary

/-!
# Pushing a manifold of space into its interior

A compact 3-manifold in space, wild or not, is moved by Brown's collar into its interior,
homotopically to the identity inside it, onto a set with a bicollar about its frontier.

## Main results

* `LowDimensionalTopology.Tower.edgeSet_eq_frontier`: the edge is the frontier.
* `LowDimensionalTopology.Tower.exists_push`: the push.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- The edge of a closed manifold of space is its frontier. -/
theorem edgeSet_eq_frontier {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsClosed X)
    (hm : TopManifold.IsTopologicalManifold 3 X) : edgeSet X = frontier X := by
  rw [edgeSet, hm.boundary_eq_other, Canon.image_manifoldBoundary_eq_frontier
    finrank_euclideanSpace_fin hX]

/-- The frontier of a closed manifold of space is a surface. -/
theorem hasPlaneCharts_frontier {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsClosed X)
    (hm : TopManifold.IsTopologicalManifold 3 X) : Canon.HasPlaneCharts (frontier X) := by
  have h := Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hm.toOther
  let φ : Canon.manifoldBoundary 3 X ≃ₜ frontier X :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      (Canon.image_manifoldBoundary_eq_frontier finrank_euclideanSpace_fin hX))
  intro x
  obtain ⟨e, he⟩ := h (φ.symm x)
  exact ⟨φ.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

/-- The height change of the push at the time `u`: from `u / 2` at height zero to the identity from
height `3 / 4` on. -/
def pushProfile (u t : ℝ) : ℝ :=
  max t (u / 2 + (1 - u * (2 / 3)) * t)

/-- From height `3 / 4` on the push is the identity. -/
theorem pushProfile_of_le {u t : ℝ} (hu : 0 ≤ u) (ht : 3 / 4 ≤ t) : pushProfile u t = t :=
  max_eq_left (by nlinarith)

/-- Below height `3 / 4` the push is affine. -/
theorem pushProfile_of_ge {u t : ℝ} (hu : 0 ≤ u) (ht : t ≤ 3 / 4) :
    pushProfile u t = u / 2 + (1 - u * (2 / 3)) * t :=
  max_eq_right (by nlinarith)

/-- The height change is continuous in both variables. -/
theorem continuous_pushProfile : Continuous fun p : ℝ × ℝ => pushProfile p.1 p.2 := by
  unfold pushProfile
  fun_prop

/-- The push keeps the heights in `[0, 1)`. -/
theorem pushProfile_mem {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    pushProfile u t ∈ Ico (0 : ℝ) 1 := by
  rcases le_total t (3 / 4) with h | h
  · rw [pushProfile_of_ge hu.1 h]
    constructor <;> nlinarith [hu.1, hu.2, ht.1]
  · rwa [pushProfile_of_le hu.1 h]

/-- At each time the push is strictly monotone in the height. -/
theorem strictMono_pushProfile {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMono (pushProfile u) :=
  fun a b hab => max_lt_max hab (by
    have : 0 < 1 - u * (2 / 3) := by nlinarith [hu.2]
    nlinarith)

/-- **The push.**  A compact manifold of space goes by a map homotopic to the identity inside it
into its interior, onto a set whose frontier has a bicollar there. -/
theorem exists_push {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : IsCompact X)
    (hm : TopManifold.IsTopologicalManifold 3 X) :
    ∃ (s : E₃ → E₃) (c : frontier X × Ioo (-1 : ℝ) 1 → E₃) (H : I × X → E₃),
      ContinuousOn s X ∧ InjOn s X ∧ MapsTo s X (interior X) ∧
      (Continuous H ∧ (∀ p, H p ∈ X) ∧ (∀ x : X, H (0, x) = x) ∧ ∀ x : X, H (1, x) = s x) ∧
      IsEmbedding c ∧ range c ⊆ interior X ∧ IsOpen (range c) ∧
      (∀ x, c (x, ⟨0, by simp⟩) = s x) ∧ ∀ p, c p ∈ s '' X ↔ (0 : ℝ) ≤ p.2 := by
  classical
  have hXc : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have hbd : Subtype.val '' Canon.manifoldBoundary 3 X = frontier X :=
    Canon.image_manifoldBoundary_eq_frontier finrank_euclideanSpace_fin hX.isClosed
  obtain ⟨U, c, -, hU, hc, hc0, hcb, -⟩ := hm.toOther.exists_collar (C := (univ : Set X))
    isCompact_univ
  -- the foot of the collar and its inverse
  have hfoot : ∀ x : frontier X, (⟨x, hX.isClosed.frontier_subset x.2⟩ : X) ∈
      Canon.manifoldBoundary 3 X := fun x => by
    obtain ⟨y, hy, hyx⟩ := hbd.symm.subset x.2
    rwa [show (⟨x, _⟩ : X) = y from Subtype.ext hyx.symm]
  let foot : frontier X → U := fun x =>
    ⟨⟨⟨x, hX.isClosed.frontier_subset x.2⟩, hfoot x⟩, hU _ (mem_univ _)⟩
  have hfootc : Continuous foot := by fun_prop
  let col : frontier X × Ico (0 : ℝ) 1 → X := fun p => c (foot p.1, p.2)
  have hcol : IsOpenEmbedding col := by
    have hproj : ∀ u : U, (u.1.1 : E₃) ∈ frontier X := fun u =>
      hbd.subset (mem_image_of_mem _ u.1.2)
    let φ : frontier X ≃ₜ U :=
      { toFun := foot
        invFun := fun u => ⟨u.1.1, hproj u⟩
        left_inv := fun x => rfl
        right_inv := fun u => rfl
        continuous_toFun := hfootc
        continuous_invFun := by fun_prop }
    exact hc.comp (φ.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))).isOpenEmbedding
  have hcol0 : ∀ x : frontier X, (col (x, ⟨0, by simp⟩) : E₃) = x := fun x => by
    simp only [col, hc0]
    rfl
  have hcolint : ∀ p : frontier X × Ico (0 : ℝ) 1, (0 : ℝ) < p.2 → (col p : E₃) ∈ interior X := by
    intro p hp
    rw [← self_sdiff_frontier, ← hbd]
    refine ⟨(col p).2, fun h => ?_⟩
    obtain ⟨y, hy, hyx⟩ := h
    exact hp.ne' (hcb (foot p.1, p.2) (show col p ∈ _ from Subtype.ext hyx ▸ hy))
  -- the two closed parts
  let A : Set X := col '' {p | (p.2 : ℝ) ≤ 3 / 4}
  let B : Set X := (col '' {p | (p.2 : ℝ) < 3 / 4})ᶜ
  have hA : IsClosed A := by
    have hf : CompactSpace (frontier X) :=
      isCompact_iff_compactSpace.1 (hX.of_isClosed_subset isClosed_frontier
        hX.isClosed.frontier_subset)
    refine (IsCompact.image ?_ hcol.continuous).isClosed
    rw [show {p : frontier X × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 3 / 4} =
      univ ×ˢ {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ 3 / 4} by ext p; simp]
    refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
    convert isCompact_Icc (a := (0 : ℝ)) (b := 3 / 4) using 1
    ext t
    exact ⟨fun ⟨t', h, e⟩ => e ▸ ⟨t'.2.1, h⟩,
      fun h => ⟨⟨t, h.1, h.2.trans_lt (by norm_num)⟩, h.2, rfl⟩⟩
  have hB : IsClosed B := (hcol.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).isClosed_compl
  have hAB : A ∪ B = univ := eq_univ_of_forall fun y => (em (y ∈ B)).symm.imp
    (fun h => image_mono (fun (p : frontier X × Ico (0 : ℝ) 1) (hp : (p.2 : ℝ) < 3 / 4) => hp.le)
      (not_not.1 h)) id
  let P : I × X → X := fun q =>
    if h : q.2 ∈ range col then
      col ((h.choose).1, ⟨pushProfile q.1 (h.choose).2, pushProfile_mem q.1.2 (h.choose).2.2⟩)
    else q.2
  have hPcol : ∀ (u : I) p, P (u, col p) =
      col (p.1, ⟨pushProfile u p.2, pushProfile_mem u.2 p.2.2⟩) := fun u p => by
    simp only [P, dif_pos (mem_range_self (f := col) p)]
    have := hcol.injective (mem_range_self (f := col) p).choose_spec
    rw! [this]
    rfl
  have hPB : ∀ (u : I) y, y ∈ B → P (u, y) = y := fun u y hy => by
    by_cases h : y ∈ range col
    · obtain ⟨p, rfl⟩ := h
      have hp : 3 / 4 ≤ (p.2 : ℝ) := not_lt.1 fun h => hy (mem_image_of_mem col h)
      rw [hPcol]
      exact congrArg col (Prod.ext rfl (Subtype.ext (pushProfile_of_le u.2.1 hp)))
    · exact dif_neg h
  have hP : Continuous P := by
    rw [← continuousOn_univ, ← univ_prod_univ (α := I), ← hAB, prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hA) (isClosed_univ.prod hB)
    · let e := hcol.isEmbedding.toHomeomorph
      let Q : (univ ×ˢ A : Set (I × X)) → X := fun q =>
        let p := e.symm ⟨q.1.2, image_subset_range _ _ q.2.2⟩
        col (p.1, ⟨pushProfile q.1.1 p.2, pushProfile_mem q.1.1.2 p.2.2⟩)
      have hQ : Continuous Q := by
        refine hcol.continuous.comp ((continuous_fst.comp (e.symm.continuous.comp (by fun_prop)))
          |>.prodMk (Continuous.subtype_mk (continuous_pushProfile.comp (Continuous.prodMk
            (by fun_prop) (continuous_subtype_val.comp (continuous_snd.comp
              (e.symm.continuous.comp (by fun_prop)))))) _))
      refine continuousOn_iff_continuous_domRestrict.2 (hQ.congr fun q => ?_)
      obtain ⟨p, -, hp⟩ := q.2.2
      have he : e.symm ⟨q.1.2, image_subset_range _ _ q.2.2⟩ = p :=
        e.symm_apply_eq.2 (Subtype.ext hp.symm)
      show Q q = P (q.1.1, q.1.2)
      simp only [Q, he]
      exact ((congrArg (fun y => P (q.1.1, y)) hp).symm.trans (hPcol q.1.1 p)).symm
    · exact continuousOn_snd.congr fun q hq => hPB q.1 q.2 hq.2
  have hP0 : ∀ y, P (0, y) = y := fun y => by
    by_cases h : y ∈ range col
    · obtain ⟨p, rfl⟩ := h
      rw [hPcol]
      refine congrArg col (Prod.ext rfl (Subtype.ext ?_))
      simp [pushProfile]
    · exact dif_neg h
  have hPr : ∀ y, P (1, y) ∈ range col ↔ y ∈ range col := fun y => by
    by_cases h : y ∈ range col
    · obtain ⟨p, rfl⟩ := h
      simp only [hPcol, mem_range_self]
    · simp only [P, dif_neg h]
  have hPi : Function.Injective fun y => P (1, y) := fun a b hab => by
    by_cases ha : a ∈ range col
    · obtain ⟨pa, rfl⟩ := ha
      obtain ⟨pb, rfl⟩ := (hPr b).1 (by
        rw [← show P (1, col pa) = P (1, b) from hab]
        exact (hPr _).2 (mem_range_self pa))
      simp only [hPcol] at hab
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hcol.injective hab)
      exact congrArg col (Prod.ext h₁ (Subtype.ext
        ((strictMono_pushProfile ⟨zero_le_one, le_rfl⟩).injective (congrArg Subtype.val h₂))))
    · have hb : b ∉ range col := fun hb => ha ((hPr a).1 (by
        rw [show P (1, a) = P (1, b) from hab]
        exact (hPr b).2 hb))
      have h₁ : P (1, a) = a := dif_neg ha
      have h₂ : P (1, b) = b := dif_neg hb
      exact h₁.symm.trans ((show P (1, a) = P (1, b) from hab).trans h₂)
  have hPint : ∀ y, (P (1, y) : E₃) ∈ interior X := fun y => by
    by_cases h : y ∈ range col
    · obtain ⟨p, rfl⟩ := h
      rw [hPcol]
      refine hcolint _ ?_
      show (0 : ℝ) < pushProfile 1 p.2
      rcases le_total (p.2 : ℝ) (3 / 4) with h | h
      · rw [pushProfile_of_ge zero_le_one h]
        linarith [p.2.2.1]
      · rw [pushProfile_of_le zero_le_one h]
        linarith
    · have hy : (y : E₃) ∉ frontier X := fun hy => h ⟨(⟨y, hy⟩, ⟨0, by simp⟩), by
        exact Subtype.ext (hcol0 ⟨y, hy⟩)⟩
      simp only [P, dif_neg h]
      rw [← self_sdiff_frontier]
      exact ⟨y.2, hy⟩
  -- the push as a map of space, and its bicollar
  let s : E₃ → E₃ := fun y => if h : y ∈ X then (P (1, ⟨y, h⟩) : E₃) else y
  have hsX : ∀ y : X, s y = P (1, y) := fun y => by simp [s, dif_pos y.2]
  let d : frontier X × Ioo (-1 : ℝ) 1 → E₃ := fun p =>
    col (p.1, ⟨1 / 2 + p.2 / 4, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hdint : range d ⊆ interior X := by
    rintro _ ⟨p, rfl⟩
    exact hcolint _ (show (0 : ℝ) < 1 / 2 + p.2 / 4 by linarith [p.2.2.1])
  let lev : frontier X × Ioo (-1 : ℝ) 1 → frontier X × Ico (0 : ℝ) 1 := fun p =>
    (p.1, ⟨1 / 2 + p.2 / 4, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
  have hlev : IsEmbedding lev := by
    refine IsEmbedding.id.prodMap (f := id) (g := fun t : Ioo (-1 : ℝ) 1 =>
      (⟨1 / 2 + t / 4, by linarith [t.2.1], by linarith [t.2.2]⟩ : Ico (0 : ℝ) 1))
      (IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_)
    exact ((Homeomorph.addLeft (1 / 2 : ℝ)).isEmbedding.comp
      (Homeomorph.mulRight₀ (1 / 4 : ℝ) (by norm_num)).isEmbedding).comp IsEmbedding.subtypeVal |>
      fun h => by simpa [Function.comp_def, div_eq_mul_inv] using h
  have hlevr : IsOpen (range lev) := by
    have : range lev = {q | (1 / 4 : ℝ) < q.2 ∧ (q.2 : ℝ) < 3 / 4} := by
      ext q
      refine ⟨fun ⟨p, hp⟩ => hp ▸ ⟨?_, ?_⟩, fun h => ⟨(q.1, ⟨4 * (q.2 - 1 / 2), ?_, ?_⟩), ?_⟩⟩
      · show (1 / 4 : ℝ) < 1 / 2 + p.2 / 4
        linarith [p.2.2.1]
      · show 1 / 2 + (p.2 : ℝ) / 4 < 3 / 4
        linarith [p.2.2.2]
      · linarith [h.1]
      · linarith [h.2]
      · exact Prod.ext rfl (Subtype.ext (show (1 / 2 : ℝ) + 4 * (q.2 - 1 / 2) / 4 = q.2 by ring))
    rw [this]
    exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  refine ⟨s, d, fun q => (P q : E₃), continuousOn_iff_continuous_domRestrict.2 ?_,
    fun a ha b hb e => ?_,
    fun y hy => by simpa [hsX ⟨y, hy⟩] using hPint ⟨y, hy⟩,
    ⟨continuous_subtype_val.comp hP, fun q => (P q).2, fun y => congrArg Subtype.val (hP0 y),
      fun y => (hsX y).symm⟩,
    IsEmbedding.subtypeVal.comp (hcol.isEmbedding.comp hlev), hdint, ?_, fun x => ?_, fun p => ?_⟩
  · exact (continuous_subtype_val.comp (hP.comp (Continuous.prodMk_right 1))).congr fun y =>
      (hsX y).symm
  · exact congrArg Subtype.val (hPi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext (by
      rw [← hsX ⟨a, ha⟩, ← hsX ⟨b, hb⟩]
      exact e)))
  · obtain ⟨W, hW, hWr⟩ := isOpen_induced_iff.1 (hcol.isOpenMap _ hlevr)
    rw [show range d = W ∩ interior X from subset_antisymm ?_ ?_]
    · exact hW.inter isOpen_interior
    · rintro _ ⟨p, rfl⟩
      exact ⟨hWr.symm.subset (mem_image_of_mem col (mem_range_self p)), hdint (mem_range_self p)⟩
    · rintro y ⟨hyW, hy⟩
      obtain ⟨q, ⟨p, rfl⟩, hq⟩ := hWr.subset (show (⟨y, interior_subset hy⟩ : X) ∈ _ from hyW)
      exact ⟨p, congrArg Subtype.val hq⟩
  · rw [hsX ⟨x, hX.isClosed.frontier_subset x.2⟩, show (⟨x, _⟩ : X) = col (x, ⟨0, by simp⟩) from
      Subtype.ext (hcol0 x).symm, hPcol]
    refine congrArg (fun q => (col q : E₃)) (Prod.ext rfl (Subtype.ext ?_))
    show (1 / 2 : ℝ) + 0 / 4 = pushProfile 1 0
    rw [pushProfile_of_ge zero_le_one (by norm_num)]
    norm_num
  · refine ⟨fun ⟨y, hy, hyp⟩ => ?_, fun h => ?_⟩
    · rw [hsX ⟨y, hy⟩] at hyp
      have hmem : P (1, ⟨y, hy⟩) ∈ range col := ⟨lev p, Subtype.ext hyp.symm⟩
      obtain ⟨q, hq⟩ := (hPr _).1 hmem
      rw [← hq, hPcol] at hyp
      have h₂ : pushProfile 1 q.2 = 1 / 2 + (p.2 : ℝ) / 4 := congrArg
        (fun r : frontier X × Ico (0 : ℝ) 1 => (r.2 : ℝ)) (hcol.injective (Subtype.ext hyp))
      have h₃ := (strictMono_pushProfile ⟨zero_le_one, le_rfl⟩).monotone q.2.2.1
      rw [h₂, pushProfile_of_ge zero_le_one (by norm_num)] at h₃
      linarith
    · have ht : (3 / 4 : ℝ) * p.2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [p.2.2.2]⟩
      refine ⟨col (p.1, ⟨_, ht⟩), (col _).2, ?_⟩
      rw [hsX, hPcol]
      refine congrArg (fun q => (col q : E₃)) (Prod.ext rfl (Subtype.ext ?_))
      show pushProfile 1 (3 / 4 * p.2) = 1 / 2 + (p.2 : ℝ) / 4
      rw [pushProfile_of_ge zero_le_one (by linarith [p.2.2.2])]
      ring

end LowDimensionalTopology.Tower
