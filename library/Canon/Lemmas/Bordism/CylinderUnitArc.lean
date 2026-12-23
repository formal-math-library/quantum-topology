/-
Arcs under the unit laws of gluing.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Arcs under the unit laws of gluing

A bordism is a gluing of itself and the cylinder over its outgoing end.  In this gluing an arc
between the two ends, followed by the vertical segment of the cylinder, is homotopic to the arc:
the squeeze of the bordism into itself is homotopic to the identity along the collar, and the
track of the end point is undone by the segment, the collar lines being contractible.  The same
holds with the cylinder over the incoming end in front.

## Main results

* `Manifold.continuous_collarTwist_interpolate`: the straight family of twists between the
  identity and a twist is continuous.
* `BordismB.exists_isGluing_cylinder_arc`: the gluing, with the homotopy of arcs.
* `BordismB.exists_isGluing_cylinder_arc_left`: the same with the cylinder in front.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set

noncomputable section

namespace Manifold

/-- The twists by the functions between the identity and `φ` form a continuous family. -/
theorem continuous_collarTwist_interpolate {N W : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace W] [T2Space W] {c : EuclideanHalfSpace 1 × N → W} (hc : Continuous c)
    (hopen : IsOpenMap c) (hinj : Function.Injective c) {φ : ℝ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hR : ∀ t, R ≤ t → φ t = t) :
    Continuous fun p : I × W =>
      collarTwist c (fun t => (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * φ t) p.2 := by
  set F : I × W → W := fun p =>
    collarTwist c (fun t => (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * φ t) p.2 with hF
  set A : Set W := c '' {q | halfLineCoord q.1 ≤ R}
  set B : Set W := (c '' {q | halfLineCoord q.1 < R})ᶜ
  have hA : IsClosed A := isClosed_image_halfLineCoord_le hc R
  have hB : IsClosed B := (hopen _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
    continuous_const)).isClosed_compl
  have hcov : (univ ×ˢ A : Set (I × W)) ∪ univ ×ˢ B = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.2 ∈ A
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, fun ⟨q, hq, e⟩ => h ⟨q, le_of_lt (show halfLineCoord q.1 < R from hq), e⟩⟩
  have hFB : ∀ p ∈ (univ ×ˢ B : Set (I × W)), F p = p.2 := by
    rintro p ⟨-, hp⟩
    by_cases h : p.2 ∈ range c
    · obtain ⟨q, hq⟩ := h
      rw [hF]
      show collarTwist c _ p.2 = p.2
      rw [← hq]
      refine collarTwist_apply_of_eq hinj ?_
      have : R ≤ halfLineCoord q.1 := not_lt.1 fun hlt => hp ⟨q, hlt, hq⟩
      show (1 - _) * _ + _ * φ _ = _
      rw [hR _ this]
      ring
    · exact collarTwist_of_notMem_range h _
  have hFA : ContinuousOn F (univ ×ˢ A) := by
    let D : Set (EuclideanHalfSpace 1 × N) := {q | halfLineCoord q.1 ≤ R}
    have hD : IsCompact D := by
      have : D = {t : EuclideanHalfSpace 1 | halfLineCoord t ≤ R} ×ˢ (univ : Set N) := by
        ext q; simp [D]
      rw [this]
      exact (isCompact_halfLineCoord_le R).prod isCompact_univ
    have : CompactSpace D := isCompact_iff_compactSpace.1 hD
    let π : I × D → ↥(univ ×ˢ A : Set (I × W)) := fun p =>
      ⟨(p.1, c p.2.1), mem_univ _, mem_image_of_mem c p.2.2⟩
    have hπ : Continuous π :=
      (continuous_fst.prodMk (hc.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    have hsurj : Function.Surjective π := by
      rintro ⟨⟨s, w⟩, hw⟩
      obtain ⟨-, q, hq, e⟩ := hw
      exact ⟨(s, ⟨q, hq⟩), Subtype.ext (Prod.ext rfl e)⟩
    rw [continuousOn_iff_continuous_domRestrict,
      (hπ.isClosedMap.isQuotientMap hπ hsurj).continuous_iff]
    have e : (univ ×ˢ A : Set (I × W)).domRestrict F ∘ π = fun p : I × D =>
        c (halfLineMk ((1 - (p.1 : ℝ)) * halfLineCoord p.2.1.1 +
          (p.1 : ℝ) * φ (halfLineCoord p.2.1.1)), p.2.1.2) :=
      funext fun p => collarTwist_apply hinj _ _
    rw [e]
    have hs : Continuous fun p : I × D => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hq : Continuous fun p : I × D => halfLineCoord p.2.1.1 :=
      continuous_halfLineCoord.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    exact hc.comp ((continuous_halfLineMk.comp
      (((continuous_const.sub hs).mul hq).add (hs.mul (hφ.comp hq)))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have := hFA.union_of_isClosed (continuous_snd.continuousOn.congr hFB)
    (isClosed_univ.prod hA) (isClosed_univ.prod hB)
  rw [hcov] at this
  exact continuousOn_univ.1 this

end Manifold

namespace BordismB

open Manifold

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism is a gluing of itself and a cylinder in which every arc between the ends followed by
the vertical segment is homotopic to the arc. -/
theorem exists_isGluing_cylinder_arc (W : BordismB M N) {x : M.carrier} {y : N.carrier}
    (γ : Path (W.inEnd x) (W.outEnd y)) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier)
      (a : Path (W.inEnd x) (j₁ (W.outEnd y))) (b : Path (j₁ (W.outEnd y)) (W.outEnd y)),
      IsGluing W (cylinder N) W j₁ j₂ ∧ (∀ t, a t = j₁ (γ t)) ∧
        (∀ t : I, b t = j₂ ((t, y) : Icc (0 : ℝ) 1 × N.carrier)) ∧
        (a.trans b).Homotopic γ := by
  obtain ⟨sh, hsh⟩ := exists_isCollarShift
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  let C := cylinder N
  let e := cylinderDiffeomorph N
  have hin : ∀ p, e (C.inCollar p) = cylinderInCollar N.carrier p := fun _ => rfl
  have hout : ∀ p, e (C.outCollar p) = cylinderOutCollar N.carrier p := fun _ => rfl
  have hseam : ∀ w : C.carrier, w ∉ C.inCollar '' {p | p.1.1 0 = 0} → 0 < ((e w).1 : ℝ) := by
    intro w hw
    rcases (e w).1.2.1.lt_or_eq with h | h
    · exact h
    · exact absurd ((mem_inCollar_image_iff_of_cylinder C e hin w).2 h.symm) hw
  let j₁ := collarTwist W.outCollar sh
  let j₂ := cylinderToOutCollar W C e β
  have hg : IsGluing W C W j₁ j₂ := IsGluing.mk
    (continuous_collarTwist_outCollar W hsh) (continuous_cylinderToOutCollar W C e hβ)
    (injective_collarTwist_outCollar W hsh) (injective_cylinderToOutCollar W C e hβ)
    (range_union_cylinder_right W C e hsh hβ)
    (collarTwist_eq_cylinderToOutCollar_iff W C e hsh hβ hin)
    (fun w hw => isLocalDiffeomorphAt_collarTwist_outCollar W hsh hw)
    (fun w hw => preservesAt_collarTwist_outCollar W hsh hw)
    (fun w hw => isLocalDiffeomorphAt_cylinderToOutCollar W C e hβ (hseam w hw))
    (fun w hw => preservesAt_cylinderToOutCollar W C e hβ hout (hseam w hw))
    (isLocalDiffeomorphAt_bicollar_cylinder_right W C e hsh hβ hin)
    ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
      (fun h => Set.disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) sh⟩
    ⟨1 / 14, by norm_num, fun p hp =>
      cylinderToOutCollar_outCollar W C e hβ hout p (le_of_lt hp)⟩
  have hc : Continuous W.outCollar := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have hnot : W.inEnd x ∉ range W.outCollar :=
    fun h => Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ h
  let F : (ContinuousMap.id W.carrier).Homotopy ⟨j₁, hg.continuous_left⟩ :=
    { toFun := fun p =>
        collarTwist W.outCollar (fun t => (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * sh t) p.2
      continuous_toFun := continuous_collarTwist_interpolate hc
        W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap W.injective_outCollar
        hsh.contDiff.continuous hsh.eq_self
      map_zero_left := fun w => by
        show collarTwist W.outCollar _ w = id w
        rw [collarTwist_congr (ψ := id) W.injective_outCollar (fun t _ => by simp),
          collarTwist_id W.injective_outCollar]
      map_one_left := fun w => by
        show collarTwist W.outCollar _ w = collarTwist W.outCollar sh w
        exact congrFun (collarTwist_congr W.injective_outCollar (fun t _ => by simp)) w }
  let k : C(EuclideanHalfSpace 1, W.carrier) :=
    ⟨fun p => W.outCollar (p, y), hc.comp (continuous_id.prodMk continuous_const)⟩
  have e0 : j₁ (W.outEnd y) = k (halfLineMk 1) := by
    show collarTwist W.outCollar sh (W.outCollar (halfLineMk 0, y)) = _
    rw [collarTwist_apply W.injective_outCollar]
    show W.outCollar (halfLineMk (sh (halfLineCoord (halfLineMk 0))), y) = _
    rw [halfLineCoord_mk_of_nonneg le_rfl, hsh.apply_zero]
    rfl
  let τ : Path (W.outEnd y) (j₁ (W.outEnd y)) := F.evalAt (W.outEnd y)
  let up : Path (halfLineMk 0) (halfLineMk 1) :=
    { toFun := fun s => halfLineMk (s : ℝ)
      continuous_toFun := continuous_halfLineMk.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  have hτ : ∀ s, τ s = k (up s) := fun s => by
    show collarTwist W.outCollar _ (W.outCollar (halfLineMk 0, y)) = _
    rw [collarTwist_apply W.injective_outCollar]
    show W.outCollar (halfLineMk ((1 - (s : ℝ)) * halfLineCoord (halfLineMk 0) +
      (s : ℝ) * sh (halfLineCoord (halfLineMk 0))), y) = W.outCollar (halfLineMk (s : ℝ), y)
    rw [halfLineCoord_mk_of_nonneg le_rfl, hsh.apply_zero]
    ring_nf
  have hβ1 : β 1 = 1 := by
    rw [hβ.eq_right 1 (by norm_num)]
    simp [collarProfileInv]
  let down : Path (halfLineMk 1) (halfLineMk 0) :=
    { toFun := fun t => halfLineMk (1 - β (t : ℝ))
      continuous_toFun := continuous_halfLineMk.comp
        (continuous_const.sub (hβ.contDiff.continuous.comp continuous_subtype_val))
      source' := congrArg halfLineMk (show 1 - β 0 = 1 by rw [hβ.apply_zero, sub_zero])
      target' := congrArg halfLineMk (show 1 - β 1 = 0 by rw [hβ1, sub_self]) }
  have : ContractibleSpace (EuclideanHalfSpace 1) :=
    (EuclideanHalfSpace.convex (n := 1)).contractibleSpace ⟨0, by simp⟩
  let b : Path (j₁ (W.outEnd y)) (W.outEnd y) := (down.map k.continuous).cast e0 rfl
  have ofEq : ∀ {u v : W.carrier} {p q : Path u v}, p = q → p.Homotopic q :=
    fun h => h ▸ Path.Homotopic.refl _
  have hcol : b.Homotopic τ.symm := by
    have h := (SimplyConnectedSpace.paths_homotopic down up.symm).map k
    have h' := h.pathCast e0 (rfl : W.outEnd y = k (halfLineMk 0))
    refine h'.trans (ofEq ?_)
    ext t
    exact (hτ _).symm
  let a : Path (W.inEnd x) (j₁ (W.outEnd y)) :=
    (γ.map hg.continuous_left).cast (collarTwist_of_notMem_range hnot sh).symm rfl
  refine ⟨j₁, j₂, a, b, hg, fun _ => rfl, fun t => rfl, ?_⟩
  have htr := Path.Homotopic.map_trans_evalAt F γ
  have hfix : j₁ (W.inEnd x) = W.inEnd x := collarTwist_of_notMem_range hnot sh
  have hshτ : ((F.evalAt (W.inEnd x)).cast rfl hfix.symm).Homotopic (Path.refl (W.inEnd x)) :=
    ofEq (by ext s; exact collarTwist_of_notMem_range hnot _)
  have h1 : (γ.trans τ).Homotopic a := by
    have e1 : ((F.evalAt (W.inEnd x)).trans (γ.map hg.continuous_left)) =
        ((F.evalAt (W.inEnd x)).cast rfl hfix.symm).trans a := by
      ext t
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    exact (htr.trans (ofEq e1)).trans
      ((hshτ.hcomp (.refl a)).trans ⟨Path.Homotopy.reflTrans a⟩)
  refine ((h1.symm.hcomp hcol).trans ?_)
  exact (Path.Homotopic.trans ⟨Path.Homotopy.transAssoc γ τ τ.symm⟩
    ((Path.Homotopic.refl γ).hcomp ⟨(Path.Homotopy.reflTransSymm τ).symm⟩)).trans
    ⟨Path.Homotopy.transRefl γ⟩

/-- A bordism is a gluing of a cylinder and itself in which the vertical segment of the cylinder
followed by any arc between the ends is homotopic to the arc. -/
theorem exists_isGluing_cylinder_arc_left (W : BordismB M N) {x : M.carrier} {y : N.carrier}
    (γ : Path (W.inEnd x) (W.outEnd y)) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier)
      (a : Path (W.inEnd x) (j₁ ((cylinder M).outEnd x)))
      (b : Path (j₁ ((cylinder M).outEnd x)) (W.outEnd y)),
      IsGluing (cylinder M) W W j₁ j₂ ∧
        (∀ t : I, a t = j₁ ((t, x) : Icc (0 : ℝ) 1 × M.carrier)) ∧
        (∀ t, b t = j₂ (γ t)) ∧ (a.trans b).Homotopic γ := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => hΦR t (by linarith)
  let e := cylinderDiffeomorph M
  let j₁ : (cylinder M).carrier → W.carrier :=
    W.inCollar ∘ fun w => (halfLineMk (β (e w).1), (e w).2)
  let j₂ := collarTwist W.inCollar Φ
  have hg : IsGluing (cylinder M) W W j₁ j₂ :=
    isGluing_cylinder_left W (cylinder M) e (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0 hR
  have hc : Continuous W.inCollar := W.isLocalDiffeomorph_inCollar.contMDiff.continuous
  have hnot : W.outEnd y ∉ range W.inCollar :=
    fun h => Set.disjoint_left.1 W.disjoint_range h ⟨_, rfl⟩
  let F : (ContinuousMap.id W.carrier).Homotopy ⟨j₂, hg.continuous_right⟩ :=
    { toFun := fun p =>
        collarTwist W.inCollar (fun t => (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * Φ t) p.2
      continuous_toFun := continuous_collarTwist_interpolate hc
        W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap W.injective_inCollar
        Φ.contMDiff.continuous hR
      map_zero_left := fun w => by
        show collarTwist W.inCollar _ w = id w
        rw [collarTwist_congr (ψ := id) W.injective_inCollar (fun t _ => by simp),
          collarTwist_id W.injective_inCollar]
      map_one_left := fun w => by
        show collarTwist W.inCollar _ w = collarTwist W.inCollar Φ w
        exact congrFun (collarTwist_congr W.injective_inCollar (fun t _ => by simp)) w }
  let k : C(EuclideanHalfSpace 1, W.carrier) :=
    ⟨fun p => W.inCollar (p, x), hc.comp (continuous_id.prodMk continuous_const)⟩
  have hβ1 : β 1 = 1 := by
    rw [hβ.eq_right 1 (by norm_num)]
    simp [collarProfileInv]
  have eo : j₁ ((cylinder M).outEnd x) = k (halfLineMk 1) := by
    rw [outEnd_cylinder_apply]
    show W.inCollar (halfLineMk (β (1 : ℝ)), x) = W.inCollar (halfLineMk 1, x)
    rw [hβ1]
  have e2 : j₂ (W.inEnd x) = k (halfLineMk 1) := by
    show collarTwist W.inCollar Φ (W.inCollar (halfLineMk 0, x)) = _
    rw [collarTwist_apply W.injective_inCollar]
    show W.inCollar (halfLineMk (Φ (halfLineCoord (halfLineMk 0))), x) = _
    rw [halfLineCoord_mk_of_nonneg le_rfl, hΦ0 0 zero_le_one, zero_add]
    rfl
  have hfix : j₂ (W.outEnd y) = W.outEnd y := collarTwist_of_notMem_range hnot Φ
  let up : Path (halfLineMk 0) (halfLineMk 1) :=
    { toFun := fun s => halfLineMk (β (s : ℝ))
      continuous_toFun := continuous_halfLineMk.comp
        (hβ.contDiff.continuous.comp continuous_subtype_val)
      source' := congrArg halfLineMk hβ.apply_zero
      target' := congrArg halfLineMk hβ1 }
  let straight : Path (halfLineMk 0) (halfLineMk 1) :=
    { toFun := fun s => halfLineMk (s : ℝ)
      continuous_toFun := continuous_halfLineMk.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  have : ContractibleSpace (EuclideanHalfSpace 1) :=
    (EuclideanHalfSpace.convex (n := 1)).contractibleSpace ⟨0, by simp⟩
  have ofEq : ∀ {u v : W.carrier} {p q : Path u v}, p = q → p.Homotopic q :=
    fun h => h ▸ Path.Homotopic.refl _
  let a : Path (W.inEnd x) (j₁ ((cylinder M).outEnd x)) := (up.map k.continuous).cast rfl eo
  let b : Path (j₁ ((cylinder M).outEnd x)) (W.outEnd y) :=
    (γ.map hg.continuous_right).cast (eo.trans e2.symm) hfix.symm
  let τ : Path (W.inEnd x) (j₁ ((cylinder M).outEnd x)) :=
    (F.evalAt (W.inEnd x)).cast rfl (eo.trans e2.symm)
  have hτ : ∀ s, τ s = k (straight s) := fun s => by
    show collarTwist W.inCollar _ (W.inCollar (halfLineMk 0, x)) = _
    rw [collarTwist_apply W.injective_inCollar]
    show W.inCollar (halfLineMk ((1 - (s : ℝ)) * halfLineCoord (halfLineMk 0) +
      (s : ℝ) * Φ (halfLineCoord (halfLineMk 0))), x) = W.inCollar (halfLineMk (s : ℝ), x)
    rw [halfLineCoord_mk_of_nonneg le_rfl, hΦ0 0 zero_le_one]
    ring_nf
  have hcol : a.Homotopic τ := by
    have h := (SimplyConnectedSpace.paths_homotopic up straight).map k
    refine (h.pathCast (rfl : W.inEnd x = k (halfLineMk 0)) eo).trans (ofEq ?_)
    ext t
    exact (hτ t).symm
  refine ⟨j₁, j₂, a, b, hg, fun _ => rfl, fun _ => rfl, (hcol.hcomp (.refl b)).trans ?_⟩
  have hend : ((F.evalAt (W.outEnd y)).cast rfl hfix.symm).Homotopic (Path.refl (W.outEnd y)) :=
    ofEq (by ext s; exact collarTwist_of_notMem_range hnot _)
  have htr := (Path.Homotopic.map_trans_evalAt F γ).pathCast rfl hfix.symm
  refine ((ofEq ?_).trans htr.symm).trans ((ofEq ?_).trans
    (((Path.Homotopic.refl γ).hcomp hend).trans ⟨Path.Homotopy.transRefl γ⟩))
  · ext t
    show (τ.trans b) t = ((F.evalAt (W.inEnd x)).trans (γ.map hg.continuous_right)) t
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  · ext t
    show ((γ.map (ContinuousMap.id W.carrier).continuous).trans (F.evalAt (W.outEnd y))) t =
      (γ.trans ((F.evalAt (W.outEnd y)).cast rfl hfix.symm)) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl

end BordismB
