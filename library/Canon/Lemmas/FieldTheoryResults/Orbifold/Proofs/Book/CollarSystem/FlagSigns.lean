/-
The signs of the triangles of a smoothed flag complex.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PatternFlags

/-!
# The signs of the flags

A motion from the identity does not change the class of the chain of the flags, so the signs of
the moved triangulation make a fundamental cycle of the flags of the pattern itself.  Near the
centre of a triangle this chain is one flag, and the germ of the triangle shows its sign: the
order centre, middle, corner is against the orientation exactly on the positive flags.

## Main results

* `FieldTheoryResults.Orbifold.FlagComplex.isFundamentalCycle_flags`: the cycle of the unmoved flags.
* `FieldTheoryResults.Orbifold.SurfacePattern.sign_flagSimplex`: the signs.
-/

open Set Function Filter Module AlgebraicTopology
open scoped Manifold Topology ContDiff unitInterval
open Manifold.WhitneyPlane (planeOrientation)
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A triangle read from the last corner to the first. -/
def backwards (g : C(stdSimplex ℝ (Fin 3), S.carrier)) : C(stdSimplex ℝ (Fin 3), S.carrier) :=
  g.comp ⟨stdSimplex.map Fin.rev, stdSimplex.continuous_map _⟩

namespace FlagComplex

variable {F : Type} (K : FlagComplex S.carrier F)

/-- A point inside a flag lies in no other. -/
theorem eq_of_tri_eq_interior {f g : F} {y y' : stdSimplex ℝ (Fin 3)} (hy : ∀ c, y c ≠ 0)
    (h : K.tri f y = K.tri g y') : f = g := by
  have hgen := ((K.eq_iff f g y y').1 h).2
  clear h
  induction hgen with
  | rel a b hab =>
    obtain ⟨j, hj, -⟩ := hab
    exact absurd hj (hy j)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The flags, read from the centre, form a fundamental cycle with the signs of the triangulation
by the complex at the end of a motion from the identity. -/
theorem isFundamentalCycle_flags [Fintype F] (H : C(I × S.carrier, S.carrier))
    (h : S.carrier ≃ₜ S.carrier) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = h x)
    (hs : (K.map h).HasSmoothTriangles) (N : (K.map h).VertexNumbering) :
    Manifold.IsFundamentalCycle S.orientation
      (∑ f, Finsupp.single (SingularSimplex.ofMap (backwards (K.tri f)))
        (((N.orderedTriangulation hs).sign (N.flagSimplex f) : ℤˣ) : ℤ)) := by
  classical
  let τ := N.orderedTriangulation hs
  have hz : Manifold.IsFundamentalCycle S.orientation (τ.toTriangulation.signedChain τ.sign) :=
    τ.isFundamentalCycle
  set z : singularChain S.carrier 2 := ∑ f, Finsupp.single
    (SingularSimplex.ofMap (backwards (K.tri f))) ((τ.sign (N.flagSimplex f) : ℤˣ) : ℤ) with hzdef
  have hpush : τ.toTriangulation.signedChain τ.sign =
      singularChainPush 2 (h : C(S.carrier, S.carrier)) z := by
    rw [hzdef, map_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun f _ => (singularChainPush_single_ofMap _ _ _).symm)
    refine (Equiv.sum_comp N.simplexEquiv _).symm.trans (Finset.sum_congr rfl fun f _ => ?_)
    refine congrArg (Finsupp.single · _) (SingularSimplex.ext_toMap fun y => ?_)
    refine Eq.trans ?_ (DFunLike.congr_fun (SingularSimplex.toMap_ofMap
      ((h : C(S.carrier, S.carrier)).comp (backwards (K.tri f)))) y).symm
    exact (DFunLike.congr_fun (TriangulationB.Simplex.toMap_toSSet (N.flagSimplex f)) y).trans
      (N.flagSimplex_toSingular f y)
  have hz' := hpush ▸ hz
  have hid : singularChainPush 2 (ContinuousMap.id S.carrier) z = z := by
    simp [z, map_sum, singularChainPush_single_ofMap]
  have hd : singularChainBoundary S.carrier 2 z = 0 := by
    have hc := hz'.boundary_eq_zero
    have he : z = singularChainPush 2 (h.symm : C(S.carrier, S.carrier))
        (singularChainPush 2 (h : C(S.carrier, S.carrier)) z) := by
      simp only [z, map_sum, singularChainPush_single_ofMap]
      refine Finset.sum_congr rfl fun f _ => congrArg (Finsupp.single · _)
        (congrArg SingularSimplex.ofMap (ContinuousMap.ext fun y => ?_))
      exact (h.symm_apply_apply _).symm
    rw [he, singularChainBoundary_singularChainPush, hc, map_zero]
  have key := singularChainBoundary_prismOperator_succ H 1 z
  rw [show homotopySlice H 1 = (h : C(S.carrier, S.carrier)) from ContinuousMap.ext h1,
    show homotopySlice H 0 = ContinuousMap.id S.carrier from ContinuousMap.ext h0, hid, hd,
    map_zero, sub_zero] at key
  have := hz'.add_singularChainBoundary (-prismOperator H 2 z) rfl
  rwa [map_neg, key, neg_sub, add_sub_cancel] at this

end FlagComplex

namespace SurfacePattern

variable (P : SurfacePattern S)

/-- The weights of a point of the plane of a triangle, the centre at the origin. -/
def planeWeights (z : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + z.1, 1 / 3 + z.2, 1 / 3 - z.1 - z.2]

/-- The germ at the centre is the triangle. -/
theorem centreGerm_of_mem (i : Fin P.card) {z : ℝ × ℝ}
    (hz : planeWeights z ∈ stdSimplex ℝ (Fin 3)) : P.centreGerm i z = P.tri i ⟨_, hz⟩ :=
  dif_pos hz

/-- A point inside a triangle lies in no other. -/
theorem eq_of_tri_eq_interior {i i' : Fin P.card} {y y' : stdSimplex ℝ (Fin 3)}
    (hy : ∀ c, y c ≠ 0) (h : P.tri i y = P.tri i' y') : i' = i ∧ y' = y := by
  suffices key : ∀ a b, EqvGen P.Step a b → (a = (i, y) ↔ b = (i, y)) from
    Prod.ext_iff.1 ((key _ _ (P.eqvGen_step (x := (i, y)) (x' := (i', y')) h)).1 rfl)
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨k, q, ha, rfl⟩ := hab
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e] at ha
      refine absurd ?_ (hy k)
      rw [show y = stdSimplex.map k.succAbove q from ha]
      exact stdSimplex.map_succAbove_apply_self k q
    · refine absurd ?_ (hy (P.mate (a.1, k)).2)
      rw [show y = stdSimplex.map (P.mate (a.1, k)).2.succAbove q from (congrArg Prod.snd e).symm]
      exact stdSimplex.map_succAbove_apply_self _ q
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end SurfacePattern

open SurfacePattern (planeWeights)

/-- The labels of a flag in the plane of its triangle, from the centre to the corner. -/
def flagPlane (j : Fin 6) (k : Fin 3) : ℝ × ℝ :=
  (labelCoord (flagLabel j k.rev) 0 - 1 / 3, labelCoord (flagLabel j k.rev) 1 - 1 / 3)

/-- A point of a flag read in the plane. -/
theorem planeWeights_affine (j : Fin 6) (t : stdSimplex ℝ (Fin 3)) :
    planeWeights (SingularSimplex.affine (flagPlane j) t) =
      flagPlace j (stdSimplex.map Fin.rev t) := by
  have hsum := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hsum
  have hc : ∀ r : Fin 3, flagPlace j (stdSimplex.map Fin.rev t) r =
      t 0 * labelCoord (flagLabel j (Fin.rev 0)) r + t 1 * labelCoord (flagLabel j (Fin.rev 1)) r +
        t 2 * labelCoord (flagLabel j (Fin.rev 2)) r := fun r => by
    rw [← Fin.sum_univ_three (f := fun k => t k * labelCoord (flagLabel j (Fin.rev k)) r)]
    show prismBase (stdSimplex.map (flagLabel j) (stdSimplex.map Fin.rev t)) r = _
    rw [stdSimplex.map_comp_apply]
    exact spanMap_map labelPoint (flagLabel j ∘ Fin.rev) t r
  have hone : ∀ l, labelCoord l 0 + labelCoord l 1 + labelCoord l 2 = 1 := fun l =>
    (Fin.sum_univ_three _).symm.trans (labelPoint l).2.2
  funext r
  rw [SingularSimplex.affine_apply, hc]
  fin_cases r <;> simp [planeWeights, Fin.sum_univ_three, flagPlane]
  · linear_combination (-1 / 3 : ℝ) * hsum
  · linear_combination (-1 / 3 : ℝ) * hsum
  · linear_combination (-1 / 3 : ℝ) * hsum - t 0 * hone (flagLabel j 2) -
      t 1 * hone (flagLabel j 1) - t 2 * hone (flagLabel j 0)

/-- The frame of a flag in the plane is against it exactly on the flags that agree. -/
theorem exists_basis_flag (j : Fin 6) : ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ),
    b.orientation = (if pieceAgrees (flagPiece j) then -planeOrientation else planeOrientation) ∧
      ∀ (i : Fin (finrank ℝ (ℝ × ℝ))) (k : Fin 3), (k : ℕ) = i + 1 →
        b i = flagPlane j k - flagPlane j 0 := by
  set c := finCongr (by simp : finrank ℝ (ℝ × ℝ) = 2)
  set v : Fin (finrank ℝ (ℝ × ℝ)) → ℝ × ℝ :=
    fun i => flagPlane j (c i).succ - flagPlane j 0 with hv
  set e := (Basis.finTwoProd ℝ).reindex (finCongr (by simp : 2 = finrank ℝ (ℝ × ℝ)))
  have hdet : e.det v = if pieceAgrees (flagPiece j) then -1 / 6 else 1 / 6 := by
    rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_two]
    fin_cases j <;> simp [Basis.toMatrix_apply, hv, c, flagPlane, flagLabel, flagPiece, pieceLabel,
      pieceAgrees, labelCoord] <;> norm_num
  obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 (by rw [hdet]; split <;> norm_num) : IsUnit (e.det v))
  refine ⟨Basis.mk hli hspan.ge, ?_, fun i k hk => ?_⟩
  · split_ifs with hj
    · refine (e.orientation_eq_or_eq_neg _).resolve_left fun h => ?_
      have hpos := (e.orientation_eq_iff_det_pos (Basis.mk hli hspan.ge)).1 h.symm
      rw [Basis.coe_mk, hdet, if_pos hj] at hpos
      norm_num at hpos
    · refine ((e.orientation_eq_iff_det_pos (Basis.mk hli hspan.ge)).2 ?_).symm
      rw [Basis.coe_mk, hdet, if_neg hj]
      norm_num
  · rw [Basis.mk_apply, show k = (c i).succ from Fin.ext hk]

namespace SurfacePattern

variable {P : SurfacePattern S}

/-- The sign of a flag. -/
theorem isLocalCycleAt_flag (hP : P.IsSmooth) (f : Fin P.card × Fin 6) :
    ∃ y : stdSimplex ℝ (Fin 3), (∀ c, y c ≠ 0) ∧ Manifold.IsLocalCycleAt S.orientation
      (Finsupp.single (SingularSimplex.ofMap (backwards (P.flagComplex.tri f)))
        (if P.flagComplex.positive f then (-1 : ℤ) else 1)) (P.flagComplex.tri f y) := by
  obtain ⟨i, j⟩ := f
  set g := P.centreGerm i
  set o' : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := if P.positive i then
      Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation
    else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation with ho'
  obtain ⟨Φ, h0, hΦ⟩ := hP.isLocalDiffeomorphAt i
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      q ∈ Φ.source ∧ o'.PreservesAt S.orientation g q :=
    (Φ.open_source.eventually_mem h0).and ((hP.preservesAt i).eventually
      ((hP.isLocalDiffeomorphAt i).contMDiffAt.of_le (by simp)))
  -- a point of the flag near the centre
  let w : ℝ → ℝ × ℝ := fun s => s • flagPlane j 1 + s • flagPlane j 2
  have hw : Continuous w := by fun_prop
  have hw0 : w 0 = 0 := by simp [w]
  obtain ⟨s, ⟨hsrc, hor⟩, hs0, hs1⟩ := ((((hw.tendsto' 0 0 hw0).eventually hev).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  let t₀ : stdSimplex ℝ (Fin 3) := ⟨![1 - 2 * s, s, s],
    fun k => by fin_cases k <;> simp <;> linarith, by simp [Fin.sum_univ_three]; ring⟩
  have ht₀ : ∀ k, 0 < t₀ k := fun k => by
    show 0 < (![1 - 2 * s, s, s] : Fin 3 → ℝ) k
    fin_cases k <;> simp <;> linarith
  have hp : SingularSimplex.affine (flagPlane j) t₀ = w s := by
    have hz : flagPlane j 0 = 0 := by
      fin_cases j <;> simp [flagPlane, flagLabel, flagPiece, pieceLabel, labelCoord]
    rw [SingularSimplex.affine_apply, Fin.sum_univ_three, hz]
    simp [t₀, w]
    rfl
  set D : Set (ℝ × ℝ) := {q | planeWeights q ∈ stdSimplex ℝ (Fin 3)}
  have ha : ∀ t : stdSimplex ℝ (Fin 3), SingularSimplex.affine (flagPlane j) t ∈ D := fun t => by
    show planeWeights (SingularSimplex.affine (flagPlane j) t) ∈ stdSimplex ℝ (Fin 3)
    rw [planeWeights_affine]
    exact (flagPlace j _).2
  have hcont : Continuous planeWeights := continuous_pi fun c => by
    fin_cases c <;> simp [planeWeights] <;> fun_prop
  have hg : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((P.tri i).continuous.comp ((hcont.comp continuous_subtype_val).subtype_mk
      fun q : D => q.2)).congr fun q => (P.centreGerm_of_mem i q.2).symm
  set y : stdSimplex ℝ (Fin 3) := stdSimplex.map Fin.rev t₀ with hy
  have hy0 : ∀ c, y c ≠ 0 := fun c => by
    rw [hy, ← Fin.rev_rev c, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single (Fin.rev c) (fun b hb hne => absurd
        (Fin.rev_injective (Finset.mem_filter.1 hb).2) hne)
      (fun h => absurd (by simp) h)]
    exact (ht₀ _).ne'
  have hgp : g (w s) = P.flagComplex.tri (i, j) y := by
    rw [← hp]
    exact (P.centreGerm_of_mem i (ha t₀)).trans
      (congrArg (P.tri i) (Subtype.ext (planeWeights_affine j t₀)))
  have hpos : ∀ c, 0 < planeWeights (w s) c := fun c => by
    rw [← hp, planeWeights_affine]
    refine lt_of_le_of_ne (stdSimplex.zero_le _ _) fun he => ?_
    rw [flagPlace_apply] at he
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_nonneg (stdSimplex.zero_le y b)
      ((labelPoint (flagLabel j b)).2.1 c)).1 he.symm 2 (Finset.mem_univ _)
    refine (mul_eq_zero.1 h2).elim (hy0 2) ?_
    rw [show flagLabel j 2 = 9 from (by decide : ∀ j : Fin 6, flagLabel j 2 = 9) j]
    show labelCoord 9 c ≠ 0
    fin_cases c <;> simp [labelCoord]
  have hD : D ∈ 𝓝 (w s) := by
    refine mem_of_superset (((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi).preimage
      hcont).mem_nhds (show planeWeights (w s) ∈ univ.pi fun _ => Ioi (0 : ℝ) from
        fun c _ => hpos c)) fun q hq => ⟨fun c => (hq c (mem_univ c)).le, ?_⟩
    simp [planeWeights, Fin.sum_univ_three]
    ring
  have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g (w s) := ⟨Φ, hsrc, hΦ⟩
  obtain ⟨bΔ, hbo, hbv⟩ := exists_basis_flag j
  obtain ⟨L, hL, hLo⟩ := hor
  let L' : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := L
  let bT : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) (w s)) := bΔ
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (g (w s))) :=
    (bT.map L).reindex (finCongr L.finrank_eq)
  refine ⟨y, hy0, ?_⟩
  have hsx : affineSimplexOn hg (flagPlane j) ha =
      SingularSimplex.ofMap (backwards (P.flagComplex.tri (i, j))) := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
    exact (P.centreGerm_of_mem i (ha t)).trans
      (congrArg (P.tri i) (Subtype.ext (planeWeights_affine j t)))
  rw [← hsx, ← hgp]
  refine Manifold.isLocalCycleAt_single_affineSimplexOn_of_eq finrank_euclideanSpace_fin hg hD rfl
    BoundarylessManifold.isInteriorPoint (fun q hq he => ?_) L'.toContinuousLinearEquiv ?_
    (flagPlane j) ha t₀ ht₀ hp b (fun k l hk => ?_) _ ?_
  · rw [show g q = P.tri i ⟨_, hq⟩ from P.centreGerm_of_mem i hq,
      show g (w s) = P.tri i ⟨_, (mem_of_mem_nhds hD : w s ∈ D)⟩ from P.centreGerm_of_mem i _] at he
    have h2 := congrArg Subtype.val
      (P.eq_of_tri_eq_interior (fun c => (hpos c).ne') he.symm).2
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    simp [planeWeights] at e0 e1
    exact Prod.ext e0 e1
  · have h := (hd.mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt (by simp)
    have e : ((L'.toContinuousLinearEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (w s) := ContinuousLinearMap.ext hL
    rw [e]
    exact h
  · have h₁ : b k = L (bT ((finCongr L.finrank_eq).symm k)) := by
      simp only [b, Basis.reindex_apply]
      rfl
    exact h₁.trans (congrArg L (hbv _ l hk))
  · have hb : b.orientation = _root_.Orientation.reindex ℝ _ (finCongr L.finrank_eq)
        (_root_.Orientation.map _ L bT.orientation) := by
      rw [Basis.orientation_reindex, Basis.orientation_map]
      rfl
    have hneg : ∀ v, _root_.Orientation.reindex ℝ _ (finCongr L.finrank_eq)
        (_root_.Orientation.map _ L (-v)) = -_root_.Orientation.reindex ℝ _ (finCongr L.finrank_eq)
          (_root_.Orientation.map _ L v) := fun v =>
      (congrArg _ (_root_.Orientation.map_neg L _)).trans (_root_.Orientation.reindex_neg _ _)
    have hc : (if P.flagComplex.positive (i, j) then (-1 : ℤ) else 1) =
        if (P.positive i == pieceAgrees (flagPiece j)) then -1 else 1 := rfl
    rw [hb, show bT.orientation = _ from hbo, hc]
    cases hi : P.positive i <;> cases hj : pieceAgrees (flagPiece j) <;>
      simp only [ho', hi, if_true, if_false, Bool.false_eq_true] at hLo
    · refine Or.inr ⟨?_, rfl⟩
      exact (neg_neg _).symm.trans (congrArg Neg.neg ((hneg planeOrientation).symm.trans hLo))
    · exact Or.inl ⟨hLo, rfl⟩
    · exact Or.inl ⟨hLo, rfl⟩
    · exact Or.inr ⟨(hneg planeOrientation).trans (congrArg Neg.neg hLo), rfl⟩

/-- **The signs of the flags.** -/
theorem sign_flagSimplex (hP : P.IsSmooth) (H : C(I × S.carrier, S.carrier))
    (h : S.carrier ≃ₜ S.carrier) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = h x)
    (hs : (P.flagComplex.map h).HasSmoothTriangles) (N : (P.flagComplex.map h).VertexNumbering)
    (f : Fin P.card × Fin 6) :
    (N.orderedTriangulation hs).sign (N.flagSimplex f) =
      if P.flagComplex.positive f then -1 else 1 := by
  classical
  obtain ⟨y, hy, hc⟩ := isLocalCycleAt_flag hP f
  set ε : ℤˣ := (N.orderedTriangulation hs).sign (N.flagSimplex f) with hεdef
  set sx := SingularSimplex.ofMap (backwards (P.flagComplex.tri f))
  set p := P.flagComplex.tri f y with hp
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  have hint : (𝓡 2).IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have hε : Manifold.IsLocalCycleAt S.orientation (Finsupp.single sx (ε : ℤ)) p := by
    refine ((Manifold.isFundamentalCycle_iff.1
      (P.flagComplex.isFundamentalCycle_flags H h h0 h1 hs N)).2.2 p hint).of_homologousRel ?_
    refine ⟨0, -∑ f' ∈ Finset.univ.erase f, Finsupp.single
      (SingularSimplex.ofMap (backwards (P.flagComplex.tri f')))
        (((N.orderedTriangulation hs).sign (N.flagSimplex f') : ℤˣ) : ℤ),
      Submodule.neg_mem _ (Submodule.sum_mem _ fun f' hf' =>
        single_mem_singularChainsIn_of_forall_mem _ (fun v hv => ?_) _), ?_⟩
    · rw [SingularSimplex.toMap_ofMap] at hv
      exact (Finset.mem_erase.1 hf').1 (P.flagComplex.eq_of_tri_eq_interior hy hv.symm).symm
    · rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
      abel
  refine Units.ext ?_
  by_contra hne
  have hneg : (ε : ℤ) = -(if P.flagComplex.positive f then (-1 : ℤ) else 1) := by
    rcases Int.units_eq_one_or ε with e | e <;> cases hK : P.flagComplex.positive f <;>
      simp [e, hK] at hne ⊢
  obtain ⟨v, u, hu, hv⟩ := Manifold.IsLocalCycleAt.homologousRel hn hint hc hε
  refine hε.zsmul_not_homologousRel_zero hn hint (two_ne_zero (α := ℤ)) ⟨-v, -u,
    Submodule.neg_mem _ hu, ?_⟩
  rw [map_neg, hv, hneg, Finsupp.single_neg, two_zsmul]
  abel

end SurfacePattern

end FieldTheoryResults.Orbifold
