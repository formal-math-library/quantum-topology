/-
A filling glued with a cylinder whose tangle turns back at the outgoing end has no vector.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Lemmas.WRT.PointStateSpace.Relabel
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Turnbacks in the cylinder

Let the cylinder over a surface with banded points carry a subset whose part in the box of the
heights from `a` on over two neighbouring strands of one cable is connected and isolated in it.
In the gluing with any 3-manifold this is a turnback, so the vector of the union is zero.

## Main definitions

* `WRT.PointFilling.TurnsBackAt F i k k'`: the tangle turns back between two given strands.

## Main results

* `WRT.PointStateSpace.mk_eq_zero_of_hasTurnback`: the vector of a turnback is zero.
* `WRT.PointStateSpace.exists_turnsBackAt`: a turnback in the cylinder is one of the gluing.
* `WRT.PointStateSpace.mk_cylinder_turnback_eq_zero`: so is that of a turnback in the cylinder.
* `WRT.PointStateSpace.isolated_union`: beside a closed set off the box it is isolated.
-/

open scoped Manifold ContDiff
open BordismB Set Manifold

noncomputable section

/-- The tangle of `F` turns back between the strands `k` and `k'` of the banded point `i`. -/
def WRT.PointFilling.TurnsBackAt {S : ExtendedSurface} {P : WRT.BandedPoints S}
    (F : WRT.PointFilling P) (i : Fin P.count) (k k' : Fin (P.colour i)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    let R := F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ
    IsConnected (F.2.2.1 ∩ R) ∧ ∃ U, IsOpen U ∧ F.2.2.1 ∩ U = F.2.2.1 ∩ R

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

/-- The vector of a 3-manifold with a turnback is zero. -/
theorem mk_eq_zero_of_hasTurnback {F : PointFilling P} (h : F.HasTurnback) : mk p A F = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right ?_)
  exact Finsupp.single_mem_supported ℂ 1 h

/-- The box of the heights from `a` on over the piece of the interval of the banded point `i`
covered by the strands `k` to `k'`, in the cylinder. -/
def cylinderBox (P : BandedPoints S) (i : Fin P.count) (k k' : Fin (P.colour i)) (a : ℝ) :
    Set (BordismB.cylinder S.surface).carrier :=
  {w | a ≤ ((cylinderDiffeomorph S.surface w).1 : ℝ) ∧ (cylinderDiffeomorph S.surface w).2 ∈
    P.interval i '' Icc (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1)}

/-- **A turnback in the cylinder**: if the part of `W` in the box over two strands at the outgoing
end is connected and isolated in `W`, then the gluing of a bordism with a subset and the cylinder
with `W` can be made such that the tangle turns back between these strands. -/
theorem exists_turnsBackAt
    {W : Set (BordismB.cylinder S.surface).carrier} {i : Fin P.count} {k k' : Fin (P.colour i)}
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hconn : IsConnected (W ∩ cylinderBox P i k k' a))
    {O : Set (BordismB.cylinder S.surface).carrier} (hO : IsOpen O)
    (hWO : W ∩ O = W ∩ cylinderBox P i k k' a)
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} {U : ExtendedBordismB E.1 S}
    {L : Set U.toBordismB.carrier} {X : ExtendedBordismB E.1 S}
    {j₁ : U.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (h : U.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂)
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (hset : LX = j₁ '' L ∪ j₂ '' W) :
    ∃ (i₁ : U.toBordismB.carrier → U.toBordismB.carrier)
      (i₂ : (BordismB.cylinder S.surface).carrier → U.toBordismB.carrier)
      (hT : P.IsTangle U.toBordismB.outCollar (i₁ '' L ∪ i₂ '' W)),
      U.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) U i₁ i₂ ∧
        PointFilling.TurnsBackAt (⟨E, U, _, hT⟩ : PointFilling P) i k k' := by
  obtain ⟨σ, β, hσ, hβ, hg'⟩ := exists_isGluing_cylinder_shrink U.toBordismB one_pos
  set e := cylinderDiffeomorph S.surface with he
  set φ : ℝ → ℝ := fun t => SmoothReparam.shrink 1 (1 - β t) with hφdef
  obtain ⟨i₁, i₂, hg, hφ⟩ : ∃ (i₁ : U.toBordismB.carrier → U.toBordismB.carrier)
      (i₂ : (BordismB.cylinder S.surface).carrier → U.toBordismB.carrier),
      BordismB.IsGluing U.toBordismB (BordismB.cylinder S.surface) U.toBordismB i₁ i₂ ∧
        ∀ w, i₂ w = U.toBordismB.outCollar (halfLineMk (φ (e w).1), (e w).2) := by
    refine ⟨_, _, hg', fun w => ?_⟩
    have h0 : 0 ≤ 1 - β (e w).1 := by linarith [hβ.le_one (e w).1.2.2]
    show U.toBordismB.outCollar (halfLineMap (SmoothReparam.shrink 1) _, _) = _
    rw [halfLineMap, show halfLineCoord (halfLineMk (1 - β (e w).1)) = 1 - β (e w).1 by
      simp [halfLineMk, halfLineCoord, max_eq_left h0]]
  have hT : P.IsTangle U.toBordismB.outCollar (i₁ '' L ∪ i₂ '' W) :=
    BandedPoints.IsTangle.of_isGluing h.1 hg (hset ▸ hLX)
  refine ⟨i₁, i₂, hT, PointFilling.isGluing_extendedCylinder U hg, ?_⟩
  set G : PointFilling P := ⟨E, U, i₁ '' L ∪ i₂ '' W, hT⟩ with hG
  -- the heights
  have hanti : StrictAnti φ := fun s t hst =>
    SmoothReparam.strictMono_shrink one_pos (sub_lt_sub_left (hβ.strictMono hst) 1)
  have hφ1 : φ 1 = 0 := by simp [φ, hβ.apply_one, SmoothReparam.shrink_zero]
  have hφc : Continuous φ := (SmoothReparam.contDiff_shrink 1).continuous.comp
    (continuous_const.sub hβ.contDiff.continuous)
  have hδ : 0 < φ a := hφ1 ▸ hanti ha.2
  have hoff : ∀ w, (0 : ℝ) < ((e w).1 : ℝ) → w ∉ (BordismB.cylinder S.surface).inCollar ''
      {q | q.1.1 0 = 0} := fun w hw hm => hw.ne' <|
    (mem_inCollar_image_iff_of_cylinder (BordismB.cylinder S.surface) e (fun _ => rfl) w).1 hm
  have hpos : ∀ w ∈ cylinderBox P i k k' a, (0 : ℝ) < ((e w).1 : ℝ) := fun w hw =>
    ha.1.trans_le hw.1
  have hdisj : ∀ w, w ∉ (BordismB.cylinder S.surface).inCollar '' {q | q.1.1 0 = 0} →
      i₂ w ∉ range i₁ := by
    rintro w hw ⟨u, hu⟩
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 hu
    exact hw ⟨_, by simp [halfLineMk], hy.symm⟩
  have hR : (i₁ '' L ∪ i₂ '' W) ∩
      G.flatRectangle i (Skein.cableStrand _ k (-1))
        (Skein.cableStrand _ k' 1) (φ a) = i₂ '' (W ∩ cylinderBox P i k k' a) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩⟩
      obtain ⟨t, ht, hts⟩ : s ∈ φ '' Icc a 1 :=
        intermediate_value_Icc' ha.2.le hφc.continuousOn (hφ1.symm ▸ hs)
      set w := e.symm (⟨t, ha.1.le.trans ht.1, ht.2⟩, P.interval i r)
      have hw : w ∈ cylinderBox P i k k' a := by
        show a ≤ ((e w).1 : ℝ) ∧ (e w).2 ∈ _
        rw [e.apply_symm_apply]
        exact ⟨ht.1, r, hr, rfl⟩
      have hiw : i₂ w = U.toBordismB.outCollar (halfLineMk s, P.interval i r) := by
        rw [hφ, e.apply_symm_apply]
        exact congrArg (fun z => U.toBordismB.outCollar (halfLineMk z, P.interval i r)) hts
      refine ⟨w, ⟨?_, hw⟩, hiw⟩
      rcases hx with hx | ⟨v, hv, hvx⟩
      · exact absurd (image_subset_range _ _ (hiw ▸ hx : i₂ w ∈ i₁ '' L))
          (hdisj w (hoff w (hpos w hw)))
      · rwa [← hg.injective_right (hvx.trans hiw.symm)]
    · rintro _ ⟨w, ⟨hwW, hwR⟩, rfl⟩
      obtain ⟨r, hr, hre⟩ := hwR.2
      refine ⟨Or.inr ⟨w, hwW, rfl⟩, ⟨(φ (e w).1, r), ⟨⟨hφ1.ge.trans (hanti.antitone (e w).1.2.2),
        hanti.antitone hwR.1⟩, hr⟩, ?_⟩⟩
      rw [hφ w, ← hre]
  refine ⟨φ a, hδ, ?_⟩
  show IsConnected ((i₁ '' L ∪ i₂ '' W) ∩ _) ∧ ∃ V, IsOpen V ∧ (i₁ '' L ∪ i₂ '' W) ∩ V =
    (i₁ '' L ∪ i₂ '' W) ∩ _
  rw [hR]
  refine ⟨hconn.image _ hg.continuous_right.continuousOn,
    i₂ '' (O ∩ {w | (0 : ℝ) < ((e w).1 : ℝ)}), ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, ⟨hwO, hw⟩, rfl⟩
    obtain ⟨Φ, hwΦ, hΦ⟩ := hg.isLocalDiffeomorphAt_right w (hoff w hw)
    rw [hΦ hwΦ, show nhds (Φ.toPartialEquiv w) = Filter.map Φ.toPartialEquiv (nhds w) from
      (Φ.toOpenPartialHomeomorph.map_nhds_eq hwΦ).symm]
    refine Filter.mem_map.2 ?_
    filter_upwards [hO.mem_nhds hwO, (isOpen_lt continuous_const (continuous_subtype_val.comp
      (continuous_fst.comp e.continuous))).mem_nhds hw, Φ.open_source.mem_nhds hwΦ] with v h1 h2 h3
    exact ⟨v, ⟨h1, h2⟩, hΦ h3⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, w, ⟨hwO, hw⟩, rfl⟩
      rcases hx with hx | ⟨v, hv, hvx⟩
      · exact absurd (image_subset_range _ _ hx) (hdisj w (hoff w hw))
      · obtain rfl := hg.injective_right hvx
        exact ⟨v, hWO ▸ ⟨hv, hwO⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨Or.inr ⟨w, hw.1, rfl⟩, w, ⟨(hWO.symm ▸ hw).2, hpos w hw.2⟩, rfl⟩

/-- **A turnback in the cylinder kills the vector**: if the part of `W` in the box over two
neighbouring strands at the outgoing end is connected and isolated in `W`, then the vector of
every gluing of a bordism with a subset and the cylinder with `W` is zero. -/
theorem mk_cylinder_turnback_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {W : Set (BordismB.cylinder S.surface).carrier} {i : Fin P.count} {k k' : Fin (P.colour i)}
    (hk : (k : ℕ) + 1 = k') {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hconn : IsConnected (W ∩ cylinderBox P i k k' a))
    {O : Set (BordismB.cylinder S.surface).carrier} (hO : IsOpen O)
    (hWO : W ∩ O = W ∩ cylinderBox P i k k' a)
    {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}} {U : ExtendedBordismB E.1 S}
    {L : Set U.toBordismB.carrier} {X : ExtendedBordismB E.1 S}
    {j₁ : U.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (h : U.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂)
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    (hset : LX = j₁ '' L ∪ j₂ '' W) :
    mk p A (⟨E, X, LX, hLX⟩ : PointFilling P) = 0 := by
  obtain ⟨i₁, i₂, hT, hg, δ, hδ, hturn⟩ := exists_turnsBackAt ha hconn hO hWO h hLX hset
  rw [mk_eq_mk_of_isGluing hp hA h hg hset rfl (hLX' := hT)]
  exact mk_eq_zero_of_hasTurnback ⟨i, k, k', δ, hk, hδ, hturn⟩

/-- A connected subset of the box beside a closed set which avoids the box is isolated, as
`mk_cylinder_turnback_eq_zero` asks. -/
theorem isolated_union {i : Fin P.count} {k k' : Fin (P.colour i)} {a : ℝ}
    {T R : Set (BordismB.cylinder S.surface).carrier} (hT : IsConnected T)
    (hTb : T ⊆ cylinderBox P i k k' a) (hR : IsClosed R)
    (hRb : Disjoint R (cylinderBox P i k k' a)) :
    IsConnected ((T ∪ R) ∩ cylinderBox P i k k' a) ∧
      ∃ O, IsOpen O ∧ (T ∪ R) ∩ O = (T ∪ R) ∩ cylinderBox P i k k' a := by
  have h1 : (T ∪ R) ∩ cylinderBox P i k k' a = T := by
    rw [union_inter_distrib_right, hRb.inter_eq, union_empty, inter_eq_left.2 hTb]
  refine ⟨h1.symm ▸ hT, Rᶜ, hR.isOpen_compl, ?_⟩
  rw [h1, union_inter_distrib_right, inter_compl_self, union_empty,
    inter_eq_left.2 ((hRb.symm.mono_left hTb).subset_compl_right)]

end WRT.PointStateSpace

end
