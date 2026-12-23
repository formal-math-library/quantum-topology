/-
Irreducible diagrams of a model as tangles of simple diagrams.
-/
import Canon.Bridge.Proofs.Export.Skein.BalancedTrace
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Export.Skein.MulticurveHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Pushforward
import Canon.Skein.MullerFunctoriality

/-!
# Irreducible diagrams give tangles of simple diagrams

An irreducible diagram of a model of a marked surface is carried by the diffeomorphism to a
simple multicurve of the surface, and its class by lifts to a unit multiple of the class of a
tangle of this simple diagram.

## Main results

* `Export.isSimpleMulticurve_of_isIrreducible`: the multicurve is simple.
* `Export.exists_isSimpleDiagramTangle_of_isIrreducible`: the tangle of the diagram.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Canon.MarkedSurface _root_.Skein.HomotopicMulticurves

variable {M : Canon.MarkedSurface} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {P : Set S}

open Classical in
/-- An irreducible diagram is carried by a diffeomorphism to a simple multicurve, whose arcs
leave the boundary transversely. -/
theorem isSimpleMulticurve_of_isIrreducible (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hP : ∀ p, Φ p ∈ P ↔ p ∈ M.marked) (hb : (M.marked : Set M.carrier) ⊆ M.boundary)
    {D : CurveDiagram M} (hD : D.IsIrreducible) (c : Fin D.numCurves → MarkedCurve (𝓡∂ 2) S P)
    (hl : ∀ i, (c i).loop = !D.isArc i)
    (hc : ∀ i, EqOn (c i).toFun (Φ ∘ D.curve i) (paramDomain (D.isArc i))) :
    _root_.Skein.IsSimpleMulticurve (Finset.univ.val.map c) ∧
      ∀ i, (c i).loop = false → ∀ t ∈ ({0, 1} : Set ℝ),
        ((c i).outward t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  have hdom : ∀ i, MarkedCurve.domain (c i).loop = paramDomain (D.isArc i) := fun i => by
    rw [hl]
    cases D.isArc i <;> rfl
  have hpar : ∀ i, ∀ t ∈ MarkedCurve.params (c i).loop, t ∈ paramDomain (D.isArc i) := by
    intro i t ht
    rw [hl] at ht
    cases hi : D.isArc i
    · trivial
    · simpa [MarkedCurve.params, hi, paramDomain] using ht
  -- the velocities are carried by the differential
  let A : ∀ p, EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun p =>
    Φ.mfderivToContinuousLinearEquiv (by simp) p
  have hout : ∀ i, ∀ t ∈ paramDomain (D.isArc i), (c i).outward t = A (D.curve i t)
      ((if t = 1 then (-1 : ℝ) else 1) • curveVelocityWithin M (D.isArc i) (D.curve i) t) := by
    intro i t ht
    have hud : UniqueDiffWithinAt ℝ (paramDomain (D.isArc i)) t :=
      hdom i ▸ uniqueDiffOn_domain _ t (hdom i ▸ ht)
    have hv : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (c i).toFun (MarkedCurve.domain (c i).loop) t (1 : ℝ) =
        A (D.curve i t) (curveVelocityWithin M (D.isArc i) (D.curve i) t) := by
      rw [hdom, mfderivWithin_congr (hc i) (hc i ht),
        mfderiv_comp_mfderivWithin t (Φ.mdifferentiable (by simp) _)
          ((D.isTransverse.contMDiffOn i t ht).mdifferentiableWithinAt (by simp))
          hud.uniqueMDiffWithinAt]
      rfl
    rw [map_smul, MarkedCurve.outward]
    by_cases h : t = 1
    · refine (if_pos h).trans ((congrArg Neg.neg hv).trans ?_)
      simp [h]
      rfl
    · refine (if_neg h).trans (hv.trans ?_)
      simp [h]
      rfl
  have hend : ∀ i, D.isArc i = true → ∀ b, (c i).outward (endParam b) =
      A (D.curve i (endParam b)) (endVelocity M (D.curve i) b) := by
    intro i hi b
    rw [hout i _ (by rw [hi]; exact MarkedSurface.endParam_mem_paramDomain b), hi, endVelocity]
    cases b <;> simp [endParam]
  -- a member of the multicurve is one curve of the diagram
  have hmem : ∀ x : (Finset.univ.val.map c).ToType, ∃ i, c i = x.1 := fun x => by
    simpa using Multiset.coe_mem (x := x)
  have hinj : Injective c := by
    intro i j e
    by_contra hne
    obtain ⟨t, ht⟩ : (innerDomain (D.isArc i)).Nonempty := by
      cases D.isArc i
      · exact univ_nonempty
      · exact nonempty_Ioo.2 zero_lt_one
    have ha : D.isArc j = D.isArc i := by
      have := congrArg MarkedCurve.loop e
      rw [hl, hl] at this
      exact (Bool.not_inj this).symm
    refine hne (hD.1 i j t ht t (ha ▸ ht) (Φ.injective ?_)).1
    have h₁ := hc i (innerDomain_subset _ ht)
    have h₂ := hc j (innerDomain_subset _ (ha ▸ ht))
    exact h₁.symm.trans ((congrFun (congrArg MarkedCurve.toFun e) t).trans h₂)
  choose idx hidx using hmem
  have hidx' : ∀ x y, idx x = idx y → x = y := fun x y e => by
    obtain ⟨a, ⟨k, hk⟩⟩ := x
    obtain ⟨a', ⟨k', hk'⟩⟩ := y
    obtain rfl : a = a' := (hidx ⟨a, k, hk⟩).symm.trans ((congrArg c e).trans (hidx ⟨a', k', hk'⟩))
    have h1 : Multiset.count a (Finset.univ.val.map c) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.1 (Finset.univ.nodup.map hinj) a
    obtain rfl : k = k' := by omega
    rfl
  have hstr : ∀ (p : S) (s : (Finset.univ.val.map c).ToType × ℝ),
      s ∈ _root_.Skein.multicurveStrands (Finset.univ.val.map c) p →
      s.2 ∈ paramDomain (D.isArc (idx s.1)) ∧ Φ (D.curve (idx s.1) s.2) = p := by
    rintro p ⟨x, t⟩ ⟨ht, he⟩
    rw [← hidx x] at ht he
    exact ⟨hpar _ t ht, (hc _ (hpar _ t ht)).symm.trans he⟩
  have hoff : ∀ p ∉ P, (_root_.Skein.multicurveStrands (Finset.univ.val.map c) p).Subsingleton := by
    rintro p hp ⟨x, t⟩ hs ⟨x', t'⟩ hs'
    obtain ⟨ht, he⟩ := hstr p _ hs
    obtain ⟨ht', he'⟩ := hstr p _ hs'
    have hin : ∀ i, ∀ r ∈ paramDomain (D.isArc i), Φ (D.curve i r) = p →
        r ∈ innerDomain (D.isArc i) := fun i r hr e =>
      (mem_innerDomain_or_eq_endParam hr).resolve_right fun ⟨hi, b, hb⟩ =>
        hp (e ▸ (hP _).2 (hb ▸ D.isTransverse.end_mem_marked hi b))
    obtain ⟨hij, k, hk⟩ := hD.1 _ _ t (hin _ t ht he) t' (hin _ t' ht' he')
      (Φ.injective (he.trans he'.symm))
    obtain rfl : x = x' := hidx' x x' hij
    refine Prod.ext rfl ?_
    show t = t'
    have h₁ := hs.1
    have h₂ := hs'.1
    simp only [← hidx x, hl] at h₁ h₂
    obtain rfl : k = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        cases hi : D.isArc (idx x)
        · simp only [hi, MarkedCurve.params, Bool.not_false, if_true, mem_Ico] at h₁ h₂
          constructor <;> linarith
        · have := hin _ t ht he
          have := hin _ t' ht' he'
          simp only [hi, innerDomain, cond_true, mem_Ioo] at *
          constructor <;> linarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    simpa using hk.symm
  refine ⟨⟨fun p => ⟨?_, fun hp => ?_⟩, hoff, ?_⟩, fun i hi t ht => ?_⟩
  · rintro ⟨x, t⟩ hs ⟨x', t'⟩ hs' hne
    refine ⟨fun hp => ?_, fun hp => absurd (hoff p hp hs hs') hne⟩
    obtain ⟨ht, he⟩ := hstr p _ hs
    obtain ⟨ht', he'⟩ := hstr p _ hs'
    obtain ⟨hi, b, rfl⟩ := (D.isTransverse.mem_marked_iff ht).1 ((hP _).1 (he.symm ▸ hp))
    obtain ⟨hi', b', rfl⟩ := (D.isTransverse.mem_marked_iff ht').1 ((hP _).1 (he'.symm ▸ hp))
    have hpt : D.curve (idx x) (endParam b) = D.curve (idx x') (endParam b') :=
      Φ.injective (he.trans he'.symm)
    dsimp only
    rw [← hidx x, ← hidx x', hend _ hi, hend _ hi', ← hpt]
    intro hray
    have hne0 : ∀ i, D.isArc i = true → ∀ b, endVelocity M (D.curve i) b ≠ 0 := fun i hi b h0 => by
      refine D.isTransverse.2.2.1 i (endParam b)
        (by rw [hi]; exact MarkedSurface.endParam_mem_paramDomain b) ?_
      rw [hi]
      rw [endVelocity] at h0
      exact (smul_eq_zero.1 h0).resolve_left (by cases b <;> norm_num)
    obtain ⟨r, hr, he''⟩ := ((SameRay.sameRay_map_iff (A _).toLinearEquiv).1
      hray).exists_pos_left (hne0 _ hi b) (hne0 _ hi' b')
    refine D.isTransverse.2.2.2.2.2.2.2 _ _ hi' hi b' b hpt.symm ?_ r hr he''.symm
    rintro ⟨hxx, rfl⟩
    obtain rfl : x' = x := hidx' x' x hxx
    exact hne rfl
  · exact (Set.encard_le_one_iff_subsingleton.2 (hoff p hp)).trans (by norm_num)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    have himg : (c i).toFun '' paramDomain (D.isArc i) = Φ '' D.component i := by
      rw [(hc i).image_eq, CurveDiagram.component, image_comp]
    have hrange : range (c i).toFun = Φ '' D.component i := by
      rw [← himg]
      cases hi : D.isArc i
      · exact image_univ.symm
      · refine Subset.antisymm ?_ (image_subset_range _ _)
        rintro _ ⟨t, rfl⟩
        exact ⟨_, (projIcc 0 1 zero_le_one t).2,
          ((c i).2.2.1 (show (c i).loop = false by simp [hl, hi]) t).symm⟩
    have key : ∀ e : Metric.closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding e →
        e '' {z | ‖(z : ℂ)‖ = 1} = range (c i).toFun →
        ((∀ z, e z ∉ P) ∨ (D.isArc i = true ∧ ∀ z, e z ∈ P → e z = (c i).toFun 0)) → False := by
      intro e he hcirc hmark
      refine hD.2 i ⟨Φ.symm ∘ e, Φ.symm.toHomeomorph.isEmbedding.comp he, ?_, ?_⟩
      · rw [image_comp, hcirc, hrange, ← image_comp,
          show (Φ.symm : S → M.carrier) ∘ Φ = id from funext Φ.symm_apply_apply, image_id]
      · have hempty : (Φ.symm ∘ e) '' {z | ‖(z : ℂ)‖ < 1} ∩ (M.marked : Set M.carrier) = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
          have hzP : e z ∈ P := by
            have := (hP _).2 hm
            rwa [comp_apply, Φ.apply_symm_apply] at this
          rcases hmark with h | ⟨-, h⟩
          · exact h z hzP
          · obtain ⟨w, hw, hwe⟩ := hcirc.superset (mem_range_self (0 : ℝ))
            obtain rfl : w = z := he.injective (hwe.trans (h z hzP).symm)
            exact (ne_of_lt (show ‖(w : ℂ)‖ < 1 from hz)) hw
        rw [hempty, ncard_empty]
        exact Nat.zero_le _
    refine ⟨fun ⟨_, _, e, he, hcirc, hm⟩ => key e he hcirc (Or.inl hm),
      fun ⟨hloop, _, _, e, he, hcirc, hm⟩ => key e he hcirc (Or.inr ⟨?_, hm⟩)⟩
    simpa [hl] using hloop
  · obtain ⟨b, rfl⟩ : ∃ b, t = endParam b := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hi' : D.isArc i = true := by simpa [hl] using hi
    have hbd : (𝓡∂ 2).IsBoundaryPoint (D.curve i (endParam b)) :=
      hb (D.isTransverse.end_mem_marked hi' b)
    rw [hend i hi' b]
    intro h0
    refine (D.isTransverse.2.2.2.1 i hi' b).2 hbd ?_
    set w := A (D.curve i (endParam b)) (endVelocity M (D.curve i) b)
    have h1 := Canon.Skein.mfderiv_apply_zero_of_isBoundaryPoint (h := Φ.symm)
      (x := Φ (D.curve i (endParam b))) (Φ.symm.mdifferentiable (by simp) _)
      ((Canon.Skein.isBoundaryPoint_diffeomorph Φ _).2 hbd)
      (by rw [Φ.symm_apply_apply]; exact hbd) w h0
    have h2 := mfderiv_comp (D.curve i (endParam b))
      (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
    rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at h2
    refine Eq.trans ?_ h1
    exact congrArg (fun L => (L (endVelocity M (D.curve i) b) : EuclideanSpace ℝ (Fin 2)) 0) h2

/-- The class by lifts of an irreducible diagram of a model is carried to a unit multiple of the
class of a tangle of a simple diagram, with the carried curves. -/
theorem exists_isSimpleDiagramTangle_of_isIrreducible
    {oS : _root_.Manifold.Orientation (𝓡∂ 2) S} (hM : M.BoundaryMarked)
    (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hP : ∀ p, Φ p ∈ P ↔ p ∈ M.marked)
    (hj : _root_.Skein.IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation) oS
      (M.punctured : Set M.carrier)ᶜ P Φ)
    (hid : _root_.Skein.IsMarkedInclusion (_root_.Manifold.Orientation.ofOther M.orientation)
      (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
      (M.punctured : Set M.carrier)ᶜ id)
    {k : Type*} [CommRing k] (v : kˣ) {D : CurveDiagram M} (hD : D.IsIrreducible) :
    ∃ (T : _root_.Skein.MarkedTangle (𝓡∂ 2) P) (c : Fin D.numCurves → MarkedCurve (𝓡∂ 2) S P)
      (z : kˣ), IsSimpleDiagramTangle T (fun i => (c i).loop) (fun i => (c i).toFun) ∧ (∀ i, (c i).loop = !D.isArc i) ∧
      (∀ i, EqOn (c i).toFun (Φ ∘ D.curve i) (paramDomain (D.isArc i))) ∧
      _root_.Skein.MullerSkein.map hj k (v ^ 2) (_root_.Skein.MullerSkein.map hid k (v ^ 2)
        (liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v hD.1.flatLink)) =
        (z : k) • _root_.Skein.MullerSkein.mk oS P k (v ^ 2) T := by
  have hcurve : ∀ i, ∃ c : MarkedCurve (𝓡∂ 2) S P, c.loop = (!D.isArc i) ∧
      EqOn c.toFun (Φ ∘ D.curve i) (paramDomain (D.isArc i)) := fun i => by
    have hd : MarkedCurve.domain (!D.isArc i) = paramDomain (D.isArc i) := by
      cases D.isArc i <;> rfl
    rw [← hd]
    refine exists_markedCurve (fun h t => congrArg Φ (D.isTransverse.periodic (by simpa using h) t))
      (hd ▸ Φ.contMDiff.comp_contMDiffOn (D.isTransverse.contMDiffOn i)) (fun t ht h0 => ?_)
      (fun h => ⟨(hP _).2 (D.isTransverse.end_mem_marked (by simpa using h) false),
        (hP _).2 (D.isTransverse.end_mem_marked (by simpa using h) true)⟩)
      fun t ht h => D.isTransverse.notMem_marked (i := i) ?_ ((hP _).1 h)
    · rw [hd] at ht h0
      refine D.isTransverse.2.2.1 i t ht ?_
      rw [mfderiv_comp_mfderivWithin t (Φ.mdifferentiable (by simp) _)
        ((D.isTransverse.contMDiffOn i t ht).mdifferentiableWithinAt (by simp))
        ((hd ▸ uniqueDiffOn_domain _ :
          UniqueDiffOn ℝ (paramDomain (D.isArc i))) t ht).uniqueMDiffWithinAt] at h0
      exact (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
        ((DFunLike.congr_fun h0 (1 : ℝ)).trans (map_zero _).symm)
    · cases hi : D.isArc i
      · trivial
      · exact ht.resolve_left (by simp [hi])
  choose c hl hc using hcurve
  set H₀ := (Link.exists_isLiftHeight hM hD.1.flatLink).choose_spec.2.choose_spec
  refine ⟨((liftTangle hM H₀).image hid).image hj, c,
    v ^ liftExponent hD.1.flatLink
      (fieldHeight (Link.exists_isLiftHeight hM hD.1.flatLink).choose hD.1.flatLink),
    ?_, hl, hc, ?_⟩
  · obtain ⟨hs, ht⟩ := isSimpleMulticurve_of_isIrreducible Φ hP
      (fun _ hx => hM hx) hD c hl hc
    have hd : ∀ i, MarkedCurve.domain (c i).loop = paramDomain (D.isArc i) := fun i => by
      rw [hl]
      cases D.isArc i <;> rfl
    refine ⟨⟨c, fun i => ⟨rfl, rfl⟩, hs, ht⟩,
      fieldHeight (Link.exists_isLiftHeight hM hD.1.flatLink).choose hD.1.flatLink, _,
      H₀.width_pos, fun i => ⟨?_, fun h => ?_⟩, ?_⟩
    · rw [hd]
      exact H₀.contDiffOn i
    · exact H₀.periodic i (show D.isArc i = false by simpa [hl] using h)
    · ext q
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_liftTangle_iff hM H₀).1 hp
        exact mem_iUnion.2 ⟨i, (t, r), ⟨(hd i).superset ht, hr⟩, Prod.ext (hc i ht) rfl⟩
      · intro hq
        obtain ⟨i, ⟨t, r⟩, ⟨ht, hr⟩, rfl⟩ := mem_iUnion.1 hq
        have ht' : t ∈ paramDomain (D.isArc i) := (hd i).subset ht
        refine ⟨_, ⟨_, (mem_liftTangle_iff hM H₀).2 ⟨i, t, ht', r, hr, rfl⟩, rfl⟩, ?_⟩
        exact Prod.ext (hc i ht').symm rfl
  · have hmap := fun T => Classical.choose_spec
      (_root_.Skein.MullerSkein.exists_algHom_image hid k (v ^ 2)) T
    have hmap' := fun T => Classical.choose_spec
      (_root_.Skein.MullerSkein.exists_algHom_image hj k (v ^ 2)) T
    rw [liftValue, map_smul, map_smul]
    exact congrArg (((v ^ _ : kˣ) : k) • ·)
      ((congrArg (_root_.Skein.MullerSkein.map hj k (v ^ 2)) (hmap _)).trans (hmap' _))

end Export

end
