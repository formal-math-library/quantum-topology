/-
Lemmas only: the two sides of a small finger of a marked diagram have partners.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.FingerValues
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.TranslatePartners
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws

/-!
# Small fingers of marked diagrams

A small finger of the upper circles in bands off the basepoints and marks gives birth to two
crossings.  The triangles through the top of the two waves give a filtered chain map with units from
the generators to their translates, and the lens between the new crossings gives units of the
differential.  The domains between matched generators vanish at the marks.  So all groups stay the
same, and the diagrams before and after the finger have partners for each other.

## Main results

* `ComparisonTheorems.HatHomology.AgreeAlongTriangles.exists_haveSameGroups_birth`: the groups at a birth.
* `ComparisonTheorems.HatHomology.eventually_hasPartners_finger`: small fingers.
-/

open Set Function Filter Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Based
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve topPoint)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (IsBirthCrossing IsBirthWindows IsWindowData IsTranslateBy exists_birthAngles
  not_transGen_self_of_finger IsTangencyAt)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace ComparisonTheorems.HatHomology

section Birth

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
  {Δ : MultiAnalyticData N} {i j l : Fin n} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {z : Finset N.Surface} {θ : N.Generator j l} {P : GradedPart (N.pair i j hij) z}
  {P' : GradedPart (N.pair i l hil) z}
  {T : N.Surface → N.Surface} {p p' : N.Surface} {k₀ i₀ : Fin N.d} {lo₀ hi₀ : ℝ}
  {Q K : Set N.Surface} {circ : N.Surface → Fin N.d} {lo hi : N.Surface → ℝ}
  {ch : N.Surface → OpenPartialHomeomorph (univ : Set N.Surface) ℂ}
  {qq : N.Surface → ZMod 4 → N.Surface} {side : N.Surface → ℤ}

/-- **A birth keeps all groups** of graded parts that agree along the triangles, at some pair of
paths in any two generic sets. -/
theorem AgreeAlongTriangles.exists_haveSameGroups_birth (h : AgreeAlongTriangles θ P P')
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (N.curve i c)) (hadm : N.IsAdmissible)
    (hcr : IsBirthCrossing (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k₀ i₀ T p p')
    (hfar : IsWindowData (N.curve i) (N.curve j) Q K circ lo hi ch qq)
    (hwQ : range N.w ∪ z ⊆ Q) (hcK : Disjoint (circleSet (N.curve l)) K)
    (hK₀ : N.curve i k₀ (Circle.exp lo₀) ∈ K ∧ N.curve i k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : N.Surface → ℤ,
      (∀ u ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
        ∀ u' ∈ connectedComponentIn
          ((univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l)) u,
            f u' = f u) →
      ∀ m n : ℤ, HasJump f (N.curve i k₀) hi₀ m → HasJump f (N.curve i k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q,
        v ∈ connectedComponentIn (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) u →
          f v - f u = (side v - side u) * (m - n))
    (hW : IsBirthWindows (N.curve i) (N.curve j) circ lo hi T p p' k₀ lo₀ hi₀)
    (hpair : HasHatPairUnits (N.pair i l hil) p p')
    (hone : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
            (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ K, P K ∧ ∀ (x : N.Generator i j) (v : N.Generator i l),
            IsTranslateBy (N.curve i) T x.1 v.1 →
            (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
              x.1 θ.1 v.1).ncard = 1)
    {o : Systems (Δ.pairData i j hij)} {o' : Systems (Δ.pairData i l hil)}
    (hm : HasGenericHatMap Δ hij hjl hil o o' θ)
    (Good Good' : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop)
    (hG : (Δ.pairData i j hij).HoldsForGenericPath Good)
    (hG' : (Δ.pairData i l hil).HoldsForGenericPath Good') :
    ∃ J J', Good J ∧ Good' J' ∧ P.HaveSameGroups o J P' o' J' := by
  classical
  obtain ⟨E, par, par', e, hx, hx', hxT, hm₁, hm₂, hpts, hwc, hwc₀, hinj⟩ :=
    exists_birthAngles hcr hfar hW
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  have : Finite E := Finite.of_injective (fun m => e (.inr (.inl m)))
    fun m m' h => Sum.inl_injective (Sum.inr_injective (e.injective h))
  have : Finite ↥(univ : Set (N.Generator i j)) := inferInstance
  set e' : ↥(univ : Set (N.Generator i j)) ⊕ (E ⊕ E) ≃ ↥(univ : Set (N.Generator i l)) :=
    (Equiv.sumCongr (Equiv.Set.univ _) (Equiv.refl _)).trans (e.trans (Equiv.Set.univ _).symm)
  have hoff : ∀ a : Fin n, ∀ b : Fin n, ∀ q ∈ z,
      q ∉ (⋃ k, range (N.curve a k)) ∪ ⋃ k, range (N.curve b k) := fun a b q hq hm =>
    hz q hq (hm.elim (fun h => mem_iUnion.2 ⟨a, h⟩) fun h => mem_iUnion.2 ⟨b, h⟩)
  -- paths with a chain map of triangles and units
  obtain ⟨O, hO, hone⟩ := hone
  obtain ⟨V, hV, hVN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hpair (Δ.pairData i l hil))
  obtain ⟨J₁, ⟨o₁, -⟩, J₂, ⟨o₂, -⟩, J₃, ⟨o₃, n₃⟩, p₁, p₂, p₃, ⟨g₁, -, d₁⟩, ⟨g₃, s₃, d₃⟩, Pr, hPr,
    hF⟩ := hm _ _ (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (hadm.pair hil)) _ hG')
      (holdsForGenericPath_orbitSigns_square (hasHatSquareZero (hadm.pair hij)) _ hG) _
      (inter_mem hO hV)
  obtain ⟨L, ⟨hL, W, hLW⟩, hR⟩ := hone J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃
    (fun K => Pr K ∧ ∃ W, IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ W K) fun W hW => by
    obtain ⟨hne, S, hS, hd, hSP⟩ := hPr W hW
    exact ⟨hne, S, hS, hd, fun K hK => ⟨hSP K hK, W, K.2⟩⟩
  obtain ⟨F, hFne, hFunit, hcomm⟩ := hF L hL
  have unit : ∀ x, IsUnit (F (single x 1) (e' (.inl x))) := fun x =>
    hFunit x _ (hR x.1 _ ⟨_, fun k => ⟨_, rfl⟩, hx x.1, hxT x.1⟩)
  have unit' : ∀ m, IsUnit (hatSigned o' J₃ (single (e' (.inr (.inl m))) 1) (e' (.inr (.inr m)))) :=
    fun m => by
      obtain ⟨R, h₁, h₂⟩ := hpts m
      exact hVN ⟨n₃, p₃⟩ s₃ o' _ _ R h₁ h₂
  -- the domains of the entries
  have hdisc : ∀ y y', hatSigned o' J₃ (single y 1) y' ≠ 0 →
      ∃ (φ : WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) y.1.1 y'.1.1)
        (f : N.Surface → ℤ), IsDomain (range ∘ N.curve i) (range ∘ N.curve l) φ f ∧
        (∀ v ∈ range N.w, f v = 0) ∧ ∀ v ∈ (univ \ (circleSet (N.curve i) ∪
          circleSet (N.curve j))) \ circleSet (N.curve l), 0 ≤ f v := fun y y' hy => by
    obtain ⟨φ, f, hf, hfw, hnn⟩ := exists_domain_of_hatSigned_ne_zero _ p₃ o' hy
    exact ⟨φ, f, hf, hfw, fun v hv => hnn v fun hv' =>
      hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩
  have hzero := fun x v s t => eqOn_zero_of_finger (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) hfar (subset_union_left.trans hwQ) hcK
    (hadm.pair hij) hK₀ hside (x := x) (v := v) (s := s) (t := t)
  refine ⟨J₁, J₃, g₁, g₃, fun U hU m => ?_⟩
  refine nonempty_levels_equiv_of_matching (d₁ o) (d₃ o') hcomm e' unit unit' ?_
    (P.isFilteredMap_hatSigned (hoff i j) o p₁) (P'.isFilteredMap_hatSigned (hoff i l) o' p₃)
    (h.isFilteredMap hz Δ hLW hFne) (fun x hx₀ => ?_) (fun m hm => ?_) hU m
  · refine not_transGen_self_of_finger (N.isCurveFamily_curve i) (N.isCurveFamily_curve j)
      (N.isCurveFamily_curve l) hfar (w := range N.w) (subset_union_left.trans hwQ) hcK
      (hadm.pair hij) hK₀ hside
      (sx := Sum.elim (fun x => x.1.1) fun m => (e' (.inr (.inl m))).1.1)
      (tg := fun q => (e' (Sum.map id Sum.inr q)).1.1)
      (par := fun i => par (Sum.map (·.1) id i)) (par' := fun i => par' (Sum.map (·.1) id i))
      (by rintro (x | m); exacts [hx x.1, hm₁ m]) (by rintro (x | m); exacts [hx' x.1, hm₂ m])
      (fun i => hwc _) (fun i => hwc₀ _)
      (fun i j h => (Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩) (hinj _ _ h)) ?_
    rintro (x | m) q ⟨hne, hq⟩
    · obtain ⟨f, hf, hfw, hnn, -⟩ := h.exists_domain Δ hLW (hFne x _ hq)
      exact ⟨hne, f, Or.inl ⟨_, Or.inl hf⟩, hfw, hnn⟩
    · obtain ⟨φ, f, hf, hfw, hnn⟩ := hdisc _ _ hq
      exact ⟨hne, f, Or.inr ⟨φ, hf⟩, hfw, hnn⟩
  · obtain ⟨f, hf, hfw, hnn, -, hA⟩ := h.exists_domain Δ hLW (hFne x _ (unit x).ne_zero)
    rw [Finset.sum_eq_zero fun q hq => hzero _ _ _ _ (hx x.1) (hx' x.1) (hwc _) (hwc₀ _)
      (Or.inl ⟨_, Or.inl hf⟩) hfw hnn (hwQ (Or.inr hq)), sub_zero] at hA
    exact (hA hx₀).2.ge
  · obtain ⟨φ, f, hf, hfw, hnn⟩ := hdisc _ _ (unit' m).ne_zero
    obtain ⟨μ, hμ, -⟩ := FarFloer.Based.TR.existsUnique_isMaslovIndex (D := N.pair i l hil) φ
    have hA := (P'.sub_eq hm hμ hf).2
    rw [Finset.sum_eq_zero fun q hq => hzero _ _ _ _ (hm₁ m) (hm₂ m) (hwc _) (hwc₀ _)
      (Or.inr ⟨φ, hf⟩) hfw hnn (hwQ (Or.inr hq)),
      Finset.sum_eq_zero fun k _ => hfw _ (mem_range_self k), sub_zero] at hA
    exact (sub_eq_zero.1 hA).le

end Birth

variable {D : BasedDiagram} {z : Finset D.Surface} {Q : Set D.Surface}
  {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}

/-- **Small fingers of marked diagrams.**  The diagrams before and after a small finger of the upper
circles, in bands off the basepoints, the marks and a witness, have partners for each other. -/
theorem eventually_hasPartners_finger (hz : ∀ p ∈ z, p ∉ circleSet D.lower)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ z ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun i => D.lower i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      HasPartners ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩
          ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩ ∧
        HasPartners ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩
          ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have hwave : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 → ∀ p ∈ z, p ∉ circleSet (bandCurve G v) :=
    fun v hv p hp hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      obtain ⟨t, rfl⟩ := (hG.range_bandCurve _ k).le hk
      exact hG.notMem k (t, _) ((FloerAnalysis.Isotopy.abs_wave_le _ t).trans_lt hv)
        (Or.inl (Or.inr hp))
  -- the marks may join the witness
  have hQ' : ((z : Set D.Surface) ∪ Q).Finite := z.finite_toSet.union hQ
  have hG' : IsBandFamily (range D.w ∪ ((z : Set D.Surface) ∪ Q)) G := by rwa [← union_assoc]
  have hwit' : IsCircleWitness (range D.w) ((z : Set D.Surface) ∪ Q) D.lower (bandCurve G 0) := by
    obtain ⟨hd, F, F', hF, hF', hw⟩ := hwit
    refine ⟨?_, F, F', hF, hF', hw.mono subset_union_right⟩
    rw [← union_assoc, union_right_comm]
    exact hd.union_left
      (disjoint_left.2 fun p hp h => h.elim (hz p hp) (hwave 0 (by simp) p hp))
  obtain ⟨δ, hδ, hcount⟩ := hasFingerCounts_of_isTangencyAt hQ' hwit' hG' W
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * a| < 1 := by
    have h : Tendsto (fun c : ℝ => |c * a|) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    exact nhdsWithin_le_nhds (h.eventually_lt_const one_pos)
  filter_upwards [eventually_fingerData hc₀ hQ' hwit' hG' W hδ, hcount,
    eventually_fingerTriples hQ' hwit' hG' W, hsmall, self_mem_nhdsWithin]
    with c hdata hc htri hca (hc0 : 0 < c) hX hxX hY hxY
  obtain ⟨hadX, hadY, p, p', T, k₀, lo₀, hi₀, Qf, K, circ, lo, hi, ch, qq, side, hu, hT, hcr, hW,
    hfar, hwQ, hcK, hK₀, hside⟩ := hdata hX hxX hY hxY
  -- the triple of the finger
  obtain ⟨⟨hXY, h3, M⟩, -⟩ := htri hX hxX hY hxY
  set N := withTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData N
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e => by
    have : c * a = 0 := by linarith [congrArg Prod.fst e]
    exact mul_ne_zero hc0.ne' ha this
  have hv : |c * a| + |(0 : ℝ)| < 1 := by simpa using hca
  have hv' : |-(c * a)| + |(0 : ℝ)| < 1 := by simpa using hca
  let θ : N.Generator 1 2 := ⟨_, M.mem⟩
  obtain ⟨obc, hobc⟩ := Isotopy.exists_system_topCycle (D := N.pair 1 2 (by decide)) (G := G)
    ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp (Or.inl (Or.inl h))⟩
    hv' hv hne (fun _ => rfl) (fun _ => rfl) (Δ.pairData 1 2 (by decide)) ⟨θ, mem_univ _⟩ rfl
  have hθ : HasNearCycle Δ (show (1 : Fin 3) ≠ 2 by decide) obc θ := fun O hO =>
    (hobc _ (Δ.holdsForGenericPath_isGoodPath (p := 4) (by norm_num) (by norm_num)
      (show (1 : Fin 3) ≠ 2 by decide) (M.admissible.pair (by decide))) O hO).imp
        fun J h => ⟨h.1, h.2.2.1, h.2.2.2⟩
  have hbase : HasTamedTriangleBase Δ 0 1 2 := hasTamedTriangleBase_of_tamed
    FarFloer.Signs.hasTamedTriangleSystems Δ (by decide) (by decide) (by decide)
  have hjumps : HasAllJumps (N.curve 1) (N.curve 2) (range N.w ∪ z) θ.1 :=
    hasAllJumps_bandCurve ⟨hG.isBand, hG.eq_of_apply_eq,
      fun i p hp hm => hG.notMem i p hp (Or.inl hm)⟩ hv' hv hne M.mem.1 M.mem.2
  have hoff : ∀ p ∈ z, p ∉ ⋃ i, ⋃ k, range (N.curve i k) := by
    intro p hp hm
    obtain ⟨i, hm⟩ := mem_iUnion.1 hm
    fin_cases i
    exacts [hz p hp hm, hwave _ hv' p hp hm, hwave _ hv p hp hm]
  have h₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (0 : Fin 3) ≠ 2 := by decide
  have key := fun (o : Systems (Δ.pairData 0 1 h₁)) (o' : Systems (Δ.pairData 0 2 h₂))
      (hm : HasGenericHatMap Δ h₁ (by decide) h₂ o o' θ) (P : GradedPart (N.pair 0 1 h₁) z)
      (P' : GradedPart (N.pair 0 2 h₂) z)
      (h : AgreeAlongTriangles θ P P') =>
    h.exists_haveSameGroups_birth hoff M.admissible hcr hfar
      ((union_subset_union_right _ subset_union_left).trans hwQ) hcK hK₀ hside hW hu
      ((hc hX hxX hY hxY T hT).1 hXY h3 M.admissible Δ) hm
  have hI : IsPathIndependent ⟨N.pair 0 1 h₁, z⟩ := isPathIndependent hadX
    fun p hp h => h.elim (hz p hp) (hwave _ hv' p hp)
  have hI' : IsPathIndependent ⟨N.pair 0 2 h₂, z⟩ := isPathIndependent hadY
    fun p hp h => h.elim (hz p hp) (hwave _ hv p hp)
  refine ⟨hasPartners_of_pairs hI hI' (Δ.pairData 0 1 h₁) (Δ.pairData 0 2 h₂) fun o' => ?_,
    hasPartners_of_pairs hI' hI (Δ.pairData 0 2 h₂) (Δ.pairData 0 1 h₁) fun o => ?_⟩
  · obtain ⟨o, ho⟩ := exists_firstSystem_hatMap (hij := h₁) M.admissible hasHatSignedEnds hbase
      M.joined hθ (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG hv hv')) M.span' o'
    refine ⟨o, fun P' => ?_⟩
    obtain ⟨P, hP⟩ := exists_gradedPart_first (hij := h₁) (hil := h₂) (θ := θ) (by decide) hoff
      hjumps P'
    refine ⟨P, fun Good Good' h h' => ?_⟩
    obtain ⟨J, J', hJ, hJ', f⟩ := key o o' ho P P' hP Good Good' h h'
    exact ⟨J, J', hJ, hJ', fun U hU m => ⟨(f U hU m).some.symm⟩⟩
  · obtain ⟨o', ho⟩ := exists_thirdSystem_hatMap (hil := h₂) M.admissible hasHatSignedEnds hbase
      M.joined hθ (Or.inr (FarFloer.Signs.hasLoopsIn_bandCurve hG hv' hv)) M.span o
    refine ⟨o', fun P => ?_⟩
    obtain ⟨P', hP⟩ := exists_gradedPart_second (hij := h₁) (hil := h₂) (θ := θ) (by decide) hoff
      hjumps P
    refine ⟨P', fun Good' Good h' h => ?_⟩
    obtain ⟨J, J', hJ, hJ', f⟩ := key o o' ho P P' hP Good Good' h h'
    exact ⟨J', J, hJ', hJ, f⟩

end ComparisonTheorems.HatHomology

end
