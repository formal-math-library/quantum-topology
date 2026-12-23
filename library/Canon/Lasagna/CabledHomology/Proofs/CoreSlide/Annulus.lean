/-
The relators of the born annuli die in the skein lasagna module.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.AnnulusDot
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.DottedFilling
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Sum
import Canon.Lasagna.SphereProduct.Proofs.Dots.AddDiagramClass
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Filling
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Sphere
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree

/-!
# Born annuli next to cores

Cores next to a born sphere with a dot ball on it are, on the one hand, standard with the dotted
annulus as diagram and, on the other hand, the cores with a dotted sphere added in a ball away
from them.  So the annulus with a label on its dot multiplies the class of the cores by the value
of that label on the cap.

## Main results

* `Lasagna.HandleChart.IsCores.mk_evaluate_isDottedAnnulus`: **the annulus relation**.
* `Lasagna.HandleChart.annulusRelators_union_lowDotRelators_subset_ker`: both kinds of annulus
  relators die.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

variable {R : Type} [CommRing R] {N : ℕ}

/-- The diagram without balls and surface, its balls indexed by the empty type. -/
theorem Theory.exists_emptyDiagram (A : Theory.{0} R N) (L : Empty → SphereLink) :
    ∃ Z : Diagram L emptySphereLink, Z.surface.carrier = ∅ ∧
      ∀ (d : Empty → ℤ × ℤ) (v : ∀ e, A.space (L e) (d e)),
        DirectSum.of (fun p => A.space emptySphereLink p) (Z.surface.degree N d)
            (A.evaluate Z d v) =
          DirectSum.of (fun p => A.space emptySphereLink p)
            (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ))
            (A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0) := by
  obtain rfl : L = fun e : Empty => (Fin.elim0 : Fin 0 → SphereLink)
      (Equiv.equivOfIsEmpty Empty (Fin 0) e) := funext fun e => e.elim
  refine ⟨Diagram.empty.reindex _, rfl, fun d v => ?_⟩
  obtain rfl : d = fun e => (Fin.elim0 : Fin 0 → ℤ × ℤ) (Equiv.equivOfIsEmpty Empty (Fin 0) e) :=
    funext fun e => e.elim
  obtain rfl : v = fun e => (Equiv.equivOfIsEmpty Empty (Fin 0) e).elim0 := funext fun e => e.elim
  exact A.of_evaluate_reindex Diagram.empty (Equiv.equivOfIsEmpty Empty (Fin 0)) (fun a => a.elim) Fin.elim0
    fun i => i.elim0

namespace HandleChart

open BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {A : Theory.{0} R N} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The annulus relation.**  The cores of a cable with a further pair, labelled by the value of
a dotted annulus, have the class of the old cores times the value of the dot on the cap. -/
theorem IsCores.mk_evaluate_isDottedAnnulus (h : IsHandleMaps o T g η) {i : Fin m} {r r' : ℝ}
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C)
    {C' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T (addPair k i)}
    (hC' : H.IsCores r' C')
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))}
    (hE : E.IsDottedAnnulus T i) (p : ℤ × ℤ) (x : A.space roundUnknot p) (c : R)
    (hcap : ∀ Ec : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, Ec.IsCap →
      DirectSum.of (fun q => A.space emptySphereLink q) (Ec.surface.degree N fun _ => p)
          (A.evaluate Ec (fun _ => p) fun _ => x) =
        c • DirectSum.of (fun q => A.space emptySphereLink q)
          (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ))
          (A.evaluate Diagram.empty Fin.elim0 fun i => i.elim0))
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    letI := optionOrder Unit
    (SkeinModule.mk ⟨1, fun _ => cable T (addPair k i), C',
        fun _ => E.surface.degree N fun b : Option Unit => b.elim p fun _ => d,
        fun _ => A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
          | none => x
          | some () => v⟩ : SkeinModule A o _) =
      c • SkeinModule.mk ⟨1, fun _ => cable T k, C, fun _ => d, fun _ => v⟩ := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨C₀, hC₀⟩ := H.exists_isCores h k (r := 1 / 2 / 2) (by norm_num)
  obtain ⟨C₁, hC₁⟩ := H.exists_isCores h (addPair k i) hs
  rw [hC'.mk_eq_mk h hC₁, hC.mk_eq_mk h hC₀]
  obtain ⟨G, D, hD, hGball, hGc, hGf, hGn, -, hDb, hDc, hDn⟩ := H.exists_bornFilling h hs i hC₀
  obtain ⟨P, hPc, -, hPf, hPn⟩ := H.exists_bornSurface k i hs
  obtain ⟨bw, hbS, hbo, hbcore, hbin⟩ := H.exists_bornBall (k := k) h hs i
  obtain ⟨b, hb⟩ := h.exists_innerBall hs
  rw [hC₀.2.2.1] at hGc
  -- the dot goes to the middle of the born sphere
  set O := Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ b.toFun ⁻¹' (bw.toFun '' Metric.ball 0 1)
  have hO : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) isOpen_ball bw.isOpen_image_ball
    exact (b.mdifferentiableAt_toFun (ball_subset_closedBall hy)).continuousAt.continuousWithinAt
  have hmid : (3 / 4 : ℝ) • (T i (0, bornArc k i (1 / 2)) : EuclideanSpace ℝ (Fin 4)) ∈ O := by
    have hto := innerBall_apply H h hs hb i 0 (ρ := 3 / 4) (by norm_num)
      (norm_bornArc_lt_one k i (s := 1 / 2) (by norm_num))
    refine ⟨?_, hbo ⟨_, mem_bornSet_shellArg hs (ρ := 3 / 4) (by norm_num) 0 (s := 1 / 2)
      (by norm_num) ?_, hto.2.1.symm⟩⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
    · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show (4 : ℝ) * (1 - 3 / 4) = 1 by norm_num, bornBend_eq_self (by norm_num)]
  obtain ⟨E', hE', hE'O, hE'v⟩ :=
    hE.exists_dottedOn A (D.reindex (Equiv.ofUnique Unit (Fin 1))) hDb hDc hDn hO hmid
  obtain ⟨F, hFw, hFG, hFc, hFf, hFn, hFv⟩ := hD.exists_dotted A h hE' hC₁
  set w := F.ball (.inl 0)
  set X := w.toFun '' Metric.ball 0 1
  set B := bw.toFun '' Metric.ball 0 1
  have hwB : w.image ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hFw y hy, ← congrFun hb]
    exact (hE'O (mem_image_of_mem _ hy)).2
  have hXB : X ⊆ B := (image_mono ball_subset_closedBall).trans hwB
  have hBi : B ⊆ bw.image := image_mono ball_subset_closedBall
  have hCB : ∀ y ∈ H.coreCarrier k (1 / 2 / 2), y ∉ bw.image := fun y hy hy' =>
    disjoint_left.1 hbcore hy' hy
  -- the dot on the born sphere
  have hflat : w.toFun '' closedBall 0 1 ∩ H.bornCarrier k i (1 / 2) = w.toFun '' flatDisc := by
    have hfc : flatDisc ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u hu =>
      mem_closedBall_zero_iff.2 hu.1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, hu, rfl⟩, hy⟩
      obtain ⟨z, hz, e⟩ := ((hD.inter_image h hb).1.subset
        ⟨hGc.symm.subset (Or.inr hy), by
          rw [hFw u hu, ← congrFun hb]
          exact mem_image_of_mem _
            (ball_subset_closedBall (E'.image_subset' none (mem_image_of_mem _ hu)))⟩)
      rw [hFw u hu, ← congrFun hb] at e
      have e' := b.injOn_closedBall (D.carrier_subset' hz)
        (ball_subset_closedBall (E'.image_subset' none (mem_image_of_mem _ hu))) e
      obtain ⟨u', hu', e''⟩ := hE'.inter.subset ⟨mem_image_of_mem _ hu, e' ▸ hz⟩
      exact ⟨u', hu', by rw [hFw u hu, hFw u' (hfc hu'), e'']⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨mem_image_of_mem _ (hfc hu), ?_⟩
      have hz := (hE'.inter.superset (mem_image_of_mem _ hu)).2
      have hy := ((hD.inter_image h hb).1.superset (mem_image_of_mem _ hz)).1
      rw [congrFun hb, ← hFw u (hfc hu), hGc] at hy
      exact hy.resolve_left fun h' =>
        hCB _ h' (hBi (hwB (mem_image_of_mem _ (hfc hu))))
  -- cut along the ball of the born sphere
  have hK : F.surface.Crosses bw emptySphereLink := by
    refine ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    rw [OrientedFramedLink.carrier_empty, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hy, q, rfl⟩
    have hy' := (hFc.subset hy).1
    rw [hGc] at hy'
    rcases hy' with hy' | hy'
    · exact hCB _ hy' (mem_image_of_mem _ (sphere_subset_closedBall q.2))
    · exact bw.sphereMap_notMem_image_ball q (hbo hy')
  obtain ⟨Dc, F₅, hins, h5n, h5s, h5c, h5f, h5v, hDcc⟩ := F.exists_insertion_of_crosses bw
    emptySphereLink (fun y hy => by rw [OrientedFramedLink.carrier_empty] at hy; exact hy.elim)
    (fun j => by rw [Subsingleton.elim j 0]; exact hwB)
    (fun j => by
      rw [Subsingleton.elim j 0, hFG, hGball, disjoint_left]
      rintro _ ⟨y, hy, rfl⟩
      rw [hC₀.2.1 y hy]
      refine hbin _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_of_le_one_right (by norm_num) (mem_closedBall_zero_iff.1 hy))
    hK
  have h5C : ∀ j, F₅.ball (some j) = C₀.ball j := fun j => by
    rw [h5s, Subsingleton.elim j 0, hFG, hGball]
  have hPproj : ∀ q ∈ H.bornFrames k i (1 / 2), q.1.proj ∈ B := fun q hq =>
    hbo (hPc ▸ (P.proj_mem_carrier_of_mem_frames (hPf.symm ▸ hq)).1)
  have h5S : F₅.surface = C₀.surface := by
    refine Surface.ext ?_ ?_ ?_ ?_
    · rw [h5c, hFc, hGc, hC₀.2.2.1]
      ext y
      refine ⟨fun ⟨⟨hy, _⟩, hyB⟩ => hy.resolve_right fun h' => hyB (hbo h'), fun hy => ?_⟩
      exact ⟨⟨Or.inl hy, fun h' => hCB y hy (hBi (hXB h'))⟩, fun h' => hCB y hy (hBi h')⟩
    · rw [F₅.boundary_eq', C₀.boundary_eq']
      congr 1
      ext y
      simp [Option.exists, h5C]
    · rw [h5f, hFf, hGf]
      ext q
      refine ⟨fun ⟨⟨hq, _⟩, hqB⟩ => hq.resolve_right fun h' => hqB (hPproj q h'), fun hq => ?_⟩
      have hy : q.1.proj ∈ H.coreCarrier k (1 / 2 / 2) :=
        hC₀.2.2.1 ▸ (C₀.surface.proj_mem_carrier_of_mem_frames hq).1
      exact ⟨⟨Or.inl hq, fun h' => hCB _ hy (hBi (hXB h'))⟩, fun h' => hCB _ hy (hBi h')⟩
    · rw [h5v, hFn, hGn]
      ext q
      refine ⟨fun ⟨⟨hq, _⟩, hqB⟩ => hq.resolve_right fun h' =>
        hqB (hbo (hPc ▸ P.proj_mem_carrier_of_mem_normal (hPn.symm ▸ h'))), fun hq => ?_⟩
      have hy : q.proj ∈ H.coreCarrier k (1 / 2 / 2) :=
        hC₀.2.2.1 ▸ C₀.surface.proj_mem_carrier_of_mem_normal hq
      exact ⟨⟨Or.inl hq, fun h' => hCB _ hy (hBi (hXB h'))⟩, fun h' => hCB _ hy (hBi h')⟩
  -- the diagram in the ball is a cap
  have hwb : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      bw.toFun ((Dc.ball 0).toFun u) = w.toFun u := fun u hu => by
    rw [← h5n]
    exact (hins.1 0 u hu).symm
  have hDball : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Dc.ball 0).toFun u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u hu =>
    ball_subset_closedBall (Dc.image_subset' 0 (mem_image_of_mem _ hu))
  have hS2 : ∀ y ∈ {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1 / 2 ∧ x 3 = 0},
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y hy =>
    mem_closedBall_zero_iff.2 (by rw [hy.1]; norm_num)
  have hsphere : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      bw.toFun y ∈ H.bornCarrier k i (1 / 2) ↔ ‖y‖ = 1 / 2 ∧ y 3 = 0 := fun y hy => by
    rw [← hbS]
    exact ⟨fun ⟨z, hz, e⟩ => bw.injOn_closedBall (hS2 z hz) hy e ▸ hz,
      fun h' => mem_image_of_mem _ h'⟩
  have hIsCap : (Dc.reindex (Equiv.ofUnique Unit (Fin 1))).IsCap := by
    refine ⟨Subset.antisymm ?_ ?_, ?_⟩
    · rintro _ ⟨⟨u, hu, rfl⟩, hy⟩
      have h' := (hsphere _ (hDball u hu)).2 hy
      rw [hwb u hu] at h'
      obtain ⟨u', hu', e⟩ := hflat.subset ⟨mem_image_of_mem _ hu, h'⟩
      rw [w.injOn_closedBall hu (mem_closedBall_zero_iff.2 hu'.1) e.symm]
      exact mem_image_of_mem _ hu'
    · rintro _ ⟨u, hu, rfl⟩
      have huc := mem_closedBall_zero_iff.2 hu.1
      refine ⟨mem_image_of_mem _ huc, (hsphere _ (hDball u huc)).1 ?_⟩
      show bw.toFun ((Dc.ball 0).toFun u) ∈ _
      rw [hwb u huc]
      exact (hflat.superset (mem_image_of_mem _ hu)).2
    · ext y
      show y ∈ Dc.surface.carrier ↔ _ ∧ y ∉ (Dc.ball 0).toFun '' Metric.ball 0 1
      constructor
      · intro hy
        have hyc := Dc.carrier_subset' hy
        obtain ⟨hy', hy''⟩ := hDcc.subset (mem_image_of_mem _ hy)
        rw [hFc, hGc] at hy'
        refine ⟨(hsphere y hyc).1 (hy'.1.resolve_left fun h' => hCB _ h' hy''), ?_⟩
        rintro ⟨u, hu, rfl⟩
        exact hy'.2 ⟨u, hu, (hwb u (ball_subset_closedBall hu)).symm⟩
      · rintro ⟨hy, hn⟩
        have hyc := hS2 y hy
        have hmem : bw.toFun y ∈ F.surface.carrier ∩ bw.image := by
          refine ⟨hFc.superset ⟨hGc.superset (Or.inr ((hsphere y hyc).2 hy)), ?_⟩,
            mem_image_of_mem _ hyc⟩
          rintro ⟨u, hu, e⟩
          rw [← hwb u (ball_subset_closedBall hu)] at e
          exact hn ⟨u, hu, bw.injOn_closedBall (hDball u (ball_subset_closedBall hu)) hyc e⟩
        obtain ⟨z, hz, e⟩ := hDcc.superset hmem
        exact bw.injOn_closedBall (Dc.carrier_subset' hz) hyc e ▸ hz
  -- the class
  let _ := optionOrder Unit
  let _ := sumOrder (Fin 1) (Fin 1)
  have hval := (A.of_evaluate_reindex Dc (Equiv.ofUnique Unit (Fin 1))
    (fun a b hab => absurd (Subsingleton.elim a b) hab.ne) (fun _ => p) fun _ => x).symm.trans
    (hcap _ hIsCap)
  refine Eq.trans ?_ (((hFv p x d v).symm.trans (congrArg (fun l => SkeinModule.mk
      (LabelledFilling.ofFilling F (Sum.elim (fun _ => p) fun _ => d) l))
      (funext fun i => by cases i <;> rfl))).trans
    (SkeinModule.mk_addDiagram C₀ Dc F₅ h5C h5S F hins (fun _ => p) (fun _ => x) (fun _ => d)
      (fun _ => v) c hval))
  rw [← SkeinModule.oneBallClass_of C₁, ← SkeinModule.oneBallClass_of C₁]
  exact congrArg _ (hE'v _ _).symm

/-- **Both kinds of annulus relators die**, in every map that puts classes of cables at the centre
of their cores. -/
theorem annulusRelators_union_lowDotRelators_subset_ker (H : HandleChart o g η T)
    (h : IsHandleMaps o T g η) (hA : A.IsNeckCutting) (α : Fin m → ℤ)
    (Φ : CableSum A T α →ₗ[R] SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W))
    (hΦ : ∀ (q : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T q.1) d) (r : ℝ)
      (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T q.1),
      H.IsCores r C →
        Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (q, d) v) =
          SkeinModule.mk ⟨1, fun _ => cable T q.1, C, fun _ => d, fun _ => v⟩) :
    annulusRelators A T α ∪ lowDotRelators A T α ⊆ LinearMap.ker Φ := by
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rintro _ (⟨k, i, E, x, d, v, hx, hE, rfl⟩ | ⟨k, i, E, j, x, d, v, hj, hE, rfl⟩)
  all_goals
    obtain ⟨C, hC⟩ := H.exists_isCores h k.1 hs
    obtain ⟨C', hC'⟩ := H.exists_isCores h (k.addPair i).1 hs
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    refine (hΦ k d v _ C hC).trans (Eq.trans ?_ (hΦ (k.addPair i) _ _ _ C' hC').symm)
    refine ((hC.mk_evaluate_isDottedAnnulus h hC' hE _ x 1 (fun Ec hEc => ?_) d v).trans
      (one_smul R _)).symm
    obtain ⟨Z, hZ, hZv⟩ := A.exists_emptyDiagram fun e : Empty => (e.elim : SphereLink)
    rw [one_smul]
    exact (hx Ec hEc Z hZ).trans (hZv _ _)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine (hΦ (k.addPair i) _ _ _ C' hC').trans ?_
    refine (hC.mk_evaluate_isDottedAnnulus h hC' hE _ x 0 (fun Ec hEc => ?_) d v).trans
      (zero_smul R _)
    rw [zero_smul, hA.evaluate_cap_eq_zero hEc hj, map_zero]

end HandleChart

end Lasagna

end
