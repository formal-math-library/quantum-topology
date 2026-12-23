/-
The value of a standard filling next to a dotted born sphere.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Braid
import Canon.Lemmas.Lasagna.CableBraid.Reduction.FixedPush
import Canon.Lemmas.Lasagna.Cutting.Insertion
import Canon.Lemmas.Lasagna.DiagramRenamed
import Canon.Lemmas.Lasagna.DotSlide.Chart
import Canon.Lemmas.Lasagna.Renumber
import Canon.Lemmas.Lasagna.TwoHandle.CabledOut
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Filling
import Canon.Lemmas.Lasagna.TwoHandle.Positions
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush

/-!
# Standard fillings next to dotted born spheres

A standard filling of radius `r / 2` next to a born sphere with a dot ball inside the ball of
radius `r` is standard of radius `r`, and its diagram is that of the filling inserted into an
annulus born along the component with that dot.  So with `N - 1` dots it has the value of the
filling and with fewer dots the value zero.

## Main results

* `Lasagna.HandleChart.exists_dottedAnnulus_hasValue`: the value through a dotted annulus.
* `Lasagna.HandleChart.hasValue_bornSphere`: **the values**.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ}

namespace HandleChart

open BornSphere

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {r : ℝ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {Ls : ι → SphereLink} {G₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {D₀ : Diagram Ls (cable T k)}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}

/-- **The value through a dotted annulus.**  A dotted born sphere next to a standard filling has
the value of a dotted annulus with the value of the filling on its half ball. -/
theorem exists_dottedAnnulus_hasValue (A : Theory.{v} R N) (h : IsHandleMaps o T g η)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hG₀ : H.IsStandard (r / 2) D₀ G₀)
    (hsome : ∀ j, EqOn (F.ball (some j)).toFun (G₀.ball j).toFun (closedBall 0 1))
    (hin : (F.ball none).image ⊆ g '' Metric.ball 0 r)
    (hfar : ∀ p, ‖p‖ ≤ r / 2 → g p ∉ (F.ball none).image)
    (hmiss : Disjoint (F.ball none).image G₀.surface.carrier)
    (hflat : (F.ball none).image ∩ H.bornCarrier k i r = (F.ball none).toFun '' flatDisc)
    (hc : F.surface.carrier = (G₀.surface.carrier ∪ H.bornCarrier k i r) \
      (F.ball none).toFun '' Metric.ball 0 1)
    (hf : F.surface.frames = {q | (q ∈ G₀.surface.frames ∨ q ∈ H.bornFrames k i r) ∧
      q.1.proj ∉ (F.ball none).toFun '' Metric.ball 0 1})
    (hn : F.surface.normal = {u | (u ∈ G₀.surface.normal ∨ u ∈ H.bornNormal k i r) ∧
      u.proj ∉ (F.ball none).toFun '' Metric.ball 0 1}) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i)),
      E.IsDottedAnnulus T i ∧
      letI := optionOrder ι
      letI := optionOrder Unit
      ∀ (p : ℤ × ℤ) (x : A.space roundUnknot p) (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
        Even p.1 →
        H.HasValue A F (fun j : Option ι => j.elim p d) (insertLabel v x)
          (cableClass A T (addPair k i) (DirectSum.of (fun q => A.space (cable T (addPair k i)) q)
            (E.surface.degree N fun b : Option Unit => b.elim p fun _ => D₀.surface.degree N d)
            (A.evaluate E (fun b : Option Unit => b.elim p fun _ => D₀.surface.degree N d)
              fun b => match b with
                | none => x
                | some () => A.evaluate D₀ d v))) := by
  classical
  have hr2 : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hr.1, by linarith [hr.1, hr.2]⟩
  obtain ⟨C, hC⟩ := H.exists_isCores h k hr2
  obtain ⟨G, D, hD, -, hGc, hGf, hGn, -, hDb, hDc, hDn⟩ := H.exists_bornFilling h hr i hC
  obtain ⟨P, hPc, -, hPf, hPn⟩ := H.exists_bornSurface k i hr
  obtain ⟨-, hCb, hCc, hCf, hCn⟩ := id hC
  rw [hCc] at hGc
  rw [hCf] at hGf
  rw [hCn] at hGn
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  obtain ⟨β, hβ⟩ := h.exists_innerBall hr2
  set c := C.ball 0
  set X := (F.ball none).toFun '' Metric.ball 0 1
  set B := b.toFun '' Metric.ball 0 1
  set Bc := c.toFun '' Metric.ball 0 1
  -- the two balls
  have hcβ : EqOn c.toFun β.toFun (closedBall 0 1) := fun p hp => by rw [hβ]; exact hCb p hp
  have hci : c.image = β.image := hcβ.image_eq
  have hct : ∀ u : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      u.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡 4) (𝓡∂ 4) (fun x => g ((r / 2) • x)) u =
        tangentMap (𝓡 4) (𝓡∂ 4) c.toFun u := fun u hu => by
    rw [← hβ]
    exact (tangentMap_eq_of_eqOn_closedBall (fun p hp => hcβ hp) hu (c.mdifferentiableAt_toFun hu)
      (β.mdifferentiableAt_toFun hu)).symm
  have hB : B = g '' Metric.ball 0 r := by
    rw [show B = g '' ((fun p => r • p) '' Metric.ball 0 1) by rw [image_image]; simp only [B, hb],
      image_smul, smul_unitBall hr.1.ne', Real.norm_of_nonneg hr.1.le]
  have hdB : (F.ball none).image ⊆ B := hB ▸ hin
  have hXB : X ⊆ B := (image_mono ball_subset_closedBall).trans hdB
  have hcB : c.image ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(1 / 2 : ℝ) • p, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
    · rw [congrFun hb, smul_smul, hCb p hp, mul_one_div]
  have hBcB : Bc ⊆ B := (image_mono ball_subset_closedBall).trans hcB
  have hcfar : ∀ y ∈ c.image, y ∉ (F.ball none).image ∧ y ∉ H.bornCarrier k i r := by
    rintro _ ⟨p, hp, rfl⟩
    have hn' : ‖(r / 2) • p‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr2.1.le]
      exact mul_le_of_le_one_right hr2.1.le (mem_closedBall_zero_iff.1 hp)
    rw [hCb p hp]
    exact ⟨hfar _ hn', notMem_bornCarrier_half h hr i hn'⟩
  have hcX : ∀ y ∈ c.image, y ∉ X := fun y hy hX =>
    (hcfar y hy).1 (image_mono ball_subset_closedBall hX)
  have hcore : ∀ y ∈ H.coreCarrier k (r / 2), y ∉ Bc := by
    rintro _ hy ⟨p, hp, rfl⟩
    rw [hCb p (ball_subset_closedBall hp)] at hy
    obtain ⟨q, -, e⟩ := H.mem_cable_of_mem_coreCarrier h hr2 (ball_subset_closedBall hp) hy
    exact (mem_ball_zero_iff.1 hp).ne (e ▸ norm_eq_of_mem_sphere q)
  have hcoreG : H.coreCarrier k (r / 2) ⊆ G₀.surface.carrier := fun y hy =>
    hG₀.2.2.1.symm ▸ Or.inl hy
  -- the filling near the sphere of radius `r / 2`
  obtain ⟨hG₀c, hG₀f, hG₀n⟩ := hG₀.inter_image h hβ
  have hG₀sub : ∀ y ∈ G₀.surface.carrier, y ∈ H.coreCarrier k (r / 2) ∨ y ∈ Bc := by
    intro y hy
    rw [hG₀.2.2.1] at hy
    rcases hy with hy | ⟨p, hp, rfl⟩
    · exact Or.inl hy
    rcases (mem_closedBall_zero_iff.1 (D₀.carrier_subset' hp)).lt_or_eq with h1 | h1
    · exact Or.inr ⟨p, mem_ball_zero_iff.2 h1, hCb p (D₀.carrier_subset' hp)⟩
    · obtain ⟨q, hq, e⟩ := D₀.crosses_standard'.1.subset
        ⟨hp, ⟨p, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
      change (q : EuclideanSpace ℝ (Fin 4)) = p at e
      refine Or.inl ?_
      subst e
      show g ((r / 2) • (q : EuclideanSpace ℝ (Fin 4))) ∈ _
      rw [← hCb _ (D₀.carrier_subset' hp), ← hCc]
      exact ((C.crosses' 0).1.superset (mem_image_of_mem _ hq)).1
  have hG₀subN : ∀ u ∈ G₀.surface.normal, u ∈ H.coreNormal k (r / 2) ∨ u.proj ∈ Bc := by
    intro u hu
    rw [hG₀.2.2.2.2] at hu
    rcases hu with hu | ⟨u, hu', rfl⟩
    · exact Or.inl hu
    have hp := D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_normal hu')
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h1 | h1
    · exact Or.inr ⟨u.proj, mem_ball_zero_iff.2 h1, hCb _ hp⟩
    · obtain ⟨q, hq, e⟩ := D₀.crosses_standard'.1.subset
        ⟨D₀.surface.proj_mem_carrier_of_mem_normal hu', ⟨u.proj, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
      obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hq
      have hfr : T.parallelField a.point Complex.I a.1 t ∈ (cable T k).framing := ⟨a, t, rfl⟩
      obtain rfl := DotSlide.normal_unique hu'
        (D₀.crosses_standard'.2.2 (mem_image_of_mem _ hfr)) e.symm
      refine Or.inl ?_
      rw [hct _ hp, ← hCn]
      refine (C.crosses' 0).2.2 ⟨_, hfr, ?_⟩
      exact tangentMap_comp_at _ (c.mdifferentiableAt_toFun hp)
        (Ball.standard.mdifferentiableAt_sphereMap _)
  -- the cut along the ball of radius `r / 2`
  let q : ι ⊕ Fin 1 ≃ Option ι :=
    { toFun := fun s => s.elim some fun _ => none
      invFun := fun s => s.elim (.inr 0) .inl
      left_inv := by
        rintro (j | j)
        · rfl
        · exact congrArg Sum.inr (Subsingleton.elim 0 j)
      right_inv := by rintro (_ | j) <;> rfl }
  obtain ⟨Fs, hFsb, hFsS⟩ := F.exists_reindex
    (L' := Sum.elim Ls fun _ : Fin 1 => roundUnknot) q fun s => by
      rcases s with j | j <;> rfl
  have hsphere : range c.sphereMap ⊆ c.image := range_subset_iff.2 fun p =>
    mem_image_of_mem _ (sphere_subset_closedBall p.2)
  have hK : Fs.surface.Crosses c (cable T k) := by
    obtain ⟨h1, h2, h3⟩ := C.crosses' 0
    rw [hFsS]
    refine ⟨?_, fun u hu => ?_, ?_⟩
    · rw [← h1, hc, hCc]
      ext y
      constructor
      · rintro ⟨⟨hy | hy, -⟩, hy'⟩
        · refine ⟨(hG₀sub y hy).resolve_right fun h' => ?_, hy'⟩
          obtain ⟨z, rfl⟩ := hy'
          exact c.sphereMap_notMem_image_ball z h'
        · exact absurd hy (hcfar y (hsphere hy')).2
      · rintro ⟨hy, hy'⟩
        exact ⟨⟨Or.inl (hcoreG hy), hcX y (hsphere hy')⟩, hy'⟩
    · obtain ⟨a, ha, hfr⟩ := h2 u hu
      rw [hCf] at hfr
      refine ⟨a, ha, hf.symm ▸ ⟨Or.inl (hG₀.2.2.2.1.symm ▸ Or.inl hfr), ?_⟩⟩
      exact hcX _ (mem_image_of_mem c.toFun (sphere_subset_closedBall u.proj.2))
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := h3 (mem_image_of_mem _ hu)
      rw [hCn] at hu'
      exact hn.symm ▸ ⟨Or.inl (hG₀.2.2.2.2.symm ▸ Or.inl hu'), hcX _ (hsphere ⟨u.proj, rfl⟩)⟩
  have hdotc : Disjoint (F.ball none).image c.image :=
    disjoint_left.2 fun y hy hy' => (hcfar y hy').1 hy
  obtain ⟨-, F₂, -, hF₂n, hF₂s, hF₂c, hF₂f, hF₂v, -⟩ := Fs.exists_insertion_of_crosses c
    (cable T k) (fun y hy => by rw [OrientedFramedLink.carrier_empty] at hy; exact hy.elim)
    (fun j => by
      rw [hFsb]
      show (F.ball (some j)).image ⊆ Bc
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨p', hp', e⟩ := hG₀.image_ball_subset hβ j (mem_image_of_mem _ hp)
      exact ⟨p', hp', by rw [hcβ (ball_subset_closedBall hp'), e, hsome j hp]⟩)
    (fun j => by rw [hFsb]; exact hdotc) hK
  rw [hFsS] at hF₂c hF₂f hF₂v
  have hins : IsInsertion D₀ F₂.ball F₂.surface Fs.ball Fs.surface := by
    refine ⟨fun j p hp => ?_, fun j p _ => by rw [hF₂s j], ?_, ?_, ?_⟩
    · rw [hFsb, hF₂n]
      show (F.ball (some j)).toFun p = _
      rw [hsome j hp, hG₀.2.1 j p hp]
      exact (hCb _ (ball_subset_closedBall (D₀.image_subset' j (mem_image_of_mem _ hp)))).symm
    all_goals rw [hFsS, hF₂n]
    · rw [hF₂c]
      refine Subset.antisymm (fun y hy => ?_) (union_subset sdiff_subset ?_)
      · by_cases hy' : y ∈ Bc
        · have hyc : y ∈ c.image := image_mono ball_subset_closedBall hy'
          rw [hc] at hy
          have := hy.1.resolve_right (hcfar y hyc).2
          obtain ⟨z, hz, rfl⟩ := hG₀c.subset ⟨this, hci ▸ hyc⟩
          exact Or.inr ⟨z, hz, hcβ (D₀.carrier_subset' hz)⟩
        · exact Or.inl ⟨hy, hy'⟩
      · rintro _ ⟨z, hz, rfl⟩
        refine hc.superset ⟨Or.inl ?_, hcX _ (mem_image_of_mem _ (D₀.carrier_subset' hz))⟩
        rw [hcβ (D₀.carrier_subset' hz)]
        exact (hG₀c.superset (mem_image_of_mem _ hz)).1
    · rw [hF₂f]
      refine Subset.antisymm (fun Q hQ => ?_) (union_subset (fun Q hQ => hQ.1) ?_)
      · by_cases hy' : Q.1.proj ∈ Bc
        · have hyc : Q.1.proj ∈ c.image := image_mono ball_subset_closedBall hy'
          rw [hf] at hQ
          have := hQ.1.resolve_right fun h' => (hcfar _ hyc).2
            (hPc ▸ (P.proj_mem_carrier_of_mem_frames (hPf.symm ▸ h')).1)
          obtain ⟨Z, hZ, rfl⟩ := hG₀f.subset ⟨this, hci ▸ hyc⟩
          rw [hβ]
          exact Or.inr ⟨Z, hZ, Prod.ext
            (hct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hZ).1)).symm
            (hct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hZ).2)).symm⟩
        · exact Or.inl ⟨hQ, hy'⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        have hz1 := D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hZ).1
        have hz2 := D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hZ).2
        refine hf.superset ⟨Or.inl ?_, hcX _ (mem_image_of_mem c.toFun hz1)⟩
        rw [hG₀.2.2.2.1]
        exact Or.inr ⟨Z, hZ, Prod.ext (hct _ hz1) (hct _ hz2)⟩
    · rw [hF₂v]
      refine Subset.antisymm (fun Q hQ => ?_) (union_subset (fun Q hQ => hQ.1) ?_)
      · by_cases hy' : Q.proj ∈ Bc
        · have hyc : Q.proj ∈ c.image := image_mono ball_subset_closedBall hy'
          rw [hn] at hQ
          have := hQ.1.resolve_right fun h' => (hcfar _ hyc).2
            (hPc ▸ P.proj_mem_carrier_of_mem_normal (hPn.symm ▸ h'))
          obtain ⟨Z, hZ, rfl⟩ := hG₀n.subset ⟨this, hci ▸ hyc⟩
          rw [hβ]
          exact Or.inr ⟨Z, hZ,
            (hct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_normal hZ))).symm⟩
        · exact Or.inl ⟨hQ, hy'⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        have hz1 := D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_normal hZ)
        refine hn.superset ⟨Or.inl ?_, hcX _ (mem_image_of_mem c.toFun hz1)⟩
        rw [hG₀.2.2.2.2]
        exact Or.inr ⟨Z, hZ, hct _ hz1⟩
  -- the rest is standard, and is the born filling less the dot
  have hF₂G : F₂.surface.carrier = G.surface.carrier \ X ∧
      F₂.surface.normal = {u | u ∈ G.surface.normal ∧ u.proj ∉ X} := by
    refine ⟨?_, ?_⟩
    · rw [hF₂c, hc, hGc]
      ext y
      constructor
      · rintro ⟨⟨hy | hy, hyX⟩, hyB⟩
        · exact ⟨Or.inl ((hG₀sub y hy).resolve_right hyB), hyX⟩
        · exact ⟨Or.inr hy, hyX⟩
      · rintro ⟨hy | hy, hyX⟩
        · exact ⟨⟨Or.inl (hcoreG hy), hyX⟩, hcore y hy⟩
        · exact ⟨⟨Or.inr hy, hyX⟩, fun h' => (hcfar y (image_mono ball_subset_closedBall h')).2 hy⟩
    · rw [hF₂v, hn, hGn]
      ext u
      constructor
      · rintro ⟨⟨hu | hu, huX⟩, huB⟩
        · exact ⟨Or.inl ((hG₀subN u hu).resolve_right huB), huX⟩
        · exact ⟨Or.inr hu, huX⟩
      · rintro ⟨hu | hu, huX⟩
        · exact ⟨⟨Or.inl (hG₀.2.2.2.2.symm ▸ Or.inl hu), huX⟩,
            hcore _ (hCc ▸ C.surface.proj_mem_carrier_of_mem_normal (hCn.symm ▸ hu))⟩
        · exact ⟨⟨Or.inr hu, huX⟩, fun h' => (hcfar _ (image_mono ball_subset_closedBall h')).2
            (hPc ▸ P.proj_mem_carrier_of_mem_normal (hPn.symm ▸ hu))⟩
  obtain ⟨D₂, hD₂⟩ := hD.exists_of_agree (F' := F₂) h hb
    (by
      rintro (_ | j)
      · rw [hF₂n]; exact hcB
      · rw [hF₂s, hFsb]; exact hdB)
    (by
      rw [hF₂G.1]
      ext y
      exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, fun h' => hy.2 (hXB h')⟩, hy.2⟩⟩)
    (fun Q hQ => by
      rw [hF₂f, hf, hGf]
      constructor
      · rintro ⟨⟨hQ' | hQ', -⟩, -⟩
        · refine Or.inl ((hG₀.2.2.2.1 ▸ hQ').resolve_right ?_)
          rintro ⟨Z, hZ, rfl⟩
          have hz := D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hZ).1
          exact hQ (hcB ⟨Z.1.proj, hz, hCb _ hz⟩)
        · exact Or.inr hQ'
      · intro hQ'
        refine ⟨⟨hQ'.imp (fun h' => hG₀.2.2.2.1.symm ▸ Or.inl h') _root_.id,
          fun h' => hQ (hXB h')⟩, fun h' => hQ (hBcB h')⟩)
    fun u hu => by
      rw [hF₂G.2]
      exact ⟨fun h' => h'.1, fun h' => ⟨h', fun h'' => hu (hXB h'')⟩⟩
  obtain ⟨Ds, hDs, hDsins⟩ := hD₂.exists_insertion h hins F₂.isIsotopyTo_refl Fs.isIsotopyTo_refl
  -- its diagram, dot first
  let σ : Option Unit ≃ Option (Fin 1) :=
    { toFun := fun s => s.elim (some 0) fun _ => none
      invFun := fun s => s.elim (some ()) fun _ => none
      left_inv := by rintro (_ | ⟨⟩) <;> rfl
      right_inv := by
        rintro (_ | j)
        · rfl
        · exact congrArg some (Subsingleton.elim 0 j) }
  let _ := optionOrder (Fin 1)
  let _ := optionOrder Unit
  obtain ⟨E₀, hE₀b, hE₀S, hE₀v⟩ := A.exists_renamed
    (L' := fun b : Option Unit => b.elim roundUnknot fun _ => cable T k) D₂ σ fun b => by
      rcases b with _ | ⟨⟩ <;> rfl
  have hbr : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ j,
      (D₂.ball j).toFun p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p hp j =>
    ball_subset_closedBall (D₂.image_subset' j (mem_image_of_mem _ hp))
  have hhalf : IsHalfBall (E₀.ball (some ())) := fun p hp => by
    rw [hE₀b]
    show (D₂.ball none).toFun p = _
    refine b.injOn_closedBall (hbr p hp none) (mem_closedBall_zero_iff.2 ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 hp]
    · rw [congrFun hb, congrFun hb, ← hD₂.2.1 none p hp, hF₂n, hCb p hp, smul_smul, mul_one_div]
  set dot := (E₀.ball none).toFun with hdot
  have hdotF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      b.toFun (dot p) = (F.ball none).toFun p := fun p hp => by
    rw [hdot, hE₀b]
    show b.toFun ((D₂.ball (some 0)).toFun p) = _
    rw [congrFun hb, ← hD₂.2.1 (some 0) p hp, hF₂s, hFsb]
    rfl
  have hdotc' : dot '' closedBall 0 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (E₀.image_subset' none).trans ball_subset_closedBall
  have hdotX : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      b.toFun z ∈ X ↔ z ∈ dot '' Metric.ball 0 1 := fun z hz => by
    constructor
    · rintro ⟨u, hu, e⟩
      rw [← hdotF u (ball_subset_closedBall hu)] at e
      exact ⟨u, hu, b.injOn_closedBall (hdotc' (mem_image_of_mem _ (ball_subset_closedBall hu)))
        hz e⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hdotF u (ball_subset_closedBall hu)).symm⟩
  obtain ⟨hD₂c, -, hD₂n⟩ := hD₂.inter_image h hb
  obtain ⟨hDci, -, hDni⟩ := hD.inter_image h hb
  have hE₀c : E₀.surface.carrier = D.surface.carrier \ dot '' Metric.ball 0 1 := by
    rw [hE₀S]
    ext z
    constructor
    · intro hz
      have hzc := D₂.carrier_subset' hz
      obtain ⟨hy, hy'⟩ := hD₂c.superset (mem_image_of_mem _ hz)
      rw [hF₂G.1] at hy
      obtain ⟨z', hz', e⟩ := hDci.subset ⟨hy.1, hy'⟩
      exact ⟨b.injOn_closedBall (D.carrier_subset' hz') hzc e ▸ hz',
        fun h' => hy.2 ((hdotX z hzc).2 h')⟩
    · rintro ⟨hz, hn'⟩
      have hzc := D.carrier_subset' hz
      obtain ⟨hy, hy'⟩ := hDci.superset (mem_image_of_mem _ hz)
      obtain ⟨z', hz', e⟩ := hD₂c.subset
        ⟨hF₂G.1.superset ⟨hy, fun h' => hn' ((hdotX z hzc).1 h')⟩, hy'⟩
      exact b.injOn_closedBall (D₂.carrier_subset' hz') hzc e ▸ hz'
  have hE₀n : E₀.surface.normal =
      {u ∈ D.surface.normal | u.proj ∉ dot '' Metric.ball 0 1} := by
    rw [hE₀S]
    ext u
    constructor
    · intro hu
      have hzc := D₂.carrier_subset' (D₂.surface.proj_mem_carrier_of_mem_normal hu)
      obtain ⟨hy, hy'⟩ := hD₂n.superset (mem_image_of_mem _ hu)
      rw [hF₂G.2] at hy
      obtain ⟨u', hu', e⟩ := hDni.subset ⟨hy.1, hy'⟩
      exact ⟨b.injOn_tangentMap (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hu'))
        hzc e ▸ hu', fun h' => hy.2 ((hdotX _ hzc).2 h')⟩
    · rintro ⟨hu, hn'⟩
      have hzc := D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hu)
      obtain ⟨hy, hy'⟩ := hDni.superset (mem_image_of_mem _ hu)
      obtain ⟨u', hu', e⟩ := hD₂n.subset
        ⟨hF₂G.2.superset ⟨hy, fun h' => hn' ((hdotX _ hzc).1 h')⟩, hy'⟩
      exact b.injOn_tangentMap (D₂.carrier_subset' (D₂.surface.proj_mem_carrier_of_mem_normal hu'))
        hzc e ▸ hu'
  -- the dot meets the diagram in its disc on the straight annulus
  have hfc : flatDisc ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u hu =>
    mem_closedBall_zero_iff.2 hu.1
  have hnotcore : ∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F.ball none).toFun u ∉ H.coreCarrier k (r / 2) := fun u hu h' =>
    disjoint_left.1 hmiss (mem_image_of_mem _ hu) (hcoreG h')
  have hflatD : ∀ u ∈ flatDisc, dot u ∈ D.surface.carrier ∧ dot u ∈ straightAnnulus T k i := by
    intro u hu
    have hborn : b.toFun (dot u) ∈ H.bornCarrier k i r := by
      rw [hdotF u (hfc hu)]
      exact (hflat.superset (mem_image_of_mem _ hu)).2
    obtain ⟨z, hz, e⟩ := hDci.subset
      ⟨hGc.superset (Or.inr hborn),
        mem_image_of_mem _ (hdotc' (mem_image_of_mem _ (hfc hu)))⟩
    have hzd := b.injOn_closedBall (D.carrier_subset' hz)
      (hdotc' (mem_image_of_mem _ (hfc hu))) e
    rw [← hzd]
    refine ⟨hz, (hDc.subset hz).resolve_left ?_⟩
    rintro ⟨a, t, ρ, hρ, rfl⟩
    have hto := innerBall_apply H h hr hb a.1 t hρ a.norm_point_lt
    refine hnotcore u (hfc hu) ⟨a, _, norm_shellArg_le_half hr hρ t, ?_⟩
    rw [← hdotF u (hfc hu), ← e]
    exact hto.2.1
  have hinter : dot '' closedBall 0 1 ∩ D.surface.carrier = dot '' flatDisc := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨u, hu, rfl⟩, hz⟩
      have hy := (hDci.superset (mem_image_of_mem _ hz)).1
      rw [hdotF u hu, hGc] at hy
      obtain ⟨u', hu', e⟩ :=
        hflat.subset ⟨mem_image_of_mem _ hu, hy.resolve_left (hnotcore u hu)⟩
      rw [(F.ball none).injOn_closedBall hu (hfc hu') e.symm]
      exact mem_image_of_mem _ hu'
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨mem_image_of_mem _ (hfc hu), (hflatD u hu).1⟩
  -- straightened
  obtain ⟨f, hfo, hfn, hfs, hfcyl, hfa, hfv⟩ := exists_bornTwist T k i
  obtain ⟨E, hEn, hEs, hES, hEv⟩ := Diagram.exists_fixedPush A E₀ hhalf hfo hfn hfs
  have hcyl : f '' strandCylinders T (fun (a : Strand k) _ => a.point) =
      strandCylinders T fun (a : Strand k) _ => a.point := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    obtain ⟨a, t, ρ, hρ, rfl⟩ := hz
    exact (hfcyl a t ρ hρ).1
  have hcylF : tangentMap (𝓡 4) (𝓡 4) f '' strandCylinderField T (fun (a : Strand k) _ => a.point) =
      strandCylinderField T fun (a : Strand k) _ => a.point := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    obtain ⟨a, t, ρ, hρ, rfl⟩ := hz
    exact (hfcyl a t ρ hρ).2
  have hEdot : ∀ s : Set (EuclideanSpace ℝ (Fin 4)),
      (E.ball none).toFun '' s = f '' (dot '' s) := fun s => by rw [hEn]; exact image_comp f dot s
  refine ⟨E, ⟨hEs ▸ hhalf, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hEdot, hEdot, ← hfa, ← hcyl, ← image_union, ← hDc, ← image_inter (f := ⇑f) f.injective,
      hinter]
  · rw [hEdot, ← hfa]
    refine image_mono ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hflatD u hu).2
  · rw [hEdot, hES, ← hfa, ← hcyl, ← image_union, ← hDc, ← image_sdiff (f := ⇑f) f.injective]
    exact congrArg (fun s => f '' s) hE₀c
  · rw [hES, hEdot]
    show tangentMap (𝓡 4) (𝓡 4) f '' E₀.surface.normal = _
    rw [hE₀n, hDn]
    ext u
    constructor
    · rintro ⟨z, ⟨hz, hn'⟩, rfl⟩
      refine ⟨fun ⟨y, hy, e⟩ => hn' (f.injective e ▸ hy), ?_⟩
      rcases hz with hz | hz
      · exact Or.inl (hcylF.subset (mem_image_of_mem _ hz))
      · exact Or.inr (hfv.subset (mem_image_of_mem _ hz))
    · rintro ⟨hn', hu⟩
      obtain ⟨z, hz, rfl⟩ : u ∈ tangentMap (𝓡 4) (𝓡 4) f '' (strandCylinderField T
          (fun (a : Strand k) _ => a.point) ∪ straightField T k i) := by
        rw [image_union, hcylF, hfv]
        exact hu
      exact ⟨z, ⟨hz, fun h' => hn' (mem_image_of_mem f h')⟩, rfl⟩
  -- the value
  let _ := optionOrder ι
  let _ := sumOrder ι (Fin 1)
  intro p x d v hp
  obtain ⟨DF, hDFb, hDFS, hDFv⟩ := A.exists_renamed
    (L' := fun j : Option ι => j.elim roundUnknot Ls) Ds q.symm fun j => by
      rcases j with _ | j <;> rfl
  have hst : H.IsStandard r DF F := by
    refine ⟨hr, fun j y hy => ?_, ?_, ?_, ?_⟩
    · rw [hDFb, ← hDs.2.1 _ y hy, hFsb, q.apply_symm_apply]
    all_goals rw [← hFsS, hDFS]
    exacts [hDs.2.2.1, hDs.2.2.2.1, hDs.2.2.2.2]
  refine ⟨addPair k i, r, DF, F, transverseIsotopic_refl hst.isTransverse, hst, ?_⟩
  rw [cabledValue_eq]
  refine congrArg (cableClass A T (addPair k i)) ?_
  refine ((hEv _ _).trans ((hE₀v (fun j : Option (Fin 1) => j.elim (D₀.surface.degree N d) fun _ => p)
    (fun j => match j with
      | none => A.evaluate D₀ d v
      | some _ => x) _ _ ?_ ?_ ?_).trans (((congrArg (fun l =>
    DirectSum.of (fun q => A.space (cable T (addPair k i)) q) _ (A.evaluate D₂ _ l))
    (funext fun j => by cases j <;> rfl)).trans
    (A.evaluate_comp' D₀ D₂ Ds hDsins d (fun _ => p) v fun _ => x).symm).trans
      (hDFv (Sum.elim d fun _ => p) _ _ _ ?_ ?_ ?_).symm)))
  · rintro (_ | ⟨⟩) <;> rfl
  · rintro (_ | ⟨⟩) <;> rfl
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) hlt hgt
    · exact absurd hlt (lt_irrefl _)
    · exact hp.mul_right _
    · exact hp.mul_left _
    · exact absurd hlt (lt_irrefl _)
  · rintro (_ | j) <;> rfl
  · rintro (_ | j) <;> rfl
  · rintro (_ | a) (_ | a') hlt hgt
    · exact absurd hlt (lt_irrefl _)
    · exact hp.mul_right _
    · exact hp.mul_left _
    · exact absurd (WithBot.coe_lt_coe.1 hlt) (Sum.Lex.inl_lt_inl_iff.1 hgt).asymm

/-- **The values of a dotted born sphere next to a standard filling.**  With `N - 1` dots it has
the value of the filling, with fewer dots the value zero. -/
theorem hasValue_bornSphere {A : Theory.{v} R N} (hA : A.IsNeckCutting)
    (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (hG₀ : H.IsStandard (r / 2) D₀ G₀)
    (hsome : ∀ j, EqOn (F.ball (some j)).toFun (G₀.ball j).toFun (closedBall 0 1))
    (hin : (F.ball none).image ⊆ g '' Metric.ball 0 r)
    (hfar : ∀ p, ‖p‖ ≤ r / 2 → g p ∉ (F.ball none).image)
    (hmiss : Disjoint (F.ball none).image G₀.surface.carrier)
    (hflat : (F.ball none).image ∩ H.bornCarrier k i r = (F.ball none).toFun '' flatDisc)
    (hc : F.surface.carrier = (G₀.surface.carrier ∪ H.bornCarrier k i r) \
      (F.ball none).toFun '' Metric.ball 0 1)
    (hf : F.surface.frames = {q | (q ∈ G₀.surface.frames ∨ q ∈ H.bornFrames k i r) ∧
      q.1.proj ∉ (F.ball none).toFun '' Metric.ball 0 1})
    (hn : F.surface.normal = {u | (u ∈ G₀.surface.normal ∨ u ∈ H.bornNormal k i r) ∧
      u.proj ∉ (F.ball none).toFun '' Metric.ball 0 1})
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    letI := optionOrder ι
    (∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
      H.HasValue A F (fun j : Option ι => j.elim (0, (N : ℤ) - 1) d) (insertLabel v e)
        (cabledValue A D₀ d v)) ∧
    ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < (N : ℤ) - 1 →
      H.HasValue A F (fun j : Option ι => j.elim p d) (insertLabel v y) 0 := by
  classical
  obtain ⟨E, hE, hval⟩ := exists_dottedAnnulus_hasValue (i := i) (D₀ := D₀) A h hr hG₀ hsome hin
    hfar hmiss hflat hc hf hn
  let _ := optionOrder ι
  let _ := optionOrder Unit
  set α : Fin m → ℤ := fun j => (k.1 j : ℤ) - k.2 j
  have hcls : ∀ (K : (Fin m → ℕ) × (Fin m → ℕ)) (hK : ∀ j, (K.1 j : ℤ) - K.2 j = α j) (q : ℤ × ℤ)
      (z : A.space (cable T K) q), cableClass A T K (DirectSum.of (fun s => A.space (cable T K) s) q z) =
        DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
          (CabledHomology.mk K hK q z) := fun K hK q z => by
    generalize α = β at hK ⊢
    obtain rfl : β = fun j => (K.1 j : ℤ) - K.2 j := funext fun j => (hK j).symm
    exact cableClass_of A T K q z
  have hkα : ∀ j, ((addPair k i).1 j : ℤ) - (addPair k i).2 j = α j :=
    (Multiplicity.addPair (⟨k, fun _ => rfl⟩ : Multiplicity α) i).2
  refine ⟨fun e he => ?_, ?_⟩
  · have hv := hval _ e d v ⟨0, rfl⟩
    rw [hcls (addPair k i) hkα] at hv
    rw [cabledValue_eq, hcls k (fun _ => rfl)]
    convert hv using 2
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span
      (Or.inr (Or.inl ⟨⟨k, fun _ => rfl⟩, i, E, e, _, A.evaluate D₀ d v, he, hE, rfl⟩)))
  · rintro ⟨a, j⟩ y hj
    rcases eq_or_ne a 0 with rfl | ha
    · have hv := hval (0, j) y d v ⟨0, rfl⟩
      rw [hcls (addPair k i) hkα] at hv
      convert hv using 1
      refine ((congrArg (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α) ?_).trans
        (map_zero _)).symm
      exact (Submodule.Quotient.mk_eq_zero (Submodule.span R (cabledRelators A T α))).2
        (Submodule.subset_span (Or.inr (Or.inr
          ⟨⟨k, fun _ => rfl⟩, i, E, j, y, _, A.evaluate D₀ d v, hj, hE, rfl⟩)))
    · obtain ⟨e₀, he₀, hspan⟩ := hA.exists_isDot
      obtain ⟨Φ, hΦ⟩ := (hval _ e₀ d v ⟨0, rfl⟩).exists_linear d v
      obtain ⟨h0, -⟩ | ⟨cy, hy⟩ := hspan (a, j) y
      · exact absurd h0 ha
      have hy0 : DirectSum.of (fun q => A.space roundUnknot q) (a, j) y = 0 := by
        have e := congrArg (fun z : ⨁ q, A.space roundUnknot q => z (a, j)) hy
        simp only [DirectSum.of_eq_same, DirectSum.smul_apply] at e
        rw [DirectSum.of_eq_of_ne _ _ _ (fun e => ha (congrArg Prod.fst e)), smul_zero] at e
        rw [e, map_zero]
      have hv := hΦ (a, j) y
      rwa [hy0, map_zero] at hv

end HandleChart

end Lasagna

end
