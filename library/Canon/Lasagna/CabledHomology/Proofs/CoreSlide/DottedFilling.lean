/-
A standard filling with a dot ball taken out of its surface.
-/
import Canon.Lasagna.CabledHomology.Proofs.CoreSlide.Evaluation
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.Straight
import Canon.Lemmas.Lasagna.Cutting.Insertion
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.OneBallClass
import Canon.Lemmas.Lasagna.UnitBall.Image

/-!
# Dotted standard fillings

A ball on the surface of a standard filling, carried there from a dotted diagram, leaves a standard
filling for the dotted diagram, so its class is that of the cores with the value of the dotted
diagram as label.

## Main results

* `Lasagna.HandleChart.IsStandard.exists_dotted`: **the dotted filling and its class**.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ} {R : Type} [CommRing R] {N : ℕ}

/-- **The dotted filling.**  Its class is that of the cores labelled by the value of the dotted
diagram. -/
theorem IsStandard.exists_dotted (A : Theory.{0} R N) {K : SphereLink}
    {D : Diagram (fun _ : Fin 1 => K) (cable T k)}
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => K}
    (hG : H.IsStandard r D G) (h : IsHandleMaps o T g η)
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) (cable T k)}
    (hE : (D.reindex (Equiv.ofUnique Unit (Fin 1))).IsDottedOn E)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) :
    ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        (Sum.elim (fun _ : Fin 1 => roundUnknot) fun _ : Fin 1 => K),
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (F.ball (.inl 0)).toFun p = g (r • (E.ball none).toFun p)) ∧
      F.ball (.inr 0) = G.ball 0 ∧
      F.surface.carrier = G.surface.carrier \ (F.ball (.inl 0)).toFun '' Metric.ball 0 1 ∧
      F.surface.frames = {q | q ∈ G.surface.frames ∧
        q.1.proj ∉ (F.ball (.inl 0)).toFun '' Metric.ball 0 1} ∧
      F.surface.normal = {v | v ∈ G.surface.normal ∧
        v.proj ∉ (F.ball (.inl 0)).toFun '' Metric.ball 0 1} ∧
      letI := sumOrder (Fin 1) (Fin 1)
      letI := optionOrder Unit
      ∀ (p : ℤ × ℤ) (x : A.space roundUnknot p) (d : ℤ × ℤ) (v : A.space K d),
        (SkeinModule.mk (LabelledFilling.ofFilling (A := A) F
            (Sum.elim (fun _ => p) fun _ => d) fun i => match i with
              | .inl _ => x
              | .inr _ => v) : SkeinModule A o _) =
          SkeinModule.mk ⟨1, fun _ => cable T k, C,
            fun _ => E.surface.degree N fun b : Option Unit => b.elim p fun _ => d,
            fun _ => A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
              | none => x
              | some () => v⟩ := by
  obtain ⟨hr, hGb, hGc, hGf, hGn⟩ := id hG
  obtain ⟨b, hb⟩ := h.exists_innerBall hr
  rw [← hb] at hGc hGf hGn
  obtain ⟨U, hU, hcU, hsm, hinj, hpres, hint⟩ := b.exists_open'
  set dot := (E.ball none).toFun
  have hdc : dot '' closedBall 0 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (E.image_subset' none).trans ball_subset_closedBall
  obtain ⟨w, hw⟩ := (E.ball none).exists_image (o' := o) hU (hdc.trans hcU) hsm hinj
    (fun x hx _ => hpres x hx) fun x hx _ => hint x hx
  have hwi : ∀ s : Set (EuclideanSpace ℝ (Fin 4)), w.toFun '' s = b.toFun '' (dot '' s) :=
    fun s => by rw [hw, image_comp]
  have hmd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      MDifferentiableAt (𝓡 4) (𝓡∂ 4) b.toFun y := fun y hy => b.mdifferentiableAt_toFun hy
  have hsph : w.sphereMap = b.toFun ∘ (E.ball none).sphereMap :=
    funext fun q => congrFun hw q
  obtain ⟨hci, -, -⟩ := hG.inter_image h hb
  -- the dot is away from the ball of `G`
  have hout : Disjoint (G.ball 0).image w.image := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hmem
    obtain ⟨q, hq, e⟩ := (hwi _).subset hmem
    have hDp := ball_subset_closedBall (D.image_subset' 0 (mem_image_of_mem _ hp))
    rw [hGb 0 p hp, ← congrFun hb] at e
    have e' := hinj (hcU (hdc hq)) (hcU hDp) e
    have hE0 : (E.ball (some ())).toFun p = (D.ball 0).toFun p := hE.ball_eq () hp
    refine disjoint_left.1 (E.disjoint' (Option.some_ne_none ()).symm) hq ?_
    rw [e', ← hE0]
    exact mem_image_of_mem _ hp
  have hrange : range (E.ball none).sphereMap ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    range_subset_iff.2 fun q => hdc (mem_image_of_mem _ (sphere_subset_closedBall q.2))
  have hK : G.surface.Crosses w roundUnknot := by
    obtain ⟨h1, h2, h3⟩ := E.crosses' none
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · have e1 : D.surface.carrier ∩ range (E.ball none).sphereMap =
          (E.ball none).sphereMap '' roundUnknot.carrier := by
        refine Eq.trans ?_ h1
        rw [hE.carrier]
        ext y
        refine ⟨fun hy => ⟨⟨hy.1, ?_⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
        obtain ⟨q, rfl⟩ := hy.2
        exact (E.ball none).sphereMap_notMem_image_ball q
      rw [hsph, range_comp, ← inter_eq_self_of_subset_right (image_mono hrange : _ ⊆ b.image),
        ← inter_assoc, show G.surface.carrier ∩ b.toFun '' closedBall 0 1 = _ from hci, ← (hinj.mono hcU).image_inter D.carrier_subset' hrange, e1, image_comp]
    · obtain ⟨a, ha, hfr⟩ := h2 v hv
      have hD := (hE.frames.subset hfr).1
      refine ⟨a, ha, hGf.symm ▸ Or.inr ⟨_, hD, Prod.ext ?_ ?_⟩⟩
      · rw [hw]
        exact (tangentMap_comp_at (I := 𝓡 4)
          (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
          (hmd _ (hdc (mem_image_of_mem dot (sphere_subset_closedBall v.proj.2))))
          ((E.ball none).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
      · rw [hsph]
        exact (tangentMap_comp_at v (hmd _ (hrange ⟨v.proj, rfl⟩))
          ((E.ball none).mdifferentiableAt_sphereMap v.proj)).symm
    · rintro _ ⟨v, hv, rfl⟩
      rw [hGn, hsph]
      refine Or.inr ⟨_, (hE.normal.subset (h3 (mem_image_of_mem _ hv))).1, ?_⟩
      exact (tangentMap_comp_at v (hmd _ (hrange ⟨v.proj, rfl⟩))
        ((E.ball none).mdifferentiableAt_sphereMap v.proj)).symm
  -- the cut
  obtain ⟨G', hG'b, hG'S⟩ := G.exists_reindex
    (L' := Sum.elim (Fin.elim0 : Fin 0 → SphereLink) fun _ : Fin 1 => K)
    (Equiv.emptySum (Fin 0) (Fin 1)) fun s => by
      rcases s with j | j
      · exact j.elim0
      · rfl
  obtain ⟨-, F₂, -, hF₂n, hF₂s, hF₂c, hF₂f, hF₂v, -⟩ := G'.exists_insertion_of_crosses w
    roundUnknot (fun x hx => by rw [OrientedFramedLink.carrier_empty] at hx; exact hx.elim) (fun j => j.elim0)
    (fun j => by rw [hG'b, Subsingleton.elim (Equiv.emptySum (Fin 0) (Fin 1) (.inr j)) 0]; exact hout)
    (hG'S ▸ hK)
  rw [hG'S] at hF₂c hF₂f hF₂v
  let q : Fin 1 ⊕ Fin 1 ≃ Option (Fin 1) :=
    { toFun := fun s => s.elim (fun _ => none) some
      invFun := fun s => s.elim (.inl 0) .inr
      left_inv := by rintro (j | j) <;> simp [Subsingleton.elim j 0]
      right_inv := by rintro (_ | j) <;> rfl }
  obtain ⟨F, hFb, hFS⟩ := F₂.exists_reindex
    (L' := Sum.elim (fun _ : Fin 1 => roundUnknot) fun _ : Fin 1 => K) q fun s => by
      rcases s with j | j <;> rfl
  have hFw : F.ball (.inl 0) = w := (hFb _).trans hF₂n
  have hFG : F.ball (.inr 0) = G.ball 0 :=
    (hFb _).trans ((hF₂s 0).trans (by rw [hG'b]; rfl))
  refine ⟨F, fun p _ => by rw [hFw, hw]; exact congrFun hb _, hFG, by rw [hFw, hFS, hF₂c],
    by rw [hFw, hFS, hF₂f], by rw [hFw, hFS, hF₂v], ?_⟩
  let _ := sumOrder (Fin 1) (Fin 1)
  let _ := optionOrder Unit
  intro p x d v
  -- it is standard
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  let e' : Fin 2 ≃ Option Unit := (finSuccEquiv 1).trans (Equiv.optionCongr (Equiv.ofUnique _ _))
  obtain ⟨F₃, hF₃b, hF₃S⟩ := F.exists_reindex
    (L' := fun j : Fin 2 => (e' j).elim roundUnknot fun _ => K) e fun j => by
      fin_cases j <;> rfl
  have he : @StrictMono _ _ _ (sumOrder (Fin 1) (Fin 1)).toPreorder e := fun a c hac => by
    fin_cases a <;> fin_cases c <;> first | exact absurd hac (by decide) | exact Sum.Lex.inl_lt_inr _ _
  have he' : StrictMono e' := fun a c hac => by
    fin_cases a <;> fin_cases c <;> first | exact absurd hac (by decide) | exact WithBot.bot_lt_coe _
  have hst : H.IsStandard r (E.reindex e') F₃ := by
    have hX : w.toFun '' Metric.ball 0 1 = b.toFun '' (dot '' Metric.ball 0 1) := hwi _
    have hdU : dot '' Metric.ball 0 1 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      (image_mono ball_subset_closedBall).trans hdc
    have hsep : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (b.toFun y ∈ b.toFun '' (dot '' Metric.ball 0 1) ↔ y ∈ dot '' Metric.ball 0 1) :=
      fun y hy => ⟨fun ⟨z, hz, e⟩ => hinj (hcU (hdU hz)) (hcU hy) e ▸ hz, mem_image_of_mem _⟩
    have hcore : ∀ y ∈ H.coreCarrier k r, y ∉ b.toFun '' (dot '' Metric.ball 0 1) := by
      rintro _ hy ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      have hz := E.image_subset' none (mem_image_of_mem dot (ball_subset_closedBall hu))
      rw [hb] at hy
      obtain ⟨c, -, e⟩ := H.mem_cable_of_mem_coreCarrier h hr (ball_subset_closedBall hz) hy
      exact (mem_ball_zero_iff.1 hz).ne (e ▸ norm_eq_of_mem_sphere c)
    refine ⟨hr, fun j y hy => ?_, ?_, ?_, ?_⟩
    · rw [hF₃b]
      match j with
      | 0 =>
        show (F.ball (.inl 0)).toFun y = g (r • (E.ball none).toFun y)
        rw [hFw, hw]
        exact congrFun hb _
      | 1 =>
        show (F.ball (.inr 0)).toFun y = g (r • (E.ball (some ())).toFun y)
        rw [hFG, hGb 0 y hy]
        exact congrArg (fun z => g (r • z)) (hE.ball_eq () hy).symm
    all_goals rw [← hb, hF₃S, hFS]
    · rw [hF₂c, hGc, hX, union_sdiff_distrib, (disjoint_left.2 hcore).sdiff_eq_left]
      show _ = _ ∪ b.toFun '' E.surface.carrier
      rw [hE.carrier]
      congr 1
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hn⟩
        exact mem_image_of_mem _ ⟨hz, fun h' => hn (mem_image_of_mem _ h')⟩
      · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hz, fun h' => hn ((hsep z (D.carrier_subset' hz)).1 h')⟩
    · rw [hF₂f, hGf, hX]
      show _ = _ ∪ Prod.map _ _ '' E.surface.frames
      rw [hE.frames]
      ext Q
      constructor
      · rintro ⟨hQ | ⟨Z, hZ, rfl⟩, hn⟩
        · exact Or.inl hQ
        · exact Or.inr ⟨Z, ⟨hZ, fun h' => hn (mem_image_of_mem _ h')⟩, rfl⟩
      · rintro (hQ | ⟨Z, ⟨hZ, hn⟩, rfl⟩)
        · exact ⟨Or.inl hQ, hcore _
            (hC.2.2.1 ▸ (C.surface.proj_mem_carrier_of_mem_frames (hC.2.2.2.1.symm ▸ hQ)).1)⟩
        · exact ⟨Or.inr ⟨Z, hZ, rfl⟩, fun h' => hn ((hsep _ (D.carrier_subset'
            (D.surface.proj_mem_carrier_of_mem_frames hZ).1)).1 h')⟩
    · rw [hF₂v, hGn, hX]
      show _ = _ ∪ tangentMap (𝓡 4) (𝓡∂ 4) b.toFun '' E.surface.normal
      rw [hE.normal]
      ext Q
      constructor
      · rintro ⟨hQ | ⟨Z, hZ, rfl⟩, hn⟩
        · exact Or.inl hQ
        · exact Or.inr ⟨Z, ⟨hZ, fun h' => hn (mem_image_of_mem _ h')⟩, rfl⟩
      · rintro (hQ | ⟨Z, ⟨hZ, hn⟩, rfl⟩)
        · exact ⟨Or.inl hQ, hcore _
            (hC.2.2.1 ▸ C.surface.proj_mem_carrier_of_mem_normal (hC.2.2.2.2.symm ▸ hQ))⟩
        · exact ⟨Or.inr ⟨Z, hZ, rfl⟩, fun h' => hn ((hsep _ (D.carrier_subset'
            (D.surface.proj_mem_carrier_of_mem_normal hZ))).1 h')⟩
  -- its class
  let dd : Option Unit → ℤ × ℤ := fun b => b.elim p fun _ => d
  let lab : ∀ b : Option Unit, A.space (b.elim roundUnknot fun _ => K) (dd b) := fun b => match b with
    | none => x
    | some () => v
  refine (SkeinModule.mk_eq_mk_ofFilling
    (⟨2, fun j => (e' j).elim roundUnknot fun _ => K, F₃, fun j => dd (e' j),
      fun j => lab (e' j)⟩ : LabelledFilling A o _) F e he (fun j => by fin_cases j <;> rfl)
    (fun j y _ => by rw [hF₃b]) hF₃S.symm _ _ (fun j => by fin_cases j <;> rfl)
    (fun j => by fin_cases j <;> rfl)).symm.trans ((hst.mk_eq h hC _ _).trans ?_)
  rw [← SkeinModule.oneBallClass_of C, ← SkeinModule.oneBallClass_of C]
  exact congrArg _ (A.of_evaluate_reindex E e' he' dd lab)

end Lasagna.HandleChart

end
