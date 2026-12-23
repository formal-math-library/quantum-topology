import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareRealised
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Existence

/-!
# Nice diagrams in which given squares become stacks

From a system of polygons with given squares between marked regions, next to sheltered regions, fingers and slides of the beta circles lead to a nice system in
which each square is a stack of squares: its four corners are crossings at the same places, the
rungs at both ends are beta edges with base points beyond, and the crossings between along the
alpha circle are new. The alpha circles stay, and so do the beta curves near the closed rungs at
the two ends, provided that the beta circle through such a rung has more than two crossings. The
polygons and the distances at the start are for the diagram which is fed in to supply.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_isNice_keepSquares`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

namespace SquareMap.Iso

variable {M N : SquareMap} (I : M.Iso N)

theorem isStack {O : Set M.Dart} {x z : M.Dart} (h : M.IsStack O x z) :
    N.IsStack (I.toEquiv '' O) (I.toEquiv x) (I.toEquiv z) := by
  induction h with
  | @single x h₁ h₂ =>
    rw [I.map_sA]
    exact .single (by simpa using h₁) (by rw [I.half_eq, h₂])
  | @cons x z h₁ h₂ h₃ h₄ _ ih =>
    refine .cons (by simpa using h₁) (by rw [I.half_eq, h₂]) ?_ ?_ ?_
    · rw [← I.map_sA, I.toEquiv.injective.mem_set_image]
      exact h₃
    · rw [← I.map_sA, ← I.map_sB, I.toEquiv.injective.mem_set_image]
      exact h₄
    · rwa [← I.map_sA, ← I.map_fB]

end SquareMap.Iso

namespace CurveSystem.CurveFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' H'' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {F' : H'.CurveFrame o}
  {F'' : H''.CurveFrame o} {f : H.Dart → H'.Dart} {g : H'.Dart → H''.Dart}

theorem SamePlaces.comp (hf : F.SamePlaces F' f) (hg : F'.SamePlaces F'' g) :
    F.SamePlaces F'' (g ∘ f) := fun d =>
  ⟨(hg (f d)).1.trans (hf d).1, fun i t σ w hd => (hg (f d)).2 i t σ w ((hf d).2 i t σ w hd)⟩

end CurveSystem.CurveFrame

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

variable (H : PointedHeegaardDiagram) {l : ℕ} (z : Fin l → H.surface)

/-- A slide of the map of polygons of a system of a diagram is realised at a site, old darts
keeping their places. -/
theorem exists_slideSite_samePlaces_addBases
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') (hz : ∀ i, z i ∈ c.complement)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation)
    (F : (c.addBases z).CurveFrame H.orientation) {t e : (c.addBases z).Dart}
    (h : F.toSquareMap.CanSlide t e) :
    ∃ site : (c.addBases z).SlideSite H.orientation,
      site.slidSystem.HasPolygonRegions H.orientation ∧
      F.EqOffEdge site.slidSystem.betaUnion t ∧
      ∃ (F' : CurveFrame site.slidSystem H.orientation)
        (I : (F.toSquareMap.slide t e h).Iso F'.toSquareMap),
        F.SamePlaces F' fun d => I.toEquiv (.inl d) := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, hwα, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have hdense : closure c.complement = univ := closure_complement
    (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
  have hwz := base_addBases_mem_complement hw hz
  obtain ⟨i, -⟩ := F.exists_dartAt true t
  have hm : 0 < H.genus + H.numBasepoints - 1 := i.pos
  obtain ⟨site, G, t', e', hends, h', hoff, hF'⟩ := F.exists_slideSite_samePlaces hpoly hwz h
  -- the polygons are counted with the base points of the diagram alone
  let G₀ : c.CurveFrame H.orientation :=
    ⟨G.isTransverse, G.band, G.isOrientedBand, G.range_core, G.disjoint⟩
  have hends₀ : site.ofAddBases.AreEnds G₀ t' e' :=
    ⟨hends.band_src, hends.band_over, hends.onEdge_src, hends.onEdge_over, hends.mod_two_src,
      hends.mod_two_over⟩
  have hmark : ∀ d, G₀.toSquareMap.marked d → G.toSquareMap.marked d := fun d ⟨i, hi⟩ =>
    ⟨Fin.castAdd l i, show Fin.append c.base z _ ∈ c.regionSet (dartRegion G₀.isTransverse d) by
      rw [Fin.append_left]; exact hi⟩
  have h₀ : G₀.toSquareMap.CanSlide t' e' :=
    { parity_eq := h'.parity_eq
      sameFace := h'.sameFace
      not_marked := fun hd => h'.not_marked (hmark _ hd)
      not_marked_side := fun x hx hd => h'.not_marked_side x hx (hmark _ hd)
      ne_beyond_beta := h'.ne_beyond_beta
      notMem_side := h'.notMem_side }
  exact ⟨site, SlideSite.hasPolygonRegions_slidSystem (H := c) (site := site.ofAddBases)
    (F := G₀) hends₀ h₀ hpoly hdense H.isSurfaceOfGenus
    (by have := H.numBasepoints_pos; omega) hm fun y hy => (hwα y hy).exists, hoff, hF'⟩

/-- A finger of the map of polygons of a system of a diagram is realised in a chart, old darts
keeping their places. -/
theorem exists_fingerChart_samePlaces_addBases
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hc : H.IsCurveChange c H') (hz : ∀ i, z i ∈ c.complement)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation)
    (F : (c.addBases z).CurveFrame H.orientation) {t a : (c.addBases z).Dart}
    (h : F.toSquareMap.CanFinger t a) :
    ∃ χ : (c.addBases z).FingerChart H.orientation,
      ∀ c' (_ : CurveFrame c' H.orientation), χ.IsFingered c' →
        c'.HasPolygonRegions H.orientation ∧ F.EqOffEdge c'.betaUnion t ∧
          ∃ (F' : CurveFrame c' H.orientation)
          (I : (F.toSquareMap.finger t a h).Iso F'.toSquareMap),
          F.SamePlaces F' fun d => I.toEquiv (.inl d) := by
  obtain ⟨hα, hβ, hαd, hβd, ht, hw, -⟩ := hc
  have slice : ∀ d : Fin (H.genus + H.numBasepoints - 1) → Set H.surface,
      (∀ i, ∃ f : Circle → H.surface,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = d i) →
      ∀ i, IsSliceCircle (d i) := fun d hd i => by
    obtain ⟨f, hf, hr⟩ := hd i
    exact hr ▸ isSliceCircle_range hf
  have : Finite c.Region := finite_region (slice _ hα) (slice _ hβ) ht hαd hβd
  have : Finite (c.addBases z).Region := this
  exact F.exists_fingerChart_samePlaces hpoly
    (closure_complement (fun i => (hα i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
      fun i => (hβ i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (base_addBases_mem_complement hw hz) h

/-- In a class of systems of a diagram closed under fingers in charts and slides at sites, from a
system of polygons with squares between marked regions some nice system of the class is reached
in which each of these squares is a stack of squares. The given darts `x i` lie in the squares;
`O` is where the old darts go. Each rung in question has two crossings at its ends and the other
beta edge at its first end leads to a third one. -/
theorem exists_isNice_keepSquares
    (Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop)
    (hgood : ∀ c, Good c → (∀ i, z i ∈ c.complement) ∧ ∃ H', H.IsCurveChange c H')
    (hmove : ∀ c, Good c → ∀ χ : (c.addBases z).FingerChart H.orientation,
      ∃ d, Good d ∧ χ.IsFingered (d.addBases z))
    (hsite : ∀ c, Good c → ∀ site : (c.addBases z).SlideSite H.orientation,
      ∃ d, Good d ∧ d.addBases z = site.slidSystem)
    {c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints} (hc : Good c)
    (hpoly : (c.addBases z).HasPolygonRegions H.orientation)
    (F : (c.addBases z).CurveFrame H.orientation) {ι : Type} (x : ι → (c.addBases z).Dart)
    (hx : ∀ i, ¬ F.toSquareMap.marked (x i) ∧ F.toSquareMap.half (x i) = 2)
    (hrung : ∀ i, F.toSquareMap.marked (F.toSquareMap.fB (x i)) ∧
      F.toSquareMap.marked (F.toSquareMap.fB (F.toSquareMap.sA (x i))))
    (hnear : ∀ i y, F.toSquareMap.SameFace (x i) y →
      F.toSquareMap.IsSheltered (F.toSquareMap.fA y))
    (hcirc : ∀ i y, y = x i ∨ y = F.edgeStep true (x i) → y.1 ≠ (F.edgeStep false y).1 ∧
      (F.edgeStep false ((c.addBases z).flipDart true y)).1 ≠ (F.edgeStep false y).1) :
    ∃ c', Good c' ∧ (c'.addBases z).IsNice H.orientation ∧
      (c'.addBases z).HasPolygonRegions H.orientation ∧
      ∃ (F' : (c'.addBases z).CurveFrame H.orientation)
        (O : (c.addBases z).Dart → (c'.addBases z).Dart),
        F.SamePlaces F' O ∧
        (∀ y y', F'.edgeStep false (O y) = O y' → F.edgeStep false y = y') ∧
        c'.alpha = c.alpha ∧
        (∀ i y, y = x i ∨ y = F.edgeStep true (x i) → ∀ p ∈ F.edgeArc false y,
          ∀ᶠ q in 𝓝 p, q ∈ c'.betaUnion ↔ q ∈ c.betaUnion) ∧ ∀ i,
          F'.toSquareMap.IsStack (range O) (O (x i)) (O (F.toSquareMap.sA (x i))) ∧
          F'.toSquareMap.sB (O (x i)) = O (F.toSquareMap.sB (x i)) ∧
          F'.toSquareMap.sB (O (F.toSquareMap.sA (x i))) =
            O (F.toSquareMap.sB (F.toSquareMap.sA (x i))) ∧
          F'.toSquareMap.marked (F'.toSquareMap.fB (O (x i))) ∧
          F'.toSquareMap.marked (F'.toSquareMap.fB (O (F.toSquareMap.sA (x i)))) := by
  let Near : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop :=
    fun d => d.alpha = c.alpha ∧ ∀ i y, y = x i ∨ y = F.edgeStep true (x i) →
      ∀ p ∈ F.edgeArc false y, ∀ᶠ q in 𝓝 p, q ∈ d.betaUnion ↔ q ∈ c.betaUnion
  let P : (Σ L : SquareMap, (c.addBases z).Dart → L.Dart) → Prop := fun M =>
    ∃ (d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
      (G : (d.addBases z).CurveFrame H.orientation) (I : G.toSquareMap.Iso M.1),
      Good d ∧ (d.addBases z).HasPolygonRegions H.orientation ∧
        F.SamePlaces G (fun y => I.symm.toEquiv (M.2 y)) ∧ Near d ∧
        ∀ y y', M.1.sB (M.2 y) = M.2 y' → F.edgeStep false y = y'
  have hframe : ∀ d, Good d → Nonempty ((d.addBases z).CurveFrame H.orientation) := fun d hd => by
    obtain ⟨-, _, hα, hβ, hαd, hβd, ht, -⟩ := hgood d hd
    exact exists_frame ht hα hβ hαd hβd
  let K : Set (c.addBases z).Dart := range x ∪ range fun i => F.edgeStep true (x i)
  -- the curves change only off the tracked rungs
  have hkeep : ∀ {d d₂ : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
      {M : SquareMap} {lab : (c.addBases z).Dart → M.Dart}
      (G : (d.addBases z).CurveFrame H.orientation) (I : G.toSquareMap.Iso M) {t : M.Dart},
      F.SamePlaces G (fun y => I.symm.toEquiv (lab y)) → Near d →
      (∀ y y', M.sB (lab y) = lab y' → F.edgeStep false y = y') →
      (∀ y ∈ K, ¬ ∃ q, SquareMap.betaEnd t q = lab y) → d₂.alpha = d.alpha →
      G.EqOffEdge d₂.betaUnion (I.symm.toEquiv t) → Near d₂ := by
    intro d d₂ M lab G I t hG ⟨hα, hnr⟩ hsB hK hα₂ hoff
    refine ⟨hα₂.trans hα, fun i y hy p hp => ?_⟩
    have hkp : F.edgeArc false y ⊆ d.betaUnion := fun q hq =>
      (hnr i y hy q hq).self_of_nhds.2 (CurveFrame.edgeArc_subset_circleUnion hq)
    rcases hoff p (hkp hp) with h | ⟨hpc, G', t', ht', hpe⟩
    · filter_upwards [h, hnr i y hy p hp] with q h₁ h₂
      exact h₁.trans h₂
    refine False.elim ?_
    set tG := I.symm.toEquiv t
    have hU : (d.addBases z).alphaUnion = (c.addBases z).alphaUnion :=
      congrArg (fun a : Fin _ → Set H.surface => ⋃ j, a j) hα
    obtain ⟨h₀, h₁⟩ := CurveFrame.ends_mem_of_mem_edgeArc (G := G') hU hkp hp hpc hpe
    rw [CurveFrame.edgeStep_congr G' G] at h₀ h₁
    have hflip : ∀ {q : (d.addBases z).Dart}, (q.1 : H.surface) = t'.1 ∨
        (q.1 : H.surface) = (G.edgeStep false t').1 →
        (q.1 : H.surface) = tG.1 ∨ (q.1 : H.surface) = (G.edgeStep false tG).1 := by
      intro q h
      rcases ht' with rfl | rfl
      · exact h
      · rw [G.involutive_edgeStep false tG] at h
        exact h.symm
    have hK' := hK y (by rcases hy with rfl | rfl; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩])
    have hend : ∀ {q : (d.addBases z).Dart} (b : Bool × Bool),
        I.symm.toEquiv (lab y) = q → I.toEquiv q = SquareMap.betaEnd t b → False := by
      rintro q b rfl hq
      exact hK' ⟨b, hq.symm.trans (I.toEquiv.apply_symm_apply _)⟩
    refine hG.not_ends (fun a a' h => hsB a a' ?_) (hcirc i y hy).1 (hcirc i y hy).2 ?_
      ((hflip (q := I.symm.toEquiv (lab y)) (by rwa [(hG y).1])).imp
        (Eq.trans (hG y).1.symm) (Eq.trans (hG y).1.symm))
      ((hflip (q := I.symm.toEquiv (lab (F.edgeStep false y))) (by rwa [(hG _).1])).imp
        (Eq.trans (hG _).1.symm) (Eq.trans (hG _).1.symm))
    · exact (congrArg M.sB (I.toEquiv.apply_symm_apply (lab a))).symm.trans
        ((I.map_sB _).symm.trans ((congrArg I.toEquiv h).trans (I.toEquiv.apply_symm_apply _)))
    · have e₀ : I.toEquiv tG = t := I.toEquiv.apply_symm_apply t
      have e₁ : I.toEquiv (G.edgeStep false tG) = M.sB t := (I.map_sB tG).trans (congrArg M.sB e₀)
      rintro e (rfl | rfl)
      · exact ⟨fun h => hend (true, false) h e₀, fun h => hend (true, true) h
          ((I.map_fB _).trans (congrArg M.fB e₀))⟩
      · exact ⟨fun h => hend (false, false) h e₁, fun h => hend (false, true) h
          ((I.map_fB _).trans (congrArg M.fB e₁))⟩
  have hstep : ∀ M N, P M → SquareMap.TrackedStep K M N → P N := by
    rintro ⟨M, lab⟩ ⟨N, lab'⟩ ⟨d, G, I, hd, hdp, hG, hnr, hsB⟩ hMN
    have hsB' : ∀ y y', N.sB (lab' y) = lab' y' → F.edgeStep false y = y' := fun y y' h =>
      hsB y y' (hMN.sB_eq h)
    obtain ⟨hzd, H', hd'⟩ := hgood d hd
    rcases hMN with ⟨t, a, h, J, hKt, hJ⟩ | ⟨t, e, h, J, hKt, hJ⟩
    · obtain ⟨χ, hχ⟩ :=
        H.exists_fingerChart_samePlaces_addBases z hd' hzd hdp G (I.symm.canFinger h)
      obtain ⟨d₂, hd₂, hf⟩ := hmove d hd χ
      obtain ⟨G₀⟩ := hframe d₂ hd₂
      obtain ⟨hp₂, hoff, G₂, L, hL⟩ := hχ _ G₀ hf
      have hnr₂ : Near d₂ := hkeep G I hG hnr hsB hKt hf.alpha_eq hoff
      refine ⟨d₂, G₂, L.symm.trans ((I.symm.finger h).symm.trans J), hd₂, hp₂, ?_, hnr₂, hsB'⟩
      have he : (fun y => (L.symm.trans ((I.symm.finger h).symm.trans J)).symm.toEquiv (lab' y)) =
          (fun p => L.toEquiv (.inl p)) ∘ fun y => I.symm.toEquiv (lab y) := by
        funext y
        show L.toEquiv ((I.symm.finger h).toEquiv (J.toEquiv.symm (lab' y))) = _
        rw [show lab' y = J.toEquiv (.inl (lab y)) from hJ y]
        exact congrArg (fun q => L.toEquiv ((I.symm.finger h).toEquiv q))
          (J.toEquiv.symm_apply_apply (.inl (lab y)))
      exact he ▸ hG.comp hL
    · obtain ⟨site, hp₂, hoff, G₂, L, hL⟩ :=
        H.exists_slideSite_samePlaces_addBases z hd' hzd hdp G (I.symm.canSlide h)
      obtain ⟨d₂, hd₂, he₂⟩ := hsite d hd site
      have hfun : (fun y => (L.symm.trans ((I.symm.slide h).symm.trans J)).symm.toEquiv (lab' y)) =
          (fun p => L.toEquiv (.inl p)) ∘ fun y => I.symm.toEquiv (lab y) := by
        funext y
        show L.toEquiv ((I.symm.slide h).toEquiv (J.toEquiv.symm (lab' y))) = _
        rw [show lab' y = J.toEquiv (.inl (lab y)) from hJ y]
        exact congrArg (fun q => L.toEquiv ((I.symm.slide h).toEquiv q))
          (J.toEquiv.symm_apply_apply (.inl (lab y)))
      have : ∀ e₀ (_ : e₀ = site.slidSystem), CurveSystem.HasPolygonRegions e₀ H.orientation ∧
          ∃ (G' : CurveFrame e₀ H.orientation) (I' : G'.toSquareMap.Iso N),
            F.SamePlaces G' fun y => I'.symm.toEquiv (lab' y) := by
        rintro _ rfl
        exact ⟨hp₂, G₂, L.symm.trans ((I.symm.slide h).symm.trans J), hfun ▸ hG.comp hL⟩
      obtain ⟨hp', G', I', hG'⟩ := this _ he₂
      have hαβ : d₂.alpha = d.alpha ∧ d₂.betaUnion = site.slidSystem.betaUnion :=
        ⟨(congrArg CurveSystem.alpha he₂ :), (congrArg CurveSystem.betaUnion he₂ :)⟩
      exact ⟨d₂, G', I', hd₂, hp', hG',
        hkeep G I hG hnr hsB hKt hαβ.1 (hαβ.2 ▸ hoff), hsB'⟩
  have hreg : ∀ M, P M → M.1.IsPlanar ∧ M.1.IsCovered := by
    rintro M ⟨d, G, I, hd, hdp, -, -⟩
    obtain ⟨hzd, H', hd'⟩ := hgood d hd
    obtain ⟨hpl, hcov⟩ := H.isPlanar_and_isCovered z hd' hzd G hdp
    exact ⟨I.isPlanar hpl, I.isCovered hcov⟩
  set M := F.toSquareMap
  obtain ⟨N, ⟨d, G, I, hd, hdp, hG, ⟨hα, hnr⟩, hsB⟩, hN, hkept⟩ :=
    SquareMap.exists_half_le_two_isKeptSquare P hstep hreg (x := x) (x' := fun i => M.sB (x i))
      (z := fun i => M.sA (x i)) (z' := fun i => M.sB (M.sA (x i))) ⟨M, id⟩
      ⟨c, F, ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => .rfl⟩, hc, hpoly, fun _ => ⟨rfl, fun _ _ _ _ hd => hd⟩,
        ⟨rfl, fun _ _ _ _ _ => Eventually.of_forall fun _ => .rfl⟩, fun _ _ h => h⟩
      fun i => ⟨.single (hx i).1 (hx i).2, rfl, rfl, (hrung i).1, (hrung i).2,
        Or.inr ⟨rfl, hnear i⟩⟩
  refine ⟨d, hd, G.isNice_of_half_le_two hdp fun y hy => ?_, hdp, G,
    fun y => I.symm.toEquiv (N.2 y), hG, fun y y' h => hsB y y' ?_, hα, hnr, fun i => ?_⟩
  · rw [← I.half_eq]
    exact hN _ (by simpa using hy)
  · exact (congrArg N.1.sB (I.toEquiv.apply_symm_apply _)).symm.trans
      ((I.map_sB _).symm.trans ((congrArg I.toEquiv h).trans (I.toEquiv.apply_symm_apply _)))
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := hkept i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := I.symm.isStack h₁
    rwa [← range_comp] at this
  · rw [← I.symm.map_sB, h₂]
  · rw [← I.symm.map_sB, h₃]
  · rwa [← I.symm.map_fB, I.symm.map_marked]
  · rwa [← I.symm.map_fB, I.symm.map_marked]

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
