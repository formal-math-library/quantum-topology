/-
Moves of smooth systems read as moves of pointed Heegaard diagrams.
-/
import Canon.Bridge.Proofs.Heegaard.AttachingDisc
import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Bridge.Proofs.Heegaard.Diagram
import Canon.Bridge.Proofs.Heegaard.PantsMap
import Canon.Manifold3.HeegaardMove
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Existence

/-!
# Moves of systems on an embedded Heegaard surface

On a pointed Heegaard diagram with smooth circles, a finger is an isotopy, and a slide at a site
is an isotopy followed by a handleslide. The new circles bound discs: the trace of an isotopy,
or the pants with two caps, is a singular disc. So the algorithm of the other part of the library runs in
this library: isotopies and handleslides of upper circles end in a nice admissible diagram.

## Main results

* `Bridge.exists_fin_chain`: a chain of related elements as a sequence.
* `Bridge.exists_moves_isNiceDiagram`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

/-- A chain of related elements as a finite sequence. -/
theorem exists_fin_chain {δ : Type*} {R : δ → δ → Prop} {a b : δ}
    (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (d : Fin (n + 1) → δ), d 0 = a ∧ d (Fin.last n) = b ∧
      ∀ i : Fin n, R (d i.castSucc) (d i.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i => i.elim0⟩
  | @head x y hxy _ ih =>
    obtain ⟨n, d, hd0, hdl, hd⟩ := ih
    refine ⟨n + 1, Fin.cons x d, rfl, ?_, fun i => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hdl]
    · induction i using Fin.cases with
      | zero => simpa [hd0] using hxy
      | succ i => simpa [Fin.castSucc_succ] using hd i

variable {M : Type*} [TopologicalSpace M]

/-- One move that keeps the lower circles: an isotopy or a handleslide. -/
def IsUpperMove [T2Space M] (g k : ℕ) (H₁ H₂ : Set M) (w : Fin k → M)
    (e e' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)) : Prop :=
  e'.1 = e.1 ∧ (Manifold3.IsDiagramIsotopy g k H₁ H₂ w e e' ∨
    Manifold3.IsHandleslide g k H₁ H₂ w e e')

variable {X : Type*} [TopologicalSpace X]

/-- The trace of a moving circle added to a singular disc. -/
theorem BoundsSingularDisc.of_homotopy {ι : X → M} (hι : IsEmbedding ι) {T : Set M}
    (hιT : ∀ x, ι x ∈ T) {Φ : ℝ → X → X} (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x) (h1 : IsEmbedding (Φ 1)) {s : Set X} {e : Circle → X}
    (he : IsEmbedding e) (her : range e = s) (h : BoundsSingularDisc T (ι '' s)) :
    BoundsSingularDisc T (ι '' (Φ 1 '' s)) := by
  classical
  have hu : ∀ w : ℂ, w ≠ 0 → w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w hw =>
    mem_sphere_zero_iff_norm.2 (by simp [hw])
  obtain ⟨F, hF, hFT, hFe⟩ := h (ι ∘ e) (hι.comp he) (by rw [range_comp, her])
  refine of_disc (e := ι ∘ Φ 1 ∘ e) (hι.comp (h1.comp he))
    (by rw [range_comp, range_comp, her]) ?_ ?_ ?_ (F := fun z =>
      if ‖(z : ℂ)‖ ≤ 1 / 2 then F ⟨(max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ), by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
            Real.norm_of_nonneg (le_max_of_le_right (by norm_num)), inv_mul_le_iff₀
              (lt_max_of_lt_right (by norm_num)), mul_one]
          exact le_max_left _ _⟩
      else if h : (z : ℂ) ≠ 0 then ι (Φ (2 * ‖(z : ℂ)‖ - 1) (e ⟨_, hu _ h⟩))
      else ι (e 1))
  · let dir : closedBall (0 : ℂ) 1 → Circle := fun z =>
      if h : (z : ℂ) ≠ 0 then ⟨_, hu _ h⟩ else 1
    have hne : ∀ z : closedBall (0 : ℂ) 1, 1 / 2 ≤ ‖(z : ℂ)‖ → (z : ℂ) ≠ 0 := fun z hz h => by
      rw [h, norm_zero] at hz
      norm_num at hz
    have hdir : ContinuousOn dir {z | 1 / 2 ≤ ‖(z : ℂ)‖} := by
      have hval : IsInducing fun u : Circle => (u : ℂ) := IsEmbedding.subtypeVal.isInducing
      rw [hval.continuousOn_iff]
      refine (continuous_subtype_val.continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousOn
        fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z hz))).congr fun z hz => ?_
      exact congrArg (fun v : Circle => (v : ℂ)) (dif_pos (hne z hz))
    refine continuous_if_le (continuous_norm.comp continuous_subtype_val) continuous_const ?_ ?_ ?_
    · refine (hF.comp (Continuous.subtype_mk ?_ _)).continuousOn
      exact ((continuous_norm.comp continuous_subtype_val).max continuous_const |>.inv₀ fun z =>
        (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul continuous_subtype_val
    · refine ContinuousOn.congr
        (f := fun z : closedBall (0 : ℂ) 1 => ι (Φ (2 * ‖(z : ℂ)‖ - 1) (e (dir z)))) ?_ ?_
      · exact hι.continuous.comp_continuousOn (hΦ.comp_continuousOn
          (((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).sub
            continuous_const).continuousOn.prodMk (he.continuous.comp_continuousOn hdir)))
      · intro z hz
        show (dite ((z : ℂ) ≠ 0) _ _ : M) = _
        rw [dif_pos (hne z hz)]
        exact congrArg (fun v => ι (Φ (2 * ‖(z : ℂ)‖ - 1) (e v)))
          (show dir z = ⟨_, hu _ (hne z hz)⟩ from dif_pos (hne z hz)).symm
    · intro z hz
      replace hz : ‖(z : ℂ)‖ = 1 / 2 := hz
      have hn : (z : ℂ) ≠ 0 := hne z hz.ge
      rw [dif_pos hn]
      show _ = ι (Φ _ _)
      rw [show 2 * ‖(z : ℂ)‖ - 1 = 0 by rw [hz]; norm_num, h0]
      refine hFe _ _ ?_
      show (max ‖(z : ℂ)‖ (1 / 2))⁻¹ • (z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ)
      rw [hz, max_self, Complex.real_smul, Complex.ofReal_inv]
      ring
  · intro z
    split_ifs
    exacts [hFT _, hιT _, hιT _]
  · intro z u hz
    have hn : ‖(z : ℂ)‖ = 1 := hz ▸ Circle.norm_coe u
    have hne : (z : ℂ) ≠ 0 := fun h => by simp [h] at hn
    rw [if_neg (by rw [hn]; norm_num), dif_pos hne, show 2 * ‖(z : ℂ)‖ - 1 = 1 by rw [hn]; norm_num]
    refine congrArg (fun v => ι (Φ 1 (e v))) (Subtype.ext ?_)
    show (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = u
    rw [hn, Complex.ofReal_one, div_one, hz]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

/-- A disc of a diagram is a singular disc. -/
theorem boundsSingularDisc_of_attaching {T U : Set M} {γ : Circle → M} (hγ : IsEmbedding γ)
    (h : ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ T ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ u) :
    BoundsSingularDisc T (range γ) :=
  let ⟨_, hF, hFT, _, hFe⟩ := h
  .of_disc hγ rfl hF.continuous (fun _ => hFT (mem_range_self _)) hFe

open Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable [T2Space M] {H : PointedHeegaardDiagram} {ι : H.surface → M} {H₁ H₂ : Set M}
  {α : Fin (H.genus + H.numBasepoints - 1) → Circle → M}

/-- A system on the surface whose upper circles bound singular discs gives a diagram. -/
theorem exists_diagram_of_system (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    (hα : ∀ i, range (α i) = ι '' H.curves.alpha i)
    {β : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base))
    {d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hd : H.IsCurveChange d H')
    (hda : d.alpha = H.curves.alpha) (hdb : d.base = H.curves.base)
    (hs : ∀ i, BoundsSingularDisc H₂ (ι '' d.beta i)) :
    ∃ β' : Fin (H.genus + H.numBasepoints - 1) → Circle → M,
      Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β'
        (ι ∘ H.curves.base) ∧ ∀ i, range (β' i) = ι '' d.beta i := by
  obtain ⟨-, hβ, hαd, hβd, ht, hw, hwα, hwβ, -⟩ := hd
  choose f hf hfr using hβ
  have hfe : ∀ i, IsEmbedding (ι ∘ f i) := fun i => hι.comp (hf i).isEmbedding
  have hfs : ∀ i, range (ι ∘ f i) = ι '' d.beta i := fun i => by rw [range_comp, hfr]
  refine ⟨fun i => ι ∘ f i, ?_, hfs⟩
  have := CurveSystem.isPointedHeegaardDiagram_image hD.isHeegaardSplitting hι hr ht hαd hβd
    hD.basepoint_pos hw hwα hwβ (α := α) (β := fun i => ι ∘ f i)
    (fun i => by rw [hda]; exact hα i) hfs hD.lower_isEmbedding hfe hD.lower_bounds fun i => ?_
  · rwa [hdb] at this
  · obtain ⟨F, hF, hFT, hFe⟩ := hs i _ (hfe i) (hfs i)
    exact exists_attachingDisc hD.isHeegaardSplitting.symm (hfe i)
      (by rw [inter_comm, hfs i, ← hr]; exact image_subset_range _ _) hF
      (range_subset_iff.2 hFT) hFe

/-- An ambient isotopy of the surface that fixes the basepoints gives an isotopy of diagrams. -/
theorem isDiagramIsotopy_of_ambient (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    {w : Fin H.numBasepoints → H.surface}
    {β β' : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β (ι ∘ w))
    (hD' : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β' (ι ∘ w))
    {Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface}
    (hΦ : Continuous fun p : ℝ × H.surface => Φ p.1 p.2) (h0 : ∀ z, Φ 0 z = z)
    (hw : ∀ t i, Φ t (w i) = w i) {b : Fin (H.genus + H.numBasepoints - 1) → Set H.surface}
    (hb : ∀ i, range (β i) = ι '' b i) (hb' : ∀ i, range (β' i) = ι '' (Φ 1 '' b i)) :
    Manifold3.IsDiagramIsotopy H.genus H.numBasepoints H₁ H₂ (ι ∘ w) (α, β) (α, β') := by
  have hS : ∀ {s : Set M}, s ⊆ H₁ ∩ H₂ → Disjoint s (range (ι ∘ w)) →
      s ⊆ (H₁ ∩ H₂) \ range (ι ∘ w) := fun hs hd x hx =>
    ⟨hs hx, disjoint_left.1 hd hx⟩
  refine ⟨hD, hD', ⟨fun i p => α i p.2, fun i => ((hD.lower_isEmbedding i).continuous.comp
    continuous_snd), fun i => rfl, fun i => rfl, fun t => ⟨fun i => ⟨hD.lower_isEmbedding i,
      hS (hD.lower_subset i) (disjoint_left.2 fun x hx => ?_)⟩, hD.lower_disjoint⟩⟩, ?_⟩
  · rintro ⟨l, rfl⟩
    exact (hD.basepoint_mem l).2 (Or.inl (mem_iUnion_of_mem i hx))
  have hmem : ∀ i u, β i u ∈ range ι := fun i u => hr ▸ hD.upper_subset i (mem_range_self u)
  choose γ hγ using hmem
  have hγc : ∀ i, IsEmbedding (γ i) := fun i => by
    refine IsEmbedding.of_comp ?_ hι.continuous ?_
    · rw [hι.continuous_iff, show ι ∘ γ i = β i from funext (hγ i)]
      exact (hD.upper_isEmbedding i).continuous
    · rw [show ι ∘ γ i = β i from funext (hγ i)]
      exact hD.upper_isEmbedding i
  have hγr : ∀ i, range (γ i) = b i := fun i => hι.injective.image_injective (by
    show ι '' range (γ i) = ι '' b i
    rw [← range_comp, show ι ∘ γ i = β i from funext (hγ i), hb])
  refine ⟨fun i p => ι (Φ (p.1 : ℝ) (γ i p.2)), fun i => hι.continuous.comp (hΦ.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hγc i).continuous.comp continuous_snd))), fun i => ?_, fun i => ?_,
      fun t => ⟨fun i => ?_, ?_⟩⟩
  · simp only [Set.Icc.coe_zero, h0]
    exact congrArg range (funext (hγ i))
  · rw [hb', ← hγr, ← range_comp, ← range_comp]
    simp only [Set.Icc.coe_one]
    rfl
  · refine ⟨hι.comp ((Φ (t : ℝ)).toHomeomorph.isEmbedding.comp (hγc i)),
      hS (hr ▸ range_comp_subset_range _ _) (disjoint_left.2 ?_)⟩
    rintro _ ⟨u, rfl⟩ ⟨l, hl⟩
    rw [comp_apply, ← hw (t : ℝ) l] at hl
    have : γ i u = w l := ((Φ (t : ℝ)).injective (hι.injective hl)).symm
    exact (hD.basepoint_mem l).2 (Or.inr (mem_iUnion_of_mem i ⟨u, by
      rw [← hγ, this]; rfl⟩))
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h : γ j v = γ i u := (Φ (t : ℝ)).injective (hι.injective hv)
    exact disjoint_left.1 (hD.upper_disjoint hij) (mem_range_self u) ⟨v, by
      rw [← hγ j, ← hγ i, h]⟩

/-- A slide within a family of circles that bound singular discs gives circles that do. -/
theorem BoundsSingularDisc.of_circleSlide {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M} (hι : IsEmbedding ι) {T : Set M}
    (hιT : ∀ x, ι x ∈ T) {m k : ℕ} {w : Fin k → X} {β β' : Fin m → Set X}
    (hslide : CurveSystem.IsCircleSlide w β β')
    (hsing : ∀ l, BoundsSingularDisc T (ι '' β l)) :
    ∀ l, BoundsSingularDisc T (ι '' β' l) := by
  obtain ⟨i, j, -, hsame, P, ⟨φ⟩, hbd, -, -, hci, hcj, hdj⟩ := hslide
  obtain ⟨Q, hQ, hQr, hQ3⟩ := exists_pantsMap hι φ hbd hci hcj hdj
  have hQT : ∀ z, Q z ∈ T := fun z => by
    obtain ⟨x, -, hx⟩ := hQr ▸ mem_range_self (f := Q) z
    exact hx ▸ hιT x
  have hnew : BoundsSingularDisc T (ι '' β' j) := by
    obtain ⟨h₀, h₁, h₂⟩ := BoundsSingularDisc.of_pants Q hQ hQT
    -- a circle of the pants other than the new one is an old circle
    have hold : ∀ A, A ∈ ({ι '' β i, ι '' β j, ι '' β' j} : Set (Set M)) →
        A ≠ ι '' β' j → BoundsSingularDisc T A := by
      rintro A (rfl | rfl | rfl) hA
      exacts [hsing i, hsing j, absurd rfl hA]
    have hsep : ∀ x : Manifold3.discWithHoles 2, ∀ y : Manifold3.discWithHoles 2, x ≠ y →
        Q x ≠ Q y := fun x y h h' => h (hQ.injective h')
    have hne : Q '' {z | ‖(z : ℂ)‖ = 3} ≠ Q '' {z | ‖(z : ℂ)‖ = 1 / 4} ∧
        Q '' {z | ‖(z : ℂ)‖ = 3} ≠ Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} ∧
        Q '' {z | ‖(z : ℂ)‖ = 1 / 4} ≠ Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} := by
      have hmem3 : (3 : ℂ) ∈ Manifold3.discWithHoles 2 :=
        ⟨by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
      have hmem0 : (-(1 / 4) : ℂ) ∈ Manifold3.discWithHoles 2 :=
        ⟨by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := (Set.ext_iff.1 (hQ.injective.image_injective h) ⟨3, hmem3⟩).1
          (show ‖(3 : ℂ)‖ = 3 by norm_num)
        norm_num at this
      · have := (Set.ext_iff.1 (hQ.injective.image_injective h) ⟨3, hmem3⟩).1
          (show ‖(3 : ℂ)‖ = 3 by norm_num)
        norm_num at this
      · have := (Set.ext_iff.1 (hQ.injective.image_injective h) ⟨-(1 / 4), hmem0⟩).1
          (show ‖(-(1 / 4) : ℂ)‖ = 1 / 4 by norm_num)
        norm_num at this
    have hin : ι '' β' j ∈ ({Q '' {z | ‖(z : ℂ)‖ = 3}, Q '' {z | ‖(z : ℂ)‖ = 1 / 4},
        Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set M)) := by
      rw [hQ3]
      exact Or.inr (Or.inr rfl)
    rcases hin with h | h | h <;> rw [h] <;> rw [← hQ3, h] at hold
    · exact h₀ (hold _ (Or.inr (Or.inl rfl)) hne.1.symm) (hold _ (Or.inr (Or.inr rfl)) hne.2.1.symm)
    · exact h₁ (hold _ (Or.inl rfl) hne.1) (hold _ (Or.inr (Or.inr rfl)) hne.2.2.symm)
    · exact h₂ (hold _ (Or.inl rfl) hne.2.1) (hold _ (Or.inr (Or.inl rfl)) hne.2.2)
  intro l
  by_cases hl : l = j
  · exact hl ▸ hnew
  · rw [hsame l hl]; exact hsing l

/-- A handleslide of the other part of the library gives one of this library. -/
theorem exists_handleslide (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    (hα : ∀ i, range (α i) = ι '' H.curves.alpha i)
    {β : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base))
    {c d : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints}
    {H' : PointedHeegaardDiagram} (hd : H.IsCurveChange d H')
    (hda : d.alpha = H.curves.alpha) (hcb : c.base = H.curves.base)
    (hdb : d.base = H.curves.base) (hb : ∀ i, range (β i) = ι '' c.beta i)
    (hslide : CurveSystem.IsCircleSlide c.base c.beta d.beta) :
    ∃ β', Manifold3.IsHandleslide H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)
        (α, β) (α, β') ∧
      Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β'
        (ι ∘ H.curves.base) ∧ ∀ i, range (β' i) = ι '' d.beta i := by
  have hsing : ∀ l, BoundsSingularDisc H₂ (ι '' c.beta l) := fun l => by
    rw [← hb]
    exact boundsSingularDisc_of_attaching (hD.upper_isEmbedding l) (hD.upper_bounds l)
  obtain ⟨β', hD', hb'⟩ := exists_diagram_of_system hι hr hα hD hd hda hdb
    (BoundsSingularDisc.of_circleSlide hι (fun x => (hr ▸ mem_range_self x : ι x ∈ H₁ ∩ H₂).2)
      hslide hsing)
  obtain ⟨i, j, hij, hsame, P, ⟨φ⟩, hbd, hPw, hother, hci, hcj, hdj⟩ := hslide
  obtain ⟨Q, hQ, hQr, hQ3⟩ := exists_pantsMap hι φ hbd hci hcj hdj
  refine ⟨β', ⟨hD, hD', Or.inr ⟨fun _ => rfl, i, j, hij, fun l hl => ?_, Q, hQ, ?_,
    fun l hli hlj => ?_, ?_⟩⟩, hD', hb'⟩
  · rw [hb', hb, hsame l hl]
  · intro x hx
    rw [hQr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨hr ▸ mem_range_self y, ?_⟩
    rintro ⟨l, hl⟩
    exact disjoint_left.1 hPw hy ⟨l, by rw [hcb]; exact hι.injective hl⟩
  · rw [hQr, hb]
    exact disjoint_image_of_injective hι.injective (hother l hli hlj)
  · rw [hb, hb, hb']
    exact hQ3

/-- Every diagram with smooth circles becomes nice and admissible by moves of its upper
circles. -/
theorem exists_moves_isNiceDiagram (hι : IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    {β : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hα : ∀ i, range (α i) = ι '' H.curves.alpha i)
    (hβ : ∀ i, range (β i) = ι '' H.curves.beta i)
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base)) :
    ∃ β', Relation.ReflTransGen
        (IsUpperMove H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)) (α, β) (α, β') ∧
      Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β'
        (ι ∘ H.curves.base) ∧
      Manifold3.IsNiceDiagram (H₁ ∩ H₂) α β' (range (ι ∘ H.curves.base)) ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β' (range (ι ∘ H.curves.base)) := by
  have hιT : ∀ x, ι x ∈ H₂ := fun x => (hr ▸ mem_range_self x : ι x ∈ H₁ ∩ H₂).2
  let Good : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints → Prop :=
    fun c => c.alpha = H.curves.alpha ∧ c.base = H.curves.base ∧ (∃ H', H.IsCurveChange c H') ∧
      ∃ β', Relation.ReflTransGen
          (IsUpperMove H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)) (α, β) (α, β') ∧
        Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β'
          (ι ∘ H.curves.base) ∧ ∀ i, range (β' i) = ι '' c.beta i
  have hpush : ∀ c, Good c → ∀ (Φ : ℝ → H.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ H.surface),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × H.surface => Φ p.1 p.2) →
      (∀ z, Φ 0 z = z) → (∀ t i, Φ t (c.base i) = c.base i) →
      ∀ d, (∃ H'', H.IsCurveChange d H'') → d.alpha = c.alpha → d.base = c.base →
        (∀ i, d.beta i = Φ 1 '' c.beta i) → Good d := by
    intro c ⟨hca, hcb, hch, β₁, hR, hD₁, hb₁⟩ Φ hΦ h0 hw d ⟨H'', hd⟩ hda hdb hdβ
    obtain ⟨β₂, hD₂, hb₂⟩ := exists_diagram_of_system hι hr hα hD₁ hd (hda.trans hca)
      (hdb.trans hcb) fun i => by
        obtain ⟨_, _, hβc, -⟩ := hch
        obtain ⟨f, hf, hfr⟩ := hβc i
        rw [hdβ]
        refine BoundsSingularDisc.of_homotopy hι hιT (Φ := fun t => Φ t) hΦ.continuous h0
          (Φ 1).toHomeomorph.isEmbedding hf.isEmbedding hfr ?_
        rw [← hb₁]
        exact boundsSingularDisc_of_attaching (hD₁.upper_isEmbedding i) (hD₁.upper_bounds i)
    refine ⟨hda.trans hca, hdb.trans hcb, ⟨H'', hd⟩, β₂, hR.tail ⟨rfl, Or.inl ?_⟩, hD₂, hb₂⟩
    exact isDiagramIsotopy_of_ambient hι hr hD₁ hD₂ hΦ.continuous h0
      (fun t i => by have := hw t i; rwa [hcb] at this) hb₁ fun i => by rw [hb₂, hdβ]
  obtain ⟨c, ⟨hca, hcb, hch, β', hR, hD', hb'⟩, hn⟩ := H.exists_isNice_of_closed
    (Fin.elim0 : Fin 0 → H.surface) Good (fun c hc => ⟨fun i => i.elim0, hc.2.2.1⟩)
    (fun c hgood χ => by
      obtain ⟨H', hc⟩ := hgood.2.2.1
      obtain ⟨d, H'', f, -, hd, -, hf, hiso, hbeta⟩ :=
        PointedHeegaardDiagram.exists_fingerMove_addBases (fun i : Fin 0 => i.elim0) hc χ
      obtain ⟨Φ, hΦ, -, h0, rfl, K, -, hKU, hK⟩ := hiso
      refine ⟨d, hpush c hgood Φ hΦ h0 (fun t i => hK t _ fun hi => ?_) d ⟨H'', hd⟩ hf.alpha_eq
        (funext fun l => ?_) hbeta, hf⟩
      · have := χ.base_notMem (Fin.castAdd 0 i)
        simp [CurveSystem.addBases, CurveSystem.base_triple] at this
        exact this (hKU hi)
      · have := congrFun hf.base_eq (Fin.castAdd 0 l)
        simpa [CurveSystem.addBases, CurveSystem.base_triple] using this)
    (fun c hgood site => by
      obtain ⟨H', hc⟩ := hgood.2.2.1
      obtain ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', rfl⟩ := hc
      set Hc : PointedHeegaardDiagram := { H with
        curves := c
        alpha_circle := hα'
        beta_circle := hβ'
        alpha_disjoint := hαd'
        beta_disjoint := hβd'
        isTransverse := ht'
        base_mem_complement := hw'
        existsUnique_base_alpha := hwα'
        existsUnique_base_beta := hwβ' }
      let s := site.ofAddBases
      obtain ⟨H'', hd, -⟩ := PointedHeegaardDiagram.exists_slideMove_of_site Hc s
      obtain ⟨δ, hδ, -, Φ, hΦ, h0, hw, ho, ha, hβs⟩ := s.exists_push hβd'
      obtain ⟨H₃, hc₃, -⟩ := Hc.exists_betaMove_of_push (d := s.parallelSystem δ) hΦ h0 hw
        (by rw [hβs]; rfl) (by
          have h := Hc.isTransverse.image_beta (Φ 1) ho ha
          rwa [hβs] at h)
      obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, rfl⟩ := hc₃
      obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩ := hd
      have hp : Good (s.parallelSystem δ) := hpush c hgood Φ hΦ h0 hw _
        ⟨_, ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, rfl⟩⟩ rfl rfl fun i => (congrFun hβs i).symm
      obtain ⟨hpa, hpb, -, β₁, hR₁, hD₁, hb₁⟩ := hp
      have hsl := s.isHandleslide_parallel hβd' hδ
      rcases hsl.2 with ⟨-, hbeq⟩ | ⟨hsl, -⟩
      · -- the slide is not one of the lower circles
        refine ⟨s.slidSystem, ⟨hgood.1, hgood.2.1, ⟨_, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩⟩, β₁,
          hR₁, hD₁, fun i => ?_⟩, rfl⟩
        rw [hb₁, hbeq]
      · obtain ⟨β₂, hmove, hD₂, hb₂⟩ := exists_handleslide hι hr hα hD₁ (d := s.slidSystem)
          ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩ hgood.1 hpb hgood.2.1 hb₁ hsl
        exact ⟨s.slidSystem, ⟨hgood.1, hgood.2.1, ⟨_, ⟨q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, rfl⟩⟩, β₂,
          hR₁.tail ⟨rfl, Or.inr hmove⟩, hD₂, hb₂⟩, rfl⟩)
    ⟨rfl, rfl, ⟨H, H.isCurveChange_self⟩, β, .refl, hD, hβ⟩
  obtain ⟨H', hc⟩ := hch
  obtain ⟨hα', hβ', hαd', hβd', ht', hw', hwα', hwβ', rfl⟩ := hc
  let Hc : PointedHeegaardDiagram := { H with
    curves := c
    alpha_circle := hα'
    beta_circle := hβ'
    alpha_disjoint := hαd'
    beta_disjoint := hβd'
    isTransverse := ht'
    base_mem_complement := hw'
    existsUnique_base_alpha := hwα'
    existsUnique_base_beta := hwβ' }
  have hnice : Hc.IsNice := H.isNice_of_addBases hn
  have hA : Manifold3.circleSet α = ι '' c.alphaUnion := by
    rw [CurveSystem.alphaUnion, hca, image_iUnion]
    exact iUnion_congr hα
  have hB : Manifold3.circleSet β' = ι '' c.betaUnion := by
    rw [CurveSystem.betaUnion, image_iUnion]
    exact iUnion_congr hb'
  refine ⟨β', hR, hD', ?_, ?_⟩
  · rw [← hr, range_comp, ← hcb]
    exact CurveSystem.isNiceDiagram_of_isNice hι ht' Hc.finite_crossings hnice hA hB Subset.rfl
  · rw [← hr, range_comp, ← hcb]
    exact CurveSystem.isAdmissibleDiagram_of_isAdmissible hι ht'
      (Hc.isAdmissible_of_isNice hnice) hA hB Subset.rfl

end Bridge

end
