/-
Gluing charts and carrying them along isomorphisms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart
import Canon.Lemmas.DefectTQFT.Bord.Union

/-!
# Charts of unions

Charts of the two halves of a complex that agree on the common points and nowhere else meet glue
to a chart in the union of the drawings; a chart composed with an isomorphism of complexes is a
chart.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.exists_glue`.
* `DefectTQFT.StratifiedComplex.SpaceChart.exists_comp_iso`.
-/

open Set Topology Filter

noncomputable section

universe u v

namespace DefectTQFT

/-- A map that is an affine selection on two closed pieces covering its domain is one. -/
theorem isAffineSelectionAt_of_pieces {X V W : Type*} {A B : Type v} [TopologicalSpace X]
    [TopologicalSpace A]
    [TopologicalSpace B] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {coord : X → V} {F : X → W} {j₁ : A → X} {j₂ : B → X} (hj₁ : IsClosedEmbedding j₁)
    (hj₂ : IsClosedEmbedding j₂) (hcov : ∀ x, x ∈ range j₁ ∪ range j₂)
    (h₁ : ∀ a, PL.IsAffineSelectionAt (coord ∘ j₁) (F ∘ j₁) a)
    (h₂ : ∀ b, PL.IsAffineSelectionAt (coord ∘ j₂) (F ∘ j₂) b) (x : X) :
    PL.IsAffineSelectionAt coord F x := by
  classical
  have key : ∀ {R : Type v} [TopologicalSpace R] {j : R → X}, IsClosedEmbedding j →
      (∀ a, PL.IsAffineSelectionAt (coord ∘ j) (F ∘ j) a) →
      ∃ (U : Set X) (S : Finset (V →ᵃ[ℝ] W)), U ∈ 𝓝 x ∧
        ∀ a, j a ∈ U → ∃ s ∈ S, F (j a) = s (coord (j a)) := fun {R} _ {j} hj h => by
    by_cases hx : x ∈ range j
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨U, hU, S, hS⟩ := h a
      rw [hj.isEmbedding.isInducing.nhds_eq_comap] at hU
      obtain ⟨U', hU', hUU⟩ := mem_comap.1 hU
      exact ⟨U', S, hU', fun b hb => hS b (hUU hb)⟩
    · exact ⟨(range j)ᶜ, ∅, hj.isClosed_range.isOpen_compl.mem_nhds hx,
        fun b hb => absurd (mem_range_self b) hb⟩
  obtain ⟨U₁, S₁, hU₁, hS₁⟩ := key hj₁ h₁
  obtain ⟨U₂, S₂, hU₂, hS₂⟩ := key hj₂ h₂
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, S₁ ∪ S₂, fun y hy => ?_⟩
  rcases hcov y with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨s, hs, e⟩ := hS₁ a hy.1
    exact ⟨s, Finset.mem_union_left _ hs, e⟩
  · obtain ⟨s, hs, e⟩ := hS₂ b hy.2
    exact ⟨s, Finset.mem_union_right _ hs, e⟩

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {ι : Type*}
  {lab : (ι → ℝ) → Option (Σ i, L i)} {vol : ∀ k, (Fin k → ι → ℝ) → ℝ}

namespace SpaceChart

/-- Charts of the halves of a complex which agree on the common points and meet nowhere else glue
to a chart in the union. -/
theorem exists_glue {P P₁ P₂ : StratifiedComplex L c} {X₁ X₂ : Set (ι → ℝ)} (h₁ : Sub P₁ P)
    (h₂ : Sub P₂ P) (hP : P.faces ⊆ P₁.faces ∪ P₂.faces) (C₁ : SpaceChart P₁ X₁ lab vol)
    (C₂ : SpaceChart P₂ X₂ lab vol)
    (agree : ∀ y z, y.1 = z.1 → (C₁.toHomeomorph y).1 = (C₂.toHomeomorph z).1)
    (meet : ∀ y z, (C₁.toHomeomorph y).1 = (C₂.toHomeomorph z).1 → y.1 = z.1) :
    ∃ C : SpaceChart P (X₁ ∪ X₂) lab vol,
      (∀ y, (C.toHomeomorph (h₁.point y)).1 = (C₁.toHomeomorph y).1) ∧
      ∀ z, (C.toHomeomorph (h₂.point z)).1 = (C₂.toHomeomorph z).1 := by
  classical
  let g : P₁.Space ⊕ P₂.Space → P.Space := Sum.elim h₁.point h₂.point
  let Φ : P₁.Space ⊕ P₂.Space → (X₁ ∪ X₂ : Set (ι → ℝ)) := Sum.elim
    (fun y => ⟨_, .inl (C₁.toHomeomorph y).2⟩) fun z => ⟨_, .inr (C₂.toHomeomorph z).2⟩
  have hg : Function.Surjective g := fun x =>
    (exists_point_of_cover h₁ h₂ hP x).elim (fun ⟨y, hy⟩ => ⟨.inl y, hy⟩)
      fun ⟨z, hz⟩ => ⟨.inr z, hz⟩
  have hgc : Continuous g := h₁.continuous_point.sumElim h₂.continuous_point
  have hΦc : Continuous Φ :=
    ((C₁.continuous_val).subtype_mk _).sumElim ((C₂.continuous_val).subtype_mk _)
  have compat : ∀ a b, g a = g b ↔ Φ a = Φ b := by
    rintro (y | z) (y' | z') <;> simp only [g, Φ, Sum.elim_inl, Sum.elim_inr, Subtype.ext_iff,
      Sub.point]
    · exact ⟨fun h => by rw [Subtype.ext h], fun h => by
        rw [C₁.toHomeomorph.injective (Subtype.ext h)]⟩
    · exact ⟨agree y z', meet y z'⟩
    · exact ⟨fun h => (agree y' z h.symm).symm, fun h => (meet y' z h.symm).symm⟩
    · exact ⟨fun h => by rw [Subtype.ext h], fun h => by
        rw [C₂.toHomeomorph.injective (Subtype.ext h)]⟩
  have hΦs : Function.Surjective Φ := by
    rintro ⟨v, hv | hv⟩
    · exact ⟨.inl (C₁.toHomeomorph.symm ⟨v, hv⟩), by simp [Φ]⟩
    · exact ⟨.inr (C₂.toHomeomorph.symm ⟨v, hv⟩), by simp [Φ]⟩
  let F : P.Space → (X₁ ∪ X₂ : Set (ι → ℝ)) := fun x => Φ (Function.surjInv hg x)
  have hFg : ∀ a, F (g a) = Φ a := fun a => (compat _ a).1 (Function.surjInv_eq hg _)
  have hFb : Function.Bijective F :=
    ⟨fun x y h => by
      simpa [Function.surjInv_eq hg] using (compat _ _).2 h,
      fun v => let ⟨a, ha⟩ := hΦs v; ⟨g a, (hFg a).trans ha⟩⟩
  have hFc : Continuous F :=
    (hgc.isClosedMap.isQuotientMap hgc hg).continuous_iff.2 (hΦc.congr fun a => (hFg a).symm)
  let f : P.Space ≃ₜ (X₁ ∪ X₂ : Set (ι → ℝ)) :=
    hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb)
  have hf₁ : ∀ y, (f (h₁.point y)).1 = (C₁.toHomeomorph y).1 :=
    fun y => congrArg Subtype.val (hFg (.inl y))
  have hf₂ : ∀ z, (f (h₂.point z)).1 = (C₂.toHomeomorph z).1 :=
    fun z => congrArg Subtype.val (hFg (.inr z))
  have : CompactSpace X₁ := C₁.toHomeomorph.compactSpace
  have : CompactSpace X₂ := C₂.toHomeomorph.compactSpace
  let j₁ : X₁ → (X₁ ∪ X₂ : Set (ι → ℝ)) := inclusion subset_union_left
  let j₂ : X₂ → (X₁ ∪ X₂ : Set (ι → ℝ)) := inclusion subset_union_right
  have hs₁ : ∀ v, (f.symm (j₁ v)).1 = (C₁.toHomeomorph.symm v).1 := fun v => by
    rw [show f.symm (j₁ v) = h₁.point (C₁.toHomeomorph.symm v) from
      f.symm_apply_eq.2 (Subtype.ext (by rw [hf₁, Homeomorph.apply_symm_apply]))]
    rfl
  have hs₂ : ∀ v, (f.symm (j₂ v)).1 = (C₂.toHomeomorph.symm v).1 := fun v => by
    rw [show f.symm (j₂ v) = h₂.point (C₂.toHomeomorph.symm v) from
      f.symm_apply_eq.2 (Subtype.ext (by rw [hf₂, Homeomorph.apply_symm_apply]))]
    rfl
  refine ⟨{ toHomeomorph := f
            isPL := isAffineSelectionAt_of_pieces
              (h₁.continuous_point.isClosedEmbedding h₁.injective_point)
              (h₂.continuous_point.isClosedEmbedding h₂.injective_point)
              (fun x => exists_point_of_cover h₁ h₂ hP x)
              (fun y => (C₁.isPL y).congr_of_eventuallyEq (Eventually.of_forall hf₁))
              (fun z => (C₂.isPL z).congr_of_eventuallyEq (Eventually.of_forall hf₂))
            isPL_symm := isAffineSelectionAt_of_pieces
              (continuous_inclusion _ |>.isClosedEmbedding (inclusion_injective _) :
                  IsClosedEmbedding j₁)
              (continuous_inclusion _ |>.isClosedEmbedding (inclusion_injective _) :
                  IsClosedEmbedding j₂)
              (fun v => v.2.imp (fun h => ⟨⟨v.1, h⟩, rfl⟩) fun h => ⟨⟨v.1, h⟩, rfl⟩)
              (fun v => (C₁.isPL_symm v).congr_of_eventuallyEq (Eventually.of_forall hs₁))
              (fun v => (C₂.isPL_symm v).congr_of_eventuallyEq (Eventually.of_forall hs₂))
            labelAt_eq := ?_
            pos := ?_ }, hf₁, hf₂⟩
  · intro x
    rcases exists_point_of_cover h₁ h₂ hP x with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · rw [h₁.labelAt_point, C₁.labelAt_eq, hf₁]
    · rw [h₂.labelAt_point, C₂.labelAt_eq, hf₂]
  · intro s σ k hs p hsT hσ hps hp h0
    have half : ∀ {R : StratifiedComplex L c} {Y : Set (ι → ℝ)} (h : Sub R P)
        (C : SpaceChart R Y lab vol), (∀ y, (f (h.point y)).1 = (C.toHomeomorph y).1) →
        s ∈ R.faces → 0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
          vol k fun a => (f (p a)).1 := by
      intro R Y h C hC hsR
      let q : Fin k → R.Space := fun a =>
        ⟨(p a).1, h.mem_points_of_support (p a) hsR (hps a).le⟩
      have hq : ∀ a, (f (p a)).1 = (C.toHomeomorph (q a)).1 := fun a => hC (q a)
      have hsR' := (h.isTop_iff hsR).1 hsT
      rw [h.orient_eq s hsR']
      simp only [hq]
      refine C.pos s σ k hs q hsR' ((h.label_eq s hsR).symm.trans hσ)
        (fun a => (h.support_point (q a)).symm.trans (hps a)) (fun w hw => ?_) h0
      obtain ⟨x, hx1, hx2⟩ := hp w hw
      have hxs : P.support x.1 ⊆ s := fun v hv => by
        by_contra hvs
        refine (ne_zero_iff_mem_support x v).2 hv ?_
        rw [hx1, Finset.sum_apply]
        exact Finset.sum_eq_zero fun a _ => by
          simp [eq_zero_of_support_subset (p a) (hps a).le hvs]
      refine ⟨⟨x.1, h.mem_points_of_support x hsR hxs⟩, hx1, ?_⟩
      simp only [← hq, ← hx2]
      exact (hC _).symm
    rcases hP (IsTop.mem_faces hsT) with hs' | hs'
    · exact half h₁ C₁ hf₁ hs'
    · exact half h₂ C₂ hf₂ hs'

/-- A chart after an isomorphism of complexes is a chart. -/
theorem exists_comp_iso {P Q : StratifiedComplex L c} {X : Set (ι → ℝ)}
    (C : SpaceChart P X lab vol) (e : Iso Q P) (hvol : IsVolume X lab vol) :
    ∃ C' : SpaceChart Q X lab vol, ∀ y, C'.toHomeomorph y = C.toHomeomorph (e.toHomeomorph y) := by
  refine ⟨{ toHomeomorph := e.toHomeomorph.trans C.toHomeomorph
            isPL := fun y =>
              (C.isPL _).comp (e.isPL y) e.toHomeomorph.continuous.continuousAt
            isPL_symm := fun v =>
              (e.isPL_symm _).comp (C.isPL_symm v) C.toHomeomorph.symm.continuous.continuousAt
            labelAt_eq := fun y => (e.labelAt_eq y).symm.trans (C.labelAt_eq _)
            pos := ?_ }, fun y => rfl⟩
  intro s σ k hs p hsT hσ hps hp h0
  have hk : 0 < k := hs ▸ Finset.card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
  choose φ hφ hφg using hp
  let ψ : stdSimplex ℝ (Fin k) → Q.Space := fun w => φ w.1 w.2
  let a : (Fin k → ℝ) →ₗ[ℝ] ℕ → ℝ := Fintype.linearCombination ℝ fun i => (p i).1
  have ha : ∀ w : stdSimplex ℝ (Fin k), (ψ w).1 = a w.1 := fun w => by
    rw [Fintype.linearCombination_apply]
    exact hφ _ w.2
  have hψ : Continuous ψ := continuous_induced_rng.2 (continuous_pi fun v =>
    ((((LinearMap.proj v).comp a).continuous_of_finiteDimensional.comp
      continuous_subtype_val).congr fun w => (congrFun (ha w) v).symm))
  obtain ⟨r, u, hD, hr⟩ := exists_affine_piece hk (fun w => (e.toHomeomorph (ψ w)).1)
    P.vertexFinset (fun w v hv => (e.toHomeomorph (ψ w)).2.2.1 v hv)
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hψ)) fun w =>
      (e.isPL _).comp (PL.isAffineSelectionAt_of_eventually_eq_affine a.toAffineMap
        (Eventually.of_forall ha)) hψ.continuousAt
  have hr0 : ∀ i j, 0 < (r i).1 j := fun i => by
    obtain ⟨x, hx, hx1, -, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
    obtain rfl : x = r i := Subtype.ext (by
      rw [hx1, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp)
    exact hx
  have hone : ∀ i, ∃ x : stdSimplex ℝ (Fin k), x = r i ∧ (∀ j, 0 < x.1 j) ∧
      ∀ v, (e.toHomeomorph (ψ x)).1 v ≠ 0 ↔ v ∈ u := fun i => by
    obtain ⟨x, hx, hx1, -, hxu⟩ := hr _ (single_mem_stdSimplex ℝ i)
    refine ⟨x, Subtype.ext ?_, hx, hxu⟩
    rw [hx1, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  set q : Fin k → Q.Space := fun i => ψ (r i)
  have hqs : ∀ i, Q.support (q i).1 = s := fun i => by
    obtain ⟨x, rfl, hx, -⟩ := hone i
    exact support_eq_of_pos (fun j => (hps j).le) h0 hx (hφ _ (r i).2)
  have hqu : ∀ i, P.support (e.toHomeomorph (q i)).1 = u := fun i => by
    obtain ⟨x, rfl, -, hxu⟩ := hone i
    ext v
    rw [← ne_zero_iff_mem_support]
    exact hxu v
  have hgw : ∀ i, (C.toHomeomorph (e.toHomeomorph (q i))).1 =
      ∑ l, (r i).1 l • (C.toHomeomorph (e.toHomeomorph (p l))).1 := fun i => hφg _ (r i).2
  have hdq : frameDet s hs (fun i => (q i).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [q, ψ, hφ]
    exact frameDet_sum_smul s hs _ _
  have hq0 : frameDet s hs (fun i => (q i).1) ≠ 0 := hdq ▸ mul_ne_zero hD h0
  have mean : ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x : Q.Space, x.1 = ∑ i, w i • (q i).1 ∧
      (e.toHomeomorph x).1 = ∑ i, w i • (e.toHomeomorph (q i)).1 ∧
      (C.toHomeomorph (e.toHomeomorph x)).1 =
        ∑ i, w i • (C.toHomeomorph (e.toHomeomorph (q i))).1 := fun w hw => by
    obtain ⟨x, -, hx1, hx2, -⟩ := hr w hw
    refine ⟨ψ x, ?_, hx2, ?_⟩
    · rw [ha, hx1, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← ha]
    · rw [show (C.toHomeomorph (e.toHomeomorph (ψ x))).1 = _ from hφg _ x.2]
      simp only [hgw, hx1]
      exact (sum_smul_sum w (fun i => (r i).1)
        fun l => (C.toHomeomorph (e.toHomeomorph (p l))).1).symm
  have hlab : P.label u = some σ := by
    have h := e.labelAt_eq (q ⟨0, hk⟩)
    simp only [labelAt, hqu, hqs, hσ] at h
    exact h
  have hli : LinearIndependent ℝ fun i => (e.toHomeomorph (q i)).1 := by
    rw [Fintype.linearIndependent_iff]
    intro b hb
    refine Fintype.linearIndependent_iff.1 (linearIndependent_of_frameDet_ne_zero hq0) b
      (sum_smul_eq_zero_of_affine hk _ _ (fun w hw w' hw' h => ?_) hb)
    obtain ⟨x, hx1, hx2, -⟩ := mean w hw
    obtain ⟨x', hx1', hx2', -⟩ := mean w' hw'
    rw [← hx1, ← hx1', e.toHomeomorph.injective (Subtype.ext (hx2.trans (h.trans hx2'.symm)))]
  have husub : ∀ i, ∀ v ∉ u, (e.toHomeomorph (q i)).1 v = 0 :=
    fun i v hv => eq_zero_of_support_subset _ (hqu i).le hv
  obtain ⟨σ', hσ', hσc⟩ := id hsT
  obtain rfl : σ' = σ := Option.some_inj.1 (hσ'.symm.trans hσ)
  have hu : u.card = k :=
    le_antisymm (by have := P.card_le hlab; omega) (card_le_of_linearIndependent husub hli)
  have hu0 := frameDet_ne_zero hu husub hli
  have huT : P.IsTop u := ⟨σ', hlab, by omega⟩
  have h1 := e.orientation_eq s u k hs hu q hsT huT (fun i => (hqs i).le) (fun i => (hqu i).le)
    (fun w hw => let ⟨x, hx1, hx2, _⟩ := mean w hw; ⟨x, hx1, hx2⟩) hq0 hu0
  have h2 := C.pos u σ' k hu (fun i => e.toHomeomorph (q i)) huT hlab hqu
    (fun w hw => let ⟨x, _, hx2, hx3⟩ := mean w hw; ⟨e.toHomeomorph x, hx2, hx3⟩) hu0
  have h3 := hvol σ' k (fun l => (C.toHomeomorph (e.toHomeomorph (p l))).1)
    (Matrix.of fun i j => (r i).1 j)
    (fun w hw hw0 => by
      have hs' : Q.support (φ w hw).1 = s :=
        support_eq_of_pos (fun a => (hps a).le) h0 hw0 (hφ w hw)
      rw [show ∑ a, w a • (C.toHomeomorph (e.toHomeomorph (p a))).1 =
        (C.toHomeomorph (e.toHomeomorph (φ w hw))).1 from (hφg w hw).symm]
      exact ⟨(C.toHomeomorph _).2, (C.labelAt_eq _).symm.trans
        ((e.labelAt_eq _).trans ((congrArg Q.label hs').trans hσ))⟩)
    (fun i => (r i).2.2) hr0
  simp only [Matrix.of_apply, ← hgw] at h3
  rw [hdq] at h1
  rw [h3] at h2
  have h12 := mul_pos h1 h2
  refine pos_of_mul_pos_right (a := ((Matrix.of fun i j => (r i).1 j).det *
    (((P.orient u : ℤ) : ℝ) * frameDet u hu fun i => (e.toHomeomorph (q i)).1)) ^ 2) ?_
    (sq_nonneg _)
  calc (0 : ℝ) < _ := h12
    _ = _ := by simp only [Homeomorph.trans_apply]; ring

end SpaceChart

end StratifiedComplex

end DefectTQFT

end
