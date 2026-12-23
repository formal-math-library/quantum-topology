/-
The sign of a current joined with curves that have no normal deformations.
-/
import Canon.Lemmas.FloerApplications.Taubes.Components.ComplexJoin
import Canon.Lemmas.FloerApplications.Taubes.Components.Glue

/-!
# Signs of unions of curves

A family of curves is joined with a second one whose normal operator is bijective and whose ends
have framings with evenly many unknowns and equations.  The ends of both are merged in their order,
the framing that is positive on translation stays, complex framings are joined, and the gluing
signs multiply.

## Main results

* `FarFloer.Taubes.exists_isListing`: the ends of the union in their order.
* `FarFloer.Taubes.isTranslationBorder_append`: the framing that is positive on translation.
* `FarFloer.Taubes.exists_isComplexNormalFraming_union`: a complex framing of the union.
* `FarFloer.Taubes.exists_carriesWithSign_union`: the sign of the union.
-/

open scoped Manifold ContDiff Topology
open Set EmbeddedContact SingularInstanton FarFloer.Signs

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

section

variable {ι ι₁ ι₂ : Type*} (e : ι₁ ⊕ ι₂ ≃ ι) {u : ι → Parametrisation M}
  (d : OrientationData α J) (lab : EndLabels u)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Points of different curves, or different points of one, stay different. -/
theorem liftPoint_injective {ι' : Type*} {i : ι' → ι} (hi : Function.Injective i) :
    Function.Injective (liftPoint (u := u) i) := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := hi h1
  exact Sigma.mk.inj_iff.2 ⟨rfl, h2⟩

/-- Labels of the two parts are labels of the union. -/
theorem isLabelling_of_parts (h₁ : EndLabels.IsLabelling d fun k => lab (e (.inl k)))
    (h₂ : EndLabels.IsLabelling d fun k => lab (e (.inr k))) : lab.IsLabelling d := by
  intro k
  obtain ⟨k | k, rfl⟩ := e.surjective k
  exacts [h₁ k, h₂ k]

/-- Listings of the ends of the two parts are merged to one of the union; ends of the second part
have evenly many unknowns and equations, so their places do not matter. -/
theorem exists_isListing {σ : ℤˣ} {L₁ : List (Σ k, (u (e (.inl k))).Domain)}
    {L₂ : List (Σ k, (u (e (.inr k))).Domain)}
    (h₁ : EndLabels.IsListing d (fun k => lab (e (.inl k))) σ L₁)
    (h₂ : EndLabels.IsListing d (fun k => lab (e (.inr k))) σ L₂)
    (heven : ∀ x ∈ L₂, Even (d.framing (lab.orbit (e (.inr x.1)) x.2)
        (lab.cover (e (.inr x.1)) x.2)).m ∧
      Even (d.framing (lab.orbit (e (.inr x.1)) x.2) (lab.cover (e (.inr x.1)) x.2)).n) :
    ∃ L : List (Σ k, (u k).Domain), lab.IsListing d σ L ∧ ∀ shift f,
      IsReordered (lab.withEnds d f L shift)
        (lab.withEnds d f (L₁.map (liftPoint fun k => e (.inl k)) ++
          L₂.map (liftPoint fun k => e (.inr k))) shift) 1 := by
  have i₁ : Function.Injective fun k => e (.inl k) := e.injective.comp Sum.inl_injective
  have i₂ : Function.Injective fun k => e (.inr k) := e.injective.comp Sum.inr_injective
  obtain ⟨L, hp, hs, hL⟩ := exists_pairwise_isReordered (fun shift x => lab.endBorder d x shift)
    (r := fun x y => Precedes d.order (lab.orbit x.1 x.2) (lab.orbit y.1 y.2))
    (L₁ := L₁.map (liftPoint fun k => e (.inl k))) (L₂ := L₂.map (liftPoint fun k => e (.inr k)))
    (fun _ _ => d.order.le_total _ _) (fun _ _ _ h h' => d.order.le_trans _ _ _ h h')
    (List.pairwise_map.2 h₁.2.2) (List.forall_mem_map.2 fun x hx _ => heven x hx)
  refine ⟨L, ⟨hp.nodup_iff.2 (List.nodup_append.2 ⟨h₁.1.map (liftPoint_injective i₁),
    h₂.1.map (liftPoint_injective i₂), ?_⟩), fun x => ?_, hs⟩, hL⟩
  · rintro x hx y hy rfl
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hy
    exact Sum.inr_ne_inl (e.injective (congrArg Sigma.fst hb))
  · rw [hp.mem_iff, List.mem_append]
    obtain ⟨k, z⟩ := x
    obtain ⟨k | k, rfl⟩ := e.surjective k
    · refine (or_iff_left fun h => ?_).trans
        ((List.mem_map_of_injective (liftPoint_injective i₁) (a := ⟨k, z⟩)).trans (h₁.2.1 _))
      obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      exact Sum.inr_ne_inl (e.injective (congrArg Sigma.fst hb))
    · refine (or_iff_right fun h => ?_).trans
        ((List.mem_map_of_injective (liftPoint_injective i₂) (a := ⟨k, z⟩)).trans (h₂.2.1 _))
      obtain ⟨b, -, hb⟩ := List.mem_map.1 h
      exact Sum.inl_ne_inr (e.injective (congrArg Sigma.fst hb))

variable {d lab}

/-- Framings along the two parts give one along the union. -/
theorem isFraming_extendBorder_append {f : (k : ι) → (u k).Domain → ℝ}
    (h0 : 0 ∈ normalTargets α J fun k => u (e (.inl k)))
    (h0' : 0 ∈ normalTargets α J fun k => u (e (.inr k)))
    {b₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k)))}
    {b₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))}
    (h₁ : b₁.IsFraming (normalOperator α J (fun k => u (e (.inl k))) fun k => f (e (.inl k)))
      (normalSections α J _) (normalTargets α J _) (normalForms _))
    (h₂ : b₂.IsFraming (normalOperator α J (fun k => u (e (.inr k))) fun k => f (e (.inr k)))
      (normalSections α J _) (normalTargets α J _) (normalForms _)) :
    ((extendBorder (fun k => e (.inl k)) b₁).append
      (extendBorder (fun k => e (.inr k)) b₂)).IsFraming (normalOperator α J u f)
        (normalSections α J u) (normalTargets α J u) (normalForms u) := by
  rw [← splitEquiv_push (α := α) (J := J)]
  exact ((splitEquiv α J e u).isFraming_push_iff (splitEquiv_normalOperator e u f) _).2
    (isFraming_productBorder h0 h0' h₁ h₂)

/-- A border positive on translation, with the empty border of the second part. -/
theorem isTranslationBorder_append
    (h0 : 0 ∈ normalTargets α J fun k => u (e (.inl k)))
    (h0' : 0 ∈ normalTargets α J fun k => u (e (.inr k)))
    {b₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k)))}
    {b₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))}
    (h₁ : IsTranslationBorder α J (fun k => u (e (.inl k))) b₁) (hm : b₂.m = 0) (hn : b₂.n = 0)
    (h₂ : b₂.IsFraming (normalOperator α J (fun k => u (e (.inr k))) 0)
      (normalSections α J _) (normalTargets α J _) (normalForms _)) :
    IsTranslationBorder α J u ((extendBorder (fun k => e (.inl k)) b₁).append
      (extendBorder (fun k => e (.inr k)) b₂)) := by
  refine ⟨?_, ?_, isFraming_extendBorder_append e (f := 0) h0 h0' h₁.2.2.1 h₂, fun i => ?_⟩
  · show b₁.m + b₂.m = 0
    rw [h₁.1, hm]
  · show b₁.n + b₂.n = 1
    rw [h₁.2.1, hn]
  · change Fin (b₁.n + b₂.n) at i
    show 0 < (Fin.append (b₁.Q (translationField α J fun k => u (e (.inl k))))
      (b₂.Q (translationField α J fun k => u (e (.inr k)))) : Fin (b₁.n + b₂.n) → ℝ) i
    induction i using Fin.addCases with
    | left i => exact (Fin.append_left _ _ i).symm ▸ h₁.2.2.2 i
    | right i => exact absurd i.isLt (by omega)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A border in another order frames the same maps. -/
theorem isFraming_of_isReordered {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D D' : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {f g : Border U T}
    {ε : ℤ} (hl : IsLinearOn D' U0 T0) (h : IsReordered f g ε) (hg : g.IsFraming D U0 T0 Q0) :
    f.IsFraming D U0 T0 Q0 := by
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := hl
  obtain ⟨σ, π, h1, h2, h3, -⟩ := h
  exact FloerAnalysis.Orientation.isFraming_reindex σ π h1 h2 h3 hg

omit e in
/-- A complex border along some of the curves is a complex border along all of them. -/
theorem extendBorder_ofComplex {ι' : Type*} {i : ι' → ι} (hi : Function.Injective i) (k l : ℕ)
    (ψ : Fin k → FormAlong fun a => u (i a)) (Q : (SectionAlong fun a => u (i a)) → Fin l → ℂ)
    (A : Matrix (Fin l) (Fin k) ℂ) :
    extendBorder i (Border.ofComplex (rotateForm α J fun a => u (i a)) k l ψ Q A) =
      Border.ofComplex (rotateForm α J u) k l (fun a => extendForm i (ψ a))
        (fun η => Q fun a => η (i a)) A := by
  refine carryBorder_ofComplex _ _ (fun f => funext fun k => ?_) k l ψ Q A
  show _ = fun z => (complexStructure α J ((u k).map z).2).comp (extendForm i f k z)
  by_cases h : ∃ a, i a = k
  · obtain ⟨a, rfl⟩ := h
    rw [extendForm_apply hi, extendForm_apply hi]
    rfl
  · have h' : ∀ a, i a ≠ k := fun a ha => h ⟨a, ha⟩
    rw [extendForm_of_ne _ _ h', extendForm_of_ne _ _ h']
    exact funext fun z => (ContinuousLinearMap.comp_zero _).symm

/-- Complex framings along the two parts give one along the union. -/
theorem exists_isComplexNormalFraming_union {D : SectionAlong u → FormAlong u}
    (hl : IsLinearOn D (normalSections α J u) (normalTargets α J u))
    (h0 : 0 ∈ normalTargets α J fun k => u (e (.inl k)))
    (h0' : 0 ∈ normalTargets α J fun k => u (e (.inr k)))
    {c₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k)))}
    {c₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))}
    (h₁ : IsComplexNormalFraming α J (fun k => u (e (.inl k))) c₁)
    (h₂ : IsComplexNormalFraming α J (fun k => u (e (.inr k))) c₂) :
    ∃ c, IsComplexNormalFraming α J u c ∧ IsReordered c
      ((extendBorder (fun k => e (.inl k)) c₁).append (extendBorder (fun k => e (.inr k)) c₂))
        1 := by
  obtain ⟨k₁, l₁, ψ₁, Q₁, M₁, rfl, hQ₁, hc₁⟩ := h₁
  obtain ⟨k₂, l₂, ψ₂, Q₂, M₂, rfl, hQ₂, hc₂⟩ := h₂
  have hr := isReordered_joinComplex (rotateForm α J u)
    (fun a => extendForm (fun k => e (.inl k)) (ψ₁ a))
    (fun η : SectionAlong u => Q₁ fun a => η (e (.inl a))) M₁
    (fun a => extendForm (fun k => e (.inr k)) (ψ₂ a))
    (fun η : SectionAlong u => Q₂ fun a => η (e (.inr a))) M₂
  rw [← extendBorder_ofComplex (i := fun k => e (.inl k)) (e.injective.comp Sum.inl_injective),
    ← extendBorder_ofComplex (i := fun k => e (.inr k)) (e.injective.comp Sum.inr_injective)] at hr
  refine ⟨_, ⟨k₁ + k₂, l₁ + l₂, _, _, _, rfl, fun η hη i => ?_, isFraming_of_isReordered hl hr
    (isFraming_extendBorder_append e (f := 1) h0 h0' hc₁ hc₂)⟩, hr⟩
  have hη' := (splitSection_mem_iff e u η).2 hη
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left _ _ i).trans ((hQ₁ _ hη'.1 i).trans
      (congrArg (Complex.I * ·) (Fin.append_left _ _ i).symm))
  | right i => exact (Fin.append_right _ _ i).trans ((hQ₂ _ hη'.2 i).trans
      (congrArg (Complex.I * ·) (Fin.append_right _ _ i).symm))

/-- The two classes of a gluing are linear subspaces. -/
theorem exists_isLinearOn {neg pos : List (Σ k, (u k).Domain)}
    {b c : Border (SectionAlong u) (FormAlong u)} {σ : ℤ}
    (h : lab.CarriesWithSign d neg pos b c σ) :
    ∃ D : SectionAlong u → FormAlong u,
      IsLinearOn D (normalSections α J u) (normalTargets α J u) := by
  obtain ⟨T, hT⟩ := h
  exact ⟨_, (hT T le_rfl).1 0 ⟨le_rfl, zero_le_one⟩⟩

omit e in
/-- Borders with even ends stay even. -/
theorem even_withEnds {L : List (Σ k, (u k).Domain)} (hL : ∀ x ∈ L,
      Even (d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)).m ∧
        Even (d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)).n)
    {b : Border (SectionAlong u) (FormAlong u)} (hb : Even b.m ∧ Even b.n) (shift : ℝ) :
    Even (lab.withEnds d b L shift).m ∧ Even (lab.withEnds d b L shift).n := by
  induction L generalizing b with
  | nil => exact hb
  | cons x L ih =>
    obtain ⟨hx, hL⟩ := List.forall_mem_cons.1 hL
    exact ih hL (b := b.append (lab.endBorder d x shift)) ⟨hb.1.add hx.1, hb.2.add hx.2⟩

/-- **The sign of a union of curves.**  The second family has a bijective normal operator and even
ends; then it multiplies the sign of the first by its own. -/
theorem exists_carriesWithSign_union {neg₁ pos₁ : List (Σ k, (u (e (.inl k))).Domain)}
    {neg₂ pos₂ : List (Σ k, (u (e (.inr k))).Domain)}
    {b₁ c₁ : Border (SectionAlong fun k => u (e (.inl k))) (FormAlong fun k => u (e (.inl k)))}
    {b₂ c₂ : Border (SectionAlong fun k => u (e (.inr k))) (FormAlong fun k => u (e (.inr k)))}
    {σ₁ σ₂ : ℤ} (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hl₁ : EndLabels.IsOrderedLabelling d (fun k => lab (e (.inl k))) neg₁ pos₁)
    (hl₂ : EndLabels.IsOrderedLabelling d (fun k => lab (e (.inr k))) neg₂ pos₂)
    (hb₁ : IsTranslationBorder α J (fun k => u (e (.inl k))) b₁) (hm : b₂.m = 0) (hn : b₂.n = 0)
    (hb₂ : b₂.IsFraming (normalOperator α J (fun k => u (e (.inr k))) 0)
      (normalSections α J _) (normalTargets α J _) (normalForms _))
    (hc₁ : IsComplexNormalFraming α J (fun k => u (e (.inl k))) c₁)
    (hc₂ : IsComplexNormalFraming α J (fun k => u (e (.inr k))) c₂)
    (hg₁ : EndLabels.CarriesWithSign d (fun k => lab (e (.inl k))) neg₁ pos₁ b₁ c₁ σ₁)
    (hg₂ : EndLabels.CarriesWithSign d (fun k => lab (e (.inr k))) neg₂ pos₂ b₂ c₂ σ₂)
    (heven : ∀ x ∈ neg₂ ++ pos₂, Even (d.framing (lab.orbit (e (.inr x.1)) x.2)
        (lab.cover (e (.inr x.1)) x.2)).m ∧
      Even (d.framing (lab.orbit (e (.inr x.1)) x.2) (lab.cover (e (.inr x.1)) x.2)).n) :
    ∃ neg pos b c, lab.IsOrderedLabelling d neg pos ∧ IsTranslationBorder α J u b ∧
      IsComplexNormalFraming α J u c ∧ lab.CarriesWithSign d neg pos b c (σ₁ * σ₂) := by
  have hneg := fun x hx => heven x (List.mem_append_left _ hx)
  have hpos := fun x hx => heven x (List.mem_append_right _ hx)
  have hb : Even b₂.m ∧ Even b₂.n := by
    rw [hm, hn]
    exact ⟨.zero, .zero⟩
  have hc : Even c₂.m ∧ Even c₂.n := by
    obtain ⟨k, l, ψ, Q, A, rfl, -⟩ := hc₂
    exact ⟨even_two.mul_left k, even_two.mul_left l⟩
  have h0 : 0 ∈ normalTargets α J fun k => u (e (.inl k)) := by
    obtain ⟨D, -, F, hF⟩ := exists_isLinearOn hg₁
    exact hF ▸ F.zero_mem
  have h0' : 0 ∈ normalTargets α J fun k => u (e (.inr k)) := by
    obtain ⟨D, -, F, hF⟩ := exists_isLinearOn hg₂
    exact hF ▸ F.zero_mem
  have hg := carriesWithSign_append hg₁ hg₂ hσ₁ hσ₂ hb hc fun T =>
    ((even_withEnds hneg hb _).1.add (even_withEnds hneg hb _).2).mul_left _
  obtain ⟨D, hl⟩ := exists_isLinearOn hg
  obtain ⟨neg, hn', hneg'⟩ := exists_isListing e d lab hl₁.2.1 hl₂.2.1 hneg
  obtain ⟨pos, hp', hpos'⟩ := exists_isListing e d lab hl₁.2.2 hl₂.2.2 hpos
  obtain ⟨c, hc', hcr⟩ := exists_isComplexNormalFraming_union e hl h0 h0' hc₁ hc₂
  obtain ⟨T₀, hT₀⟩ := hg
  refine ⟨neg, pos, _, c, ⟨isLabelling_of_parts e d lab hl₁.1 hl₂.1, hn', hp'⟩,
    isTranslationBorder_append e h0 h0' hb₁ hm hn hb₂, hc', T₀, fun T hT => ?_⟩
  have h := transportSign_of_isReordered (hT₀ T hT) (mul_ne_zero hσ₁ hσ₂) (hneg' (-T) _)
    ((hpos' T c).trans (hcr.foldl (fun x => lab.endBorder d x T) _))
  simpa using h

end

end FarFloer.Taubes

end
