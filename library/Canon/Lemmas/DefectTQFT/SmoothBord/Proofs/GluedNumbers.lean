/-
Common numbers for the vertices of two triangulations of a glued bordism.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.GluedBordism

/-!
# Common numbers for the vertices of two triangulations of a glued bordism

The vertices of two triangulations of one bordism have common numbers that increase on each simplex
and agree at the ends. Two bordisms with such numbers and a common end give numbers for the glued
bordism.

## Main results

* `DefectTQFT.SmoothedBordism.AreNumbered`: the common numbers.
* `DefectTQFT.SmoothedBordism.AreNumbered.exists_glued`: the numbers for the glued bordism.
-/

open Function Set

noncomputable section

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {r : SmoothedTriangulation P}

/-- The numbers `e` and `e'` of the vertices of two triangulations of one bordism increase on each
simplex, and they agree at the ends. -/
structure AreNumbered {W : BordismB X Y} {N : ℕ} (u u' : SmoothedBordism W s t)
    (e : Fin u.toTriangulation.numVertices → Fin N)
    (e' : Fin u'.toTriangulation.numVertices → Fin N) : Prop where
  injective : Injective e
  injective' : Injective e'
  strictMonoOn : ∀ c ∈ u.toTriangulation.faces, StrictMonoOn e c
  strictMonoOn' : ∀ c ∈ u'.toTriangulation.faces, StrictMonoOn e' c
  inVertex : ∀ v, e (u.inVertex v) = e' (u'.inVertex v)
  outVertex : ∀ v, e (u.outVertex v) = e' (u'.outVertex v)
  strictMono_inVertex : StrictMono fun v => e (u.inVertex v)
  strictMono_outVertex : StrictMono fun v => e (u.outVertex v)

theorem AreNumbered.symm {W : BordismB X Y} {N : ℕ} {u u' : SmoothedBordism W s t}
    {e : Fin u.toTriangulation.numVertices → Fin N}
    {e' : Fin u'.toTriangulation.numVertices → Fin N} (h : u.AreNumbered u' e e') :
    u'.AreNumbered u e' e where
  injective := h.injective'
  injective' := h.injective
  strictMonoOn := h.strictMonoOn'
  strictMonoOn' := h.strictMonoOn
  inVertex v := (h.inVertex v).symm
  outVertex v := (h.outVertex v).symm
  strictMono_inVertex := by simpa only [h.inVertex] using h.strictMono_inVertex
  strictMono_outVertex := by simpa only [h.outVertex] using h.strictMono_outVertex

variable {W₁ : BordismB X Y} {W₂ : BordismB Y P} {V : BordismB X P} {j₁ : W₁.carrier → V.carrier}
  {j₂ : W₂.carrier → V.carrier} {u₁ u₁' : SmoothedBordism W₁ s t} {u₂ u₂' : SmoothedBordism W₂ t r}
  {u u' : SmoothedBordism V s r}
  {g₁ : Fin u₁.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {g₂ : Fin u₂.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {g₁' : Fin u₁'.toTriangulation.numVertices → Fin u'.toTriangulation.numVertices}
  {g₂' : Fin u₂'.toTriangulation.numVertices → Fin u'.toTriangulation.numVertices}

/-- Numbers for the vertices of a glued bordism. -/
theorem IsGlued.exists_number (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂) {N : ℕ}
    {f₁ : Fin u₁.toTriangulation.numVertices → Fin N}
    {f₂ : Fin u₂.toTriangulation.numVertices → Fin N} (h₁ : Injective f₁) (h₂ : Injective f₂)
    (hm₁ : ∀ c ∈ u₁.toTriangulation.faces, StrictMonoOn f₁ c)
    (hm₂ : ∀ c ∈ u₂.toTriangulation.faces, StrictMonoOn f₂ c)
    (hf : ∀ a b, f₁ a = f₂ b ↔ ∃ v, u₁.outVertex v = a ∧ u₂.inVertex v = b) :
    ∃ e : Fin u.toTriangulation.numVertices → Fin N, Injective e ∧
      (∀ c ∈ u.toTriangulation.faces, StrictMonoOn e c) ∧ (∀ v, e (g₁ v) = f₁ v) ∧
      ∀ v, e (g₂ v) = f₂ v := by
  classical
  have hg₁ := h.isAmalgam.strictMono₀
  have hg₂ := h.isAmalgam.strictMono₁
  have hfg : ∀ a b, f₁ a = f₂ b ↔ g₁ a = g₂ b := fun a b => (hf a b).trans
    ⟨fun ⟨v, ha, hb⟩ => ha ▸ hb ▸ h.isAmalgam.comm v, h.isAmalgam.inter a b⟩
  have hcov := h.isAmalgam.cover
  obtain ⟨e, he₁, he₂⟩ : ∃ e : Fin u.toTriangulation.numVertices → Fin N,
      (∀ v, e (g₁ v) = f₁ v) ∧ ∀ v, e (g₂ v) = f₂ v := by
    have hE : ∀ v, ∃ i, (∀ a, g₁ a = v → f₁ a = i) ∧ ∀ b, g₂ b = v → f₂ b = i := fun v => by
      rcases hcov v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨f₁ a, fun a' ha => congrArg f₁ (hg₁.injective ha), fun b hb =>
          ((hfg a b).2 hb.symm).symm⟩
      · exact ⟨f₂ b, fun a ha => (hfg a b).2 ha, fun b' hb => congrArg f₂ (hg₂.injective hb)⟩
    choose e he using hE
    exact ⟨e, fun v => ((he _).1 v rfl).symm, fun v => ((he _).2 v rfl).symm⟩
  refine ⟨e, fun v w hvw => ?_, fun c hc => ?_, he₁, he₂⟩
  · rcases hcov v with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcov w with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [he₁, he₂] at hvw
    · rw [h₁ hvw]
    · exact (hfg a b).1 hvw
    · exact ((hfg b a).1 hvw.symm).symm
    · rw [h₂ hvw]
  · rcases h.isAmalgam.exists_mem c hc with ⟨c, hc₀, rfl⟩ | ⟨c, hc₀, rfl⟩
    · rintro v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      rw [he₁, he₁]
      exact hm₁ c hc₀ ha hb (hg₁.lt_iff_lt.1 hvw)
    · rintro v hv w hw hvw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
      rw [he₂, he₂]
      exact hm₂ c hc₀ ha hb (hg₂.lt_iff_lt.1 hvw)

/-- Common numbers of the parts give common numbers of glued bordisms. -/
theorem AreNumbered.exists_glued (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂)
    (h' : u'.IsGlued u₁' u₂' j₁ j₂ g₁' g₂') {N₁ N₂ : ℕ}
    {e₁ : Fin u₁.toTriangulation.numVertices → Fin N₁}
    {e₁' : Fin u₁'.toTriangulation.numVertices → Fin N₁}
    {e₂ : Fin u₂.toTriangulation.numVertices → Fin N₂}
    {e₂' : Fin u₂'.toTriangulation.numVertices → Fin N₂} (E₁ : u₁.AreNumbered u₁' e₁ e₁')
    (E₂ : u₂.AreNumbered u₂' e₂ e₂') :
    ∃ (N : ℕ) (f₁ : Fin N₁ → Fin N) (f₂ : Fin N₂ → Fin N)
      (e : Fin u.toTriangulation.numVertices → Fin N)
      (e' : Fin u'.toTriangulation.numVertices → Fin N), StrictMono f₁ ∧ StrictMono f₂ ∧
      u.AreNumbered u' e e' ∧ (∀ v, e (g₁ v) = f₁ (e₁ v)) ∧ (∀ v, e (g₂ v) = f₂ (e₂ v)) ∧
      (∀ v, e' (g₁' v) = f₁ (e₁' v)) ∧ (∀ v, e' (g₂' v) = f₂ (e₂' v)) ∧
      ∀ a b, f₁ a = f₂ b → ∃ v, e₁ (u₁.outVertex v) = a ∧ e₂ (u₂.inVertex v) = b := by
  obtain ⟨N, f₁, f₂, hf₁, hf₂, hc, -, hi, -⟩ := TriangulationB.exists_amalgamatedNumbering
    (fun v => e₁ (u₁.outVertex v)) (fun v => e₂ (u₂.inVertex v)) E₁.strictMono_outVertex.injective
    fun v w => E₁.strictMono_outVertex.lt_iff_lt.trans E₂.strictMono_inVertex.lt_iff_lt.symm
  obtain ⟨e, he, hem, heg₁, heg₂⟩ := h.exists_number (f₁ := f₁ ∘ e₁) (f₂ := f₂ ∘ e₂)
    (hf₁.injective.comp E₁.injective) (hf₂.injective.comp E₂.injective)
    (fun c hc => hf₁.comp_strictMonoOn (E₁.strictMonoOn c hc))
    (fun c hc => hf₂.comp_strictMonoOn (E₂.strictMonoOn c hc)) fun a b =>
      ⟨fun hab => (hi _ _ hab).imp fun v hv => ⟨E₁.injective hv.1, E₂.injective hv.2⟩,
        fun ⟨v, ha, hb⟩ => ha ▸ hb ▸ hc v⟩
  obtain ⟨e', he', hem', heg₁', heg₂'⟩ := h'.exists_number (f₁ := f₁ ∘ e₁') (f₂ := f₂ ∘ e₂')
    (hf₁.injective.comp E₁.injective') (hf₂.injective.comp E₂.injective')
    (fun c hc => hf₁.comp_strictMonoOn (E₁.strictMonoOn' c hc))
    (fun c hc => hf₂.comp_strictMonoOn (E₂.strictMonoOn' c hc)) fun a b =>
      ⟨fun hab => (hi _ _ hab).imp fun v hv => ⟨E₁.injective' ((E₁.outVertex v).symm.trans hv.1),
        E₂.injective' ((E₂.inVertex v).symm.trans hv.2)⟩, fun ⟨v, ha, hb⟩ => by
          rw [← ha, ← hb, comp_apply, comp_apply, ← E₁.outVertex, ← E₂.inVertex]
          exact hc v⟩
  refine ⟨N, f₁, f₂, e, e', hf₁, hf₂, ⟨he, he', hem, hem', fun v => ?_, fun v => ?_,
    fun v w hv => ?_, fun v w hv => ?_⟩, heg₁, heg₂, heg₁', heg₂', hi⟩
  · rw [h.inVertex, h'.inVertex, heg₁, heg₁', comp_apply, comp_apply, E₁.inVertex]
  · rw [h.outVertex, h'.outVertex, heg₂, heg₂', comp_apply, comp_apply, E₂.outVertex]
  · simp only [h.inVertex, heg₁, comp_apply]
    exact hf₁ (E₁.strictMono_inVertex hv)
  · simp only [h.outVertex, heg₂, comp_apply]
    exact hf₂ (E₂.strictMono_outVertex hv)

end DefectTQFT.SmoothedBordism

end
