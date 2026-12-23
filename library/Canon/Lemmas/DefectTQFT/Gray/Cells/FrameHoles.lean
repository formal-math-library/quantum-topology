import Canon.Lemmas.DefectTQFT.Gray.Cells.FrameTurn
import Canon.Lemmas.DefectTQFT.Gray.Cells.VComp
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Laws

/-!
# Cells in the holes of a frame

Two closed balls pictured standing still, each with a collar, go into the two holes of a picture
that stands still. So cells in the holes of a normal form along a frame, which beside their
columns does not change with the level, make a cell.

## Main results

* `DefectTQFT.isPicturedHom_fill_translates`.
* `DefectTQFT.DualPresentation.isCell_of_frameHoles`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3}

/-- Closed balls with collars in translated cubes, and a picture around them. -/
theorem isPicturedHom_fill_translates {S₁ S₂ N : DefectObj D}
    {Γ M₁ M₂ : (Fin 3 → ℝ) → Mark D.Label} {o₁ o₂ : Fin 3 → ℝ}
    {W₁ : DefectBordism (DefectObj.empty D) S₁} {W₂ : DefectBordism (DefectObj.empty D) S₂}
    {I₁ B₁ I₂ B₂ Y E : Set (Fin 3 → ℝ)} {κ₁ τ₁ : S₁.complex.Space → Fin 3 → ℝ}
    {κ₂ τ₂ : S₂.complex.Space → Fin 3 → ℝ} {δ : ℝ} {m : S₁.tensor S₂ ⟶ N}
    {σ : N.complex.Space → Fin 3 → ℝ} (hδ : 0 < δ)
    (u₁ : I₁ ∪ B₁ = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}) (i₁ : I₁ ∩ B₁ ⊆ range κ₁)
    (d₁ : ∀ q ∈ I₁, δ ≤ cubeDepth q)
    (p₁ : W₁.toPrebordism.IsPictured I₁ M₁ (fun _ => 0) κ₁)
    (c₁ : (Prebordism.cylinder S₁).IsPictured B₁ M₁ κ₁ τ₁)
    (u₂ : I₂ ∪ B₂ = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}) (i₂ : I₂ ∩ B₂ ⊆ range κ₂)
    (d₂ : ∀ q ∈ I₂, δ ≤ cubeDepth q)
    (p₂ : W₂.toPrebordism.IsPictured I₂ M₂ (fun _ => 0) κ₂)
    (c₂ : (Prebordism.cylinder S₂).IsPictured B₂ M₂ κ₂ τ₂)
    (hm : IsPicturedHom m Y Γ (tensorPlace (fun x => τ₁ x + o₁) fun x => τ₂ x + o₂) σ)
    (hvol : IsVolume E (markLabel Γ) (markVolume Γ fun _ => []))
    (hole₁ : ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) →
      v + o₁ ∈ E ∧ Γ (v + o₁) = M₁ v ∧ (v + o₁ ∈ Y → v ∈ cubeBoundary ∧ v ∈ range τ₁))
    (hole₂ : ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) →
      v + o₂ ∈ E ∧ Γ (v + o₂) = M₂ v ∧ (v + o₂ ∈ Y → v ∈ cubeBoundary ∧ v ∈ range τ₂))
    (sep : ∀ v w : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → (∀ i, w i ∈ Icc (0 : ℝ) 1) →
      v + o₁ ≠ w + o₂)
    (hY : Y ⊆ E)
    (cover : ∀ q ∈ E, q ∉ Y → (∀ i, (q - o₁) i ∈ Icc (0 : ℝ) 1) ∨
      ∀ i, (q - o₂) i ∈ Icc (0 : ℝ) 1) :
    IsPicturedHom ((λ_ (DefectObj.empty D)).inv ≫ (W₁.toHom ⊗ₘ W₂.toHom) ≫ m) E Γ (fun _ => 0)
      σ := by
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} with hC
  have shift : ∀ (o : Fin 3 → ℝ), ∃ H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), (∀ v, H v = v + o) ∧
      ∀ {S : Set (Fin 3 → ℝ)} {M : (Fin 3 → ℝ) → Mark D.Label},
        (∀ v ∈ S, Γ (v + o) = M v) → KeepsMarks H S M Γ := fun o => by
    obtain ⟨H, hH, hH', hg⟩ := exists_axisMap (g := fun i x => x + o i)
      (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
      (fun i x y h => by simpa using h) fun i y => ⟨y - o i, sub_add_cancel y _⟩
    have e : ∀ v, H v = v + o := fun v => funext fun i => hg v i
    exact ⟨H, e, fun h => keepsMarks_axisMap (g := fun i x => x + o i) hH hH' hg
      (fun i x y h => by simpa using h) fun v hv => by rw [e]; exact h v hv⟩
  obtain ⟨H₁, e₁, k₁⟩ := shift o₁
  obtain ⟨H₂, e₂, k₂⟩ := shift o₂
  have sub₁ : I₁ ⊆ C ∧ B₁ ⊆ C := ⟨u₁ ▸ subset_union_left, u₁ ▸ subset_union_right⟩
  have sub₂ : I₂ ⊆ C ∧ B₂ ⊆ C := ⟨u₂ ▸ subset_union_left, u₂ ▸ subset_union_right⟩
  have into₁ : H₁ '' C ⊆ E := by rintro _ ⟨v, hv, rfl⟩; rw [e₁]; exact (hole₁ v hv).1
  have into₂ : H₂ '' C ⊆ E := by rintro _ ⟨v, hv, rfl⟩; rw [e₂]; exact (hole₂ v hv).1
  have disj : Disjoint (H₁ '' C) (H₂ '' C) := disjoint_left.2 fun q hq hq' => by
    obtain ⟨v, hv, rfl⟩ := hq
    obtain ⟨w, hw, e⟩ := hq'
    rw [e₁, e₂] at e
    exact sep v w hv hw e.symm
  have sv : ∀ {S}, S ⊆ E → IsVolume S (markLabel Γ) (markVolume Γ fun _ => []) :=
    fun h => IsVolume.mono hvol h
  have q₁ := p₁.push (k₁ fun v hv => (hole₁ v (sub₁.1 hv)).2.1) rfl
    (sv ((image_mono sub₁.1).trans into₁))
  have q₂ := p₂.push (k₂ fun v hv => (hole₂ v (sub₂.1 hv)).2.1) rfl
    (sv ((image_mono sub₂.1).trans into₂))
  have r₁ := c₁.push (k₁ fun v hv => (hole₁ v (sub₁.2 hv)).2.1) rfl
    (sv ((image_mono sub₁.2).trans into₁))
  have r₂ := c₂.push (k₂ fun v hv => (hole₂ v (sub₂.2 hv)).2.1) rfl
    (sv ((image_mono sub₂.2).trans into₂))
  set ρ := tensorPlace (fun _ : (DefectObj.empty D).complex.Space => H₁ 0)
    fun _ : (DefectObj.empty D).complex.Space => H₂ 0
  set κ := tensorPlace (fun x => H₁ (κ₁ x)) fun x => H₂ (κ₂ x)
  set κ' := tensorPlace (fun x => τ₁ x + o₁) fun x => τ₂ x + o₂ with hκ'
  obtain ⟨V, hVm, hVp⟩ := hm
  have hA : (W₁.tensor W₂).toPrebordism.IsPictured (H₁ '' I₁ ∪ H₂ '' I₂) Γ ρ κ :=
    Prebordism.IsDrawn.tensor W₁.hasEnds W₂.hasEnds (sv ((image_mono sub₁.1).trans into₁))
      (sv ((image_mono sub₂.1).trans into₂)) q₁ q₂
      (disj.mono (image_mono sub₁.1) (image_mono sub₂.1)) tensorPlace_left tensorPlace_right
      tensorPlace_left tensorPlace_right
  have hB : (Prebordism.cylinder (S₁.tensor S₂)).IsPictured (H₁ '' B₁ ∪ H₂ '' B₂) Γ κ κ' := by
    refine Prebordism.IsPictured.of_isoRelEnds
      ((Prebordism.hasEnds_cylinder _).tensor (Prebordism.hasEnds_cylinder _)) ?_
      (Prebordism.isoRelEnds_tensor_cylinder _ _)
      (sv (union_subset ((image_mono sub₁.2).trans into₁) ((image_mono sub₂.2).trans into₂)))
    refine Prebordism.IsDrawn.tensor (Prebordism.hasEnds_cylinder _)
      (Prebordism.hasEnds_cylinder _) (sv ((image_mono sub₁.2).trans into₁))
      (sv ((image_mono sub₂.2).trans into₂)) r₁ r₂
      (disj.mono (image_mono sub₁.2) (image_mono sub₂.2)) tensorPlace_left tensorPlace_right
      (fun x z hz => ?_) fun x z hz => ?_
    · simp only [hκ', tensorPlace_left x z hz, e₁]
    · simp only [hκ', tensorPlace_right x z hz, e₂]
  have inl : ∀ {α : S₁.complex.Space → Fin 3 → ℝ} {β : S₂.complex.Space → Fin 3 → ℝ} x,
      α x ∈ range (tensorPlace α β) :=
    fun x => let ⟨z, hz⟩ := exists_left_point x; ⟨z, tensorPlace_left x z hz⟩
  have inr : ∀ {α : S₁.complex.Space → Fin 3 → ℝ} {β : S₂.complex.Space → Fin 3 → ℝ} x,
      β x ∈ range (tensorPlace α β) :=
    fun x => let ⟨z, hz⟩ := exists_right_point x; ⟨z, tensorPlace_right x z hz⟩
  have meet₁ : (H₁ '' I₁ ∪ H₂ '' I₂) ∩ (H₁ '' B₁ ∪ H₂ '' B₂) ⊆ range κ := by
    rintro q ⟨hp | hp, hp' | hp'⟩
    · obtain ⟨v, hv, rfl⟩ := hp
      obtain ⟨x, hx⟩ := i₁ ⟨hv, (H₁.injective.mem_set_image).1 hp'⟩
      exact hx ▸ inl x
    · exact absurd (image_mono sub₂.2 hp') (disjoint_left.1 disj (image_mono sub₁.1 hp))
    · exact absurd (image_mono sub₂.1 hp) (disjoint_left.1 disj (image_mono sub₁.2 hp'))
    · obtain ⟨v, hv, rfl⟩ := hp
      obtain ⟨x, hx⟩ := i₂ ⟨hv, (H₂.injective.mem_set_image).1 hp'⟩
      exact hx ▸ inr x
  have meet₂ : (H₁ '' B₁ ∪ H₂ '' B₂) ∩ Y ⊆ range κ' := by
    rintro q ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, hq⟩
    · rw [e₁] at hq ⊢
      obtain ⟨x, hx⟩ := ((hole₁ v (sub₁.2 hv)).2.2 hq).2
      rw [← hx]
      exact inl x
    · rw [e₂] at hq ⊢
      obtain ⟨x, hx⟩ := ((hole₂ v (sub₂.2 hv)).2.2 hq).2
      rw [← hx]
      exact inr x
  have apart : Disjoint (H₁ '' I₁ ∪ H₂ '' I₂) Y := disjoint_left.2 fun q hp hq => by
    have deep : ∀ v : Fin 3 → ℝ, δ ≤ cubeDepth v → v ∈ cubeBoundary → False := fun v hv hb => by
      have := (mem_cubeBoundary_iff.1 ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2
      linarith
    rcases hp with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact deep v (d₁ v hv) ((hole₁ v (sub₁.1 hv)).2.2 (e₁ v ▸ hq)).1
    · exact deep v (d₂ v hv) ((hole₂ v (sub₂.1 hv)).2.2 (e₂ v ▸ hq)).1
  have hfill : H₁ '' I₁ ∪ H₂ '' I₂ ∪ (H₁ '' B₁ ∪ H₂ '' B₂) ∪ Y = E := by
    rw [union_union_union_comm, ← image_union, u₁, ← image_union, u₂]
    refine subset_antisymm (union_subset (union_subset into₁ into₂) hY) fun q hq => ?_
    by_cases hqY : q ∈ Y
    · exact .inr hqY
    rcases cover q hq hqY with h | h
    · exact .inl (.inl ⟨q - o₁, h, by rw [e₁, sub_add_cancel]⟩)
    · exact .inl (.inr ⟨q - o₂, h, by rw [e₂, sub_add_cancel]⟩)
  have hsum : IsPicturedHom ((W₁.toHom ⊗ₘ W₂.toHom) ≫ m) E Γ ρ σ := by
    refine ⟨(W₁.tensor W₂).comp V, ?_, hfill ▸ Prebordism.IsDrawn.comp (W₁.tensor W₂).hasEnds
      V.hasEnds (sv (union_subset ((image_mono sub₁.1).trans into₁)
        ((image_mono sub₂.1).trans into₂)))
      (sv (union_subset ((image_mono sub₁.2).trans into₁) ((image_mono sub₂.2).trans into₂)))
      (sv hY) hA hB hVp meet₁ meet₂ apart⟩
    rw [← hVm]
    rfl
  obtain ⟨V', hV', hVp'⟩ := hsum.leftUnitor_inv
  exact ⟨V', hV', hVp'.congr_places (fun x => isEmpty_empty.elim x) fun _ => rfl⟩

variable {A : AdjacencyReading D} {P : DualPresentation A} {a b a₁ b₁ a₂ b₂ : A.data.D3}
  {f g : SurfaceWord A.data a b} {Z Z' : FoldedSequence f g}
  {f₁ g₁ : SurfaceWord A.data a₁ b₁} {f₂ g₂ : SurfaceWord A.data a₂ b₂}
  {X₁ X₁' : FoldedSequence f₁ g₁} {X₂ X₂' : FoldedSequence f₂ g₂}
  {s₁ : DefectObj.empty D ⟶ P.sphere X₁ X₁'} {s₂ : DefectObj.empty D ⟶ P.sphere X₂ X₂'}

/-- A cell with a collar, its bottom not turned. -/
theorem DualPresentation.IsCell.exists_collar (h : P.IsCell s₁) :
    ∃ (δ : ℝ) (φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (W : DefectBordism (DefectObj.empty D) (P.sphere X₁ X₁'))
      (I B : Set (Fin 3 → ℝ)) (κ : (P.sphere X₁ X₁').complex.Space → Fin 3 → ℝ),
      0 < δ ∧ IsDiagramMap φ X₁' X₁ ∧ W.toHom = s₁ ∧
      I ∪ B = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} ∧ I ∩ B ⊆ range κ ∧
      (∀ q ∈ I, δ ≤ cubeDepth q) ∧
      W.toPrebordism.IsPictured I (productMark FoldedLabel.glyph X₁) (fun _ => 0) κ ∧
      (Prebordism.cylinder (P.sphere X₁ X₁')).IsPictured B (productMark FoldedLabel.glyph X₁) κ
        fun x => turnFace true φ (turnFace false (Homeomorph.refl (ℝ × ℝ))
          ((P.sphereChart X₁ X₁').toHomeomorph x).1) := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := FoldedLabel.glyph) [X₁, X₁']
  obtain ⟨φ, φ', -, hφ', -, -, hφk, -, W, I, B, κ, hW, hu, hi, hd, hp, hc⟩ :=
    hτ.exists_collar (hm η le_rfl X₁ (by simp)) (hm η le_rfl X₁' (by simp))
      (hm η le_rfl X₁ (by simp)) (by linarith) (half_pos hη₀) (δ := η / 2) (by linarith)
      (fun W => W.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph)
      (isTame_sphereMark _ FoldedLabel.isLineOrTurn_glyph _ _)
      (isRegularPicture_sphereMark _ FoldedLabel.isLineOrTurn_glyph _ _).steady
  obtain rfl : φ = Homeomorph.refl _ := Homeomorph.ext fun p => by
    obtain ⟨x, hx⟩ := surjective_shellCoord (η / 2) p.1
    obtain ⟨y, hy⟩ := surjective_shellCoord (η / 2) p.2
    simpa [hx, hy] using hφk x y
  exact ⟨η / 2, φ', W, I, B, κ, half_pos hη₀, hφ', hW, hu, hi, hd, hp, hc⟩

/-- Cells in the two holes of a normal form along a frame, which beside their columns does not
change with the level, make a cell. -/
theorem DualPresentation.isCell_of_frameHoles (h₁ : P.IsCell s₁) (h₂ : P.IsCell s₂)
    {m : (P.sphere X₁ X₁').tensor (P.sphere X₂ X₂') ⟶ P.sphere Z Z'}
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {hi o₁ o₂ : Fin 3 → ℝ}
    {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (hm : IsFrameNormal m (fun x => ((P.sphereChart Z Z').toHomeomorph x).1)
      (sphereMark FoldedLabel.glyph Z Z') F 0 hi Γ {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube}
      (tensorPlace (fun x => ((P.sphereChart X₁ X₁').toHomeomorph x).1 + o₁)
        fun x => ((P.sphereChart X₂ X₂').toHomeomorph x).1 + o₂))
    (ho₁ : o₁ 2 = 0 ∧ ∀ i, 0 ≤ o₁ i ∧ o₁ i + 1 ≤ hi i)
    (ho₂ : o₂ 2 = 0 ∧ ∀ i, 0 ≤ o₂ i ∧ o₂ i + 1 ≤ hi i) (hi₂ : hi 2 = 1)
    (apart : ∃ i, i ≠ 2 ∧ (o₁ i + 1 < o₂ i ∨ o₂ i + 1 < o₁ i))
    (wall : ∀ q : Fin 3 → ℝ, q 1 = 0 ∨ q 1 = 1 → F q 0 = F ![q 0, q 1, 0] 0)
    (beside : ∀ r : Fin 3 → ℝ, r 0 ∉ Ioo 0 (hi 0) →
      Γ r = Γ ![r 0, 0, 0] ∧ (Γ r).stratum.1 = 3)
    (below : ∀ r : Fin 3 → ℝ, r 2 ≤ 0 → Γ r = Γ ![r 0, r 1, 0])
    (above : ∀ r : Fin 3 → ℝ, 1 ≤ r 2 → Γ r = Γ ![r 0, r 1, 1])
    (off : ∀ r : Fin 3 → ℝ, ¬((r - o₁) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₁) 1 ∈ Ioo (0 : ℝ) 1) →
      ¬((r - o₂) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₂) 1 ∈ Ioo (0 : ℝ) 1) → Γ r = Γ ![r 0, r 1, 0])
    (lower₁ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₁ 0, y + o₁ 1, 0] = X₁.drawing FoldedLabel.glyph x y)
    (upper₁ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₁ 0, y + o₁ 1, 1] = X₁'.drawing FoldedLabel.glyph x y)
    (lower₂ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₂ 0, y + o₂ 1, 0] = X₂.drawing FoldedLabel.glyph x y)
    (upper₂ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₂ 0, y + o₂ 1, 1] = X₂'.drawing FoldedLabel.glyph x y) :
    P.IsCell ((λ_ (DefectObj.empty D)).inv ≫ (s₁ ⊗ₘ s₂) ≫ m) := by
  have hreg : ∀ {c d : A.data.D3} {p q : SurfaceWord A.data c d} (W : FoldedSequence p q),
      IsRegularPicture (productMark FoldedLabel.glyph W) univ := fun W =>
    W.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph
  obtain ⟨δ₁, φ₁, W₁, I₁, B₁, κ₁, hδ₁, hφ₁, rfl, u₁, i₁, d₁, p₁, c₁⟩ := h₁.exists_collar
  obtain ⟨δ₂, φ₂, W₂, I₂, B₂, κ₂, hδ₂, hφ₂, rfl, u₂, i₂, d₂, p₂, c₂⟩ := h₂.exists_collar
  obtain ⟨δ₀, hn⟩ := hm.normal
  obtain ⟨E, K, τ, hτ, kE, imE, placeE, vol₀, kK, imK, placeK⟩ :=
    exists_frameTurn hm.frame (hreg Z) (hreg Z') hm.boundary hn.isRegular ho₁ ho₂ hi₂ apart wall
      beside below above off (fun x y hx hy => ⟨lower₁ x y hx hy, upper₁ x y hx hy⟩)
      (fun x y hx hy => ⟨lower₂ x y hx hy, upper₂ x y hx hy⟩) hφ₁ hφ₂
      (fun W => (hreg W).isTame) fun W => (hreg W).isTame
  obtain ⟨V, hVm, hVp⟩ := hn.pictured
  set box := Icc (F 0) (F 1) with hbox
  set R : Set (Fin 3 → ℝ) := {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube} with hR
  -- the turned places
  have turned : ∀ {c d : A.data.D3} {p q : SurfaceWord A.data c d} {X X' : FoldedSequence p q}
      {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, IsDiagramMap φ X' X → ∀ {v : Fin 3 → ℝ}, v ∈ cubeBoundary →
      v ∈ range fun x => turnFace true φ (turnFace false (Homeomorph.refl (ℝ × ℝ))
        ((P.sphereChart X X').toHomeomorph x).1) := by
    intro c d p q X X' φ hφ v hv
    by_cases h1 : v 2 = 1
    · have hsq : v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 ∈ Icc (0 : ℝ) 1 := ⟨hv.1 0, hv.1 1⟩
      have hs : (φ.symm (v 0, v 1)).1 ∈ Icc (0 : ℝ) 1 ∧ (φ.symm (v 0, v 1)).2 ∈ Icc (0 : ℝ) 1 :=
        (mem_square_of_fixed hφ.outside).1 (by simpa using hsq)
      obtain ⟨x, hx⟩ := (P.sphereChart X X').toHomeomorph.surjective
        ⟨![(φ.symm (v 0, v 1)).1, (φ.symm (v 0, v 1)).2, 1], fun i => by
          fin_cases i
          exacts [hs.1, hs.2, ⟨zero_le_one, le_rfl⟩], 2, .inr rfl⟩
      refine ⟨x, ?_⟩
      simp only [hx]
      funext i
      fin_cases i <;> simp [turnFace, h1]
    · obtain ⟨x, hx⟩ := (P.sphereChart X X').toHomeomorph.surjective ⟨v, hv⟩
      refine ⟨x, ?_⟩
      simp only [hx]
      funext i
      by_cases h0 : v 2 = 0 <;> fin_cases i <;> simp [turnFace, h0, h1]
  -- the two holes
  have hole : ∀ {c d : A.data.D3} {p q : SurfaceWord A.data c d} {X X' : FoldedSequence p q}
      {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {o : Fin 3 → ℝ}, IsDiagramMap φ X' X →
      (o 2 = 0 ∧ ∀ i, 0 ≤ o i ∧ o i + 1 ≤ hi i) →
      (∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
        Γ ![x + o 0, y + o 1, 0] = X.drawing FoldedLabel.glyph x y) →
      (∀ r ∈ R, r - o ∈ offCube) → ∀ v : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) →
      v + o ∈ box ∧ Γ ![(v + o) 0, (v + o) 1, 0] = productMark FoldedLabel.glyph X v ∧
        (v + o ∈ box ∩ R → v ∈ cubeBoundary ∧ v ∈ range fun x =>
          turnFace true φ (turnFace false (Homeomorph.refl (ℝ × ℝ))
            ((P.sphereChart X X').toHomeomorph x).1)) := by
    intro c d p q X X' φ o hφ ho lower hoR v hv
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, lower _ _ (hv 0) (hv 1), fun hvR => ?_⟩
    · exact (hm.frame.zero_lt i).le.trans (add_nonneg (hv i).1 (ho.2 i).1)
    · have := hm.frame.lt_one i
      exact (add_le_add (hv i).2 le_rfl).trans (by linarith [(ho.2 i).2])
    · have hoff := hoR _ hvR.2
      rw [add_sub_cancel_right] at hoff
      obtain ⟨i, hi'⟩ := hoff
      have hb : v ∈ cubeBoundary := ⟨hv, i, hi'.imp (fun h => le_antisymm h (hv i).1)
        fun h => le_antisymm (hv i).2 h⟩
      exact ⟨hb, turned hφ hb⟩
  have sep : ∀ v w : Fin 3 → ℝ, (∀ i, v i ∈ Icc (0 : ℝ) 1) → (∀ i, w i ∈ Icc (0 : ℝ) 1) →
      v + o₁ ≠ w + o₂ := fun v w hv hw e => by
    obtain ⟨i, -, h⟩ := apart
    have := congrFun e i
    simp only [Pi.add_apply] at this
    rcases h with h | h <;> linarith [(hv i).1, (hv i).2, (hw i).1, (hw i).2]
  have fill := isPicturedHom_fill_translates (Γ := fun r => Γ ![r 0, r 1, 0])
    (o₁ := o₁) (o₂ := o₂) (lt_min hδ₁ hδ₂) u₁ i₁ (fun q hq => (min_le_left _ _).trans (d₁ q hq))
    p₁ c₁ u₂ i₂ (fun q hq => (min_le_right _ _).trans (d₂ q hq)) p₂ c₂
    (m := m) (σ := fun x => E ((P.sphereChart Z Z').toHomeomorph x).1)
    ⟨V, hVm, (hVp.push kE imE (IsVolume.mono vol₀ inter_subset_left)).congr_places
      (fun z => ?_) fun _ => rfl⟩
    vol₀ (hole hφ₁ ho₁ lower₁ fun _ h => h.1) (hole hφ₂ ho₂ lower₂ fun _ h => h.2) sep
    inter_subset_left fun q hq hqY => ?_
  · obtain ⟨U, hU, hUp⟩ := fill
    exact ⟨τ, IsDiagramMap.refl fun _ _ => rfl, hτ, U, hU,
      (hUp.push kK imK (IsVolume.mono (hreg Z).isTame.isVolume (subset_univ _))).congr_places
        (fun x => isEmpty_empty.elim x)
        fun x => placeK _ ((P.sphereChart Z Z').toHomeomorph x).2⟩
  · rcases exists_tensor_point _ _ z with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp only [tensorPlace_left x z hx]
      exact (placeE _ ((P.sphereChart X₁ X₁').toHomeomorph x).2).1
    · simp only [tensorPlace_right x z hx]
      exact (placeE _ ((P.sphereChart X₂ X₂').toHomeomorph x).2).2
  · have hq' : q ∉ R := fun h => hqY ⟨hq, h⟩
    simp only [hR, mem_ofPred_eq, not_and_or] at hq'
    exact hq'.imp (fun h i => Ioo_subset_Icc_self (notMem_offCube.1 h i))
      fun h i => Ioo_subset_Icc_self (notMem_offCube.1 h i)

end DefectTQFT

end
