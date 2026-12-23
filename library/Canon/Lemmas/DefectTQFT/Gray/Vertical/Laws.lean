/-
The unit and associativity laws of vertical composition.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Structure
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Identity
import Canon.Lemmas.DefectTQFT.Gray.Vertical.Normal
import Canon.Lemmas.DefectTQFT.Gray.Presented

/-!
# Vertical composition is unital and associative

Both sides of each law, filled with suitable intervals of heights, are in normal form in the same
picture with the same places of the spheres, hence equal.

## Main results

* `DefectTQFT.Presentation.id_vcomp`, `DefectTQFT.Presentation.vcomp_id`,
  `DefectTQFT.Presentation.vcomp_assoc`.
-/

open Set CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {M M' N S S' : DefectObj D}

/-- A map of space acts on the places of a disjoint union summand by summand. -/
theorem comp_tensorPlace (H : (Fin 3 → ℝ) → Fin 3 → ℝ) (ρ : M.complex.Space → Fin 3 → ℝ)
    (ρ' : M'.complex.Space → Fin 3 → ℝ) :
    (fun z => H (tensorPlace ρ ρ' z)) = tensorPlace (fun x => H (ρ x)) fun x => H (ρ' x) := by
  funext z
  rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx, tensorPlace_left x z hx]
  · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]

variable {η δ k a₁ b₁ a₂ b₂ : ℝ}

/-- A squeezed image of an open squeezed box is one. -/
theorem image_openBox (hη : η ≤ 1 / 2) {k' : ℝ} (hk' : 0 < k') (a b : ℝ) :
    squeezeBox η k a₁ b₁ '' openBox η k' a b =
      openBox η (k * k') (a₁ + (b₁ - a₁) * a) (a₁ + (b₁ - a₁) * b) := by
  simp only [openBox, image_image, squeezeBox_squeezeBox hη hk']

/-- An open squeezed box lies in the open cube. -/
theorem openBox_subset (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : k ∈ Ioc (0 : ℝ) 1) (ha : 0 ≤ a₁)
    (hab : a₁ < b₁) (hb : b₁ ≤ 1) :
    openBox η k a₁ b₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} := by
  rintro _ ⟨u, hu, rfl⟩ i
  have hm := strictMono_marginSqueeze (η := η) hk.1
  have e : 0 ≤ η * (1 - k) := mul_nonneg hη₀ (by linarith [hk.2])
  have side : ∀ v ∈ Ioo (0 : ℝ) 1, marginSqueeze η k v ∈ Ioo (0 : ℝ) 1 := fun v hv => by
    have h₀ := hm hv.1
    have h₁ := hm hv.2
    rw [marginSqueeze_zero hη₀ hη] at h₀
    rw [marginSqueeze_one hη₀ hη] at h₁
    constructor <;> linarith
  fin_cases i
  · exact side _ (hu 0)
  · exact side _ (hu 1)
  · show squeezeBox η k a₁ b₁ u 2 ∈ Ioo (0 : ℝ) 1
    rw [squeezeBox_apply_two]
    constructor <;> nlinarith [(hu 2).1, (hu 2).2]

variable {g : S ⊗ S' ⟶ N} {f₁ : M ⟶ S} {f₂ : M' ⟶ S'} {δ₁ δ₂ : ℝ}
  {ν₁ ν₂ μ μ₁ μ₂ μ' : (Fin 3 → ℝ) → Mark D.Label} {Z₁ Z₂ : Set (Fin 3 → ℝ)}
  {σ : N.complex.Space → Fin 3 → ℝ} {ρ₁ : M.complex.Space → Fin 3 → ℝ}
  {ρ₂ : M'.complex.Space → Fin 3 → ℝ}

/-- Pierced normal forms in two squeezed holes one above the other. -/
theorem IsNormal.fill_squeeze
    {ψ₁ : S.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : S'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂) (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hk : k ∈ Ioc (0 : ℝ) 1)
    (hδη : 2 * δ ≤ η * (1 - k)) (hδ₀ : 0 ≤ δ) (hδa : 2 * δ ≤ a₁) (hab₁ : a₁ < b₁)
    (h₁₂ : b₁ < a₂) (hab₂ : a₂ < b₂) (hδb : 2 * δ ≤ 1 - b₂)
    (hg : IsNormal g δ σ (piercedCube (openBox η k a₁ b₁ ∪ openBox η k a₂ b₂)) μ
      (tensorPlace (fun x => squeezeBox η k a₁ b₁ (ψ₁.toHomeomorph x).1)
        fun x => squeezeBox η k a₂ b₂ (ψ₂.toHomeomorph x).1))
    (h₁ : IsNormal f₁ δ₁ (fun x => (ψ₁.toHomeomorph x).1) (piercedCube Z₁) μ₁ ρ₁)
    (hb₁ : EqOn μ₁ ν₁ cubeBoundary) (hZ₁ : Z₁ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1})
    (h₂ : IsNormal f₂ δ₂ (fun x => (ψ₂.toHomeomorph x).1) (piercedCube Z₂) μ₂ ρ₂)
    (hb₂ : EqOn μ₂ ν₂ cubeBoundary) (hZ₂ : Z₂ ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1})
    (e : EqOn μ' μ (piercedCube (openBox η k a₁ b₁ ∪ openBox η k a₂ b₂)))
    (e₁ : ∀ q ∈ piercedCube Z₁, μ' (squeezeBox η k a₁ b₁ q) = μ₁ q)
    (e₂ : ∀ q ∈ piercedCube Z₂, μ' (squeezeBox η k a₂ b₂ q) = μ₂ q) :
    IsNormal ((f₁ ⊗ₘ f₂) ≫ g) δ σ
      (piercedCube (squeezeBox η k a₁ b₁ '' Z₁ ∪ squeezeBox η k a₂ b₂ '' Z₂)) μ'
      (tensorPlace (fun x => squeezeBox η k a₁ b₁ (ρ₁ x))
        fun x => squeezeBox η k a₂ b₂ (ρ₂ x)) := by
  obtain ⟨H₁, a₁', e₁'⟩ := exists_squeezeBox hη hk.1 hab₁
  obtain ⟨H₂, a₂', e₂'⟩ := exists_squeezeBox hη hk.1 hab₂
  have deep₁ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      (∀ i, squeezeBox η k a₁ b₁ q i ∈ Icc (0 : ℝ) 1) ∧
        2 * δ ≤ cubeDepth (squeezeBox η k a₁ b₁ q) := fun q hq =>
    squeezeBox_deep hη₀ hη hk.1 hk.2 (by linarith) hab₁.le (by linarith) hq hδη hδa (by linarith)
  have deep₂ : ∀ q : Fin 3 → ℝ, (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      (∀ i, squeezeBox η k a₂ b₂ q i ∈ Icc (0 : ℝ) 1) ∧
        2 * δ ≤ cubeDepth (squeezeBox η k a₂ b₂ q) := fun q hq =>
    squeezeBox_deep hη₀ hη hk.1 hk.2 (by linarith) hab₂.le (by linarith) hq hδη (by linarith) hδb
  have apart : ∀ p q : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      squeezeBox η k a₁ b₁ p ≠ squeezeBox η k a₂ b₂ q := fun p q hp hq he => by
    have h := congrFun he 2
    rw [squeezeBox_apply_two, squeezeBox_apply_two] at h
    nlinarith [(hp 2).2, (hq 2).1]
  have i₁ : Function.Injective (squeezeBox η k a₁ b₁) := funext e₁' ▸ H₁.injective
  have i₂ : Function.Injective (squeezeBox η k a₂ b₂) := funext e₂' ▸ H₂.injective
  simp only [← e₁', ← e₂'] at hg e₁ e₂
  have key := hg.fill hν₁ hs₁ hν₂ hs₂ h₁ hb₁ h₂ hb₂ (.of_axisBox a₁') (.of_axisBox a₂')
    (fun q hq => ⟨e₁' q ▸ (deep₁ q hq).1, e₁' q ▸ (deep₁ q hq).2, fun h =>
      mem_cubeBoundary_of_squeezeBox subset_union_left hq (e₁' q ▸ h)⟩)
    (fun q hq => ⟨e₂' q ▸ (deep₂ q hq).1, e₂' q ▸ (deep₂ q hq).2, fun h =>
      mem_cubeBoundary_of_squeezeBox subset_union_right hq (e₂' q ▸ h)⟩)
    (fun p q hp hq => by rw [e₁', e₂']; exact apart p q hp hq) e e₁ e₂
  rw [show ⇑H₁ = squeezeBox η k a₁ b₁ from funext e₁',
    show ⇑H₂ = squeezeBox η k a₂ b₂ from funext e₂'] at key
  rwa [show piercedCube (openBox η k a₁ b₁ ∪ openBox η k a₂ b₂) ∪
      squeezeBox η k a₁ b₁ '' piercedCube Z₁ ∪ squeezeBox η k a₂ b₂ '' piercedCube Z₂ =
      piercedCube (squeezeBox η k a₁ b₁ '' Z₁ ∪ squeezeBox η k a₂ b₂ '' Z₂) from
    piercedCube_fill i₁ i₂ (fun q hq => (deep₁ q hq).1) (fun q hq => (deep₂ q hq).1) apart hZ₁
      hZ₂] at key

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f h : SurfaceWord A.data a b}

/-- The product picture at a squeezed point is the one at the point. -/
theorem productMark_squeezeBox {X : StepSequence G f h} (hX : X.HasMargin glyph η)
    (hη : η ≤ 1 / 2) (hk : 0 < k) (q : Fin 3 → ℝ) :
    productMark glyph X (squeezeBox η k a₁ b₁ q) = productMark glyph X q :=
  productMark_congr hX (by rw [squeezeBox_apply_zero, marginClamp_marginSqueeze hη hk])
    (by rw [squeezeBox_apply_one, marginClamp_marginSqueeze hη hk])

/-- A common margin of finitely many sequences. -/
theorem exists_hasMargin (L : List (StepSequence G f h)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ η' ≤ η, ∀ X ∈ L, X.HasMargin glyph η' := by
  induction L with
  | nil => exact ⟨1 / 4, by norm_num, le_rfl, by simp⟩
  | cons X L ih =>
    obtain ⟨η, h0, h1, hL⟩ := ih
    obtain ⟨ξ, hξ, -, hX⟩ := X.exists_margin glyph
    refine ⟨min η ξ, lt_min h0 hξ, (min_le_left _ _).trans h1, fun η' hle Y hY => ?_⟩
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hX η' (hle.trans (min_le_right _ _))
    · exact hL η' (hle.trans (min_le_left _ _)) Y hY

variable (P : Presentation glyph)
  (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- The identity ball below changes nothing. -/
theorem Presentation.id_vcomp (X Y : StepSequence G f h) :
    ((P.idBall X).toHom ▷ P.sphere X Y) ≫ (P.vcomp X X Y).toHom = (λ_ _).hom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  have hη2 : η ≤ 1 / 2 := by linarith
  have tame := fun U V : StepSequence G f h => isTame_sphereMark glyph hglyph U V
  have steady := fun U V : StepSequence G f h =>
    (isRegularPicture_sphereMark glyph hglyph U V).steady
  set δ := min (η / 8) (1 / 80)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ η / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 80 := min_le_right _ _
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have hB := isNormal_of_idBall hglyph (P.idBall_isBall X) hX hη hδ₀ (by linarith) p
  have hI := isNormal_id_squeezeBox hglyph (P.sphereChart X Y) hX hY hη (k := 1 / 2)
    (a₁ := 1 / 4) (b₁ := 3 / 4) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  have hV := isNormal_of_vcompBall hglyph (P.vcomp_isBall X X Y) hX hX hY hη hδ₀
    (a₁ := 1 / 10) (s₁ := 3 / 20) (b₁ := 1 / 5) (a₂ := 3 / 10) (s₂ := 3 / 5) (b₂ := 9 / 10)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hR := isNormal_id_squeezeBox hglyph (P.sphereChart X Y) hX hY hη (k := 1 / 4)
    (a₁ := 9 / 20) (b₁ := 3 / 4) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  set μ' := heightSwitch (3 / 5) (productMark glyph X) (productMark glyph Y) with hμ'
  have hL := IsNormal.fill_squeeze (μ' := μ') (tame X X) (steady X X) (tame X Y) (steady X Y)
    hη₀.le hη2 ⟨by norm_num, by norm_num⟩ (by linarith) hδ₀.le (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hV hB
    (by
      have := eqOn_heightSwitch hX hX hη₀.le hη2 (le_refl (0 : ℝ)) one_pos
      rwa [heightSwitch_self] at this)
    (empty_subset _) hI
    (eqOn_heightSwitch hX hY hη₀.le hη2 (by norm_num) (by norm_num))
    (openBox_subset hη₀.le hη2 ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      (by norm_num))
    (fun q _ => ?_) (fun q hq => ?_) fun q _ => ?_
  · rw [image_empty, empty_union, image_openBox hη2 (by norm_num)] at hL
    simp only [squeezeBox_squeezeBox hη2 (show (0 : ℝ) < 1 / 2 by norm_num)] at hL
    norm_num at hL hR
    have hR' := hR.leftUnitor fun x => squeezeBox η (1 / 2) (1 / 10) (1 / 5) (p x)
    rw [Category.comp_id] at hR'
    rw [← tensorHom_id]
    norm_num at hR'
    exact hL.pictured.unique hR'.pictured
  · simp only [hμ', heightSwitch]
    split_ifs <;> first | rfl | (exfalso; linarith)
  · rw [hμ', heightSwitch_of_le
      (show squeezeBox η (1 / 2) (1 / 10) (1 / 5) q 2 ≤ 3 / 5 by
        rw [squeezeBox_apply_two]; linarith [(hq.1 2).2]),
      productMark_squeezeBox hX hη2 (by norm_num)]
  · simp only [hμ', heightSwitch, squeezeBox_apply_two,
      productMark_squeezeBox hX hη2 (show (0 : ℝ) < 1 / 2 by norm_num),
      productMark_squeezeBox hY hη2 (show (0 : ℝ) < 1 / 2 by norm_num)]
    split_ifs <;> first | rfl | (exfalso; linarith)

include hglyph in
/-- The identity ball on top changes nothing. -/
theorem Presentation.vcomp_id (X Y : StepSequence G f h) :
    (P.sphere X Y ◁ (P.idBall Y).toHom) ≫ (P.vcomp X Y Y).toHom = (ρ_ _).hom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  have hη2 : η ≤ 1 / 2 := by linarith
  have tame := fun U V : StepSequence G f h => isTame_sphereMark glyph hglyph U V
  have steady := fun U V : StepSequence G f h =>
    (isRegularPicture_sphereMark glyph hglyph U V).steady
  set δ := min (η / 8) (1 / 80)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ η / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 80 := min_le_right _ _
  let p : (DefectObj.empty D).complex.Space → Fin 3 → ℝ := fun _ => 0
  have hB := isNormal_of_idBall hglyph (P.idBall_isBall Y) hY hη hδ₀ (by linarith) p
  have hI := isNormal_id_squeezeBox hglyph (P.sphereChart X Y) hX hY hη (k := 1 / 2)
    (a₁ := 1 / 4) (b₁ := 3 / 4) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  have hV := isNormal_of_vcompBall hglyph (P.vcomp_isBall X Y Y) hX hY hY hη hδ₀
    (a₁ := 1 / 10) (s₁ := 2 / 5) (b₁ := 7 / 10) (a₂ := 4 / 5) (s₂ := 17 / 20) (b₂ := 9 / 10)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hR := isNormal_id_squeezeBox hglyph (P.sphereChart X Y) hX hY hη (k := 1 / 4)
    (a₁ := 1 / 4) (b₁ := 11 / 20) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  set μ' := heightSwitch (2 / 5) (productMark glyph X) (productMark glyph Y) with hμ'
  have hL := IsNormal.fill_squeeze (μ' := μ') (tame X Y) (steady X Y) (tame Y Y) (steady Y Y)
    hη₀.le hη2 ⟨by norm_num, by norm_num⟩ (by linarith) hδ₀.le (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hV hI
    (eqOn_heightSwitch hX hY hη₀.le hη2 (by norm_num) (by norm_num))
    (openBox_subset hη₀.le hη2 ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      (by norm_num))
    hB
    (by
      have := eqOn_heightSwitch hY hY hη₀.le hη2 (le_refl (0 : ℝ)) one_pos
      rwa [heightSwitch_self] at this)
    (empty_subset _) (fun q _ => ?_) (fun q _ => ?_) fun q hq => ?_
  · rw [image_empty, union_empty, image_openBox hη2 (by norm_num)] at hL
    simp only [squeezeBox_squeezeBox hη2 (show (0 : ℝ) < 1 / 2 by norm_num)] at hL
    norm_num at hL hR
    have hR' := hR.rightUnitor fun x => squeezeBox η (1 / 2) (4 / 5) (9 / 10) (p x)
    rw [Category.comp_id] at hR'
    rw [← id_tensorHom]
    norm_num at hR'
    exact hL.pictured.unique hR'.pictured
  · simp only [hμ', heightSwitch]
    split_ifs <;> rfl
  · simp only [hμ', heightSwitch, squeezeBox_apply_two,
      productMark_squeezeBox hX hη2 (show (0 : ℝ) < 1 / 2 by norm_num),
      productMark_squeezeBox hY hη2 (show (0 : ℝ) < 1 / 2 by norm_num)]
    split_ifs <;> first | rfl | (exfalso; linarith)
  · rw [hμ', heightSwitch_of_lt
      (show (2 : ℝ) / 5 < squeezeBox η (1 / 2) (4 / 5) (9 / 10) q 2 by
        rw [squeezeBox_apply_two]; linarith [(hq.1 2).1]),
      productMark_squeezeBox hY hη2 (by norm_num)]

include hglyph in
/-- Stacking balls is associative. -/
theorem Presentation.vcomp_assoc (X Y W V : StepSequence G f h) :
    ((P.vcomp X Y W).toHom ▷ P.sphere W V) ≫ (P.vcomp X W V).toHom =
      (α_ _ _ _).hom ≫ (P.sphere X Y ◁ (P.vcomp Y W V).toHom) ≫ (P.vcomp X Y V).toHom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y, W, V]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  have hW := hm η le_rfl W (by simp)
  have hV := hm η le_rfl V (by simp)
  have hη2 : η ≤ 1 / 2 := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have tame := fun U V : StepSequence G f h => isTame_sphereMark glyph hglyph U V
  have steady := fun U V : StepSequence G f h =>
    (isRegularPicture_sphereMark glyph hglyph U V).steady
  set δ := min (η / 8) (1 / 80)
  have hδ₀ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ₁ : δ ≤ η / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 80 := min_le_right _ _
  -- left hand side
  have hO := isNormal_of_vcompBall hglyph (P.vcomp_isBall X W V) hX hW hV hη hδ₀
    (a₁ := 1 / 10) (s₁ := 1 / 4) (b₁ := 3 / 5) (a₂ := 13 / 20) (s₂ := 3 / 4) (b₂ := 17 / 20)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hi := isNormal_of_vcompBall hglyph (P.vcomp_isBall X Y W) hX hY hW hη hδ₀
    (a₁ := 1 / 5) (s₁ := 3 / 10) (b₁ := 2 / 5) (a₂ := 7 / 10) (s₂ := 4 / 5) (b₂ := 9 / 10)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hI := isNormal_id_squeezeBox hglyph (P.sphereChart W V) hW hV hη (k := 1 / 2)
    (a₁ := 1 / 4) (b₁ := 3 / 4) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  -- right hand side
  have hO' := isNormal_of_vcompBall hglyph (P.vcomp_isBall X Y V) hX hY hV hη hδ₀
    (a₁ := 3 / 20) (s₁ := 1 / 4) (b₁ := 7 / 20) (a₂ := 2 / 5) (s₂ := 3 / 4) (b₂ := 9 / 10)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hi' := isNormal_of_vcompBall hglyph (P.vcomp_isBall Y W V) hY hW hV hη hδ₀
    (a₁ := 1 / 10) (s₁ := 1 / 5) (b₁ := 3 / 10) (a₂ := 3 / 5) (s₂ := 7 / 10) (b₂ := 4 / 5)
    (by linarith) (by linarith) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by linarith)
  have hI' := isNormal_id_squeezeBox hglyph (P.sphereChart X Y) hX hY hη (k := 1 / 2)
    (a₁ := 1 / 4) (b₁ := 3 / 4) (δ := δ) ⟨by norm_num, by norm_num⟩ (by norm_num) hδ₀
    (by linarith) (by linarith) (by linarith)
  have hbox : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ 1 →
      openBox η (1 / 2) u v ⊆ {q | ∀ i, q i ∈ Ioo (0 : ℝ) 1} :=
    fun hu huv hv => openBox_subset hη₀.le hη2 ⟨hhalf, by norm_num⟩ hu huv hv
  set μ' := heightSwitch (1 / 4) (productMark glyph X) (heightSwitch (1 / 2) (productMark glyph Y)
    (heightSwitch (3 / 4) (productMark glyph W) (productMark glyph V))) with hμ'
  have sq : ∀ {U : StepSequence G f h}, U.HasMargin glyph η → ∀ (u v : ℝ) (q : Fin 3 → ℝ),
      productMark glyph U (squeezeBox η (1 / 2) u v q) = productMark glyph U q :=
    fun hU u v q => productMark_squeezeBox hU hη2 hhalf q
  have hmovie := fun {U₁ U₂ U₃ : StepSequence G f h} {s₁ s₂ : ℝ} (h₁ : U₁.HasMargin glyph η)
    (h₂ : U₂.HasMargin glyph η) (h₃ : U₃.HasMargin glyph η) (hs : 2 * δ ≤ s₁) (hss : s₁ ≤ s₂)
    (hs' : s₂ < 1 - 2 * δ) => (isSphereDiagram_vcompMovie hglyph h₁ h₂ h₃ hη₀.le hη2 hδ₀.le
      (by linarith : 2 * δ ≤ η) hs hss hs').2
  have hL := IsNormal.fill_squeeze (μ' := μ') (tame X W) (steady X W) (tame W V) (steady W V)
    hη₀.le hη2 ⟨hhalf, by norm_num⟩ (by linarith) hδ₀.le (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) hO hi
    (hmovie hX hY hW (by linarith) (by norm_num) (by linarith))
    (union_subset (hbox (by norm_num) (by norm_num) (by norm_num))
      (hbox (by norm_num) (by norm_num) (by norm_num))) hI
    (eqOn_heightSwitch hW hV hη₀.le hη2 (by norm_num) (by norm_num))
    (hbox (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  · have hR := IsNormal.fill_squeeze (μ' := μ') (tame X Y) (steady X Y) (tame Y V) (steady Y V)
      hη₀.le hη2 ⟨hhalf, by norm_num⟩ (by linarith) hδ₀.le (by linarith) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) hO' hI'
      (eqOn_heightSwitch hX hY hη₀.le hη2 (by norm_num) (by norm_num))
      (hbox (by norm_num) (by norm_num) (by norm_num)) hi'
      (hmovie hY hW hV (by linarith) (by norm_num) (by linarith))
      (union_subset (hbox (by norm_num) (by norm_num) (by norm_num))
        (hbox (by norm_num) (by norm_num) (by norm_num)))
      (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
    · simp only [comp_tensorPlace, squeezeBox_squeezeBox hη2 hhalf, image_union,
        image_openBox hη2 hhalf] at hL hR
      have hR' := hR.associator
      rw [← union_assoc] at hR'
      norm_num at hL hR'
      rw [← tensorHom_id, ← id_tensorHom]
      exact hL.pictured.unique hR'.pictured
    · simp only [hμ', heightSwitch]
      split_ifs <;> first
        | rfl
        | (exfalso; linarith)
        | exact productMark_eq_of_margin hη₀.le hη2 hW hY (margin_of_notMem_openBox hη₀.le
            ⟨by linarith, by linarith⟩ fun h => hq.2 (.inr h))
    · have h2 := hq.1 2
      simp only [hμ', heightSwitch, squeezeBox_apply_two, sq hX, sq hY, sq hW, sq hV]
      split_ifs <;> first | rfl | (exfalso; linarith [h2.1, h2.2])
    · have h2 := hq.1 2
      simp only [hμ', heightSwitch, squeezeBox_apply_two, sq hX, sq hY, sq hW, sq hV]
      split_ifs <;> first | rfl | (exfalso; linarith [h2.1, h2.2])
  · simp only [hμ', heightSwitch]
    split_ifs <;> first
      | rfl
      | (exfalso; linarith)
      | exact productMark_eq_of_margin hη₀.le hη2 hY hW (margin_of_notMem_openBox hη₀.le
          ⟨by linarith, by linarith⟩ fun h => hq.2 (.inl h))
  · have h2 := hq.1 2
    simp only [hμ', heightSwitch, squeezeBox_apply_two, sq hX, sq hY, sq hW, sq hV]
    split_ifs <;> first | rfl | (exfalso; linarith [h2.1, h2.2])
  · have h2 := hq.1 2
    simp only [hμ', heightSwitch, squeezeBox_apply_two, sq hX, sq hY, sq hW, sq hV]
    split_ifs <;> first | rfl | (exfalso; linarith [h2.1, h2.2])

end DefectTQFT

end
