/-
Presentations differ by isomorphisms of their spheres.
-/
import Canon.Lemmas.DefectTQFT.Gray.Crossing.Normal
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns
import Canon.Lemmas.DefectTQFT.Gray.Lanes.BoxNormal
import Canon.Lemmas.DefectTQFT.Gray.Realise.HoleMarks
import Canon.Lemmas.DefectTQFT.Gray.Realise.SphereTransfer

/-!
# Independence of the presentation

Between the spheres of two presentations of the same generators there are isomorphisms of the
category of defect bordisms that carry every ball of the one to the ball of the other: both are
in normal form along one frame in one picture, so with the transfers put in the holes and outside
they are pictured alike.

## Main results

* `DefectTQFT.IsSphereTransfer.comp_eq_tensor_comp`: transfers commute with balls with two holes.
* `DefectTQFT.Presentation.exists_sphereIso`: the isomorphisms of the spheres of two presentations.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

/-- Scaling every coordinate and moving is an axis box. -/
theorem exists_scaledBox (o : Fin 3 → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ι : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsAxisBox ι ∧ ∀ p, ι p = fun i => o i + s * p i := by
  obtain ⟨ι, h₁, h₂, h⟩ := exists_axisMap (g := fun i x => o i + s * x)
    (fun i => (IsPiecewiseAffine.const (o i)).add (IsPiecewiseAffine.id.const_mul s))
    (fun i x y hxy => add_lt_add_right (mul_lt_mul_of_pos_left hxy hs) (o i))
    fun i y => ⟨(y - o i) / s, by simp only; field_simp; ring⟩
  exact ⟨ι, ⟨h₁, h₂, fun i x => o i + s * x,
    fun i x y hxy => add_lt_add_right (mul_lt_mul_of_pos_left hxy hs) (o i), h⟩,
    fun p => funext (h p)⟩

/-- The two holes of cells beside one another along an axis. -/
theorem besidePart_cube {α : Type*} (i : Fin 3) (G₀ G₁ : (Fin 3 → ℝ) → α) {p : Fin 3 → ℝ}
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
    (p ∈ besidePart i 0 offCube offCube → p ∈ cubeBoundary) ∧
      (p + Pi.single i 2 ∈ besidePart i 0 offCube offCube → p ∈ cubeBoundary) ∧
      besideMark i 0 G₀ G₁ p = G₀ p ∧ besideMark i 0 G₀ G₁ (p + Pi.single i 2) = G₁ p := by
  have h₀ : ¬3 / 2 ≤ p i := fun h => by linarith [(hp i).2]
  have h₁ : 3 / 2 ≤ p i + 2 := by linarith [(hp i).1]
  have bd : p ∈ offCube → p ∈ cubeBoundary := fun ⟨j, hj⟩ => ⟨hp, j,
    hj.imp (le_antisymm · (hp j).1) (le_antisymm (hp j).2)⟩
  refine ⟨?_, ?_, by simp [besideMark, h₀], by simp [besideMark, h₁]⟩
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd (by simpa using h) h₀
    · exact bd h
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact bd (by simpa using h)
    · exact absurd h (not_lt.2 (by simpa using h₁))

variable {D : DefectData.{u} 3} {S S' T T' N N' : DefectObj D}
  {A : AdjacencyReading D} {a₁ b₁ a₂ b₂ : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f₁ g₁ : SurfaceWord A.data a₁ b₁} {f₂ g₂ : SurfaceWord A.data a₂ b₂}

/-- Transfers at the outgoing end and in the two holes commute with bordisms in normal form along
one frame in one picture. -/
theorem IsSphereTransfer.comp_eq_tensor_comp (hglyph : glyph.IsLineOrTurn)
    {X₁ X₁' : StepSequence G f₁ g₁} {X₂ X₂' : StepSequence G f₂ g₂}
    {ψ₁ : S.complex.PictureIso cubeBoundary (sphereMark glyph X₁ X₁') fun q => [cubeOutward q]}
    {ψ₁' : S'.complex.PictureIso cubeBoundary (sphereMark glyph X₁ X₁') fun q => [cubeOutward q]}
    {ψ₂ : T.complex.PictureIso cubeBoundary (sphereMark glyph X₂ X₂') fun q => [cubeOutward q]}
    {ψ₂' : T'.complex.PictureIso cubeBoundary (sphereMark glyph X₂ X₂') fun q => [cubeOutward q]}
    {σ : N.complex.Space → Fin 3 → ℝ} {σ' : N'.complex.Space → Fin 3 → ℝ}
    {ν Γ : (Fin 3 → ℝ) → Mark D.Label} {F ι₁ ι₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)} {g : S ⊗ T ⟶ N} {g' : S' ⊗ T' ⟶ N'}
    (hg : IsFrameNormal g σ ν F lo hi Γ R
      (tensorPlace (fun x => ι₁ (ψ₁.toHomeomorph x).1) fun x => ι₂ (ψ₂.toHomeomorph x).1))
    (hg' : IsFrameNormal g' σ' ν F lo hi Γ R
      (tensorPlace (fun x => ι₁ (ψ₁'.toHomeomorph x).1) fun x => ι₂ (ψ₂'.toHomeomorph x).1))
    (hι₁ : IsTriangular ι₁) (hι₂ : IsTriangular ι₂)
    (hole₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → ι₁ p ∈ Icc lo hi ∧
      (ι₁ p ∈ R → p ∈ cubeBoundary ∧ Γ (ι₁ p) = sphereMark glyph X₁ X₁' p))
    (hole₂ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → ι₂ p ∈ Icc lo hi ∧
      (ι₂ p ∈ R → p ∈ cubeBoundary ∧ Γ (ι₂ p) = sphereMark glyph X₂ X₂' p))
    (apart : ∀ p q : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → (∀ i, q i ∈ Icc (0 : ℝ) 1) →
      ι₁ p ≠ ι₂ q)
    {e : N ⟶ N'} {e₁ : S ⟶ S'} {e₂ : T ⟶ T'} (he : IsSphereTransfer ν σ σ' e)
    (he₁ : IsSphereTransfer (sphereMark glyph X₁ X₁') (fun x => (ψ₁.toHomeomorph x).1)
      (fun x => (ψ₁'.toHomeomorph x).1) e₁)
    (he₂ : IsSphereTransfer (sphereMark glyph X₂ X₂') (fun x => (ψ₂.toHomeomorph x).1)
      (fun x => (ψ₂'.toHomeomorph x).1) e₂) :
    g ≫ e = (e₁ ⊗ₘ e₂) ≫ g' := by
  classical
  obtain ⟨c₁, hc₁, hc₁₈, id₁⟩ := exists_isFrameNormal_id glyph hglyph X₁ X₁'
  obtain ⟨c₂, hc₂, -, id₂⟩ := exists_isFrameNormal_id glyph hglyph X₂ X₂'
  have hc : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨τ, hτA, hτ⟩ := exists_stretch (c := min c₁ c₂) (by linarith [min_le_left c₁ c₂])
  have k₁ := id₁ _ hc (min_le_left _ _) τ hτA hτ ψ₁
  have k₂ := id₂ _ hc (min_le_right _ _) τ hτA hτ ψ₂
  set μ₁ := heightSwitch (1 / 2) (diagramCell glyph X₁) (diagramCell glyph X₁') with hμ₁
  set μ₂ := heightSwitch (1 / 2) (diagramCell glyph X₂) (diagramCell glyph X₂') with hμ₂
  -- the picture outside and in both holes
  let Γ' : (Fin 3 → ℝ) → Mark D.Label := fun r => if r ∈ R then Γ r
    else if r ∈ ι₁ '' {p | ∀ i, p i ∈ Icc (0 : ℝ) 1} then μ₁ (τ (ι₁.symm r))
    else μ₂ (τ (ι₂.symm r))
  have h₀ : EqOn Γ' Γ R := fun r hr => by simp [Γ', hr]
  have h₁ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → Γ' (ι₁ p) = μ₁ (τ p) := fun p hp => by
    by_cases hR : ι₁ p ∈ R
    · obtain ⟨hb, e⟩ := (hole₁ p hp).2 hR
      exact ((h₀ hR).trans e).trans (k₁.boundary hb).symm
    · simp only [Γ']
      rw [if_neg hR, if_pos ⟨p, hp, rfl⟩, ι₁.symm_apply_apply]
  have h₂ : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → Γ' (ι₂ p) = μ₂ (τ p) := fun p hp => by
    by_cases hR : ι₂ p ∈ R
    · obtain ⟨hb, e⟩ := (hole₂ p hp).2 hR
      exact ((h₀ hR).trans e).trans (k₂.boundary hb).symm
    · have : ι₂ p ∉ ι₁ '' {p | ∀ i, p i ∈ Icc (0 : ℝ) 1} :=
        fun ⟨q, hq, e⟩ => apart q p hq hp e
      simp only [Γ']
      rw [if_neg hR, if_neg this, ι₂.symm_apply_apply]
  have holes₁ := fun p hp => (⟨(hole₁ p hp).1, fun h => ((hole₁ p hp).2 h).1⟩ :
    ι₁ p ∈ Icc lo hi ∧ (ι₁ p ∈ R → p ∈ cubeBoundary))
  have holes₂ := fun p hp => (⟨(hole₂ p hp).1, fun h => ((hole₂ p hp).2 h).1⟩ :
    ι₂ p ∈ Icc lo hi ∧ (ι₂ p ∈ R → p ∈ cubeBoundary))
  have hν₁ := isTame_sphereMark glyph hglyph X₁ X₁'
  have hs₁ := (isRegularPicture_sphereMark glyph hglyph X₁ X₁').steady
  have hν₂ := isTame_sphereMark glyph hglyph X₂ X₂'
  have hs₂ := (isRegularPicture_sphereMark glyph hglyph X₂ X₂').steady
  have l := he.isFrameNormal (IsFrameNormal.fill hν₁ hs₁ hν₂ hs₂ hg k₁ k₂ hι₁ hι₂ holes₁ holes₂
    apart h₀ (fun p hp _ => h₁ p hp) fun p hp _ => h₂ p hp)
  have r := IsFrameNormal.fill hν₁ hs₁ hν₂ hs₂ hg' (he₁.isFrameNormal k₁) (he₂.isFrameNormal k₂)
    hι₁ hι₂ holes₁ holes₂ apart h₀ (fun p hp _ => h₁ p hp) fun p hp _ => h₂ p hp
  obtain ⟨δ, hl⟩ := l.normal
  obtain ⟨δ', hr⟩ := r.normal
  simpa using hl.pictured.unique hr.pictured

/-- A transfer between the spheres of two presentations over two sequences. -/
def Presentation.IsTransfer (P P' : Presentation glyph) {a b : A.data.D3}
    {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g)
    (t : P.sphere X X' ⟶ P'.sphere X X') : Prop :=
  IsSphereTransfer (sphereMark glyph X X') (fun x => ((P.sphereChart X X').toHomeomorph x).1)
    (fun x => ((P'.sphereChart X X').toHomeomorph x).1) t

section Balls

variable {a b c : A.data.D3} (P P' : Presentation glyph) (hlt : glyph.IsLineOrTurn)

include hlt in
/-- Transfers carry the ball of an identity to that of the other presentation. -/
theorem Presentation.idBall_comp_transfer {f g : SurfaceWord A.data a b} (X : StepSequence G f g)
    {t : P.sphere X X ⟶ P'.sphere X X} (ht : P.IsTransfer P' X X t) :
    (P.idBall X).toHom ≫ t = (P'.idBall X).toHom := by
  obtain ⟨η, hη₀, hη, hX⟩ := X.exists_margin glyph
  have hn := fun Q : Presentation glyph => isNormal_of_idBall hlt (Q.idBall_isBall X)
    (hX η le_rfl) hη (half_pos hη₀) (by linarith) fun _ => 0
  have hb : EqOn (productMark glyph X) (sphereMark glyph X X) cubeBoundary := by
    have := eqOn_heightSwitch (hX η le_rfl) (hX η le_rfl) hη₀.le (by linarith)
      (le_refl (0 : ℝ)) one_pos
    rwa [heightSwitch_self] at this
  exact (ht _ _ _ _ _ (hn P) hb).pictured.unique (hn P').pictured

include hlt in
/-- Transfers commute with the balls of vertical composition. -/
theorem Presentation.vcomp_comp_transfer {f g : SurfaceWord A.data a b}
    (X Y W : StepSequence G f g) {t : P.sphere X W ⟶ P'.sphere X W}
    {t₁ : P.sphere X Y ⟶ P'.sphere X Y} {t₂ : P.sphere Y W ⟶ P'.sphere Y W}
    (hXW' : P.IsTransfer P' X W t) (hXY' : P.IsTransfer P' X Y t₁)
    (hYW' : P.IsTransfer P' Y W t₂) :
    (P.vcomp X Y W).toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ (P'.vcomp X Y W).toHom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y, W]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  have hW := hm η le_rfl W (by simp)
  obtain ⟨F, hF, hn⟩ := exists_isFrameNormal_vcomp glyph hlt P hη₀ hη hX hY hW
  obtain ⟨F', hF', hn'⟩ := exists_isFrameNormal_vcomp glyph hlt P' hη₀ hη hX hY hW
  obtain rfl : F' = F := Homeomorph.ext fun q => (hF' q).trans (hF q).symm
  obtain ⟨ι, hι, eι⟩ := exists_scaledBox (Pi.single 2 2) one_pos
  have eι' : ∀ p, ι p = p + Pi.single 2 2 := fun p =>
    (eι p).trans (funext fun i => by simp only [Pi.add_apply]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hlt (ψ₁ := P.sphereChart X Y)
    (ψ₁' := P'.sphereChart X Y) (ψ₂ := P.sphereChart Y W) (ψ₂' := P'.sphereChart Y W)
    (ι₁ := Homeomorph.refl _) (ι₂ := ι) (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn')
    ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩ (.of_axisBox hι)
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_) hXW' hXY'
    hYW'
  all_goals simp only [Homeomorph.refl_apply, id_eq, eι'] at *
  · obtain ⟨hb, -, hm, -⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y W) hp
    refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2.trans ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · fin_cases i <;> norm_num
    · exact hm.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · obtain ⟨-, hb, -, hm⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y W) hp
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp at this ⊢ <;> linarith
    · exact hm.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 2
    simp at this
    linarith [(hp 2).2, (hq 2).1]

include hlt in
/-- Transfers commute with the balls of horizontal composition. -/
theorem Presentation.hcomp_comp_transfer {f g h : SurfaceWord A.data a b}
    (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    {t : P.sphere (X.comp Y) (X'.comp Y') ⟶ P'.sphere (X.comp Y) (X'.comp Y')}
    {t₁ : P.sphere X X' ⟶ P'.sphere X X'} {t₂ : P.sphere Y Y' ⟶ P'.sphere Y Y'}
    (ht : P.IsTransfer P' (X.comp Y) (X'.comp Y') t) (h₁ : P.IsTransfer P' X X' t₁)
    (h₂ : P.IsTransfer P' Y Y' t₂) :
    (P.hcomp X X' Y Y').toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ (P'.hcomp X X' Y Y').toHom := by
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, X']
  obtain ⟨η', hη'₀, -, hm'⟩ := exists_hasMargin (glyph := glyph) [Y, Y']
  have hlt' : 0 < min η η' := lt_min hη₀ hη'₀
  have h4 : min η η' ≤ 1 / 4 := (min_le_left _ _).trans hη
  obtain ⟨τ, hτ, bottom, top, hτz, -, y₀, hy₀, hτy⟩ :=
    StepSequence.exists_hcompTime glyph X X' Y Y'
  have ha := isLineCoord_cellCoord hlt' h4
  obtain ⟨F, -, hFq⟩ := exists_gridFrame one_pos one_pos ha hτ ha
  have hn := fun Q : Presentation glyph => isFrameNormal_hcomp_of_time glyph hlt Q hlt' h4
    (hm _ (min_le_left _ _) X (by simp)) (hm _ (min_le_left _ _) X' (by simp))
    (hm' _ (min_le_right _ _) Y (by simp)) (hm' _ (min_le_right _ _) Y' (by simp))
    hτ bottom top hτz hy₀ hτy hFq
  obtain ⟨ι, hι, eι⟩ := exists_scaledBox (Pi.single 1 2) one_pos
  have eι' : ∀ p, ι p = p + Pi.single 1 2 := fun p =>
    (eι p).trans (funext fun i => by simp only [Pi.add_apply]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hlt (ψ₁ := P.sphereChart X X')
    (ψ₁' := P'.sphereChart X X') (ψ₂ := P.sphereChart Y Y') (ψ₂' := P'.sphereChart Y Y')
    (ι₁ := ι) (ι₂ := Homeomorph.refl _)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn P)
    (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn P')
    (.of_axisBox hι) ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_)
    ht h₁ h₂
  all_goals simp only [Homeomorph.refl_apply, id_eq, eι'] at *
  · obtain ⟨-, hb, -, hv⟩ := besidePart_cube 1 (sphereCell glyph Y Y') (sphereCell glyph X X') hp
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp at this ⊢ <;> linarith
    · exact hv.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · obtain ⟨hb, -, hv, -⟩ := besidePart_cube 1 (sphereCell glyph Y Y') (sphereCell glyph X X') hp
    refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2.trans ?_⟩, fun h => ⟨hb h, ?_⟩⟩
    · fin_cases i <;> norm_num
    · exact hv.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 1
    simp at this
    linarith [(hp 1).1, (hq 1).2]

include hlt in
/-- Transfers commute with the balls of the Gray product. -/
theorem Presentation.box_comp_transfer {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    {t : P.sphere (X.box Y) (X'.box Y') ⟶ P'.sphere (X.box Y) (X'.box Y')}
    {t₁ : P.sphere X X' ⟶ P'.sphere X X'} {t₂ : P.sphere Y Y' ⟶ P'.sphere Y Y'}
    (ht : P.IsTransfer P' (X.box Y) (X'.box Y') t) (h₁ : P.IsTransfer P' X X' t₁)
    (h₂ : P.IsTransfer P' Y Y' t₂) :
    (P.box X X' Y Y').toHom ≫ t = (t₁ ⊗ₘ t₂) ≫ (P'.box X X' Y Y').toHom := by
  obtain ⟨B, hB⟩ := exists_isBlockBands
  obtain ⟨V, Sc, hc⟩ := exists_isBoxChart glyph hB X Y
  obtain ⟨V', Sc', hc'⟩ := exists_isBoxChart glyph hB X' Y'
  obtain ⟨Φ, -, -, -, -, c₀, hc₀, hc₈, hbox⟩ := hc.exists_isFrameNormal glyph hlt hB hc'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := c₀) (by linarith)
  obtain ⟨-, hn⟩ := hbox c₀ hc₀ le_rfl σ hσA hσ
  obtain ⟨ι₁, hι₁, eι₁⟩ := exists_scaledBox
    (fun i => (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℝ) i + 1 / 4) one_half_pos
  obtain ⟨ι₂, hι₂, eι₂⟩ := exists_scaledBox (fun _ : Fin 3 => (1 / 4 : ℝ)) one_half_pos
  have e₁ : ∀ p, ι₁ p = holePlace (Pi.single 0 1 + Pi.single 1 1) p := fun p =>
    (eι₁ p).trans (funext fun i => by simp [holePlace]; ring)
  have e₂ : ∀ p, ι₂ p = holePlace 0 p := fun p =>
    (eι₂ p).trans (funext fun i => by simp [holePlace]; ring)
  refine IsSphereTransfer.comp_eq_tensor_comp hlt (ψ₁ := P.sphereChart X X')
    (ψ₁' := P'.sphereChart X X') (ψ₂ := P.sphereChart Y Y') (ψ₂' := P'.sphereChart Y Y')
    (ι₁ := ι₁) (ι₂ := ι₂)
    (by simpa only [e₁, e₂] using hn _ _ _ _ (P.box_isBall X X' Y Y'))
    (by simpa only [e₁, e₂] using hn _ _ _ _ (P'.box_isBall X X' Y Y'))
    (.of_axisBox hι₁) (.of_axisBox hι₂)
    (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_)
    ht h₁ h₂
  all_goals simp only [e₁, e₂] at *
  all_goals have hp' : p ∈ Icc (fun _ : Fin 3 => (-1 / 2 : ℝ)) fun _ => 3 / 2 :=
    ⟨fun i => by linarith [(hp i).1], fun i => by linarith [(hp i).2]⟩
  · refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨⟨hp, ?_⟩, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · obtain ⟨i, hi⟩ := h (Pi.single 0 1 + Pi.single 1 1) (by simp)
      refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩ <;> simp only [holePlace] at h <;>
        linarith [(hp i).1, (hp i).2]
    · exact (boxMark_holePlace glyph X X' Y Y' hp').1.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨⟨hp, ?_⟩, ?_⟩⟩
    · have := (hp i).1
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · have := (hp i).2
      fin_cases i <;> simp [holePlace] at this ⊢ <;> linarith
    · obtain ⟨i, hi⟩ := h 0 (by simp)
      refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩ <;> simp [holePlace] at h <;>
        linarith [(hp i).1, (hp i).2]
    · exact (boxMark_holePlace glyph X X' Y Y' hp').2.trans (congrArg (sphereMark glyph _ _)
        (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
  · have := congrFun e 1
    simp [holePlace] at this
    linarith [(hp 1).1, (hq 1).2]

include hlt in
/-- Transfers carry a crossing to that of the other presentation. -/
theorem Presentation.crossing_comp_transfer {f f' : SurfaceWord A.data a b}
    {g g' : SurfaceWord A.data b c} (X : StepSequence G f f') (Y : StepSequence G g g')
    {t : P.sphere ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))) ⟶ P'.sphere _ _}
    (ht : P.IsTransfer P' _ _ t) :
    (P.crossing X Y).toHom ≫ t = (P'.crossing X Y).toHom := by
  obtain ⟨δ₀, h0, -, hδ⟩ := exists_isNormal_crossing hlt X Y
  obtain ⟨h, E', -, hn, hb, -⟩ := hδ δ₀ h0 le_rfl
  exact (ht _ _ _ _ _ (hn P fun _ => 0) hb).pictured.unique (hn P' fun _ => 0).pictured

end Balls

/-- Between the spheres of two presentations there are isomorphisms that are transfers. -/
theorem Presentation.exists_transferIso (P P' : Presentation glyph)
    (hglyph : glyph.IsLineOrFold) :
    ∃ e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
        P.sphere X X' ≅ P'.sphere X X',
      ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
        P.IsTransfer P' X X' (e X X').hom := by
  have hlt : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  have transfer : ∀ (Q Q' : Presentation glyph) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X X' : StepSequence G f g), ∃ t : Q.sphere X X' ⟶ Q'.sphere X X',
      Q.IsTransfer Q' X X' t :=
    fun Q Q' _ _ _ _ X X' => exists_sphereTransfer hglyph (Q.sphereChart X X') _
  choose t ht using transfer
  have inv : ∀ (Q Q' : Presentation glyph) {a b : A.data.D3} {f g : SurfaceWord A.data a b}
      (X X' : StepSequence G f g), t Q Q' X X' ≫ t Q' Q X X' = 𝟙 _ := by
    intro Q Q' a b f g X X'
    obtain ⟨δ, Z, μ, ρ, hn, hb⟩ := exists_isNormal_id_sphere hlt X X' (Q.sphereChart X X')
    exact (IsSphereTransfer.trans (ht Q Q' X X') (ht Q' Q X X')).unique (.refl _ _) hn hb
  let E {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g) :
      P.sphere X X' ≅ P'.sphere X X' := ⟨t P P' X X', t P' P X X', inv P P' X X', inv P' P X X'⟩
  exact ⟨@E, fun X X' => ht P P' X X'⟩

/-- Between the spheres of two presentations there are isomorphisms that commute with the balls
of identities, compositions, Gray products and crossings. -/
theorem Presentation.exists_sphereIso (P P' : Presentation glyph) (hglyph : glyph.IsLineOrFold) :
    ∃ e : ∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g),
        P.sphere X X' ≅ P'.sphere X X',
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X : StepSequence G f g),
        (P.idBall X).toHom ≫ (e X X).hom = (P'.idBall X).toHom) ∧
      (∀ {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X Y W : StepSequence G f g),
        (P.vcomp X Y W).toHom ≫ (e X W).hom =
          ((e X Y).hom ⊗ₘ (e Y W).hom) ≫ (P'.vcomp X Y W).toHom) ∧
      (∀ {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X X' : StepSequence G f g)
          (Y Y' : StepSequence G g h),
        (P.hcomp X X' Y Y').toHom ≫ (e (X.comp Y) (X'.comp Y')).hom =
          ((e X X').hom ⊗ₘ (e Y Y').hom) ≫ (P'.hcomp X X' Y Y').toHom) ∧
      (∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
          (X X' : StepSequence G f f') (Y Y' : StepSequence G g g'),
        (P.box X X' Y Y').toHom ≫ (e (X.box Y) (X'.box Y')).hom =
          ((e X X').hom ⊗ₘ (e Y Y').hom) ≫ (P'.box X X' Y Y').toHom) ∧
      ∀ {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
          (X : StepSequence G f f') (Y : StepSequence G g g'),
        (P.crossing X Y).toHom ≫ (e _ _).hom = (P'.crossing X Y).toHom := by
  have hlt : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  obtain ⟨e, he⟩ := P.exists_transferIso P' hglyph
  exact ⟨e, fun X => P.idBall_comp_transfer P' hlt X (he X X),
    fun X Y W => P.vcomp_comp_transfer P' hlt X Y W (he ..) (he ..) (he ..),
    fun X X' Y Y' => P.hcomp_comp_transfer P' hlt X X' Y Y' (he ..) (he ..) (he ..),
    fun X X' Y Y' => P.box_comp_transfer P' hlt X X' Y Y' (he ..) (he ..) (he ..),
    fun X Y => P.crossing_comp_transfer P' hlt X Y (he ..)⟩

end DefectTQFT

end
