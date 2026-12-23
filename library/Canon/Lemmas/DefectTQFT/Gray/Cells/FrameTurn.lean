import Canon.Lemmas.DefectTQFT.Gray.Cells.HoleTurns
import Canon.Lemmas.DefectTQFT.Gray.Cells.SquareMap
import Canon.Lemmas.DefectTQFT.Gray.Cells.WallFrame
import Canon.Lemmas.DefectTQFT.Gray.Engine.Fill
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns

/-!
# A frame with two holes, turned

A picture in a frame with two unit holes, which beside their columns does not change with the
level, is carried to the picture of its bottom standing still, the holes turned by maps of their
diagrams, and from there to the product on the lower diagram of the frame. On the boundary of the
cube the two maps are the turn of the top by a map of diagrams.

## Main results

* `DefectTQFT.exists_prismMap_eq`.
* `DefectTQFT.exists_frameTurn`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- A homeomorphism that keeps the levels and does not see them is a prism. -/
theorem exists_prismMap_eq {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (lev : ∀ q, T q 2 = q 2)
    (flat : ∀ q r : Fin 3 → ℝ, q 0 = r 0 → q 1 = r 1 → T q 0 = T r 0 ∧ T q 1 = T r 1) :
    ∃ ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), prismMap ψ = T := by
  have lev' : ∀ q, T.symm q 2 = q 2 := fun q => by
    conv_rhs => rw [← T.apply_symm_apply q, lev]
  have flat' : ∀ q r : Fin 3 → ℝ, q 0 = r 0 → q 1 = r 1 →
      T.symm q 0 = T.symm r 0 ∧ T.symm q 1 = T.symm r 1 := fun q r e0 e1 => by
    set p := T.symm q with hp
    have hTp : T p = q := T.apply_symm_apply q
    have h := flat ![p 0, p 1, r 2] p (by simp) (by simp)
    rw [hTp] at h
    have : T ![p 0, p 1, r 2] = r := funext fun i => by
      fin_cases i
      exacts [h.1.trans e0, h.2.trans e1, lev _]
    rw [← this, T.symm_apply_apply]
    simp
  refine ⟨{
    toFun := fun p => (T ![p.1, p.2, 0] 0, T ![p.1, p.2, 0] 1)
    invFun := fun p => (T.symm ![p.1, p.2, 0] 0, T.symm ![p.1, p.2, 0] 1)
    left_inv := fun p => ?_
    right_inv := fun p => ?_
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }, ?_⟩
  · obtain ⟨h0, h1⟩ := flat' ![T ![p.1, p.2, 0] 0, T ![p.1, p.2, 0] 1, 0] (T ![p.1, p.2, 0])
      (by simp) (by simp)
    rw [T.symm_apply_apply] at h0 h1
    exact Prod.ext h0 h1
  · obtain ⟨h0, h1⟩ := flat ![T.symm ![p.1, p.2, 0] 0, T.symm ![p.1, p.2, 0] 1, 0]
      (T.symm ![p.1, p.2, 0]) (by simp) (by simp)
    rw [T.apply_symm_apply] at h0 h1
    exact Prod.ext h0 h1
  · refine Homeomorph.ext fun q => funext fun i => ?_
    fin_cases i
    · exact (flat ![q 0, q 1, 0] q rfl rfl).1
    · exact (flat ![q 0, q 1, 0] q rfl rfl).2
    · exact (lev q).symm

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b a₁ b₁ a₂ b₂ : A.data.D3}
  {f g : SurfaceWord A.data a b} {Z Z' : FoldedSequence f g}
  {f₁ g₁ : SurfaceWord A.data a₁ b₁} {f₂ g₂ : SurfaceWord A.data a₂ b₂}
  {X₁ X₁' : FoldedSequence f₁ g₁} {X₂ X₂' : FoldedSequence f₂ g₂}
  {φ₁ φ₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {o₁ o₂ hi : Fin 3 → ℝ}
  {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {Γ : (Fin 3 → ℝ) → Mark D.Label}

/-- A frame with two holes turned into the product on the lower diagram. -/
theorem exists_frameTurn (hF : IsCellFrame F 0 hi)
    (hZ : IsRegularPicture (productMark FoldedLabel.glyph Z) univ)
    (hZ' : IsRegularPicture (productMark FoldedLabel.glyph Z') univ)
    (hs : EqOn (fun q => Γ (F q)) (sphereMark FoldedLabel.glyph Z Z') cubeBoundary)
    (hμ : IsBentPicture (fun q => Γ (F q))
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube}})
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
    (ends₁ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₁ 0, y + o₁ 1, 0] = X₁.drawing FoldedLabel.glyph x y ∧
        Γ ![x + o₁ 0, y + o₁ 1, 1] = X₁'.drawing FoldedLabel.glyph x y)
    (ends₂ : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      Γ ![x + o₂ 0, y + o₂ 1, 0] = X₂.drawing FoldedLabel.glyph x y ∧
        Γ ![x + o₂ 0, y + o₂ 1, 1] = X₂'.drawing FoldedLabel.glyph x y)
    (hφ₁ : IsDiagramMap φ₁ X₁' X₁) (hφ₂ : IsDiagramMap φ₂ X₂' X₂)
    (htame₁ : ∀ W : FoldedSequence f₁ g₁,
      IsTame univ (productMark FoldedLabel.glyph W) (fun _ => []) 0)
    (htame₂ : ∀ W : FoldedSequence f₂ g₂,
      IsTame univ (productMark FoldedLabel.glyph W) (fun _ => []) 0) :
    ∃ (E K : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (τ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), IsDiagramMap τ Z' Z ∧
      KeepsMarks E
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube}}
        (fun q => Γ (F q)) (fun r => Γ ![r 0, r 1, 0]) ∧
      E '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube}} =
        Icc (F 0) (F 1) ∩ {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube} ∧
      (∀ p ∈ cubeBoundary,
        E (F.symm (p + o₁)) =
            turnFace true φ₁ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o₁ ∧
          E (F.symm (p + o₂)) =
            turnFace true φ₂ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) + o₂) ∧
      IsVolume (Icc (F 0) (F 1)) (markLabel fun r => Γ ![r 0, r 1, 0])
        (markVolume (fun r => Γ ![r 0, r 1, 0]) fun _ => []) ∧
      KeepsMarks K (Icc (F 0) (F 1)) (fun r => Γ ![r 0, r 1, 0])
        (productMark FoldedLabel.glyph Z) ∧
      K '' Icc (F 0) (F 1) = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} ∧
      ∀ p ∈ cubeBoundary,
        K (E p) = turnFace true τ (turnFace false (Homeomorph.refl (ℝ × ℝ)) p) := by
  set R : Set (Fin 3 → ℝ) := {r | r - o₁ ∈ offCube ∧ r - o₂ ∈ offCube} with hRdef
  set X : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} with hXdef
  set L := F 0 with hLdef
  set U := F 1 with hUdef
  have hL : ∀ i, L i < 0 := fun i => hF.zero_lt i
  have hU : ∀ i, hi i < U i := fun i => hF.lt_one i
  set Cc : Set (Fin 3 → ℝ) := {q | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (0 : ℝ) 1} with hCc
  set col : Set (Fin 3 → ℝ) := {r | r 0 ∈ Icc (L 0) (U 0) ∧ r 1 ∈ Icc (L 1) (U 1)} with hcol
  -- the two slices
  obtain ⟨G₀, hG₀, eG₀, iG₀⟩ := hF.exists_slice 0
  obtain ⟨G₁, hG₁, eG₁, iG₁⟩ := hF.exists_slice 1
  have memG : ∀ {G : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)},
      (∀ q i, (L i ≤ G q i ↔ 0 ≤ q i) ∧ (G q i ≤ U i ↔ q i ≤ 1)) →
      G '' Cc = col ∧ G '' {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} = Icc L U := fun {G} h => by
    constructor <;> ext r <;> obtain ⟨q, rfl⟩ := G.surjective r <;>
      rw [G.injective.mem_set_image]
    · simp only [hCc, hcol, mem_ofPred_eq, mem_Icc, h q]
    · simp only [mem_ofPred_eq, mem_Icc, Pi.le_def, (h q _).1, (h q _).2, forall_and]
  have ends : ∀ x y z : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → z = 0 ∨ z = 1 →
      (![x, y, z] : Fin 3 → ℝ) ∈ cubeBoundary := fun x y z hx hy hz =>
    ⟨fun i => by fin_cases i <;> rcases hz with rfl | rfl <;> simp [hx.1, hx.2, hy.1, hy.2],
      2, by simpa using hz⟩
  set Γ₀ := fun r : Fin 3 → ℝ => Γ ![r 0, r 1, 0] with hΓ₀
  set Γ₁ := fun r : Fin 3 → ℝ => Γ ![r 0, r 1, 1] with hΓ₁
  have bot : ∀ q ∈ Cc, Γ₀ (G₀ q) = productMark FoldedLabel.glyph Z q := fun q hq => by
    simp only [hΓ₀, eG₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : F ![q 0, q 1, 0] 2 ≤ 0 := by
      rw [hF.apply_zero ![q 0, q 1, 0] 2 rfl]; exact (hL 2).le
    rw [← below (F ![q 0, q 1, 0]) h2]
    exact (hs (ends _ _ _ hq.1 hq.2 (.inl rfl))).trans (by simp [sphereMark, productMark])
  have top : ∀ q ∈ Cc, Γ₁ (G₁ q) = productMark FoldedLabel.glyph Z' q := fun q hq => by
    simp only [hΓ₁, eG₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : 1 ≤ F ![q 0, q 1, 1] 2 := by
      rw [hF.apply_one ![q 0, q 1, 1] 2 rfl, ← hi₂]; exact (hU 2).le
    rw [← above (F ![q 0, q 1, 1]) h2]
    exact (hs (ends _ _ _ hq.1 hq.2 (.inr rfl))).trans (by simp [sphereMark, productMark])
  have v₀ : IsVolume col (markLabel Γ₀) (markVolume Γ₀ fun _ => []) := by
    have := (((hZ.mono (subset_univ Cc)).isBent).image_triangular hG₀ bot).isTame.isVolume
    rwa [(memG iG₀).1] at this
  have v₁ : IsVolume col (markLabel Γ₁) (markVolume Γ₁ fun _ => []) := by
    have := (((hZ'.mono (subset_univ Cc)).isBent).image_triangular hG₁ top).isTame.isVolume
    rwa [(memG iG₁).1] at this
  have hbox : Icc L U ⊆ col := fun r hr => ⟨⟨hr.1 0, hr.2 0⟩, hr.1 1, hr.2 1⟩
  have hFX : F '' X = Icc L U ∩ R := by
    ext r
    obtain ⟨q, rfl⟩ := F.surjective r
    rw [F.injective.mem_set_image]
    simp only [hXdef, mem_ofPred_eq, mem_inter_iff, mem_Icc, Pi.le_def, hLdef, hUdef,
      hF.zero_apply_le_iff, hF.apply_le_one_iff, forall_and]
  have vΓ : IsVolume (Icc L U ∩ R) (markLabel Γ) (markVolume Γ fun _ => []) := by
    have := (hμ.image_triangular (μ' := Γ) hF.toIsTriangular fun _ _ => rfl).isTame.isVolume
    rwa [hFX] at this
  -- the turns beside the core
  set time : ℝ × ℝ → ℝ := fun w => F ![0, F.symm ![0, w.1, w.2] 1, 0] 1 with htime
  have pt : IsPiecewiseAffine fun w : ℝ × ℝ => ![0, w.1, w.2] := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.fst, IsPiecewiseAffine.snd]
  have pt' : IsPiecewiseAffine fun y : ℝ => ![0, y, 0] := IsPiecewiseAffine.pi fun i => by
    fin_cases i
    exacts [IsPiecewiseAffine.const 0, IsPiecewiseAffine.id, IsPiecewiseAffine.const 0]
  have timepa : IsPiecewiseAffine time :=
    ((hF.isPiecewiseAffine.comp (pt'.comp ((hF.isPiecewiseAffine_symm.comp pt).apply 1)))).apply 1
  have timem : ∀ z, StrictMono fun y => time (y, z) := fun z y y' hy => by
    refine (hF.lt_iff 1 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢).2 ?_
    simpa using (hF.toIsTriangular.symm.lt_iff 1 ![0, y, z] ![0, y', z]
      fun j hj => by fin_cases j <;> simp at hj ⊢).2 (by simpa using hy)
  have timeF : ∀ q, time (F q 1, F q 2) = F ![q 0, q 1, 0] 1 := fun q => by
    have : F.symm ![0, F q 1, F q 2] 1 = q 1 := by
      refine hF.toIsTriangular.apply_symm_eq 1 _ q fun j hj => ?_
      rw [F.apply_symm_apply]
      fin_cases j <;> simp at hj ⊢
    simp only [htime, this]
    exact hF.toIsTriangular.apply_eq 1 _ _ fun j hj => by fin_cases j <;> simp at hj ⊢
  have timeL : ∀ z, time (L 1, z) = L 1 := fun z => by
    obtain ⟨q, hq⟩ := F.surjective ![0, L 1, z]
    have e1 : F q 1 = L 1 := by rw [hq]; rfl
    have e2 : F q 2 = z := by rw [hq]; rfl
    have q1 : q 1 = 0 :=
      le_antisymm ((hF.apply_le_zero_iff q 1).1 e1.le) ((hF.zero_apply_le_iff q 1).1 e1.ge)
    rw [← e1, ← e2, timeF, e1]
    exact hF.apply_zero _ 1 q1
  have timeU : ∀ z, time (U 1, z) = U 1 := fun z => by
    obtain ⟨q, hq⟩ := F.surjective ![0, U 1, z]
    have e1 : F q 1 = U 1 := by rw [hq]; rfl
    have e2 : F q 2 = z := by rw [hq]; rfl
    have q1 : q 1 = 1 :=
      le_antisymm ((hF.apply_le_one_iff q 1).1 e1.le) ((hF.one_apply_le_iff q 1).1 e1.ge)
    rw [← e1, ← e2, timeF, e1]
    exact hF.apply_one _ 1 q1
  have hh0 : 0 < hi 0 := by linarith [(ho₁.2 0).1, (ho₁.2 0).2]
  have hY : L 1 ≤ U 1 := by linarith [hL 1, hU 1, (ho₁.2 1).1, (ho₁.2 1).2]
  set time₁ : ℝ × ℝ → ℝ := fun w => time (w.1, U 2) with htime₁
  obtain ⟨C, hC, hC', eC, C02, Cin, Cfix, Cwall, Cmem, Ckeep⟩ :=
    exists_wallTurn.{u} (hL 0) hh0 (hU 0) hY timepa timem timeL timeU
  obtain ⟨C₁, hC₁, hC₁', eC₁, C₁02, C₁in, -, -, C₁mem, C₁keep⟩ :=
    exists_wallTurn.{u} (g := time₁) (hL 0) hh0 (hU 0) hY
      (timepa.comp (IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.const _)))
      (fun _ => timem _) (fun _ => timeL _) fun _ => timeU _
  obtain ⟨S, P, lev, flatP, Slo, Shi, Sfix, Sface, Pkeep, Skeep⟩ :=
    exists_holeTurns ho₁.1 ho₂.1 apart hφ₁ hφ₂ htame₁ htame₂ below above off ends₁ ends₂
  -- what stays in the box and beside the holes
  set O : Set (Fin 3 → ℝ) := {r | ((r - o₁) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₁) 1 ∈ Ioo (0 : ℝ) 1) ∨
    ((r - o₂) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o₂) 1 ∈ Ioo (0 : ℝ) 1)} with hO
  have Sfix' : ∀ r, r ∉ O → S r = r ∧ P r = r := fun r hr =>
    Sfix r (fun h => hr (.inl h)) fun h => hr (.inr h)
  have Ocore : ∀ r ∈ O, r 0 ∈ Ioo 0 (hi 0) ∧ r 0 ∈ Icc (L 0) (U 0) ∧ r 1 ∈ Icc (L 1) (U 1) := by
    intro r hr
    have := hL 0; have := hL 1; have := hU 0; have := hU 1
    rcases hr with ⟨⟨a, b⟩, c, d⟩ | ⟨⟨a, b⟩, c, d⟩ <;> simp at a b c d <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [(ho₁.2 0).1, (ho₁.2 0).2, (ho₁.2 1).1, (ho₁.2 1).2, (ho₂.2 0).1, (ho₂.2 0).2,
        (ho₂.2 1).1, (ho₂.2 1).2]
  have hR : ∀ r, r ∈ R ↔ (r 2 ∈ Ioo (0 : ℝ) 1 → r ∉ O) := fun r => by
    have key : ∀ {o : Fin 3 → ℝ}, o 2 = 0 → (r - o ∈ offCube ↔
        (r 2 ∈ Ioo (0 : ℝ) 1 → ¬((r - o) 0 ∈ Ioo (0 : ℝ) 1 ∧ (r - o) 1 ∈ Ioo (0 : ℝ) 1))) :=
      fun {o} h => by
      have e2 : (r - o) 2 = r 2 := by simp [h]
      constructor
      · rintro ⟨i, hi⟩ hz ⟨h0, h1⟩
        fin_cases i
        · rcases hi with hi | hi
          exacts [h0.1.not_ge hi, h0.2.not_ge hi]
        · rcases hi with hi | hi
          exacts [h1.1.not_ge hi, h1.2.not_ge hi]
        · rcases hi with hi | hi
          exacts [(e2.symm ▸ hz).1.not_ge hi, (e2.symm ▸ hz).2.not_ge hi]
      · intro himp
        by_contra hn
        have hn' := notMem_offCube.1 hn
        exact himp (e2 ▸ hn' 2) ⟨hn' 0, hn' 1⟩
    simp only [hRdef, mem_ofPred_eq, key ho₁.1, key ho₂.1, hO, not_or]
    exact ⟨fun h hz => ⟨h.1 hz, h.2 hz⟩, fun h => ⟨fun hz => (h hz).1, fun hz => (h hz).2⟩⟩
  have Oiff : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ r, r ∉ O → T r = r) →
      (∀ r, T r ∈ O ↔ r ∈ O) := fun {T} h r => by
    constructor
    · intro hr
      by_contra hn
      rw [h r hn] at hr
      exact hn hr
    · intro hr
      by_contra hn
      exact hn (by rwa [T.injective (h _ hn)])
  have colS : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ r, r ∉ O → T r = r) → ∀ r,
      T r ∈ col ↔ r ∈ col := fun {T} h r => by
    by_cases hr : r ∈ O
    · exact iff_of_true (Ocore _ ((Oiff h r).2 hr)).2 (Ocore _ hr).2
    · rw [h r hr]
  have inBox : ∀ r, r ∈ Icc L U ↔ r ∈ col ∧ r 2 ∈ Icc (L 2) (U 2) := fun r => by
    simp [hcol, Pi.le_def, Fin.forall_fin_succ]
    tauto
  have memS : ∀ r, S r ∈ Icc L U ∩ R ↔ r ∈ Icc L U ∩ R := fun r => by
    rw [mem_inter_iff, mem_inter_iff, inBox, inBox, colS (fun r hr => (Sfix' r hr).1), hR, hR,
      (lev r).1, Oiff fun r hr => (Sfix' r hr).1]
  have colC : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ r, T r 0 = r 0 ∧ T r 2 = r 2) →
      (∀ r, r 0 ∈ Icc 0 (hi 0) → T r = r) →
      (∀ r, (L 1 ≤ T r 1 ↔ L 1 ≤ r 1) ∧ (T r 1 ≤ U 1 ↔ r 1 ≤ U 1)) →
      (∀ r, (T r ∈ col ↔ r ∈ col)) ∧ (∀ r, T r ∈ Icc L U ∩ R ↔ r ∈ Icc L U ∩ R) :=
    fun {T} h02 hin hm => by
    have hcolT : ∀ r, T r ∈ col ↔ r ∈ col := fun r => by
      simp only [hcol, mem_ofPred_eq, mem_Icc, (h02 r).1, (hm r).1, (hm r).2]
    refine ⟨hcolT, fun r => ?_⟩
    rw [mem_inter_iff, mem_inter_iff, inBox, inBox, hcolT, hR, hR, (h02 r).2]
    by_cases hr : r 0 ∈ Icc 0 (hi 0)
    · rw [hin r hr]
    · have : ∀ s : Fin 3 → ℝ, s 0 = r 0 → s ∉ O := fun s e hs =>
        hr (e ▸ Ioo_subset_Icc_self (Ocore s hs).1)
      simp [this r rfl, this (T r) (h02 r).1]
  obtain ⟨colCC, memC⟩ := colC C02 Cin Cmem
  obtain ⟨colC₁, -⟩ := colC C₁02 C₁in C₁mem
  have image_of : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {V : Set (Fin 3 → ℝ)},
      (∀ r, T r ∈ V ↔ r ∈ V) → T '' V = V := fun {T V} h => by
    ext r
    obtain ⟨q, rfl⟩ := T.surjective r
    rw [T.injective.mem_set_image, h]
  have besideC : ∀ {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}, (∀ r, T r 0 = r 0 ∧ T r 2 = r 2) →
      ∀ r : Fin 3 → ℝ, r 0 ∉ Ioo 0 (hi 0) → (Γ₁ r).stratum.1 = 3 ∧ Γ₁ (T r) = Γ₁ r ∧
        Γ (T r) = Γ r := fun {T} h02 r hr => by
    have hr1 : (![r 0, r 1, 1] : Fin 3 → ℝ) 0 ∉ Ioo 0 (hi 0) := hr
    refine ⟨(beside _ hr1).2, ?_, ?_⟩
    · simp only [hΓ₁, (h02 r).1]
      rw [(beside _ hr1).1, (beside ![r 0, T r 1, 1] hr).1]
      simp
    · rw [(beside r hr).1, (beside (T r) (by rwa [(h02 r).1])).1, (h02 r).1]
  -- the picture outside the holes
  have hXY : MapsTo F X (Icc L U ∩ R) := fun q hq => hFX ▸ mem_image_of_mem F hq
  have kC : KeepsMarks C (Icc L U ∩ R) Γ Γ := Ckeep fun r _ hr =>
    ⟨(beside r hr).2, (besideC C02 r hr).2.2⟩
  have kS : KeepsMarks S (Icc L U ∩ R) Γ Γ₀ := Skeep
    (fun r hr hz => not_or.1 (((hR r).1 hr.2) hz)) vΓ
    (IsVolume.mono v₁ (inter_subset_left.trans hbox))
    (IsVolume.mono v₀ ((image_of memS).subset.trans (inter_subset_left.trans hbox)))
  have kF : KeepsMarks F X (fun q => Γ (F q)) Γ := hF.toIsTriangular.keepsMarks fun _ _ => rfl
  have vX : IsVolume X (markLabel fun q => Γ (F q)) (markVolume (fun q => Γ (F q)) fun _ => []) :=
    hμ.isTame.isVolume
  have imFC : (F.trans C) '' X = Icc L U ∩ R := by
    show (C ∘ F) '' X = _
    rw [image_comp, hFX, image_of memC]
  set E := (F.trans C).trans S with hEdef
  have imE : E '' X = Icc L U ∩ R := by
    show (S ∘ (F.trans C)) '' X = _
    rw [image_comp, imFC, image_of memS]
  have kE : KeepsMarks E X (fun q => Γ (F q)) Γ₀ :=
    (kF.trans kC hXY vX (imFC.symm ▸ vΓ)).trans kS (fun q hq => imFC ▸ mem_image_of_mem _ hq) vX
      (IsVolume.mono v₀ ((imE.subset).trans (inter_subset_left.trans hbox)))
  -- back to the product
  set K := G₀.symm with hKdef
  have hKcol : ∀ r ∈ col, K r ∈ Cc := fun r hr => by
    rw [← (memG iG₀).1] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    rwa [hKdef, G₀.symm_apply_apply]
  have kK : KeepsMarks K col Γ₀ (productMark FoldedLabel.glyph Z) :=
    hG₀.symm.keepsMarks fun r hr => by
      rw [← bot _ (hKcol r hr), hKdef, G₀.apply_symm_apply]
  have imK : K '' Icc L U = {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    rw [← (memG iG₀).2, hKdef, G₀.image_symm, G₀.preimage_image]
  -- the top
  set T := ((G₁.trans C₁).trans P).trans K with hTdef
  have vP : ∀ {V}, V ⊆ col → IsVolume (P '' V) (markLabel Γ₀) (markVolume Γ₀ fun _ => []) :=
    fun hV => IsVolume.mono v₀ ((image_mono hV).trans
      (image_of (colS fun r hr => (Sfix' r hr).2)).subset)
  have kT : KeepsMarks T Cc (productMark FoldedLabel.glyph Z')
    (productMark FoldedLabel.glyph Z) := by
    have m₁ : MapsTo G₁ Cc col := fun q hq => (memG iG₁).1 ▸ mem_image_of_mem G₁ hq
    have k₁ : KeepsMarks G₁ Cc (productMark FoldedLabel.glyph Z') Γ₁ := hG₁.keepsMarks top
    have k₂ : KeepsMarks C₁ col Γ₁ Γ₁ := C₁keep fun r _ hr =>
      ⟨(besideC C₁02 r hr).1, (besideC C₁02 r hr).2.1⟩
    have vs : IsVolume Cc (markLabel (productMark FoldedLabel.glyph Z'))
        (markVolume (productMark FoldedLabel.glyph Z') fun _ => []) :=
      (hZ'.mono (subset_univ Cc)).isTame.isVolume
    have m₂ : MapsTo (G₁.trans C₁) Cc col := fun q hq => (colC₁ _).2 (m₁ hq)
    have m₃ : MapsTo ((G₁.trans C₁).trans P) Cc col := fun q hq =>
      (colS (fun r hr => (Sfix' r hr).2) _).2 (m₂ hq)
    have k₁₂ := k₁.trans k₂ m₁ vs (IsVolume.mono v₁ (image_subset_iff.2 m₂))
    have k₁₂₃ := k₁₂.trans (Pkeep v₁ (vP subset_rfl)) m₂ vs
      (IsVolume.mono v₀ (image_subset_iff.2 m₃))
    exact k₁₂₃.trans kK m₃ vs (IsVolume.mono hZ.isTame.isVolume (subset_univ _))
  have g2 : ∀ q, G₀ q 2 = F q 2 ∧ G₁ q 2 = F q 2 := fun q => by simp [eG₀, eG₁]
  have levT : ∀ q, T q 2 = q 2 := fun q => by
    set r := P (C₁ (G₁ q))
    have hr : r 2 = F q 2 := ((lev _).2.trans (C₁02 _).2).trans (g2 q).2
    have e : F (K r) 2 = F q 2 := by rw [← (g2 _).1, hKdef, G₀.apply_symm_apply, hr]
    exact (hF.eq_iff 2 (K r) q fun j hj => by omega).1 e
  have flatT : ∀ q r : Fin 3 → ℝ, q 0 = r 0 → q 1 = r 1 → T q 0 = T r 0 ∧ T q 1 = T r 1 :=
    fun q r e0 e1 => by
    have h₁ : G₁ q 0 = G₁ r 0 ∧ G₁ q 1 = G₁ r 1 := by simp [eG₁, e0, e1]
    have h₂ : C₁ (G₁ q) 0 = C₁ (G₁ r) 0 ∧ C₁ (G₁ q) 1 = C₁ (G₁ r) 1 := by
      simp [eC₁, wallTime, htime₁, h₁.1, h₁.2]
    have h₃ := flatP _ _ h₂.1 h₂.2
    set s := P (C₁ (G₁ q))
    set t := P (C₁ (G₁ r))
    show K s 0 = K t 0 ∧ K s 1 = K t 1
    have e : G₀ ![K s 0, K s 1, K t 2] = t := funext fun i => by
      have es : G₀ (K s) = s := G₀.apply_symm_apply s
      have et : G₀ (K t) = t := G₀.apply_symm_apply t
      rw [eG₀]
      fin_cases i
      · exact ((congrFun (es.symm.trans (eG₀ _)) 0).symm).trans h₃.1
      · exact ((congrFun (es.symm.trans (eG₀ _)) 1).symm).trans h₃.2
      · exact (hF.toIsTriangular.apply_eq 2 _ (K t) fun j hj => by
          fin_cases j <;> simp at hj ⊢).trans ((g2 (K t)).1.symm.trans (congrFun et 2))
    have := congrArg K e
    rw [hKdef, G₀.symm_apply_apply] at this
    exact ⟨congrFun this 0, congrFun this 1⟩
  obtain ⟨ψ, hψ⟩ := exists_prismMap_eq levT flatT
  -- on the boundary
  have sides : ∀ p ∈ cubeBoundary, p 2 = 0 ∨ (p 0 = 0 ∨ p 0 = 1) ∨ (p 1 = 0 ∨ p 1 = 1) →
      K (E p) = p := fun p hp hpp => by
    have h1mem : F p 1 ∈ Icc (L 1) (U 1) :=
      ⟨(hF.zero_apply_le_iff p 1).2 (hp.1 1).1, (hF.apply_le_one_iff p 1).2 (hp.1 1).2⟩
    have e1 : C (F p) = G₀ p := by
      rcases hpp with h | h | h
      · have e : (![p 0, p 1, 0] : Fin 3 → ℝ) = p := funext fun i => by
          fin_cases i <;> simp [h]
        rw [Cfix _ h1mem (by rw [timeF, e]), eG₀, e]
        funext i; fin_cases i <;> rfl
      · have hw : F p 0 = L 0 ∨ F p 0 = U 0 :=
          h.imp (fun h => hF.apply_zero p 0 h) fun h => hF.apply_one p 0 h
        have h0 : F ![p 0, p 1, 0] 0 = F p 0 := by
          rcases h with h | h
          · rw [hF.apply_zero p 0 h, hF.apply_zero ![p 0, p 1, 0] 0 h]
          · rw [hF.apply_one p 0 h, hF.apply_one ![p 0, p 1, 0] 0 h]
        rw [eG₀]
        funext i
        fin_cases i
        exacts [(C02 _).1.trans h0.symm, (Cwall _ hw h1mem).trans (timeF p), (C02 _).2]
      · have h1 : F ![p 0, p 1, 0] 1 = F p 1 := by
          rcases h with h | h
          · rw [hF.apply_zero p 1 h, hF.apply_zero ![p 0, p 1, 0] 1 h]
          · rw [hF.apply_one p 1 h, hF.apply_one ![p 0, p 1, 0] 1 h]
        rw [Cfix _ h1mem (by rw [timeF, h1]), eG₀, ← wall p h, h1]
        funext i; fin_cases i <;> rfl
    have e2 : S (C (F p)) = C (F p) := by
      rcases hpp with h | hpp
      · exact Slo _ (by rw [(C02 _).2, hF.apply_zero p 2 h]; exact (hL 2).le)
      refine (Sfix' _ fun hO => ?_).1
      obtain ⟨hc0, -, hc1⟩ := Ocore _ hO
      rw [(C02 _).1] at hc0
      rcases hpp with (h | h) | (h | h)
      · rw [hF.apply_zero p 0 h] at hc0; exact hc0.1.not_gt (hL 0)
      · rw [hF.apply_one p 0 h] at hc0; exact hc0.2.not_gt (hU 0)
      · rw [Cfix _ h1mem (by rw [hF.apply_zero p 1 h, timeL])] at hO
        rcases hO with ⟨-, hb, -⟩ | ⟨-, hb, -⟩ <;> simp [hF.apply_zero p 1 h] at hb <;>
          linarith [hL 1, (ho₁.2 1).1, (ho₂.2 1).1]
      · rw [Cfix _ h1mem (by rw [hF.apply_one p 1 h, timeU])] at hO
        rcases hO with ⟨-, -, hb⟩ | ⟨-, -, hb⟩ <;> simp [hF.apply_one p 1 h] at hb <;>
          linarith [hU 1, (ho₁.2 1).2, (ho₂.2 1).2]
    show K (S (C (F p))) = p
    rw [e2, e1, hKdef, G₀.symm_apply_apply]
  have topT : ∀ p : Fin 3 → ℝ, p 2 = 1 → T p = K (E p) := fun p hp => by
    show K (P (C₁ (G₁ p))) = K (S (C (F p)))
    have e : (![p 0, p 1, 1] : Fin 3 → ℝ) = p := funext fun i => by fin_cases i <;> simp [hp]
    have hG : G₁ p = F p := by
      rw [eG₁, e]; funext i; fin_cases i <;> rfl
    have h2 : F p 2 = U 2 := hF.apply_one p 2 hp
    have hCC : C₁ (F p) = C (F p) := by simp [eC, eC₁, wallTime, htime₁, h2]
    rw [hG, hCC, Shi _ (by rw [(C02 _).2, h2, ← hi₂]; exact (hU 2).le)]
  obtain ⟨τ, hτ, hin⟩ := exists_isDiagramMap_of_square (ψ := ψ) (X := Z) (X' := Z')
    (fun p => by
      have hTCc : ∀ q, T q ∈ Cc ↔ q ∈ Cc := fun q => by
        have key : ∀ r, K r ∈ Cc ↔ r ∈ col := fun r => by
          rw [← (memG iG₀).1]
          exact ⟨fun h => ⟨_, h, G₀.apply_symm_apply r⟩, fun ⟨w, hw, e⟩ => by
            rw [hKdef, ← e, G₀.symm_apply_apply]; exact hw⟩
        refine (key _).trans ((colS (fun r hr => (Sfix' r hr).2) _).trans ((colC₁ _).trans ?_))
        rw [← (memG iG₁).1]
        exact G₁.injective.mem_set_image
      have := hTCc ![p.1, p.2, 1]
      rw [← hψ] at this
      simpa [hCc, prismMap] using this)
    (fun p h₁ h₂ hp => by
      have hb := ends p.1 p.2 1 h₁ h₂ (.inr rfl)
      have hfix := sides _ hb (.inr (by
        simp only [mem_Ioo, not_and_or, not_lt] at hp
        rcases hp with (h | h) | (h | h)
        exacts [.inl (.inl (le_antisymm h h₁.1)), .inl (.inr (le_antisymm h₁.2 h)),
          .inr (.inl (le_antisymm h h₂.1)), .inr (.inr (le_antisymm h₂.2 h))]))
      rw [← topT _ rfl, ← hψ] at hfix
      exact Prod.ext (congrFun hfix 0) (congrFun hfix 1))
    (hψ ▸ kT) hZ.isTame hZ'.isTame
  refine ⟨E, K, τ, hτ, kE, imE, fun p hp => ?_, IsVolume.mono v₀ hbox, kK.mono hbox, imK,
    fun p hp => ?_⟩
  · have lane : ∀ {o : Fin 3 → ℝ}, (∀ i, 0 ≤ o i ∧ o i + 1 ≤ hi i) → C (p + o) = p + o :=
      fun {o} ho => Cin _ ⟨add_nonneg (hp.1 0).1 (ho 0).1,
        (add_le_add (hp.1 0).2 le_rfl).trans (by linarith [(ho 0).2])⟩
    constructor
    · show S (C (F (F.symm (p + o₁)))) = _
      rw [F.apply_symm_apply, lane ho₁.2, (Sface p hp).1]
    · show S (C (F (F.symm (p + o₂)))) = _
      rw [F.apply_symm_apply, lane ho₂.2, (Sface p hp).2]
  · rcases eq_or_ne (p 2) 1 with h1 | h1
    · rw [← topT p h1, ← hψ]
      simp [turnFace, prismMap, h1, ← hin (p 0, p 1) (hp.1 0) (hp.1 1)]
    rcases eq_or_ne (p 2) 0 with h0 | h0
    · rw [sides p hp (.inl h0)]
      simp [turnFace, h0]
      funext i; fin_cases i <;> simp [h0]
    rw [sides p hp (.inr (by
      obtain ⟨i, hi⟩ := hp.2
      fin_cases i
      exacts [.inl hi, .inr hi, absurd hi (not_or.2 ⟨h0, h1⟩)]))]
    simp [turnFace, h0, h1]

end DefectTQFT

end
