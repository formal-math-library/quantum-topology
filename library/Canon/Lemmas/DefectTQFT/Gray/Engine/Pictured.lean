/-
Bordisms drawn in marked subsets of space.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.Drawn
import Canon.Lemmas.DefectTQFT.Gray.Engine.Shell
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkVolume
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellOrientation
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws

/-!
# Bordisms pictured in marks

A bordism is pictured by marks when it is drawn in their labels and orientation values. A
homeomorphism of space that keeps the marks up to orientation carries pictures along, a cylinder
on a sphere is pictured in a shell of the cube that shows the sphere, and the ends of a disjoint
union are placed summand by summand.

## Main definitions and results

* `DefectTQFT.KeepsMarks`, `DefectTQFT.Prebordism.IsPictured`, `DefectTQFT.tensorPlace`.
* `DefectTQFT.Prebordism.IsPictured.push`, `DefectTQFT.Prebordism.IsPictured.congr`.
* `DefectTQFT.Prebordism.isPictured_cylinder_shell`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {L : Fin 4 → Type u}

/-- A piecewise affine homeomorphism of space which carries the marks `μ` on `X` to marks of the
same strata and, along tuples inside a stratum on which it is affine, keeps orientation values. -/
structure KeepsMarks (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (X : Set (Fin 3 → ℝ))
    (μ μ' : (Fin 3 → ℝ) → Mark L) : Prop where
  isPiecewiseAffine : IsPiecewiseAffine T
  isPiecewiseAffine_symm : IsPiecewiseAffine T.symm
  stratum_eq : ∀ v ∈ X, (μ' (T v)).stratum = (μ v).stratum
  pos : ∀ (σ : Σ i, L i) (k : ℕ) (q : Fin k → Fin 3 → ℝ),
    (∀ w ∈ stdSimplex ℝ (Fin k), (∑ a, w a • q a) ∈ X ∧ (μ (∑ a, w a • q a)).stratum = σ ∧
      T (∑ a, w a • q a) = ∑ a, w a • T (q a)) →
    markVolume μ (fun _ => []) k q ≠ 0 →
      0 < markVolume μ (fun _ => []) k q * markVolume μ' (fun _ => []) k fun a => T (q a)

/-- The identity keeps marks that agree on the set. -/
theorem KeepsMarks.refl {X : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark L} (h : EqOn μ μ' X) :
    KeepsMarks (Homeomorph.refl _) X μ μ' where
  isPiecewiseAffine := IsPiecewiseAffine.id
  isPiecewiseAffine_symm := IsPiecewiseAffine.id
  stratum_eq v hv := by rw [Homeomorph.refl_apply, id_eq, h hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    simp only [Homeomorph.refl_apply, id_eq, markVolume] at h0 ⊢
    rw [← h (hq _ he).1]
    exact mul_self_pos.2 h0

variable {D : DefectData.{u} 3} {M M' N P : DefectObj D}

open Classical in
/-- The places of a disjoint union whose summands have the places `ρ` and `ρ'`. -/
def tensorPlace (ρ : M.complex.Space → Fin 3 → ℝ) (ρ' : M'.complex.Space → Fin 3 → ℝ)
    (z : (M.tensor M').complex.Space) : Fin 3 → ℝ :=
  if h : ∃ x : M.complex.Space, z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 then ρ h.choose
  else if h' : ∃ x : M'.complex.Space, z.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 then
    ρ' h'.choose
  else 0

/-- Marking by an injective renaming is injective on points. -/
theorem eq_of_markPoint_eq {K : StratifiedComplex D.Label 1} {f : ℕ → ℕ} (hf : Function.Injective f)
    {x y : K.Space}
    (h : markPoint f K.vertexFinset x.1 = markPoint f K.vertexFinset y.1) : x = y := by
  refine Subtype.ext (funext fun v => ?_)
  by_cases hv : v ∈ K.vertexFinset
  · have := congrFun h (f v)
    rwa [markPoint_apply (fun a _ b _ e => hf e) hv,
      markPoint_apply (fun a _ b _ e => hf e) hv] at this
  · rw [x.2.2.1 v hv, y.2.2.1 v hv]

variable {ρ : M.complex.Space → Fin 3 → ℝ} {ρ' : M'.complex.Space → Fin 3 → ℝ}

/-- The first summand has its places. -/
theorem tensorPlace_left (x : M.complex.Space) (z : (M.tensor M').complex.Space)
    (hz : z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1) : tensorPlace ρ ρ' z = ρ x := by
  have h : ∃ x : M.complex.Space, z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 := ⟨x, hz⟩
  rw [tensorPlace, dif_pos h]
  exact congrArg ρ (eq_of_markPoint_eq (fun a b e => by simpa using e)
    (h.choose_spec.symm.trans hz))

/-- The second summand has its places. -/
theorem tensorPlace_right (x : M'.complex.Space) (z : (M.tensor M').complex.Space)
    (hz : z.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1) :
    tensorPlace ρ ρ' z = ρ' x := by
  classical
  have h : ∃ x : M'.complex.Space, z.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 :=
    ⟨x, hz⟩
  have hn : ¬∃ x : M.complex.Space, z.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ : ∃ p, z.1 p ≠ 0 := by
      by_contra hn
      simp only [not_exists, not_not] at hn
      have := z.2.2.2.2
      simp [hn] at this
    have h₁ := hp
    have h₂ := hp
    rw [hy] at h₁
    rw [hz] at h₂
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (markPoint_ne_zero h₁)
    obtain ⟨b, -, e⟩ := Finset.mem_image.1 (markPoint_ne_zero h₂)
    omega
  rw [tensorPlace, dif_neg hn, dif_pos h]
  exact congrArg ρ' (eq_of_markPoint_eq (fun a b e => by simpa using e)
    (h.choose_spec.symm.trans hz))

namespace Prebordism

variable {W : Prebordism M N} {X X' : Set (Fin 3 → ℝ)} {μ μ' : (Fin 3 → ℝ) → Mark D.Label}
  {σ : N.complex.Space → Fin 3 → ℝ}

/-- A chart carries the bordism onto the marked set and its two ends to the places `ρ` and `σ`. -/
def IsPictured (W : Prebordism M N) (X : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark D.Label)
    (ρ : M.complex.Space → Fin 3 → ℝ) (σ : N.complex.Space → Fin 3 → ℝ) : Prop :=
  W.IsDrawn X (markLabel μ) (markVolume μ fun _ => []) ρ σ

/-- A homeomorphism that keeps the marks carries pictures along. -/
theorem IsPictured.push (h : W.IsPictured X μ ρ σ) {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hT : KeepsMarks T X μ μ') (hX : T '' X = X')
    (hvol : IsVolume X' (markLabel μ') (markVolume μ' fun _ => [])) :
    W.IsPictured X' μ' (fun x => T (ρ x)) fun x => T (σ x) := by
  obtain ⟨C, hi, ho⟩ := h
  obtain ⟨C', hC'⟩ := C.exists_push T hT.isPiecewiseAffine hT.isPiecewiseAffine_symm hX
    (fun v hv => congrArg some (hT.stratum_eq v hv)) hvol fun s k q _ hq h0 =>
      hT.pos s k q (fun w hw => ⟨(hq w hw).1, Option.some_inj.1 (hq w hw).2.1, (hq w hw).2.2⟩) h0
  exact ⟨C', fun x y hy => (hC' y).trans (congrArg T (hi x y hy)),
    fun x y hy => (hC' y).trans (congrArg T (ho x y hy))⟩

/-- Only the marks on the set matter. -/
theorem IsPictured.congr (h : W.IsPictured X μ ρ σ) (e : EqOn μ μ' X)
    (hvol : IsVolume X (markLabel μ') (markVolume μ' fun _ => [])) :
    W.IsPictured X μ' ρ σ :=
  h.push (KeepsMarks.refl e) (image_id X) hvol

/-- Only the places matter. -/
theorem IsPictured.congr_places (h : W.IsPictured X μ ρ σ) {ρ₁ : M.complex.Space → Fin 3 → ℝ}
    {σ₁ : N.complex.Space → Fin 3 → ℝ} (hρ : ∀ x, ρ x = ρ₁ x) (hσ : ∀ x, σ x = σ₁ x) :
    W.IsPictured X μ ρ₁ σ₁ := by
  rwa [← funext hρ, ← funext hσ]

/-- Bordisms isomorphic relative to their ends have the same pictures. -/
theorem IsPictured.of_isoRelEnds {W' : Prebordism M N} (hW : W.HasEnds)
    (h : W.IsPictured X μ ρ σ) (e : W'.IsoRelEnds W)
    (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => [])) : W'.IsPictured X μ ρ σ := by
  obtain ⟨C, hi, ho⟩ := h
  obtain ⟨e, fi, fo⟩ := e
  obtain ⟨C', hC'⟩ := SpaceChart.exists_comp_iso C e hvol
  have key : ∀ {A : DefectObj D} {m m' : ℕ → ℕ}, e.Fixes A.complex.faces m' m →
      (∀ x : A.complex.Space, ∃ y : W.complex.Space,
        y.1 = markPoint m A.complex.vertexFinset x.1) →
      ∀ (x : A.complex.Space) (y : W'.complex.Space),
        y.1 = markPoint m' A.complex.vertexFinset x.1 →
        (e.toHomeomorph y).1 = markPoint m A.complex.vertexFinset x.1 := by
    intro A m m' hf hex x y hy
    obtain ⟨y', hy', he⟩ := hf _ x.2.2.2.1 x.1 x.2.1
      (sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl)
    rw [show y = y' from Subtype.ext (by rw [hy, hy', markPoint_support]), he, markPoint_support]
  refine ⟨C', fun x y hy => ?_, fun x y hy => ?_⟩
  · rw [hC' y]
    exact hi x _ (key fi hW.exists_inPoint x y hy)
  · rw [hC' y]
    exact ho x _ (key fo hW.exists_outPoint x y hy)

/-- The cylinder on a sphere has a chart in a shell that shows the sphere, each level at a depth
of the shell. -/
theorem exists_shell_chart {ν : (Fin 3 → ℝ) → Mark D.Label}
    (ψ : N.complex.PictureIso cubeBoundary ν fun q => [cubeOutward q])
    (hν : IsTame cubeBoundary ν (fun q => [cubeOutward q]) 1) (hsteady : IsSteady cubeBoundary ν)
    {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) (hflat : ∀ p ∈ cubeBoundary, ∀ s ∈ Icc (0 : ℝ) 1,
      μ (shellMap δ (p, s)) = ν p)
    (hvol : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} (markLabel μ)
      (markVolume μ fun _ => [])) :
    ∃ C' : SpaceChart (prism N.complex) {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ}
        (markLabel μ) (markVolume μ fun _ => []), ∀ j ≤ 2,
      ∀ (x : N.complex.Space) (y : (prism N.complex).Space),
        y.1 = markPoint (3 * · + j) N.complex.vertexFinset x.1 →
          (C'.toHomeomorph y).1 = shellMap δ ((ψ.toHomeomorph x).1, (j : ℕ) / 2) := by
  classical
  have hB : cubeBoundary = {p : Fin 3 → ℝ | (∀ i, p i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth p = 0} := by
    ext p
    exact ⟨fun h => mem_cubeBoundary_iff.1
      ⟨⟨fun i => (h.1 i).1, fun i => (h.1 i).2⟩, h.2⟩, fun h =>
      ⟨h.1, (mem_cubeBoundary_iff.2 h).2⟩⟩
  obtain ⟨C, hC⟩ := ψ.exists_spaceChart hν
  have himage : shellMap δ '' (cubeBoundary ×ˢ Icc (0 : ℝ) 1) =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} := by rw [hB]; exact image_shellMap h0 h1
  have hcyl := exists_cylinder_chart C (lab := markLabel μ) (vol := markVolume μ fun _ => [])
    zero_lt_one (shellMap δ) (fun q => (shellPoint δ q, shellHeight δ q))
    (isPiecewiseAffine_shellMap δ)
    ((isPiecewiseAffine_shellPoint δ).prodMk (isPiecewiseAffine_shellHeight δ))
    (fun z hz => by
      have hp := mem_cubeBoundary_iff.1 ⟨⟨fun i => (hz.1.1 i).1, fun i => (hz.1.1 i).2⟩, hz.1.2⟩
      exact Prod.ext (shellPoint_shellMap h0 h1 hp.1 hp.2 hz.2)
        (shellHeight_shellMap h0 h1 hp.1 hp.2 hz.2))
    (fun z hz => congrArg (fun m : Mark D.Label => some m.stratum) (hflat z.1 hz.1 z.2 hz.2))
    (by rw [himage]; exact hvol) (fun s k y t t' ht htt htb hy haff hne => ?_)
  · rw [himage] at hcyl
    obtain ⟨C', h⟩ := hcyl
    exact ⟨C', fun j hj x y hy => (h j hj x y hy).trans (by simp [hC, div_eq_mul_inv])⟩
  · have hyc : ∀ l i, y l i ∈ Icc (0 : ℝ) 1 := by
      intro l i
      have hc : IsClosed {w : Fin (k + 1) → ℝ | (∑ a, w a • y a) i ∈ Icc (0 : ℝ) 1} :=
        isClosed_Icc.preimage (by fun_prop)
      have hsub : Pi.single l 1 ∈ closure {w | w ∈ stdSimplex ℝ (Fin (k + 1)) ∧ ∀ a, 0 < w a} := by
        refine mem_closure_of_tendsto (f := fun r : ℝ =>
          (1 - r) • (Pi.single l 1 : Fin (k + 1) → ℝ) + r • fun _ => ((k : ℝ) + 1)⁻¹)
          (b := nhdsWithin 0 (Ioi 0)) ?_ ?_
        · refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
        · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
          have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
            ⟨fun _ => by positivity, by simp; field_simp⟩
          refine ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ l) he (by linarith [hr.2])
            hr.1.le (by ring), fun a => ?_⟩
          have hs : (0 : ℝ) ≤ (Pi.single l 1 : Fin (k + 1) → ℝ) a :=
            (single_mem_stdSimplex ℝ l).1 a
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) hs)
            (mul_pos hr.1 (by positivity))
      have : (∑ a, (Pi.single l 1 : Fin (k + 1) → ℝ) a • y a) i ∈ Icc (0 : ℝ) 1 :=
        closure_minimal (fun w hw => (hy w hw.1 hw.2).1.1 i) hc hsub
      rwa [Finset.sum_eq_single l (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
        (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, one_smul] at this
    refine markVolume_shell_pos (g := fun _ x r => shellCoord (shellPush δ r) x) (fun _ _ => rfl)
      (fun _ r _ => strictMono_shellCoord _) (fun _ r hr r' hr' hlt => ?_)
      (fun _ r hr r' hr' hlt => ?_) ht htt htb (fun w hw hw0 => (hy w hw hw0).1) hyc haff ?_ hne
    · show shellCoord (shellPush δ r') 0 < shellCoord (shellPush δ r) 0
      rw [shellCoord_zero (shellPush_mem h0.le _).1, shellCoord_zero (shellPush_mem h0.le _).1,
        shellPush_of_mem hr, shellPush_of_mem hr']
      exact mul_lt_mul_of_pos_left (by linarith) h0
    · show shellCoord (shellPush δ r) 1 < shellCoord (shellPush δ r') 1
      have hb : ∀ c, shellPush δ c ≤ 1 / 4 := fun c => (shellPush_mem h0.le c).2.trans h1
      rw [shellCoord_one (shellPush_mem h0.le _).1 (hb _),
        shellCoord_one (shellPush_mem h0.le _).1 (hb _), shellPush_of_mem hr, shellPush_of_mem hr']
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) h0]
    · set P := (Fin.snoc (fun l => (y l, t)) (y 0, t') : Fin (k + 2) → (Fin 3 → ℝ) × ℝ)
      set e : Fin (k + 2) → ℝ := fun _ => (((k + 1 : ℕ) : ℝ) + 1)⁻¹ with he
      have hmem : e ∈ stdSimplex ℝ (Fin (k + 2)) :=
        ⟨fun _ => by positivity, by simp [he]; field_simp; ring⟩
      show μ (∑ l, e l • shellMap δ (P l)) = _
      rw [← haff e hmem]
      set u : Fin (k + 1) → ℝ := fun l => e l.castSucc + if l = 0 then e (Fin.last _) else 0
      have hsum : ∑ l, e l • P l =
          (∑ l, u l • y l, (1 - e (Fin.last _)) * t + e (Fin.last _) * t') := by
        have h1' : ∑ l : Fin (k + 1), e l.castSucc = 1 - e (Fin.last _) := by
          have := hmem.2
          rw [Fin.sum_univ_castSucc] at this
          linarith
        rw [Fin.sum_univ_castSucc]
        simp only [P, Fin.snoc_castSucc, Fin.snoc_last]
        refine Prod.ext ?_ ?_
        · simp [u, add_smul, Finset.sum_add_distrib, ite_smul, Prod.fst_sum]
        · simp [Prod.snd_sum, ← Finset.sum_mul, h1']
      have hif : ∀ l : Fin (k + 1), (0 : ℝ) ≤ if l = 0 then e (Fin.last (k + 1)) else 0 :=
        fun l => by
        split_ifs
        · simp only [he]; positivity
        · exact le_refl _
      have hu : u ∈ stdSimplex ℝ (Fin (k + 1)) := by
        refine ⟨fun l => add_nonneg (hmem.1 l.castSucc) (hif l), ?_⟩
        have := hmem.2
        rw [Fin.sum_univ_castSucc] at this
        simpa [u, Finset.sum_add_distrib] using this
      have hu0 : ∀ l, 0 < u l := fun l => add_pos_of_pos_of_nonneg
        (by simp only [he]; positivity) (hif l)
      have hb : ∀ _ : Fin (k + 1), (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := fun _ => by positivity
      have hE : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
        ⟨fun _ => by positivity, by simp; field_simp⟩
      have hel : e (Fin.last (k + 1)) ∈ Icc (0 : ℝ) 1 :=
        mem_Icc_of_mem_stdSimplex hmem (Fin.last (k + 1))
      rw [hsum]
      refine (hflat _ (hy u hu hu0).1 _ ⟨?_, ?_⟩).trans ?_
      · nlinarith [hel.1, hel.2]
      · nlinarith [hel.1, hel.2]
      · exact hsteady.eq_of_hull (σ := s) (fun w hw hw0 =>
          ⟨(hy w hw hw0).1, Option.some_inj.1 (hy w hw hw0).2⟩)
          (fun w hw hw0 => hν.isVolume.ne_crease (fun v hv hv0 =>
            ⟨(hy v hv hv0).1, Option.some_inj.1 (hy v hv hv0).2⟩) hne hw hw0) hu hE hu0 hb

/-- The cylinder on a sphere is pictured in a shell that shows the sphere: its incoming end
inside, its outgoing end on the boundary of the cube. -/
theorem isPictured_cylinder_shell {ν : (Fin 3 → ℝ) → Mark D.Label}
    (ψ : N.complex.PictureIso cubeBoundary ν fun q => [cubeOutward q])
    (hν : IsTame cubeBoundary ν (fun q => [cubeOutward q]) 1) (hsteady : IsSteady cubeBoundary ν)
    {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) (hflat : ∀ p ∈ cubeBoundary, ∀ s ∈ Icc (0 : ℝ) 1,
      μ (shellMap δ (p, s)) = ν p)
    (hvol : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} (markLabel μ)
      (markVolume μ fun _ => [])) :
    (cylinder N).IsPictured {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} μ
      (fun x => shellMap δ ((ψ.toHomeomorph x).1, 0))
      fun x => shellMap δ ((ψ.toHomeomorph x).1, 1) := by
  obtain ⟨C, h⟩ := exists_shell_chart ψ hν hsteady h0 h1 hflat hvol
  refine ⟨C, fun x y hy => ?_, fun x y hy => ?_⟩
  · exact (h 0 (Nat.zero_le _) x y hy).trans (by simp)
  · exact (h 2 le_rfl x y hy).trans (by simp)

end Prebordism

end DefectTQFT

end
