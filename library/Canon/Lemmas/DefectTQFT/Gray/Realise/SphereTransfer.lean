/-
Morphisms between two spheres with the same picture.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.FramedFill
import Canon.Lemmas.DefectTQFT.Gray.Realise.PicturedBall
import Canon.Lemmas.SimplicialComplex.Barycentric

/-!
# Transfers between spheres

A transfer between two objects with charts on one picture of the boundary of the cube is a
morphism which, after any morphism in normal form, is pictured in the same way with the new chart
at the outgoing end. There is at most one, and between two spheres of the same two sequences
there is one: the collars of a common subdivision of the two.

## Main definitions and results

* `DefectTQFT.IsSphereTransfer`, `DefectTQFT.IsSphereTransfer.unique`.
* `DefectTQFT.exists_sphereTransfer_of_shell`: bordisms drawn in thin shells give a transfer.
* `DefectTQFT.exists_sphereTransfer`: any two spheres of two sequences have a transfer.
-/

open Set CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {D : DefectData.{u} 3} {M S S' S'' : DefectObj D}
  {ν : (Fin 3 → ℝ) → Mark D.Label}

/-- After every morphism in normal form that shows `ν` on the boundary, `g` gives the same normal
form with the outgoing end at `ψ'` in place of `ψ`. -/
def IsSphereTransfer (ν : (Fin 3 → ℝ) → Mark D.Label) (ψ : S.complex.Space → Fin 3 → ℝ)
    (ψ' : S'.complex.Space → Fin 3 → ℝ) (g : S ⟶ S') : Prop :=
  ∀ ⦃M : DefectObj D⦄ (f : M ⟶ S) (δ : ℝ) (Z : Set (Fin 3 → ℝ))
    (μ : (Fin 3 → ℝ) → Mark D.Label) (ρ : M.complex.Space → Fin 3 → ℝ),
    IsNormal f δ ψ Z μ ρ → EqOn μ ν cubeBoundary → IsNormal (f ≫ g) δ ψ' Z μ ρ

namespace IsSphereTransfer

variable {ψ : S.complex.Space → Fin 3 → ℝ} {ψ' : S'.complex.Space → Fin 3 → ℝ}
  {ψ'' : S''.complex.Space → Fin 3 → ℝ} {g : S ⟶ S'}

/-- The identity is a transfer. -/
theorem refl (ν : (Fin 3 → ℝ) → Mark D.Label) (ψ : S.complex.Space → Fin 3 → ℝ) :
    IsSphereTransfer ν ψ ψ (𝟙 S) := fun M f δ Z μ ρ h _ => by rwa [Category.comp_id]

/-- Transfers compose. -/
theorem trans (hg : IsSphereTransfer ν ψ ψ' g) {g' : S' ⟶ S''}
    (hg' : IsSphereTransfer ν ψ' ψ'' g') : IsSphereTransfer ν ψ ψ'' (g ≫ g') :=
  fun M f δ Z μ ρ h hb => by
    rw [← Category.assoc]
    exact hg' _ _ _ _ _ (hg f δ Z μ ρ h hb) hb

/-- Transfers carry normal forms along frames. -/
theorem isFrameNormal (hg : IsSphereTransfer ν ψ ψ' g) {f : M ⟶ S}
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ} {G : (Fin 3 → ℝ) → Mark D.Label}
    {R : Set (Fin 3 → ℝ)} {π : M.complex.Space → Fin 3 → ℝ}
    (h : IsFrameNormal f ψ ν F lo hi G R π) : IsFrameNormal (f ≫ g) ψ' ν F lo hi G R π := by
  obtain ⟨δ, hn⟩ := h.normal
  exact ⟨h.frame, ⟨δ, hg f _ _ _ _ hn h.boundary⟩, h.boundary⟩

/-- Once the identity has a normal form there is at most one transfer. -/
theorem unique (hg : IsSphereTransfer ν ψ ψ' g) {g' : S ⟶ S'}
    (hg' : IsSphereTransfer ν ψ ψ' g') {δ : ℝ} {Z : Set (Fin 3 → ℝ)}
    {μ : (Fin 3 → ℝ) → Mark D.Label} {ρ : S.complex.Space → Fin 3 → ℝ}
    (h : IsNormal (𝟙 S) δ ψ Z μ ρ) (hb : EqOn μ ν cubeBoundary) : g = g' := by
  simpa using (hg _ _ _ _ _ h hb).pictured.unique (hg' _ _ _ _ _ h hb).pictured

end IsSphereTransfer

/-- Flat pictures that agree on the boundary agree in the shell of their margin. -/
theorem IsFlat.eqOn_shell {α : Type*} {μ μ' : (Fin 3 → ℝ) → α} {δ : ℝ} (h : IsFlat δ μ)
    (h' : IsFlat δ μ') (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) (e : EqOn μ μ' cubeBoundary) :
    EqOn μ μ' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} := by
  rintro q ⟨hq, hd⟩
  obtain ⟨p, s, hp, hpd, -, rfl⟩ := exists_eq_shellMap h0 h1 hq hd
  rw [h.shellMap_eq h0.le h1 hp, h'.shellMap_eq h0.le h1 hp]
  exact e ⟨hp, (mem_cubeBoundary_iff.2 ⟨hp, hpd⟩).2⟩

/-- Bordisms drawn in all thin shells of a flat picture give a transfer: they are put outside
normal forms shrunk by their margins. -/
theorem exists_sphereTransfer_of_shell
    (ψ : S.complex.PictureIso cubeBoundary ν fun q => [cubeOutward q])
    (hν : IsTame cubeBoundary ν (fun q => [cubeOutward q]) 1) (hsteady : IsSteady cubeBoundary ν)
    {ψ' : S'.complex.Space → Fin 3 → ℝ} (hψ' : ∀ x, ψ' x ∈ cubeFrontier (Fin 3))
    {δ₀ : ℝ} {Z₀ : Set (Fin 3 → ℝ)} {μ₀ : (Fin 3 → ℝ) → Mark D.Label}
    {ρ₀ : S.complex.Space → Fin 3 → ℝ}
    (h₀ : IsNormal (𝟙 S) δ₀ (fun x => (ψ.toHomeomorph x).1) Z₀ μ₀ ρ₀)
    (hb₀ : EqOn μ₀ ν cubeBoundary)
    (hV : ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ V : DefectBordism S S', V.toPrebordism.IsPictured
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} μ₀
      (fun x => shellMap δ ((ψ.toHomeomorph x).1, 0)) ψ') :
    ∃ g : S ⟶ S', IsSphereTransfer ν (fun x => (ψ.toHomeomorph x).1) ψ' g := by
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
  -- a normal form shrunk twice, a cylinder and the bordism of the shell
  have step : ∀ {M : DefectObj D} (f : M ⟶ S) (δ : ℝ) (Z : Set (Fin 3 → ℝ))
      (μ : (Fin 3 → ℝ) → Mark D.Label) (ρ : M.complex.Space → Fin 3 → ℝ),
      IsNormal f δ (fun x => (ψ.toHomeomorph x).1) Z μ ρ → EqOn μ ν cubeBoundary → δ ≤ δ₀ →
      ∀ V : DefectBordism S S', V.toPrebordism.IsPictured
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} μ₀
        (fun x => shellMap δ ((ψ.toHomeomorph x).1, 0)) ψ' →
      IsPicturedHom (f ≫ V.toHom) Z μ ρ ψ' := by
    intro M f δ Z μ ρ hf hb hle V hpV
    obtain ⟨W, rfl, hW⟩ := hf.pictured
    set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ}
    have h0 := hf.margin_pos
    have h4 := hf.margin_le
    have hvol : ∀ {Y}, Y ⊆ Z → IsVolume Y (markLabel μ) (markVolume μ fun _ => []) :=
      fun hY => hf.isRegular.isTame.isVolume.mono hY
    have hBZ : B ⊆ Z := fun q hq => hf.mem_of_depth q hq.1 (hq.2.trans (by linarith))
    have hflat₀ := h₀.isDiagram.flat.mono h0.le hle h₀.margin_le
    obtain ⟨T, hT, hT', hTk⟩ := exists_axisMap (g := fun _ : Fin 3 => shellCoord δ)
      (fun _ => isPiecewiseAffine_shellCoord.comp
        (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const δ)))
      (fun _ => strictMono_shellCoord δ) fun _ => surjective_shellCoord δ
    obtain ⟨hcube, hfill⟩ := shellCoord_cube h0 h4 hTk
    have hTC : ∀ v ∈ C, T v ∈ C := fun v hv => (hcube v hv).1
    have hTshell : ∀ v, T v = shellMap δ (v, 0) := fun v =>
      funext fun i => by simp [shellMap, hTk, shellPush]
    have hfix : ∀ v ∈ C, 2 * δ ≤ cubeDepth v → T v = v := fun v _ hd => funext fun i => by
      have := hd.trans (cubeDepth_le v i)
      simp only [endDist, le_min_iff] at this
      rw [hTk]
      exact shellCoord_of_mem ⟨this.1, by linarith [this.2]⟩
    have keep : ∀ {Y}, Y ⊆ Z → KeepsMarks T Y μ μ := fun hY =>
      keepsMarks_axisMap hT hT' hTk (fun _ => strictMono_shellCoord δ) fun v hv => by
        rw [show T v = fun i => shellCoord δ (v i) from funext (hTk v)]
        exact hf.isDiagram.flat.apply_shellCoord h0.le le_rfl h4 (hf.mem_cube v (hY hv))
    have hTZ : T '' Z ⊆ Z := by
      rintro _ ⟨p, hp, rfl⟩
      have hpC := hf.mem_cube p hp
      by_cases hd : 2 * δ ≤ cubeDepth p
      · rwa [hfix p hpC hd]
      · refine hf.mem_of_depth _ (hTC p hpC) ?_
        by_contra hn
        refine hd ?_
        rw [← T.injective (hfix _ (hTC p hpC) (not_le.1 hn).le)]
        exact (not_le.1 hn).le
    have hunion : T '' Z ∪ B = Z := by
      refine subset_antisymm (union_subset hTZ hBZ) fun q hq => ?_
      rcases hfill.superset (hf.mem_cube q hq) with ⟨p, hp, rfl⟩ | hq'
      · refine .inl ⟨p, ?_, rfl⟩
        by_cases hd : 2 * δ ≤ cubeDepth p
        · rwa [hfix p hp hd] at hq
        · exact hf.mem_of_depth p hp (not_le.1 hd).le
      · exact .inr hq'
    have hTTZ : T '' (T '' Z) ⊆ Z := (image_mono hTZ).trans hTZ
    have hTBZ : T '' B ⊆ Z := (image_mono hBZ).trans hTZ
    -- the three pieces
    have hW' := ((hW.push (keep subset_rfl) rfl (hvol hTZ)).push (keep hTZ) rfl
      (hvol hTTZ)).congr_places (ρ₁ := ρ) (σ₁ := fun x => T (T (ψ.toHomeomorph x).1))
      (fun x => by
        rw [hfix _ (hf.depth_le x).1 (hf.depth_le x).2, hfix _ (hf.depth_le x).1 (hf.depth_le x).2])
      fun _ => rfl
    have hC := ((Prebordism.isPictured_cylinder_shell (μ := μ) ψ hν hsteady h0 h4
      (fun p hp s _ => (hf.isDiagram.flat.shellMap_eq h0.le h4 hp.1 s).trans (hb hp))
      (hvol hBZ)).push (keep hBZ) rfl (hvol hTBZ)).congr_places
      (ρ₁ := fun x => T (T (ψ.toHomeomorph x).1))
      (σ₁ := fun x => shellMap δ ((ψ.toHomeomorph x).1, 0))
      (fun x => congrArg T (hTshell _).symm)
      fun x => by rw [shellMap_one (ψ.toHomeomorph x).2.1, hTshell]
    have hV' := hpV.congr ((hflat₀.eqOn_shell hf.isDiagram.flat h0 h4)
      fun p hp => (hb₀ hp).trans (hb hp).symm) (hvol hBZ)
    have onto : ∀ v ∈ C, cubeDepth (T v) ≤ δ → ∃ x, (ψ.toHomeomorph x).1 = v := fun v hv hd => by
      obtain ⟨x, hx⟩ := ψ.toHomeomorph.surjective ⟨v, (hcube v hv).2.2.2 hd⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    have meet₁ : T '' (T '' Z) ∩ T '' B ⊆ range fun x => T (T (ψ.toHomeomorph x).1) := by
      rw [← image_inter T.injective]
      rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hd⟩, rfl⟩
      obtain ⟨x, hx⟩ := onto v (hf.mem_cube v hv) hd.2
      exact ⟨x, by simp [hx]⟩
    have meet₂ : T '' B ∩ B ⊆ range fun x => shellMap δ ((ψ.toHomeomorph x).1, 0) := by
      rintro _ ⟨⟨v, hv, rfl⟩, hd⟩
      obtain ⟨x, hx⟩ := onto v hv.1 hd.2
      exact ⟨x, by simp [hx, hTshell]⟩
    have far : Disjoint (T '' (T '' Z)) B := disjoint_left.2 fun q hq hq' => by
      obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hq
      have hb' := (hcube _ (hTC v (hf.mem_cube v hv))).2.2.2 hq'.2
      linarith [(hcube v (hf.mem_cube v hv)).2.1,
        (mem_cubeBoundary_iff.1 ⟨⟨fun i => (hb'.1 i).1, fun i => (hb'.1 i).2⟩, hb'.2⟩).2]
    have hcomp : (W.comp V).toPrebordism.IsPictured _ μ ρ ψ' :=
      Prebordism.IsDrawn.comp W.hasEnds V.hasEnds (hvol hTTZ) (hvol hTBZ) (hvol hBZ)
        hW' hC hV' meet₁ meet₂ far
    rw [← image_union, hunion, hunion] at hcomp
    exact ⟨W.comp V, rfl, hcomp⟩
  obtain ⟨V, hV₀⟩ := hV δ₀ h₀.margin_pos le_rfl
  refine ⟨V.toHom, fun M f δ Z μ ρ hf hb => ?_⟩
  refine ⟨hf.margin_pos, hf.margin_le, hf.mem_cube, hf.mem_of_depth, hf.isRegular, hf.isDiagram,
    hψ', hf.depth_le, ?_⟩
  set δ' := min δ δ₀
  have h' : 0 < δ' := lt_min hf.margin_pos h₀.margin_pos
  obtain ⟨V', hV'⟩ := hV δ' h' (min_le_right _ _)
  have e : V.toHom = V'.toHom := by
    simpa using (step _ _ _ _ _ h₀ hb₀ le_rfl V hV₀).unique
      (step _ _ _ _ _ (h₀.mono h' (min_le_right _ _)) hb₀ (min_le_right _ _) V' hV')
  rw [e]
  exact step _ _ _ _ _ (hf.mono h' (min_le_left _ _)) hb (min_le_right _ _) V' hV'

/-- Two families of weights on the vertices of two markings in a triangulation with the same
weighted point weigh every function alike. -/
theorem sum_smul_eq_of_evalAt_eq {N N' : DefectObj D} {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {g g' : ℕ → Fin 3 → ℝ} (hT : ∀ s ∈ N.complex.faces, s.image g ∈ T.faces)
    (hT' : ∀ s ∈ N'.complex.faces, s.image g' ∈ T.faces) (x : N.complex.Space)
    (y : N'.complex.Space) (h : evalAt N.complex g x = evalAt N'.complex g' y)
    (K : (Fin 3 → ℝ) → ℕ → ℝ) :
    ∑ v ∈ N.complex.support x.1, x.1 v • K (g v) =
      ∑ v ∈ N'.complex.support y.1, y.1 v • K (g' v) := by
  classical
  -- the barycentric coordinates
  have coords : ∀ {P : DefectObj D} {p : ℕ → Fin 3 → ℝ}, (∀ s ∈ P.complex.faces,
      s.image p ∈ T.faces) → ∀ z : P.complex.Space,
      (∑ v ∈ P.complex.support z.1, Finsupp.single (p v) (z.1 v)) ∈
        (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) T.toPreAbstractSimplicialComplex).space ∧
      Geometry.SimplicialComplex.weightedSum (Fin 3 → ℝ)
          (∑ v ∈ P.complex.support z.1, Finsupp.single (p v) (z.1 v)) =
        evalAt P.complex p z ∧
      Finsupp.linearCombination ℝ K
          (∑ v ∈ P.complex.support z.1, Finsupp.single (p v) (z.1 v)) =
        ∑ v ∈ P.complex.support z.1, z.1 v • K (p v) := by
    intro P p hP z
    refine ⟨(Geometry.SimplicialComplex.mem_space_onFinsupp _ _).2 ⟨_, hP _ z.2.2.2.1,
      fun i => ?_, ?_, fun i hi => ?_⟩, ?_, by simp⟩
    · rw [Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun v _ => ?_
      rw [Finsupp.single_apply]
      split_ifs
      exacts [z.2.1 v, le_rfl]
    · simp only [Finsupp.finsetSum_apply]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun v hv => ?_).trans
        (sum_eq_one P.complex z (Finset.filter_subset _ _) subset_rfl)
      rw [Finset.sum_eq_single_of_mem (p v) (Finset.mem_image_of_mem p hv) fun q _ hq =>
        Finsupp.single_eq_of_ne hq, Finsupp.single_eq_same]
    · rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun v hv => Finsupp.single_eq_of_ne fun e =>
        hi (e ▸ Finset.mem_image_of_mem p hv)
    · rw [map_sum, evalAt_eq_sum P.complex p z (Finset.filter_subset _ _) subset_rfl]
      exact Finset.sum_congr rfl fun v _ => Geometry.SimplicialComplex.weightedSum_single _ _
  obtain ⟨m, w, k⟩ := coords hT x
  obtain ⟨m', w', k'⟩ := coords hT' y
  rw [← k, ← k',
    Geometry.SimplicialComplex.injOn_weightedSum T m m' (w.trans (h.trans w'.symm))]

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- The identity on a sphere of two sequences has a normal form. -/
theorem exists_isNormal_id_sphere (hglyph : glyph.IsLineOrTurn) (X X' : StepSequence G f g)
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]) :
    ∃ (δ : ℝ) (Z : Set (Fin 3 → ℝ)) (μ : (Fin 3 → ℝ) → Mark D.Label)
      (ρ : S.complex.Space → Fin 3 → ℝ),
      IsNormal (𝟙 S) δ (fun x => (ψ.toHomeomorph x).1) Z μ ρ ∧
        EqOn μ (sphereMark glyph X X') cubeBoundary := by
  obtain ⟨c, hc, hc8, h⟩ := exists_isFrameNormal_id glyph hglyph X X'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (by linarith : c ≤ 1 / 4)
  have hn := h c hc le_rfl σ hσA hσ ψ
  obtain ⟨δ, hδ⟩ := hn.normal
  exact ⟨δ, _, _, _, hδ, hn.boundary⟩

/-- Between a sphere of two sequences and a subdivision of it there are transfers both ways. -/
theorem exists_sphereTransfer_subdivision (hglyph : glyph.IsLineOrTurn) {X X' : StepSequence G f g}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    (φ : S'.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    {gE : ℕ → ℕ → ℝ} (e : S'.complex.Space ≃ S.complex.Space)
    (he : ∀ x, (e x).1 = evalAt S'.complex gE x)
    (heψ : ∀ x, (ψ.toHomeomorph (e x)).1 = (φ.toHomeomorph x).1) :
    (∃ g : S' ⟶ S, IsSphereTransfer (sphereMark glyph X X')
      (fun x => (φ.toHomeomorph x).1) (fun x => (ψ.toHomeomorph x).1) g) ∧
    ∃ g : S ⟶ S', IsSphereTransfer (sphereMark glyph X X')
      (fun x => (ψ.toHomeomorph x).1) (fun x => (φ.toHomeomorph x).1) g := by
  have hν := isTame_sphereMark glyph hglyph X X'
  have hsteady := (isRegularPicture_sphereMark glyph hglyph X X').steady
  have front : ∀ {P : DefectObj D}
      (χ : P.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]) x,
      (χ.toHomeomorph x).1 ∈ cubeFrontier (Fin 3) :=
    fun χ x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (χ.toHomeomorph x).2
  -- a collar in a thin shell of a flat picture
  have cyl : ∀ {δ δ₀ : ℝ} {M : DefectObj D} {f : M ⟶ M} {Z : Set (Fin 3 → ℝ)}
      {μ : (Fin 3 → ℝ) → Mark D.Label} {ρ σ : M.complex.Space → Fin 3 → ℝ},
      IsNormal f δ₀ σ Z μ ρ → EqOn μ (sphereMark glyph X X') cubeBoundary → 0 < δ → δ ≤ δ₀ →
      IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} (markLabel μ)
        (markVolume μ fun _ => []) ∧
      ∀ {P : DefectObj D}
        (χ : P.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]),
        (Prebordism.cylinder P).IsPictured {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} μ
          (fun x => shellMap δ ((χ.toHomeomorph x).1, 0)) fun x => (χ.toHomeomorph x).1 := by
    intro δ δ₀ M f Z μ ρ σ h hb h0 hle
    have h4 : δ ≤ 1 / 4 := hle.trans h.margin_le
    have hvol : IsVolume {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ} (markLabel μ)
        (markVolume μ fun _ => []) :=
      h.isRegular.isTame.isVolume.mono fun q hq =>
        h.mem_of_depth q hq.1 (hq.2.trans (by linarith))
    refine ⟨hvol, fun χ => (Prebordism.isPictured_cylinder_shell χ hν hsteady h0 h4
      (fun p hp s _ => ((h.isDiagram.flat.mono h0.le hle h.margin_le).shellMap_eq h0.le h4 hp.1
        s).trans (hb hp)) hvol).congr_places (fun _ => rfl)
      fun x => shellMap_one (χ.toHomeomorph x).2.1⟩
  constructor
  · obtain ⟨δ₀, Z, μ, ρ, h, hb⟩ := exists_isNormal_id_sphere hglyph X X' φ
    refine exists_sphereTransfer_of_shell φ hν hsteady (front ψ) h hb fun δ h0 hle => ?_
    obtain ⟨hvol, hcyl⟩ := cyl h hb h0 hle
    exact exists_collar e he hvol (hcyl ψ) (hcyl φ) fun x => by rw [heψ]
  · obtain ⟨δ₀, Z, μ, ρ, h, hb⟩ := exists_isNormal_id_sphere hglyph X X' ψ
    refine exists_sphereTransfer_of_shell ψ hν hsteady (front φ) h hb fun δ h0 hle => ?_
    obtain ⟨hvol, hcyl⟩ := cyl h hb h0 hle
    exact exists_collar_out e he hvol (hcyl ψ) (hcyl φ) fun x => (heψ x).symm

/-- Any two spheres of the same two sequences have a transfer. -/
theorem exists_sphereTransfer (hglyph : glyph.IsLineOrFold) {X X' : StepSequence G f g}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    (ψ' : S'.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]) :
    ∃ t : S ⟶ S', IsSphereTransfer (sphereMark glyph X X')
      (fun x => (ψ.toHomeomorph x).1) (fun x => (ψ'.toHomeomorph x).1) t := by
  classical
  obtain ⟨α, c, hc, hsub⟩ := exists_subdividedSphere hglyph X X' ψ (B := Homeomorph.refl _)
    IsPiecewiseAffine.id
  obtain ⟨β, c', hc', hsub'⟩ := exists_subdividedSphere hglyph X X' ψ' (B := Homeomorph.refl _)
    IsPiecewiseAffine.id
  obtain ⟨K, hK, hKS⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 1
  obtain ⟨T, hfin, hspace, hconst⟩ := exists_subcomplex_of_isSemilinear (hc.map₂ hc' Prod.mk)
    isSemilinear_mem_cubeBoundary isCompact_cubeBoundary.isClosed K hK fun q hq => hKS ⟨fun i => by
      simpa using le_trans (by norm_num) (hq.1 i).1, fun i => by simpa using (hq.1 i).2⟩
  have hcov : Homeomorph.refl (Fin 3 → ℝ) '' cubeBoundary ⊆ T.space := by simp [hspace]
  obtain ⟨N₁, φ₁, g₁, gE₁, e₁, -, hf₁, -, he₁, heψ₁, hev₁⟩ := hsub T hfin hcov
    fun σ hσ w w' hw hw' h1 h1' => congrArg Prod.fst (hconst σ hσ w w' hw hw' h1 h1')
  obtain ⟨N₂, φ₂, g₂, gE₂, e₂, -, hf₂, -, he₂, heψ₂, hev₂⟩ := hsub' T hfin hcov
    fun σ hσ w w' hw hw' h1 h1' => congrArg Prod.snd (hconst σ hσ w w' hw hw' h1 h1')
  simp only [Homeomorph.refl_apply, id_eq] at hev₁ hev₂
  -- the first subdivision is one of the second sphere as well
  let L : (Fin 3 → ℝ) → ℕ → ℝ := fun p =>
    if h : p ∈ cubeBoundary then (ψ'.toHomeomorph.symm ⟨p, h⟩).1 else 0
  have hgE : ∀ v ∈ N₂.complex.vertices, gE₂ v = L (g₂ v) := fun v hv => by
    obtain ⟨y, hy⟩ : ∃ y : N₂.complex.Space, y.1 = (Pi.single v 1 : ℕ → ℝ) :=
      ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
        (fun j => by by_cases h : j = v <;> simp [h])
        (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
    have hp : g₂ v = (φ₂.toHomeomorph y).1 :=
      (evalAt_single_point g₂ y hy).symm.trans (hev₂ y)
    rw [← evalAt_single_point gE₂ y hy, ← he₂, hp]
    simp only [L]
    rw [dif_pos (φ₂.toHomeomorph y).2]
    exact congrArg Subtype.val (ψ'.toHomeomorph.eq_symm_apply.2 (Subtype.ext (heψ₂ y)))
  have hlin : ∀ x : N₁.complex.Space, (ψ'.toHomeomorph.symm (φ₁.toHomeomorph x)).1 =
      evalAt N₁.complex (fun v => L (g₁ v)) x := fun x => by
    obtain ⟨y, hy⟩ := φ₂.toHomeomorph.surjective (φ₁.toHomeomorph x)
    rw [evalAt_eq_sum N₁.complex _ x (s := N₁.complex.support x.1) (Finset.filter_subset _ _)
        subset_rfl,
      sum_smul_eq_of_evalAt_eq hf₁ hf₂ x y (by rw [hev₁, hev₂, hy]) L, ← hy,
      show φ₂.toHomeomorph y = ψ'.toHomeomorph (e₂ y) from Subtype.ext (heψ₂ y).symm,
      Homeomorph.symm_apply_apply, he₂,
      evalAt_eq_sum N₂.complex gE₂ y (s := N₂.complex.support y.1) (Finset.filter_subset _ _)
        subset_rfl]
    exact Finset.sum_congr rfl fun v hv => by rw [hgE v (mem_vertices_of_mem y.2.2.2.1 hv)]
  obtain ⟨-, t₁, ht₁⟩ :=
    exists_sphereTransfer_subdivision hglyph.isLineOrTurn ψ φ₁ e₁ he₁ heψ₁
  obtain ⟨⟨t₂, ht₂⟩, -⟩ := exists_sphereTransfer_subdivision hglyph.isLineOrTurn ψ' φ₁
    (φ₁.toHomeomorph.toEquiv.trans ψ'.toHomeomorph.symm.toEquiv) hlin fun x => by simp
  exact ⟨t₁ ≫ t₂, ht₁.trans ht₂⟩

end DefectTQFT

end
