/-
Closed balls with a given picture.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellCube
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal
import Canon.Lemmas.DefectTQFT.Gray.Realise.BallFrames
import Canon.Lemmas.DefectTQFT.Gray.Realise.BoundarySubdivision
import Canon.Lemmas.DefectTQFT.Gray.Realise.Collar
import Canon.Lemmas.DefectTQFT.Gray.Realise.ProductModel

/-!
# Closed balls with a given picture

A bent semilinear picture on a box with local models inside, which near the boundary shows a
sphere along a collar frame, is a bordism from nothing to that sphere: triangulate it less two
collars on a subdivision of the sphere, then glue the collar that undoes the subdivision.

## Main results

* `DefectTQFT.exists_pictured_ball`.
-/

open Set Filter Topology CategoryTheory

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

/-- The cylinder on nothing is pictured in nothing. -/
theorem isPictured_cylinder_empty {D : DefectData.{u} 3} (μ : (Fin 3 → ℝ) → Mark D.Label)
    (ρ σ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    (Prebordism.cylinder (DefectObj.empty D)).IsPictured ∅ μ ρ σ := by
  have : IsEmpty (Prebordism.cylinder (DefectObj.empty D)).complex.Space := ⟨fun x => by
    have := x.2.2.2.1
    simp [Prebordism.cylinder, Prebordism.prism, Prebordism.prismLabel, DefectObj.empty,
      StratifiedComplex.faces, StratifiedComplex.empty] at this⟩
  refine ⟨{ toHomeomorph := ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology,
              continuous_of_discreteTopology⟩
            isPL := fun x => isEmptyElim x
            isPL_symm := fun y => absurd y.2 (Set.notMem_empty _)
            labelAt_eq := fun x => isEmptyElim x
            pos := fun s σ k hs p hsT _ _ _ _ => ?_ },
    fun _ y _ => isEmptyElim y, fun _ y _ => isEmptyElim y⟩
  exact absurd hsT.mem_faces (by
    simp [Prebordism.cylinder, Prebordism.prism, Prebordism.prismLabel, DefectObj.empty,
      StratifiedComplex.faces, StratifiedComplex.empty])

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {N : DefectObj D}

/-- A bent semilinear picture on a box with local models inside and the sphere along a collar
frame is a ball with that sphere as its end, whatever the chart of the sphere. -/
theorem exists_pictured_ball (hglyph : glyph.IsLineOrFold) {X X' : StepSequence G f g}
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    {size : Fin 3 → ℝ} {μ ν : (Fin 3 → ℝ) → Mark D.Label} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {δ : ℝ} (hF : IsCollarFrame (sphereMark glyph X X') size μ F δ ν)
    (hμ : IsBentPicture μ (boxWithHoles size [])) (hsemi : IsSemilinear μ)
    (hmodel : ∀ p, boxWithHoles size [] ∈ 𝓝 p → HasLocalModel μ p)
    (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    ∃ W : DefectBordism (DefectObj.empty D) N,
      W.toPrebordism.IsPictured (boxWithHoles size []) μ ρ
        fun x => F (ψ.toHomeomorph x).1 := by
  classical
  have hline : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  set C : Set (Fin 3 → ℝ) := {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} with hC
  have hbox : boxWithHoles size [] = F '' C := by
    rw [show C = Icc 0 1 by ext q; simp [hC, Pi.le_def, forall_and], hF.image_cube]
    ext q; simp [boxWithHoles, Pi.le_def, forall_and]
  rw [hbox] at hμ hmodel ⊢
  have hFB : ∀ {S : Set (Fin 3 → ℝ)}, S ⊆ C →
      IsVolume (F '' S) (markLabel μ) (markVolume μ fun _ => []) := fun hS =>
    hμ.isTame.isVolume.mono (image_mono hS)
  -- the shells
  set d := δ / 2 with hd
  have hd₀ : 0 < d := half_pos hF.pos
  have hdδ : d ≤ δ := by linarith [hF.pos]
  have hδ₄ : δ ≤ 1 / 4 := by linarith [hF.le]
  have hd₄ : d ≤ 1 / 4 := hdδ.trans hδ₄
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ d} with hB
  set B₂ : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ 2 * δ} with hB₂
  obtain ⟨K, hK, hK', hKk⟩ := exists_axisMap (g := fun _ : Fin 3 => shellCoord d)
    (fun _ => isPiecewiseAffine_shellCoord.comp
      (IsPiecewiseAffine.id.prodMk (IsPiecewiseAffine.const d)))
    (fun _ => strictMono_shellCoord d) fun _ => surjective_shellCoord d
  obtain ⟨hcube, hfill⟩ := shellCoord_cube hd₀ hd₄ hKk
  have hKC : ∀ v ∈ C, K v ∈ C := fun v hv => (hcube v hv).1
  have hBC : B ⊆ C := fun q hq => hq.1
  have hBB : B ⊆ B₂ := fun q hq => ⟨hq.1, hq.2.trans (by linarith)⟩
  have hKB : K '' B ⊆ B₂ := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hKC v hv.1, (hcube v hv.1).2.2.1.trans (by linarith [hv.2])⟩
  have keepK : ∀ {S : Set (Fin 3 → ℝ)}, S ⊆ C → KeepsMarks K S ν ν := fun hS =>
    keepsMarks_axisMap hK hK' hKk (fun _ => strictMono_shellCoord d) fun v hv => by
      rw [show K v = fun i => shellCoord d (v i) from funext (hKk v)]
      exact IsFlat.apply_shellCoord hF.flat hd₀.le hdδ hδ₄ (hS hv)
  have hbd : ∀ p ∈ cubeBoundary, ∀ s ∈ Icc (0 : ℝ) 1,
      ν (shellMap d (p, s)) = sphereMark glyph X X' p := fun p hp s _ => by
    rw [← hF.eqOn hp]
    have hc := shellPush_mem hd₀.le s
    exact IsFlat.apply_shellCoord hF.flat hc.1 (hc.2.trans hdδ) hδ₄ hp.1
  have hcyl : ∀ {M : DefectObj D}
      (φ : M.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]),
      (Prebordism.cylinder M).IsPictured B ν (fun x => K (φ.toHomeomorph x).1)
        fun x => (φ.toHomeomorph x).1 := fun φ =>
    (Prebordism.isPictured_cylinder_shell φ (isTame_sphereMark glyph hline X X')
      (isRegularPicture_sphereMark glyph hline X X').steady hd₀ hd₄ hbd
      (hF.volume.mono hBB)).congr_places
      (fun x => funext fun i => by simp [shellMap, hKk, shellPush])
      fun x => shellMap_one (φ.toHomeomorph x).2.1
  have keepF : ∀ {S : Set (Fin 3 → ℝ)}, S ⊆ B₂ → KeepsMarks F S ν μ := fun hS => hF.keeps.mono hS
  have hvolν : ∀ {S : Set (Fin 3 → ℝ)}, S ⊆ B₂ →
      IsVolume S (markLabel ν) (markVolume ν fun _ => []) := fun hS => hF.volume.mono hS
  -- a subdivision of the sphere seated two pushes deep
  set H := (K.trans K).trans F with hH
  have hHs : IsPiecewiseAffine H.symm :=
    (hK'.comp hK').comp hF.keeps.isPiecewiseAffine_symm
  obtain ⟨α, c, hc, hsub⟩ := exists_subdividedSphere hglyph X X' ψ hHs
  set I := H '' C with hI
  have hIC : I = F '' (K '' (K '' C)) := by simp only [hI, hH, image_image]; rfl
  have hIbox : I ⊆ F '' C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨K (K v), hKC _ (hKC v hv), rfl⟩
  have hmem : IsSemilinear fun r => r ∈ I := by
    have hcoord : ∀ i, IsSemilinear fun r : Fin 3 → ℝ => H.symm r i ∈ Icc (0 : ℝ) 1 := fun i =>
      ((IsPiecewiseAffine.const (E := Fin 3 → ℝ) (0 : ℝ)).isSemilinear_le (hHs.apply i)).and
        ((hHs.apply i).isSemilinear_le (IsPiecewiseAffine.const 1))
    have h3 := (hcoord 0).and ((hcoord 1).and (hcoord 2))
    simp only [hI, H.image_eq_preimage_symm, mem_preimage, hC, mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    exact h3
  have hCc : IsCompact C := by
    rw [show C = Icc 0 1 by ext q; simp [hC, Pi.le_def, forall_and]]
    exact isCompact_Icc
  obtain ⟨R, hR⟩ := (hCc.image H.continuous).isBounded.subset_closedBall 0
  obtain ⟨T₀, hT₀, hT₀s⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 R
  obtain ⟨T, hT, hTI, hconst⟩ := exists_subcomplex_of_isSemilinear (hsemi.map₂ hc Prod.mk) hmem
    (hCc.image H.continuous).isClosed T₀ hT₀ fun q hq => hT₀s <| by
      have h := mem_closedBall_zero_iff.1 (hR hq)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        linarith [abs_le.1 ((Real.norm_eq_abs (q i)).symm.trans_le ((norm_le_pi_norm q i).trans h)),
          le_abs_self R, neg_abs_le R]
  have hHb : H '' cubeBoundary ⊆ T.space := hTI ▸ image_mono fun q hq => hq.1
  obtain ⟨N', φ, gN, gE, e, hgN, hfaces, honto, he, heψ, hevg⟩ := hsub T hT hHb
    fun σ hσ w w' hw hw' h1 h1' => congrArg Prod.snd (hconst σ hσ w w' hw hw' h1 h1')
  -- the middle shell and the inner one
  have hmid := ((hcyl φ).push (keepK hBC) rfl (hvolν hKB)).push (keepF hKB) rfl (hFB (hKB.trans
    fun q hq => hq.1))
  have hI' : I ⊆ F '' C := hIbox
  have hKKB : K '' (K '' B) ⊆ C := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hKC _ (hKC v hv.1)
  have hKKB₂ : K '' (K '' B) ⊆ B₂ := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨hKC _ (hKC v hv.1), (hcube _ (hKC v hv.1)).2.2.1.trans
      (by linarith [(hcube v hv.1).2.2.1, hv.2])⟩
  have hnear : ∀ v ∈ cubeBoundary, ∀ᶠ r in 𝓝 (H v), r ∈ I ↔ r ∈ F '' (K '' (K '' B)) := by
    intro v hv
    have hd0 : cubeDepth v = 0 :=
      (mem_cubeBoundary_iff.1 ⟨⟨fun i => (hv.1 i).1, fun i => (hv.1 i).2⟩, hv.2⟩).2
    have : ∀ᶠ r in 𝓝 (H v), cubeDepth (H.symm r) < d :=
      ((isPiecewiseAffine_cubeDepth.continuous.comp H.symm.continuous).continuousAt).eventually_lt
        continuousAt_const (by simp [hd0, hd₀])
    filter_upwards [this] with r hr
    rw [hIC]
    refine ⟨fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, e⟩ => ⟨_, ⟨_, ⟨u, ⟨hu, ?_⟩, rfl⟩, rfl⟩, e⟩,
      fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, e⟩ => ⟨_, ⟨_, ⟨u, hu.1, rfl⟩, rfl⟩, e⟩⟩
    rw [← e, show F (K (K u)) = H u from rfl, H.symm_apply_apply] at hr
    exact hr.le
  -- the triangulated middle
  obtain ⟨W₁, hW₁⟩ := exists_bordism_of_picture (M := DefectObj.empty D) (N := N') hμ hI' T hT hTI
    (fun σ hσ w w' hw hw' h1 h1' =>
      congrArg (fun z => z.1.stratum) (hconst σ hσ w w' hw hw' h1 h1'))
    (gM := fun _ => 0) (gN := gN)
    (fun v hv => by simp [DefectObj.empty, StratifiedComplex.vertices, StratifiedComplex.faces,
      StratifiedComplex.empty] at hv) hgN
    (fun s hs => by simp [DefectObj.empty, StratifiedComplex.faces, StratifiedComplex.empty] at hs)
    hfaces (disjoint_left.2 fun p ⟨v, hv, _⟩ => by
      simp [DefectObj.empty, StratifiedComplex.vertices, StratifiedComplex.faces,
        StratifiedComplex.empty] at hv)
    ⟨∅, fun _ => 0, isPictured_cylinder_empty μ _ _, fun x => isEmpty_empty.elim x⟩
    ⟨F '' (K '' (K '' B)), fun x => F (K (K (K (φ.toHomeomorph x).1))),
      ((((hcyl φ).push (keepK hBC) rfl (hvolν hKB)).push (keepK (hKB.trans fun q hq => hq.1)) rfl
        (hvolν hKKB₂)).push (keepF hKKB₂) rfl (hFB hKKB)).congr_places (fun _ => rfl)
          fun x => (hevg x).symm,
      fun x => hevg x ▸ hnear _ (φ.toHomeomorph x).2⟩
    (fun p hp _ hpN => by
      have hpI : p ∈ I := hTI ▸ T.convexHull_subset_space hp (subset_convexHull ℝ _ (by simp))
      have hpb : p ∉ H '' cubeBoundary := fun hb => hpN (honto p hp hb)
      obtain ⟨v, hv, rfl⟩ := hpI
      have hint : C ∈ 𝓝 v := by
        have hCI : C = univ.pi fun _ => Icc (0 : ℝ) 1 := by ext q; simp [hC, Pi.le_def, forall_and]
        rw [hCI]
        refine set_pi_mem_nhds finite_univ fun i _ => Icc_mem_nhds ?_ ?_ <;>
          refine lt_of_le_of_ne (by first | exact (hv i).1 | exact (hv i).2) fun e => hpb ?_
        · exact mem_image_of_mem H ⟨hv, i, .inl e.symm⟩
        · exact mem_image_of_mem H ⟨hv, i, .inr e⟩
      have hIn : I ∈ 𝓝 (H v) := H.isOpenMap.image_mem_nhds hint
      obtain ⟨Q, Y, μ', C', w, qw, h1, h2, hY, h3, h4⟩ :=
        hmodel (H v) (mem_of_superset hIn hI')
      exact ⟨Q, Y, μ', C', w, qw, h1, h2, by
        filter_upwards [hIn, hY] with r hr hr' using iff_of_true hr hr', h3, h4⟩)
  -- the outer collar
  obtain ⟨W₂, hW₂⟩ := exists_collar e he (hFB hBC) ((hcyl ψ).push (keepF hBB) rfl (hFB hBC))
    ((hcyl φ).push (keepF hBB) rfl (hFB hBC))
    fun x => congrArg (fun q => F (K q)) (heψ x).symm
  have meet₁ : I ∩ F '' (K '' B) ⊆ range fun x => F (K (K (φ.toHomeomorph x).1)) := by
    rw [hIC, ← image_inter F.injective, ← image_inter K.injective]
    rintro _ ⟨_, ⟨_, ⟨⟨v, hv, rfl⟩, hv'⟩, rfl⟩, rfl⟩
    obtain ⟨x, hx⟩ := φ.toHomeomorph.surjective ⟨v, (hcube v hv).2.2.2 hv'.2⟩
    exact ⟨x, by simp [hx]⟩
  have meet₂ : F '' (K '' B) ∩ F '' B ⊆ range fun x => F (K (φ.toHomeomorph x).1) := by
    rw [← image_inter F.injective]
    rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hv'⟩, rfl⟩
    obtain ⟨x, hx⟩ := φ.toHomeomorph.surjective ⟨v, (hcube v hv.1).2.2.2 hv'.2⟩
    exact ⟨x, by simp [hx]⟩
  have apart : Disjoint I (F '' B) := disjoint_left.2 fun q hq hq' => by
    rw [hIC] at hq
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, e⟩ := hq
    obtain ⟨u, hu, rfl⟩ := hq'
    obtain rfl := F.injective e
    have hb := (hcube _ (hKC v hv)).2.2.2 hu.2
    linarith [(hcube v hv).2.1, (mem_cubeBoundary_iff.1
      ⟨⟨fun i => (hb.1 i).1, fun i => (hb.1 i).2⟩, hb.2⟩).2]
  have hunion : I ∪ F '' (K '' B) ∪ F '' B = F '' C := by
    rw [hIC, ← image_union, ← image_union, ← image_union, hfill, hfill]
  have h : (W₁.comp W₂).toPrebordism.IsPictured (F '' C) μ ρ fun x => F (ψ.toHomeomorph x).1 :=
    hunion ▸ (Prebordism.IsDrawn.comp W₁.hasEnds W₂.hasEnds (hμ.isTame.isVolume.mono hI')
      (hFB (hKB.trans fun q hq => hq.1)) (hFB hBC)
      (hW₁.congr_places (fun x => isEmpty_empty.elim x) fun x => hevg x)
      hmid hW₂ meet₁ meet₂ apart :
      (W₁.comp W₂).toPrebordism.IsPictured _ μ ρ fun x => F (ψ.toHomeomorph x).1)
  exact ⟨W₁.comp W₂, h⟩

end DefectTQFT

end
