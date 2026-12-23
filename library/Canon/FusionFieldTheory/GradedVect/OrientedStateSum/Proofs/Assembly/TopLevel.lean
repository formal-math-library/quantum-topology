/-
The top level of a tower at the middle of a seam.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LongSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.TopVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.EndLevel

/-!
# The top level of a tower at the middle of a seam

For a bordism in space onto the points below a tower, the surface of the top level of the two
chains of a small radius is moved to the middle of the seam: an isomorphism carries its vectors to
those of the seam, the long sides of the two chains become the lower and the upper cell of the
bordism, and the mappings of the end act on the vectors.

## Main results

* `FusionFieldTheory.exists_topLevel`: **the top level at the seam.**
-/

open CategoryTheory Module Opposite Simplicial Bundle MonoidalCategory BordismB HigherBord
  HigherCat HigherCat.NUpleSimplicialSpace FiniteGauge FiniteGauge.PrincipalBundleB Manifold3
  Set
open FusionFieldTheory.Handles.Tower (height levelIndex levelPlace planeCoords spaceCoords
  spaceCoords_planeCoords SlabMargins LevelChains)
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

open Stabilise

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {hΦ : IsStabilisingIso Φ}
  {D : NUpleSimplicialSpace.{0} 1} {G : Type} [Group G] {B : Type} [TopologicalSpace B]
  {C : Type*} [Category C] {one : C}

/-- A shifted path from another shift of the same surface is the first after the comparison of the
two shifts. -/
private theorem comparison_comp {A : Type*} [Category A] {q x y m z : A} (s' : q ≅ y) (s : q ≅ x)
    (P : q ⟶ m) (b : m ⟶ z) :
    (s'.symm ≪≫ s).hom ≫ (s.inv ≫ P) ≫ b = (s'.inv ≫ P) ≫ b := by
  simp

omit [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- The top level of the chains is the standard surface and the end of the bordism. -/
private theorem exists_topEnd {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
    {c : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam c η} (T : LevelChains φ φ' hΦ M)
    {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
    {Φ₁ : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΦ₁ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ₁) (hΦi : Function.Injective Φ₁)
    (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ₁ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ₁ w)
    (hΦr : range Φ₁ = {q | height g lam q ≤ 0})
    (hΦend : ∀ y, height g lam (Φ₁ (W.outEnd y)) = 0) :
    ∃ (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ Surface.StandardModel.carrier g)
      (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (T.S (levelPlace g g)).carrier),
      (∀ q, (σ₀ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) ∧
      range (T.Ψ (levelPlace g g)) = {q | height g lam q = 0} ∧
      L.orientation.Preserves (T.S (levelPlace g g)).orientation f ∧
      (∀ q, Φ₁ (W.outEnd (f.symm q)) = T.Ψ _ q) ∧
      ∀ z, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (T.coords (levelPlace g g)) z) := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => (M.lam_pos j).le
  have hΨr : range (T.Ψ (levelPlace g g)) = {q | height g lam q = 0} := by
    rw [T.range_eq, T.succ_eq, show levelPlace g g = Fin.last g from Fin.ext (min_self g), M.last]
  obtain ⟨f, hf, hfΨ⟩ := Handles.Tower.exists_endLevelDiffeo
    (Handles.Tower.contDiff_height hlam) M.fderiv_ne_zero hΦ₁ hΦi hΦd hΦo hΦr hΦend
    (T.smooth _) (T.injective _) (T.mfderiv_injective _) hΨr (T.positive _)
  have hcar : ∀ z, T.Ψ (levelPlace g g) z ∈ Surface.StandardModel.carrier g := fun z =>
    (Handles.height_eq_zero_iff hlam _).1 (hΨr.le (mem_range_self z))
  have hbij : Function.Bijective fun z => (⟨T.Ψ (levelPlace g g) z, hcar z⟩ :
      Surface.StandardModel.carrier g) :=
    ⟨fun a b h => T.injective _ (congrArg Subtype.val h), fun q => by
      obtain ⟨z, hz⟩ := hΨr.ge ((Handles.height_eq_zero_iff hlam _).2 q.2)
      exact ⟨z, Subtype.ext hz⟩⟩
  refine ⟨((T.smooth _).continuous.subtype_mk hcar).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbij), f, fun _ => rfl, hΨr, hf,
    fun q => ((hfΨ _).symm.trans (congrArg _ (f.apply_symm_apply q)) :), fun z => ?_⟩
  show Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
    (planeCoords ∘ T.Ψ (levelPlace g g)) z)
  rw [mfderiv_comp z planeCoords.mdifferentiableAt ((T.smooth _).mdifferentiable (by simp) z),
    planeCoords.mfderiv_eq]
  exact (Function.LeftInverse.injective (g := spaceCoords) spaceCoords_planeCoords).comp
    (T.mfderiv_injective _ z)

/-- **The top level at the seam.** See the module's doc. -/
theorem exists_topLevel
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (Z : closedCells 2 (n := 1) (oriented E') ⟶ D) (Λ : hoCat D ⥤ C)
    (v : ∀ c, one ⟶ Λ.obj (hoCat.mk ((colourlessObj B (stabilisedObj hΦ Z)).app (op ⦋0⦌) c)))
    (hv : IsPathNatural B (stabilisedObj hΦ Z) Λ v)
    (W₀ : PrincipalBundleB G B) [Nonempty W₀.TotalSpace]
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (i : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (unitObject (oriented E') (seamUnit E' 0))) ≅ one)
    -- the middle of the seam
    {L : ClosedOrientedManifold 2} {r : ℕ} {eL : C(L.carrier, (Fin r → ℝ) × (Fin 2 → ℝ))}
    {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {gL : L.carrier → X'} {AL : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gL y)}
    {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (h : IsPlanarSeam Φ φ φ' L.orientation eL p gL AL m τ)
    (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
    (lower : (ClosedOrientedManifold.empty 2 ⟶ L) →
      (hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)))
    (hlower : ∀ f, IsLowerCell (x := surfaceObj m hm) φ' eL gL AL f (lower f))
    {W : BordismB (ClosedOrientedManifold.empty 2) L}
    {bW : hoCat.mk (surfaceObj m hm) ⟶ hoCat.mk (unitObject (oriented E') (seamUnit E' 2))}
    (hbW : IsUpperCell (x := surfaceObj m hm) φ' eL gL AL (Hom.mk W.reverse) bW)
    -- the tower and the bordism in space
    {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η : ℝ}
    (M : SlabMargins σ lam c η)
    {Φ₁ : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΦ₁ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ₁) (hΦi : Function.Injective Φ₁)
    (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ₁ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ₁ w)
    (hΦr : range Φ₁ = smoothHandlebody g)
    (hΦend : ∀ y, Φ₁ (W.outEnd y) ∈ Surface.StandardModel.carrier g)
    (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hF₀ : ∀ z, ∃ y : PositiveFrame φ', ∀ a,
      (⟨(F₀ z).proj, (F₀ z).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec a⟩) :
    ∃ ρ > 0, ∀ T : LevelChains φ φ' hΦ M, T.F₀ = F₀ → T.ε ≤ ρ →
      ∃ (σ₀ : (T.S (levelPlace g g)).carrier ≃ₜ Surface.StandardModel.carrier g)
        (γ : (T.S (levelPlace g g)).carrier ≃ₜ L.carrier)
        (P : hoCat.mk (T.x (levelIndex g g)) ≅ hoCat.mk (surfaceObj m hm)),
        (∀ q, (σ₀ q : EuclideanSpace ℝ (Fin 3)) = T.Ψ _ q) ∧
        (∀ q, Φ₁ (W.outEnd (γ q)) = T.Ψ _ q) ∧
        (∀ K, T.vec Z Λ v W₀ hW₀ (levelPlace g g) K ≫ (hoCat.map Z ⋙ Λ).map P.hom =
          surfaceVector hΦ Z h.hasUnitFaces_planar rfl
            (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
            Λ v W₀ hW₀ (fun y => exists_chart_fin (S := L.carrier) y) h.1.2.1 h.2.1.2
            (classPullback (γ.symm : C(L.carrier, (T.S (levelPlace g g)).carrier)) K)) ∧
        (∃ α, IsIso α ∧
          T.a 0 (levelIndex g g) (Fin.zero_le _) ≫ P.hom = α ≫ lower (Hom.mk W)) ∧
        (∃ α, IsIso α ∧ ((T.sh' (levelPlace g g)).symm ≪≫ T.sh (levelPlace g g)).hom ≫ P.hom ≫
          bW = T.a' _ _ (Fin.le_last (levelIndex g g).rev) ≫ α) ∧
        ∀ (f : ClosedOrientedManifold.empty 2 ⟶ L) (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
          (hψ : L.orientation.Preserves L.orientation ψ),
          ∃ U : (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)) ⟶
              (hoCat.map Z ⋙ Λ).obj (hoCat.mk (surfaceObj m hm)),
            (∀ K, surfaceVector hΦ Z h.hasUnitFaces_planar rfl
                  (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
                  Λ v W₀ hW₀ (fun y => exists_chart_fin (S := L.carrier) y) h.1.2.1 h.2.1.2 K ≫ U =
              surfaceVector hΦ Z h.hasUnitFaces_planar rfl
                (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) (asIso (shiftHom hΦ h hm))
                Λ v W₀ hW₀ (fun y => exists_chart_fin (S := L.carrier) y) h.1.2.1 h.2.1.2
                (classPullback (ContinuousMap.mk ψ.symm ψ.symm.continuous) K)) ∧
            i.inv ≫ (hoCat.map Z ⋙ Λ).map
                (lower (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom)) =
              (i.inv ≫ (hoCat.map Z ⋙ Λ).map (lower f)) ≫ U := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => (M.lam_pos j).le
  have hT := Handles.Tower.contDiff_height (g := g) hlam
  have hK := Handles.Tower.isCompact_height_le hlam η
  have hreg := M.fderiv_ne_zero
  have hΦr' : range Φ₁ = {q | height g lam q ≤ 0} := hΦr.trans
    (Set.ext fun q => (Handles.Tower.height_le_zero_iff hlam q).symm)
  have hΦend' : ∀ y, height g lam (Φ₁ (W.outEnd y)) = 0 := fun y =>
    (Handles.height_eq_zero_iff hlam _).2 (hΦend y)
  have heven : ∀ q, height g lam (Handles.Tower.reflectZ q) = height g lam q :=
    Handles.Tower.height_reflectZ g lam
  choose ρ₁ hρ₁ hlow using exists_shiftedPath_comp_lowerCell hφ' hΦ hframe h hm
    (hlower (Hom.mk W)) hT M.eta_pos hK M.region hreg hΦ₁ hΦi hΦd hΦo hΦr' hΦend' F₀ hF₀
  choose ρ₂ hρ₂ hup using exists_shiftedPath_comp_upperCell hφ' hΦ hframe h hm hbW hT heven
    M.eta_pos hK M.region hreg hΦ₁ hΦi hΦd hΦo hΦr' hΦend' F₀ hF₀
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun T hTF hTε => ?_⟩
  subst hTF
  have hl : levelPlace g g = Fin.last g := Fin.ext (min_self g)
  choose σ₀ f hσ₀Ψ hΨr hf hfΨ hdS using exists_topEnd T hΦ₁ hΦi hΦd hΦo hΦr' hΦend'
  choose γA AA hγA hAA hposA hmemA using T.structured (levelPlace g g)
  obtain ⟨P₀, σm, hσm, hσ₀, hσ₁, R, Hm, gH, AH, hP₀, hG, -, hH, hHi, hbtw, -, hH₀, hH₁, hgH,
      hAH, hpos, hP₀v, hT₀⟩ :=
    exists_topVectors hφ hφ' hΦ hframe Z Λ v hv W₀ hW₀
      (fun y => exists_chart_fin (S := (T.S (levelPlace g g)).carrier) y)
      (fun y => exists_chart_fin (S := L.carrier) y) (eS := T.coords _) (T.p_faces _)
      (T.stabilise _) (T.surface _).hasUnitFaces (planeCoords.contMDiff.comp (T.smooth _))
      (T.injective_coords _) hdS (T.between _) (T.support_eq _) hγA AA hAA hposA hmemA
      (T.sh _) h hm f.symm (preserves_symm f hf) i lower hlower
  refine ⟨σ₀, f.symm.toHomeomorph, P₀, hσ₀Ψ, hfΨ, hP₀v, ?_, ?_, hT₀⟩
  · -- the long side of the chain
    have key : ∀ j : Fin (g + 2), j = Fin.last (g + 1) →
        ∀ (sS : hoCat.mk (surfaceObj (T.q (levelPlace g g)) (T.surface _).hasUnitFaces) ≅
          hoCat.mk (T.x j)),
        Handles.Tower.IsLevelShift φ' (T.S (levelPlace g g)).orientation (height g lam) (T.ts j)
          T.ε (T.Ψ _) (fun z => planeCoords (T.Ψ (levelPlace g g) z)) sS →
        ∃ α, IsIso α ∧ T.a 0 j (Fin.zero_le _) ≫ shiftedPathHom hΦ (T.p_faces _)
          h.hasUnitFaces_planar (T.stabilise _) rfl (T.surface _).hasUnitFaces
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σm hσm sS
          (asIso (shiftHom hΦ h hm)) hσ₀ hσ₁ = α ≫ lower (Hom.mk W) := by
      rintro j rfl sS hsS
      exact hlow T.pos (hTε.trans (min_le_left _ _)) T.ts_last
        (by linarith [T.gap (Fin.last g), T.mono (Fin.zero_le (Fin.last g).castSucc),
          (congrArg T.ts (Fin.succ_last g)).trans T.ts_last])
        (fun z hz => T.below z (by rw [M.last]; linarith)) _ T.t_intervals T.t_graph
        (fun _ _ => rfl) T.t_faces (T.a_eq 0 (Fin.last _) (Fin.zero_le _))
        (T.smooth _) (T.injective _) (T.mfderiv_injective _) hΨr (T.positive _) (T.p_faces _)
        (T.stabilise _) f.symm (preserves_symm f hf)
        hfΨ
        hsS hσm hσ₀ hσ₁ hG hH hHi hbtw hH₀ hH₁ hgH hAH hpos
    rw [hP₀]
    exact key (levelPlace g g).succ (congrArg Fin.succ hl) (T.sh (levelPlace g g))
      (T.shift (levelPlace g g))
  · -- the long side of the reversed chain
    have key : ∀ j : Fin (g + 2), j = 0 →
        ∀ (sS : hoCat.mk (surfaceObj (T.q (levelPlace g g)) (T.surface _).hasUnitFaces) ≅
          hoCat.mk (T.y j)),
        Handles.Tower.IsLevelShift φ' (T.S (levelPlace g g)).orientation
          (fun q => -height g lam q) (-T.ts j.rev) T.ε (Handles.Tower.reflectZ ∘ T.Ψ _)
          (fun z => planeCoords (T.Ψ (levelPlace g g) z)) sS →
        ∃ α, IsIso α ∧ shiftedPathHom hΦ (T.p_faces _)
          h.hasUnitFaces_planar (T.stabilise _) rfl (T.surface _).hasUnitFaces
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σm hσm sS
          (asIso (shiftHom hΦ h hm)) hσ₀ hσ₁ ≫ bW = T.a' j _ (Fin.le_last _) ≫ α := by
      rintro j rfl sS hsS
      have e0 : -T.ts (Fin.rev (0 : Fin (g + 2))) = 0 := by
        rw [Fin.rev_zero, T.ts_last, neg_zero]
      exact hup T.pos (hTε.trans (min_le_right _ _)) e0
        (by
          rw [Fin.rev_last]
          linarith [T.gap (Fin.last g), T.mono (Fin.zero_le (Fin.last g).castSucc),
            (congrArg T.ts (Fin.succ_last g)).trans T.ts_last])
        (fun z hz => by rw [Fin.rev_last]; linarith [T.below z (by rw [M.last]; linarith)])
        _ T.t'_intervals T.t'_graph (fun _ _ => rfl) T.t'_faces
        (T.a'_eq 0 (Fin.last _) (Fin.zero_le _))
        (T.smooth _) (T.injective _) (T.mfderiv_injective _) hΨr (T.positive _) (T.p_faces _)
        (T.stabilise _) f.symm (preserves_symm f hf)
        hfΨ
        hsS hσm hσ₀ hσ₁ hG hH hHi hbtw hH₀ hH₁ hgH hAH hpos
    have hj : (levelPlace g g).succ.rev = 0 := by rw [hl, Fin.succ_last, Fin.rev_last]
    obtain ⟨α, hα, heq⟩ := key (levelPlace g g).succ.rev hj (T.sh' (levelPlace g g))
      (T.shift' (levelPlace g g))
    refine ⟨α, hα, Eq.trans ?_ heq⟩
    rw [hP₀]
    exact comparison_comp _ _ _ _

end FusionFieldTheory
