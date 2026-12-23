/-
Foams and maps of motions that are carried from a diagram and fix the outside of a disc.
-/
import Canon.Lemmas.FloerLinks.SmallMove.InsideMove
import Canon.Lemmas.FloerLinks.SmallMove.IsotopyMap

/-!
# Carried motions inside a disc

A bijection of the plane followed by a fan motion, both fixing what is off the interior of a disc,
has trace foams with one piece inside for all webs with the same segments there; an isotopy
between two diagrams carried from a third has a map when its traces have the maps of the
renamings.

## Main results

* `FloerLinks.InnerMoves.exists_carriedFoam`: the foams.
* `FloerLinks.InnerMoves.exists_isTracingMap_of_carried`: the map.
-/

noncomputable section

open Set AffineMap GlFoam GlFoam.Triangulation FoamCat

namespace FloerLinks.InnerMoves

open SmallMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D : DrawnDiagram}

/-- **One bound for all carried completions of what is in a disc.**  A bijection of the plane,
affine on the segments, and a fan motion, which both fix what is off the interior of the disc and
move the ends inside little enough, have a trace foam between the two images of a web that is walls
outside and the moved straight piece inside, for every web with these segments inside and at most
two segments at a point of the rim. -/
theorem exists_carriedFoam {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    {S : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℕ)} (hS : S.Finite) :
    ∃ η > 0, ∀ (Γ Δ₀ Δ₁ : PlaneWeb) (π : ℝ × ℝ ≃ ℝ × ℝ) (ψ : PlaneIsotopy),
      IsClearOutside U Γ → innerSegments U Γ ⊆ S →
      (∀ p ∈ U, p ∉ interior U → ∀ e : Fin 3 → Fin Γ.numEdges, Function.Injective e →
        ¬∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) →
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) →
      (∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
        π (lineMap (Γ.tail e) (Γ.head e) s) = lineMap (π (Γ.tail e)) (π (Γ.head e)) s) →
      (∀ e, MovesAsFan ψ (π (Γ.tail e)) (π (Γ.head e)) (ψ.toFun 1 (π (Γ.tail e)))
        (ψ.toFun 1 (π (Γ.head e)))) →
      (∀ x ∉ interior U, π x = x ∧ ∀ z, ψ.toFun z x = x) →
      (∀ e v, Γ.tail e ∈ U → Γ.head e ∈ U → v = Γ.tail e ∨ v = Γ.head e →
        ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η) →
      ∀ (h₀ : PlaneWeb.IsRenaming π Γ Δ₀)
        (h₁ : PlaneWeb.IsRenaming (π.trans (ψ.toFun 1).toEquiv) Γ Δ₁),
      ∃ W : FoamBetween Δ₀ Δ₁, IsTraceFoam ψ W ∧ IsWallsOutside U W ∧
        localPieces U W = (fun q => (trackMap π ψ ∘ q.1, q.2)) ''
          localPieces U (IsSubdivision.refl Γ).downFoam ∧
        ∀ (N : ℕ) (hΓ : IsDualWeb N Γ) (hΔ₀ : IsDualWeb N Δ₀) (hΔ₁ : IsDualWeb N Δ₁),
          (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ₀ h₀).toLinearMap =
            (renameEquiv hΓ hΔ₁ h₁).toLinearMap.comp
              ((IsSubdivision.refl Γ).stateSpaceEquiv (N := N) (k := ℤ)).toLinearMap := by
  obtain ⟨η, hη, hfoam⟩ := exists_movedFoam_of_segments (hS.image fun u => (u.1, u.2.1))
  refine ⟨η, hη,
    fun Γ Δ₀ Δ₁ π ψ hclear hsub hrim hlow hhigh hπ hfan hfix hsmall h₀ h₁ => ?_⟩
  -- a point with three segments has all of them inside, or all standing still
  have hturn : ∀ (p : ℝ × ℝ) (e : Fin 3 → Fin Γ.numEdges), Function.Injective e →
      (∀ a, p = Γ.tail (e a) ∨ p = Γ.head (e a)) →
      (∀ a, (Γ.tail (e a), Γ.head (e a)) ∈ (fun u => (u.1, u.2.1)) '' S ∧
          ∀ v, v = Γ.tail (e a) ∨ v = Γ.head (e a) →
            ‖π v - v‖ < η ∧ ‖ψ.toFun 1 (π v) - v‖ < η) ∨
        ∀ a v, v = Γ.tail (e a) ∨ v = Γ.head (e a) → π v = v ∧ ψ.toFun 1 v = v := by
    intro p e he hp
    by_cases hp' : p ∈ interior U
    · refine .inl fun a => ?_
      obtain ⟨ht, hh⟩ := (hclear (e a)).resolve_right fun h => Set.eq_empty_iff_forall_notMem.1
        h.1 p ⟨(hp a).elim (fun q => q ▸ left_mem_segment ℝ _ _)
          (fun q => q ▸ right_mem_segment ℝ _ _), hp'⟩
      exact ⟨⟨_, hsub ⟨_, ht, hh, rfl⟩, rfl⟩, fun v => hsmall _ v ht hh⟩
    · refine .inr fun a v hv => ?_
      have hpU : p ∉ U := fun h => hrim p h hp' e he hp
      obtain ⟨hemp, -⟩ := (hclear (e a)).resolve_left fun h =>
        hpU ((hp a).elim (fun q => q ▸ h.1) fun q => q ▸ h.2)
      have hvU : v ∉ interior U := fun hv' =>
        Set.eq_empty_iff_forall_notMem.1 hemp v ⟨by
          rcases hv with rfl | rfl
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _], hv'⟩
      exact ⟨(hfix v hvU).1, (hfix v hvU).2 1⟩
  obtain ⟨W, hW, ⟨σ, hσ⟩, hmap⟩ := hfoam Γ Δ₀ Δ₁ π ψ hlow hhigh hπ hfan hturn h₀ h₁
  have hmem : ∀ v : (ℝ × ℝ) × ℝ, (trackMap π ψ v).1 ∈ U ↔ v.1 ∈ U := fun v =>
    mem_iff_of_fixes (g := fun x => ψ.toFun v.2 (π x)) ((ψ.toFun v.2).injective.comp π.injective)
      (fun x hx => by show ψ.toFun v.2 (π x) = x; rw [(hfix x hx).1, (hfix x hx).2 v.2]) v.1
  obtain ⟨hwalls, -⟩ := isWallsOutside_downFoam hU hclear
  -- the segments that leave the disc stand still
  have houter : outerSegments U Γ ⊆ outerSegments U Δ₀ := by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨hemp, -⟩ := (hclear e).resolve_left fun h => he.elim (· h.1) (· h.2)
    obtain ⟨e', ht, hh, -⟩ := h₀.exists_image e
    rw [(hfix _ fun h => Set.eq_empty_iff_forall_notMem.1 hemp _
      ⟨left_mem_segment ℝ _ _, h⟩).1] at ht
    rw [(hfix _ fun h => Set.eq_empty_iff_forall_notMem.1 hemp _
      ⟨right_mem_segment ℝ _ _, h⟩).1] at hh
    exact ⟨e', by rwa [ht, hh], by rw [ht, hh]⟩
  refine ⟨W, hW, ⟨fun t ht => ?_, ?_⟩, ?_, fun N hΓ hΔ₀ hΔ₁ => hmap N hΓ hΔ₀ hΔ₁⟩
  · obtain ⟨t, rfl⟩ := σ.surjective t
    obtain ⟨i, hi⟩ := ht
    rw [(hσ t).1] at hi ⊢
    have hout := hwalls t ⟨i, mt (hmem _).2 hi⟩
    have hstill : trackMap π ψ ∘ (IsSubdivision.refl Γ).downFoam.vertex t =
        (IsSubdivision.refl Γ).downFoam.vertex t := funext fun k => by
      obtain ⟨⟨-, hk⟩, -⟩ := hout (subset_convexHull ℝ _ (mem_range_self k))
      refine Prod.ext ?_ rfl
      show ψ.toFun _ (π _) = _
      rw [(hfix _ hk).1, (hfix _ hk).2]
    rw [hstill]
    exact hout.trans (prod_mono (sdiff_subset_sdiff_left
      (biUnion_subset_biUnion_left houter)) subset_rfl)
  · rintro ⟨x, z⟩ ⟨⟨hx, hx'⟩, hz⟩
    rw [hW.2]
    exact ⟨hz, x, hx, (hfix x fun h => hx' (interior_subset h)).2 z⟩
  · ext q
    constructor
    · rintro ⟨t, r, hall, h₁, h₂⟩
      obtain ⟨t, rfl⟩ := σ.surjective t
      rw [(hσ t).1] at hall h₁
      refine ⟨(fun i => (IsSubdivision.refl Γ).downFoam.vertex t (i + r), _),
        ⟨t, r, fun i => (hmem _).1 (hall i), rfl, rfl⟩, Prod.ext h₁.symm ?_⟩
      exact ((hσ t).2.symm.trans h₂.symm)
    · rintro ⟨q, ⟨t, r, hall, h₁, h₂⟩, rfl⟩
      refine ⟨σ t, r, fun i => ?_, ?_, h₂.trans (hσ t).2.symm⟩
      · rw [(hσ t).1]
        exact (hmem _).2 (hall i)
      · show trackMap π ψ ∘ q.1 = _
        rw [(hσ t).1, h₁]
        rfl

set_option maxHeartbeats 400000 in
-- the maps of the state spaces are long terms
/-- **Maps of carried diagrams.**  If an isotopy takes one of two diagrams carried from `D` to
the other, affinely on plain segments, and its traces on the resolutions have the maps of the
renamings, it has a map. -/
theorem exists_isTracingMap_of_carried {D₁ D₂ : DrawnDiagram} {π : ℝ × ℝ ≃ ℝ × ℝ}
    {ψ : PlaneIsotopy} {ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges}
    {σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges}
    {σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings} (hD : D.IsUncoloured) (hD₁ : D₁.IsUncoloured)
    (hD₂ : D₂.IsUncoloured) (N : ℕ) (h₁ : IsCarrying π ε₁ σ₁)
    (h₂ : IsCarrying (π.trans (ψ.toFun 1).toEquiv) ε₂ σ₂)
    (hline : ∀ e, D.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
      ψ.toFun 1 (lineMap (D₁.tail (ε₁ e)) (D₁.head (ε₁ e)) u) =
        lineMap (D₂.tail (ε₂ e)) (D₂.head (ε₂ e)) u)
    (hfoam : ∀ r : D.State, ∃ W : FoamBetween (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r))
      (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r)), IsTraceFoam ψ W ∧
      ∀ (M : ℕ) (hΓ : IsDualWeb M (D.resolution r))
        (hΔ₁ : IsDualWeb M (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r)))
        (hΔ₂ : IsDualWeb M (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r))),
        (StateSpace.foamMap M ℤ W).comp
            (renameEquiv hΓ hΔ₁ (h₁.isRenaming_resolution hD hD₁ r)).toLinearMap =
          (renameEquiv hΓ hΔ₂ (h₂.isRenaming_resolution hD hD₂ r)).toLinearMap.comp
            ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := M) (k := ℤ)).toLinearMap) :
    ∃ F : GradedChainMap N D₁ D₂ 0, IsTracingMap ψ (σ₁.symm.trans σ₂) F := by
  classical
  have h := IsCarrying.between h₁ h₂ hD hD₁
  have hcarry : CarriesDiagram D₁ D₂ ψ (σ₁.symm.trans σ₂) :=
    carriesDiagram_of_plain h fun e he u hu => by
      obtain ⟨e, rfl⟩ := ε₁.surjective e
      simpa using hline e ((h₁.isPlain_iff e).1 he) u hu
  let φ := fun r : D.State => (h₁.resolutionEquiv hD hD₁ N r).symm ≪≫ₗ
    (IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) ≪≫ₗ
      h₂.resolutionEquiv hD hD₂ N r
  have htrace : ∀ r, ∃ W : FoamBetween (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r))
      (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r)),
      IsTraceFoam ψ W ∧ StateSpace.foamMap N ℤ W = (φ r).toLinearMap := by
    intro r
    obtain ⟨W, hW, hmap⟩ := hfoam r
    refine ⟨W, hW, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun (hmap N (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₁ N _) (DrawnDiagram.isDualWeb_resolution D₂ N _))
      ((h₁.resolutionEquiv hD hD₁ N r).symm x)
    change StateSpace.foamMap N ℤ W
      (h₁.resolutionEquiv hD hD₁ N r ((h₁.resolutionEquiv hD hD₁ N r).symm x)) = _ at this
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  have hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (hs : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ
        (D₂.stepFoam ((h₂.codeMatch.isStepAt_iff hD hD₂ c r r').2 hs))).comp (φ r).toLinearMap =
      (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ
        (D₁.stepFoam ((h₁.codeMatch.isStepAt_iff hD hD₁ c r r').2 hs))) := by
    intro c r r' hs
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (h₁.resolutionEquiv hD hD₁ N r).surjective x
    have a₁ := LinearMap.congr_fun (h₁.foamMap_stepFoam_resolutionEquiv hD hD₁ N c r r' hs) x
    have a₂ := LinearMap.congr_fun (h₂.foamMap_stepFoam_resolutionEquiv hD hD₂ N c r r' hs)
      ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) x)
    have a₀ := LinearMap.congr_fun (FoamCat.foamMap_stepFoam_comm hD N
      (IsSubdivision.refl (D.resolution r)) (IsSubdivision.refl (D.resolution r')) rfl Iff.rfl
      hs hs) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at a₀ a₁ a₂
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, a₁]
    rw [a₂, a₀]
  have hpart : ∀ r j, (StateSpace.part N ℤ
      (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r)) j).map
        ((φ r).toLinearMap.restrictScalars ℤ) =
      StateSpace.part N ℤ (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r)) j := by
    intro r j
    set s := (IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) with hs
    rw [← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₁ N _) (h₁.isRenaming_resolution hD hD₁ r) j,
      ← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₂ N _) (h₂.isRenaming_resolution hD hD₂ r) j]
    refine Submodule.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨s x, ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv_mem_part_iff x j).2 hx,
        ?_⟩
      show h₂.resolutionEquiv hD hD₂ N r (s x) = φ r (h₁.resolutionEquiv hD hD₁ N r x)
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨h₁.resolutionEquiv hD hD₁ N r (s.symm x), ⟨s.symm x,
        ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv_mem_part_iff (s.symm x) j).1
          (by rw [← hs, s.apply_symm_apply]; exact hx), rfl⟩, ?_⟩
      show φ r (h₁.resolutionEquiv hD hD₁ N r (s.symm x)) = h₂.resolutionEquiv hD hD₂ N r x
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← hs,
        s.apply_symm_apply]
  exact exists_isTracingMap_of_matches h₁.codeMatch h₂.codeMatch h.codeMatch
    (fun c => congrArg σ₂ (σ₁.symm_apply_apply c)) hD hD₁ hD₂ ψ hcarry φ htrace hstep hpart

end FloerLinks.InnerMoves
