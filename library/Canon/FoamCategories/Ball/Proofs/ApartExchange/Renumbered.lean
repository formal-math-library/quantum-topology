/-
Renumbering maps as renamings of state spaces.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Moved.Traces
import Canon.Lemmas.FloerLinks.OneLine.Seams
import Canon.Lemmas.FloerLinks.Reidemeister.Retarget
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionBack
import Canon.Lemmas.FloerLinks.Sweep.Components
import Canon.Lemmas.FloerLinks.TraceMatching.Composites
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap
import Canon.FoamCategories.Ball.Proofs.ApartInterchange

/-!
# Renumbering maps as renamings

A resolution and the renumbered one have the same segments, and the map of the constant isotopy
between them is, up to the sign, the renaming of the state spaces.  So a renumbering map has such
a map in the other direction as inverse, and pieces between renumbered resolutions are pieces
between the resolutions themselves.

## Main results

* `FloerLinks.LocalMaps.component_renumber`, `FloerLinks.LocalMaps.component_unnumber`: the
  components of the two maps.
* `FloerLinks.LocalMaps.homMk_eq_unnumber`: the inverse class.
* `FloerLinks.LocalMaps.exists_pieces_renumber`: pieces between the resolutions themselves.
-/

noncomputable section

open CategoryTheory FoamCat GlFoam Set

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- A trace of the resting plane between webs with the same segments is their renaming. -/
theorem foamMap_eq_renameEquiv {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}
    {W : FoamBetween (D.resolution r) (D'.resolution r')}
    (hW : IsTraceFoam PlaneIsotopy.refl W)
    (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) (D.resolution r) (D'.resolution r')) :
    StateSpace.foamMap N ℤ W = (renameEquiv (D.isDualWeb_resolution N r)
      (D'.isDualWeb_resolution N r') h).toLinearMap := by
  obtain ⟨W₀, hW₀, hid⟩ := exists_traceFoam_refl (D.resolution r)
  have h₀ := SmallMove.isRenaming_refl (D.resolution r)
  have htr : IsTraceFoam PlaneIsotopy.refl (Retarget.retarget W₀ h₀ h) := hW₀
  rw [TraceMatching.foamMap_eq hW htr (sameEnds_self hW),
    Retarget.foamMap_retarget W₀ h₀ h (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N r)
      (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N r'), hid N ℤ, LinearMap.id_comp]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply]
  refine congrArg _ ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  exact (LinearMap.congr_fun (SmallMove.renameEquiv_refl _ h₀) x).symm

variable {D : DrawnDiagram} (σ : Equiv.Perm (Fin D.numCrossings)) (hD : D.IsUncoloured)

/-- A choice read off through a renumbering is the renumbered choice. -/
theorem eq_renumberState {r : D.State} {r' : (renumber D σ).State}
    (h : ∀ c, (r c : ℕ) = r' (σ c)) : r' = renumberState σ hD r :=
  funext fun c' => by
    obtain ⟨c, rfl⟩ := σ.surjective c'
    exact Fin.ext ((h c).symm.trans
      ((renumberMatch D σ).val_stateEquiv hD (uncoloured_renumber σ hD) r c).symm)

/-- The renumbered choice at a renumbered crossing. -/
theorem val_renumberState (r : D.State) (c : Fin D.numCrossings) :
    (renumberState σ hD r (σ c) : ℕ) = r c :=
  (renumberMatch D σ).val_stateEquiv hD (uncoloured_renumber σ hD) r c

/-- A resolution and the renumbered one have the same segments. -/
theorem isRenaming_renumber (r : D.State) :
    PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) (D.resolution r)
      ((renumber D σ).resolution (renumberState σ hD r)) :=
  Retarget.isRenaming_refl (fun e => by
      obtain ⟨e', rfl⟩ := parentEdge_surjective σ hD r e
      exact ⟨e', parentEdge_ends σ hD r e'⟩)
    fun e' => ⟨_, parentEdge_ends σ hD r e'⟩

/-- The renaming of the state space of a resolution into that of the renumbered one. -/
def renumberEquiv (N : ℕ) (r : D.State) : StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
    StateSpace N ℤ ((renumber D σ).resolution (renumberState σ hD r)) :=
  renameEquiv (D.isDualWeb_resolution N r) ((renumber D σ).isDualWeb_resolution N _)
    (isRenaming_renumber σ hD r)

include hD in
/-- The resting plane and the inverse renumbering have a chain map. -/
theorem exists_isTracingMap_unnumber (N : ℕ) :
    ∃ v : GradedChainMap N (renumber D σ) D 0,
      IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v := by
  suffices key : ∀ (X : DrawnDiagram) (π : Equiv.Perm (Fin X.numCrossings)) (Y : DrawnDiagram)
      (h : renumber X π = Y) (τ : Fin X.numCrossings ≃ Fin Y.numCrossings),
      (∀ c, (τ c : ℕ) = π c) → X.IsUncoloured →
      ∃ F : GradedChainMap N X Y 0, IsTracingMap PlaneIsotopy.refl τ F by
    refine key (renumber D σ) σ.symm D ?_ σ.symm (fun _ => rfl) hD
    cases D
    simp [renumber]
  intro X π Y h τ hτ hX
  subst h
  rw [show τ = π from Equiv.ext fun c => Fin.ext (hτ c)]
  exact exists_isTracingMap_renumber π hX N

variable {σ hD}

/-- **The components of a renumbering map.** -/
theorem component_renumber {u : GradedChainMap N D (renumber D σ) 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u) (r : D.State) :
    u.component r (renumberState σ hD r) =
      renumberSign (D' := renumber D σ) σ r • (renumberEquiv σ hD N r).toLinearMap := by
  obtain ⟨W, hW, e⟩ := (hu.2.2.2 r _).2 fun c => (val_renumberState σ hD r c).symm
  rw [e, foamMap_eq_renameEquiv hW (isRenaming_renumber σ hD r)]
  rfl

/-- A renumbering map joins a choice to the renumbered one alone. -/
theorem component_renumber_of_ne {u : GradedChainMap N D (renumber D σ) 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u) {r : D.State}
    {r' : (renumber D σ).State} (h : r' ≠ renumberState σ hD r) : u.component r r' = 0 :=
  (hu.2.2.2 r r').1 (by_contra fun hc => h (eq_renumberState σ hD (not_exists_not.1 hc)))

/-- **The components of the map back.** -/
theorem component_unnumber {v : GradedChainMap N (renumber D σ) D 0}
    (hv : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v) (r : D.State) :
    v.component (renumberState σ hD r) r =
      renumberSign (D' := renumber D σ) σ r • (renumberEquiv σ hD N r).symm.toLinearMap := by
  obtain ⟨W, hW, e⟩ := (hv.2.2.2 (renumberState σ hD r) r).2 fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    rw [Equiv.symm_apply_apply, val_renumberState]
  rw [e, show renumberSign (D := renumber D σ) (D' := D) σ.symm (renumberState σ hD r) =
      renumberSign (D' := renumber D σ) σ r from
      FloerLinks.renumberSign_symm hD (uncoloured_renumber σ hD) (renumberMatch D σ) r,
    foamMap_eq_renameEquiv hW (isRenaming_renumber σ hD r).symm]
  rfl

/-- The map back joins a renumbered choice to the choice alone. -/
theorem component_unnumber_of_ne {v : GradedChainMap N (renumber D σ) D 0}
    (hv : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v)
    {r : D.State} {r' : (renumber D σ).State} (h : r' ≠ renumberState σ hD r) :
    v.component r' r = 0 := by
  refine (hv.2.2.2 r' r).1 (by_contra fun hc => h (eq_renumberState σ hD fun c => ?_))
  have := not_exists_not.1 hc (σ c)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- The sign of a renumbering squares to one. -/
theorem renumberSign_mul_self {D' : DrawnDiagram} (τ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : D.State) : renumberSign τ r * renumberSign τ r = 1 := by
  rw [renumberSign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- A map followed by a renumbering. -/
theorem component_compose_renumber {C : DrawnDiagram} {d : ℤ} (f : GradedChainMap N C D d)
    {u : GradedChainMap N D (renumber D σ) 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u) (r : C.State)
    (a : D.State) :
    (FoamKom.compose f u).component r (renumberState σ hD a) =
      (u.component a (renumberState σ hD a)).comp (f.component r a) := by
  classical
  rw [Window.component_compose]
  refine Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h
  rw [component_renumber_of_ne hu
    (fun h => hb (((renumberMatch D σ).stateEquiv hD (uncoloured_renumber σ hD)).injective h).symm),
    LinearMap.zero_comp]

/-- A renumbering followed by a map. -/
theorem component_renumber_compose {C : DrawnDiagram} {d : ℤ}
    {u : GradedChainMap N D (renumber D σ) 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u)
    (g : GradedChainMap N (renumber D σ) C d) (a : D.State) (c : C.State) :
    (FoamKom.compose u g).component a c =
      (g.component (renumberState σ hD a) c).comp (u.component a (renumberState σ hD a)) := by
  classical
  rw [Window.component_compose]
  refine Finset.sum_eq_single _ (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h
  rw [component_renumber_of_ne hu hb, LinearMap.comp_zero]

/-- A map followed by the map back. -/
theorem component_compose_unnumber {C : DrawnDiagram} {d : ℤ}
    (g : GradedChainMap N C (renumber D σ) d) {v : GradedChainMap N (renumber D σ) D 0}
    (hv : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v) (r : C.State)
    (a : D.State) :
    (FoamKom.compose g v).component r a =
      (v.component (renumberState σ hD a) a).comp (g.component r (renumberState σ hD a)) := by
  classical
  rw [Window.component_compose]
  refine Finset.sum_eq_single _ (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h
  rw [component_unnumber_of_ne hv hb, LinearMap.zero_comp]

/-- At each choice a renumbering and the map back compose to the identity. -/
theorem comp_component_unnumber {u : GradedChainMap N D (renumber D σ) 0}
    {v : GradedChainMap N (renumber D σ) D 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u)
    (hv : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v) (r : D.State) :
    (v.component (renumberState σ hD r) r).comp (u.component r (renumberState σ hD r)) =
      LinearMap.id := by
  rw [component_unnumber hv r, component_renumber hu r, TraceMatching.zsmul_comp_zsmul,
    renumberSign_mul_self, one_smul]
  exact LinearMap.ext fun x => (renumberEquiv σ hD N r).symm_apply_apply x

/-- A renumbering and the map back compose to the identity, component by component. -/
theorem component_compose_unnumber_self {u : GradedChainMap N D (renumber D σ) 0}
    {v : GradedChainMap N (renumber D σ) D 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u)
    (hv : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v) (r r' : D.State) :
    (FoamKom.compose u v).component r r' = (FoamKom.identity N D).component r r' := by
  classical
  have hD : D.IsUncoloured := hu.1
  rw [component_renumber_compose (hD := hD) hu v r r', Window.component_identity r r']
  rcases eq_or_ne r r' with rfl | hne
  · rw [dif_pos rfl]
    exact comp_component_unnumber hu hv r
  · rw [dif_neg hne, component_unnumber_of_ne (hD := hD) hv fun h => hne
      (((renumberMatch D σ).stateEquiv hD (uncoloured_renumber σ hD)).injective h),
      LinearMap.zero_comp]

/-- **The inverse class of a renumbering map** is that of the map back. -/
theorem homMk_eq_unnumber {u : GradedChainMap N D (renumber D σ) 0}
    {v v' : GradedChainMap N (renumber D σ) D 0}
    (hu : IsTracingMap (D := D) (D' := renumber D σ) PlaneIsotopy.refl σ u)
    (hv' : IsTracingMap (D := renumber D σ) (D' := D) PlaneIsotopy.refl σ.symm v')
    (huv : u.IsHomotopyInverse v) :
    FoamKom.homMk (X := (⟨renumber D σ⟩ : FoamKom N)) (Y := ⟨D⟩) v = FoamKom.homMk v' := by
  obtain ⟨-, hvu⟩ :=
    FoamKom.homMk_comp_of_isHomotopyInverse (X := (⟨D⟩ : FoamKom N)) (Y := ⟨renumber D σ⟩) huv
  have hone : FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨renumber D σ⟩) u ≫
      FoamKom.homMk (X := (⟨renumber D σ⟩ : FoamKom N)) (Y := ⟨D⟩) v' =
        𝟙 (⟨D⟩ : FoamKom N) :=
    (FoamKom.homMk_compose (X := (⟨D⟩ : FoamKom N)) (Y := ⟨renumber D σ⟩) (Z := ⟨D⟩) u v').symm
      |>.trans (FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq (add_zero 0) fun i =>
        Sweep.component_ext (component_compose_unnumber_self hu hv') i))
  exact (Category.comp_id _).symm.trans <| (congrArg (_ ≫ ·) hone.symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hvu).trans (Category.id_comp _)

/-- Webs with the same segments meet a rim in arcs alike. -/
theorem isArcEnd_of_renumber {U : Set (ℝ × ℝ)} {Γ Δ : PlaneWeb}
    (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ) (hΔ : OneLine.IsArcEnd U Δ) :
    OneLine.IsArcEnd U Γ := by
  choose f hft hfh hfth using h.exists_image
  simp only [Equiv.refl_apply] at hft hfh
  have hf : Function.Bijective f := ⟨fun a b e => Γ.eq_of_ends (by rw [← hft, ← hfh, e, hft, hfh]),
    fun e' => by
      obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
      exact ⟨e, Δ.eq_of_ends (by rw [hft, hfh, ht, hh]; rfl)⟩⟩
  refine ⟨fun e => ?_, fun p hp hpi hv => hΔ.not_isVertex p hp hpi ?_⟩
  · rw [← hft, ← hfh]
    exact hΔ.clear (f e)
  · unfold PlaneWeb.IsVertex at hv ⊢
    refine (Finset.card_bij' (fun e _ => f e) (fun e' _ => (Equiv.ofBijective f hf).symm e')
      (fun e he => ?_) (fun e' he' => ?_) (fun e _ => ?_) (fun e' _ => ?_)).symm.trans hv
    · simpa [hft, hfh] using he
    · obtain ⟨e, rfl⟩ := hf.2 e'
      simpa [hft, hfh] using he'
    · exact (Equiv.ofBijective f hf).symm_apply_apply e
    · exact (Equiv.ofBijective f hf).apply_symm_apply e'

/-- Webs with the same segments have the same ones leaving a set. -/
theorem outerSegments_of_renumber {U : Set (ℝ × ℝ)} {Γ Δ : PlaneWeb}
    (h : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ) :
    outerSegments U Γ = outerSegments U Δ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨e', ht, hh, -⟩ := h.exists_image e
    rw [Equiv.refl_apply] at ht hh
    exact ⟨e', by rwa [ht, hh], by rw [ht, hh]⟩
  · rintro _ ⟨e', he, rfl⟩
    obtain ⟨e, ht, hh, -⟩ := h.exists_preimage e'
    rw [Equiv.refl_apply] at ht hh
    exact ⟨e, by rwa [← ht, ← hh], by rw [ht, hh]⟩

/-- A foam between renamed webs acts as the retargeted one. -/
theorem foamMap_comp_renameEquiv_retarget {Γ Γ' Δ Δ' : PlaneWeb} (hΓ : IsDualWeb N Γ)
    (hΓ' : IsDualWeb N Γ') (hΔ : IsDualWeb N Δ) (hΔ' : IsDualWeb N Δ')
    (h₀ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ Δ)
    (h₁ : PlaneWeb.IsRenaming (Equiv.refl (ℝ × ℝ)) Γ' Δ') (W : FoamBetween Δ Δ') :
    (StateSpace.foamMap N ℤ W).comp (renameEquiv hΓ hΔ h₀).toLinearMap =
      (renameEquiv hΓ' hΔ' h₁).toLinearMap.comp
        (StateSpace.foamMap N ℤ (Retarget.retarget W h₀.symm h₁.symm)) :=
  foamMap_comp_renameEquiv hΓ hΓ' hΔ hΔ' h₀ h₁ (Retarget.retarget W h₀.symm h₁.symm) W
    (Retarget.isRenamed_refl _)

/-- A foam between renumbered resolutions acts as the one between the resolutions. -/
theorem foamMap_comp_renumberEquiv {D' : DrawnDiagram} {τ : Equiv.Perm (Fin D'.numCrossings)}
    {hD' : D'.IsUncoloured} (r : D.State) (r' : D'.State)
    (W : FoamBetween ((renumber D σ).resolution (renumberState σ hD r))
      ((renumber D' τ).resolution (renumberState τ hD' r'))) :
    (StateSpace.foamMap N ℤ W).comp (renumberEquiv σ hD N r).toLinearMap =
      (renumberEquiv τ hD' N r').toLinearMap.comp (StateSpace.foamMap N ℤ
        (Retarget.retarget W (isRenaming_renumber σ hD r).symm
          (isRenaming_renumber τ hD' r').symm)) := by
  unfold renumberEquiv
  exact foamMap_comp_renameEquiv_retarget (D.isDualWeb_resolution N r)
    (D'.isDualWeb_resolution N r') ((renumber D σ).isDualWeb_resolution N _)
    ((renumber D' τ).isDualWeb_resolution N _) (isRenaming_renumber σ hD r)
    (isRenaming_renumber τ hD' r') W

/-- A combination of maps that intertwine intertwines. -/
theorem sum_smul_comp_eq {R M₁ M₂ M₃ M₄ ι : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [Module R M₁] [Module R M₂] [Module R M₃]
    [Module R M₄] [Fintype ι] (c : ι → R) (f : ι → M₂ →ₗ[R] M₄) (g : ι → M₁ →ₗ[R] M₃)
    (i : M₁ →ₗ[R] M₂) (j : M₃ →ₗ[R] M₄) (h : ∀ k, (f k).comp i = j.comp (g k)) :
    (∑ k, c k • f k).comp i = j.comp (∑ k, c k • g k) :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (LinearMap.congr_fun (h k) x)

/-- **Pieces between renumbered resolutions** are pieces between the resolutions, their maps
conjugated by the renamings. -/
theorem exists_unnumbered_pieces {D' : DrawnDiagram} {τ : Equiv.Perm (Fin D'.numCrossings)}
    {hD' : D'.IsUncoloured} {U : Set (ℝ × ℝ)} (r : D.State) (r' : D'.State)
    {ts : List (LocalTerm N)}
    {W : Fin ts.length → FoamBetween ((renumber D σ).resolution (renumberState σ hD r))
      ((renumber D' τ).resolution (renumberState τ hD' r'))}
    (hW : ∀ k, (ts.get k).IsRealizedBy U (W k)) :
    ∃ V : Fin ts.length → FoamBetween (D.resolution r) (D'.resolution r'),
      (∀ k, (ts.get k).IsRealizedBy U (V k)) ∧
      (∑ k, (ts.get k).coeff • StateSpace.foamMap N ℤ (W k)).comp
          (renumberEquiv σ hD N r).toLinearMap =
        (renumberEquiv τ hD' N r').toLinearMap.comp
          (∑ k, (ts.get k).coeff • StateSpace.foamMap N ℤ (V k)) := by
  exact ⟨_, fun k => Retarget.isRealizedBy_retarget (W k) _ _ (hW k),
    sum_smul_comp_eq _ _ _ _ _ fun k => foamMap_comp_renumberEquiv r r' (W k)⟩

/-- **The component of a local map between renumbered resolutions** is the combination of its
pieces between the resolutions, read through the renamings. -/
theorem exists_pieces_renumber {D' : DrawnDiagram} {τ : Equiv.Perm (Fin D'.numCrossings)}
    {hD' : D'.IsUncoloured} {U : Set (ℝ × ℝ)} {m : ℕ} {d : ℤ}
    {tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)}
    {g : GradedChainMap N (renumber D σ) (renumber D' τ) d} (hg : IsLocalMapWith U m tg g)
    (r : D.State) (r' : D'.State)
    (h : SameOuter (renumber D σ) (renumber D' τ) m (renumberState σ hD r) (renumberState τ hD' r'))
    {ts : List (LocalTerm N)}
    (hts : tg (innerState (renumber D σ) m (renumberState σ hD r))
      (innerState (renumber D' τ) m (renumberState τ hD' r')) = ts) :
    ∃ V : Fin ts.length → FoamBetween (D.resolution r) (D'.resolution r'),
      (∀ k, (ts.get k).IsRealizedBy U (V k)) ∧
      (g.component (renumberState σ hD r) (renumberState τ hD' r')).comp
          (renumberEquiv σ hD N r).toLinearMap =
        (renumberEquiv τ hD' N r').toLinearMap.comp
          (∑ k, (ts.get k).coeff • StateSpace.foamMap N ℤ (V k)) := by
  subst hts
  obtain ⟨W, hW, e⟩ := (hg _ _).2 h
  obtain ⟨V, hV, eV⟩ := exists_unnumbered_pieces r r' hW
  exact ⟨V, hV, e.symm ▸ eV⟩

end FloerLinks.LocalMaps

end
