/-
One stage of moving a piece of space in straight coordinates.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.PlanePush
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.SlotOpening
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region

/-!
# One stage of a move in straight coordinates

A smooth family of injective maps of an open part of a vector space that keeps a compact part in
an open set extends to a motion supported there.  In straight coordinates such families come from
a family of straight points off the slits, a plane family that fixes the discs at the slots and
acts between the opening and the closing of the slits, and a scaling of the time.

## Main results

* `FieldTheoryResults.Orbifold.exists_motion_of_family`: the motion of a family.
* `FieldTheoryResults.Orbifold.exists_motion_moveMap`: the motion of a family in straight coordinates.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (toSpace)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The motion of a family.**  A smooth family of maps of the open set `U`, injective and with
bijective differentials, that carries the compact part `C` into `O` is followed on `C` by a
motion supported in `O`. -/
theorem exists_motion_of_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U C O : Set E} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hO : IsOpen O) {F : ℝ → E → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ U))
    (hinj : ∀ s, InjOn (F s) U) (hder : ∀ s, ∀ y ∈ U, Bijective (fderiv ℝ (F s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (F s) C O) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ ∀ y ∈ C, Θ 1 (F 0 y) = F 1 y := by
  have hFs : ∀ s, ContDiffOn ℝ ∞ (F s) U := fun s =>
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨mem_univ _, hy⟩
  obtain ⟨hopen, hg⟩ := contDiffOn_invFunOn_of_bijective_fderiv hU (hFs 0) (hinj 0) (hder 0)
  set g := invFunOn (F 0) U
  have hgm : MapsTo g (F 0 '' U) U := fun z hz => invFunOn_mem hz
  have hgF : ∀ y ∈ U, g (F 0 y) = y := fun y hy =>
    hinj 0 (hgm (mem_image_of_mem _ hy)) hy (invFunOn_eq (mem_image_of_mem _ hy))
  have hK : IsCompact (F 0 '' C) := hC.image_of_continuousOn ((hFs 0).continuousOn.mono hCU)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending (V := ∅) hK hopen
    (image_mono hCU) (f := fun s z => F s (g z))
    (hF.comp (contDiffOn_fst.prodMk (hg.comp contDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨mem_univ _, hgm hq.2⟩)
    (fun z hz => invFunOn_eq hz) hO isOpen_empty (fun _ _ hy => absurd hy.1 (notMem_empty _))
    (fun s _ => by
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
      simp only [hgF y (hCU hy), hgF y' (hCU hy')] at h
      rw [hinj s (hCU hy) (hCU hy') h])
    (fun s _ => by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hCU hy
      have hd : HasFDerivAt g (fderiv ℝ g (F 0 y)) (F 0 y) :=
        ((hg.contDiffAt (hopen.mem_nhds (mem_image_of_mem _ hy'))).differentiableAt
          (by simp)).hasFDerivAt
      have hFd : ∀ r, HasFDerivAt (F r) (fderiv ℝ (F r) y) y := fun r =>
        (((hFs r).contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp)).hasFDerivAt
      have hid : (fderiv ℝ g (F 0 y)).comp (fderiv ℝ (F 0) y) = ContinuousLinearMap.id ℝ E :=
        (hd.comp y (hFd 0)).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
          (eventually_of_mem (hU.mem_nhds hy') fun z hz => hgF z hz))
      have hbij : Bijective (fderiv ℝ g (F 0 y)) := by
        have hinv : LeftInverse (fderiv ℝ g (F 0 y)) (fderiv ℝ (F 0) y) := fun v =>
          congrArg (fun L : E →L[ℝ] E => L v) hid
        obtain ⟨B, hB⟩ := bijective_iff_has_inverse.1 (hder 0 y hy')
        refine ⟨fun u v h => ?_, fun w => ⟨_, hinv w⟩⟩
        rw [← hB.2 u, ← hB.2 v, hinv, hinv] at h
        rw [← hB.2 u, ← hB.2 v, h]
      have hs : HasFDerivAt (fun z => F s (g z))
          ((fderiv ℝ (F s) y).comp (fderiv ℝ g (F 0 y))) (F 0 y) := by
        have h := (hFd s)
        conv at h => rw [← hgF y hy']
        exact (h.comp (F 0 y) hd).congr_fderiv (by rw [hgF y hy'])
      rw [hs.fderiv]
      exact (hder s y hy').comp hbij)
    (fun s hs => by
      rintro _ ⟨y, hy, rfl⟩
      exact Or.inl (by simpa [hgF y (hCU hy)] using hmaps s hs hy))
  refine ⟨Θ, hΘ, fun y hy => ?_⟩
  rw [(eventually_nhdsSet_iff_forall.1 hev _ (mem_image_of_mem _ hy)).self_of_nhds 1, hτ1,
    hgF y (hCU hy)]

/-! ### In straight coordinates -/

/-- A straight point moved by a plane map between the opening and the closing of the slits. -/
def movedPoint (g : ℕ) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  closeSlots g (A (openSlots g z))

/-- The map to straight coordinates: the moved straight point about the slot `a`, the time in
proportion `t` to the height. -/
def moveMap (g a : ℕ) (A : ℂ → ℂ) (ζ : ℝ × ℝ × ℝ → ℂ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toSpace ((a : ℂ) + movedPoint g A (ζ p)) (t * p.2.2)

/-- A **family of straight points** over the rounded handlebody: smooth, off the slits, injective
and non-degenerate at every height. -/
structure IsPointFamily (g : ℕ) (ζ : ℝ → ℝ × ℝ × ℝ → ℂ) : Prop where
  /-- The family is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ (uncurry ζ) (univ ×ˢ openRounded g)
  /-- The points are off the slits. -/
  mem_offSlits : ∀ s, ∀ p ∈ openRounded g, ζ s p ∈ offSlits g
  /-- Each map is injective at every height. -/
  injOn : ∀ s, InjOn (fun p => (ζ s p, p.2.2)) (openRounded g)
  /-- Each differential is injective across. -/
  nondegenerate : ∀ s, ∀ p ∈ openRounded g, ∀ u v : ℝ,
    fderiv ℝ (ζ s) p (u, v, 0) = 0 → u = 0 ∧ v = 0

variable {g : ℕ}

/-- A plane family that fixes the discs at the slots keeps points off them. -/
theorem lt_norm_of_fix {A : ℂ → ℂ} (hA : Injective A)
    (hfix : ∀ z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → A z = z) {z : ℂ}
    (hz : ∀ k < g, 1 / 20 < ‖z - (k : ℂ)‖) : ∀ k < g, 1 / 20 < ‖A z - (k : ℂ)‖ := fun k hk => by
  by_contra hle
  push Not at hle
  have e := hA (hfix (A z) k hk hle)
  exact (hz k hk).not_ge (e ▸ hle)

/-- The injectivity of the moved straight points. -/
theorem movedPoint_injOn {A : ℂ → ℂ} (hA : Injective A)
    (hfix : ∀ z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → A z = z) :
    InjOn (movedPoint g A) (offSlits g) := fun z hz w hw h => by
  have key : ∀ x ∈ offSlits g, openSlots g (movedPoint g A x) = A (openSlots g x) := fun x hx =>
    (closeSlots_spec (lt_norm_of_fix hA hfix (openSlots_spec hx).2.2.2)).2
  exact injOn_openSlots hz hw (hA (by rw [← key z hz, h, key w hw]))

/-- **The motion of a family in straight coordinates.** -/
theorem exists_motion_moveMap {a : ℕ} {ζ : ℝ → ℝ × ℝ × ℝ → ℂ} (hζ : IsPointFamily g ζ)
    {A : ℝ → ℂ → ℂ} (hA : IsPlaneFamily A)
    (hfix : ∀ s z, ∀ k < g, ‖z - (k : ℂ)‖ ≤ 1 / 20 → A s z = z) {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) (ht0 : ∀ s, t s ≠ 0) {C O : Set (ℝ × ℝ × ℝ)} (hC : IsCompact C)
    (hCU : C ⊆ openRounded g) (hO : IsOpen O)
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, MapsTo (moveMap g a (A s) (ζ s) (t s)) C O) :
    ∃ Θ : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ, IsSupportedFamily O Θ ∧
      ∀ p ∈ C, Θ 1 (moveMap g a (A 0) (ζ 0) (t 0) p) = moveMap g a (A 1) (ζ 1) (t 1) p := by
  set Z : ℝ × (ℝ × ℝ × ℝ) → ℂ := fun x => movedPoint g (A x.1) (ζ x.1 x.2)
  have hU := isOpen_openRounded g
  have hζs : ∀ s, ∀ p ∈ openRounded g, ContDiffAt ℝ ∞ (ζ s) p := fun s p hp =>
    (hζ.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy =>
      ⟨mem_univ _, hy⟩).contDiffAt (hU.mem_nhds hp)
  have hcollapse : ContDiff ℝ ∞ (closeSlots g) :=
    DefectTQFT.SurgeryHQFT.OpenBook.Model.contDiff_collapse _
  have hZ : ∀ s, ∀ p ∈ openRounded g, ContDiffAt ℝ ∞ Z (s, p) := fun s p hp => by
    have h1 : ContDiffAt ℝ ∞ (uncurry ζ) (s, p) :=
      hζ.contDiffOn.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp⟩)
    have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × (ℝ × ℝ × ℝ) => openSlots g (ζ x.1 x.2)) (s, p) :=
      ContDiffAt.comp (g := openSlots g) (f := uncurry ζ) (s, p)
        (openSlots_spec (hζ.mem_offSlits s p hp)).1 h1
    exact hcollapse.contDiffAt.comp (s, p) (hA.contDiff.contDiffAt.comp (s, p)
      (contDiffAt_fst.prodMk h2))
  refine exists_motion_of_family hU hC hCU hO (F := fun s => moveMap g a (A s) (ζ s) (t s))
    (fun x hx => ?_) (fun s p hp p' hp' h => ?_) (fun s p hp => ?_) hmaps
  · have h := (contDiffAt_const (c := (a : ℂ))).add (hZ x.1 x.2 hx.2)
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x h).prodMk
      ((Complex.imCLM.contDiff.contDiffAt.comp x h).prodMk ((ht.comp contDiff_fst).contDiffAt.mul
        (contDiffAt_snd.snd.snd)))).contDiffWithinAt
  · simp only [moveMap, toSpace, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := mul_left_cancel₀ (ht0 s) h3
    have h5 := movedPoint_injOn (hA.injective s) (hfix s) (hζ.mem_offSlits s p hp)
      (hζ.mem_offSlits s p' hp') (add_left_cancel (Complex.ext h1 h2))
    exact hζ.injOn s hp hp' (Prod.ext h5 h4)
  · obtain ⟨hp1, hp2, -, hp4⟩ := openSlots_spec (hζ.mem_offSlits s p hp)
    set w := openSlots g (ζ s p)
    have hc := DefectTQFT.SurgeryHQFT.OpenBook.Stages.isCentres_slots (n := g)
    have hfar := lt_norm_of_fix (hA.injective s) (hfix s) hp4
    have hcd := DefectTQFT.SurgeryHQFT.OpenBook.Model.det_fderiv_collapse_pos hc
      (w := A s w) fun k => hfar k k.isLt
    set D := (fderiv ℝ (closeSlots g) (A s w)).comp
      ((fderiv ℝ (A s) w).comp (fderiv ℝ (openSlots g) (ζ s p))) with hD
    have hDi : Injective D := by
      have hdet : D.det ≠ 0 := by
        simp only [hD, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp]
        exact (mul_pos hcd (mul_pos (hA.det_pos s w) hp2)).ne'
      exact (LinearMap.equivOfDetNeZero (D : ℂ →ₗ[ℝ] ℂ) hdet).injective
    have hm : HasFDerivAt (fun q => (a : ℂ) + movedPoint g (A s) (ζ s q))
        (D.comp (fderiv ℝ (ζ s) p)) p := by
      refine (HasFDerivAt.const_add (a : ℂ) ?_)
      exact ((((hcollapse.differentiable (by simp) _).hasFDerivAt).comp p
        (((hA.contDiff_apply s).differentiable (by simp) _).hasFDerivAt.comp p
          ((hp1.differentiableAt (by simp)).hasFDerivAt.comp p
            ((hζs s p hp).differentiableAt (by simp)).hasFDerivAt))))
    have hF : HasFDerivAt (moveMap g a (A s) (ζ s) (t s))
        ((Complex.reCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
          ((Complex.imCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
            (t s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
      (Complex.reCLM.hasFDerivAt.comp p hm).prodMk ((Complex.imCLM.hasFDerivAt.comp p hm).prodMk
        ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul (t s)))
    rw [hF.fderiv]
    refine ⟨fun x y h => ?_, ?_⟩
    all_goals
      have hinj : Injective ((Complex.reCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
          ((Complex.imCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
            (t s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        obtain ⟨u₁, u₂, u₃⟩ := v
        simp [Prod.ext_iff, ht0 s] at hv
        obtain ⟨e1, e2, e3⟩ := hv
        subst e3
        have := hDi (show D (fderiv ℝ (ζ s) p (u₁, u₂, 0)) = D 0 by
          rw [map_zero]; exact Complex.ext e1 e2)
        obtain ⟨rfl, rfl⟩ := hζ.nondegenerate s p hp u₁ u₂ this
        rfl
    · exact hinj h
    · exact (LinearMap.injective_iff_surjective (f :=
        ((Complex.reCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
          ((Complex.imCLM.comp (D.comp (fderiv ℝ (ζ s) p))).prod
            (t s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).toLinearMap)).1 hinj

end FieldTheoryResults.Orbifold

end
