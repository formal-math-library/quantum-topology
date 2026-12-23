/-
Existence and uniqueness of the Euler class of an equivariant vector bundle.
-/
import Canon.Lemmas.BorelConstruction.BundleAtlas
import Canon.Lemmas.BorelConstruction.Homotopy
import Canon.Lemmas.Checks.ThomClass.Borel

/-!
# Every equivariant vector bundle has exactly one Euler class

A `G`-vector bundle whose fibres have dimension `n` has exactly one Thom class of degree `2 n`, and
exactly one class of `EG ×_G X` is its Euler class.  There is no condition on the space, on the
group or on the number of trivializations.

## Main definitions

* `Checks.ThomClass.bundleChart`: the chart of a trivialization.
* `Checks.ThomClass.bundleFrames`: the linear identifications of `ℂ^n` with the fibres.

## Main results

* `Checks.ThomClass.existsUnique_isThomClass`.
* `Checks.ThomClass.existsUnique_isEulerClass`.
-/

open AlgebraicTopology BorelChart Bundle MilnorJoin MulAction Set Topology TopologicalSpace

namespace Checks.ThomClass

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {E : GVectorBundle.{0, 0, 0} G X}
  {n : ℕ}

section Trivialization

variable (τ : Trivialization (Fin n → ℂ) (π ℂ E.Fiber))

/-- Every vector of `ℂ^n` is the coordinate of a vector of a given fibre. -/
theorem exists_coordinate_eq {y : X} (hy : y ∈ τ.baseSet) (c : Fin n → ℂ) :
    ∃ v : E.Fiber y, τ ⟨y, v⟩ = (y, c) ∧ τ.toOpenPartialHomeomorph.symm (y, c) = ⟨y, v⟩ := by
  obtain ⟨⟨x, v⟩, hx⟩ : ∃ w, τ.toOpenPartialHomeomorph.symm (y, c) = w := ⟨_, rfl⟩
  have h : τ ⟨x, v⟩ = (y, c) := by
    rw [← hx]
    exact τ.apply_symm_apply (τ.mem_target.2 hy)
  have hxy : x = y := (τ.proj_symm_apply (τ.mem_target.2 hy)).symm.trans
    (congrArg TotalSpace.proj hx) |>.symm
  subst hxy
  exact ⟨v, h, hx⟩

variable {τ} (hτ : ∀ y ∈ τ.baseSet, IsLinearMap ℂ fun v : E.Fiber y => (τ ⟨y, v⟩).2)

/-- The coordinate of a fibre as a linear equivalence. -/
noncomputable def coordinate {y : X} (hy : y ∈ τ.baseSet) : E.Fiber y ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (hτ y hy).mk' ⟨fun v w h => by
    have hs : ∀ u : E.Fiber y, τ.toOpenPartialHomeomorph.symm (y, (τ ⟨y, u⟩).2) = ⟨y, u⟩ :=
      fun u => τ.symm_apply_mk_proj (τ.mem_source.2 hy : (⟨y, u⟩ : TotalSpace ℂ E.Fiber) ∈ _)
    have e := (hs v).symm.trans ((congrArg
      (fun c => τ.toOpenPartialHomeomorph.symm (y, c)) h).trans (hs w))
    exact eq_of_heq (TotalSpace.mk.inj e).2, fun c =>
    (exists_coordinate_eq τ hy c).imp fun _ h => congrArg Prod.snd h.1⟩

/-- The point of a trivialization with a given coordinate. -/
theorem symm_apply_eq {y : X} (hy : y ∈ τ.baseSet) (c : Fin n → ℂ) :
    τ.toOpenPartialHomeomorph.symm (y, c) = ⟨y, (coordinate hτ hy).symm c⟩ := by
  obtain ⟨v, hv, h⟩ := exists_coordinate_eq τ hy c
  rw [h, (LinearEquiv.eq_symm_apply (coordinate hτ hy)).2 (congrArg Prod.snd hv)]

/-- The chart of a trivialization. -/
noncomputable def bundleChart :
    Chart E.projMap {z | z.snd ≠ 0} ({0}ᶜ : Set (Fin n → ℂ)) τ.baseSet where
  toHomeomorph := (τ.preimageHomeomorph subset_rfl).symm
  proj_apply p := congrArg TotalSpace.proj (symm_apply_eq hτ p.1.2 p.2)
  mem_iff p := by
    change (τ.toOpenPartialHomeomorph.symm (p.1.1, p.2)).snd ≠ 0 ↔ _
    rw [symm_apply_eq hτ p.1.2 p.2]
    exact not_congr (coordinate hτ p.1.2).symm.map_eq_zero_iff

end Trivialization

/-- The linear identifications of `ℂ^n` with the fibres, as parametrised fibres of the Borel
construction. -/
noncomputable def bundleFrames (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) {R : Type} [CommRing R]
    {d : ℕ} (g : relativeCohomology R (Fin n → ℂ) R ({0}ᶜ : Set (Fin n → ℂ)) d) :
    FrameFamily (mapSpace E.projMap E.projMap_smul) E.borelNonzero g where
  Index := Point G × Σ x : X, (Fin n → ℂ) ≃ₗ[ℂ] E.Fiber x
  point j := BorelConstruction.mk j.1 j.2.1
  frame j := E.fibreFrame j.1 j.2.1 j.2.2
  proj_frame _ _ := rfl
  mapsTo_frame j := E.mapsTo_fibreFrame j.1 j.2.1 j.2.2
  exists_comp := by
    rintro ⟨p, x, φ⟩ ⟨p', x', ψ⟩ h
    obtain ⟨a, rfl, rfl⟩ := mk_eq_mk_iff.1 h
    obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk a x
    let A := LinearEquiv.ofInjectiveEndo (ψ.symm.toLinearMap ∘ₗ L ∘ₗ φ.toLinearMap)
      (ψ.symm.injective.comp ((injective_linearMap_of_smul hL).comp φ.injective))
    let t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := A.symm.toLinearMap.toContinuousLinearMap
    have ht : Function.Injective t := A.symm.injective
    have hm : MapsTo (t : C(Fin n → ℂ, Fin n → ℂ)) {0}ᶜ {0}ᶜ :=
      fun _ hv h => hv (A.symm.map_eq_zero_iff.1 h)
    refine ⟨t, hm, ContinuousMap.ext fun v => ?_, map_linear ht hm g⟩
    change BorelConstruction.mk (a • p) (⟨a • x, ψ v⟩ : TotalSpace ℂ E.Fiber) =
      BorelConstruction.mk p ⟨x, φ (A.symm v)⟩
    have hv : L (φ (A.symm v)) = ψ v :=
      (ψ.symm_apply_eq.1 (show ψ.symm (L (φ (A.symm v))) = v from A.apply_symm_apply v))
    rw [← hv, ← hL, mk_smul_smul]
  exists_chart b := by
    obtain ⟨e, x, rfl⟩ := exists_mk b
    obtain ⟨i, hi⟩ := exists_weight_ne_zero e
    obtain ⟨k, τ, hx, hτ⟩ := E.exists_trivialization ((e.coord i)⁻¹ • x)
    obtain rfl : k = n := by
      rw [← hE ((e.coord i)⁻¹ • x), (coordinate hτ hx).finrank_eq, Module.finrank_fin_fun]
    refine ⟨⟨chartDomain G i τ.baseSet, isOpen_chartDomain i τ.open_baseSet⟩,
      ⟨proj_mem_domain_iff.2 hi, ?_⟩,
      (bundleChart hτ).borel E.projMap_smul LineCover.smul_mem_iff i, fun y => ?_⟩
    · rw [fibreCoord_mk hi]
      exact hx
    · refine ⟨⟨normalRep i ⟨_, y.2.1⟩, fibreCoord i ⟨y.1, y.2.1⟩, (coordinate hτ y.2.2).symm⟩,
        mk_normalRep_fibreCoord ⟨y.1, y.2.1⟩, ContinuousMap.ext fun v => ?_⟩
      exact congrArg (BorelConstruction.mk _) (symm_apply_eq hτ y.2.2 v).symm

/-- A bundle of rank zero has nothing off its zero section. -/
theorem borelNonzero_eq_empty (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = 0) :
    E.borelNonzero = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨p, x, v⟩, ⟨-, hv⟩, -⟩
  obtain ⟨k, τ, hx, hτ⟩ := E.exists_trivialization x
  obtain rfl : k = 0 := by
    rw [← hE x, (coordinate hτ hx).finrank_eq, Module.finrank_fin_fun]
  exact hv ((coordinate hτ hx).injective (Subsingleton.elim _ _))

/-- **Every equivariant vector bundle of constant rank has exactly one Thom class.** -/
theorem existsUnique_isThomClass (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    ∃! u, E.IsThomClass n u := by
  cases n with
  | zero =>
    refine ⟨relativeCohomology.unitClass ℤ (borelNonzero_eq_empty hE), fun p x φ => rfl,
      fun u hu => sub_eq_zero.1
        (relativeCohomology.eq_zero_of_forall_map_const_eq_zero ℤ _ fun a => ?_)⟩
    obtain ⟨p, ⟨x, v⟩, rfl⟩ := exists_mk a
    obtain ⟨k, τ, hx, hτ⟩ := E.exists_trivialization x
    obtain rfl : k = 0 := by
      rw [← hE x, (coordinate hτ hx).finrank_eq, Module.finrank_fin_fun]
    let φ := (coordinate hτ hx).symm
    have h0 : MapsTo (ContinuousMap.const Unit 0) (∅ : Set Unit) ({0}ᶜ : Set (Fin 0 → ℂ)) :=
      mapsTo_empty _ _
    have h : MapsTo ((E.fibreFrame p x φ).comp (ContinuousMap.const Unit 0)) ∅ E.borelNonzero :=
      mapsTo_empty _ _
    have hc : ContinuousMap.const Unit (BorelConstruction.mk p (⟨x, v⟩ : TotalSpace ℂ E.Fiber)) =
        (E.fibreFrame p x φ).comp (ContinuousMap.const Unit 0) := by
      rw [show v = φ 0 from φ.symm.injective (Subsingleton.elim _ _)]
      rfl
    rw [map_sub, sub_eq_zero, relativeCohomology.map_congr ℤ ℤ 0 _ h hc,
      ← relativeCohomology.map_map ℤ ℤ 0 _ _ (E.mapsTo_fibreFrame p x φ) h0, hu p x φ]
    rfl
  | succ m =>
    obtain ⟨u, hu, h⟩ := (bundleFrames hE
      (relativeCohomology.complexGenerator (m + 1))).existsUnique (isDetected_complex (m + 1))
    exact ⟨u, fun p x φ => hu (p, ⟨x, φ⟩), fun v hv => h v fun j => hv j.1 j.2.1 j.2.2⟩

variable (E) in
/-- The zero section. -/
def zeroSection : C(X, TotalSpace ℂ E.Fiber) :=
  ⟨fun x => ⟨x, 0⟩, continuous_iff_continuousAt.2 fun x => by
    obtain ⟨k, τ, hx, hτ⟩ := E.exists_trivialization x
    refine ((τ.toOpenPartialHomeomorph.continuousAt_symm (τ.mem_target.2 hx)).comp
      (f := fun y : X => (y, (0 : Fin k → ℂ))) (by fun_prop)).congr ?_
    filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
    exact (symm_apply_eq hτ hy 0).trans (by rw [map_zero])⟩

variable (E) in
/-- The zero section is equivariant. -/
theorem zeroSection_smul (g : G) (x : X) : zeroSection E (g • x) = g • zeroSection E x := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
  exact ((hL 0).trans (by rw [map_zero]; rfl)).symm

variable (E) in
/-- Scaling of the vectors by the numbers between zero and one. -/
def scaling : C(unitInterval × TotalSpace ℂ E.Fiber, TotalSpace ℂ E.Fiber) :=
  ⟨fun p => ⟨p.2.proj, ((p.1 : ℝ) : ℂ) • p.2.snd⟩, continuous_iff_continuousAt.2 fun p => by
    obtain ⟨k, τ, hx, hτ⟩ := E.exists_trivialization p.2.proj
    have hs : p.2 ∈ τ.source := τ.mem_source.2 hx
    have hc : ContinuousAt (fun r : unitInterval × TotalSpace ℂ E.Fiber => τ r.2) p :=
      (τ.toOpenPartialHomeomorph.continuousAt hs).comp continuousAt_snd
    refine ((τ.toOpenPartialHomeomorph.continuousAt_symm (τ.mem_target.2 ?_)).comp
      (f := fun r : unitInterval × TotalSpace ℂ E.Fiber =>
        ((τ r.2).1, ((r.1 : ℝ) : ℂ) • (τ r.2).2)) (hc.fst.prodMk (ContinuousAt.smul
          (f := fun r : unitInterval × TotalSpace ℂ E.Fiber => ((r.1 : ℝ) : ℂ))
          (by fun_prop) hc.snd))).congr ?_
    · rw [τ.coe_fst hs]
      exact hx
    · filter_upwards [continuousAt_snd.preimage_mem_nhds (τ.open_source.mem_nhds hs)] with r hr
      have hr' : r.2.proj ∈ τ.baseSet := τ.mem_source.1 hr
      change τ.toOpenPartialHomeomorph.symm ((τ r.2).1, _) = _
      rw [τ.coe_fst hr, symm_apply_eq hτ hr', map_smul]
      exact congrArg (fun v => (⟨r.2.proj, _ • v⟩ : TotalSpace ℂ E.Fiber))
        ((coordinate hτ hr').symm_apply_apply r.2.snd)⟩

/-- **Every equivariant vector bundle of constant rank has exactly one Euler class.** -/
theorem existsUnique_isEulerClass (hE : ∀ x, Module.finrank ℂ (E.Fiber x) = n) :
    ∃! c, E.IsEulerClass n c := by
  obtain ⟨u, hu, h⟩ := existsUnique_isThomClass hE
  let q := mapSpace E.projMap E.projMap_smul
  let z := mapSpace (zeroSection E) (zeroSection_smul E)
  have hz : q.comp z = ContinuousMap.id _ := ContinuousMap.ext fun y => by
    obtain ⟨p, x, rfl⟩ := exists_mk y
    rfl
  have hzq : (z.comp q).Homotopic (ContinuousMap.id _) := by
    have h0 : ∀ (g : G) w, (zeroSection E).comp E.projMap (g • w) =
        g • (zeroSection E).comp E.projMap w := fun g w =>
      (congrArg (zeroSection E) (E.projMap_smul g w)).trans (zeroSection_smul E g _)
    have e₀ : z.comp q = mapSpace ((zeroSection E).comp E.projMap) h0 := by
      ext y
      obtain ⟨p, w, rfl⟩ := exists_mk y
      rfl
    have e₁ : mapSpace (G := G) (ContinuousMap.id (TotalSpace ℂ E.Fiber)) (fun _ _ => rfl) =
        ContinuousMap.id _ := by
      ext y
      obtain ⟨p, w, rfl⟩ := exists_mk y
      rfl
    rw [e₀, ← e₁]
    refine homotopic_mapSpace (scaling E) (fun g t w => ?_) _ _ (fun w => ?_) fun w => ?_
    · obtain ⟨x, v⟩ := w
      obtain ⟨L, hL⟩ := E.exists_linearMap_smul_mk g x
      rw [hL]
      exact (congrArg (fun w => (⟨g • x, w⟩ : TotalSpace ℂ E.Fiber))
        (L.map_smul _ v).symm).trans (hL _).symm
    · exact congrArg (fun v => (⟨w.proj, v⟩ : TotalSpace ℂ E.Fiber))
        (show (((0 : unitInterval) : ℝ) : ℂ) • w.snd = 0 by simp)
    · exact congrArg (fun v => (⟨w.proj, v⟩ : TotalSpace ℂ E.Fiber)) (by simp)
  refine ⟨singularCohomologyB.map ℤ ℤ (2 * n) z (relativeCohomology.forget ℤ _ ℤ _ (2 * n) u),
    ⟨hE, u, hu, h, OpenCochains.map_map_section hzq _⟩, ?_⟩
  rintro c ⟨-, u', hu', -, hc⟩
  rw [← h u' hu', ← hc]
  exact (OpenCochains.map_section_map hz c).symm

end Checks.ThomClass
