import Canon.CobordismProgram.BaseChange.Proofs.ThomTransport
import Canon.CobordismProgram.BaseChange.Proofs.TotalLift
import Canon.Lemmas.CobordismProgram.StableGluing.Bijective
import Canon.Models.WeakEquivalence.PathFibration
import Canon.Models.WeakEquivalence.SimplexHelp

/-!
# Invariance of the Madsen–Tillmann spectrum in the base

A weak homotopy equivalence of bases induces a weak equivalence of Madsen–Tillmann spectra, and a
deformation of a subset into a smaller one one of their parts, for every map `θ` to `BO(d)`.

## Main definitions

* `CobordismProgram.MadsenTillmann.pullbackMap θ f j`: the map of shifted spectra of a map `f` of
  bases.

## Main results

* `CobordismProgram.MadsenTillmann.weakEquivalences_pullbackMap`
* `CobordismProgram.MadsenTillmann.weakEquivalences_partMono_of_deformation`
-/

open CategoryTheory Set Topology SequentialSpectrum CobordismProgram.StableGluing
  CobordismProgram.BaseChange
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)

/-- The map of shifted Madsen–Tillmann spectra of a map of bases. -/
def pullbackMap (f : C(Y, X)) :
    spectrumShift (madsenTillmann (θ.comp f)) j ⟶ spectrumShift (madsenTillmann θ) j where
  app k := thomMap θ f (j + k)
  app_base _ := rfl
  app_structMap _ t z := by obtain ⟨p | u, rfl⟩ := Quot.exists_rep z <;> rfl

/-- A continuous family of planes over a compact space lies over one `ℝ^M`. -/
theorem exists_forall_mem_stage {K : Type*} [TopologicalSpace K] [CompactSpace K] (D : C(K, X)) :
    ∃ M, ∀ q, D q ∈ stage θ M :=
  let ⟨M, hM⟩ := Theta.exists_le_finiteCoordinates
    (isCompact_range (θ.continuous.comp D.continuous))
  ⟨M, fun q => hM _ (mem_range_self q)⟩

/-- The points of the short vectors of a family depend continuously on the parameter. -/
theorem continuous_shortPoint {T : Set X} {k m : ℕ} {H : (Fin m → I) → (partSpectrum θ j T).space k}
    (hH : Continuous H) : Continuous fun z : Short θ j H => (shortPoint H z).1.1 :=
  continuous_fst.comp (continuous_subtype_val.comp ((openPoint θ (j + k)).continuous.comp
    ((((partVal θ j T k).continuous.comp hH).comp continuous_subtype_val).subtype_mk _)))

/-- The parameters of the short vectors form a compact space. -/
theorem compactSpace_short {T : Set X} {k m : ℕ} {H : (Fin m → I) → (partSpectrum θ j T).space k}
    (hH : Continuous H) : CompactSpace (Short θ j H) :=
  isCompact_iff_compactSpace.1 (isClosed_le ((continuous_radius θ _).comp
    ((partVal θ j T k).continuous.comp hH)) continuous_const).isCompact

/-- The map of parts along the identity of the base is the inclusion. -/
theorem partMap_id {A V : Set X} (hAV : A ⊆ V) :
    partMap θ (ContinuousMap.id X) j hAV = partMono θ j hAV :=
  SequentialSpectrum.hom_ext fun k z => Subtype.ext <| by
    obtain ⟨z, hz⟩ := z
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z <;> rfl

/-- **Deformation invariance.** If a set deforms into a smaller one within itself, keeping the
smaller one within itself, the inclusion of the parts over them is a weak equivalence. -/
theorem weakEquivalences_partMono_of_deformation {A V : Set X} (hAV : A ⊆ V) (h : C(I × V, X))
    (h₀ : ∀ x, h (0, x) = x) (hV : ∀ q, h q ∈ V) (h₁ : ∀ x, h (1, x) ∈ A)
    (hA : ∀ q : I × V, (q.2 : X) ∈ A → h q ∈ A) :
    weakEquivalences (partMono θ j hAV) := by
  rw [← partMap_id]
  refine (weakEquivalences_iff_liftsStably (partMap θ (ContinuousMap.id X) j hAV)).2 ?_
  intro k m γ H hγ hH _ hfac
  have := compactSpace_short θ j hH
  have hmem : ∀ z : Short θ j H, (shortPoint H z).1.1 ∈ V := fun z =>
    (mem_part_iff _).1 (H z.1).2
  let D : C(Short θ j H × I, X) := h.comp
    ⟨fun q => (q.2, ⟨_, hmem q.1⟩), continuous_snd.prodMk
      (((continuous_shortPoint θ j hH).comp continuous_fst).subtype_mk _)⟩
  obtain ⟨M, hM⟩ := exists_forall_mem_stage θ D
  have hside : ∀ z : ShortSide θ j H, (openPoint (θ.comp (ContinuousMap.id X)) (j + k)
      ⟨(γ z.1.1).1, (radius_lift (f := ContinuousMap.id X) hAV hfac z.2).trans_lt
        (z.1.2.trans_lt one_half_lt_one)⟩).1.1 = (shortPoint H z.1).1.1 := fun z => by
    refine congrArg (fun q : Disc θ (j + k) => q.1.1) ((openPoint_thomMap (θ := θ)
      (ContinuousMap.id X) ⟨(γ z.1.1).1, (radius_lift (f := ContinuousMap.id X) hAV hfac
      z.2).trans_lt
        (z.1.2.trans_lt one_half_lt_one)⟩).symm.trans
          (congrArg (openPoint θ (j + k)) (Subtype.ext ?_)))
    show thomMap θ (ContinuousMap.id X) (j + k) (γ z.1.1).1 = (H z.1.1).1
    exact congrArg (fun v => Subtype.val v) (hfac z.1.1 z.2)
  refine solvable_of_paths θ (f := ContinuousMap.id X) hAV j M k m γ H hγ hH hfac
    ⟨fun z => D (z, 1), D.continuous.comp (Continuous.prodMk_left 1)⟩ D
    (D.comp ⟨fun q => (q.1.1, q.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩)
    (fun z => h₀ _) (fun _ => rfl) (fun z => h₁ _) (fun q => hV _) hM
    (fun z => (h₀ _).trans (hside z).symm) (fun _ => rfl) (fun _ => rfl)
    (fun q => hA _ ?_) (by omega)
  show (shortPoint H q.1.1).1.1 ∈ A
  rw [← hside q.1]
  exact (mem_part_iff _).1 (γ q.1.1.1).2

/-- The end of paths from a weak homotopy equivalence has cube lifts. -/
theorem hasCubeLifts_pathProj {f : C(Y, X)} (hf : f.IsWeakHomotopyEquiv) :
    HasCubeLifts (WeakEquivalence.PathSpace.proj f) := by
  intro l b a hab
  have hHelp := WeakEquivalence.HelpHomotopy.of_homeomorph
    (exists_simplex_homeomorph_cube l).choose.symm
    (fun x => by
      conv_lhs => rw [← (exists_simplex_homeomorph_cube l).choose.apply_symm_apply x]
      exact ((exists_simplex_homeomorph_cube l).choose_spec _).symm)
    (WeakEquivalence.helpHomotopy_simplex hf l)
  exact WeakEquivalence.PathSpace.exists_lift f hHelp a b hab

/-- **Invariance.** A weak homotopy equivalence of bases induces a weak equivalence of shifted
Madsen–Tillmann spectra. -/
theorem weakEquivalences_pullbackMap {f : C(Y, X)} (hf : f.IsWeakHomotopyEquiv) :
    weakEquivalences (pullbackMap θ j f) := by
  rw [weakEquivalences_iff_liftsStably]
  intro k m γ H hγ hH _ hfac
  have hmaps : MapsTo f univ univ := mapsTo_univ _ _
  let γ₁ : (Fin m → I) → (partSpectrum (θ.comp f) j univ).space k := fun x =>
    (⟨γ x, (part_univ (θ.comp f) _).symm ▸ trivial⟩ : part (θ.comp f) univ (j + k))
  let H₁ : (Fin m → I) → (partSpectrum θ j univ).space k := fun x =>
    (⟨H x, (part_univ θ _).symm ▸ trivial⟩ : part θ univ (j + k))
  have hγ₁ : ContinuousOn γ₁ (Cube.boundary (Fin m)) := by
    rw [continuousOn_iff_continuous_domRestrict] at hγ ⊢
    exact hγ.subtype_mk _
  have hH₁ : Continuous H₁ := hH.subtype_mk _
  have hfac₁ : ∀ x ∈ Cube.boundary (Fin m), Hom.app (partMap θ f j hmaps) k (γ₁ x) = H₁ x :=
    fun x hx => Subtype.ext (hfac x hx)
  suffices hs : Solvable (partMap θ f j hmaps) (fun _ => univ) k m γ₁ H₁ by
    have h := solvable_of_restrict (pullbackMap θ j f)
      (fun l x hx => thomMap_mem_part θ f hmaps hx) hs (γ' := γ) (H' := H)
      (fun _ _ => rfl) fun _ => rfl
    simp only [part_univ] at h
    exact h
  -- the open set of the parameters of vectors off the base point
  let O : Set (Fin m → I) := {x | radius θ (j + k) (H x) < 1}
  have hO : IsOpen O := isOpen_lt ((continuous_radius θ _).comp hH) continuous_const
  let x₀ : C(O, X) :=
    ⟨fun z => (openPoint θ (j + k) ⟨H z.1, z.2⟩).1.1,
      continuous_fst.comp (continuous_subtype_val.comp ((openPoint θ (j + k)).continuous.comp
        ((hH.comp continuous_subtype_val).subtype_mk _)))⟩
  have hr : ∀ z : {z : O // z.1 ∈ Cube.boundary (Fin m)},
      radius (θ.comp f) (j + k) (γ z.1.1) < 1 := fun z =>
    (radius_lift (θ := θ) hmaps hfac₁ z.2).trans_lt z.1.2
  let y₀ : C({z : O // z.1 ∈ Cube.boundary (Fin m)}, Y) :=
    ⟨fun z => (openPoint (θ.comp f) (j + k) ⟨γ z.1.1, hr z⟩).1.1,
      continuous_fst.comp (continuous_subtype_val.comp
        ((openPoint (θ.comp f) (j + k)).continuous.comp
          (((continuousOn_iff_continuous_domRestrict.1 hγ).comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
              fun z : {z : O // z.1 ∈ Cube.boundary (Fin m)} => z.2)).subtype_mk _)))⟩
  have hy₀ : ∀ z, f (y₀ z) = x₀ z.1 := fun z => by
    refine congrArg (fun q : Disc θ (j + k) => q.1.1) ((openPoint_thomMap (θ := θ) f
      ⟨γ z.1.1, hr z⟩).symm.trans (congrArg (openPoint θ (j + k)) (Subtype.ext ?_)))
    exact hfac z.1.1 z.2
  obtain ⟨c, hca, hcb⟩ := (hasCubeLifts_pathProj hf).exists_lift_open hO x₀
    ((WeakEquivalence.PathSpace.incl f).comp y₀) hy₀
  let inO : C(Short θ j H₁, O) :=
    ⟨fun z => ⟨z.1, z.2.trans_lt one_half_lt_one⟩, continuous_subtype_val.subtype_mk _⟩
  let D : C(Short θ j H₁ × I, X) := ((WeakEquivalence.PathSpace.homotopyOf f c).comp
    ⟨fun q => (inO q.1, unitInterval.symm q.2), by fun_prop⟩)
  have := compactSpace_short θ j hH₁
  obtain ⟨M, hM⟩ := exists_forall_mem_stage θ D
  have hcy : ∀ z : ShortSide θ j H₁, c (inO z.1) =
      WeakEquivalence.PathSpace.incl f (y₀ ⟨inO z.1, z.2⟩) := fun z => hca ⟨inO z.1, z.2⟩
  refine solvable_of_paths θ (f := f) hmaps j M k m γ₁ H₁ hγ₁ hH₁ hfac₁
    ((WeakEquivalence.PathSpace.retr f).comp (c.comp inO)) D
    (y₀.comp ⟨fun q => ⟨inO q.1.1, q.1.2⟩,
      (inO.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩)
    (fun z => ?_) (fun z => ?_) (fun _ => trivial) (fun _ => trivial) hM (fun _ => rfl)
    (fun z => ?_) (fun q => ?_) (fun _ => trivial) (by omega)
  · show (c (inO z)).1.2 (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact hcb (inO z)
  · show (c (inO z)).1.2 (unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact (c (inO z)).2
  · exact (congrArg (WeakEquivalence.PathSpace.retr f) (hcy z)).symm
  · show _ = (c (inO q.1.1)).1.2 (unitInterval.symm q.2)
    rw [hcy q.1]
    rfl

end CobordismProgram.MadsenTillmann
