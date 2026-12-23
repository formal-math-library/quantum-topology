import Canon.CobordismProgram.BaseChange.Proofs.ThomInvariance

/-!
# Invariance of the parts of the Madsen–Tillmann spectrum in the base

A map of bases into a subset which is a weak homotopy equivalence onto it induces a weak
equivalence from the Madsen–Tillmann spectrum of the pulled-back structure to the part over the
subset.

## Main results

* `CobordismProgram.MadsenTillmann.weakEquivalences_partMap`
-/

open CategoryTheory Set Topology SequentialSpectrum CobordismProgram.StableGluing
  CobordismProgram.BaseChange
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)

/-- **Invariance of the parts.** A weak homotopy equivalence onto a subset induces a weak
equivalence onto the part over the subset. -/
theorem weakEquivalences_partMap {S : Set Y} {T : Set X} (f : C(Y, X)) (hS : ∀ y, y ∈ S)
    (hST : MapsTo f S T)
    (hf : (⟨fun y ↦ ⟨f y, hST (hS y)⟩, f.continuous.subtype_mk _⟩ :
      C(Y, T)).IsWeakHomotopyEquiv) :
    weakEquivalences (partMap θ f j hST) := by
  rw [weakEquivalences_iff_liftsStably]
  intro k m γ H hγ hH _ hfac
  let fT : C(Y, T) := ⟨fun y ↦ ⟨f y, hST (hS y)⟩, f.continuous.subtype_mk _⟩
  -- the open set of the parameters of vectors off the base point
  let O : Set (Fin m → I) := {x | radius θ (j + k) (H x).1 < 1}
  have hO : IsOpen O := isOpen_lt ((continuous_radius θ _).comp
    ((partVal θ j T k).continuous.comp hH)) continuous_const
  let x₀ : C(O, T) :=
    ⟨fun z ↦ ⟨(openPoint θ (j + k) ⟨(H z.1).1, z.2⟩).1.1, (mem_part_iff _).1 (H z.1).2⟩,
      (continuous_fst.comp (continuous_subtype_val.comp ((openPoint θ (j + k)).continuous.comp
        ((((partVal θ j T k).continuous.comp hH).comp continuous_subtype_val).subtype_mk
          _)))).subtype_mk _⟩
  have hr : ∀ z : {z : O // z.1 ∈ Cube.boundary (Fin m)},
      radius (θ.comp f) (j + k) (γ z.1.1).1 < 1 := fun z ↦
    (radius_lift (θ := θ) hST hfac z.2).trans_lt z.1.2
  let y₀ : C({z : O // z.1 ∈ Cube.boundary (Fin m)}, Y) :=
    ⟨fun z ↦ (openPoint (θ.comp f) (j + k) ⟨(γ z.1.1).1, hr z⟩).1.1,
      continuous_fst.comp (continuous_subtype_val.comp
        ((openPoint (θ.comp f) (j + k)).continuous.comp
          (((partVal (θ.comp f) j S k).continuous.comp
            ((continuousOn_iff_continuous_domRestrict.1 hγ).comp
              ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
                fun z : {z : O // z.1 ∈ Cube.boundary (Fin m)} ↦ z.2))).subtype_mk _)))⟩
  have hy₀ : ∀ z, fT (y₀ z) = x₀ z.1 := fun z ↦ Subtype.ext (by
    refine congrArg (fun q : Disc θ (j + k) ↦ q.1.1) ((openPoint_thomMap (θ := θ) f
      ⟨(γ z.1.1).1, hr z⟩).symm.trans (congrArg (openPoint θ (j + k)) (Subtype.ext ?_)))
    show thomMap θ f (j + k) (γ z.1.1).1 = (H z.1.1).1
    exact congrArg (fun v ↦ Subtype.val v) (hfac z.1.1 z.2))
  obtain ⟨c, hca, hcb⟩ := (hasCubeLifts_pathProj hf).exists_lift_open hO x₀
    ((WeakEquivalence.PathSpace.incl fT).comp y₀) hy₀
  let inO : C(Short θ j H, O) :=
    ⟨fun z ↦ ⟨z.1, z.2.trans_lt one_half_lt_one⟩, continuous_subtype_val.subtype_mk _⟩
  let DT : C(Short θ j H × I, T) := (WeakEquivalence.PathSpace.homotopyOf fT c).comp
    ⟨fun q ↦ (inO q.1, unitInterval.symm q.2), by fun_prop⟩
  let D : C(Short θ j H × I, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(T, X)).comp DT
  have := compactSpace_short θ j hH
  obtain ⟨M, hM⟩ := exists_forall_mem_stage θ D
  have hcy : ∀ z : ShortSide θ j H, c (inO z) =
      WeakEquivalence.PathSpace.incl fT (y₀ ⟨inO z.1, z.2⟩) := fun z ↦ hca ⟨inO z.1, z.2⟩
  refine solvable_of_paths θ (f := f) hST j M k m γ H hγ hH hfac
    ((WeakEquivalence.PathSpace.retr fT).comp (c.comp inO)) D
    (y₀.comp ⟨fun q ↦ ⟨inO q.1.1, q.1.2⟩,
      (inO.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩)
    (fun z ↦ ?_) (fun z ↦ ?_) (fun _ ↦ hS _) (fun q ↦ (DT q).2) hM (fun _ ↦ rfl)
    (fun z ↦ ?_) (fun q ↦ ?_) (fun _ ↦ hS _) (by omega)
  · show ((c (inO z)).1.2 (unitInterval.symm 0)).1 = _
    rw [unitInterval.symm_zero]
    exact congrArg Subtype.val (hcb (inO z))
  · show ((c (inO z)).1.2 (unitInterval.symm 1)).1 = _
    rw [unitInterval.symm_one]
    exact congrArg Subtype.val (c (inO z)).2
  · exact (congrArg (WeakEquivalence.PathSpace.retr fT) (hcy z)).symm
  · show _ = ((c (inO q.1.1)).1.2 (unitInterval.symm q.2)).1
    rw [hcy q.1]
    rfl

end CobordismProgram.MadsenTillmann
