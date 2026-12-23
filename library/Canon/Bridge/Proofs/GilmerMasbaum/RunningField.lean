/-
Fields along pieces of bands and along bands which run along them.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.FlatValues
import Canon.Lemmas.Skein.Relative.CollaredPieces

/-!
# Fields along pieces of bands

A field given on the points of a manifold is a field along a piece of a band at a parameter when
it is smooth along the middle line there and is not in the plane of the band.  If it is one along
all pieces at all inner parameters, it is a transverse field of every family of bands which runs
along the pieces.

## Main definitions

* `Canon.Skein.BoxAlgebra.pieceVel`, `Canon.Skein.BoxAlgebra.pieceWidth`: the two derivatives at
  a point of the middle line.
* `Canon.Skein.BoxAlgebra.IsFieldAlong`: fields along a piece.

## Main results

* `Canon.Skein.BoxAlgebra.isTransverseField_of_runsAlong`;
* `Canon.Skein.BoxAlgebra.coreSet_eq_of_runsAlong`: the points of the cores.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- The velocity of the middle line of a piece. -/
def pieceVel (r : ℝ × ℝ → M) (σ : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) ((1 : ℝ), (0 : ℝ))

variable (I) in
/-- The derivative of a piece across its middle line. -/
def pieceWidth (r : ℝ × ℝ → M) (σ : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) ((0 : ℝ), (1 : ℝ))

omit [IsManifold I ∞ M] in
/-- A piece run through at constant speed has proportional derivatives. -/
lemma pieceVel_pieceWidth_of_eventuallyEq {f g : ℝ × ℝ → M} {s σ v w : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (σ, 0))
    (h : f =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => g (σ + v * (q.1 - s), w * q.2)) :
    pieceVel I f s = v • pieceVel I g σ ∧ pieceWidth I f s = w • pieceWidth I g σ := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, L =
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ) := ⟨_, rfl⟩
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((σ + v * (q.1 - s), w * q.2) : ℝ × ℝ)) L (s, 0) :=
    hL ▸ ((((hasFDerivAt_fst).sub_const s).const_mul v).const_add σ).prodMk
      (hasFDerivAt_snd.const_mul w)
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (σ + v * (s - s), w * 0) := by
    simpa using hg
  have hd := h.mfderiv_eq.trans (hg'.hasMFDerivAt.comp ((s, 0) : ℝ × ℝ) hA.hasMFDerivAt).mfderiv
  have key : ∀ u : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) u : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I g (σ, 0) (L u) := fun u => by
    rw [hd, show ((σ, 0) : ℝ × ℝ) = (σ + v * (s - s), w * 0) by simp]
    rfl
  refine ⟨?_, ?_⟩
  · refine (key (1, 0)).trans ?_
    rw [show L (1, 0) = v • ((1, 0) : ℝ × ℝ) by simp [hL]]
    exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (σ, 0)) v _
  · refine (key (0, 1)).trans ?_
    rw [show L (0, 1) = w • ((0, 1) : ℝ × ℝ) by simp [hL]]
    exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (σ, 0)) w _

variable (I) in
/-- The field `W`, given on the points, is smooth along the middle line of the piece `r` near the
parameter `σ` and is not in the plane of the piece there. -/
structure IsFieldAlong (r : ℝ × ℝ → M) (σ : ℝ) (W : M → E) : Prop where
  /-- The piece is smooth there. -/
  piece_smooth : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0)
  /-- The field is smooth along the middle line. -/
  smooth : ContMDiffAt 𝓘(ℝ) I.tangent ∞
    (fun s => (⟨r (s, 0), W (r (s, 0))⟩ : TangentBundle I M)) σ
  /-- Velocity, width and field are independent. -/
  independent : LinearIndependent ℝ (M := E) ![pieceVel I r σ, pieceWidth I r σ, W (r (σ, 0))]

omit [IsManifold I ∞ M] in
/-- A triple stays independent when the first two vectors are scaled. -/
lemma linearIndependent_smul_pair {a b c : E} {v w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : LinearIndependent ℝ ![a, b, c]) : LinearIndependent ℝ ![v • a, w • b, c] := by
  have h' := h.units_smul ![Units.mk0 v hv, Units.mk0 w hw, 1]
  convert h' using 1
  funext i
  fin_cases i <;> simp [Units.smul_def]

/-- A field along a piece is one along every piece that runs along it. -/
theorem IsFieldAlong.of_eventuallyEq {r f : ℝ × ℝ → M} {s σ v w : ℝ} {W : M → E}
    (h : IsFieldAlong I r σ W) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : f =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => r (σ + v * (q.1 - s), w * q.2)) :
    IsFieldAlong I f s W := by
  have hA : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : ℝ × ℝ => ((σ + v * (q.1 - s), w * q.2) : ℝ × ℝ)) (s, 0) :=
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => ((σ + v * (q.1 - s), w * q.2) : ℝ × ℝ) by
      fun_prop).contMDiff.contMDiffAt
  have hfs : f (s, 0) = r (σ, 0) := by simpa using he.eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · refine ((h.piece_smooth.comp_of_eq hA (by simp))).congr_of_eventuallyEq ?_
    exact he
  · have hline : Tendsto (fun x : ℝ => ((x, 0) : ℝ × ℝ)) (𝓝 s) (𝓝 (s, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto s
    have hA1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ => σ + v * (x - s)) s :=
      (show ContDiff ℝ ∞ fun x : ℝ => σ + v * (x - s) by fun_prop).contMDiff.contMDiffAt
    refine (h.smooth.comp_of_eq hA1 (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hline.eventually he] with x hx
    simp only [comp_apply]
    simp only [mul_zero] at hx
    rw [hx]
  · obtain ⟨h1, h2⟩ := pieceVel_pieceWidth_of_eventuallyEq
      (h.piece_smooth.mdifferentiableAt (by simp)) he
    rw [h1, h2, hfs]
    exact linearIndependent_smul_pair hv hw h.independent

variable {ι : Type*} {n : ℕ} {c : Fin n → ℝ × ℝ → M} {dr : ι → Set ℝ} {r : ι → ℝ × ℝ → M}

/-- **Fields along pieces are transverse fields of bands running along them**: it is enough to
look at the inner parameters of the pieces. -/
theorem isTransverseField_of_runsAlong
    (hrun : _root_.Skein.RunsAlong (fun _ => univ) c dr r) {W : M → E}
    (hW : ∀ y, ∀ σ ∈ interior (dr y), IsFieldAlong I (r y) σ W) : IsTransverseField I c W := by
  have key : ∀ i s, IsFieldAlong I (c i) s W := by
    intro i s
    obtain ⟨y, σ, v, g, hv, hg, hev⟩ := hrun.1 i s trivial
    have hin : σ ∈ interior (dr y) := by
      have hline : Tendsto (fun x : ℝ => ((s + (x - σ) / v, 0) : ℝ × ℝ)) (𝓝 σ) (𝓝 (s, 0)) := by
        refine Continuous.tendsto' (by fun_prop) _ _ ?_
        simp
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hline.eventually hev] with x hx
      have := (hx trivial).1
      rwa [show σ + v * (s + (x - σ) / v - s) = x by field_simp; ring] at this
    exact (hW y σ hin).of_eventuallyEq hv (fun h => by simp [h] at hg)
      (hev.mono fun q hq => (hq trivial).2)
  exact ⟨fun i s => (key i s).smooth, fun i s => (key i s).independent⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The cores of bands running along pieces are the middle lines of the pieces. -/
theorem coreSet_eq_of_runsAlong (hrun : _root_.Skein.RunsAlong (fun _ => univ) c dr r) :
    coreSet c = ⋃ y, (fun σ => r y (σ, 0)) '' dr y := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, s, rfl⟩
    obtain ⟨y, σ, v, g, -, -, hev⟩ := hrun.1 i s trivial
    obtain ⟨h1, h2⟩ := hev.self_of_nhds trivial
    refine mem_iUnion.2 ⟨y, σ, by simpa using h1, ?_⟩
    simpa using h2.symm
  · refine iUnion_subset fun y => ?_
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨i, s, -, hs⟩ := hrun.2 y σ hσ
    exact ⟨i, s, hs⟩

end Canon.Skein.BoxAlgebra

end
