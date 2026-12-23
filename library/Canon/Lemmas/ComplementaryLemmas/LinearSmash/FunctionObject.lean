import Canon.Lemmas.ComplementaryLemmas.LinearSmash.ActionPoints
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Composition
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.Function
import Canon.Lemmas.Spectrum.ExternalPairing

/-!
# Semilinear functions between `𝕃`-spectra

This file concerns the semilinear functions from the points of `N` to those of `P`, for
`𝕃`-spectra `N` and `P`.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree FoundationalLemmas
open CoordinateFree.ExternalPairing (part)
open CoordinateFree.IndexingSet (mapIsometry)
open ComplementaryLemmas.FunctionSpectrum (functionSpectrum)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} (e : (PiLp 2 fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)
  (N P : LSpectrum 𝕃)

/-- The spectrum of the semilinear functions. -/
def semilinearMaps : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U) :=
  part (functionSpectrum (overPoint e) (fun _ : Fin 1 => N.A.obj) P.A)
    (fun V (f : Maps e N P V) => IsSemilinear e V f.toFun) isSemilinear_base
    (fun _ _ h _ a hf => Maps.isSemilinear_suspend h hf a)
    (fun _ _ h _ hf => Maps.isSemilinear_of_suspend h hf)

variable {e N P} {V W : Level U}

/-- The semilinear function of a point. -/
def evalAt (f : (semilinearMaps e N P).obj.space V) :
    (pointSystem N).Point → (pointSystem P).Point :=
  Maps.toFun f.1

theorem evalAt_injective : Function.Injective (evalAt (e := e) (N := N) (P := P) (V := V)) :=
  fun _ _ h => Subtype.ext (Maps.toFun_injective h)

theorem isSemilinear_evalAt (f : (semilinearMaps e N P).obj.space V) :
    IsSemilinear e V (evalAt f) :=
  f.2

/-- Every semilinear function is a point. -/
theorem exists_evalAt_eq [IsUniverse U] {g : (pointSystem N).Point → (pointSystem P).Point}
    (hg : IsSemilinear e V g) : ∃ f : (semilinearMaps e N P).obj.space V, evalAt f = g := by
  obtain ⟨f, rfl⟩ := exists_toFun_eq hg
  exact ⟨⟨f, hg⟩, rfl⟩

/-- The function of the base point. -/
theorem evalAt_base (y : (pointSystem N).Point) :
    evalAt ((semilinearMaps e N P).obj.base V) y =
      pointOf P (P.A.obj.base (sumLevel e V ((pointSystem N).level y))) :=
  rfl

/-- The function of the value of a structure map. -/
theorem evalAt_structureMap (h : V.1 ≤ W.1) (f : (semilinearMaps e N P).obj.space V)
    (a : ↥(W.1 ⊓ V.1ᗮ)) (y : (pointSystem N).Point) :
    evalAt ((semilinearMaps e N P).obj.structureMap V W h (f, OnePoint.some a)) y =
      (pointSystem P).push (sumLevel e W ((pointSystem N).level y)) (pair e a 0) (evalAt f y) :=
  Maps.toFun_suspend h _ a y

/-- A family of semilinear functions is continuous if and only if its values on continuous families
are. -/
theorem continuous_evalAt_iff {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : K → (semilinearMaps e N P).obj.space V} : Continuous f ↔ ∀ (L : Type u)
      [TopologicalSpace L] [CompactSpace L] [T2Space L] (y : L → (pointSystem N).Point),
        (pointSystem N).IsFamily y →
          (pointSystem P).IsFamily fun p : K × L => evalAt (f p.1) (y p.2) := by
  refine Iff.trans continuous_induced_rng (Maps.continuous_iff (φ := fun k => (f k).1))

/-- Equal semilinear functions of equal levels. -/
theorem heq_of_evalAt {f : (semilinearMaps e N P).obj.space V}
    {f' : (semilinearMaps e N P).obj.space W} (h : V = W) (h' : ∀ y, evalAt f y = evalAt f' y) :
    f ≍ f' := by
  subst h
  exact heq_of_eq (evalAt_injective (funext h'))

/-! ### Sums of isometries in families -/

section Bundle

variable {K L : Type u} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace L] [CompactSpace L]
  (k : C(K, LinearIsometrySpace U U))

/-- The vectors of the complement of `V ⊕ V'` in `W ⊕ V'`. -/
theorem eq_pair_zero {V V' W : Level U} (h : V.1 ≤ W.1) {u : U}
    (hu : u ∈ (sumLevel e W V').1 ⊓ (sumLevel e V V').1ᗮ) :
    pair e (e.symm u 0) 0 = u ∧ e.symm u 0 ∈ W.1 ⊓ V.1ᗮ := by
  obtain ⟨a, b, rfl⟩ := exists_pair e u
  obtain ⟨⟨-, ha⟩, -, hb, hb'⟩ := pair_mem_complement.1 ⟨sumLevel_mono h le_rfl, hu⟩
  obtain rfl : b = 0 := inner_self_eq_zero (𝕜 := ℝ).1 (hb' b hb)
  have : e.symm (pair e a 0) 0 = a := by
    rw [pair, e.symm_apply_apply]
    rfl
  rw [this]
  exact ⟨rfl, ha⟩

end Bundle

/-! ### The action on semilinear functions -/

variable [IsUniverse U]

theorem exists_evalAt_act (k : U →ₗᵢ[ℝ] U) (f : (semilinearMaps e N P).obj.space V) :
    ∃ f' : (semilinearMaps e N P).obj.space (mapIsometry k V), evalAt f' = fun y =>
      (pointSystem P).act (sum e k 1) (evalAt f y) :=
  exists_evalAt_eq ((isSemilinear_evalAt f).act_left k)

/-- The action of an isometry on a semilinear function. -/
def actOn (k : U →ₗᵢ[ℝ] U) (f : (semilinearMaps e N P).obj.space V) :
    (semilinearMaps e N P).obj.space (mapIsometry k V) :=
  (exists_evalAt_act k f).choose

theorem evalAt_actOn (k : U →ₗᵢ[ℝ] U) (f : (semilinearMaps e N P).obj.space V)
    (y : (pointSystem N).Point) :
    evalAt (actOn k f) y = (pointSystem P).act (sum e k 1) (evalAt f y) :=
  congrFun (exists_evalAt_act k f).choose_spec y

/-- The action fixes the base points. -/
theorem actOn_base (k : U →ₗᵢ[ℝ] U) (V : Level U) :
    actOn k ((semilinearMaps e N P).obj.base V) = (semilinearMaps e N P).obj.base _ :=
  evalAt_injective (funext fun y => by
    rw [evalAt_actOn, evalAt_base, evalAt_base, act_base, mapIsometry_sum, mapIsometry_one])

end ComplementaryLemmas.LinearSmash
