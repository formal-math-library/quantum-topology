/-
The values of chains of cells between boundary objects without circles.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.BoundaryValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.GlueValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.Invariance
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains

/-!
# Values of chains

As the values of cells respect the relations between cells they extend to chains, where they add
degrees, commute with the differentials and turn gluing into composition.

## Main definitions

* `ChainFactorization.valueChains`: the value of a chain.

## Main results

* `valueChains_mem`, `d_value_eq_valueChains`, `valueChains_glueSum`.
-/

universe w u v

noncomputable section

namespace ChainFactorization

open UnitalExtendedCalabiYau UnitalExtendedCalabiYau.Emitter UnitalExtendedCalabiYau.Absorber

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim) {α β γ : OpenClosedBoundary L}
  (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hγ : γ.numClosed = 0)

include hα hβ in
/-- The value of a cell has the degree of the cell. -/
theorem CellList.IsNodal.value_mem {l : CellList α β} (hl : l.IsNodal) {p : ℤ}
    {x : Φ.obj (openIntervals α)} (hx : x ∈ Φ.deg _ p) :
    l.value (discValues Φ) x ∈ Φ.deg (openIntervals β) (p + l.degree dim) := by
  obtain ⟨hA, hE⟩ := hl.totalDeg_phases (Φ := Φ) hα (List.Subset.refl l)
  have h := phaseMap_mem (cs := l.emitters Φ) (fs := l.absorbers (discValues Φ))
    (T := outTags β) (Φ.perm_mem (IntervalPerm.ofEq l.map_snd_inTags.symm) hx)
  rw [CellList.emitters, hA, hE, add_assoc, ← CellList.degree_eq_add hα hβ l] at h
  simp only [CellList.value, LinearMap.smul_apply, LinearMap.comp_apply]
  exact zsmul_mem (Φ.perm_mem _ h) _

/-- The value of a chain: the linear map that is the value of a cell at its class. -/
def valueChains :
    SurfaceChains K dim α β →ₗ[K] Φ.obj (openIntervals α) →ₗ[K] Φ.obj (openIntervals β) :=
  liftChains (CellList.value (discValues Φ)) (CellList.respectsRelations_value hα hβ)

/-- The value of the chain of a cell is the value of the cell. -/
theorem valueChains_chainClass {l : CellList α β} (hl : l.IsNodal) :
    valueChains Φ hα hβ (chainClass K dim l) = l.value (discValues Φ) :=
  liftChains_chainClass _ hl

/-- The value of a chain of degree `m` has degree `m`. -/
theorem valueChains_mem {m p : ℤ} {c : SurfaceChains K dim α β}
    (hc : c ∈ chainsOfDegree K dim α β m) {x : Φ.obj (openIntervals α)} (hx : x ∈ Φ.deg _ p) :
    valueChains Φ hα hβ c x ∈ Φ.deg (openIntervals β) (p + m) :=
  mem_of_mem_chainsOfDegree ((valueChains Φ hα hβ).flip x) _ (fun l hl el => by
    rw [LinearMap.flip_apply, valueChains_chainClass Φ hα hβ hl, ← el]
    exact hl.value_mem Φ hα hβ hx) hc

/-- The value commutes with the differentials: the value of the boundary is the commutator. -/
theorem d_value_eq_valueChains {l : CellList α β} (hl : l.IsNodal)
    (x : Φ.obj (openIntervals α)) :
    Φ.d _ (l.value (discValues Φ) x) =
      valueChains Φ hα hβ (l.boundarySum K dim) x +
        (l.degree dim).negOnePow • l.value (discValues Φ) (Φ.d _ x) := by
  rw [CellList.IsNodal.d_value hl hα hβ x, add_comm]
  congr 1
  rw [CellList.boundarySum, map_signedSum, ← LinearMap.applyₗ_apply_apply (R := K),
    map_signedSum]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  simp only [Function.comp_apply, LinearMap.applyₗ_apply_apply]
  rw [valueChains_chainClass Φ hα hβ (CellList.isNodal_boundaryTerms dim hl ht).1]

include hβ in
/-- The value of a composite is the composite of the values. -/
theorem valueChains_glueSum {l : CellList α β} (hl : l.IsNodal) {r : CellList β γ}
    (hr : r.IsNodal) :
    valueChains Φ hα hγ (l.glueSum K dim r) =
      r.value (discValues Φ) ∘ₗ l.value (discValues Φ) := by
  rw [glueSum_eq_chainClass K dim hβ, valueChains_chainClass Φ hα hγ (hl.openGlue hβ hr)]
  exact LinearMap.ext fun x => hl.value_openGlue Φ hr hα hβ hγ x

end ChainFactorization
