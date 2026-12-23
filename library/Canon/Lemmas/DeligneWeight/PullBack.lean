/-
Maps of compactified hypercoverings pull back cochains.
-/
import Canon.Lemmas.DeligneWeight.Refinement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Cochain

/-!
# Pull-backs along maps of compactified hypercoverings

A map `f : E → H` of compactified hypercoverings of a variety pulls back the cochains of `H` to
cochains of `E`.  The pull-back commutes with the coboundaries and with the pull-backs from the
variety, and it respects the canonical truncations.  So a class of weight at most `k` on `H` has
weight at most `k` on `E`.

## Main definitions

* `FurtherNotions.DeligneWeight.HypercoveringHom.pullBack f`: the pull-back of cochains.

## Main results

* `FurtherNotions.DeligneWeight.HypercoveringHom.coboundary_pullBack`
* `FurtherNotions.DeligneWeight.HypercoveringHom.weightLE_le`
-/

open AlgebraicTopology Module Topology

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

namespace FurtherNotions.DeligneWeight

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {E H : CompactifiedHypercovering X r}

namespace HypercoveringHom

theorem coboundary_apply (v : H.Cochain) (p : Fin (r + 1)) (b q : ℕ)
    (x : Fin (b + 1) → (H.levels.obj p).points) : H.coboundary v p b q x =
      H.simplexCoboundary v p b q x + (-1 : ℚ) ^ q • H.cechCoboundary v p b q x +
        (-1 : ℚ) ^ (q + b) • H.faceCoboundary v p b q x :=
  rfl

variable (f : HypercoveringHom E H)

/-- The maps of the levels are continuous. -/
theorem continuous (p : ℕ) (hp : p < r + 1) : Continuous (f.toFun p hp) :=
  FurtherTheory.continuous_of_isRegularPairMap (f.isRegular p hp)

/-- The maps of the parts of the levels that lie over the variety. -/
def openPartMap (p : Fin (r + 1)) : C(E.openPart p, H.openPart p) :=
  ⟨Subtype.map (Prod.map (f.toFun p p.2) id) fun y hy => (f.toBase_toFun p p.2 y.1).trans hy,
    ((f.continuous p p.2).prodMap continuous_id).subtype_map _⟩

/-- The **pull-back of cochains** along a map of hypercoverings. -/
def pullBack : H.Cochain →ₗ[ℚ] E.Cochain where
  toFun v p b q x := singularCochainMap ℚ ℚ q (f.openPartMap p) (v p b q (f.toFun p p.2 ∘ x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullBack_apply (v : H.Cochain) (p : Fin (r + 1)) (b q : ℕ)
    (x : Fin (b + 1) → (E.levels.obj p).points) : f.pullBack v p b q x =
      singularCochainMap ℚ ℚ q (f.openPartMap p) (v p b q (f.toFun p p.2 ∘ x)) :=
  rfl

/-- The pull-back commutes with the coboundaries. -/
theorem coboundary_pullBack (v : H.Cochain) :
    E.coboundary (f.pullBack v) = f.pullBack (H.coboundary v) := by
  have h0 : ∀ p q, singularCochainMap ℚ ℚ q (f.openPartMap p) 0 = 0 := fun p q => map_zero _
  have h1 : E.simplexCoboundary (f.pullBack v) = f.pullBack (H.simplexCoboundary v) := by
    funext p b q x
    cases q with
    | zero => exact (h0 p 0).symm
    | succ q => exact (singularCochainMap_singularCoboundary ..).symm
  have h2 : E.cechCoboundary (f.pullBack v) = f.pullBack (H.cechCoboundary v) := by
    funext p b q x
    cases b with
    | zero => exact (h0 p q).symm
    | succ b =>
      rw [pullBack_apply]
      simp only [CompactifiedHypercovering.cechCoboundary, map_sum, map_smul]
      rfl
  have h3 : E.faceCoboundary (f.pullBack v) = f.pullBack (H.faceCoboundary v) := by
    funext ⟨p, hp⟩ b q x
    cases p with
    | zero => exact (h0 _ q).symm
    | succ p =>
      rw [pullBack_apply]
      simp only [CompactifiedHypercovering.faceCoboundary, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => congrArg _ (funext fun σ => ?_)
      exact congrArg₂ (v _ b q) (funext fun k => (f.face_toFun p hp j (x k)).symm)
        (SingularSimplex.ext_toMap fun t => Subtype.ext
          (Prod.ext (f.face_toFun p hp j _).symm rfl))
  funext p b q x
  have h (w w' w'' : singularCochain (H.openPart p) ℚ q) (c d : ℚ) :
      singularCochainMap ℚ ℚ q (f.openPartMap p) (w + c • w' + d • w'') =
        singularCochainMap ℚ ℚ q (f.openPartMap p) w +
          c • singularCochainMap ℚ ℚ q (f.openPartMap p) w' +
            d • singularCochainMap ℚ ℚ q (f.openPartMap p) w'' := by
    rw [map_add, map_add, map_smul, map_smul]
  refine (coboundary_apply _ p b q x).trans (Eq.trans ?_ (h _ _ _ _ _).symm)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrFun (congrFun (congrFun (congrFun h1 p) b) q) x)
    (congrArg _ (congrFun (congrFun (congrFun (congrFun h2 p) b) q) x)))
    (congrArg _ (congrFun (congrFun (congrFun (congrFun h3 p) b) q) x))

/-- The pull-back from the variety to `H` and on to `E` is that to `E`. -/
theorem pullBack_pullback (i : ℕ) (a : singularCochain M ℚ i) :
    f.pullBack (H.pullback i a) = E.pullback i a := by
  funext p b q x
  rw [pullBack_apply]
  by_cases h : p = 0 ∧ b = 0 ∧ q = i
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [H.pullback_same, E.pullback_same]
    rfl
  · rw [H.pullback_ne a h, E.pullback_ne a h, map_zero]

/-- The pull-back respects the canonical truncations. -/
theorem pullBack_mem_truncation {m : ℤ} {w : H.Cochain} (hw : w ∈ H.truncation m) :
    f.pullBack w ∈ E.truncation m := by
  obtain ⟨N, hN, hw⟩ := hw
  refine ⟨fun p x => f.toFun p p.2 ⁻¹' N p (f.toFun p p.2 x),
    fun p x => (f.continuous p p.2).continuousAt (hN p _), fun p b q x =>
      singularCochainMap_mem_truncatedCochains ?_ (hw p b q (f.toFun p p.2 ∘ x))⟩
  exact fun y hy j => hy j

/-- **Weights along maps**: a class of weight at most `k` on a hypercovering has weight at most `k`
on every hypercovering that maps to it. -/
theorem weightLE_le {i : ℕ} {E H : CompactifiedHypercovering X (i + 1)}
    (f : HypercoveringHom E H) (k : ℕ) : H.weightLE k ≤ E.weightLE k := by
  refine Submodule.map_mono fun a ha => ?_
  rw [Submodule.mem_comap, Submodule.mem_sup] at ha ⊢
  obtain ⟨w, hw, _, ⟨v, rfl⟩, h⟩ := ha
  exact ⟨_, f.pullBack_mem_truncation hw, _, ⟨f.pullBack v, f.coboundary_pullBack v⟩,
    (f.pullBack.map_add w _).symm.trans ((congrArg f.pullBack h).trans (f.pullBack_pullback i a))⟩

end HypercoveringHom

end FurtherNotions.DeligneWeight
