/-
Two parametrisations of the boundary torus of a three-manifold.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusHomeomorph

/-!
# Two parametrisations of a boundary torus

Two parametrisations of the boundary of a three-manifold by the torus `ℝ² / ℤ²` differ by a
homeomorphism of that torus.

## Main results

* `BorderedFloer.IsBorderedStructure.comp_torusChange`: a change of parametrisation leads from a
  parametrisation to another one with the same base point.
* `BorderedFloer.IsBorderedStructure.exists_isTorusChange_iff`: with the same base point, and if the
  homeomorphism preserves orientation, one is the other after a change of parametrisation.
-/

open Set Manifold Topology

noncomputable section

namespace BorderedFloer

open PuncturedTorus

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ φ' : ℝ × ℝ → M}

/-- The plane covers every point of the torus. -/
theorem toTorus_surjective : Function.Surjective toTorus := fun q =>
  let ⟨z, hz⟩ := FlatTorus.proj_surjective q
  ⟨planeEquiv.symm z, (congrArg FlatTorus.proj (planeEquiv.apply_symm_apply z)).trans hz⟩

/-- A change of parametrisation leads from a parametrisation to another one with the same base
point. -/
theorem IsBorderedStructure.comp_torusChange (h : IsBorderedStructure bd φ) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hH : IsTorusChange H) : IsBorderedStructure bd (φ ∘ H) ∧ (φ ∘ H) 0 = φ 0 := by
  refine ⟨{ h with
    continuous := h.continuous.comp H.continuous
    range_eq := (H.surjective.range_comp φ).trans h.range_eq
    apply_eq_iff := fun x y => ?_ }, congrArg φ hH.1⟩
  obtain ⟨-, g, -, hg⟩ := isTorusChange_iff_homeomorphPreserves.1 hH
  have key (x y : ℝ × ℝ) : (∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) ↔ toTorus y = toTorus x :=
    ⟨fun ⟨i, j, h⟩ => toTorus_eq_iff.2 ⟨(i, j), h⟩, fun h =>
      let ⟨p, hp⟩ := toTorus_eq_iff.1 h
      ⟨p.1, p.2, hp⟩⟩
  refine (h.apply_eq_iff _ _).trans ((key _ _).trans (Iff.trans ?_ (key x y).symm))
  exact (Eq.congr (hg y).symm (hg x).symm).trans g.injective.eq_iff

/-- A parametrisation of the boundary as an embedding of the torus. -/
theorem IsBorderedStructure.exists_isEmbedding (h : IsBorderedStructure bd φ) :
    ∃ f : FlatTorus 2 → M, IsEmbedding f ∧ range f = bd ∧ ∀ x, f (toTorus x) = φ x := by
  have := h.isTopologicalManifold.2.1
  have hs := toTorus_surjective
  have hq := isCoveringMap_toTorus.isQuotientMap hs
  have hφ (x y : ℝ × ℝ) : φ x = φ y ↔ toTorus x = toTorus y := by
    rw [eq_comm, h.apply_eq_iff, toTorus_eq_iff, Prod.exists]
    rfl
  let F : C(ℝ × ℝ, M) := ⟨φ, h.continuous⟩
  have hF : Function.FactorsThrough F toTorus := fun x y hxy => (hφ x y).2 hxy
  let f := hq.lift (f := ⟨_, hq.continuous⟩) F hF
  have hf (x) : f (toTorus x) = φ x :=
    DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) F hF) x
  refine ⟨f, (f.continuous.isClosedEmbedding (hs.forall₂.2 fun x y hxy => ?_)).isEmbedding, ?_, hf⟩
  · rwa [hf, hf, hφ] at hxy
  · rw [← hs.range_comp, ← h.range_eq]
    exact congrArg range (funext hf)

/-- **Two parametrisations of the boundary torus.** Parametrisations `φ` and `φ'` of the boundary of
`M` with the same base point differ by a homeomorphism `g` of the torus `ℝ² / ℤ²`.  It preserves
orientation exactly when `φ'` is `φ` after a change of parametrisation. -/
theorem IsBorderedStructure.exists_isTorusChange_iff (h : IsBorderedStructure bd φ)
    (h' : IsBorderedStructure bd φ') (h0 : φ' 0 = φ 0) : ∃ g : FlatTorus 2 ≃ₜ FlatTorus 2,
      (∀ x y, g (toTorus x) = toTorus y ↔ φ' x = φ y) ∧
        ((FlatTorus.orientation 2).HomeomorphPreserves (FlatTorus.orientation 2) g ↔
          ∃ H, IsTorusChange H ∧ φ' = φ ∘ H) := by
  obtain ⟨f, hf, hr, hfφ⟩ := h.exists_isEmbedding
  obtain ⟨f', hf', hr', hfφ'⟩ := h'.exists_isEmbedding
  let g : FlatTorus 2 ≃ₜ FlatTorus 2 := hf'.toHomeomorph.trans
    ((Homeomorph.setCongr (hr'.trans hr.symm)).trans hf.toHomeomorph.symm)
  have hg (x y) : g (toTorus x) = toTorus y ↔ φ' x = φ y := by
    rw [← hfφ, ← hfφ', Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_eq,
      Subtype.ext_iff]
    rfl
  refine ⟨g, hg, fun ho => ?_, ?_⟩
  · obtain ⟨H, hH, hgH⟩ := exists_isTorusChange_homeomorphPreserves ho
      (toTorus_zero ▸ (hg 0 0).2 h0)
    exact ⟨H, hH, funext fun x => (hg x (H x)).1 (hgH x)⟩
  · rintro ⟨H, hH, rfl⟩
    obtain ⟨-, k, hk, hkH⟩ := isTorusChange_iff_homeomorphPreserves.1 hH
    obtain rfl : k = g := Homeomorph.ext (toTorus_surjective.forall.2 fun x =>
      (hkH x).trans ((hg x (H x)).2 rfl).symm)
    exact hk

end BorderedFloer
