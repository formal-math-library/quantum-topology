/-
Structures pulled back along maps with given bijections of tangent spaces.
-/
import Canon.Lemmas.Bordism.Torus.StructuredSubset
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Pulling back a structure

A continuous map of a submanifold `M` into a manifold with a structure, and a continuous family of
linear maps that maps the tangent space of `M` at each point injectively into the tangent space at
the image, give a structure on `M` when the dimensions agree.  The linear maps need not be the
derivative of the map.

## Main definitions

* `HigherBord.StructuredSubset.comap`: the structure pulled back.
-/

open Bundle Set Function

namespace HigherBord.StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  (N : StructuredSubset F E n V') {M : Set V} (hM : IsSubmanifold n M) {g : V → V'}
  (hgM : ∀ v ∈ M, g v ∈ N.carrier) {L : V → V →L[ℝ] V'}
  (hmem : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u ∈ tangentSpace N.carrier (g v))
  (hinj : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u = 0 → u = 0)

/-- The isomorphism of the tangent spaces given by the linear maps. -/
noncomputable def comapTangentEquiv (v : M) :
    tangentSpace M (v : V) ≃ₗ[ℝ] tangentSpace N.carrier (g v) :=
  LinearEquiv.ofBijective ((L v : V →ₗ[ℝ] V').restrict (hmem v v.2)) <| by
    have hi : Injective ((L v : V →ₗ[ℝ] V').restrict (hmem v v.2)) :=
      (injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext
        (hinj v v.2 u u.2 (congrArg Subtype.val hu))
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
    rw [finrank_tangentSpace hM v.2, finrank_tangentSpace N.isSubmanifold (hgM v v.2)]

/-- The structure on `M` pulled back along the map and the linear maps. -/
noncomputable def comap (hg : ContinuousOn g M) (hL : ContinuousOn L M) :
    StructuredSubset F E n V where
  carrier := M
  isSubmanifold := hM
  base v := N.base ⟨g v, hgM v v.2⟩
  continuous_base := N.continuous_base.comp (hg.domRestrict.subtype_mk _)
  triv v := (N.comapTangentEquiv hM hgM hmem hinj v).trans (N.triv ⟨g v, hgM v v.2⟩)
  continuous_triv := by
    let φ : {w : V × V // w.1 ∈ M ∧ w.2 ∈ tangentSpace M w.1} →
        {w : V' × V' // w.1 ∈ N.carrier ∧ w.2 ∈ tangentSpace N.carrier w.1} :=
      fun q => ⟨(g q.1.1, L q.1.1 q.1.2), hgM _ q.2.1, hmem _ q.2.1 _ q.2.2⟩
    have hc : Continuous fun q : {w : V × V // w.1 ∈ M ∧ w.2 ∈ tangentSpace M w.1} =>
        (⟨q.1.1, q.2.1⟩ : M) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have hφ : Continuous φ := Continuous.subtype_mk
      ((hg.domRestrict.comp hc).prodMk
        ((hL.domRestrict.comp hc).clm_apply (continuous_snd.comp continuous_subtype_val))) _
    exact N.continuous_triv.comp hφ

end HigherBord.StructuredSubset
