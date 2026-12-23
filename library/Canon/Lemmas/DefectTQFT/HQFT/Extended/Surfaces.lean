/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.UnionDiffeomorph
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Empty

/-!
# Unions of extended surfaces in a theory with gluing anomaly

Direct sums of Lagrangian subspaces make disjoint unions of extended X-surfaces; the identification
of the space of an empty surface with the ground ring is natural and multiplicative.

## Main definitions

* `ShortProofs.SurgeryHQFT.unionSurface`: the union with the direct sum of the two subspaces.

## Main results

* `ShortProofs.SurgeryHQFT.exists_iso_of_unions`: isomorphic pieces have isomorphic unions.
* `ShortProofs.SurgeryHQFT.unitIso_act`: naturality on empty surfaces.
* `ShortProofs.SurgeryHQFT.unitIso_tensorIso_symm`: multiplicativity on empty surfaces.
-/

open Set Topology AlgebraicTopology HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe v w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- A diffeomorphism of surfaces is surjective on cohomology classes. -/
theorem surjective_map_diffeomorph {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] (f : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N) :
    Function.Surjective (singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(M, N))) :=
  CGP.surjective_map_of_leftInverse ⟨f, f.continuous⟩ ⟨f.symm, f.symm.continuous⟩
    f.symm_apply_apply

/-- The orientation of the tangent spaces for the reversed signs is the reversed one. -/
theorem _root_.HQFT.ManifoldOrientation.toOrientation_reverse {n : ℕ} {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] (o : ManifoldOrientation I N) :
    o.reverse.toOrientation = -o.toOrientation := by
  refine Manifold.Orientation.ext fun m => ?_
  let e := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
  show (if -o.sign m = 1 then e else -e) = -(if o.sign m = 1 then e else -e)
  rcases Int.units_eq_one_or (o.sign m) with h | h
  · rw [h, if_neg (by decide), if_pos rfl]
  · rw [h, if_pos (by decide), if_neg (by decide)]
    exact (_root_.Orientation.neg_neg_eq e).symm

/-- An X-homeomorphism preserves the orientations of the closed surfaces. -/
theorem preserves_toClosedSurface {M N : XManifold.{0} X x 2} {f : M.M → N.M}
    (hf : M.orientation.IsPreserving N.orientation f) :
    M.orientation.toOrientation.Preserves N.orientation.toOrientation f :=
  fun m => (ManifoldOrientation.preservesAt_toOrientation_iff M.orientation N.orientation m).2
    (hf m)

/-- An orientation-preserving diffeomorphism of closed surfaces carries the intersection form
with each of its Lagrangian subspaces. -/
theorem isLagrangianB_comap_diffeomorph {S T : BordismB.ClosedOrientedManifold 2}
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier) (hf : S.orientation.Preserves T.orientation f)
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L) :
    T.IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) := by
  obtain ⟨β, ⟨z, hz, hβ⟩, hiso, hmax⟩ := hL
  let φ := singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(S.carrier, T.carrier))
  refine ⟨β.compl₁₂ φ φ, ⟨singularChainPush (1 + 1) ⟨f, f.continuous⟩ z, hz.push_diffeomorph f hf,
      fun a b => ?_⟩, fun a ha b hb => hiso _ ha _ hb, fun L' hle hL' a ha => ?_⟩
  · refine (hβ (singularCocycleMap ℝ ℝ 1 ⟨f, f.continuous⟩ a)
      (singularCocycleMap ℝ ℝ 1 ⟨f, f.continuous⟩ b)).trans ?_
    rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainMap_cochainCup]
    rfl
  · refine hmax (L'.map φ) (fun b hb => ?_) ?_ ⟨a, ha, rfl⟩
    · obtain ⟨c, rfl⟩ := surjective_map_diffeomorph f b
      exact ⟨c, hle hb, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      exact hL' c hc d hd

/-- Subspaces transported along an X-homeomorphism stay Lagrangian. -/
theorem isLagrangianB_comap_xHomeomorph {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) :
    (toClosedSurface N).IsLagrangianB (L.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(M.M, N.M)))) :=
  isLagrangianB_comap_diffeomorph (S := toClosedSurface M) (T := toClosedSurface N)
    f.toDiffeomorph (preserves_toClosedSurface (M := M) (N := N) (f := f.toDiffeomorph)
      f.isPreserving) hL

/-- The direct sum of the subspaces of the pieces of a disjoint union is Lagrangian. -/
theorem isLagrangianB_union (M N : ExtendedXSurface X x) (L : XManifold.{0} X x 2)
    (D : M.toXManifold.DisjointUnion N.toXManifold L) :
    (toClosedSurface L).IsLagrangianB
      (M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
        N.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩)) := by
  obtain ⟨Φ, hΦ, hpres⟩ := Manifold.Orientation.exists_diffeomorph_sum
    D.isLocalDiffeomorph_i.contMDiff D.isLocalDiffeomorph_j.contMDiff D.injective_i D.injective_j
    (preserves_toClosedSurface D.isPreserving_i) (preserves_toClosedSurface D.isPreserving_j)
    D.isCompl_range
  have h := isLagrangianB_comap_diffeomorph
    (S := (toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold))
    (T := toClosedSurface L) Φ hpres (M.isLagrangian.sum N.isLagrangian)
  suffices heq : M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
      N.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩) =
      (BordismB.sumLagrangian (M := toClosedSurface M.toXManifold)
        (M' := toClosedSurface N.toXManifold) M.lagrangian N.lagrangian).comap
        (singularCohomologyB.map ℝ ℝ 1
          (⟨Φ, Φ.continuous⟩ : C(M.toXManifold.M ⊕ N.toXManifold.M, L.M))) by
    exact heq.symm ▸ h
  have hi : (⟨Φ, Φ.continuous⟩ : C(M.toXManifold.M ⊕ N.toXManifold.M, L.M)).comp
      ⟨Sum.inl, continuous_inl⟩ = ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun m => congrFun hΦ (Sum.inl m)
  have hj : (⟨Φ, Φ.continuous⟩ : C(M.toXManifold.M ⊕ N.toXManifold.M, L.M)).comp
      ⟨Sum.inr, continuous_inr⟩ = ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩ :=
    ContinuousMap.ext fun m => congrFun hΦ (Sum.inr m)
  rw [← hi, ← hj, singularCohomologyB.map_comp, singularCohomologyB.map_comp,
    Submodule.comap_comp, Submodule.comap_comp]
  rfl

/-- **Isomorphic pieces have isomorphic disjoint unions.** -/
theorem exists_iso_of_unions {M N L M' N' L' : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.Iso M') (g : N.Iso N') :
    ∃ h : L.Iso L',
      (∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
        D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m)) ∧
      ∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
        D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m) := by
  obtain ⟨h, hi, hj⟩ := exists_xHomeomorph_of_unions D.toDisjointUnion D'.toDisjointUnion
    f.toXHomeomorph g.toXHomeomorph
  refine ⟨⟨h, ?_⟩, hi, hj⟩
  let H : C(L.toXManifold.M, L'.toXManifold.M) := ⟨h.toDiffeomorph, h.toDiffeomorph.continuous⟩
  have ei : H.comp
      ⟨D.toDisjointUnion.i, D.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩
      = (⟨D'.toDisjointUnion.i, D'.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩ :
          C(_, L'.toXManifold.M)).comp
        ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext hi
  have ej : H.comp
      ⟨D.toDisjointUnion.j, D.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩
      = (⟨D'.toDisjointUnion.j, D'.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩ :
          C(_, L'.toXManifold.M)).comp
        ⟨g.toXHomeomorph.toDiffeomorph, g.toXHomeomorph.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext hj
  have inj : ∀ {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
      [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] (f : A ≃ₘ⟮𝓡 2, 𝓡 2⟯ B),
      Function.Injective (singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(A, B))) :=
    fun f y z hyz => by
      have e : (⟨f, f.continuous⟩ : C(_, _)).comp ⟨f.symm, f.symm.continuous⟩ =
          ContinuousMap.id _ := ContinuousMap.ext f.apply_symm_apply
      simpa [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e,
        singularCohomologyB.map_id] using
        congrArg (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) hyz
  refine Eq.trans (congrArg (Submodule.map _) ?_)
    (Submodule.map_comap_eq_of_surjective (surjective_map_diffeomorph h.toDiffeomorph) L.lagrangian)
  rw [D'.lagrangian_eq, D.lagrangian_eq, ← f.map_lagrangian, ← g.map_lagrangian,
    Submodule.comap_inf, ← Submodule.comap_comp, ← Submodule.comap_comp,
    ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp, ei, ej,
    singularCohomologyB.map_comp, singularCohomologyB.map_comp, Submodule.comap_comp,
    Submodule.comap_comp, Submodule.comap_map_eq_of_injective (inj _),
    Submodule.comap_map_eq_of_injective (inj _)]

/-- Restricting in two steps is restricting along the composite. -/
theorem comap_comap_map {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(B, C)) (i : C(A, B)) (j : C(A, C)) (h : ∀ a, f (i a) = j a)
    (V : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    (V.comap (singularCohomologyB.map ℝ ℝ 1 i)).comap (singularCohomologyB.map ℝ ℝ 1 f) =
      V.comap (singularCohomologyB.map ℝ ℝ 1 j) := by
  obtain rfl : f.comp i = j := ContinuousMap.ext h
  rw [← Submodule.comap_comp, ← singularCohomologyB.map_comp]

/-- Restricting in two steps, the composite written out. -/
theorem comap_comap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(B, C)) (i : C(A, B))
    (V : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    (V.comap (singularCohomologyB.map ℝ ℝ 1 i)).comap (singularCohomologyB.map ℝ ℝ 1 f) =
      V.comap (singularCohomologyB.map ℝ ℝ 1 (f.comp i)) :=
  comap_comap_map f i (f.comp i) (fun _ => rfl) V

/-- Along a diffeomorphism, the image of a subspace is its preimage along the inverse. -/
theorem map_diffeomorph_eq_comap {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] (e : A ≃ₘ⟮𝓡 2, 𝓡 2⟯ B)
    (V : Submodule ℝ (singularCohomologyB ℝ B ℝ 1)) :
    V.map (singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩) =
      V.comap (singularCohomologyB.map ℝ ℝ 1 ⟨e.symm, e.symm.continuous⟩) := by
  have h₁ : ∀ c, singularCohomologyB.map ℝ ℝ 1 ⟨e.symm, e.symm.continuous⟩
      (singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩ c) = c := fun c => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have : (⟨e, e.continuous⟩ : C(A, B)).comp ⟨e.symm, e.symm.continuous⟩ = ContinuousMap.id B :=
      ContinuousMap.ext e.apply_symm_apply
    rw [this, singularCohomologyB.map_id, LinearMap.id_apply]
  have h₂ : ∀ c, singularCohomologyB.map ℝ ℝ 1 ⟨e, e.continuous⟩
      (singularCohomologyB.map ℝ ℝ 1 ⟨e.symm, e.symm.continuous⟩ c) = c := fun c => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    have : (⟨e.symm, e.symm.continuous⟩ : C(B, A)).comp ⟨e, e.continuous⟩ = ContinuousMap.id A :=
      ContinuousMap.ext e.symm_apply_apply
    rw [this, singularCohomologyB.map_id, LinearMap.id_apply]
  ext c
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Submodule.mem_comap, h₁]
    exact hb
  · exact fun hc => ⟨_, hc, h₂ c⟩

/-- The union of two extended surfaces, with the direct sum of their Lagrangian subspaces. -/
@[reducible] def unionSurface (M N : ExtendedXSurface X x) {L : XManifold.{0} X x 2}
    (D : M.toXManifold.DisjointUnion N.toXManifold L) : ExtendedXSurface X x :=
  ⟨L, _, isLagrangianB_union M N L D⟩

/-- The data of `ShortProofs.SurgeryHQFT.unionSurface`. -/
def unionData (M N : ExtendedXSurface X x) {L : XManifold.{0} X x 2}
    (D : M.toXManifold.DisjointUnion N.toXManifold L) :
    M.DisjointUnion N (unionSurface M N D) :=
  ⟨D, rfl⟩

/-- The identity isomorphism of an extended surface. -/
def isoRefl (M : ExtendedXSurface X x) : M.Iso M where
  toXHomeomorph := XManifold.XHomeomorph.refl M.toXManifold
  map_lagrangian := by
    have h : singularCohomologyB.map ℝ ℝ 1
        (⟨(XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph,
          (XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph.continuous⟩ :
          C(M.toXManifold.M, M.toXManifold.M)) = LinearMap.id :=
      singularCohomologyB.map_id ℝ ℝ 1 (X := M.toXManifold.M)
    rw [h, Submodule.map_id]

/-- The inverse of an isomorphism of extended surfaces. -/
def isoSymm {M N : ExtendedXSurface X x} (e : M.Iso N) : N.Iso M where
  toXHomeomorph := e.toXHomeomorph.symm
  map_lagrangian := by
    refine (map_diffeomorph_eq_comap e.toXHomeomorph.symm.toDiffeomorph M.lagrangian).trans ?_
    rw [← e.map_lagrangian, map_diffeomorph_eq_comap]
    refine (comap_comap_map _ _ (ContinuousMap.id _)
      (fun m => e.toXHomeomorph.toDiffeomorph.apply_symm_apply m) _).trans ?_
    rw [singularCohomologyB.map_id, Submodule.comap_id]

variable {k : Type w} [CommRing k] (E : ExtendedHQFT X x k)

/-- An isomorphism that moves no point acts as the identity. -/
theorem act_eq_refl {M : ExtendedXSurface X x} (e : M.Iso M)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = m) (a : E.space M) : E.act e a = a := by
  have h := E.act_comp e e e fun m => by simp [he]
  exact ((E.act e).injective (LinearEquiv.congr_fun h a).symm)

/-- The action of an inverse. -/
theorem act_symm_apply {M N : ExtendedXSurface X x} (e : M.Iso N) (a : E.space N) :
    E.act (isoSymm e) a = (E.act e).symm a := by
  refine ((E.act e).eq_symm_apply).2 ?_
  have h := E.act_comp (isoSymm e) e (isoRefl N) fun m =>
    (e.toXHomeomorph.toDiffeomorph.apply_symm_apply m).symm
  exact (LinearEquiv.congr_fun h a).symm.trans (act_eq_refl E _ (fun _ => rfl) a)

/-- An empty extended surface is its own double. -/
def selfUnion (M : ExtendedXSurface X x) (h : IsEmpty M.toXManifold.M) : M.DisjointUnion M M where
  toDisjointUnion := FieldTheoryResults.HQFTUnique.selfUnion M.toXManifold h
  lagrangian_eq := by
    have : IsEmpty (toClosedSurface M.toXManifold).carrier := h
    have : Subsingleton (singularCohomologyB ℝ M.toXManifold.M ℝ 1) :=
      subsingleton_singularCohomology_of_subsingleton ℝ M.toXManifold.M ℝ one_ne_zero
    exact Subsingleton.elim _ _

/-- In a union of an empty surface with itself a vector is joined to the unit. -/
theorem tensorIso_selfUnion (M : ExtendedXSurface X x) (h : IsEmpty M.toXManifold.M)
    (a : E.space M) : E.tensorIso (selfUnion M h) a = a ⊗ₜ (E.unitIso M h).symm 1 := by
  apply (TensorProduct.congr (LinearEquiv.refl k (E.space M)) (E.unitIso M h)).injective
  apply (TensorProduct.rid k (E.space M)).injective
  refine (LinearMap.congr_fun (E.tensorIso_unit_right (selfUnion M h) h
    (isoRefl M) fun _ => rfl) a).trans ?_
  refine (act_symm_apply E (isoRefl M) a).symm.trans ?_
  refine (act_eq_refl E _ (fun _ => rfl) a).trans ?_
  simp

/-- The identification of the space of an empty surface with the ground ring is natural. -/
theorem unitIso_act {M N : ExtendedXSurface X x} (f : M.Iso N) (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) (a : E.space M) :
    E.unitIso N hN (E.act f a) = E.unitIso M hM a := by
  let e := (E.unitIso M hM).symm 1
  let c := E.unitIso N hN (E.act f e)
  have key : ∀ b, c • E.act f b = E.act f b := by
    intro b
    have h := LinearMap.congr_fun (E.tensorIso_natural (selfUnion M hM) (selfUnion N hN) f f f
      (fun _ => rfl) fun _ => rfl) b
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      tensorIso_selfUnion, TensorProduct.map_tmul] at h
    have h' := congrArg (fun t => TensorProduct.rid k (E.space N)
      (TensorProduct.map LinearMap.id (E.unitIso N hN).toLinearMap t)) h
    simpa [c, e] using h'.symm
  have hc : c = 1 := by
    have h := congrArg (E.unitIso N hN) (key ((E.act f).symm ((E.unitIso N hN).symm 1)))
    simpa using h
  have ha : a = E.unitIso M hM a • e := (E.unitIso M hM).injective (by simp [e])
  calc E.unitIso N hN (E.act f a) = E.unitIso M hM a * c := by
        conv_lhs => rw [ha]
        simp [c]
    _ = E.unitIso M hM a := by rw [hc, mul_one]

/-- The identification with the ground ring is multiplicative under disjoint unions. -/
theorem unitIso_tensorIso_symm {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M) (hL : IsEmpty L.toXManifold.M)
    (a : E.space M) (b : E.space N) :
    E.unitIso L hL ((E.tensorIso D).symm (a ⊗ₜ b)) = E.unitIso M hM a * E.unitIso N hN b := by
  obtain ⟨e, he⟩ := exists_xHomeomorph_of_union_isEmpty D.toDisjointUnion hN
  have : IsEmpty (toClosedSurface M.toXManifold).carrier := hM
  have : Subsingleton (singularCohomologyB ℝ M.toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ M.toXManifold.M ℝ one_ne_zero
  let e' : M.Iso L := ⟨e, Subsingleton.elim _ _⟩
  have h := LinearMap.congr_fun (E.tensorIso_unit_right D hN e' he)
    ((E.tensorIso D).symm (a ⊗ₜ b))
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    TensorProduct.rid_tmul] at h
  calc E.unitIso L hL ((E.tensorIso D).symm (a ⊗ₜ b))
      = E.unitIso M hM (E.act (isoSymm e') ((E.tensorIso D).symm (a ⊗ₜ b))) :=
        (unitIso_act E (isoSymm e') hL hM _).symm
    _ = E.unitIso M hM (E.unitIso N hN b • a) := by rw [act_symm_apply, ← h]
    _ = E.unitIso M hM a * E.unitIso N hN b := by simp [mul_comm]

end ShortProofs.SurgeryHQFT

end
