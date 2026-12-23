/-
Tests for the operators of diffeomorphisms, and so of mapping classes, on the graded vector spaces
of decorated surfaces.
-/
import Canon.CGP.MappingClassAction
import Canon.CGP.Cylinder.Sanity
import Canon.CGP.GradedStateSpace.Sanity
import Canon.CGP.CobordismFunctor
import Canon.Lemmas.CGP.CylinderComposition
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.GluingMappingCylinder
import Canon.Lemmas.CGP.MappingCylinderOperator
import Canon.Lemmas.CGP.RelabelUnion
import Canon.Lemmas.CGP.StateMapExists
import Canon.Lemmas.CGP.TorusCycle
import Canon.Lemmas.CGP.TorusSwap
import Canon.Lemmas.CGP.Union.Exists
import Canon.Lemmas.CGP.UnionCongr
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# Tests for the operators of mapping classes

* only diffeomorphisms which keep the decoration, the Lagrangian subspace excepted, have
  operators: those of the class of the exchange of two tori with different classes have none;
* nothing is chosen: a diffeomorphism has at most one operator, on every decorated surface, and
  every mapping cylinder of it induces it; isotopic diffeomorphisms relative to the decoration
  have the same operator, and with the zero class and no marked point so have any two
  representatives of one mapping class which keep the base points;
* the operator is given on the generators by gluing with the mapping cylinders of `f ⊔ id`;
* the identity is the operator of the identity, and zero is not, unless `𝕍(S)` is zero; every
  diffeomorphism which keeps the decoration and the Lagrangian subspace, as those of the Torelli
  group, has an operator, which reads the boundary of a filling through it and is `N_f ⊗ id` on
  the vectors `[W ⊔ W']`; these operators compose as the diffeomorphisms; so do the cyclic
  permutation of three tori and the Dehn twist of the torus which keeps the Lagrangian line;
* every diffeomorphism which keeps the rest of the decoration has an operator, wherever it
  carries the Lagrangian subspace, as the Dehn twist of the torus which moves it;
* the source's `L_{f_*(L), L} ∘ M_f` is a mapping cylinder of `f` from `S` to itself, and the
  mapping cylinders compose with the weight `-μ(f_*(L), L, g^*(L))`; in a functor on `Cob` which
  induces `𝕍`, whose existence is a theorem, `V(L_{f_*(L), L} ∘ M_f)` is the operator of `f` and
  the operators compose by the law of the source.
-/

namespace CGP

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory Set

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r}

/-! ### Diffeomorphisms which have operators -/

/-- A diffeomorphism which has an operator keeps the decoration: it preserves the orientation,
carries the marked points onto the marked points and base points to base points, and pulls the
class of `S` back to itself. -/
theorem IsDiffeomorphismOperator.preserves_decoration
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L) :
    S.surface.orientation.Preserves S.surface.orientation f ∧
      f '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S.marks ∧
      (∀ i, f (S.base i) ∈ range S.base) ∧
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
        S.cohomologyClass S.cohomologyClass := by
  obtain ⟨M, hM, -⟩ := h
  exact ⟨CylinderSanity.preserves_of_isMappingCylinder hM,
    CylinderSanity.image_pt_marks_of_isMappingCylinder hM,
    CylinderSanity.base_mem_range_of_isMappingCylinder hM,
    CylinderSanity.isPullbackOn_of_isMappingCylinder hM⟩

/-- Something that fails, at level `2`: on the disjoint union of the decorated torus whose class
takes a non-zero value `a` around the first circle and of the decorated torus with the zero
class, no diffeomorphism of the mapping class of the exchange of the two tori has an operator,
since none pulls the class of the surface back to itself. -/
theorem not_isDiffeomorphismOperator_torusSwap :
    ∀ a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), a ≠ 0 →
      ∀ (f : (torusPair 2 a).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (torusPair 2 a).surface.carrier)
        (hf : f.toHomeomorph ∈ Surface.diffeoGroup (torusPair 2 a).surface.orientation
          (MarkedPoint.pt '' (torusPair 2 a).marks)),
        (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ : Surface.Mod (torusPair 2 a).surface.orientation
            (MarkedPoint.pt '' (torusPair 2 a).marks)) = QuotientGroup.mk (torusSwap 2 a) →
          ∀ L, ¬ IsDiffeomorphismOperator (torusPair 2 a) f L := by
  intro a ha f hf hfc L h
  exact not_isPullbackOn_of_mk_eq_torusSwap 2 a ha ⟨f.toHomeomorph, hf⟩ hfc
    h.preserves_decoration.2.2.2

/-! ### Nothing is chosen -/

/-- Diffeomorphic decorated cobordisms induce the same maps of graded vector spaces. -/
theorem IsGradedStateMap.of_isDiffeomorphic {T : DecoratedSurface r}
    {M N : DecoratedCobordism S T} {L : GradedStateSpace S ⟶ GradedStateSpace T}
    (h : IsGradedStateMap M L) (hMN : M.IsDiffeomorphic N) : IsGradedStateMap N L := fun m => by
  refine ⟨exists_isMappingCylinder_isDisjointUnion N m, fun I X hI hX => ?_⟩
  obtain ⟨J, Y, g, hJ, hY, hg, hLg⟩ := h.exists_isStateMap m
  exact ⟨g, hg.of_isDiffeomorphic
    (hY.isDiffeomorphic_of_isDiffeomorphic hX hMN (hJ.isDiffeomorphic hI)), hLg⟩

/-- The choice of the cylinder is harmless: every mapping cylinder of `f` induces an operator of
`f`. -/
theorem IsDiffeomorphismOperator.isGradedStateMap
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L)
    {N : DecoratedCobordism S S} (hN : N.IsMappingCylinder f) : IsGradedStateMap N L := by
  obtain ⟨M, hM, hL⟩ := h
  exact hL.of_isDiffeomorphic (hM.isDiffeomorphic hN)

/-- On every decorated surface, with any class and marked points, a diffeomorphism has at most
one operator. -/
theorem IsDiffeomorphismOperator.unique
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L L' : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L)
    (h' : IsDiffeomorphismOperator S f L') : L = L' := by
  obtain ⟨M, hM, hL⟩ := h
  exact hL.unique (h'.isGradedStateMap hM)

/-- The operator is one of the isotopy class relative to the decoration: if an isotopy which
fixes the decoration carries `f` to `g`, an operator of `f` is one of `g`. -/
theorem IsDiffeomorphismOperator.of_isotopy
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L)
    (H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => H p.1 p.2)
    (h0 : ∀ x, H 0 x = x) (h1 : ∀ x, H 1 (f x) = g x)
    (hfix : ∀ t, ∀ p ∈ S.marks, H t p.pt = p.pt)
    (hray : ∀ t, ∀ p ∈ S.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) (H t) p.pt p.vec = c • p.vec)
    (hbase : ∀ t i, H t (S.base i) = S.base i) : IsDiffeomorphismOperator S g L := by
  obtain ⟨M, hM, hL⟩ := h
  exact ⟨M, (Diffeomorph.ext h1 : f.trans (H 1) = g) ▸
    hM.trans_isotopy H hH h0 hfix hray (Or.inl hbase), hL⟩

/-- In the setting of the representation of the mapping class group of the source, the zero
class and no marked point, the operator is one of the mapping class: two diffeomorphisms of one
class which keep the base points have the same operators. -/
theorem IsDiffeomorphismOperator.of_mk_eq (hmarks : S.marks = ∅) (hω : S.cohomologyClass = 0)
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : f.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)}
    {hg : g.toHomeomorph ∈ Surface.diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks)}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (hfL : IsDiffeomorphismOperator S f L)
    (hgbase : ∀ i, g (S.base i) ∈ range S.base)
    (h : (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩ :
        Surface.Mod S.surface.orientation (MarkedPoint.pt '' S.marks)) =
      QuotientGroup.mk ⟨g.toHomeomorph, hg⟩) :
    IsDiffeomorphismOperator S g L := by
  obtain ⟨M, hM, hL⟩ := hfL
  refine ⟨M, ?_, hL⟩
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  let H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := fun t =>
    f.symm.trans
      { toEquiv := (F t).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF t)
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF t) }
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × S.surface.carrier => H p.1 p.2 :=
    hFs.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd))
  have h0 : ∀ x, H 0 x = x := fun x =>
    (congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e (f.symm x)) hF0).trans
      (f.apply_symm_apply x)
  have h1 : f.trans (H 1) = g := Diffeomorph.ext fun x =>
    (congrArg (F 1) (f.symm_apply_apply x)).trans
      (congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e x) hF1)
  have hempty : ∀ p, p ∉ S.marks := fun p hp => by rwa [hmarks] at hp
  have := hM.trans_isotopy H hH h0 (fun _ p hp => absurd hp (hempty p))
    (fun _ p hp => absurd hp (hempty p))
    (Or.inr ⟨hω, fun i => by
      have := hgbase i
      rwa [← h1] at this⟩)
  exact h1 ▸ this

/-! ### The formula -/

/-- The formula of the source on the generators: in the degree `m` the operator of `f` sends the
vector `[W]` to the vector of the gluing of `W` and a mapping cylinder of `f ⊔ id` on
`S ⊔ Ŝ_{-m}`. -/
theorem IsDiffeomorphismOperator.apply_mk_sumCongr
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L) (m : ℤ)
    (X : DecoratedCobordism (S.sum (sphere r (-m))) (S.sum (sphere r (-m))))
    (hX : X.IsMappingCylinder (ClosedOrientedManifold.sumCongr f
      (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞)))
    (E : DecoratedSurface r) [hE : IsEmpty E.surface.carrier]
    (W Y : DecoratedCobordism E (S.sum (sphere r (-m)))) (hY : W.IsGluing X Y) :
    (L m).hom (StateSpace.of W) = StateSpace.of Y := by
  obtain ⟨M, hM, hL⟩ := h
  exact hL.apply_mk_of_isMappingCylinder_sumCongr hM m hX hE W hY

/-- The unions of the formula exist: in every degree `m` a mapping cylinder of `f` has a disjoint
union with an identity cylinder of the sphere `Ŝ_{-m}`, so the operator is prescribed in every
degree. -/
theorem IsDiffeomorphismOperator.exists_isDisjointUnion
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L) (m : ℤ) :
    ∃ (M : DecoratedCobordism S S) (I : DecoratedCobordism (sphere r (-m)) (sphere r (-m)))
      (X : DecoratedCobordism (S.sum (sphere r (-m))) (S.sum (sphere r (-m)))),
      M.IsMappingCylinder f ∧ IsGradedStateMap M L ∧
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞) ∧
          M.IsDisjointUnion I X := by
  obtain ⟨M, hM, hL⟩ := h
  obtain ⟨I, X, hI, hX⟩ := (hL m).1
  exact ⟨M, I, X, hM, hL, hI, hX⟩

/-- The direction of the mapping cylinder: the operator of `f` is induced by a decorated
cobordism whose incoming end is read through `f`, not through its inverse: an identification `ψ`
of the cobordism with the cylinder over the surface carries the point `x` of the incoming end to
`(0, f x)`. -/
theorem IsDiffeomorphismOperator.exists_inEnd
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (h : IsDiffeomorphismOperator S f L) :
    ∃ (M : DecoratedCobordism S S)
      (ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
        (Icc (0 : ℝ) 1 × S.surface.carrier)),
      IsGradedStateMap M L ∧ M.weight = 0 ∧
        ∀ x, ψ (M.toBordismB.inEnd x) = (⟨0, left_mem_Icc.2 zero_le_one⟩, f x) := by
  obtain ⟨M, ⟨ψ, hψ, -, -, hw⟩, hL⟩ := h
  exact ⟨M, ψ, hL, hw, fun x =>
    Prod.ext (Subtype.ext (CylinderSanity.isCylinderMap_inEnd hψ x).1)
      (CylinderSanity.isCylinderMap_inEnd hψ x).2⟩

/-- The cylinder of the source: the mapping cylinder of `f` from `S` to the surface with the
Lagrangian subspace `f_*(L)` glues with the cylinder between `f_*(L)` and `L` to a mapping
cylinder of `f` from `S` to itself. -/
theorem exists_isGluing_withLagrangian
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hp : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.surface.IsLagrangianB
      (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩))) :
    ∃ (M : DecoratedCobordism S (CylinderSanity.withLagrangian S _ hL))
      (C : DecoratedCobordism (CylinderSanity.withLagrangian S _ hL) S)
      (X : DecoratedCobordism S S),
      DecoratedCobordism.IsMappingCylinder (S' := CylinderSanity.withLagrangian S _ hL) f M ∧
        DecoratedCobordism.IsMappingCylinder (S := CylinderSanity.withLagrangian S _ hL)
          (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) C ∧
        M.IsGluing C X ∧ X.IsMappingCylinder f := by
  obtain ⟨M, C, X, hM, hC, hX, hX₀, β, hβ, hw⟩ :=
    DecoratedCobordism.exists_isGluing_mappingCylinders
      (S' := CylinderSanity.withLagrangian S _ hL) (S'' := S) f hp hbase hmarks hclass
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (MarkDiscs.preserves_refl S)
      (fun i => ⟨i, rfl⟩) (MarkDiscs.map_refl_image_marks S) S.isPullbackOn_refl
  refine ⟨M, C, X, hM, hC, hX, ?_⟩
  rw [LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, neg_zero] at hw
  obtain ⟨ψ, h1, h2, h3, -⟩ := hX₀
  exact ⟨ψ, h1, h2, h3, hw⟩

/-! ### Operators of the diffeomorphisms which keep the Lagrangian subspace -/

/-- The operators exist, without any hypothesis on the theory: a diffeomorphism `f` which keeps
the base points, the marked points, the class and the Lagrangian subspace of `S`, as one of the
Torelli group does, has an operator. -/
theorem exists_isDiffeomorphismOperator
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    ∃ L, IsDiffeomorphismOperator S f L := by
  obtain ⟨M, hM⟩ :=
    DecoratedCobordism.exists_isMappingCylinder f hf hbase hmarks hclass
  obtain ⟨L, hL'⟩ :=
    exists_isGradedStateMap_mappingCylinder hM hf hmarks hbase hclass hL
  exact ⟨L, M, hM, hL'⟩

/-- The formula of these operators: on `V(S ⊔ Ŝ_{-m})` the map of a mapping cylinder of `f`
sends the vector of a filling to the vector of the same manifold with the boundary read through
the inverse of `f ⊔ id`. -/
theorem isGradedStateMap_apply_mk_relabelOut
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier} {M : DecoratedCobordism S S}
    {L : GradedStateSpace S ⟶ GradedStateSpace S} (hM : M.IsMappingCylinder f)
    (h : IsGradedStateMap M L)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (m : ℤ) (g : (S.sum (sphere r (-m))).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (S.sum (sphere r (-m))).surface.carrier)
    (hg : g = ClosedOrientedManifold.sumCongr f
      (Diffeomorph.refl (𝓡 2) (sphere r (-m)).surface.carrier ∞))
    (hgf : (S.sum (sphere r (-m))).surface.orientation.Preserves
      (S.sum (sphere r (-m))).surface.orientation g)
    (hgm : MarkedPoint.map g '' (S.sum (sphere r (-m))).marks = (S.sum (sphere r (-m))).marks)
    (hgb : ∀ i, g ((S.sum (sphere r (-m))).base i) ∈ range (S.sum (sphere r (-m))).base)
    (hgc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      (S.sum (sphere r (-m))).cohomologyClass (S.sum (sphere r (-m))).cohomologyClass)
    {E : DecoratedSurface r} [hE : IsEmpty E.surface.carrier]
    (W : DecoratedCobordism E (S.sum (sphere r (-m)))) :
    (L m).hom (StateSpace.of W) = StateSpace.of (W.relabelOut g.symm (preserves_symm g hgf)
      (MarkedPoint.map_symm_image g hgm) (DecoratedSurface.symm_base_mem_range hgb)
      (DecoratedSurface.isPullbackOn_symm hgb hgm hgc)) := by
  subst hg
  obtain ⟨X, hX, hglue⟩ :=
    DecoratedCobordism.exists_isGluing_isMappingCylinder _ hgf hgm hgb hgc
  exact h.apply_mk_of_isMappingCylinder_sumCongr hM m hX hE W
    ((hglue E W).2 (DecoratedSurface.map_sumCongr_refl_lagrangian _ f hL))

/-- Link with the endomorphism `N_f = V(M_f)` of `V(S)` in the source: when `f` keeps the
decoration and the Lagrangian subspace, its mapping cylinder induces a linear map `N` of `V(S)`,
and `f` has an operator which is `N ⊗ id` on every vector `[W ⊔ W']` of
`𝕍^m(S) = V(S ⊔ Ŝ_{-m})`. -/
theorem exists_isStateMap_isDiffeomorphismOperator_apply_union
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    ∃ (M : DecoratedCobordism S S) (N : StateSpace r S →ₗ[ℂ] StateSpace r S)
      (L : GradedStateSpace S ⟶ GradedStateSpace S),
      M.IsMappingCylinder f ∧ IsStateMap M N ∧
      IsDiffeomorphismOperator S f L ∧
      ∀ (m : ℤ) (u : StateSpace r S →ₗ[ℂ] StateSpace r (sphere r (-m)) →ₗ[ℂ]
          StateSpace r (S.sum (sphere r (-m)))),
        IsUnionMap u → ∀ a b, (L m).hom (u a b) = u (N a) b := by
  have hp := hf
  have hLm : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
      S.lagrangian := by
    have hi : (⟨f.symm, f.symm.continuous⟩ : C(S.surface.carrier, S.surface.carrier)).comp
        ⟨f, f.continuous⟩ = ContinuousMap.id _ := ContinuousMap.ext f.symm_apply_apply
    conv_lhs => rw [← hL]
    refine Submodule.map_comap_eq_of_surjective (fun a =>
      ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ a, ?_⟩) _
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hi, singularCohomologyB.map_id,
      LinearMap.id_apply]
  obtain ⟨N, hN⟩ := exists_stateSpace_relabelOut f hp hmarks hbase hclass hLm
  obtain ⟨M, hM, hglue⟩ :=
    DecoratedCobordism.exists_isGluing_isMappingCylinder f hp hmarks hbase hclass
  obtain ⟨L, hML⟩ :=
    exists_isGradedStateMap_mappingCylinder hM hp hmarks hbase hclass hL
  refine ⟨M, N, L, hM, fun E _ W Y hY => ?_, ⟨M, hM, hML⟩, fun m u hu a b => ?_⟩
  · rw [hN E W]
    exact (((hglue E W).2 hLm).isDiffeomorphic hY).mk_eq_mk
  · let T := sphere r (-m)
    let id₂ := Diffeomorph.refl (𝓡 2) T.surface.carrier ∞
    have hgf := ClosedOrientedManifold.preserves_sumCongr hp
      (show T.surface.orientation.Preserves T.surface.orientation id₂ from
        Manifold.Orientation.Preserves.id _)
    have hgm := DecoratedSurface.map_sumCongr_refl_image_marks T hmarks
    have hgb := DecoratedSurface.sumCongr_refl_base_mem_range T hbase
    have hgc := DecoratedSurface.isPullbackOn_sumCongr_refl T hbase hmarks hclass
    obtain ⟨-, -, k, -, -, -, hk⟩ := hML.exists_isStateMap m
    have key : ∀ (E : DecoratedSurface r) (_ : IsEmpty E.surface.carrier)
        (W : DecoratedCobordism E S),
          ∀ b, k (u (StateSpace.of W) b) = u (N (StateSpace.of W)) b := by
      intro E hE W
      refine LinearMap.congr_fun (LinearMap.ext_on (StateSpace.span_of _)
        (f := k.comp (u (StateSpace.of W))) (g := u (N (StateSpace.of W))) ?_)
      rintro _ ⟨E', hE', W', rfl⟩
      obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isDisjointUnion (M₁ := W) (M₂ := W')
      have hX' := hX.relabelOut_left f.symm (preserves_symm f hp)
        (MarkedPoint.map_symm_image f hmarks) (DecoratedSurface.symm_base_mem_range hbase)
        (DecoratedSurface.isPullbackOn_symm hbase hmarks hclass)
        (ClosedOrientedManifold.sumCongr f id₂).symm (fun _ => rfl) (fun _ => rfl)
        (preserves_symm _ hgf) (MarkedPoint.map_symm_image _ hgm)
        (DecoratedSurface.symm_base_mem_range hgb)
        (DecoratedSurface.isPullbackOn_symm hgb hgm hgc)
      rw [LinearMap.comp_apply, hu E E' W W' X hX, ← hk, hN E W,
        isGradedStateMap_apply_mk_relabelOut hM hML hL m _ rfl hgf hgm hgb hgc X,
        hu E E' _ W' _ hX']
      rfl
    refine (hk _).trans (LinearMap.congr_fun (LinearMap.ext_on (StateSpace.span_of _)
      (f := k.comp (u.flip b)) (g := (u.flip b).comp N) ?_) a)
    rintro _ ⟨E, hE, W, rfl⟩
    exact key E hE W b

/-- Real example, without any hypothesis: the identity of `𝕍(S)` is an operator of the identity
diffeomorphism. -/
theorem isDiffeomorphismOperator_refl (S : DecoratedSurface r) :
    IsDiffeomorphismOperator S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (𝟙 (GradedStateSpace S)) := by
  obtain ⟨M, hM⟩ := CylinderSanity.exists_isMappingCylinder_refl S
  exact ⟨M, hM, isGradedStateMap_id hM⟩

/-- On every decorated surface the identity is the operator of the identity diffeomorphism. -/
theorem IsDiffeomorphismOperator.eq_id {L : GradedStateSpace S ⟶ GradedStateSpace S}
    (h : IsDiffeomorphismOperator S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) L) :
    L = 𝟙 (GradedStateSpace S) :=
  h.unique (isDiffeomorphismOperator_refl S)

/-- Something that fails: as soon as one of the spaces `𝕍^m(S)` is not zero, the zero
endomorphism is no operator of the identity diffeomorphism. -/
theorem not_isDiffeomorphismOperator_zero {m : ℤ}
    (hm : Nontrivial (StateSpace r (S.sum (sphere r (-m))))) :
    ¬ IsDiffeomorphismOperator S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (fun _ => 0) := by
  intro h
  obtain ⟨M, hM⟩ := CylinderSanity.exists_isMappingCylinder_refl S
  exact not_isGradedStateMap_zero hM hm (h.isGradedStateMap hM)

/-- The cyclic permutation of three tori keeps the Lagrangian subspace. -/
theorem comap_lagrangian_torusCycle :
    (torusTriple 2).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨torusCycle 2, (torusCycle 2).continuous⟩) = (torusTriple 2).lagrangian := by
  let T : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :=
    (torusSurface 2 0).lagrangian
  let i₁ : C(Manifold.FlatTorus 2, (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ⊕
    Manifold.FlatTorus 2) := ContinuousMap.sumInl.comp ContinuousMap.sumInl
  let i₂ : C(Manifold.FlatTorus 2, (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ⊕
    Manifold.FlatTorus 2) := ContinuousMap.sumInl.comp ContinuousMap.sumInr
  let i₃ : C(Manifold.FlatTorus 2, (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ⊕
    Manifold.FlatTorus 2) := ContinuousMap.sumInr
  let c : C((Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ⊕ Manifold.FlatTorus 2,
    (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ⊕ Manifold.FlatTorus 2) :=
      ⟨torusCycle 2, (torusCycle 2).continuous⟩
  have hsum : (torusTriple 2).lagrangian =
      T.comap (singularCohomologyB.map ℝ ℝ 1 i₁) ⊓
        T.comap (singularCohomologyB.map ℝ ℝ 1 i₂) ⊓
          T.comap (singularCohomologyB.map ℝ ℝ 1 i₃) := by
    show (T.comap (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl) ⊓
      T.comap (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr)).comap
        (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl) ⊓
      T.comap (singularCohomologyB.map ℝ ℝ 1 i₃) = _
    rw [Submodule.comap_inf, ← Submodule.comap_comp, ← Submodule.comap_comp,
      ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp]
  show (torusTriple 2).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 c) = _
  rw [hsum, Submodule.comap_inf, Submodule.comap_inf, ← Submodule.comap_comp,
    ← Submodule.comap_comp, ← Submodule.comap_comp, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp,
    show c.comp i₁ = i₂ from rfl, show c.comp i₂ = i₃ from rfl, show c.comp i₃ = i₁ from rfl]
  rw [inf_comm, ← inf_assoc]

/-- Real example other than the identity: the cyclic permutation of three tori has exactly one
operator. -/
theorem existsUnique_isDiffeomorphismOperator_torusCycle :
    ∃! L : GradedStateSpace (torusTriple 2) ⟶ GradedStateSpace (torusTriple 2),
      IsDiffeomorphismOperator (torusTriple 2) (torusCycle 2) L := by
  have hm : MarkedPoint.map (torusCycle 2) '' (torusTriple 2).marks = (torusTriple 2).marks := by
    rw [marks_torusTriple, image_empty]
  have hι : MapsTo (DecoratedSurface.complMap (torusCycle 2) hm)
      (Subtype.val ⁻¹' range (torusTriple 2).base)
      (Subtype.val ⁻¹' range (torusTriple 2).base) := by
    rintro z ⟨i, hi⟩
    show torusCycle 2 z.1 ∈ range (torusTriple 2).base
    rw [← hi]
    exact torusCycle_base_mem_range 2 i
  obtain ⟨L, hL⟩ := exists_isDiffeomorphismOperator (torusCycle 2)
    (torusCycle_mem_diffeoGroup 2).1.1.2.2
    (torusCycle_base_mem_range 2) hm
    ⟨DecoratedSurface.complMap (torusCycle 2) hm, hι, fun _ => rfl, by
      rw [cohomologyClass_torusTriple, map_zero]⟩
    comap_lagrangian_torusCycle
  exact ⟨L, hL, fun L' hL' =>
    hL'.unique hL⟩

/-- The example of the source, the Dehn twist `T` of the torus along a circle whose class spans
the Lagrangian subspace: on the decorated torus with the zero class, the class of the twist is
not the identity class, and the twist has exactly one operator. -/
theorem existsUnique_isDiffeomorphismOperator_dehnTwist :
    ∃ (hL : (torusSurface 2 0).surface.IsLagrangianB
        (Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ}))
      (hf : (Manifold.FlatTorus.dehnTwist).toHomeomorph ∈ Surface.diffeoGroup
        (torusSurface 2 0).surface.orientation
        (MarkedPoint.pt '' (torusSurface 2 0).marks)),
      (QuotientGroup.mk ⟨_, hf⟩ : Surface.Mod (torusSurface 2 0).surface.orientation
        (MarkedPoint.pt '' (torusSurface 2 0).marks)) ≠ 1 ∧
      ∃! L, IsDiffeomorphismOperator (CylinderSanity.withLagrangian (torusSurface 2 0) _ hL)
        Manifold.FlatTorus.dehnTwist L := by
  let T := Manifold.FlatTorus.dehnTwist
  let P := singularCohomologyB.map ℝ ℝ 1 (⟨T, T.continuous⟩ :
    C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
  have hL : (torusSurface 2 0).surface.IsLagrangianB
      (Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ}) :=
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      Manifold.FlatTorus.isLagrangian_periodForm_span_singleton
        (Manifold.FlatTorus.windingClassTwo_ne_zero ℝ)⟩
  have hf : T.toHomeomorph ∈ Surface.diffeoGroup (torusSurface 2 0).surface.orientation
      (MarkedPoint.pt '' (torusSurface 2 0).marks) := by
    refine ⟨⟨⟨T.contMDiff, T.symm.contMDiff, Manifold.FlatTorus.preserves_dehnTwist⟩, ?_⟩, ?_⟩
    · intro x hx
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
    · have e : MarkedPoint.pt '' (torusSurface 2 0).marks =
          (∅ : Set (torusSurface 2 0).surface.carrier) := image_empty _
      show _ '' _ = _
      refine (congrArg (fun A => (T.toHomeomorph : (torusSurface 2 0).surface.carrier →
        (torusSurface 2 0).surface.carrier) '' A) e).trans ((image_empty _).trans e.symm)
  refine ⟨hL, hf, ?_, ?_⟩
  · intro h
    obtain ⟨F, -, hF, hF0, hF1⟩ := Surface.Mod.mk_eq_mk_iff.1
      (h.trans (rfl : _ = (QuotientGroup.mk 1 :
        Surface.Mod (torusSurface 2 0).surface.orientation
          (MarkedPoint.pt '' (torusSurface 2 0).marks))))
    let H : (⟨T, T.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)).Homotopy
        (ContinuousMap.id _) :=
      { toFun := fun p => F (p.1 : ℝ) p.2
        continuous_toFun := hF.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x =>
          congrArg (fun e : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 => e x) hF0
        map_one_left := fun x =>
          congrArg (fun e : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 => e x) hF1 }
    have e := LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopy ℝ ℝ 1 H)
      (Manifold.FlatTorus.windingClassOne ℝ)
    rw [Manifold.FlatTorus.map_dehnTwist_windingClassOne, singularCohomologyB.map_id,
      LinearMap.id_apply] at e
    exact Manifold.FlatTorus.windingClassTwo_ne_zero ℝ (add_eq_left.1 e)
  let S := CylinderSanity.withLagrangian (torusSurface 2 0) _ hL
  have hbase : ∀ i, T (S.base i) ∈ range S.base := fun i =>
    ⟨i, Manifold.FlatTorus.dehnTwist_proj_zero.symm⟩
  have hm : MarkedPoint.map T '' S.marks = S.marks := image_empty _
  have hι : MapsTo (DecoratedSurface.complMap (S := S) (S' := S) T hm)
      (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := by
    rintro z ⟨i, hi⟩
    show T z.1 ∈ range S.base
    rw [← hi]
    exact hbase i
  have hfix : (Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ}).map P =
      Submodule.span ℝ {Manifold.FlatTorus.windingClassTwo ℝ} := by
    rw [Submodule.map_span, image_singleton, Manifold.FlatTorus.map_dehnTwist_windingClassTwo]
  have hinj : Function.Injective P := by
    intro v w e
    refine Manifold.FlatTorus.eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_
    · rw [← Manifold.FlatTorus.periodOne_map_dehnTwist ℝ v,
        ← Manifold.FlatTorus.periodOne_map_dehnTwist ℝ w]
      exact congrArg _ e
    · have h1 := congrArg (Manifold.FlatTorus.periodTwo ℝ) e
      have h2 := congrArg (Manifold.FlatTorus.periodOne ℝ) e
      rw [Manifold.FlatTorus.periodTwo_map_dehnTwist,
        Manifold.FlatTorus.periodTwo_map_dehnTwist] at h1
      rw [Manifold.FlatTorus.periodOne_map_dehnTwist,
        Manifold.FlatTorus.periodOne_map_dehnTwist] at h2
      rwa [h2, add_right_inj] at h1
  have hcomap : S.lagrangian.comap P = S.lagrangian := by
    conv_lhs => rw [show S.lagrangian = _ from hfix.symm]
    exact Submodule.comap_map_eq_of_injective hinj _
  obtain ⟨L, h⟩ := exists_isDiffeomorphismOperator (S := S) T hf.1.1.2.2 hbase hm
    ⟨DecoratedSurface.complMap (S := S) (S' := S) T hm, hι, fun _ => rfl, map_zero _⟩ hcomap
  exact ⟨L, h, fun L' h' => h'.unique h⟩

/-- The operators exist without any hypothesis on the Lagrangian subspace: every diffeomorphism
which keeps the rest of the decoration has one. -/
theorem exists_isDiffeomorphismOperator_of_preserves
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass) :
    ∃ L, IsDiffeomorphismOperator S f L := by
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isMappingCylinder f hf hbase hmarks hclass
  choose I₀ X₀ hI₀ hX₀ using exists_isMappingCylinder_isDisjointUnion M
  choose L hL using fun m : ℤ => exists_isStateMap (X₀ m)
  refine ⟨fun m => ModuleCat.ofHom
    { toFun := L m, map_add' := (L m).map_add, map_smul' := fun c x => (L m).map_smul c.down x },
    M, hM, fun m => ⟨⟨I₀ m, X₀ m, hI₀ m, hX₀ m⟩, fun I X hI hX =>
      ⟨L m, (hL m).of_isDiffeomorphic ?_, fun _ => rfl⟩⟩⟩
  exact (hX₀ m).isDiffeomorphic_of_isDiffeomorphic hX (.refl M)
    ((hI₀ m).isDiffeomorphic hI)

/-- The diffeomorphisms which move the Lagrangian subspace have operators too: on the decorated
torus with the Lagrangian line of the first winding class and the zero class, the Dehn twist,
which carries this line to another one, has an operator. -/
theorem exists_isDiffeomorphismOperator_dehnTwist_of_comap_ne :
    (torusSurface 2 0).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        (⟨Manifold.FlatTorus.dehnTwist, Manifold.FlatTorus.dehnTwist.continuous⟩ :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) ≠
      (torusSurface 2 0).lagrangian ∧
      ∃ L, IsDiffeomorphismOperator (torusSurface 2 0) Manifold.FlatTorus.dehnTwist L := by
  let T := Manifold.FlatTorus.dehnTwist
  constructor
  · intro h
    have h1 : Manifold.FlatTorus.windingClassOne ℝ ∈
        Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ} := Submodule.mem_span_singleton_self _
    change _ = Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ} at h
    rw [← h] at h1
    have h2 : singularCohomologyB.map ℝ ℝ 1 ⟨T, T.continuous⟩
        (Manifold.FlatTorus.windingClassOne ℝ) ∈
          Submodule.span ℝ {Manifold.FlatTorus.windingClassOne ℝ} := h1
    rw [Manifold.FlatTorus.map_dehnTwist_windingClassOne] at h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    have e := congrArg (Manifold.FlatTorus.periodTwo ℝ) hc
    rw [map_smul, map_add, Manifold.FlatTorus.periodTwo_windingClassOne,
      Manifold.FlatTorus.periodTwo_windingClassTwo, smul_zero, zero_add] at e
    exact zero_ne_one e
  let S := torusSurface 2 0
  have hbase : ∀ i, T (S.base i) ∈ range S.base := fun i =>
    ⟨i, Manifold.FlatTorus.dehnTwist_proj_zero.symm⟩
  have hm : MarkedPoint.map T '' S.marks = S.marks := image_empty _
  have hι : MapsTo (DecoratedSurface.complMap (S := S) (S' := S) T hm)
      (Subtype.val ⁻¹' range S.base) (Subtype.val ⁻¹' range S.base) := by
    rintro z ⟨i, hi⟩
    show T z.1 ∈ range S.base
    rw [← hi]
    exact hbase i
  exact exists_isDiffeomorphismOperator_of_preserves (S := S) T
    Manifold.FlatTorus.preserves_dehnTwist hbase hm
    ⟨DecoratedSurface.complMap (S := S) (S' := S) T hm, hι, fun _ => rfl, map_zero _⟩

/-- The action: if `f` and `g` keep the decoration and the Lagrangian subspace, they have
operators whose composite, that of `g` after that of `f`, is the operator of `g` after `f`. -/
theorem exists_isDiffeomorphismOperator_trans
    (f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hg : S.surface.orientation.Preserves S.surface.orientation g)
    (hfbase : ∀ i, f (S.base i) ∈ range S.base) (hgbase : ∀ i, g (S.base i) ∈ range S.base)
    (hfmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hgmarks : MarkedPoint.map g '' S.marks = S.marks)
    (hfclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S.cohomologyClass S.cohomologyClass)
    (hfL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian)
    (hgL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = S.lagrangian) :
    ∃ Lf Lg : GradedStateSpace S ⟶ GradedStateSpace S,
      IsDiffeomorphismOperator S f Lf ∧ IsDiffeomorphismOperator S g Lg ∧
      IsDiffeomorphismOperator S (f.trans g) (Lf ≫ Lg) := by
  have hh : S.surface.orientation.Preserves S.surface.orientation (f.trans g) :=
    hg.comp hf (g.mdifferentiable (by simp)) (f.mdifferentiable (by simp))
  have hhbase : ∀ i, (f.trans g) (S.base i) ∈ range S.base := fun i => by
    obtain ⟨j, hj⟩ := hfbase i
    exact (congrArg g hj) ▸ hgbase j
  have hhmarks := MarkedPoint.map_trans_image (S := S) (S'' := S) hfmarks hgmarks
  have hhclass := DecoratedSurface.isPullbackOn_trans (S := S) (S'' := S) hfclass hgclass
  have hhL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨f.trans g, (f.trans g).continuous⟩) = S.lagrangian := by
    rw [show (⟨f.trans g, (f.trans g).continuous⟩ : C(S.surface.carrier, S.surface.carrier)) =
      (⟨g, g.continuous⟩ : C(S.surface.carrier, S.surface.carrier)).comp ⟨f, f.continuous⟩
      from rfl, singularCohomologyB.map_comp, Submodule.comap_comp, hfL, hgL]
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isMappingCylinder f hf hfbase hfmarks hfclass
  obtain ⟨Lf, hMf⟩ :=
    exists_isGradedStateMap_mappingCylinder hM hf hfmarks hfbase hfclass hfL
  obtain ⟨N, hN⟩ := DecoratedCobordism.exists_isMappingCylinder g hg hgbase hgmarks hgclass
  obtain ⟨Lg, hNg⟩ :=
    exists_isGradedStateMap_mappingCylinder hN hg hgmarks hgbase hgclass hgL
  obtain ⟨P, hP⟩ :=
    DecoratedCobordism.exists_isMappingCylinder (f.trans g) hh hhbase hhmarks hhclass
  obtain ⟨Lh, hPh⟩ :=
    exists_isGradedStateMap_mappingCylinder hP hh hhmarks hhbase hhclass hhL
  have e : Lh = Lf ≫ Lg := by
    funext m
    let T := sphere r (-m)
    let id₂ := Diffeomorph.refl (𝓡 2) T.surface.carrier ∞
    have hid : T.surface.orientation.Preserves T.surface.orientation id₂ :=
      Manifold.Orientation.Preserves.id _
    have hgf := ClosedOrientedManifold.preserves_sumCongr hf hid
    have hgg := ClosedOrientedManifold.preserves_sumCongr hg hid
    have hgm := DecoratedSurface.map_sumCongr_refl_image_marks T hfmarks
    have hgm' := DecoratedSurface.map_sumCongr_refl_image_marks T hgmarks
    have hgb := DecoratedSurface.sumCongr_refl_base_mem_range T hfbase
    have hgb' := DecoratedSurface.sumCongr_refl_base_mem_range T hgbase
    have hgc := DecoratedSurface.isPullbackOn_sumCongr_refl T hfbase hfmarks hfclass
    have hgc' := DecoratedSurface.isPullbackOn_sumCongr_refl T hgbase hgmarks hgclass
    have heq : (ClosedOrientedManifold.sumCongr f id₂).trans
        (ClosedOrientedManifold.sumCongr g id₂) =
        ClosedOrientedManifold.sumCongr (f.trans g) id₂ := by
      refine Diffeomorph.ext ?_
      rintro (x | y) <;> rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨-, -, k, -, -, -, hk⟩ := hPh.exists_isStateMap m
    obtain ⟨-, -, k₁, -, -, -, hk₁⟩ := hMf.exists_isStateMap m
    obtain ⟨-, -, k₂, -, -, -, hk₂⟩ := hNg.exists_isStateMap m
    have ek : k = k₂.comp k₁ := by
      refine LinearMap.ext_on (StateSpace.span_of _) ?_
      rintro _ ⟨E, hE, W, rfl⟩
      have hhm := DecoratedSurface.map_sumCongr_refl_image_marks T hhmarks
      have hhb := DecoratedSurface.sumCongr_refl_base_mem_range T hhbase
      have hhc := DecoratedSurface.isPullbackOn_sumCongr_refl T hhbase hhmarks hhclass
      have hgh := ClosedOrientedManifold.preserves_sumCongr hh hid
      rw [LinearMap.comp_apply, ← hk, ← hk₁,
        isGradedStateMap_apply_mk_relabelOut hM hMf hfL m _ rfl hgf hgm hgb hgc W, ← hk₂,
        isGradedStateMap_apply_mk_relabelOut hN hNg hgL m _ rfl hgg hgm' hgb' hgc',
        isGradedStateMap_apply_mk_relabelOut hP hPh hhL m _ rfl hgh hhm hhb hhc W,
        DecoratedCobordism.relabelOut_symm_trans (S' := S.sum T) (T := S.sum T) (T' := S.sum T) W
          (f := ClosedOrientedManifold.sumCongr f id₂)
          (g := ClosedOrientedManifold.sumCongr g id₂)
          (h := ClosedOrientedManifold.sumCongr (f.trans g) id₂) heq hgf hgm hgb hgc hgg hgm'
          hgb' hgc' hgh hhm hhb hhc]
    exact (hk v).trans ((LinearMap.congr_fun ek v).trans
      ((congrArg k₂ (hk₁ v).symm).trans (hk₂ _).symm))
  exact ⟨Lf, Lg, ⟨M, hM, hMf⟩, ⟨N, hN, hNg⟩, e ▸ ⟨P, hP, hPh⟩⟩

/-! ### Operators in a functor on `Cob` -/

section Functor

variable {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
    (GradedStateSpace S ⟶ GradedStateSpace T)}

/-- The endomorphism `V(L_{f_*(L), L} ∘ M_f)` of the source, for any mapping cylinder `M` of `f`
to the surface with the Lagrangian subspace `f_*(L)` and any cylinder `C` back to `S`, is the
operator of `f`. -/
theorem isDiffeomorphismOperator_map_comp (hmap : IsCobordismFunctor GradedStateSpace map)
    (hgr : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsGradedStateMap M (map M))
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hbase : ∀ i, f (S.base i) ∈ range S.base)
    (hmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hL : S.surface.IsLagrangianB
      (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)))
    (M : DecoratedCobordism S (CylinderSanity.withLagrangian S _ hL))
    (C : DecoratedCobordism (CylinderSanity.withLagrangian S _ hL) S)
    (hM : DecoratedCobordism.IsMappingCylinder (S' := CylinderSanity.withLagrangian S _ hL) f M)
    (hC : DecoratedCobordism.IsMappingCylinder (S := CylinderSanity.withLagrangian S _ hL)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) C) :
    IsDiffeomorphismOperator S f (map M ≫ map C) := by
  obtain ⟨M', C', X, hM', hC', hX, hXc⟩ :=
    exists_isGluing_withLagrangian f hf hbase hmarks hclass hL
  refine ⟨X, hXc, ?_⟩
  rw [hmap.map_congr M M' (hM.isDiffeomorphic hM'), hmap.map_congr C C' (hC.isDiffeomorphic hC'),
    ← hmap.map_comp M' C' X hX]
  exact hgr X

/-- The composition law of the source: the operators of `f` and `g` compose to the map of the
gluing of weight `-μ(f_*(L), L, g^*(L))`, which with the weight `0` is the mapping cylinder whose
map is the operator of `g` after `f`; so if `f` preserves the Lagrangian subspace, as in the
Torelli group, they compose to this operator. -/
theorem exists_isDiffeomorphismOperator_comp (hmap : IsCobordismFunctor GradedStateSpace map)
    (hgr : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsGradedStateMap M (map M))
    (f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hg : S.surface.orientation.Preserves S.surface.orientation g)
    (hfbase : ∀ i, f (S.base i) ∈ range S.base) (hgbase : ∀ i, g (S.base i) ∈ range S.base)
    (hfmarks : MarkedPoint.map f '' S.marks = S.marks)
    (hgmarks : MarkedPoint.map g '' S.marks = S.marks)
    (hfclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass S.cohomologyClass)
    (hgclass : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 g
      S.cohomologyClass S.cohomologyClass) :
    ∃ (X : DecoratedCobordism S S) (Lf Lg : GradedStateSpace S ⟶ GradedStateSpace S),
      IsDiffeomorphismOperator S f Lf ∧ IsDiffeomorphismOperator S g Lg ∧ map X = Lf ≫ Lg ∧
      (∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1),
        S.surface.IsCupPairing (p := 1) (q := 1) ℝ β ∧
        X.weight = -β.maslovIndexB
          (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S.lagrangian
          (S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩))) ∧
      IsDiffeomorphismOperator S (f.trans g)
        (map ({ X with weight := 0 } : DecoratedCobordism S S)) ∧
      (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian →
        IsDiffeomorphismOperator S (f.trans g) (Lf ≫ Lg)) := by
  obtain ⟨M, N, X, hM, hN, hX, hX₀, β, hβ, hw⟩ :=
    DecoratedCobordism.exists_isGluing_mappingCylinders
      f hf hfbase hfmarks hfclass g hg hgbase hgmarks hgclass
  have e := hmap.map_comp M N X hX
  refine ⟨X, map M, map N, ⟨M, hM, hgr M⟩, ⟨N, hN, hgr N⟩, e, ⟨β, hβ, hw⟩, ⟨_, hX₀, hgr _⟩,
    fun hL => ?_⟩
  refine ⟨X, ?_, e ▸ hgr X⟩
  rw [hL, LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt, neg_zero] at hw
  have : ({ X with weight := 0 } : DecoratedCobordism S S) = X := by rw [← hw]
  exact this ▸ hX₀

end Functor

end CGP
