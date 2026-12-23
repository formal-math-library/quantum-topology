import Canon.Geometry.Manifold.Bordism.Halation.Restrict

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace Topology
open scoped ContDiff

noncomputable section

namespace HalationRestrictChecks

open SmoothManifoldCat ProManifold.Halation

/-- The real line, as a manifold modelled on itself.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
abbrev real : SmoothManifoldCat where
  E := ℝ
  H := ℝ
  I := 𝓘(ℝ, ℝ)
  M := ℝ

/-- The empty manifold, as the empty open subset of `ℝ`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
abbrev empty : SmoothManifoldCat := real.ofOpens ⊥

/-- The point `ℝ⁰`, as a manifold modelled on itself.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
abbrev point : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
  M := EuclideanSpace ℝ (Fin 0)

/-- The empty manifold has no points.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
instance : IsEmpty empty.M := ⟨fun x => by obtain ⟨v, hv⟩ := x; simp at hv⟩

/-- The identity of `ℝ`, an embedding into the interior.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def idReal : real.InteriorEmbedding real :=
  ⟨id, IsSmoothEmbedding.id, by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The halation `ℝ ↪ (ℝ ⊆ ℝ)^` of the identity of `ℝ`, as a halation over `ℝ`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def idRealHalation : ProManifold.Halation real :=
  ⟨Under.mk idReal.toNbhd, ⟨1, real, idReal, by simp [InteriorEmbedding.dim], ⟨Iso.refl _⟩⟩⟩

/-- The inclusion `∅ ↪ ℝ` of the empty submanifold.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def emptyToReal : C^∞⟮empty.I, empty.M; real.I, real.M⟯ :=
  ⟨Subtype.val, contMDiff_subtype_val⟩

/-- Every map out of the empty manifold is a smooth embedding.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem isSmoothEmbedding_of_empty {Y : SmoothManifoldCat} (f : empty.M → Y.M) :
    IsSmoothEmbedding empty.I Y.I ∞ f :=
  ⟨⟨Y.E, inferInstance, inferInstance, fun x => isEmptyElim x⟩, IsEmbedding.of_subsingleton _⟩

/-- `∅ ↪ ℝ` is a submanifold to which halations over `ℝ` restrict (cf. printed p. 45): the
inclusion is a smooth embedding, and every map out of `∅` is a smooth embedding.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem restrictHyp_emptyToReal : RestrictHyp emptyToReal :=
  ⟨IsSmoothEmbedding.of_opens ⊥, fun _ _ => isSmoothEmbedding_of_empty _⟩

/-- Restricting the halation of `ℝ` in `ℝ` to `∅` gives a pro-manifold with a map to the empty
manifold: its copresheaf is inhabited at `∅`, whatever representative was chosen. This case is
discussed in the prose on p. 45 of the source.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem nonempty_copresheaf_restrict_empty :
    Nonempty ((idRealHalation.restrict emptyToReal restrictHyp_emptyToReal).obj.right.copresheaf.obj
      empty) := by
  let e := idRealHalation.repEmb.restrict emptyToReal (restrict_hyp restrictHyp_emptyToReal _)
  let U : e.NbhdIndex := ⟨⊥, by rintro _ ⟨x, rfl⟩; exact isEmptyElim x, by simp⟩
  have hU : IsEmpty (e.nbhd.diagram.obj U).M := ⟨fun y => by obtain ⟨v, hv⟩ := y; simp [U] at hv⟩
  exact ⟨(colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)).app empty
    ⟨fun y => (hU.false y).elim, fun y => (hU.false y).elim⟩⟩

/-- The halation of `ℝ` in `ℝ` has no map to the empty manifold: its copresheaf is empty at `∅`.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem isEmpty_copresheaf_idRealHalation :
    IsEmpty (idRealHalation.obj.right.copresheaf.obj empty) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, y, -⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation (idReal.nbhd.diagram.op ⋙ coyoneda) empty).hom x)
  exact isEmptyElim (y.1 ⟨0, U.unop.2.1 ⟨0, rfl⟩⟩)

/-- The restriction to `∅` of the halation of `ℝ` in `ℝ` is not that halation's pro-manifold: a
restriction that kept `X̂` would be refused here.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem not_nonempty_iso_restrict_empty_right :
    ¬ Nonempty ((idRealHalation.restrict emptyToReal restrictHyp_emptyToReal).obj.right ≅
      idRealHalation.obj.right) := by
  rintro ⟨φ⟩
  obtain ⟨x⟩ := nonempty_copresheaf_restrict_empty
  exact isEmpty_copresheaf_idRealHalation.false (φ.inv.hom.unop.app empty x)

/-- The map `X̂|_∅ → X̂` from the restriction to `∅` of the halation of `ℝ` in `ℝ` is not an
isomorphism: a restriction map that were the identity of `X̂` would be refused here.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem not_isIso_restrictMap_idRealHalation_empty :
    ¬ IsIso (idRealHalation.restrictMap emptyToReal restrictHyp_emptyToReal) := fun _ =>
  not_nonempty_iso_restrict_empty_right
    ⟨asIso (idRealHalation.restrictMap emptyToReal restrictHyp_emptyToReal)⟩

/-- The constant map `ℝ → ℝ` at `0`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def constZero : C^∞⟮real.I, real.M; real.I, real.M⟯ := ⟨fun _ => 0, contMDiff_const⟩

/-- The constant map `ℝ → ℝ` at `0` is not a submanifold: halations over `ℝ` do not restrict
along it.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem not_restrictHyp_constZero : ¬ RestrictHyp constZero := by
  intro h
  have h01 : (0 : ℝ) = 1 := h.1.isEmbedding.injective (a₁ := 0) (a₂ := 1) rfl
  norm_num at h01

/-- The identity of a manifold is a submanifold to which its halations restrict.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem restrictHyp_id (X : SmoothManifoldCat) : RestrictHyp (𝟙 X : X ⟶ X) :=
  ⟨IsSmoothEmbedding.id, fun _ e => e.isSmoothEmbedding⟩

/-- Restricting a halation along the identity gives back the halation, up to isomorphism under
`X`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem nonempty_iso_restrict_id {X : SmoothManifoldCat} (A : ProManifold.Halation X) :
    Nonempty (Under.mk (A.restrict (𝟙 X) (restrictHyp_id X)).obj.hom ≅ Under.mk A.obj.hom) :=
  ⟨A.repIso.symm⟩

/-- The embedding `0 : ℝ⁰ → ℝ` of the point into the interior of `ℝ`. Auxiliary definition for
the entry named below.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def pointReal : point.InteriorEmbedding real :=
  ⟨fun _ => 0, by
    refine ⟨⟨ℝ, inferInstance, inferInstance, fun x => ?_⟩, IsEmbedding.of_subsingleton _⟩
    refine IsImmersionAtOfComplement.mk_of_charts
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin 0) × ℝ) ℝ (by simp)).toContinuousLinearEquiv
      (chartAt _ x) (chartAt ℝ (0 : ℝ)) (mem_chart_source _ x) (mem_chart_source ℝ (0 : ℝ))
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (0 : ℝ)) (by simp) ?_
    intro u _
    obtain rfl : u = 0 := Subsingleton.elim _ _
    simp [chartAt_self_eq, Prod.mk_zero_zero], by simp [ModelWithCorners.interior_eq_univ]⟩

/-- The halation of the point `0 ∈ ℝ`, a halation of dimension `1` over the point. Auxiliary
definition for the entry named below.

See more: Pstrągowski, Dualizable objects in bicategories, Definition 4.5.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
def pointRealHalation : ProManifold.Halation point :=
  ⟨Under.mk pointReal.toNbhd, ⟨1, real, pointReal, by simp [InteriorEmbedding.dim], ⟨Iso.refl _⟩⟩⟩

/-- The halation of the point in `ℝ`, restricted along the identity of the point, is again the
halation of the point in `ℝ`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem nonempty_iso_pointRealHalation_restrict_id :
    Nonempty (Under.mk (pointRealHalation.restrict (𝟙 point) (restrictHyp_id point)).obj.hom ≅
      Under.mk pointReal.toNbhd) :=
  nonempty_iso_restrict_id pointRealHalation

/-- The restriction of a halation is the halation of the standing restriction
`InteriorEmbedding.restrict` at a representative of the halation.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem exists_rep_restrict_eq {X X' : SmoothManifoldCat} (j : C^∞⟮X'.I, X'.M; X.I, X.M⟯)
    (hj : RestrictHyp j) (A : ProManifold.Halation X) :
    ∃ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y)
      (h : IsSmoothEmbedding X'.I Y.I ∞ (e.toFun ∘ j)),
      Nonempty (Under.mk A.obj.hom ≅ Under.mk e.toNbhd) ∧
        (A.restrict j hj).obj = Under.mk (e.restrict j h).toNbhd :=
  ⟨_, A.repEmb, restrict_hyp hj A, ⟨A.repIso⟩, rfl⟩

/-- The restriction of the halation of `ℝ` in `ℝ` to `∅` lies over `∅ ↪ ℝ`.

See more: Pstrągowski, Dualizable objects in bicategories, p. 45, prose.
Catalogue: qt-con-restriction-of-a-halation-to-a-submanifold. -/
theorem restrictMap_comm_idRealHalation_empty :
    (idRealHalation.restrict emptyToReal restrictHyp_emptyToReal).obj.hom ≫
        idRealHalation.restrictMap emptyToReal restrictHyp_emptyToReal =
      ProManifold.ofFunctor.map emptyToReal ≫ idRealHalation.obj.hom :=
  restrictMap_comm _ _ _

end HalationRestrictChecks

end
