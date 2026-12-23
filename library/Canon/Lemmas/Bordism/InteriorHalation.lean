/-
The halation of an embedding into the interior that need not be linear in charts.
-/
import Canon.Lemmas.Bordism.InteriorModel
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# The halation of an embedding, without charts

`SmoothManifoldCat.InteriorEmbedding` asks for an embedding that is linear in suitable charts of the
target. If the target has a boundary, some smooth embeddings into its interior have no such charts.
This file takes the open neighbourhoods of the image of any smooth map into the interior and shows
that the pro-manifold of the neighbourhoods of a smooth embedding is a halation all the same.

## Main definitions

* `SmoothManifoldCat.toImageNbhd`: the map from `X` to the pro-manifold of the open neighbourhoods
  of its image in the interior of `Y`.

## Main results

* `SmoothManifoldCat.toImageNbhd_eq_toNbhd`: for an `InteriorEmbedding` it is the halation.
* `SmoothManifoldCat.nonempty_iso_toNbhd_interior`: the neighbourhoods in `Y` and those in the
  interior of `Y`, taken as a manifold without boundary, give isomorphic pro-manifolds under `X`.
* `SmoothManifoldCat.isHalationOfDim_toImageNbhd`: for a smooth topological embedding with injective
  differentials it is a halation of dimension `dim Y`.
* `SmoothManifoldCat.isHalationOfDim_toImageNbhd_halfSpace`: the same if `X` has a boundary.
-/

open CategoryTheory Limits Opposite Set Function Manifold Module TopologicalSpace Topology
open scoped ContDiff Topology

noncomputable section

namespace SmoothManifoldCat

variable {X Y : SmoothManifoldCat} (f : C^∞⟮X.I, X.M; Y.I, Y.M⟯)

/-- The open subsets of the interior of `Y` that contain the image of `f`. -/
abbrev ImageNbhd : Type :=
  {U : Opens Y.M // range f ⊆ U ∧ (U : Set Y.M) ⊆ Y.I.interior Y.M}

/-- The neighbourhoods of the image as submanifolds of `Y`, with the inclusions. -/
def imageNbhdDiagram : ImageNbhd f ⥤ SmoothManifoldCat where
  obj U := Y.ofOpens U.1
  map h := ⟨Opens.inclusion (leOfHom h), contMDiff_inclusion (I := Y.I) (leOfHom h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The pro-manifold of the neighbourhoods of the image. -/
def imageNbhd (hr : range f ⊆ Y.I.interior Y.M) : ProManifold where
  Index := ImageNbhd f
  isCofiltered :=
    haveI : IsCodirectedOrder (ImageNbhd f) := ⟨fun U V => ⟨⟨U.1 ⊓ V.1,
      subset_inter U.2.1 V.2.1, fun _ h => U.2.2 h.1⟩,
      (inf_le_left : U.1 ⊓ V.1 ≤ U.1), (inf_le_right : U.1 ⊓ V.1 ≤ V.1)⟩⟩
    haveI : Nonempty (ImageNbhd f) := ⟨⟨Y.interiorOpens, hr, le_rfl⟩⟩
    inferInstance
  diagram := imageNbhdDiagram f

/-- The map from `X` to a neighbourhood of its image. -/
def toImage (U : ImageNbhd f) : X ⟶ Y.ofOpens U.1 :=
  ⟨fun x => ⟨f x, U.2.1 ⟨x, rfl⟩⟩,
    (ContMDiff.subtypeVal_comp_iff (I := X.I) (I' := Y.I) _ _).mp f.contMDiff⟩

/-- The map from `X` to the pro-manifold of the neighbourhoods of its image. -/
def toImageNbhd (hr : range f ⊆ Y.I.interior Y.M) : ProManifold.of X ⟶ imageNbhd f hr :=
  ⟨(colimit.desc ((imageNbhd f hr).diagram.op ⋙ coyoneda)
    { pt := (ProManifold.of X).copresheaf
      ι := { app := fun U => coyoneda.map (toImage f U.unop).op ≫
                colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)
             naturality := fun _ _ _ => by ext; rfl } }).op⟩

/-- For an embedding that is linear in charts this is its halation. -/
theorem toImageNbhd_eq_toNbhd (e : InteriorEmbedding X Y) :
    toImageNbhd ⟨e.toFun, e.isSmoothEmbedding.contMDiff⟩ e.range_subset_interior = e.toNbhd :=
  rfl

/-! ### The interior without boundary -/

variable {f}

/-- The neighbourhoods in `Y` are those in the interior of `Y`. -/
def imageNbhdEquiv (e : InteriorEmbedding X Y.interior) (he : ∀ x, Y.interiorVal (e.toFun x) = f x) :
    ImageNbhd f ≃o e.NbhdIndex where
  toFun V := ⟨⟨Y.interiorVal ⁻¹' V.1, V.1.isOpen.preimage continuous_subtype_val⟩, by
      rintro _ ⟨x, rfl⟩
      exact mem_of_eq_of_mem (s := V.1) (he x) (V.2.1 ⟨x, rfl⟩), fun p _ => by
      let _ := Y.interiorCharts
      exact BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Y.E)) (M := Y.interiorOpens) (x := p)⟩
  invFun U := ⟨⟨Y.interiorVal '' U.1, Y.interiorOpens.isOpen.isOpenMap_subtype_val _ U.1.isOpen⟩, by
      rintro _ ⟨x, rfl⟩
      exact ⟨e.toFun x, U.2.1 ⟨x, rfl⟩, he x⟩, by
      rintro _ ⟨p, -, rfl⟩
      exact p.2⟩
  left_inv V := Subtype.ext <| Opens.ext <| (Subtype.image_preimage_coe _ _).trans <|
    inter_eq_self_of_subset_right V.2.2
  right_inv U := Subtype.ext <| Opens.ext <| preimage_image_eq _ Subtype.val_injective
  map_rel_iff' {V W} := ⟨fun h y hy => h (x := ⟨y, V.2.2 hy⟩) hy, fun h _ hp => h hp⟩

/-- A neighbourhood in `Y` is isomorphic to the same neighbourhood in the interior of `Y`. -/
def imageNbhdIso (V : Opens Y.M) (hV : (V : Set Y.M) ⊆ Y.I.interior Y.M) :
    Y.interior.ofOpens ⟨Y.interiorVal ⁻¹' V, V.isOpen.preimage continuous_subtype_val⟩ ≅
      Y.ofOpens V :=
  have hr : range (Subtype.val : V → Y.M) ⊆ Y.I.interior Y.M := by simpa using hV
  { hom := ⟨fun p => ⟨Y.interiorVal p.1, p.2⟩,
      (ContMDiff.subtypeVal_comp_iff (I := Y.interior.I) (I' := Y.I) _ _).mp
        (Y.contMDiff_interiorVal.comp (contMDiff_subtype_val (I := Y.interior.I)))⟩
    inv := ⟨fun q => ⟨toInterior (X := Y.ofOpens V) Subtype.val hr q, q.2⟩,
      (ContMDiff.subtypeVal_comp_iff (I := Y.I) (I' := Y.interior.I) _ _).mp
        (contMDiff_toInterior (X := Y.ofOpens V) (contMDiff_subtype_val (I := Y.I) (U := V)) hr)⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- The halation of an embedding on a neighbourhood. -/
theorem ι_toNbhd (e : InteriorEmbedding X Y) (U : e.NbhdIndex) :
    colimit.ι (e.nbhdDiagram.op ⋙ coyoneda) (op U) ≫ e.toNbhd.hom.unop =
      coyoneda.map (e.corestrict U).op ≫
        colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) :=
  colimit.ι_desc _ _

/-- **Neighbourhoods in the interior.** The open neighbourhoods of `X` in the interior of `Y`, taken
as submanifolds of `Y`, and those in the interior of `Y` as a manifold without boundary give
isomorphic pro-manifolds under `X`. -/
theorem nonempty_iso_toNbhd_interior (hr : range f ⊆ Y.I.interior Y.M)
    (e : InteriorEmbedding X Y.interior) (he : ∀ x, Y.interiorVal (e.toFun x) = f x) :
    Nonempty (Under.mk (toImageNbhd f hr) ≅ Under.mk e.toNbhd) := by
  obtain rfl : f = ⟨Y.interiorVal ∘ e.toFun,
      Y.contMDiff_interiorVal.comp e.isSmoothEmbedding.contMDiff⟩ :=
    ContMDiffMap.ext fun x => (he x).symm
  let w : (imageNbhdEquiv e he).equivalence.functor ⋙ e.nbhdDiagram ≅ imageNbhdDiagram _ :=
    NatIso.ofComponents (fun V => imageNbhdIso V.1 V.2.2) fun _ => rfl
  let E := (imageNbhdEquiv e he).equivalence
  let β : colimit ((imageNbhdDiagram _).op ⋙ coyoneda) ≅ colimit (e.nbhdDiagram.op ⋙ coyoneda) :=
    HasColimit.isoOfEquivalence E.op (Functor.isoWhiskerRight (NatIso.op w).symm coyoneda)
  refine ⟨Under.isoMk (InducedCategory.isoMk β.symm.op) ?_⟩
  refine InducedCategory.hom_ext (Quiver.Hom.unop_inj (colimit.hom_ext fun U => ?_))
  refine (HasColimit.ι_isoOfEquivalence_inv_assoc (G := e.nbhdDiagram.op ⋙ coyoneda) E.op _ U
    _).trans ?_
  exact (_ ≫= _ ≫= colimit.ι_desc _ _).trans (ι_toNbhd e U.unop).symm

/-- The differentials of an embedding into the interior are injective. -/
theorem injective_mfderiv_toFun (e : InteriorEmbedding X Y) (x : X.M) :
    Injective (mfderiv X.I Y.I e.toFun x) :=
  Manifold.IsImmersionAt.mfderiv_injective (by simp)
    (e.isSmoothEmbedding.isImmersion.isImmersionAt x)

/-- The differential of the inclusion of the interior is the identity. -/
theorem mfderiv_interiorVal (p : Y.interior.M) :
    mfderiv Y.interior.I Y.I Y.interiorVal p = ContinuousLinearMap.id ℝ Y.E := by
  let c := (interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩
  have hc : c p ∈ c.target := c.map_source (Y.interior.chartedSpace.mem_chart_source p)
  have key : ∀ y ∈ c.target, extChartAt Y.I p.1 (c.symm y).1 = y := fun y hy => by
    obtain ⟨h₁, h₂⟩ := interiorCharts_symm hy
    exact (congrArg (extChartAt Y.I p.1) h₂).trans ((extChartAt Y.I p.1).right_inv h₁)
  refine ((Y.contMDiff_interiorVal.mdifferentiableAt (x := p) (by simp)).mfderiv).trans ?_
  refine (Filter.EventuallyEq.fderivWithin_eq (f := id) (mem_nhdsWithin_of_mem_nhds
    (Filter.mem_of_superset (c.open_target.mem_nhds hc) key)) (key _ hc)).trans ?_
  rw [show range Y.interior.I = univ from range_id]
  exact fderivWithin_id (𝕜 := ℝ) (E := Y.E) (x := c p) uniqueDiffWithinAt_univ

/-- **Embeddings without charts.** The embeddings of a manifold without boundary in the interior of
`Y`, taken as a manifold without boundary, are the smooth topological embeddings with injective
differentials that have only interior points of `Y` as values. -/
theorem exists_interiorEmbedding_interior_iff {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] {f : M → Y.M} :
    (∃ e : InteriorEmbedding { E := E, H := E, I := 𝓘(ℝ, E), M := M } Y.interior,
      ∀ x, Y.interiorVal (e.toFun x) = f x) ↔
    ContMDiff 𝓘(ℝ, E) Y.I ∞ f ∧ IsEmbedding f ∧ (∀ x, Injective (mfderiv 𝓘(ℝ, E) Y.I f x)) ∧
      range f ⊆ Y.I.interior Y.M := by
  refine ⟨?_, fun h => exists_interiorEmbedding_interior h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  rintro ⟨e, he⟩
  obtain rfl : Y.interiorVal ∘ e.toFun = f := funext he
  have hs := e.isSmoothEmbedding.contMDiff
  refine ⟨Y.contMDiff_interiorVal.comp hs,
    IsEmbedding.subtypeVal.comp e.isSmoothEmbedding.isEmbedding, fun x => ?_, ?_⟩
  · rw [mfderiv_comp x (Y.contMDiff_interiorVal.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), mfderiv_interiorVal]
    exact injective_mfderiv_toFun e x
  · rintro _ ⟨x, rfl⟩
    exact (e.toFun x).2

/-- **The halation of a smooth embedding.** A smooth map `f` from a manifold without boundary to `Y`
that is a topological embedding with injective differentials and has only interior points as values
has a halation of dimension `dim Y`: the pro-manifold of the open neighbourhoods of its image in the
interior of `Y`. -/
theorem isHalationOfDim_toImageNbhd {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] (f : C^∞⟮𝓘(ℝ, E), M; Y.I, Y.M⟯) (hf : IsEmbedding f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) Y.I f x)) (hr : range f ⊆ Y.I.interior Y.M) :
    ProManifold.IsHalationOfDim
      (toImageNbhd (X := { E := E, H := E, I := 𝓘(ℝ, E), M := M }) f hr) (finrank ℝ Y.E) := by
  obtain ⟨e, he⟩ := exists_interiorEmbedding_interior f.contMDiff hf hd hr
  exact ⟨Y.interior, e, rfl, nonempty_iso_toNbhd_interior hr e he⟩

/-- The same for a manifold with boundary in the place of the manifold without boundary. -/
theorem isHalationOfDim_toImageNbhd_halfSpace {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
    [SecondCountableTopology M] (f : C^∞⟮𝓡∂ n, M; Y.I, Y.M⟯) (hf : IsEmbedding f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) Y.I f x)) (hr : range f ⊆ Y.I.interior Y.M) :
    ProManifold.IsHalationOfDim
      (toImageNbhd
        (X := { E := EuclideanSpace ℝ (Fin n), H := EuclideanHalfSpace n, I := 𝓡∂ n, M := M }) f hr)
      (finrank ℝ Y.E) := by
  obtain ⟨e, he⟩ := exists_interiorEmbedding_interior_halfSpace f.contMDiff hf hd hr
  exact ⟨Y.interior, e, rfl, nonempty_iso_toNbhd_interior hr e he⟩

end SmoothManifoldCat
