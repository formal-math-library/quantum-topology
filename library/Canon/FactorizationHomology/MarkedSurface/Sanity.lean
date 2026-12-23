import Canon.FactorizationHomology.MarkedSurface
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.FactorizationHomology.Coefficient.Sanity
import Canon.FactorizationHomology.Collar.Sanity
import Canon.Lemmas.FactorizationHomology.AttachmentPlane
import Canon.Lemmas.FactorizationHomology.AttachmentReachable
import Canon.Lemmas.FactorizationHomology.AttachmentUnique
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Canon.Lemmas.FactorizationHomology.EmptyImageLFP
import Canon.Lemmas.FactorizationHomology.IntervalModuleAdjoint
import Canon.Lemmas.FactorizationHomology.LargeSurfaceCollar
import Canon.Lemmas.FactorizationHomology.PunctureLift
import Canon.Lemmas.FactorizationHomology.SkewProjection
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraLFP
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraMonoidal
import Canon.Lemmas.FactorizationHomology.ZeroAlgebraTriangle
import Canon.Lemmas.FactorizationHomology.ZeroRingDisks
import Canon.Lemmas.FactorizationHomology.ZeroRingIntervalModule
import Canon.Lemmas.FactorizationHomology.ZeroRingLFP
import Canon.Lemmas.InfinityCat.OperadicNerveColimit
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.VertexExtensionSlice
import Canon.Lemmas.PrOperad.LFP
import Canon.Lemmas.PrOperad.ModuleCat
import Canon.Lemmas.PrOperad.Object
import Canon.Lemmas.PrOperad.Simplices
import Canon.Lemmas.PrOperad.ZeroRingMonoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Tests for the distinguished object and the module structure of a marked interval

Factorization homology with values in `PrTensor.PrOp k` exists by a theorem of the sources.
Here it is built over the zero ring, where the zero category is the category of modules.

* An example: over the zero ring the zero category is the module category of every collar, and
  its object is the distinguished object
  (`isIntervalModuleOf_and_isDistinguishedObject_zeroRing`).
* A non-example: over a nontrivial ring the zero algebra, which sends every surface to the
  category with one object and one morphism, sends the embedding of the empty surface to this
  object, but the object is not a distinguished object, because the zero algebra is not a
  factorization homology: it is not symmetric monoidal
  (`sendsEmptyTo_zeroAlgebra_and_not_isDistinguishedObject`).
* A non-example: a map that is constant at a category has no distinguished object
  (`not_isDistinguishedObject_const`).
* The category of the distinguished object is the value of the map on the surface
  (`app_pt_of_isDistinguishedObject`), which is the factorization homology of the surface with
  coefficients in the restriction of the map to disks
  (`isSurfaceFactorizationHomology_of_isDistinguishedObject`); the distinguished object and its
  category are unique (`eq_of_isDistinguishedObject`, `cat_eq_of_isDistinguishedObject`).
* The functor that the map gives on an embedding of surfaces carries the distinguished object
  of the source to the distinguished object of the target, up to isomorphism
  (`nonempty_iso_of_isDistinguishedObject`).
* The form of the sources: the distinguished object is the image of the unit object of a unit
  category under the functor that the map gives on the embedding of an empty surface
  (`exists_unit_functor_of_isDistinguishedObject`); when the value on an empty surface is the
  category of `k`-modules with distinguished object `k`, it is the image of `k` under a
  cocontinuous linear functor from the `k`-modules
  (`exists_functor_moduleCat_of_isDistinguishedObject`); a factorization homology has exactly
  one distinguished object on every surface (`existsUnique_isDistinguishedObject`).
* The module category of a marked interval.  The clause on the attachment of discs holds for
  the zero algebra along every collar, but over a nontrivial ring the zero algebra gives no such
  module category, being no factorization homology
  (`sendsAttachmentsTo_zeroAlgebra_and_not_isIntervalModuleOf`), and the category of modules
  fails even that clause (`not_sendsAttachmentsTo_zeroAlgebra_kMod`).  The attaching embedding
  goes to the action (`app_edge_attach_of_sendsAttachmentsTo`), so the module category is the
  value of the map on the surface (`app_pt_of_isIntervalModuleOf`), the algebra is its value on
  the disc (`app_vertex_withDisk_of_isIntervalModuleOf`), and both are determined
  (`cat_eq_algebra_of_isIntervalModuleOf`), as are the values of the action
  (`actionObj_eq_of_isIntervalModuleOf`), its associator
  (`eq_actionAssocCell_of_isIntervalModuleOf`) and the twist and the braiding of the algebra
  (`twist_eq_of_isIntervalModuleOf`, `braiding_eq_of_isIntervalModuleOf`).  The module category is
  the category of the distinguished object (`cat_eq_of_isIntervalModuleOf`,
  `isIntervalModuleOf_iff_of_isDistinguishedObject`).  The clause on the multiplication next to
  the surface is not implied by the others
  (`exists_carriesRightAction_and_not_sendsAttachmentsTo`).  The internal endomorphism algebra of
  each of its objects is defined: the action of the algebra on an object is a left adjoint
  (`isLeftAdjoint_actionLeft_of_isIntervalModuleOf`), so with the distinguished object the module
  category gives the moduli algebra, whose object represents the morphisms to the distinguished
  object (`exists_moduliAlgebra_of_isIntervalModuleOf`).
* The module category is the factorization homology of the surface: at the surface itself it is
  the colimit over the discs in it (`isLeftKanExtendedAt_of_isIntervalModuleOf`), so a surface
  whose points form no small set, such as a large disjoint union of planes, has a collar and no
  module category (`exists_collar_forall_not_isIntervalModuleOf`).  The category and the algebra
  do not depend on the interval (`cat_eq_of_two_intervals`).  For the plane with the interval at
  its end the action is the tensor product
  (`nonempty_action_iso_tensor_of_isIntervalModuleOf_plane`), and over the zero ring the plane
  and the punctured plane are examples (`isIntervalModuleOf_zeroRing_plane_punctured`).
* The distinguished object of a factorization homology computed in the locally finitely
  presentable categories: over the zero ring the object of the zero category is one, on every
  surface (`isLFPDistinguishedObject_zeroRing`), and over a nontrivial ring the zero algebra is a
  non-example there too
  (`sendsEmptyTo_zeroAlgebraLFP_and_not_isLFPDistinguishedObject`); the category of the
  distinguished object is locally finitely presentable
  (`isLocallyFinitelyPresentable_of_isLFPDistinguishedObject`) and is the factorization
  homology of the surface (`isSurfaceFactorizationHomology_of_isLFPDistinguishedObject`); the
  object and its category are unique (`eq_of_isLFPDistinguishedObject`,
  `cat_eq_of_isLFPDistinguishedObject`) and agree with the distinguished object among all
  locally presentable categories whenever the map is a factorization homology there as well
  (`eq_of_isLFPDistinguishedObject_of_isDistinguishedObject`); embeddings carry it to the
  distinguished object of the target (`nonempty_iso_of_isLFPDistinguishedObject`); it is the
  image of the unit object of a unit category (`exists_unit_functor_of_isLFPDistinguishedObject`),
  and of `k` under a pointing map from the `k`-modules when the value on an empty surface is
  the category of `k`-modules (`exists_functor_moduleCat_of_isLFPDistinguishedObject`); every
  surface has exactly one (`existsUnique_isLFPDistinguishedObject`).
* The cells of a cocontinuous linear action carry it, so the modules over a ring acting on
  themselves are an example of `PrTensor.PrOp.CarriesRightAction`; constant simplices are none
  (`carriesRightAction_standard`, `not_carriesRightAction_constant`).  Beside the simplices of the
  tensor product and of the action, only the associator and the inverse of the unitor carry it
  (`carriesRightAction_assoc_iff`, `carriesRightAction_unit_iff`).  The chosen composites may be
  any morphisms isomorphic to the composites (`carriesRightAction_of_isos`), and simplices that
  carry two actions show that these have the same values (`actionObj_eq_of_carriesRightAction`).
  The cells lie among the locally finitely presentable categories exactly when the categories
  are such and tensor product, action and unit preserve compact objects (`standard_mem_LFPOp_iff`).
* Forgetting the surface commutes with the multiplication of two discs: the two triangles have
  the standard sides and one third side (`mulBesideTriangles_faces`), and the forgettings drop
  the surface and keep the discs in order (`index_forget`); the composite embeddings
  are equal (`attachMulHom_comp_forget`), and so are the composites of projections and tensor
  products (`actionTensorHom_comp_proj`).  Next to every surface the tensor product is the same
  (`tensorObj_eq_of_sendsMulBesideTo`).  The forgettings go to the projections
  (`app_edges_of_sendsMulBesideTo`), with the zero algebra an example and the modules a
  non-example (`sendsMulBesideTo_zeroAlgebra`, `not_sendsMulBesideTo_zeroAlgebra_kMod`);
  the standard simplices, those of the modules over
  a ring for example, satisfy `PrTensor.PrOp.IsTensorBeside` with identity homotopies and no
  others (`isTensorBeside_standard`, `exists_isTensorBeside_modules`, `isTensorBeside_iff`),
  and any two that satisfy it have the same third edge (`δ_one_eq_of_isTensorBeside`);
  constant simplices do not (`not_isTensorBeside_constant`).
* The strict values are a normalisation.  A map that sends the standard morphisms next to a
  surface to morphisms isomorphic to the projections and the tensor products, with no condition
  on the isomorphisms, is naturally equivalent over pointed sets to one that multiplies next to
  the surface on the nose (`exists_sendsMulBesideTo_of_iso`); when the isomorphisms are
  coherent with the action, to one that sends the attachments to the action on the nose
  (`exists_isIntervalModuleOf_of_iso`, applicable at every surface other than the plane by
  `edge_attach_ne_mul_of_ne_plane`); and naturally equivalent maps give module categories and
  algebras whose actions are equivalent as functors of two variables
  (`exists_equivalence_of_areNaturallyEquivalentOver`,
  `exists_equivalence_of_isIntervalModuleOf`).
* A concrete collar, the plane as a collar of its own end `x = +∞`, for which the module
  category of the plane has `A` as its underlying category
  (`cat_eq_algebra_of_isIntervalModuleOf_plane`); the clause on attachments holds and the
  notion fails there for the zero algebra (`sendsAttachmentsTo_zeroAlgebra_plane`).  An
  embedding of the plane onto a half-plane that the plane continues beyond is no collar, and no
  map gives a module category through it (`not_isIntervalModuleOf_negExp`).  A collar need not
  cover its surface and the surface may be punctured: the half-plane `2 < x` in the plane, and
  a sector at the puncture of the punctured plane
  (`sendsAttachmentsTo_zeroAlgebra_beyond`, `sendsAttachmentsTo_zeroAlgebra_punctured`).
* The setting of the locally finitely presentable categories: for a map that factors through
  them the algebra and the module category are locally finitely presentable and the action
  sends compact objects to compact objects
  (`isLocallyFinitelyPresentable_of_isIntervalModuleOf`).
-/

namespace FactorizationHomology.MarkedSurfaceSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat PrTensor

universe w

variable {k : Type w} [CommRing k]

/-- **Non-example.**  Over a nontrivial ring, the zero algebra sends the embedding of the empty
surface in a surface `S` to the object of the zero category, but this object is not a
distinguished object of `S`: the zero algebra is not a factorization homology, because it is
not symmetric monoidal: its value on the empty surface is the zero category and not the
unit. -/
theorem sendsEmptyTo_zeroAlgebra_and_not_isDistinguishedObject (k : Type w) [CommRing k]
    [Nontrivial k] (s : Bool) (S : Surface.{w + 1} s) :
    SendsEmptyTo (zeroAlgebra k s) S (PrCat.zero k) (Functor.empty _) ∧
      ¬ IsDistinguishedObject (zeroAlgebra k s) S (PrCat.zero k) (Functor.empty _) :=
  ⟨zeroAlgebra_app_ofEmpty k s S, fun h => not_isSymMonFunctor_zeroAlgebra k s h.1.2.1⟩

/-- **Non-example.**  A map from the ∞-category of surfaces to `PrOp k` that is constant at a
category has no distinguished object: it sends the empty family of surfaces to that category
and not to the empty family of categories, so it does not send the embedding of the empty
surface to an object. -/
theorem not_isDistinguishedObject_const {s : Bool} (C : Pr.{w, w, w+1} k) (S : Surface.{w + 1} s)
    (M : Pr.{w, w, w+1} k) (O : M.carrier) :
    ¬ IsDistinguishedObject (SSet.const (PrOp.pt C) : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k)
      S M O := by
  intro h
  have h₁ := congrArg ((PrOp.{w} k).δ 1) h.2
  rw [PrOp.δ_one_edge, ← SSet.δ_naturality_apply] at h₁
  have h₂ : PrOp.vertex (PrOp.Fam.single C) = PrOp.vertex (PrOp.Fam.empty k) :=
    Eq.trans (by simp [SSet.const, PrOp.pt]) h₁
  exact absurd (congrArg Sigma.fst (PrOp.vertex_injective h₂)) Nat.one_ne_zero

/-- The category of the distinguished object of a surface is the value of the map on the
surface. -/
theorem app_pt_of_isDistinguishedObject {s : Bool} {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} s} {M : Pr.{w, w, w+1} k} {O : M.carrier}
    (h : IsDistinguishedObject 𝔽 S M O) : 𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M :=
  h.2.app_pt

/-- A map with a distinguished object is a factorization homology of surfaces: the functor that
it gives between the underlying ∞-categories is the factorization homology with coefficients
in its restriction to the disks, and the category of the distinguished object of `S` is the
factorization homology of `S`. -/
theorem isSurfaceFactorizationHomology_of_isDistinguishedObject {s : Bool}
    {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} s} {M : Pr.{w, w, w+1} k}
    {O : M.carrier} (h : IsDistinguishedObject 𝔽 S M O) :
    ∃ h' : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} s).2,
      IsSurfaceFactorizationHomology.{w + 1, w} s false (PrOp.proj k) ((Disk2Op s false).ι ≫ 𝔽)
          (underlyingMap 𝔽 h') ∧
        ((underlyingMap 𝔽 h').app _ (Mfld2Op.vertex S)).1 = PrOp.pt M :=
  ⟨h.1.2.1.1, ⟨h.1.1, preimage_ι_comp_underlyingMap 𝔽 h.1.2.1.1,
    (isLeftKanExtendedFromDisk2_iff false 𝔽 h.1.2.1.1).1 h.1.2.2⟩,
    app_pt_of_isDistinguishedObject h⟩

/-- The distinguished object of a surface is unique. -/
theorem eq_of_isDistinguishedObject {s : Bool} {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} s} {M : Pr.{w, w, w+1} k} {O O' : M.carrier}
    (h : IsDistinguishedObject 𝔽 S M O) (h' : IsDistinguishedObject 𝔽 S M O') : O = O' :=
  congrArg PrOp.Fam.Hom.toObj (PrOp.edge_injective (h.2.symm.trans h'.2))

/-- The category of the distinguished object of a surface is unique. -/
theorem cat_eq_of_isDistinguishedObject {s : Bool} {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} s} {M M' : Pr.{w, w, w+1} k} {O : M.carrier} {O' : M'.carrier}
    (h : IsDistinguishedObject 𝔽 S M O) (h' : IsDistinguishedObject 𝔽 S M' O') : M = M' :=
  PrOp.pt_injective ((app_pt_of_isDistinguishedObject h).symm.trans
    (app_pt_of_isDistinguishedObject h'))

/-- The functor that the map gives on an embedding `g` of a surface `S` in a surface `T`
carries the distinguished object of `S` to the distinguished object of `T`, up to
isomorphism. -/
theorem nonempty_iso_of_isDistinguishedObject {s : Bool}
    {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k} {S T : Surface.{w + 1} s} {M N : Pr.{w, w, w+1} k}
    {O : M.carrier} {P : N.carrier}
    (g : OperadicNerve.Fam.singleObj _ _ S ⟶ OperadicNerve.Fam.singleObj _ _ T)
    (G : PrOp.Fam.single M ⟶ PrOp.Fam.single N)
    (hg : 𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = PrOp.edge G)
    (hO : IsDistinguishedObject 𝔽 S M O) (hP : IsDistinguishedObject 𝔽 T N P) :
    Nonempty ((PrOp.Fam.Hom.toFunctor G).obj O ≅ P) :=
  nonempty_iso_of_sendsEmptyTo g G hg hO.2 hP.2

/-- **The form of the sources.**  Let `O` be the distinguished object of `S`.  Then there are a
category `V` with an object `u` whose edge from the empty family is coCartesian, so that `V` is
a unit of the locally presentable linear categories, as `Vect_k` is, and `u` is its unit
object, as `k` is; an empty surface `E`; and a cocontinuous linear functor `G` from `V` to
`M`, the image under `𝔽` of the embedding of `E` in `S`, such that `G` sends the unit object
`u` to an object isomorphic to `O`. -/
theorem exists_unit_functor_of_isDistinguishedObject {s : Bool}
    {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} s} {M : Pr.{w, w, w+1} k}
    {O : M.carrier} (h : IsDistinguishedObject 𝔽 S M O) :
    ∃ (V : Pr.{w, w, w+1} k) (u : V.carrier) (E : Surface.{w + 1} s) (_ : IsEmpty E)
      (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : V.carrier ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      IsCoCartesianEdge (PrOp.proj k) (PrOp.edge (PrOp.Fam.Hom.ofObj u)) ∧
        𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
          PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
        Nonempty (G.obj u ≅ O) :=
  exists_functor_obj_iso_of_sendsEmptyTo h.1.2.1 h.2

/-- The category of `k`-modules, as a locally presentable `k`-linear category. -/
abbrev kMod (k : Type w) [CommRing k] : Pr.{w, w, w+1} k where
  carrier := ModuleCat.{w} k
  isLocallyPresentable := PrTensor.isLocallyPresentable_moduleCat k

/-- **The form of the sources, with `Vect_k`.**  Let the value of `𝔽` on an empty surface `E`
be `Vect_k`, the category of `k`-modules, with distinguished object `k`, as for factorization
homology in the sources.  Then the distinguished object `O` of a surface `S` is, up to
isomorphism, the image of `k` under a cocontinuous linear functor `G` from `Vect_k` to `M`: the
image under `𝔽` of the embedding of `E` in `S`. -/
theorem exists_functor_moduleCat_of_isDistinguishedObject {s : Bool}
    {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k} {E S : Surface.{w + 1} s} (hE : IsEmpty E)
    {M : Pr.{w, w, w+1} k} {O : M.carrier}
    (h₀ : IsDistinguishedObject 𝔽 E (kMod k) (ModuleCat.of k k))
    (h : IsDistinguishedObject 𝔽 S M O) :
    ∃ (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : ModuleCat.{w} k ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      𝔽.app _ ((Mfld2Op.ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
          PrOp.edge (PrOp.Fam.Hom.ofFunctor (C := kMod k) G hG) ∧
        Nonempty (G.obj (ModuleCat.of k k) ≅ O) :=
  exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty h.1.2.1.1 hE h₀.2 h.2

/-- **The distinguished object exists and is unique.**  Let `𝔽` be a factorization homology: an
algebra on the disks, symmetric monoidal, and a left Kan extension from the disks.  Then every
surface `T` has exactly one pair of a category and an object of it that is a distinguished
object of `T`. -/
theorem existsUnique_isDistinguishedObject {s : Bool} {𝔽 : (Mfld2Op.{w + 1} s).1 ⟶ PrOp.{w} k}
    (h₁ : IsDiskAlgebra s false (PrOp.proj k) ((Disk2Op.{w + 1} s false).ι ≫ 𝔽))
    (h₂ : IsSymMonFunctor (Mfld2Op.{w + 1} s).2 (PrOp.proj k) 𝔽)
    (h₃ : IsLeftKanExtendedFromDisk2.{w + 1, w} s false (PrOp.proj k) 𝔽) (T : Surface.{w + 1} s) :
    ∃! p : (N : Pr.{w, w, w+1} k) × N.carrier, IsDistinguishedObject 𝔽 T p.1 p.2 := by
  obtain ⟨N, P, hP⟩ := exists_sendsEmptyTo h₂.1 T
  refine ⟨⟨N, P⟩, ⟨⟨h₁, h₂, h₃⟩, hP⟩, ?_⟩
  rintro ⟨N', P'⟩ h'
  obtain rfl : N' = N := cat_eq_of_isDistinguishedObject h' ⟨⟨h₁, h₂, h₃⟩, hP⟩
  obtain rfl : P' = P := eq_of_isDistinguishedObject h' ⟨⟨h₁, h₂, h₃⟩, hP⟩
  rfl

/-- The attaching embedding goes to the action: the map sends the edge of the embedding of `S`
and a disc in `S` to the edge of the functor `(m, a) ↦ m ⊙ᵣ a`. -/
theorem app_edge_attach_of_sendsAttachmentsTo {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (h : SendsAttachmentsTo 𝔽 c A M) :
    ∃ (hc : Surface.IsProperAtEnd c) (act : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)),
      𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachHom c hc)) =
        PrOp.edge (PrOp.Fam.actionHom A M act) := by
  obtain ⟨hc, ⟨tensor, act, ⟨h', a, hτ, -⟩, -⟩, -⟩ := h
  exact ⟨hc, act, ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _).symm).trans
    (SSet.δ_naturality_apply 𝔽 0 _)).trans
      ((congrArg ((PrOp.{w} k).δ 0) hτ).trans (PrOp.δ_zero_triangle _ _ _))⟩

/-- The two composite embeddings of two discs next to `S` in one disc are equal: multiplying
and then forgetting `S` is forgetting `S` and then multiplying. -/
theorem attachMulHom_comp_forget (S : Surface.{w + 1} false) :
    Mfld2Op.attachMulHom S ≫ OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1 =
      Mfld2Op.forgetFirstHom S ≫ Disk2Op.mulMap.toHom :=
  Mfld2Op.attachMulHom_comp_forget S

/-- The two triangles next to `S`: the first two sides are the multiplication next to `S` and the
forgetting of `S`, and the forgetting of `S` and the multiplication, and the third sides agree. -/
theorem mulBesideTriangles_faces (S : Surface.{w + 1} false) :
    (Mfld2Op.{w + 1} false).1.δ 2 (Mfld2Op.mulBesideTriangles S 0) =
        OperadicNerve.edge (Mfld2Op.attachMulHom S) ∧
      (Mfld2Op.{w + 1} false).1.δ 0 (Mfld2Op.mulBesideTriangles S 0) =
        OperadicNerve.edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) ∧
      (Mfld2Op.{w + 1} false).1.δ 2 (Mfld2Op.mulBesideTriangles S 1) =
        OperadicNerve.edge (Mfld2Op.forgetFirstHom S) ∧
      (Mfld2Op.{w + 1} false).1.δ 0 (Mfld2Op.mulBesideTriangles S 1) =
        OperadicNerve.edge Disk2Op.mulMap.toHom ∧
      (Mfld2Op.{w + 1} false).1.δ 1 (Mfld2Op.mulBesideTriangles S 0) =
        (Mfld2Op.{w + 1} false).1.δ 1 (Mfld2Op.mulBesideTriangles S 1) :=
  ⟨OperadicNerve.δ_two_triangle .., OperadicNerve.δ_zero_triangle ..,
    OperadicNerve.δ_two_triangle .., OperadicNerve.δ_zero_triangle ..,
    (OperadicNerve.δ_one_triangle ..).trans ((congrArg OperadicNerve.edge
      (attachMulHom_comp_forget S)).trans (OperadicNerve.δ_one_triangle ..).symm)⟩

/-- The forgettings drop the surface and keep the discs in their order. -/
theorem index_forget (S : Surface.{w + 1} false) :
    OperadicNerve.Fam.Hom.index (Mfld2Op.forgetFirstHom S) = ![none, some 0, some 1] ∧
      OperadicNerve.Fam.Hom.index (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) =
        ![none, some 0] :=
  ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩

/-- The edges of the notion: the two forgettings go to the projections, the multiplication
next to `S` to `(m, a, b) ↦ (m, a ⊗ b)` and the multiplication of the discs to the tensor
product of `A`. -/
theorem app_edges_of_sendsMulBesideTo {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (h : SendsMulBesideTo 𝔽 A M S) :
    ∃ tensor : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂ (curriedTensor A.carrier)),
      𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) =
        PrOp.edge (PrOp.Fam.Hom.proj (PrOp.Fam.pair M A) 1) ∧
      𝔽.app _ (OperadicNerve.edge (Mfld2Op.forgetFirstHom S)) =
        PrOp.edge (PrOp.Fam.Hom.tripleSndThd M A A) ∧
      𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachMulHom S)) =
        PrOp.edge (PrOp.Fam.actionTensorHom A M tensor) ∧
      𝔽.app _ (OperadicNerve.edge Disk2Op.mulMap.toHom) =
        PrOp.edge (PrOp.Fam.tensorHom A tensor) := by
  obtain ⟨tensor, h₁, h₂⟩ := h
  refine ⟨tensor, ?_, ?_, ?_, ?_⟩
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) h₁).trans (PrOp.δ_zero_triangle _ _ _))
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_two_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 2 _)).trans
        ((congrArg ((PrOp.{w} k).δ 2) h₂).trans (PrOp.δ_two_triangle _ _ _))
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_two_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 2 _)).trans
        ((congrArg ((PrOp.{w} k).δ 2) h₁).trans (PrOp.δ_two_triangle _ _ _))
  · exact ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _).symm).trans
      (SSet.δ_naturality_apply 𝔽 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) h₂).trans (PrOp.δ_zero_triangle _ _ _))

/-- Next to every surface the multiplication of two discs gives one tensor product: two monoidal
structures on the category `A` that a map gives in this way next to two surfaces, whatever their
values, have the same tensor products. -/
theorem tensorObj_eq_of_sendsMulBesideTo {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S S' : Surface.{w + 1} false} {A M M' : Pr.{w, w, w+1} k} (T T' : MonoidalCategory A.carrier)
    (h : letI := T; SendsMulBesideTo 𝔽 A M S)
    (h' : letI := T'; SendsMulBesideTo 𝔽 A M' S') (a b : A.carrier) :
    T.tensorObj a b = T'.tensorObj a b := by
  obtain ⟨t, -, -, -, e⟩ := @app_edges_of_sendsMulBesideTo k _ 𝔽 S A M T h
  obtain ⟨t', -, -, -, e'⟩ := @app_edges_of_sendsMulBesideTo k _ 𝔽 S' A M' T' h'
  have h₁ := congrArg PrOp.Fam.Hom.multi (PrOp.edge_injective (e.symm.trans e'))
  exact congrArg (fun F => F.obj ((PrOp.Fam.pairFunctor A A).obj (a, b))) h₁

/-- The module category is the value of the map on the surface. -/
theorem app_pt_of_sendsAttachmentsTo {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (h : SendsAttachmentsTo 𝔽 c A M) : 𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M := by
  obtain ⟨hc, act, h₀⟩ := app_edge_attach_of_sendsAttachmentsTo h
  have h₁ : 𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.singleObj _ _ S)) =
      PrOp.vertex (PrOp.Fam.single M) :=
    ((congrArg (𝔽.app _) (OperadicNerve.δ_zero_edge _).symm).trans
      (SSet.δ_naturality_apply 𝔽 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) h₀).trans (PrOp.δ_zero_edge _))
  exact (congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _)).trans h₁

/-- The module category of a marked interval of a surface is the value of the map on the
surface. -/
theorem app_pt_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalRightAction A.carrier M.carrier]
    (h : IsIntervalModuleOf 𝔽 c A θ M) : 𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M :=
  app_pt_of_sendsAttachmentsTo h.2.1

/-- The algebra is the value of the map on the disc: the family of `S` and a plane goes to the
family of `M` and `A`. -/
theorem app_vertex_withDisk_of_isIntervalModuleOf
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : IsIntervalModuleOf 𝔽 c A θ M) :
    𝔽.app _ (OperadicNerve.vertex (Mfld2Op.withDisk S)) =
      PrOp.vertex (PrOp.Fam.pair M A) := by
  obtain ⟨hc, act, h₀⟩ := app_edge_attach_of_sendsAttachmentsTo h.2.1
  exact ((congrArg (𝔽.app _) (OperadicNerve.δ_one_edge _).symm).trans
    (SSet.δ_naturality_apply 𝔽 1 _)).trans
      ((congrArg ((PrOp.{w} k).δ 1) h₀).trans (PrOp.δ_one_edge _))

/-- The algebra of a marked interval is unique. -/
theorem cat_eq_algebra_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A A' M M' : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] [MonoidalCategory A'.carrier]
    [MonoidalRightAction A'.carrier M'.carrier] [BraidedCategory A.carrier]
    [BraidedCategory A'.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier} (h : IsIntervalModuleOf 𝔽 c A θ M)
    (h' : IsIntervalModuleOf 𝔽 c A' θ' M') : A = A' ∧ M = M' := by
  have h₁ := PrOp.vertex_injective ((app_vertex_withDisk_of_isIntervalModuleOf h).symm.trans
    (app_vertex_withDisk_of_isIntervalModuleOf h'))
  exact ⟨congrFun (eq_of_heq (Sigma.mk.inj h₁).2) 1, congrFun (eq_of_heq (Sigma.mk.inj h₁).2) 0⟩

/-- The object `m ⊙ᵣ a` of a given action. -/
abbrev actionValue {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (R : MonoidalRightAction A.carrier M.carrier) (m : M.carrier) (a : A.carrier) : M.carrier :=
  R.actionObj m a

/-- The action is determined: two right actions of the same monoidal category on `M` through
the same collar have the same values. -/
theorem actionObj_eq_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (R R' : MonoidalRightAction A.carrier M.carrier)
    (h : letI := R; IsIntervalModuleOf 𝔽 c A θ M) (h' : letI := R'; IsIntervalModuleOf 𝔽 c A θ M)
    (m : M.carrier) (a : A.carrier) : actionValue R m a = actionValue R' m a := by
  obtain ⟨hc, act, e⟩ := @app_edge_attach_of_sendsAttachmentsTo k _ 𝔽 S c A M _ R h.2.1
  obtain ⟨hc', act', e'⟩ := @app_edge_attach_of_sendsAttachmentsTo k _ 𝔽 S c A M _ R' h'.2.1
  have h₁ := congrArg PrOp.Fam.Hom.multi (PrOp.edge_injective (e.symm.trans e'))
  exact congrArg (fun F => F.obj ((PrOp.Fam.pairFunctor M A).obj (m, a))) h₁

/-- The map determines the twist: along all collars, only one automorphism of the identity of a
braided monoidal category gives module categories. -/
theorem twist_eq_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S S' : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {c' : Surface.plane.{w + 1} false ⟶ S'} {A M M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] [MonoidalRightAction A.carrier M'.carrier]
    {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : IsIntervalModuleOf 𝔽 c A θ M)
    (h' : IsIntervalModuleOf 𝔽 c' A θ' M') : θ = θ' :=
  IsDiskAlgebraOf.twist_unique h.1.1 h'.1.1

/-- The map determines the braiding: along all collars, only one braiding of a monoidal category
gives module categories. -/
theorem braiding_eq_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S S' : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {c' : Surface.plane.{w + 1} false ⟶ S'} {A M M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    [MonoidalRightAction A.carrier M'.carrier] (b b' : BraidedCategory A.carrier)
    {θ θ' : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : letI := b; IsIntervalModuleOf 𝔽 c A θ M)
    (h' : letI := b'; IsIntervalModuleOf 𝔽 c' A θ' M') : b = b' :=
  IsDiskAlgebraOf.braiding_unique b b' h.1.1 h'.1.1

/-- The associator is carried by the straight isotopy: if the simplices of the attachment of two
discs give, with that isotopy, an isomorphism `x` from `(m, a, b) ↦ m ⊙ᵣ (a ⊗ b)` to
`(m, a, b) ↦ (m ⊙ᵣ a) ⊙ᵣ b`, it is the associator. -/
theorem eq_actionAssocCell_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : IsIntervalModuleOf 𝔽 c A θ M) (hc : Surface.IsProperAtEnd c)
    (tensor : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂ (curriedTensor A.carrier)))
    (act : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {g : PrOp.Fam.triple M A A ⟶ PrOp.Fam.single M}
    (a : g ⟶ PrOp.Fam.actionTensorHom A M tensor ≫ PrOp.Fam.actionHom A M act)
    (x : PrOp.Fam.actionTensorHom A M tensor ≫ PrOp.Fam.actionHom A M act ⟶
      PrOp.Fam.actionLeftHom A M act ≫ PrOp.Fam.actionHom A M act)
    (h₁ : 𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)) =
      PrOp.triangle (PrOp.Fam.actionTensorHom A M tensor) (PrOp.Fam.actionHom A M act) a)
    (h₂ : PrOp.IsCompositeCell
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachLeftHom c hc) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachAssocPath c hc)))
      (PrOp.Fam.actionLeftHom A M act) (PrOp.Fam.actionHom A M act) (a ≫ x)) :
    x = PrOp.Fam.actionAssocCell A M tensor act := by
  obtain ⟨_, ⟨_, _, ⟨g', a', h₁', h₂'⟩, -⟩, -⟩ := h.2.1
  obtain rfl : g = g' := PrOp.edge_injective
    ((PrOp.δ_one_triangle _ _ a).symm.trans ((congrArg ((PrOp.{w} k).δ 1) (h₁.symm.trans h₁')).trans
      (PrOp.δ_one_triangle _ _ a')))
  obtain rfl : a = a' := PrOp.triangle_injective _ _ (h₁.symm.trans h₁')
  exact (cancel_epi a).1 (h₂.unique h₂')

/-- The trivial monoidal structure of the zero category. -/
@[instance_reducible]
noncomputable def zeroMonoidal (k : Type w) [CommRing k] :
    MonoidalCategory (PrCat.zero.{w} k).carrier :=
  { tensorObj := fun _ _ => Functor.empty _
    whiskerLeft := fun _ _ _ _ => 𝟙 _
    whiskerRight := fun _ _ => 𝟙 _
    tensorHom := fun _ _ => 𝟙 _
    tensorUnit := Functor.empty _
    associator := fun _ _ _ => eqToIso (Subsingleton.elim _ _)
    leftUnitor := fun _ => eqToIso (Subsingleton.elim _ _)
    rightUnitor := fun _ => eqToIso (Subsingleton.elim _ _) }

/-- The trivial right action of the zero category on itself. -/
@[instance_reducible]
noncomputable def zeroAction (k : Type w) [CommRing k] :
    letI := zeroMonoidal k
    MonoidalRightAction (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier :=
  letI := zeroMonoidal k
  { actionObj := fun _ _ => Functor.empty _
    actionHom := fun _ _ => 𝟙 _
    actionHomLeft := fun _ _ => 𝟙 _
    actionHomRight := fun _ _ _ _ => 𝟙 _
    actionAssocIso := fun _ _ _ => eqToIso (Subsingleton.elim _ _)
    actionUnitIso := fun _ => eqToIso (Subsingleton.elim _ _) }

/-- **Example of the attachment clause, non-example of the notion.**  Along every collar the
zero algebra sends the attachment of discs to the action of the zero category on itself, for a
monoidal structure and an action of the zero category; but over a nontrivial ring this is not
the module category of the marked interval, as the zero algebra is no factorization homology. -/
theorem sendsAttachmentsTo_zeroAlgebra_and_not_isIntervalModuleOf (k : Type w) [CommRing k]
    [Nontrivial k] {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    ∃ (_ : MonoidalCategory (PrCat.zero.{w} k).carrier)
      (_ : MonoidalRightAction (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier),
      SendsAttachmentsTo (zeroAlgebra k false) c (PrCat.zero k) (PrCat.zero k) ∧
        ∀ [BraidedCategory (PrCat.zero.{w} k).carrier]
          (θ : 𝟭 (PrCat.zero.{w} k).carrier ≅ 𝟭 (PrCat.zero.{w} k).carrier),
          ¬ IsIntervalModuleOf (zeroAlgebra k false) c (PrCat.zero k) θ (PrCat.zero k) := by
  let := zeroMonoidal k
  let := zeroAction k
  refine ⟨zeroMonoidal k, zeroAction k, ?_, fun θ h => not_isSymMonFunctor_zeroAlgebra k false h.1.2.1⟩
  have tensor : IsCocontinuousMultilinear k
      (PrOp.Fam.uncurry₂ (curriedTensor (PrCat.zero.{w} k).carrier)) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  have act : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction (PrCat.zero.{w} k).carrier
        (PrCat.zero.{w} k).carrier).flip) :=
    fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _
  refine ⟨hc, ⟨tensor, act,
    ⟨_, 𝟙 _, ?_, _, 𝟙 _, PrOp.Fam.actionAssocCell _ _ tensor act, ?_, ?_,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    _, 𝟙 _, Groupoid.inv (PrOp.Fam.actionUnitCell _ _ act), ?_, ?_, Category.comp_id _⟩,
    tensor, ?_, ?_⟩ <;>
    exact zeroAlgebra_app_triangle _ _ _ (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _ (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> first | rfl | exact PrOp.Fam.Hom.index_proj _ _ _)

/-- **Example.**  The zero algebra sends the multiplication of two discs next to every surface
to the tensor product of the zero category. -/
theorem sendsMulBesideTo_zeroAlgebra (k : Type w) [CommRing k] (S : Surface.{w + 1} false) :
    ∃ (_ : MonoidalCategory (PrCat.zero.{w} k).carrier),
      PrOp.IsTensorBeside (PrCat.zero k) (PrCat.zero k)
        ((zeroAlgebra k false).app _ (Mfld2Op.mulBesideTriangles S 0))
        ((zeroAlgebra k false).app _ (Mfld2Op.mulBesideTriangles S 1)) := by
  let := zeroMonoidal k
  refine ⟨zeroMonoidal k, fun i _ => by fin_cases i <;> exact PrCat.additive_linear_preservesColimits_zero k _,
    ?_, ?_⟩ <;>
    exact zeroAlgebra_app_triangle _ _ _ (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _ (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> first | rfl | exact PrOp.Fam.Hom.index_proj _ _ _)

/-- **Non-example.**  Over a nontrivial ring the zero algebra does not send the multiplication
of discs to a tensor product of the category of modules. -/
theorem not_sendsMulBesideTo_zeroAlgebra_kMod (k : Type w) [CommRing k] [Nontrivial k]
    (S : Surface.{w + 1} false) [MonoidalCategory (kMod k).carrier] (M : Pr.{w, w, w+1} k) :
    ¬ SendsMulBesideTo (zeroAlgebra k false) (kMod k) M S := by
  intro h
  obtain ⟨_, h₀, -⟩ := app_edges_of_sendsMulBesideTo h
  have h₁ : (zeroAlgebra k false).app _ (Mfld2Op.pt (Surface.plane.{w + 1} false)) =
      PrOp.pt (kMod k) := by
    refine (congrArg _ (OperadicNerve.pt_eq_vertex _)).trans ?_
    exact ((congrArg _ (OperadicNerve.δ_zero_edge _).symm).trans
      (SSet.δ_naturality_apply _ 0 _)).trans
        ((congrArg ((PrOp.{w} k).δ 0) h₀).trans (PrOp.δ_zero_edge _))
  have h₂ : kMod k = PrCat.zero k :=
    PrOp.pt_injective (h₁.symm.trans (SendsEmptyTo.app_pt (zeroAlgebra_app_ofEmpty k false _)))
  have h₃ : Subsingleton (kMod k).carrier := h₂ ▸ inferInstance
  exact PrTensor.shiftedSelf_ne k (@Subsingleton.elim (kMod k).carrier h₃ _ _)

/-- **Non-example.**  Over a nontrivial ring the category of modules, whatever action it
carries, is not the value that the attachment of discs gives for the zero algebra. -/
theorem not_sendsAttachmentsTo_zeroAlgebra_kMod (k : Type w) [CommRing k] [Nontrivial k]
    {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S) (A : Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier (kMod k).carrier] :
    ¬ SendsAttachmentsTo (zeroAlgebra k false) c A (kMod k) := by
  intro h
  have h₀ : (zeroAlgebra k false).app _ (Mfld2Op.pt S) = PrOp.pt (PrCat.zero k) :=
    SendsEmptyTo.app_pt (zeroAlgebra_app_ofEmpty k false S)
  have h₁ : kMod k = PrCat.zero k :=
    PrOp.pt_injective ((app_pt_of_sendsAttachmentsTo h).symm.trans h₀)
  have h₂ : Subsingleton (kMod k).carrier := h₁ ▸ inferInstance
  exact PrTensor.shiftedSelf_ne k (@Subsingleton.elim (kMod k).carrier h₂ _ _)

/-- **The strictness next to a surface is a normalisation.**  Whenever the four standard
morphisms go to morphisms isomorphic to `(m, a, b) ↦ (m, a ⊗ b)`, the two projections and the
tensor product, by any isomorphisms, a map naturally equivalent over pointed sets multiplies next
to the surface on the nose. -/
theorem exists_sendsMulBesideTo_of_iso {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    (S : Surface.{w + 1} false) {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    (hA : IsCocontinuousMultilinear k (PrOp.Fam.uncurry₂ (curriedTensor A.carrier)))
    {f : PrOp.Fam.triple M A A ⟶ PrOp.Fam.pair M A}
    {g : PrOp.Fam.pair M A ⟶ PrOp.Fam.single A}
    {f' : PrOp.Fam.triple M A A ⟶ PrOp.Fam.pair A A}
    {g' : PrOp.Fam.pair A A ⟶ PrOp.Fam.single A}
    (hf : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachMulHom S)) = PrOp.edge f)
    (hg : 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) =
      PrOp.edge g)
    (hf' : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.forgetFirstHom S)) = PrOp.edge f')
    (hg' : 𝔽.app _ (OperadicNerve.edge Disk2Op.mulMap.toHom) = PrOp.edge g')
    (e₁ : Nonempty (PrOp.Fam.actionTensorHom A M hA ≅ f))
    (e₂ : Nonempty (PrOp.Fam.Hom.proj (PrOp.Fam.pair M A) 1 ≅ g))
    (e₃ : Nonempty (PrOp.Fam.Hom.tripleSndThd M A A ≅ f'))
    (e₄ : Nonempty (PrOp.Fam.tensorHom A hA ≅ g')) :
    ∃ 𝔽', AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧
      PrOp.IsTensorBeside A M (𝔽'.app _ (Mfld2Op.mulBesideTriangles S 0))
        (𝔽'.app _ (Mfld2Op.mulBesideTriangles S 1)) :=
  exists_sendsMulBesideTo 𝔽 S A M hA hf e₁.some.hom hg e₂.some.hom hf' e₃.some.hom hg'
    e₄.some.hom

/-- Away from the plane the attaching embedding is not the multiplication of two discs. -/
theorem edge_attach_ne_mul_of_ne_plane {S : Surface.{w + 1} false}
    (hS : S ≠ Surface.plane false) (c : Surface.plane.{w + 1} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    OperadicNerve.edge (Mfld2Op.attachHom c hc) ≠ OperadicNerve.edge Disk2Op.mulMap.toHom :=
  fun e => hS (congrFun (eq_of_heq (Sigma.mk.inj (OperadicNerve.vertex_injective
    (Bridge.CellMap.edge_eq_iff (e := Mfld2Op.edgeOf (Mfld2Op.attachHom c hc))
      (e' := Mfld2Op.edgeOf Disk2Op.mulMap.toHom) e).2)).2) 0)

open PrOp.Fam Bridge in
/-- **The strictness of the action is a normalisation.**  When the standard morphisms next to
`S` go to morphisms isomorphic to the functors of an action, coherently with its associator, its
unitor and the forgetting of `S`, a map naturally equivalent over pointed sets sends the
attachments to the action on the nose, and so gives the module category of the interval as soon
as it is a factorization homology with these coefficients. -/
theorem exists_isIntervalModuleOf_of_iso {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    (hc : Surface.IsProperAtEnd c) (hS : S ≠ Surface.plane false) {A M : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {fT fL : triple M A A ⟶ pair M A} {fA : pair M A ⟶ single M} {fU : single M ⟶ pair M A}
    {fP : pair M A ⟶ single A} {fF : triple M A A ⟶ pair A A} {fm : pair A A ⟶ single A}
    (eT : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachMulHom S)) = PrOp.edge fT)
    (eL : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachLeftHom c hc)) = PrOp.edge fL)
    (eA : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachHom c hc)) = PrOp.edge fA)
    (eU : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.besideDiskHom S)) = PrOp.edge fU)
    (eP : 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1)) =
      PrOp.edge fP)
    (eF : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.forgetFirstHom S)) = PrOp.edge fF)
    (em : 𝔽.app _ (OperadicNerve.edge Disk2Op.mulMap.toHom) = PrOp.edge fm)
    (φT : actionTensorHom A M hA ⟶ fT) (φL : actionLeftHom A M hM ⟶ fL)
    (ψ : PrOp.Fam.actionHom A M hM ⟶ fA) (φU : actionUnitHom A M ⟶ fU)
    (π : Hom.proj (pair M A) 1 ⟶ fP) (φF : Hom.tripleSndThd M A A ⟶ fF)
    (μ : PrOp.Fam.tensorHom A hA ⟶ fm)
    (hassoc : PrOp.IsComparisonCell
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachLeftHom c hc) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachAssocPath c hc))) fT fA fL fA
      (Groupoid.inv (hcomp φT ψ) ≫ actionAssocCell A M hA hM ≫ hcomp φL ψ))
    (hunit : PrOp.IsCompositeCell
      (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.besideDiskHom S) (Mfld2Op.attachHom c hc)
        (Path.refl _)))
      (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachUnitPath c hc))) fU fA
      (Groupoid.inv (actionUnitCell A M hM) ≫ hcomp φU ψ))
    (hbeside : ∀ {h : triple M A A ⟶ single A} (a : h ⟶ fT ≫ fP) (a' : h ⟶ fF ≫ fm),
      𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom S)
        (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) (Path.refl _)) =
          PrOp.triangle fT fP a →
      𝔽.app _ (OperadicNerve.triangle (Mfld2Op.forgetFirstHom S) Disk2Op.mulMap.toHom
        (Path.refl _)) = PrOp.triangle fF fm a' →
      a ≫ Groupoid.inv (hcomp φT π) ≫ eqToHom (PrOp.Fam.actionTensorHom_comp_proj hA) =
        a' ≫ Groupoid.inv (hcomp φF μ)) :
    ∃ 𝔽', AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽' ∧ SendsAttachmentsTo 𝔽' c A M ∧
      ∀ (_ : BraidedCategory A.carrier) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier),
        IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽') A θ →
        IsSymMonFunctor (Mfld2Op.{w + 1} false).2 (PrOp.proj k) 𝔽' →
        IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽' →
        Small.{w} S → IsIntervalModuleOf 𝔽' c A θ M := by
  obtain ⟨𝔽', h, h'⟩ := exists_sendsAttachmentsTo 𝔽 hc A M hA hM
    (edge_attach_ne_mul_of_ne_plane hS c hc) eT eL eA eU eP eF em φT φL ψ φU π φF μ hassoc hunit
    hbeside
  exact ⟨𝔽', h, h', fun _ _ h₁ h₂ h₃ hS' => ⟨⟨h₁, h₂, h₃⟩, h', hS'⟩⟩

/-- **The action is unique up to equivalence.**  Naturally equivalent maps that send the
attachments along one collar to actions give equivalences `Φ` of the module categories and `Ψ`
of the algebras with `Φ (m ⊙ a) ≅ Φ m ⊙ Ψ a`, naturally in `m` and `a`. -/
theorem exists_equivalence_of_areNaturallyEquivalentOver
    {𝔽 𝔽' : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M A' M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    [MonoidalCategory A'.carrier] [MonoidalRightAction A'.carrier M'.carrier]
    (h : SendsAttachmentsTo 𝔽 c A M) (h' : SendsAttachmentsTo 𝔽' c A' M')
    (e : AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽') :
    ∃ (Φ : M.carrier ≌ M'.carrier) (Ψ : A.carrier ≌ A'.carrier),
      Nonempty (Functor.uncurry.obj
          (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙ Φ.functor ≅
        Φ.functor.prod Ψ.functor ⋙
          Functor.uncurry.obj (MonoidalRightAction.curriedAction A'.carrier M'.carrier).flip) :=
  h.exists_equivalence h' e

/-- The action of a marked interval is unique up to equivalence: another representative `𝔽'` of
the same factorization homology gives an action equivalent to it as a functor of two variables. -/
theorem exists_equivalence_of_isIntervalModuleOf
    {𝔽 𝔽' : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M A' M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] [MonoidalCategory A'.carrier]
    [BraidedCategory A'.carrier] {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier}
    [MonoidalRightAction A'.carrier M'.carrier] (h : IsIntervalModuleOf 𝔽 c A θ M)
    (h' : IsIntervalModuleOf 𝔽' c A' θ' M')
    (e : AreNaturallyEquivalentOver (PrOp.proj.{w} k) 𝔽 𝔽') :
    ∃ (Φ : M.carrier ≌ M'.carrier) (Ψ : A.carrier ≌ A'.carrier),
      Nonempty (Functor.uncurry.obj
          (MonoidalRightAction.curriedAction A.carrier M.carrier).flip ⋙ Φ.functor ≅
        Φ.functor.prod Ψ.functor ⋙
          Functor.uncurry.obj (MonoidalRightAction.curriedAction A'.carrier M'.carrier).flip) :=
  h.2.1.exists_equivalence h'.2.1 e

/-- **A concrete collar.**  The identity of the plane is a collar of its end `x = +∞`: along
it the zero algebra sends the attachment of discs to the action of the zero category on itself,
and over a nontrivial ring this is no module category of the marked interval. -/
theorem sendsAttachmentsTo_zeroAlgebra_plane (k : Type w) [CommRing k] [Nontrivial k] :
    ∃ (_ : MonoidalCategory (PrCat.zero.{w} k).carrier)
      (_ : MonoidalRightAction (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier),
      SendsAttachmentsTo (zeroAlgebra k false) (𝟙 (Surface.plane.{w + 1} false))
          (PrCat.zero k) (PrCat.zero k) ∧
        ∀ [BraidedCategory (PrCat.zero.{w} k).carrier]
          (θ : 𝟭 (PrCat.zero.{w} k).carrier ≅ 𝟭 (PrCat.zero.{w} k).carrier),
          ¬ IsIntervalModuleOf (zeroAlgebra k false) (𝟙 (Surface.plane.{w + 1} false))
            (PrCat.zero k) θ (PrCat.zero k) :=
  sendsAttachmentsTo_zeroAlgebra_and_not_isIntervalModuleOf k _ Surface.isProperAtEnd_id

/-- **The plane.**  The module category of the marked end of the plane has the algebra itself
as its underlying category: the value on the plane is `A`. -/
theorem cat_eq_algebra_of_isIntervalModuleOf_plane
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {A M : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier]
    (h : IsIntervalModuleOf 𝔽 (𝟙 (Surface.plane.{w + 1} false)) A θ M) : M = A := by
  obtain ⟨-, -, _, hu, -⟩ := h.1.1.2
  have h₀ := congrArg ((PrOp.{w} k).δ 0) hu
  rw [← SSet.δ_naturality_apply, PrOp.δ_zero_edge] at h₀
  have h₁ : ((Disk2Op.{w + 1} false false : SSet.{w + 2}).δ 0
      (Disk2Op.embeddingEdge Disk2Op.unitMap)).1 =
        Mfld2Op.pt (Surface.plane.{w + 1} false) := by
    refine (OperadicNerve.δ_zero_edge Disk2Op.unitMap.toHom).trans ?_
    exact (OperadicNerve.pt_eq_vertex _).symm
  have h₂ : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w + 1} false)) = PrOp.pt A :=
    (congrArg (𝔽.app _) h₁).symm.trans h₀
  exact PrOp.pt_injective ((app_pt_of_isIntervalModuleOf h).symm.trans h₂)

/-- **Not a collar.**  Through the embedding `(x, y) ↦ (-exp (-x), y)` of the plane onto the
half-plane `x < 0`, beyond which the plane continues, no map gives a module category, nor sends
attachments of discs to an action. -/
theorem not_isIntervalModuleOf_negExp (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
    (A : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (M : Pr.{w, w, w+1} k)
    [MonoidalRightAction A.carrier M.carrier] :
    ¬ IsIntervalModuleOf 𝔽 (Surface.planeProd.{w + 1} IncreasingMap.negExp IncreasingMap.id)
        A θ M ∧
      ¬ SendsAttachmentsTo 𝔽 (Surface.planeProd.{w + 1} IncreasingMap.negExp IncreasingMap.id)
        A M :=
  ⟨fun h => Surface.not_isProperAtEnd_planeProd_negExp h.2.1.1,
    fun h => Surface.not_isProperAtEnd_planeProd_negExp h.1⟩

/-- **A collar that does not cover its surface.**  The embedding of the plane onto the
half-plane `2 < x` is a collar of the end `x = +∞` of the plane and is not onto: along it the
zero algebra sends attachments to the zero action. -/
theorem sendsAttachmentsTo_zeroAlgebra_beyond (k : Type w) [CommRing k] [Nontrivial k] :
    ¬ Function.Surjective (Surface.Hom.toContinuousMap
        (Surface.planeProd.{w + 1} IncreasingMap.beyond IncreasingMap.id)) ∧
      ∃ (_ : MonoidalCategory (PrCat.zero.{w} k).carrier)
        (_ : MonoidalRightAction (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier),
        SendsAttachmentsTo (zeroAlgebra k false)
          (Surface.planeProd.{w + 1} IncreasingMap.beyond IncreasingMap.id)
          (PrCat.zero k) (PrCat.zero k) :=
  ⟨Surface.not_surjective_planeProd_beyond,
    (sendsAttachmentsTo_zeroAlgebra_and_not_isIntervalModuleOf k _
      Surface.isProperAtEnd_planeProd_beyond).imp fun _ h => h.imp fun _ h' => h'.1⟩

/-- **A punctured surface.**  The punctured plane has a collar of an interval at its puncture:
along it the zero algebra sends attachments to the zero action, and over a nontrivial ring this
is no module category of the marked interval. -/
theorem sendsAttachmentsTo_zeroAlgebra_punctured (k : Type w) [CommRing k] [Nontrivial k] :
    ∃ (S : Surface.{w + 1} false) (j : S ⟶ Surface.plane.{w + 1} false)
      (c : Surface.plane.{w + 1} false ⟶ S),
      Set.range (Surface.Hom.toContinuousMap j) = {ModelDisk.ofPlane 0}ᶜ ∧
      ∃ (_ : MonoidalCategory (PrCat.zero.{w} k).carrier)
        (_ : MonoidalRightAction (PrCat.zero.{w} k).carrier (PrCat.zero.{w} k).carrier),
        SendsAttachmentsTo (zeroAlgebra k false) c (PrCat.zero k) (PrCat.zero k) ∧
          ∀ [BraidedCategory (PrCat.zero.{w} k).carrier]
            (θ : 𝟭 (PrCat.zero.{w} k).carrier ≅ 𝟭 (PrCat.zero.{w} k).carrier),
            ¬ IsIntervalModuleOf (zeroAlgebra k false) c (PrCat.zero k) θ (PrCat.zero k) := by
  let P := Surface.plane.{w + 1} false
  let U : TopologicalSpace.Opens P := ⟨{ModelDisk.ofPlane 0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hr : Set.range ((Surface.forget false).map (P.ofRestrict U)) =
      {(Surface.forget false).map (𝟙 P) (ModelDisk.ofPlane 0)}ᶜ := Subtype.range_coe
  obtain ⟨c, hc⟩ := Surface.exists_comp_eq_of_range_subset (P.ofRestrict U)
    (Surface.punctureMap ≫ 𝟙 P)
    (Surface.range_comp_subset hr Surface.punctureMap Surface.punctureMap_ne_zero)
  exact ⟨P.restrict U, P.ofRestrict U, c, Subtype.range_coe,
    sendsAttachmentsTo_zeroAlgebra_and_not_isIntervalModuleOf k c
      (Surface.isProperAtEnd_of_comp_eq hr hc)⟩

/-- **Locally finitely presentable categories.**  When the map factors through the locally
finitely presentable categories, so do the algebra and the module category, and the action
sends compact objects to compact objects. -/
theorem isLocallyFinitelyPresentable_of_isIntervalModuleOf
    {𝔾 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalRightAction A.carrier M.carrier]
    (h : IsIntervalModuleOf (𝔾 ≫ (LFPOp.{w} k).ι) c A θ M) :
    IsLocallyFinitelyPresentable.{w} A.carrier ∧ IsLocallyFinitelyPresentable.{w} M.carrier ∧
      ∀ (m : M.carrier) (a : A.carrier), IsFinitelyPresentable.{w} m →
        IsFinitelyPresentable.{w} a →
          IsFinitelyPresentable.{w} (MonoidalRightActionStruct.actionObj m a) := by
  obtain ⟨hc, act, e⟩ := app_edge_attach_of_sendsAttachmentsTo h.2.1
  have he : PrOp.edge (PrOp.Fam.actionHom A M act) ∈ (LFPOp.{w} k).obj (op ⦋1⦌) :=
    e ▸ (𝔾.app _ _).2
  obtain ⟨hX, -, hf⟩ := (PrOp.edge_mem_LFPOp_iff _).1 he
  exact ⟨hX 1, hX 0, fun m a hm ha =>
    hf ((PrOp.Fam.pairFunctor M A).obj (m, a)) (Fin.forall_fin_two.2 ⟨hm, ha⟩) 0⟩

/-- The module category of a marked interval of a surface is the category of the distinguished
object of the surface. -/
theorem cat_eq_of_isIntervalModuleOf {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M M' : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
    {O : M'.carrier} [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : IsIntervalModuleOf 𝔽 c A θ M) (h' : IsDistinguishedObject 𝔽 S M' O) :
    M' = M :=
  PrOp.pt_injective ((app_pt_of_isDistinguishedObject h').symm.trans
    (app_pt_of_isIntervalModuleOf h))

/-- The internal endomorphism algebra of every object of the module category of a marked
interval is defined: the action `a ↦ O ⊙ᵣ a` of the algebra `A` on an object `O` of the module
category `M` is a left adjoint, and the internal endomorphism algebra of `O` is the value at `O`
of its right adjoint. -/
theorem isLeftAdjoint_actionLeft_of_isIntervalModuleOf
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier] [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : IsIntervalModuleOf 𝔽 c A θ M) (O : M.carrier) :
    (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint :=
  h.isLeftAdjoint_actionLeft O

/-- For a map that has a distinguished object on `S`, hence is a factorization homology, and
whose coefficients are the disc algebra of `(A, θ)`, only the attachment of discs and the
smallness of `S` are left to make `M` the module category of the marked interval. -/
theorem isIntervalModuleOf_iff_of_isDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M M' : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] {O : M'.carrier}
    (h : IsDistinguishedObject 𝔽 S M' O)
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ) :
    IsIntervalModuleOf 𝔽 c A θ M ↔ SendsAttachmentsTo 𝔽 c A M ∧ Small.{w} S :=
  ⟨fun h' => h'.2, fun h' => ⟨⟨hA, h.1.2.1, h.1.2.2⟩, h'⟩⟩

/-- **The module category is `∫_S A`.**  The functor that the map gives between the underlying
∞-categories is the factorization homology with coefficients in its restriction to the discs,
and at the surface `S` itself, whatever `S` is, the module category is the colimit over the
discs in `S`, with the cocone that the map gives. -/
theorem isLeftKanExtendedAt_of_isIntervalModuleOf
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] (h : IsIntervalModuleOf 𝔽 c A θ M) :
    IsLeftKanExtendedAt (PrOp.proj k) (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false) 𝔽
        (Mfld2Op.vertex S) ∧
      ∃ h' : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2,
        IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
            ((Disk2Op false false).ι ≫ 𝔽) (underlyingMap 𝔽 h') ∧
          ((underlyingMap 𝔽 h').app _ (Mfld2Op.vertex S)).1 = PrOp.pt M :=
  ⟨h.1.2.2 S h.2.2, h.1.2.1.1, ⟨h.1.1.1, preimage_ι_comp_underlyingMap 𝔽 h.1.2.1.1,
    (isLeftKanExtendedFromDisk2_iff false 𝔽 h.1.2.1.1).1 h.1.2.2⟩,
    app_pt_of_isIntervalModuleOf h⟩

/-- **A surface outside the setting.**  A surface whose set of points is not small, with as many
planes as there are types in the universe of the small sets, has a collar, the inclusion of one
of the planes, but no module category: no left Kan extension makes its value a colimit over the
discs in it. -/
theorem exists_collar_forall_not_isIntervalModuleOf (k : Type w) [CommRing k] :
    ∃ (S : Surface.{w + 1} false) (c : Surface.plane.{w + 1} false ⟶ S),
      Surface.IsProperAtEnd c ∧
        ∀ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (A : Pr.{w, w, w+1} k)
          [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
          (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (M : Pr.{w, w, w+1} k)
          [MonoidalRightAction A.carrier M.carrier], ¬ IsIntervalModuleOf 𝔽 c A θ M :=
  let ⟨S, c, hc, hS⟩ := Surface.exists_isProperAtEnd_not_small.{w}
  ⟨S, c, hc, fun _ _ _ _ _ _ _ h => hS h.2.2⟩

/-- **Two intervals.**  The category does not depend on the interval: two collars of one surface
give module categories with the same underlying category and the same algebra, so only the
action can depend on the interval. -/
theorem cat_eq_of_two_intervals {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    {S : Surface.{w + 1} false} {c c' : Surface.plane.{w + 1} false ⟶ S}
    {A M A' M' : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalRightAction A.carrier M.carrier]
    [MonoidalCategory A'.carrier] [BraidedCategory A'.carrier]
    {θ' : 𝟭 A'.carrier ≅ 𝟭 A'.carrier} [MonoidalRightAction A'.carrier M'.carrier]
    (h : IsIntervalModuleOf 𝔽 c A θ M) (h' : IsIntervalModuleOf 𝔽 c' A' θ' M') :
    A = A' ∧ M = M' := by
  have h₁ := PrOp.vertex_injective ((app_vertex_withDisk_of_isIntervalModuleOf h).symm.trans
    (app_vertex_withDisk_of_isIntervalModuleOf h'))
  exact ⟨congrFun (eq_of_heq (Sigma.mk.inj h₁).2) 1, congrFun (eq_of_heq (Sigma.mk.inj h₁).2) 0⟩

open MonoidalRightAction in
/-- **The moduli algebra.**  The module category and the distinguished object `O` of the surface
give an algebra in `A`, the internal endomorphisms of `O`, whose object represents
`a ↦ Hom(O ⊙ᵣ a, O)`. -/
theorem exists_moduliAlgebra_of_isIntervalModuleOf
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {S : Surface.{w + 1} false}
    {c : Surface.plane.{w + 1} false ⟶ S} {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] (h : IsIntervalModuleOf 𝔽 c A θ M) {O : M.carrier}
    (_hO : IsDistinguishedObject 𝔽 S M O) :
    ∃ (B : Mon A.carrier) (e : ∀ a : A.carrier, (O ⊙ᵣ a ⟶ O) ≃ (a ⟶ B.X)),
      (∀ {a a' : A.carrier} (f : a ⟶ a') (g : O ⊙ᵣ a' ⟶ O),
          e a ((O ⊴ᵣ f) ≫ g) = f ≫ e a' g) ∧
        e (𝟙_ A.carrier) (ρᵣ O).hom = MonObj.one (X := B.X) := by
  have := h.isLeftAdjoint_actionLeft O
  refine ⟨internalEnd O, fun a => (Adjunction.ofIsLeftAdjoint (actionLeft A.carrier O)).homEquiv a O,
    fun f g => Adjunction.homEquiv_naturality_left
      (Adjunction.ofIsLeftAdjoint (actionLeft A.carrier O)) f g, rfl⟩

open PrOp.Fam in
/-- **The regular module.**  For the plane with the interval at its end `x = +∞` the action is
the tensor product of `A`, up to an isomorphism of functors of two variables: attaching a disc is
isotopic to multiplying two discs.  So the module category of the plane is `A` acting on itself
from the right. -/
theorem nonempty_action_iso_tensor_of_isIntervalModuleOf_plane
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {A : Pr.{w, w, w+1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier A.carrier]
    (h : IsIntervalModuleOf 𝔽 (𝟙 (Surface.plane.{w + 1} false)) A θ A) :
    Nonempty (Functor.uncurry.obj
        (MonoidalRightAction.curriedAction A.carrier A.carrier).flip ≅
      Functor.uncurry.obj (curriedTensor A.carrier)) := by
  obtain ⟨hc, act, hf⟩ := app_edge_attach_of_sendsAttachmentsTo h.2.1
  obtain ⟨tensor, -, -, -, hg⟩ := app_edges_of_sendsMulBesideTo h.2.1.choose_spec.2
  obtain ⟨φ⟩ := nonempty_multi_iso_of_attach_plane 𝔽 hc hf hg (app_pt_of_isIntervalModuleOf h)
  exact ⟨Functor.isoWhiskerLeft (pairFunctor A A) φ⟩

/-- **Example.**  Over the zero ring the object of the zero category, the category of modules, is
the distinguished object of every surface in the locally finitely presentable categories. -/
theorem isLFPDistinguishedObject_zeroRing (k : Type w) [CommRing k] [Subsingleton k]
    (S : Surface.{w + 1} false) :
    IsLFPDistinguishedObject (zeroAlgebraLFP k false) S (PrCat.zero k) (Functor.empty _) :=
  ⟨(isFactorizationHomology_zeroAlgebraLFP k).2,
    (zeroAlgebraLFP_ι k false).symm ▸ zeroAlgebra_app_ofEmpty k false S⟩

/-- **Non-example.**  Over a nontrivial ring, the zero algebra, which takes its values in the
locally finitely presentable categories, sends the embedding of the empty surface in an oriented
surface `S` to the object of the zero category, but this object is not a distinguished object
of `S` in the locally finitely presentable categories: the zero algebra is not symmetric
monoidal there, because the zero category is not their unit. -/
theorem sendsEmptyTo_zeroAlgebraLFP_and_not_isLFPDistinguishedObject (k : Type w) [CommRing k]
    [Nontrivial k] (S : Surface.{w + 1} false) :
    SendsEmptyTo (zeroAlgebraLFP k false ≫ (LFPOp.{w} k).ι) S (PrCat.zero k) (Functor.empty _) ∧
      ¬ IsLFPDistinguishedObject (zeroAlgebraLFP k false) S (PrCat.zero k) (Functor.empty _) :=
  ⟨(zeroAlgebraLFP_ι k false).symm ▸ zeroAlgebra_app_ofEmpty k false S,
    fun h => not_isSymMonFunctor_zeroAlgebraLFP k false h.1.2.1⟩

/-- The category of a distinguished object in the locally finitely presentable categories is
locally finitely presentable, and it is the value of the map on the surface. -/
theorem isLocallyFinitelyPresentable_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M : Pr.{w, w, w+1} k} {O : M.carrier} (h : IsLFPDistinguishedObject 𝔽 S M O) :
    IsLocallyFinitelyPresentable.{w} M.carrier ∧ (𝔽.app _ (Mfld2Op.pt S)).1 = PrOp.pt M :=
  ⟨h.2.isLocallyFinitelyPresentable, h.2.app_pt⟩

/-- A map with a distinguished object in the locally finitely presentable categories is a
factorization homology of oriented surfaces with values in these categories: the functor that
it gives between the underlying ∞-categories is the factorization homology with coefficients
in its restriction to the disks, and the category of the distinguished object of `S` is the
factorization homology of `S`. -/
theorem isSurfaceFactorizationHomology_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M : Pr.{w, w, w+1} k} {O : M.carrier} (h : IsLFPDistinguishedObject 𝔽 S M O) :
    ∃ h' : 𝔽 ≫ (LFPOp.{w} k).ι ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2,
      IsSurfaceFactorizationHomology.{w + 1, w} false false ((LFPOp.{w} k).ι ≫ PrOp.proj k)
          ((Disk2Op false false).ι ≫ 𝔽) (underlyingMap 𝔽 h') ∧
        ((underlyingMap 𝔽 h').app _ (Mfld2Op.vertex S)).1.1 = PrOp.pt M :=
  ⟨h.1.2.1.1, ⟨h.1.1, preimage_ι_comp_underlyingMap 𝔽 h.1.2.1.1,
    (isLeftKanExtendedFromDisk2_iff false 𝔽 h.1.2.1.1).1 h.1.2.2⟩,
    h.2.app_pt⟩

/-- The distinguished object of a surface in the locally finitely presentable categories is
unique. -/
theorem eq_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M : Pr.{w, w, w+1} k} {O O' : M.carrier} (h : IsLFPDistinguishedObject 𝔽 S M O)
    (h' : IsLFPDistinguishedObject 𝔽 S M O') : O = O' :=
  congrArg PrOp.Fam.Hom.toObj (PrOp.edge_injective (h.2.symm.trans h'.2))

/-- The category of the distinguished object of a surface in the locally finitely presentable
categories is unique. -/
theorem cat_eq_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M M' : Pr.{w, w, w+1} k} {O : M.carrier} {O' : M'.carrier}
    (h : IsLFPDistinguishedObject 𝔽 S M O) (h' : IsLFPDistinguishedObject 𝔽 S M' O') : M = M' :=
  PrOp.pt_injective (h.2.app_pt.symm.trans h'.2.app_pt)

/-- **The two distinguished objects agree.**  Let `𝔽` be a factorization homology computed in
the locally finitely presentable categories, with distinguished object `O` on `S`.  If `𝔽`,
followed by the inclusion, is also a factorization homology in all locally presentable
categories, with distinguished object `O'` on `S`, then the two categories are the same and
`O = O'`. -/
theorem eq_of_isLFPDistinguishedObject_of_isDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M M' : Pr.{w, w, w+1} k} {O : M.carrier} {O' : M'.carrier}
    (h : IsLFPDistinguishedObject 𝔽 S M O)
    (h' : IsDistinguishedObject (𝔽 ≫ (LFPOp.{w} k).ι) S M' O') :
    ∃ e : M = M', e ▸ O = O' := by
  obtain rfl : M = M' := PrOp.pt_injective (h.2.app_pt.symm.trans h'.2.app_pt)
  exact ⟨rfl, congrArg PrOp.Fam.Hom.toObj (PrOp.edge_injective (h.2.symm.trans h'.2))⟩

/-- The functor that the map gives on an embedding `g` of an oriented surface `S` in a surface
`T` carries the distinguished object of `S` to the distinguished object of `T`, up to
isomorphism. -/
theorem nonempty_iso_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})}
    {S T : Surface.{w + 1} false} {M N : Pr.{w, w, w+1} k} {O : M.carrier} {P : N.carrier}
    (g : OperadicNerve.Fam.singleObj _ _ S ⟶ OperadicNerve.Fam.singleObj _ _ T)
    (G : PrOp.Fam.single M ⟶ PrOp.Fam.single N)
    (hg : (𝔽.app _ ((Mfld2Op.ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ g))).1 =
      PrOp.edge G)
    (hO : IsLFPDistinguishedObject 𝔽 S M O) (hP : IsLFPDistinguishedObject 𝔽 T N P) :
    Nonempty ((PrOp.Fam.Hom.toFunctor G).obj O ≅ P) :=
  nonempty_iso_of_sendsEmptyTo g G hg hO.2 hP.2

/-- **The form of the source.**  Let `O` be the distinguished object of `S` in the locally
finitely presentable categories.  Then there are a category `V` with an object `u` whose edge
from the empty family is a coCartesian edge of `LFPOp k`, so that `V` is a unit of the locally
finitely presentable categories, as the category of `k`-modules is, and `u` is its unit object,
as `k` is; an empty surface `E`; and a cocontinuous linear functor `G` from `V` to `M`, the
pointing map: the image under `𝔽` of the embedding of `E` in `S`, such that `G` sends the unit
object `u` to an object isomorphic to `O`. -/
theorem exists_unit_functor_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})} {S : Surface.{w + 1} false}
    {M : Pr.{w, w, w+1} k} {O : M.carrier} (h : IsLFPDistinguishedObject 𝔽 S M O) :
    ∃ (V : Pr.{w, w, w+1} k) (u : V.carrier) (E : Surface.{w + 1} false) (_ : IsEmpty E)
      (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : V.carrier ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      (∃ hu : PrOp.edge (PrOp.Fam.Hom.ofObj u) ∈ (LFPOp.{w} k).obj (op ⦋1⦌),
        IsCoCartesianEdge ((LFPOp.{w} k).ι ≫ PrOp.proj k)
          (⟨_, hu⟩ : (LFPOp.{w} k : SSet.{w + 2}) _⦋1⦌)) ∧
        (𝔽.app _ ((Mfld2Op.ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ g))).1 =
          PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
        Nonempty (G.obj u ≅ O) :=
  exists_functor_obj_iso_of_sendsEmptyTo_LFPOp h.1.2.1 h.2

/-- **The form of the source, with `kMod`.**  Let the value on an empty surface `E` of a
factorization homology `𝔽` computed in the locally finitely presentable categories be the
category of `k`-modules with distinguished object `k`.  Then the distinguished object `O` of
an oriented surface `S` is, up to isomorphism, the image of `k` under the pointing map, a
cocontinuous linear functor `G` from the `k`-modules to `M`: the image under `𝔽` of the
embedding of `E` in `S`. -/
theorem exists_functor_moduleCat_of_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})}
    {E S : Surface.{w + 1} false} (hE : IsEmpty E) {M : Pr.{w, w, w+1} k} {O : M.carrier}
    (h₀ : IsLFPDistinguishedObject 𝔽 E (kMod k) (ModuleCat.of k k))
    (h : IsLFPDistinguishedObject 𝔽 S M O) :
    ∃ (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : ModuleCat.{w} k ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      (𝔽.app _ ((Mfld2Op.ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ g))).1 =
          PrOp.edge (PrOp.Fam.Hom.ofFunctor (C := kMod k) G hG) ∧
        Nonempty (G.obj (ModuleCat.of k k) ≅ O) :=
  exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty (𝔽 := 𝔽 ≫ (LFPOp.{w} k).ι)
    ((Category.assoc _ _ _).trans h.1.2.1.1) hE h₀.2 h.2

/-- **The distinguished object exists and is unique.**  Let `𝔽` be a factorization homology
computed in the locally finitely presentable categories: an algebra on the disks, symmetric
monoidal, and a left Kan extension from the disks.  Then every oriented surface `T` has exactly
one pair of a category and an object of it that is a distinguished object of `T`. -/
theorem existsUnique_isLFPDistinguishedObject
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ (LFPOp.{w} k : SSet.{w + 2})}
    (h₁ : IsDiskAlgebra false false ((LFPOp.{w} k).ι ≫ PrOp.proj k)
      ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
    (h₂ : IsSymMonFunctor (Mfld2Op.{w + 1} false).2 ((LFPOp.{w} k).ι ≫ PrOp.proj k) 𝔽)
    (h₃ : IsLeftKanExtendedFromDisk2.{w + 1, w} false false ((LFPOp.{w} k).ι ≫ PrOp.proj k) 𝔽)
    (T : Surface.{w + 1} false) :
    ∃! p : (N : Pr.{w, w, w+1} k) × N.carrier, IsLFPDistinguishedObject 𝔽 T p.1 p.2 := by
  obtain ⟨N, P, hP⟩ := exists_sendsEmptyTo (𝔽 := 𝔽 ≫ (LFPOp.{w} k).ι)
    ((Category.assoc _ _ _).trans h₂.1) T
  refine ⟨⟨N, P⟩, ⟨⟨h₁, h₂, h₃⟩, hP⟩, ?_⟩
  rintro ⟨N', P'⟩ h'
  obtain rfl : N' = N := cat_eq_of_isLFPDistinguishedObject h' ⟨⟨h₁, h₂, h₃⟩, hP⟩
  obtain rfl : P' = P := eq_of_isLFPDistinguishedObject h' ⟨⟨h₁, h₂, h₃⟩, hP⟩
  rfl

/-- Conjunction as the tensor product of the category with two zero objects. -/
@[instance_reducible]
noncomputable def twinMonoidal (k : Type w) [CommRing k] :
    MonoidalCategory (PrCat.twin.{w} k).carrier :=
  { tensorObj := fun a b => ⟨a.down && b.down⟩
    whiskerLeft := fun _ _ _ _ => PrCat.twinArrow k _ _
    whiskerRight := fun _ _ => PrCat.twinArrow k _ _
    tensorHom := fun _ _ => PrCat.twinArrow k _ _
    tensorUnit := ⟨true⟩
    associator := fun a b c => eqToIso (congrArg ULift.up (Bool.and_assoc a.down b.down c.down))
    leftUnitor := fun a => eqToIso (congrArg ULift.up (Bool.true_and a.down))
    rightUnitor := fun a => eqToIso (congrArg ULift.up (Bool.and_true a.down)) }

/-- The action of the category with two zero objects on itself by conjunction. -/
@[instance_reducible]
noncomputable def twinAction (k : Type w) [CommRing k] :
    letI := twinMonoidal k
    MonoidalRightAction (PrCat.twin.{w} k).carrier (PrCat.twin.{w} k).carrier :=
  letI := twinMonoidal k
  { actionObj := fun a b => ⟨a.down && b.down⟩
    actionHom := fun _ _ => PrCat.twinArrow k _ _
    actionHomLeft := fun _ _ => PrCat.twinArrow k _ _
    actionHomRight := fun _ _ _ _ => PrCat.twinArrow k _ _
    actionAssocIso := fun a b c =>
      eqToIso (congrArg ULift.up (Bool.and_assoc a.down b.down c.down).symm)
    actionUnitIso := fun a => eqToIso (congrArg ULift.up (Bool.and_true a.down)) }

/-- The index maps of the attachments. -/
theorem index_attachments {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S)
    (hc : Surface.IsProperAtEnd c) :
    OperadicNerve.Fam.Hom.index (Mfld2Op.attachMulHom S) = ![some 0, some 1, some 1] ∧
      OperadicNerve.Fam.Hom.index (Mfld2Op.attachLeftHom c hc) = ![some 0, some 0, some 1] ∧
      OperadicNerve.Fam.Hom.index (Mfld2Op.attachHom c hc) = ![some 0, some 0] ∧
      OperadicNerve.Fam.Hom.index (Mfld2Op.besideDiskHom S) = ![some 0] ∧
      OperadicNerve.Fam.Hom.index (Mfld2Op.attachTwiceHom c hc) = ![some 0, some 0, some 0] ∧
      OperadicNerve.Fam.Hom.index (𝟙 (Mfld2Op.single S)) = ![some 0] ∧
      OperadicNerve.Fam.Hom.index (Mfld2Op.attachEmptyHom c hc) = ![some 0] :=
  ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl,
    funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl,
    funext fun i => by fin_cases i <;> rfl,
    funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩

/-- The index map of the forgetting of the surface beside a disc. -/
theorem index_memberHom_withDisk (S : Surface.{w + 1} false) :
    OperadicNerve.Fam.Hom.index (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk S) 1) =
      ![none, some 0] :=
  funext fun i => by fin_cases i <;> rfl

/-- **The clause next to the surface is not implied by the others.**  A map may send the
attachments along the collar of the plane to an action, with the associator and the unitor of it,
and the forgetting of the plane beside a disc to another functor than the projection: then it
does not send the attachment of discs to the action in the sense of the notion. -/
theorem exists_carriesRightAction_and_not_sendsAttachmentsTo (k : Type w) [CommRing k] :
    ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (A M : Pr.{w, w, w+1} k)
      (_ : MonoidalCategory A.carrier) (_ : MonoidalRightAction A.carrier M.carrier)
      (hc : Surface.IsProperAtEnd (𝟙 (Surface.plane.{w + 1} false))),
      PrOp.CarriesRightAction A M
        (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachMulHom _) (Mfld2Op.attachHom _ hc)
          (Path.refl _)))
        (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.attachLeftHom _ hc) (Mfld2Op.attachHom _ hc)
          (Path.refl _)))
        (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachAssocPath _ hc)))
        (𝔽.app _ (OperadicNerve.triangle (Mfld2Op.besideDiskHom _) (Mfld2Op.attachHom _ hc)
          (Path.refl _)))
        (𝔽.app _ (OperadicNerve.homotopy (Mfld2Op.attachUnitPath _ hc))) ∧
      ¬ SendsAttachmentsTo 𝔽 (𝟙 (Surface.plane.{w + 1} false)) A M := by
  let := twinMonoidal k
  let := twinAction k
  refine ⟨skewProjection k false, PrCat.twin k, PrCat.twin k, twinMonoidal k, twinAction k,
    Surface.isProperAtEnd_id, ?_, ?_⟩
  · refine ⟨PrCat.isCocontinuousMultilinear_twin k _, PrCat.isCocontinuousMultilinear_twin k _,
      ⟨_, 𝟙 _, ?_, _, 𝟙 _, PrOp.Fam.actionAssocCell _ _ _ _, ?_, ?_,
        (Category.comp_id _).trans (Category.id_comp _).symm⟩,
      _, 𝟙 _, Groupoid.inv (PrOp.Fam.actionUnitCell _ _ _), ?_, ?_, Category.comp_id _⟩ <;>
    refine skewProjection_app_triangle k _ _ _ (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun _ => rfl)
      (eq_skewHom_of_values k (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
        fun x j => ?_)
      (eq_skewHom_of_values k (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl) fun x j => ?_)
      (eq_skewHom_of_values k (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl) fun x j => ?_) _
    all_goals (fin_cases j <;> (
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp [twinValue, index_attachments (𝟙 (Surface.plane.{w + 1} false))
        Surface.isProperAtEnd_id, List.ofFn_succ, Fin.forall_fin_succ, Subtype.forall]
      first
        | exact Iff.rfl
        | rfl
        | exact Bool.and_eq_true_iff
        | exact (Bool.and_eq_true_iff.trans (and_congr_right' Bool.and_eq_true_iff))
        | exact ((Bool.and_eq_true_iff.trans (and_congr_left' Bool.and_eq_true_iff)).trans
            and_assoc)
        | exact congrArg ULift.up (Bool.and_true _)))
  · rintro ⟨_, -, _, hbeside, -⟩
    have he := ((congrArg ((skewProjection k false).app _)
      (OperadicNerve.δ_zero_triangle (Mfld2Op.attachMulHom (Surface.plane.{w + 1} false))
        (OperadicNerve.Fam.memberHom (Mfld2Op.withDisk (Surface.plane.{w + 1} false)) 1)
        (Path.refl _)).symm).trans (SSet.δ_naturality_apply _ 0 _)).trans
      ((congrArg ((PrOp.{w} k).δ 0) hbeside).trans (PrOp.δ_zero_triangle _ _ _))
    rw [skewProjection_app_edge] at he
    have hD : (![PrCat.twin.{w} k, PrCat.twin k]) = fun _ => PrCat.twin k :=
      funext fun i => by fin_cases i <;> rfl
    have key : ∀ (D : Fin 2 → Pr.{w, w, w + 1} k) (hD : D = fun _ => PrCat.twin k)
        (g : PrOp.Fam.of D ⟶ PrOp.Fam.single (PrCat.twin k)) (α : Fin 2 → Option (Fin 1)),
        PrOp.edge (PrOp.skewHom k α) = PrOp.edge g →
        ∀ x : (PrOp.Fam.of D).total, ((PrOp.Fam.Hom.functor g).obj x 0).down =
          decide ((List.ofFn α = [none, some 0]) ∨ ∀ i : {i : Fin 2 // α i = some 0},
            twinValue k (congrFun hD i.1) (x i.1) = true) := by
      rintro D rfl g α h x
      rw [← PrOp.edge_injective h]
      rfl
    have h₂ := key _ hD _ _ he (Fin.cases (⟨true⟩ : ULift.{w + 1} Bool)
      (Fin.cases (⟨false⟩ : ULift.{w + 1} Bool) fun i => i.elim0))
    rw [decide_eq_true (Or.inl (by rw [index_memberHom_withDisk]; rfl))] at h₂
    exact Bool.false_ne_true h₂

end FactorizationHomology.MarkedSurfaceSanity

namespace PrTensor.RightActionSanity

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite PrOp PrOp.Fam

noncomputable section

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier]

/-- The cells of a cocontinuous linear right action carry it. -/
theorem carriesRightAction_standard
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)) :
    CarriesRightAction A M (triangle (actionTensorHom A M hA) (actionHom A M hM) (𝟙 _))
      (triangle (actionLeftHom A M hM) (actionHom A M hM) (𝟙 _))
      (homotopy (actionAssocCell A M hA hM))
      (triangle (actionUnitHom A M) (actionHom A M hM) (𝟙 _))
      (homotopy (Groupoid.inv (actionUnitCell A M hM))) :=
  ⟨hA, hM, ⟨_, 𝟙 _, rfl, _, 𝟙 _, actionAssocCell A M hA hM, rfl, rfl,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩,
    ⟨_, 𝟙 _, _, rfl, rfl, Category.comp_id _⟩⟩

/-- **The compactly generated setting.**  The standard cells of an action lie among the simplices
of the locally finitely presentable categories exactly when both categories are such and the
tensor product, the action and the insertion of the unit preserve compact objects: the setting
`Pr^c` of the source, given back by asking the five simplices to lie in `LFPOp k`. -/
theorem standard_mem_LFPOp_iff
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)) :
    (triangle (actionTensorHom A M hA) (actionHom A M hM) (𝟙 _) ∈ (LFPOp.{w} k).obj (op ⦋2⦌) ∧
      triangle (actionLeftHom A M hM) (actionHom A M hM) (𝟙 _) ∈ (LFPOp.{w} k).obj (op ⦋2⦌) ∧
      triangle (actionUnitHom A M) (actionHom A M hM) (𝟙 _) ∈ (LFPOp.{w} k).obj (op ⦋2⦌)) ↔
    IsLocallyFinitelyPresentable.{w} A.carrier ∧ IsLocallyFinitelyPresentable.{w} M.carrier ∧
      (∀ (m : M.carrier) (a : A.carrier), IsFinitelyPresentable.{w} m →
        IsFinitelyPresentable.{w} a →
          IsFinitelyPresentable.{w} (MonoidalRightActionStruct.actionObj m a)) ∧
      ∀ m : M.carrier, IsFinitelyPresentable.{w} m →
        IsFinitelyPresentable.{w} (𝟙_ A.carrier) ∧
          ∀ a b : A.carrier, IsFinitelyPresentable.{w} a → IsFinitelyPresentable.{w} b →
            IsFinitelyPresentable.{w} (a ⊗ b) := by
  simp only [mem_LFPOp_two_iff, δ_two_triangle, δ_zero_triangle, edge_mem_LFPOp_iff]
  constructor
  · rintro ⟨⟨⟨-, hP, hT⟩, hX, -, hf⟩, -, ⟨-, -, hU⟩, -⟩
    have act : ∀ (m : M.carrier) (a : A.carrier), IsFinitelyPresentable.{w} m →
        IsFinitelyPresentable.{w} a →
          IsFinitelyPresentable.{w} (MonoidalRightActionStruct.actionObj m a) := fun m a hm ha =>
      hf ((pairFunctor M A).obj (m, a)) (Fin.forall_fin_two.2 ⟨hm, ha⟩) 0
    refine ⟨hX 1, hX 0, act, fun m hm => ⟨hU (fun _ => m) (fun _ => hm) (1 : Fin 2),
      fun a b ha hb => ?_⟩⟩
    exact hT (Fin.cons (α := fun i : Fin 3 => (triple M A A).cat i) m
        (Fin.cons a (Fin.cons b fun i => i.elim0)))
      (Fin.cons hm (Fin.cons ha (Fin.cons hb fun i => i.elim0))) (1 : Fin 2)
  · rintro ⟨hA', hM', act, rest⟩
    have h2 : ∀ i, IsLocallyFinitelyPresentable.{w} ((pair M A).cat i) :=
      Fin.forall_fin_two.2 ⟨hM', hA'⟩
    have h3 : ∀ i, IsLocallyFinitelyPresentable.{w} ((triple M A A).cat i) :=
      Fin.cons hM' (Fin.cons hA' (Fin.cons hA' fun i => i.elim0))
    have h1 : ∀ i, IsLocallyFinitelyPresentable.{w} ((Fam.single M).cat i) := fun _ => hM'
    have hf : Fam.Hom.IsCompact (actionHom A M hM) := fun x hx j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
      exact act _ _ (hx (0 : Fin 2)) (hx (1 : Fin 2))
    refine ⟨⟨⟨h3, h2, fun x hx => Fin.forall_fin_two.2 ⟨hx (0 : Fin 3), ?_⟩⟩, h2, h1, hf⟩,
      ⟨⟨h3, h2, fun x hx => Fin.forall_fin_two.2 ⟨?_, hx (2 : Fin 3)⟩⟩, h2, h1, hf⟩,
      ⟨h1, h2, fun x hx => Fin.forall_fin_two.2 ⟨hx (0 : Fin 1), ?_⟩⟩, h2, h1, hf⟩
    · exact (rest _ (hx (0 : Fin 3))).2 _ _ (hx (1 : Fin 3)) (hx (2 : Fin 3))
    · exact act _ _ (hx (0 : Fin 3)) (hx (1 : Fin 3))
    · exact (rest _ (hx (0 : Fin 1))).1

/-- The modules over a commutative ring act on themselves by the tensor product. -/
theorem exists_carriesRightAction_modules (k : Type w) [CommRing k] :
    ∃ actTensor actLeft assoc actUnit unit, CarriesRightAction
      ({ carrier := ModuleCat.{w} k
         isLocallyPresentable := isLocallyPresentable_moduleCat k } : Pr.{w, w, w+1} k)
      ({ carrier := ModuleCat.{w} k
         isLocallyPresentable := isLocallyPresentable_moduleCat k } : Pr.{w, w, w+1} k)
      actTensor actLeft assoc actUnit unit :=
  ⟨_, _, _, _, _, carriesRightAction_standard
    (isCocontinuousMultilinear_uncurry₂ _
      (additive_linear_preservesColimits_curriedTensor_flip_obj k)
      (additive_linear_preservesColimits_curriedTensor_obj k))
    (isCocontinuousMultilinear_uncurry₂ _
      (additive_linear_preservesColimits_curriedTensor_flip_obj k)
      (additive_linear_preservesColimits_curriedTensor_obj k))⟩

/-- The faces: the unit is inserted, the first of two objects acts first, and the third edges of
the two homotopies are the product followed by the action, and the identity. -/
theorem faces_of_carriesRightAction {actTensor actLeft assoc actUnit unit : (PrOp.{w} k) _⦋2⦌}
    (h : CarriesRightAction A M actTensor actLeft assoc actUnit unit) :
    ∃ hA hM, (PrOp.{w} k).δ 2 actTensor = edge (actionTensorHom A M hA) ∧
      (PrOp.{w} k).δ 0 actTensor = edge (actionHom A M hM) ∧
      (PrOp.{w} k).δ 2 actLeft = edge (actionLeftHom A M hM) ∧
      (PrOp.{w} k).δ 0 actLeft = edge (actionHom A M hM) ∧
      (PrOp.{w} k).δ 2 actUnit = edge (actionUnitHom A M) ∧
      (PrOp.{w} k).δ 0 actUnit = edge (actionHom A M hM) ∧
      (PrOp.{w} k).δ 1 assoc = (PrOp.{w} k).δ 1 actTensor ∧
      (PrOp.{w} k).δ 1 unit = edge (𝟙 (Fam.single M)) := by
  obtain ⟨hA, hM, ⟨e, a, hT, _, _, _, hL, hP, -⟩, ⟨_, _, _, hU, hu, -⟩⟩ := h
  subst hT hL hP hU hu
  exact ⟨hA, hM, δ_two_triangle .., δ_zero_triangle .., δ_two_triangle .., δ_zero_triangle ..,
    δ_two_triangle .., δ_zero_triangle .., (δ_one_triangle ..).trans (δ_one_triangle ..).symm,
    δ_one_triangle ..⟩

/-- The chosen composites may be any morphisms isomorphic to the composites: the homotopies are
the associator and the inverse of the unitor, moved along these isomorphisms. -/
theorem carriesRightAction_of_isos
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    {g g' : Fam.triple M A A ⟶ Fam.single M} {u : Fam.single M ⟶ Fam.single M}
    (a : g ⟶ actionTensorHom A M hA ≫ actionHom A M hM)
    (b : g' ⟶ actionLeftHom A M hM ≫ actionHom A M hM)
    (c : u ⟶ actionUnitHom A M ≫ actionHom A M hM) :
    CarriesRightAction A M (triangle (actionTensorHom A M hA) (actionHom A M hM) a)
      (triangle (actionLeftHom A M hM) (actionHom A M hM) b)
      (homotopy (a ≫ actionAssocCell A M hA hM ≫ Groupoid.inv b))
      (triangle (actionUnitHom A M) (actionHom A M hM) c)
      (homotopy (Groupoid.inv (actionUnitCell A M hM) ≫ Groupoid.inv c)) :=
  ⟨hA, hM, ⟨_, a, rfl, _, b, _, rfl, rfl, by simp⟩, ⟨_, c, _, rfl, rfl, by simp⟩⟩

omit [MonoidalRightAction A.carrier M.carrier] in
/-- Simplices determine the values of the action that they carry. -/
theorem actionObj_eq_of_carriesRightAction (R R' : MonoidalRightAction A.carrier M.carrier)
    {actTensor actLeft assoc actUnit unit : (PrOp.{w} k) _⦋2⦌}
    (h : @CarriesRightAction k _ A M _ R actTensor actLeft assoc actUnit unit)
    (h' : @CarriesRightAction k _ A M _ R' actTensor actLeft assoc actUnit unit)
    (m : M.carrier) (a : A.carrier) :
    FactorizationHomology.MarkedSurfaceSanity.actionValue R m a =
      FactorizationHomology.MarkedSurfaceSanity.actionValue R' m a := by
  obtain ⟨_, act, -, e, -⟩ := @faces_of_carriesRightAction k _ A M _ R _ _ _ _ _ h
  obtain ⟨_, act', -, e', -⟩ := @faces_of_carriesRightAction k _ A M _ R' _ _ _ _ _ h'
  exact congrArg (fun F => F.obj ((pairFunctor M A).obj (m, a)))
    (congrArg Hom.multi (edge_injective (e.symm.trans e')))

/-- Non-example: constant simplices at `M` carry no action, since the edge of an action starts
at the family of two categories. -/
theorem not_carriesRightAction_constant :
    ¬ CarriesRightAction A M (homotopy (𝟙 (𝟙 (Fam.single M)))) (homotopy (𝟙 (𝟙 (Fam.single M))))
      (homotopy (𝟙 (𝟙 (Fam.single M)))) (homotopy (𝟙 (𝟙 (Fam.single M))))
      (homotopy (𝟙 (𝟙 (Fam.single M)))) := by
  intro h
  obtain ⟨hA, hM, -, h₀, -⟩ := faces_of_carriesRightAction h
  have h₁ := congrArg ((PrOp.{w} k).δ 1) ((δ_zero_triangle _ _ _).symm.trans h₀)
  rw [δ_one_edge, δ_one_edge] at h₁
  exact absurd (congrArg Sigma.fst (vertex_injective h₁)) (show ¬ (1 : ℕ) = 2 by decide)

/-- In the standard simplices the homotopy of associativity is the associator of the action and
no other isomorphism. -/
theorem carriesRightAction_assoc_iff
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (c : actionTensorHom A M hA ≫ actionHom A M hM ⟶ actionLeftHom A M hM ≫ actionHom A M hM) :
    CarriesRightAction A M (triangle (actionTensorHom A M hA) (actionHom A M hM) (𝟙 _))
      (triangle (actionLeftHom A M hM) (actionHom A M hM) (𝟙 _))
      (homotopy c)
      (triangle (actionUnitHom A M) (actionHom A M hM) (𝟙 _))
      (homotopy (Groupoid.inv (actionUnitCell A M hM))) ↔
      c = actionAssocCell A M hA hM := by
  refine ⟨?_, fun h => h ▸ carriesRightAction_standard hA hM⟩
  rintro ⟨_, _, ⟨h, a, hT, hL⟩, -⟩
  obtain rfl : actionTensorHom A M hA ≫ actionHom A M hM = h := edge_injective
    ((δ_one_triangle ..).symm.trans ((congrArg _ hT).trans (δ_one_triangle ..)))
  obtain rfl : 𝟙 _ = a := triangle_injective _ _ hT
  exact (Category.comp_id c).symm.trans
    ((IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hL).trans (Category.id_comp _))

/-- In the standard simplices the homotopy of the unit is the inverse of the unitor of the
action and no other isomorphism. -/
theorem carriesRightAction_unit_iff
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (hM : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip))
    (c : 𝟙 (Fam.single M) ⟶ actionUnitHom A M ≫ actionHom A M hM) :
    CarriesRightAction A M (triangle (actionTensorHom A M hA) (actionHom A M hM) (𝟙 _))
      (triangle (actionLeftHom A M hM) (actionHom A M hM) (𝟙 _))
      (homotopy (actionAssocCell A M hA hM))
      (triangle (actionUnitHom A M) (actionHom A M hM) (𝟙 _))
      (homotopy c) ↔
      c = Groupoid.inv (actionUnitCell A M hM) := by
  refine ⟨?_, fun h => h ▸ carriesRightAction_standard hA hM⟩
  rintro ⟨_, _, -, hU⟩
  exact (Category.comp_id c).symm.trans (IsCompositeCell.unique ⟨_, 𝟙 _, c, rfl, rfl, rfl⟩ hU)

end

end PrTensor.RightActionSanity

namespace PrTensor.TensorBesideSanity

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite PrOp PrOp.Fam

noncomputable section

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]

/-- Forgetting a member commutes with the tensor product: both composites are
`(m, a, b) ↦ a ⊗ b`. -/
theorem actionTensorHom_comp_proj
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    actionTensorHom A M hA ≫ Hom.proj (pair M A) 1 =
      Hom.tripleSndThd M A A ≫ tensorHom A hA :=
  PrOp.Fam.actionTensorHom_comp_proj hA

/-- The standard simplices say that the tensor product beside a member is that of `A`. -/
theorem isTensorBeside_standard
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    IsTensorBeside A M (triangle (actionTensorHom A M hA) (Hom.proj (pair M A) 1) (𝟙 _))
      (triangle (Hom.tripleSndThd M A A) (tensorHom A hA) (𝟙 _)) :=
  ⟨hA, rfl, rfl⟩

/-- Both homotopies are identities: no other isomorphism says that the tensor product beside a
member is that of `A`. -/
theorem isTensorBeside_iff
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (a : actionTensorHom A M hA ≫ Hom.proj (pair M A) 1 ⟶
      actionTensorHom A M hA ≫ Hom.proj (pair M A) 1)
    (b : Hom.tripleSndThd M A A ≫ tensorHom A hA ⟶ Hom.tripleSndThd M A A ≫ tensorHom A hA) :
    IsTensorBeside A M (triangle (actionTensorHom A M hA) (Hom.proj (pair M A) 1) a)
      (triangle (Hom.tripleSndThd M A A) (tensorHom A hA) b) ↔ a = 𝟙 _ ∧ b = 𝟙 _ :=
  ⟨fun ⟨_, ha, hb⟩ => ⟨triangle_injective _ _ ha, triangle_injective _ _ hb⟩,
    fun ⟨ha, hb⟩ => ⟨hA, by rw [ha], by rw [hb]⟩⟩

/-- Forgetting the member commutes strictly with multiplying next to it: the third edges of the two
simplices are one edge, that of `(m, a, b) ↦ a ⊗ b`. -/
theorem δ_one_eq_of_isTensorBeside {mulForget forgetMul : (PrOp.{w} k) _⦋2⦌}
    (h : IsTensorBeside A M mulForget forgetMul) :
    (PrOp.{w} k).δ 1 mulForget = (PrOp.{w} k).δ 1 forgetMul ∧
      ∃ hA, (PrOp.{w} k).δ 1 mulForget = edge (Hom.tripleSndThd M A A ≫ tensorHom A hA) := by
  obtain ⟨hA, rfl, rfl⟩ := h
  have e := (δ_one_triangle (actionTensorHom A M hA) (Hom.proj (pair M A) 1) (𝟙 _)).trans
    (congrArg edge (actionTensorHom_comp_proj hA))
  exact ⟨e.trans (δ_one_triangle ..).symm, hA, e⟩

/-- Non-example: a constant simplex at `M` is not the multiplication next to `M` followed by
the projection, as this starts at the family of three categories. -/
theorem not_isTensorBeside_constant (forgetMul : (PrOp.{w} k) _⦋2⦌) :
    ¬ IsTensorBeside A M (homotopy (𝟙 (𝟙 (Fam.single M)))) forgetMul := by
  rintro ⟨hA, h, -⟩
  have h₀ := (δ_two_triangle _ _ _).symm.trans ((congrArg ((PrOp.{w} k).δ 2) h).trans
    (δ_two_triangle _ _ _))
  have h₁ := congrArg ((PrOp.{w} k).δ 1) h₀
  rw [δ_one_edge, δ_one_edge] at h₁
  exact absurd (congrArg Sigma.fst (vertex_injective h₁)) (show ¬ (1 : ℕ) = 3 by decide)

/-- The modules over a commutative ring are an example. -/
theorem exists_isTensorBeside_modules (k : Type w) [CommRing k] (M : Pr.{w, w, w+1} k) :
    ∃ mulForget forgetMul, IsTensorBeside
      ({ carrier := ModuleCat.{w} k
         isLocallyPresentable := isLocallyPresentable_moduleCat k } : Pr.{w, w, w+1} k)
      M mulForget forgetMul :=
  ⟨_, _, isTensorBeside_standard (isCocontinuousMultilinear_uncurry₂ _
    (additive_linear_preservesColimits_curriedTensor_flip_obj k)
    (additive_linear_preservesColimits_curriedTensor_obj k))⟩

end

end PrTensor.TensorBesideSanity

namespace FactorizationHomology.MarkedSurfaceSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite InfinityCat PrTensor

universe w

noncomputable section

/-- **Example.**  Over the zero ring, whose modules form the zero category, the zero algebra is a
factorization homology; so along every collar of a surface with a small set of points the zero
category acting on itself is the module category of the marked interval, and its object is the
distinguished object. -/
theorem isIntervalModuleOf_and_isDistinguishedObject_zeroRing (k : Type w) [CommRing k]
    [Subsingleton k] {S : Surface.{w + 1} false} [Small.{w} S]
    (c : Surface.plane.{w + 1} false ⟶ S) (hc : Surface.IsProperAtEnd c) :
    IsIntervalModuleOf (zeroAlgebra k false) c (PrCat.zero.{w} k) (Iso.refl _) (PrCat.zero k) ∧
      IsDistinguishedObject (zeroAlgebra k false) S (PrCat.zero.{w} k) (Functor.empty _) := by
  have h := isIntervalModuleOf_zeroAlgebra k c hc
  exact ⟨h, ⟨h.1.1.1, h.1.2.1, h.1.2.2⟩, zeroAlgebra_app_ofEmpty k false S⟩

/-- **Examples on surfaces.**  Over the zero ring the plane, with the interval at its end, and
the punctured plane, with an interval at the puncture, have module categories. -/
theorem isIntervalModuleOf_zeroRing_plane_punctured (k : Type w) [CommRing k] [Subsingleton k] :
    IsIntervalModuleOf (zeroAlgebra k false) (𝟙 (Surface.plane.{w + 1} false))
        (PrCat.zero.{w} k) (Iso.refl _) (PrCat.zero k) ∧
      ∃ (S : Surface.{w + 1} false) (j : S ⟶ Surface.plane.{w + 1} false)
        (c : Surface.plane.{w + 1} false ⟶ S),
        Set.range (Surface.Hom.toContinuousMap j) = {ModelDisk.ofPlane 0}ᶜ ∧
          IsIntervalModuleOf (zeroAlgebra k false) c (PrCat.zero.{w} k) (Iso.refl _)
            (PrCat.zero k) := by
  refine ⟨(isIntervalModuleOf_and_isDistinguishedObject_zeroRing k _
    Surface.isProperAtEnd_id).1, ?_⟩
  let P := Surface.plane.{w + 1} false
  let U : TopologicalSpace.Opens P := ⟨{ModelDisk.ofPlane 0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hr : Set.range ((Surface.forget false).map (P.ofRestrict U)) =
      {(Surface.forget false).map (𝟙 P) (ModelDisk.ofPlane 0)}ᶜ := Subtype.range_coe
  obtain ⟨c, hc⟩ := Surface.exists_comp_eq_of_range_subset (P.ofRestrict U)
    (Surface.punctureMap ≫ 𝟙 P)
    (Surface.range_comp_subset hr Surface.punctureMap Surface.punctureMap_ne_zero)
  have : Small.{w} (P.restrict U) := Surface.small_of_hom (P.ofRestrict U)
  exact ⟨P.restrict U, P.ofRestrict U, c, Subtype.range_coe,
    (isIntervalModuleOf_and_isDistinguishedObject_zeroRing k c
      (Surface.isProperAtEnd_of_comp_eq hr hc)).1⟩

end

end FactorizationHomology.MarkedSurfaceSanity
