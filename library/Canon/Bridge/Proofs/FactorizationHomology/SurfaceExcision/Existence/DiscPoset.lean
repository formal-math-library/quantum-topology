/-
The open disks in a surface as disks over it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscFinality
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.MemberSlices
import Canon.Bridge.Proofs.InfinityCat.TopChains
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# The open disks in a surface

The open subsets of a surface that are images of disjoint unions of planes form an ordered set.
With a chosen parametrisation of each, they give a strict diagram of surfaces over the surface,
as such parametrisations factor uniquely through those of larger subsets, and so a map from the
nerve of the ordered set to the disks over the surface.  The image of a disjoint union of framed
planes need not be one with the restricted framing, hence the parametrisations.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.DiscOpens`
* `FactorizationHomology.Mfld2Op.discArrow`, `FactorizationHomology.Mfld2Op.discsFunctor`
* `FactorizationHomology.Mfld2Op.discsMap`
* `FactorizationHomology.Mfld2Op.discsMap_app_val`
-/

universe u

open CategoryTheory Simplicial Opposite TopologicalSpace InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} (M : Surface.{u} s)

/-- The open subsets of a surface that are images of disjoint unions of planes. -/
abbrev DiscOpens : Type (u + 1) :=
  ULift.{u + 1} {V : Opens M // Surface.IsDiscOpen M V}

variable {M}

/-- The surface parametrising an open disk. -/
def discSurface (V : DiscOpens M) : Surface.{u} s :=
  V.down.2.choose

/-- The parametrisation of an open disk. -/
def discHom (V : DiscOpens M) : discSurface V ⟶ M :=
  V.down.2.choose_spec.choose

theorem isDiskUnion_discSurface (V : DiscOpens M) : (discSurface V).IsDiskUnion false :=
  V.down.2.choose_spec.choose_spec.1

theorem range_discHom (V : DiscOpens M) :
    Set.range (Surface.Hom.toContinuousMap (discHom V)) = (V.down.1 : Set M) :=
  V.down.2.choose_spec.choose_spec.2

variable (M)

/-- The surface at an open disk or at the greatest element. -/
def discObj (a : WithTop (DiscOpens M)) : Surface.{u} s :=
  match a with
  | .some V => discSurface V
  | .none => M

/-- The map to the surface from the surface at an open disk or at the greatest element. -/
def discArrow (a : WithTop (DiscOpens M)) : discObj M a ⟶ M :=
  match a with
  | .some V => discHom V
  | .none => 𝟙 M

theorem range_discArrow_mono {a b : WithTop (DiscOpens M)} (h : a ≤ b) :
    Set.range (Surface.Hom.toContinuousMap (discArrow M a)) ⊆
      Set.range (Surface.Hom.toContinuousMap (discArrow M b)) :=
  match a, b, h with
  | .some V, .some W, h => by
    refine (range_discHom V).trans_subset (Set.Subset.trans ?_ (range_discHom W).ge)
    have hVW : V ≤ W := WithTop.coe_le_coe.1 h
    exact SetLike.coe_subset_coe.2 hVW
  | .none, .some _, h => absurd h (WithTop.not_top_le_coe _)
  | _, .none, _ => fun x _ => ⟨x, by
      show Surface.Hom.toContinuousMap (𝟙 M) x = x
      rw [Surface.Hom.toContinuousMap_id]
      rfl⟩

/-- The factorisation of the parametrisation of a smaller open disk through that of a larger
one. -/
def discLE {a b : WithTop (DiscOpens M)} (h : a ≤ b) : discObj M a ⟶ discObj M b :=
  (Surface.exists_comp_eq_of_range_subset (discArrow M b) (discArrow M a)
    (range_discArrow_mono M h)).choose

theorem discLE_comp {a b : WithTop (DiscOpens M)} (h : a ≤ b) :
    discLE M h ≫ discArrow M b = discArrow M a :=
  (Surface.exists_comp_eq_of_range_subset (discArrow M b) (discArrow M a)
    (range_discArrow_mono M h)).choose_spec

/-- The open disks followed by the surface as a diagram of surfaces. -/
def discsFunctor : WithTop (DiscOpens M) ⥤ Surface.{u} s where
  obj := discObj M
  map f := discLE M (leOfHom f)
  map_id a := by
    have := Surface.mono_of_hom (discArrow M a)
    rw [← cancel_mono (discArrow M a), discLE_comp, Category.id_comp]
  map_comp {a b c} f g := by
    have := Surface.mono_of_hom (discArrow M c)
    rw [← cancel_mono (discArrow M c), Category.assoc, discLE_comp, discLE_comp, discLE_comp]

/-- The maps of the diagram to the surface are the parametrisations. -/
theorem discsFunctor_map_top (a : WithTop (DiscOpens M)) :
    (discsFunctor M).map (homOfLE le_top : a ⟶ ⊤) = discArrow M a :=
  (Category.comp_id _).symm.trans (discLE_comp M le_top)

/-- The open disks followed by the surface in the underlying infinity-category of surfaces. -/
def discsNerve : nerve (WithTop (DiscOpens M)) ⟶
    (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  { app := fun _ ↦ ↾fun c ↦ c ⋙ discsFunctor M
    naturality := fun _ _ _ ↦ rfl } ≫
    ofNerveUnderlying (U := Surface.forget.{u} s) (hC := Surface.continuous_comp.{u} s)
      fun _ _ f => Surface.injective_forget_map f

theorem discsNerve_app_mk₀ (a : WithTop (DiscOpens M)) :
    (discsNerve M).app (op ⦋0⦌) (ComposableArrows.mk₀ a) = Mfld2Op.vertex (discObj M a) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The open disks, as disks over the surface. -/
def discsMap : nerve (DiscOpens M) ⟶ (memberSlice M : SSet.{u + 1}) :=
  SSet.Subcomplex.lift
    (SSet.overVertex.ofTopChains (discsNerve M) (discsNerve_app_mk₀ M ⊤)) (by
    rintro m - ⟨t, rfl⟩ v j
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.overVertex.ofTopChains_forget (discsNerve M) (discsNerve_app_mk₀ M ⊤)) (op ⦋0⦌))
      ((nerve (DiscOpens M)).map v.op t)
    rw [NatTrans.naturality_apply] at h
    have e : (nerveMap (WithTop.coe_mono (α := DiscOpens M)).functor).app (op ⦋0⦌)
        ((nerve (DiscOpens M)).map v.op t) = ComposableArrows.mk₀
          ((((nerve (DiscOpens M)).map v.op t).obj 0 : DiscOpens M) : WithTop (DiscOpens M)) :=
      ComposableArrows.ext₀ rfl
    have h' := congrArg Subtype.val (h.trans
      ((congrArg ((discsNerve M).app (op ⦋0⦌)) e).trans (discsNerve_app_mk₀ M _)))
    exact (congrArg (fun z ↦ ∀ i, Surface.IsDiskUnion false ((OperadicNerve.family z).2 i)) h').mpr
      (fun _ ↦ isDiskUnion_discSurface _) j)

/-- The simplices of the open disks over the surface. -/
theorem discsMap_app_val {m : SimplexCategoryᵒᵖ} (t : (nerve (DiscOpens M)).obj m) :
    ((discsMap M).app m t).1.1 =
      (discsNerve M).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t) :=
  rfl

end FactorizationHomology.Mfld2Op
