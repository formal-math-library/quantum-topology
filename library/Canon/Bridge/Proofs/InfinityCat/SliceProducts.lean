/-
Slices in a fibre and in a product of simplicial sets.
-/
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.Lemmas.InfinityCat.PiLift

/-!
# Slices in fibres and in products

In the slice over a vertex `x` of a simplicial set over `S` the simplices over the identity of the
image of `x` are the slice over `x` in the fibre.  The slice over a vertex of a product is the
product of the slices over its coordinates, also on parts given coordinate by coordinate.

## Main definitions

* `InfinityCat.fibreSliceIncl`, `InfinityCat.fibreSlicePartIso`
* `InfinityCat.sliceProj`

## Main results

* `InfinityCat.isIso_pi_lift_sliceProj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

open SSet.overVertex (mapTo forget idVertex)

section Fibre

variable {X S : SSet.{u}} (p : X ⟶ S) (P : X _⦋0⦌ → Prop) {s : S _⦋0⦌}
  (x : (fibre p s : SSet.{u}) _⦋0⦌)

/-- The slice over a vertex in a fibre, on the vertices with a property, in the slice over it in
the whole. -/
def fibreSliceIncl :
    ((((X.fullSubcomplex_o P).preimage (fibre p s).ι).preimage (forget x)) : SSet.{u}) ⟶
      ((overVertex x.1).fullSubcomplex_o fun v ↦ P ((forget x.1).app _ v) : SSet.{u}) :=
  Subfunctor.lift (Subcomplex.ι _ ≫ mapTo (fibre p s).ι x) (by
    rintro m - ⟨z, rfl⟩ i
    refine (congrArg P ?_).mp (z.2 i)
    exact (congrArg (X.map _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (SSet.overVertex.mapTo_forget (fibre p s).ι x) m) z.1)).symm.trans
      (NatTrans.naturality_apply (forget x.1) _ _).symm)

theorem fibreSliceIncl_mem (hx : p.app _ x.1 = s) {m : SimplexCategoryᵒᵖ}
    (z : ((((X.fullSubcomplex_o P).preimage (fibre p s).ι).preimage (forget x)) : SSet.{u}).obj m) :
    (slicePart p x.1 P).app m ((fibreSliceIncl p P x).app m z) ∈
      (Subcomplex.ofSimplex (idVertex (p.app _ x.1))).obj m := by
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨SimplexCategory.const m.unop ⦋0⦌ 0, Subtype.ext ?_⟩
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.1.1.2
  show S.map _ (S.map _ (p.app _ x.1)) = p.app _ z.1.1.1
  rw [hx, ← Functor.map_comp_apply]
  exact (congrArg (fun k ↦ S.map k s)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans hθ

/-- The slice over a vertex in a fibre is the part of the slice over the identity. -/
def fibreSlicePartMap (hx : p.app _ x.1 = s) :
    ((((X.fullSubcomplex_o P).preimage (fibre p s).ι).preimage (forget x)) : SSet.{u}) ⟶
      (fibre (slicePart p x.1 P) (idVertex (p.app _ x.1)) : SSet.{u}) :=
  Subfunctor.lift (fibreSliceIncl p P x) (by
    rintro m - ⟨z, rfl⟩
    exact fibreSliceIncl_mem p P x hx z)

theorem isIso_fibreSlicePartMap (hx : p.app _ x.1 = s) :
    IsIso (fibreSlicePartMap p P x hx) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun m ↦ (isIso_iff_bijective _).2 ⟨fun z z' h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun a ↦ a.1.1.1) h)))
  · obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hw
    have hmem : w.1.1 ∈ (fibre p s).obj (op ⦋m.unop.len + 1⦌) := by
      refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ ⦋0⦌ 0, ?_⟩
      have h := congrArg Subtype.val hθ
      refine Eq.trans ?_ h
      show S.map _ s = S.map _ (S.map _ (p.app _ x.1))
      rw [hx, ← Functor.map_comp_apply]
      exact congrArg (fun k ↦ S.map k s)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    refine ⟨⟨⟨⟨w.1.1, hmem⟩, Subtype.ext w.1.2⟩, fun i ↦ ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
    · exact (congrArg P (NatTrans.naturality_apply (forget x.1) _ w.1)).mp (w.2 i)
    · exact Subtype.ext rfl

/-- The slice over a vertex in a fibre and the part of the slice over the identity. -/
def fibreSlicePartIso (hx : p.app _ x.1 = s) :
    ((((X.fullSubcomplex_o P).preimage (fibre p s).ι).preimage (forget x)) : SSet.{u}) ≅
      (fibre (slicePart p x.1 P) (idVertex (p.app _ x.1)) : SSet.{u}) :=
  have := isIso_fibreSlicePartMap p P x hx
  asIso (fibreSlicePartMap p P x hx)

end Fibre

section Product

variable {I : Type} {Y : SSet.{u}} {Z : I → SSet.{u}} (G : ∀ i, Y ⟶ Z i) (y : Y _⦋0⦌)
  (D : Y.Subcomplex) (E : ∀ i, (Z i).Subcomplex)

variable (hDE : ∀ {m : SimplexCategoryᵒᵖ} (σ : Y.obj m),
  σ ∈ D.obj m ↔ ∀ i, (G i).app m σ ∈ (E i).obj m)

/-- The coordinate of the part of a slice in a product. -/
def sliceProj (i : I) :
    (D.preimage (forget y) : SSet.{u}) ⟶ ((E i).preimage (forget ((G i).app _ y)) : SSet.{u}) :=
  Subfunctor.lift (Subcomplex.ι _ ≫ mapTo (G i) y) (by
    rintro m - ⟨z, rfl⟩
    exact (congrArg (· ∈ (E i).obj m) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.overVertex.mapTo_forget (G i) y) m) z.1)).mpr ((hDE _).1 z.2 i))

/-- The slice over a vertex in a product is the product of the slices over its coordinates, also on
parts given coordinate by coordinate. -/
theorem isIso_pi_lift_sliceProj [HasProduct Z]
    [HasProduct fun i ↦ ((E i).preimage (forget ((G i).app _ y)) : SSet.{u})]
    [IsIso (Pi.lift G)] : IsIso (Pi.lift (sliceProj G y D E hDE)) := by
  have hπ : ∀ (l : SimplexCategoryᵒᵖ) (i : I) (a : Y.obj l),
      (Pi.π Z i).app l ((Pi.lift G).app l a) = (G i).app l a := fun l i a ↦
    congrArg (fun φ ↦ φ.app l a) (Pi.lift_π G i)
  have hinj : ∀ (l : SimplexCategoryᵒᵖ) (a b : Y.obj l),
      (∀ i, (G i).app l a = (G i).app l b) → a = b := fun l a b h ↦
    ((isIso_iff_bijective ((Pi.lift G).app l)).1 inferInstance).1
      (pi_obj_ext _ _ _ fun i ↦ by rw [hπ, hπ, h])
  refine isIso_pi_lift_of_bijective _ _ (fun m a b h ↦ ?_) (fun m z ↦ ?_)
  · exact Subtype.ext (Subtype.ext (hinj _ _ _ fun i ↦ congrArg (fun c ↦ c.1.1) (h i)))
  · let k : ∀ i, (Δ[m.unop.len + 1] : SSet.{u}) ⟶ Z i := fun i ↦ yonedaEquiv.symm (z i).1.1
    let τ := yonedaEquiv (Pi.lift k ≫ inv (Pi.lift G))
    have hτ : ∀ i, (G i).app _ τ = (z i).1.1 := fun i ↦ by
      rw [← hπ, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
      simp [k]
    have hlast : Y.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op τ = y :=
      hinj _ _ _ fun i ↦ by
        rw [NatTrans.naturality_apply, hτ]
        exact (z i).1.2
    refine ⟨⟨⟨τ, hlast⟩, (hDE _).2 fun i ↦ ?_⟩, fun i ↦ Subtype.ext (Subtype.ext (hτ i))⟩
    refine (congrArg (· ∈ (E i).obj m) ?_).mpr (z i).2
    show (G i).app m (Y.map _ τ) = (Z i).map _ (z i).1.1
    rw [NatTrans.naturality_apply, hτ]

end Product

end InfinityCat
