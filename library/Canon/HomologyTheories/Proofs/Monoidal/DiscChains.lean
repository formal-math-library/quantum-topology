/-
The chains of open disks of a manifold are cofinal in the part of disks of an operadic slice.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.HomologyTheories.Proofs.Model.CoherentNerveFullyFaithful
import Canon.HomologyTheories.Proofs.Monoidal.DiscFinal
import Canon.HomologyTheories.Proofs.Monoidal.DiscsCofinal

/-!
# The chains of open disks in the operadic model

The coherent nerve of a topological category with injective maps is the underlying ∞-category of
its operadic nerve, so the parts of their slices on objects with a property agree.  For finitary
manifolds this takes the open disks of a manifold, cofinal in the slice of disks of the coherent
nerve, to their chains in the slice of disks of the operadic nerve.

## Main definitions and results

* `HomologyTheories.OperadPart.isCofinal_chainsMap_of_orderSlim`
* `HomologyTheories.isCofinal_discsChainsMap`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open SSet.coneSlice (point)
open SSet.overVertex (fullSlice forget)

universe u

noncomputable section

namespace HomologyTheories.OperadPart

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The coherent nerve in the underlying infinity-category takes a chain of morphisms to its
simplex of one-member families. -/
theorem toUnderlying_app_ofNerve {m : SimplexCategoryᵒᵖ}
    (c : (nerve (Objects hC)).obj m) :
    (toUnderlying U fun f ↦ hinj f).app m ((CoherentNerve.ofNerve (Objects hC)).app m c) =
      (ofNerveUnderlying (U := U) (hC := hC) hinj).app m c := by
  refine Subtype.ext ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched
    (single (hC := hC) U fun f ↦ hinj f)) m) c
  refine e.trans (congrArg ((CoherentNerve.ofNerve (Fam U hC)).app m) ?_)
  refine congrArg (fun G : Objects hC ⥤ Fam U hC ↦
    (show ComposableArrows (Objects hC) m.unop.len from c) ⋙ G) ?_
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ heq_of_eq ?_
  rw [CoherentNerve.underlying_map, Objects.homEquiv'_eq]
  refine (Fam.homEquiv'_symm_eq _).trans ?_
  exact Subtype.ext (funext fun i ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl)

/-- The coherent nerve takes the vertex of an object to that of its one-member family. -/
theorem toUnderlying_app_objectVertex (M : Objects hC) :
    (toUnderlying U fun f ↦ hinj f).app (op ⦋0⦌) (objectVertex M) =
      memberVertex (M : C) :=
  (toUnderlying_app_ofNerve hinj _).trans (Subtype.ext rfl)

variable (P : C → Prop)

/-- The underlying infinity-category matches the parts on objects with a property in the
slices. -/
theorem preimage_memberSlice (M : Objects hC) :
    ((underlyingPart (U := U) P).preimage
        (forget ((toUnderlying U fun f ↦ hinj f).app (op ⦋0⦌) (objectVertex M)))).preimage
        (SSet.overVertex.sliceMap (toUnderlying U fun f ↦ hinj f) (objectVertex M)) =
      fullSlice (objectVertex M) fun z ↦ P (point (C := Objects hC) z) := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ?_)
  let f := toUnderlying (hC := hC) U fun f ↦ hinj f
  have hn : (forget (f.app (op ⦋0⦌) (objectVertex M))).app m
      ((SSet.overVertex.sliceMap f (objectVertex M)).app m σ) =
        f.app m ((forget (objectVertex M)).app m σ) :=
    (NatTrans.naturality_apply f _ σ.1).symm
  have key : ∀ τ : (SimplicialNerve (Objects hC)).obj m,
      (toUnderlying U fun f ↦ hinj f).app m τ ∈ (underlyingPart (U := U) P).obj m ↔
        τ ∈ ((SimplicialNerve (Objects hC)).fullSubcomplex_o
          fun z ↦ P (point (C := Objects hC) z)).obj m := fun τ ↦
    ⟨fun h i ↦ h (SimplexCategory.const ⦋0⦌ m.unop i) (0 : Fin 1),
      fun h v _ ↦ h (v.toOrderHom 0)⟩
  refine Iff.trans (Iff.of_eq (congrArg (· ∈ (underlyingPart (U := U) P).obj m) hn))
    ((key _).trans ?_)
  exact ⟨SSet.coneSlice.mem_fullSlice_of_forget_mem, SSet.coneSlice.forget_mem_fullSubcomplex⟩

variable {T : Type (u + 1)} [Preorder T]

/-- A diagram continued by its greatest element that is cofinal in the part on objects with a
property of the slice in the coherent nerve has chains cofinal in that of the operadic nerve. -/
theorem isCofinal_chainsMap_of_orderSlim (Ψ : WithTop T ⥤ Objects hC)
    (hP : ∀ t : T, P (Ψ.obj (t : WithTop T)))
    {r : nerve T ⟶ (fullSlice (objectVertex (Ψ.obj ⊤))
      fun z ↦ P (point (C := Objects hC) z) : SSet.{u + 1})}
    (hr : r ≫ (fullSlice (objectVertex (Ψ.obj ⊤))
      fun z ↦ P (point (C := Objects hC) z)).ι =
        orderSlim Ψ ⊤ (WithTop.coe_mono (α := T)).functor fun _ ↦ le_top)
    (h : SSet.IsCofinal r) :
    SSet.IsCofinal (chainsMap (U := U) (hC := hC) hinj P Ψ hP) := by
  let f := toUnderlying (hC := hC) U fun f ↦ hinj f
  let x := objectVertex (Ψ.obj ⊤)
  suffices ∀ v, f.app _ x = v →
      ∀ g : nerve T ⟶ ((underlyingPart (U := U) P).preimage (forget v) : SSet.{u + 1}),
        (∀ m c, (g.app m c).1.1 = f.app _ (r.app m c).1.1) → SSet.IsCofinal g by
    refine this _ (toUnderlying_app_objectVertex hinj _) _ fun m c ↦ ?_
    have hs := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hr m) c)
    refine (chainsMap_app_val hinj P Ψ hP c).trans (Eq.trans ?_
      ((congrArg (f.app (op ⦋m.unop.len + 1⦌)) hs).trans
        (toUnderlying_app_ofNerve hinj _)).symm)
    refine congrArg (fun d : ComposableArrows (WithTop T) (m.unop.len + 1) ↦
      (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋m.unop.len + 1⦌) (d ⋙ Ψ))
      (SSet.preorderChain_ext fun j ↦ ?_ :
        chainTop ⊤ (WithTop.coe_mono (α := T)).functor (fun _ ↦ le_top) c =
          SSet.topChain c).symm
    induction j using Fin.lastCases with
    | last => exact (chainTop_last _ _ _ c).trans (SSet.topChain_obj_last c).symm
    | cast j => exact (chainTop_castSucc _ _ _ c j).trans (SSet.topChain_obj_castSucc c j).symm
  rintro _ rfl g hg
  suffices ∀ (B : (SSet.overVertex x).Subcomplex) (r' : nerve T ⟶ (B : SSet.{u + 1})),
      B = ((underlyingPart (U := U) P).preimage (forget (f.app _ x))).preimage
        (SSet.overVertex.sliceMap f x) →
      SSet.IsCofinal r' → (∀ m c, (g.app m c).1.1 = f.app _ (r'.app m c).1.1) →
        SSet.IsCofinal g from this _ r (preimage_memberSlice hinj P _).symm h hg
  rintro _ r' rfl h' hg'
  have : IsIso f := isIso_toUnderlying _ _
  let e := SSet.preimageSubcomplexIso (asIso (SSet.overVertex.sliceMap f x))
    ((underlyingPart (U := U) P).preimage (forget (f.app _ x)))
  have hge : g = r' ≫ e.hom := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    Subtype.ext (Subtype.ext (hg' m c))
  exact hge ▸ h'.comp (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso e.hom))

end HomologyTheories.OperadPart

namespace HomologyTheories

open FactorizationHomology

variable {n : ℕ}

/-- **The open disks of a manifold, continued by it, give chains cofinal in the part of disks of
the slice over it in the operadic model.** -/
theorem isCofinal_discsChainsMap (M : MfldCat.{u} n) :
    SSet.IsCofinal (discsChainsMap M) :=
  OperadPart.isCofinal_chainsMap_of_orderSlim (fun _ _ f ↦ MfldCat.injective_forget_map f)
    MfldCat.IsDiskUnion (discsFunctor M ⋙ MfldCat.ofMfld n)
    (fun V : DiscOpens M ↦ exists_homeomorph_discMfld V) (discsSlice_ι M)
    (isCofinal_discsSlice M)

end HomologyTheories

end
