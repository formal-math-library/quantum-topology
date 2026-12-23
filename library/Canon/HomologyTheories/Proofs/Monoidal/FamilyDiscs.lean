/-
Ordered families of objects over the members of a family, in an operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.FamilyDiscs

/-!
# Chains of families over a family

In the operadic nerve of a topological category with injective maps, fix a property `P` of
objects.  A diagram on an ordered set with a greatest element added, whose values off that element
have the property, gives a map from the nerve of the ordered set to the part on `P` of the slice
over the value at the greatest element.  Such diagrams, one for each index below `n`, give a
family of them, and the map of this family is cofinal in the part of the slice over the family
when the map to the product of the slices of the members is.

See more: Lurie, *Higher algebra*, the proof of Theorem 5.5.2.5.

## Main definitions and results

* `HomologyTheories.OperadPart.memberMap`, `HomologyTheories.OperadPart.memberSlice`
* `HomologyTheories.OperadPart.chainsMap`, `HomologyTheories.OperadPart.chainsMap_reindex`
* `HomologyTheories.OperadPart.familyChainsMap`
* `HomologyTheories.OperadPart.isCofinal_familyChainsMap`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open SSet.overVertex (forget idVertex)

noncomputable section

namespace HomologyTheories.OperadPart

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f)) (P : C → Prop)

/-- The vertices of the families all of whose members have the property `P`. -/
abbrev IsPartVertex (v : (OperadicNerve U hC) _⦋0⦌) : Prop := ∀ i, P ((family v).2 i)

/-- The part on `P` of the underlying infinity-category. -/
abbrev underlyingPart : (underlying (proj U hC) : SSet.{u + 1}).Subcomplex :=
  (memberSubcomplex U hC P).preimage (underlying (proj U hC)).ι

/-- The object of the underlying infinity-category that an object of `C` is. -/
abbrev memberVertex (M : C) : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨pt U hC M, (vertex_mem_fibre_iff _ _ _).2 (proj_pt U hC M)⟩

/-- The part on `P` of the slice over an object in the underlying infinity-category. -/
abbrev memberSlice (M : C) :
    (SSet.overVertex (memberVertex (U := U) (hC := hC) M)).Subcomplex :=
  (underlyingPart P).preimage (forget (memberVertex M))

/-- The member of index `i` of the families with `n` members. -/
def memberMap {n : ℕ} (i : Fin n) :
    (fibre (proj U hC) (NFin.pt n) : SSet.{u + 1}) ⟶ (underlying (proj U hC) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformation U hC n i)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) (memberTransformation_comp_proj _ _ n i)).trans
        ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (NFin.rho n i).tgt_eq)))))

/-- The fibre over `⟨n⟩` is the product of `n` copies of the underlying infinity-category, by
the members. -/
theorem isIso_pi_lift_memberMap (n : ℕ) :
    IsIso (Pi.lift fun i : Fin n => memberMap (U := U) (hC := hC) i) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_)
    exact congrArg Subtype.val (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    exact ⟨⟨σ, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- A simplex of families lies in the part on `P` exactly when its simplices of members do. -/
theorem mem_part_iff_memberMap {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (fibre (proj U hC) (NFin.pt n) : SSet.{u + 1}).obj m) :
    σ ∈ (((OperadicNerve U hC).fullSubcomplex_o (IsPartVertex P)).preimage
        (fibre (proj U hC) (NFin.pt n)).ι).obj m ↔
      ∀ i, (memberMap i).app m σ ∈ (underlyingPart P).obj m := by
  have hc := (isOver_of_mem_ofSimplex σ.2).card
  refine ⟨fun h i v => fun _ => h (v.toOrderHom 0) _, fun h a j => ?_⟩
  exact h (Fin.cast (hc ⟨a⟩) j) (SimplexCategory.const ⦋0⦌ m.unop a) (0 : Fin 1)

section Chains

variable {T : Type (u + 1)} [Preorder T] (Ψ : WithTop T ⥤ C)
  (hP : ∀ t : T, P (Ψ.obj (t : WithTop T)))

/-- The chains of a diagram, in the underlying infinity-category. -/
def chainsNerve : nerve (WithTop T) ⟶ (underlying (proj U hC) : SSet.{u + 1}) :=
  { app := fun _ ↦ ↾fun c ↦ c ⋙ Ψ
    naturality := fun _ _ _ ↦ rfl } ≫ ofNerveUnderlying hinj

/-- The chains of a diagram send an element to the object at it. -/
theorem chainsNerve_app_mk₀ (a : WithTop T) :
    (chainsNerve (U := U) (hC := hC) hinj Ψ).app (op ⦋0⦌) (ComposableArrows.mk₀ a) =
      memberVertex (Ψ.obj a) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The chains of a diagram whose values have the property `P`, continued by the value at the
greatest element, as a map to the part on `P` of the slice over that value. -/
def chainsMap : nerve T ⟶ (memberSlice (U := U) (hC := hC) P (Ψ.obj ⊤) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift
    (SSet.overVertex.ofTopChains (chainsNerve hinj Ψ) (chainsNerve_app_mk₀ hinj Ψ ⊤)) (by
    rintro m - ⟨t, rfl⟩ v j
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (SSet.overVertex.ofTopChains_forget (chainsNerve (U := U) (hC := hC) hinj Ψ)
        (chainsNerve_app_mk₀ hinj Ψ ⊤)) (op ⦋0⦌)) ((nerve T).map v.op t)
    rw [NatTrans.naturality_apply] at h
    have e : (nerveMap (WithTop.coe_mono (α := T)).functor).app (op ⦋0⦌)
        ((nerve T).map v.op t) =
          ComposableArrows.mk₀ ((((nerve T).map v.op t).obj 0 : T) : WithTop T) :=
      ComposableArrows.ext₀ rfl
    have h' := congrArg Subtype.val (h.trans
      ((congrArg ((chainsNerve (U := U) (hC := hC) hinj Ψ).app (op ⦋0⦌)) e).trans
        (chainsNerve_app_mk₀ hinj Ψ _)))
    exact (congrArg (fun z ↦ ∀ i, P ((family z).2 i)) h').mpr (fun _ ↦ hP _) j)

/-- The simplices of the chains of a diagram over its value at the greatest element. -/
theorem chainsMap_app_val {m : SimplexCategoryᵒᵖ} (t : (nerve T).obj m) :
    ((chainsMap (U := U) (hC := hC) hinj P Ψ hP).app m t).1.1 =
      (chainsNerve hinj Ψ).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t) :=
  rfl

/-- The chains of a diagram reindexed by a monotone map are its chains after that map. -/
theorem chainsMap_reindex {T' : Type (u + 1)} [Preorder T'] (φ : T' →o T) :
    chainsMap (U := U) (hC := hC) hinj P (φ.monotone.withTop_map.functor ⋙ Ψ)
        (fun t => hP (φ t)) =
      nerveMap φ.monotone.functor ≫ chainsMap hinj P Ψ hP := by
  refine slicePart_hom_ext fun m t => ?_
  refine Eq.trans ?_ (chainsMap_app_val hinj P Ψ hP
    ((nerveMap φ.monotone.functor).app m t)).symm
  show (ofNerveUnderlying hinj).app (op ⦋m.unop.len + 1⦌)
      (SSet.topChain t ⋙ φ.monotone.withTop_map.functor ⋙ Ψ) =
    (ofNerveUnderlying hinj).app (op ⦋m.unop.len + 1⦌)
      (SSet.topChain ((nerveMap φ.monotone.functor).app m t) ⋙ Ψ)
  refine congrArg (fun c : ComposableArrows (WithTop T) (m.unop.len + 1) =>
      (ofNerveUnderlying hinj).app (op ⦋m.unop.len + 1⦌) (c ⋙ Ψ))
    (SSet.preorderChain_ext fun j => ?_ :
      (SSet.topChain t ⋙ φ.monotone.withTop_map.functor :
          ComposableArrows (WithTop T) (m.unop.len + 1)) =
        SSet.topChain ((nerveMap φ.monotone.functor).app m t))
  show WithTop.map φ ((SSet.topChain t).obj j) = _
  induction j using Fin.lastCases with
  | last =>
    exact (congrArg (WithTop.map φ) (SSet.topChain_obj_last t)).trans
      (SSet.topChain_obj_last _).symm
  | cast j =>
    exact (congrArg (WithTop.map φ) (SSet.topChain_obj_castSucc t j)).trans
      (SSet.topChain_obj_castSucc ((nerveMap φ.monotone.functor).app m t) j).symm

end Chains

section Family

variable {T : Type (u + 1)} [Preorder T] {n : ℕ} (Ψ : Fin n → WithTop T ⥤ C)
  (hP : ∀ (i : Fin n) (t : T), P ((Ψ i).obj (t : WithTop T)))

/-- The family of the values of the diagrams at the greatest element. -/
abbrev topFamily : Fam U hC := Fam.ofFn U hC fun i => (Ψ i).obj ⊤

/-- The family of diagrams lies over the identity of the index set. -/
def familyFibre : nerve (WithTop T) ⟶ (fibre (proj U hC) (NFin.pt n) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (memberwiseNerve hinj Ψ)
    (range_le_fibre _ _ _ (memberwiseNerve_comp_proj _ _))

/-- The members of the chains of a family of diagrams are the chains of the diagrams. -/
theorem familyFibre_memberMap (i : Fin n) :
    familyFibre (U := U) (hC := hC) hinj Ψ ≫ memberMap i = chainsNerve hinj (Ψ i) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun c ↦
    Subtype.ext (memberSimplex_memberwiseNerve _ _ i c _)

/-- The family of the values at the greatest element, in the fibre over its index set. -/
abbrev topInFibre : (fibre (proj U hC) (NFin.pt n) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨OperadicNerve.vertex (topFamily Ψ),
    (vertex_mem_fibre_iff _ _ _).2 (proj_app_vertex (topFamily Ψ))⟩

/-- The family of diagrams ends at the family of their values at the greatest element. -/
theorem familyFibre_top :
    (familyFibre (U := U) (hC := hC) hinj Ψ).app (op ⦋0⦌) (ComposableArrows.mk₀ ⊤) =
      topInFibre Ψ :=
  Subtype.ext (memberwiseNerve_app_mk₀ _ _ _)

/-- The members of the family at the greatest element. -/
theorem memberMap_topInFibre (i : Fin n) :
    (memberMap i).app _ (topInFibre (U := U) (hC := hC) Ψ) = memberVertex ((Ψ i).obj ⊤) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The members of a chain of the family continued by the greatest element. -/
theorem memberMap_familyFibre_topChain (i : Fin n) {m : SimplexCategoryᵒᵖ}
    (t : (nerve T).obj m) :
    (memberMap i).app (op ⦋m.unop.len + 1⦌)
        ((familyFibre (U := U) (hC := hC) hinj Ψ).app (op ⦋m.unop.len + 1⦌) (SSet.topChain t)) =
      ((chainsMap hinj P (Ψ i) (hP i)).app m t).1.1 := by
  rw [chainsMap_app_val]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (familyFibre_memberMap (U := U) (hC := hC) hinj Ψ i) (op ⦋m.unop.len + 1⦌)) (SSet.topChain t)
  exact (CategoryTheory.comp_apply _ _ _).symm.trans h

/-- The chains of a family of diagrams in the part on `P` of the slice in the fibre. -/
def familyFibreMap : nerve T ⟶
    ((((OperadicNerve U hC).fullSubcomplex_o (IsPartVertex P)).preimage
      (fibre (proj U hC) (NFin.pt n)).ι).preimage (forget (topInFibre Ψ)) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.overVertex.ofTopChains _ (familyFibre_top hinj Ψ)) (by
    rintro m - ⟨t, rfl⟩
    refine (mem_part_iff_memberMap P _).2 fun i ↦ ?_
    refine (congrArg (· ∈ (underlyingPart P).obj m) ?_).mpr
      ((chainsMap (U := U) (hC := hC) hinj P (Ψ i) (hP i)).app m t).2
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.overVertex.mapTo_forget
      (memberMap i) (topInFibre Ψ)) m) _).symm.trans ?_
    exact congrArg ((underlying (proj U hC) : SSet.{u + 1}).map
      (SSet.overVertex.initialFace m.unop).op) (memberMap_familyFibre_topChain hinj P Ψ hP i t))

/-- The chains of a family of diagrams in the part on `P` of the slice over the family. -/
def familyChainsMap : nerve T ⟶
    (Canon.RelativeExtension.slice (IsPartVertex P)
      (OperadicNerve.vertex (topFamily (U := U) (hC := hC) Ψ)) : SSet.{u + 1}) :=
  familyFibreMap hinj P Ψ hP ≫ fibreSliceIncl (proj U hC) (IsPartVertex P) (topInFibre Ψ)

/-- A family of diagrams is cofinal in the part of the slice over the family when its diagrams
are jointly cofinal in those over the members, if in the part of that slice the simplices over
the identity of the index set are right anodyne. -/
theorem isCofinal_familyChainsMap
    (hR : SSet.rightAnodyne (fibre
      (slicePart (proj U hC) (OperadicNerve.vertex (topFamily Ψ)) (IsPartVertex P))
      (idVertex ((proj U hC).app _ (OperadicNerve.vertex (topFamily Ψ))))).ι)
    (hc : SSet.IsCofinal (Pi.lift fun i => chainsMap (U := U) (hC := hC) hinj P (Ψ i) (hP i))) :
    SSet.IsCofinal (familyChainsMap (U := U) (hC := hC) hinj P Ψ hP) := by
  have := isIso_pi_lift_memberMap (U := U) (hC := hC) n
  have := isIso_pi_lift_sliceProj (fun i : Fin n => memberMap (U := U) (hC := hC) i)
    (topInFibre Ψ) _ (fun _ => underlyingPart P) (mem_part_iff_memberMap P)
  have hc' : SSet.IsCofinal (familyFibreMap (U := U) (hC := hC) hinj P Ψ hP) :=
    isCofinal_of_sliceProj (fun i : Fin n => memberMap (U := U) (hC := hC) i)
      (fun _ => underlyingPart P) (mem_part_iff_memberMap P) _
      (fun i => memberVertex ((Ψ i).obj ⊤)) (memberMap_topInFibre Ψ)
      (fun i => chainsMap hinj P (Ψ i) (hP i))
      (fun i m t => memberMap_familyFibre_topChain hinj P Ψ hP i t) hc
  have hx := proj_app_vertex (topFamily (U := U) (hC := hC) Ψ)
  have := isIso_fibreSlicePartMap (proj U hC) (IsPartVertex P) (topInFibre Ψ) hx
  have hmap : SSet.IsCofinal
      (fibreSlicePartMap (proj U hC) (IsPartVertex P) (topInFibre Ψ) hx) :=
    SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)
  have hfac : fibreSlicePartMap (proj U hC) (IsPartVertex P) (topInFibre Ψ) hx ≫
      (fibre (slicePart (proj U hC) (topInFibre Ψ).1 (IsPartVertex P))
        (idVertex ((proj U hC).app _ (topInFibre Ψ).1))).ι =
      fibreSliceIncl (proj U hC) (IsPartVertex P) (topInFibre Ψ) :=
    Subfunctor.lift_ι _ _
  rw [familyChainsMap, ← hfac, ← Category.assoc]
  exact (hc'.comp hmap).comp (SSet.isCofinal_of_rightAnodyne hR)

/-- Diagrams reindexed along monotone maps that are jointly cofinal form a family cofinal in the
slice over the family as soon as each diagram is cofinal in the slice over its member. -/
theorem isCofinal_familyChainsMap_reindex {D : Fin n → Type (u + 1)} [∀ i, Preorder (D i)]
    (Φ : ∀ i, WithTop (D i) ⥤ C) (hΦ : ∀ (i : Fin n) (d : D i), P ((Φ i).obj (d : WithTop (D i))))
    (φ : ∀ i, T →o D i)
    (hR : SSet.rightAnodyne (fibre
      (slicePart (proj U hC) (OperadicNerve.vertex
        (topFamily fun i => (φ i).monotone.withTop_map.functor ⋙ Φ i)) (IsPartVertex P))
      (idVertex ((proj U hC).app _ (OperadicNerve.vertex
        (topFamily fun i => (φ i).monotone.withTop_map.functor ⋙ Φ i))))).ι)
    (hd : ∀ i, SSet.IsCofinal (chainsMap (U := U) (hC := hC) hinj P (Φ i) (hΦ i)))
    (hφ : SSet.IsCofinal (Pi.lift fun i => nerveMap (φ i).monotone.functor)) :
    SSet.IsCofinal (familyChainsMap (U := U) (hC := hC) hinj P
      (fun i => (φ i).monotone.withTop_map.functor ⋙ Φ i) fun i t => hΦ i (φ i t)) := by
  refine isCofinal_familyChainsMap hinj P _ _ hR ?_
  have h : (Pi.lift fun i => chainsMap (U := U) (hC := hC) hinj P
        ((φ i).monotone.withTop_map.functor ⋙ Φ i) fun t => hΦ i (φ i t)) =
      (Pi.lift fun i => nerveMap (φ i).monotone.functor) ≫
        Limits.Pi.map fun i => chainsMap hinj P (Φ i) (hΦ i) :=
    Pi.hom_ext _ _ fun i => by
      refine (Pi.lift_π _ i).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg _ (Pi.map_π _ i)).symm
      refine Eq.trans ?_ (Pi.lift_π_assoc _ _ _).symm
      exact chainsMap_reindex hinj P (Φ i) (hΦ i) (φ i)
  rw [h]
  exact hφ.comp (SSet.IsCofinal.piMap _ hd)

end Family

end HomologyTheories.OperadPart
