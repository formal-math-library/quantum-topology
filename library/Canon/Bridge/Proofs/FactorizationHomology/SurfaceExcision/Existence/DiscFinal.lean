/-
The open disks in a surface are cofinal in the disks over it.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingGraph
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.DiscPoset

/-!
# The open disks in a surface are cofinal in the disks over it

In the coherent nerve of surfaces the parametrised open disks are arrows to the surface whose
images model the spaces of embeddings of disjoint unions of planes, so they are cofinal in the
slice of disks.  The coherent nerve is the underlying infinity-category of surfaces, and this
identification takes these arrows to the map of the open disks to the disks over the surface.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.toMemberSlice`
* `FactorizationHomology.Mfld2Op.isCofinal_discsMap`

See more: Lurie, *Higher algebra*, Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (Arrow point factorPart arrowsMap IsGrowing)
open SSet.overVertex (fullSlice forget)

universe u

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool}

/-- The coherent nerve of surfaces takes a chain of embeddings to its simplex of one-member
families. -/
theorem nerveToUnderlying_app_ofNerve {m : SimplexCategoryᵒᵖ}
    (c : (CategoryTheory.nerve (Surface.{u} s)).obj m) :
    (nerveToUnderlying s).app m ((CoherentNerve.ofNerve (Surface.Cat.{u} s)).app m c) =
      (InfinityCat.OperadicNerve.ofNerveUnderlying (U := Surface.forget.{u} s)
        (hC := Surface.continuous_comp.{u} s) fun _ _ f ↦
          Surface.injective_forget_map f).app m c := by
  refine Subtype.ext (SSet.coneSlice.simplex_ext (fun _ ↦ rfl) fun a b L p ↦ heq_of_eq ?_)
  let f := (show ComposableArrows (Surface.Cat.{u} s) m.unop.len from c).map
    (CategoryTheory.homOfLE (SimplicialNerve.HornFilling.le_of_chain p))
  refine Eq.trans (InfinityCat.OperadicNerve.single_map_constSimplex (Surface.forget.{u} s)
    (fun f ↦ Surface.injective_forget_map f) f L) ?_
  refine Eq.trans (congrArg (fun g ↦ CoherentNerve.constSimplex g L)
    (show InfinityCat.OperadicNerve.singleHom (Surface.forget.{u} s)
        (fun f ↦ Surface.injective_forget_map f) f =
      (InfinityCat.OperadicNerve.Fam.single (U := Surface.forget.{u} s)
        (hC := Surface.continuous_comp.{u} s) fun _ _ f ↦ Surface.injective_forget_map f).map f
      from Subtype.ext (funext fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl))) ?_
  rfl

variable (M : Surface.{u} s)

/-- The slice of the coherent nerve over a surface, in the underlying infinity-category. -/
def toSliceOver : SSet.overVertex (Surface.nerveVertex M) ⟶
    SSet.overVertex (Mfld2Op.vertex M) where
  app _ := ↾fun σ ↦ ⟨(nerveToUnderlying s).app _ σ.1,
    ((NatTrans.naturality_apply (nerveToUnderlying s) _ σ.1).symm.trans
      (congrArg ((nerveToUnderlying s).app _) σ.2)).trans (nerveToUnderlying_nerveVertex M)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (NatTrans.naturality_apply (nerveToUnderlying s) _ σ.1)

theorem toSliceOver_mem_memberSlice_iff {m : SimplexCategoryᵒᵖ}
    (σ : (SSet.overVertex (Surface.nerveVertex M)).obj m) :
    (toSliceOver M).app m σ ∈ (memberSlice M).obj m ↔
      σ ∈ (fullSlice (Surface.nerveVertex M) Surface.IsDiskVertex).obj m := by
  have hn : (forget (Mfld2Op.vertex M)).app m ((toSliceOver M).app m σ) =
      (nerveToUnderlying s).app m ((forget (Surface.nerveVertex M)).app m σ) :=
    (NatTrans.naturality_apply (nerveToUnderlying s) _ σ.1).symm
  refine Iff.trans (Iff.of_eq (congrArg (· ∈ (disksPart s).obj m) hn))
    ((nerveToUnderlying_mem_disksPart_iff _).trans ?_)
  exact ⟨SSet.coneSlice.mem_fullSlice_of_forget_mem, SSet.coneSlice.forget_mem_fullSubcomplex⟩

/-- The disks over a surface in the coherent nerve, as disks over it. -/
def toMemberSlice : (fullSlice (Surface.nerveVertex M) Surface.IsDiskVertex : SSet.{u + 1}) ⟶
    (memberSlice M : SSet.{u + 1}) :=
  SSet.Subcomplex.lift
    ((fullSlice (Surface.nerveVertex M) Surface.IsDiskVertex).ι ≫ toSliceOver M) (by
    rintro m - ⟨σ, rfl⟩
    exact (toSliceOver_mem_memberSlice_iff M σ.1).2 σ.2)

instance : IsIso (toMemberSlice M) := by
  have hi : IsIso (nerveToUnderlying.{u} s) :=
    InfinityCat.OperadicNerve.isIso_toUnderlying _ _
  have hb : ∀ m, Function.Bijective ((nerveToUnderlying.{u} s).app m) := fun m ↦
    (isIso_iff_bijective _).1 inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_, fun τ ↦ ?_⟩
  · exact Subtype.ext (Subtype.ext ((hb _).1 (congrArg (fun z ↦ z.1.1) h)))
  · obtain ⟨σ, hσ⟩ := (hb _).2 τ.1.1
    let σ' : (SSet.overVertex (Surface.nerveVertex M)).obj m := ⟨σ, (hb _).1 (by
      rw [NatTrans.naturality_apply, hσ, nerveToUnderlying_nerveVertex]
      exact τ.1.2)⟩
    have e : (toSliceOver M).app m σ' = τ.1 := Subtype.ext hσ
    exact ⟨⟨σ', (toSliceOver_mem_memberSlice_iff M σ').1 (e ▸ τ.2)⟩, Subtype.ext e⟩

/-- **The open disks are cofinal in the disks over a surface.** -/
theorem isCofinal_discsMap : SSet.IsCofinal (discsMap M) := by
  let T : SSet.{u + 1} := CategoryTheory.nerve (DiscOpens M)
  let W : DiscOpens M → Opens M := fun b ↦ b.down.1
  let G : T _⦋0⦌ → Arrow (point (Surface.nerveVertex M)) :=
    fun t ↦ Surface.embeddingArrow (discHom (t.obj 0))
  have hfp : ∀ t : T _⦋0⦌, factorPart (G t) =
      factorPart (Surface.embeddingArrow (M.ofRestrict (W (t.obj 0)))) := fun t ↦
    ((Surface.rangePart_eq_factorPart _ (range_discHom (t.obj 0))).symm.trans
      (Surface.rangePart_eq_factorPart _ (Surface.range_ofRestrict _ _)) :)
  have hrp : ∀ (t : T _⦋0⦌) (A : Surface.Cat.{u} s),
      Surface.rangePart (W (t.obj 0) : Set M) A = factorPart (G t) A := fun t A ↦
    congrFun (Surface.rangePart_eq_factorPart _ (range_discHom (t.obj 0))) A
  have hmono : ∀ (e : T _⦋1⦌) (A : Surface.Cat.{u} s),
      factorPart (G (T.δ 1 e)) A ≤ factorPart (G (T.δ 0 e)) A := fun e A ↦
    ((hrp _ A).ge.trans (Surface.rangePart_mono (SetLike.coe_subset_coe.2
      ((show Monotone W from fun _ _ h ↦ h) (leOfHom (e.map' 0 1)))) A)).trans (hrp _ A).le
  have hG : IsGrowing G := SSet.coneSlice.isGrowing_of_factorPart_le hmono
  have hQ : ∀ (t : T _⦋0⦌) z, point z = (G t).obj → Surface.IsDiskVertex z := fun t z hz ↦
    (congrArg (Surface.IsDiskUnion (s := s) false) hz).mpr (isDiskUnion_discSurface _)
  have hcov : ∀ z, Surface.IsDiskVertex z → Canon.IsWeakEquivalence
      ((SSet.mappingSimplex fun t : T _⦋0⦌ ↦
        SSet.coneSlice.upPart.{u + 1} (factorPart (G t) (point z))).ι ≫
          snd T (SSet.coneSlice.homSpace z (Surface.nerveVertex M))) := fun z hz ↦ by
    rw [funext fun t ↦ congrArg (fun A ↦ SSet.coneSlice.upPart.{u + 1} (A (point z))) (hfp t)]
    exact Surface.isWeakEquivalence_snd_upPart_of_surjective (W := W) (fun _ _ ↦ Iff.rfl) {⊤}
      (fun b ↦ ⟨_, discHom b, isDiskUnion_discSurface b, (range_discHom b).ge⟩)
      (fun _ ↦ ⟨⊤, rfl, le_top⟩)
      (fun D j hD _ ↦ ⟨ULift.up ⟨⟨_, (Surface.Hom.isOpenEmbedding j).isOpen_range⟩,
        D, j, hD, rfl⟩, rfl⟩)
      (fun S _ _ ↦ ⟨⊤, rfl, subset_univ S⟩) hz.isDiscImageVertex
  have h := SSet.coneSlice.isCofinal_arrowsMap_of_cover hG hQ hmono
    (fun t ↦ Surface.nerveVertex (discSurface (t.obj 0))) (fun _ ↦ rfl)
    (fun z ↦ Surface.kanComplex_homSpace z M)
    (fun t z ↦ (hfp t).symm ▸ Surface.kanComplex_upPart z (W (t.obj 0))) hcov
  have e : arrowsMap hG hQ ≫ toMemberSlice M = discsMap M := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      Subtype.ext (Subtype.ext ?_)
    let c : (CategoryTheory.nerve (Surface.{u} s)).obj (op ⦋m.unop.len + 1⦌) :=
      SSet.topChain t ⋙ discsFunctor M
    let σ : (SSet.overVertex (Surface.nerveVertex M)).obj m :=
      ⟨(CoherentNerve.ofNerve (Surface.Cat.{u} s)).app (op ⦋m.unop.len + 1⦌) c,
        SSet.coneSlice.vertex_ext
          (congrArg (fun b ↦ Surface.toCat (discObj M b)) (SSet.topChain_obj_last t))⟩
    have hσ : σ = SSet.coneSlice.arrowChain (SSet.coneSlice.arrowsAt G t) (hG.isArrowChain t) := by
      refine SSet.coneSlice.eq_arrowChain (hG.isArrowChain t)
        (fun i ↦ congrArg (fun b ↦ Surface.toCat (discObj M b)) (SSet.topChain_obj_castSucc t i))
        fun i L p ↦ ?_
      refine (SSet.coneSlice.leg_heq σ p).trans
        ((heq_of_eq (SSet.coneSlice.value_ofNerve _ p)).trans ?_)
      have key : ∀ {a a' b' : WithTop (DiscOpens M)} (_ : a = a') (_ : b' = ⊤) (h : a ≤ b'),
          CoherentNerve.constSimplex (C := Surface.Cat.{u} s)
            ((discsFunctor M).map (CategoryTheory.homOfLE h)) L ≍
            CoherentNerve.constSimplex (C := Surface.Cat.{u} s)
              ((discsFunctor M).map (CategoryTheory.homOfLE (le_top : a' ≤ ⊤))) L := by
        rintro a a' b' rfl rfl h
        rfl
      refine (key (SSet.topChain_obj_castSucc t i) (SSet.topChain_obj_last t)
        (leOfHom ((SSet.topChain t).map (CategoryTheory.homOfLE (Fin.le_last _))))).trans ?_
      rw [discsFunctor_map_top]
      rfl
    rw [show ((arrowsMap hG hQ ≫ toMemberSlice M).app m t).1.1 =
      (nerveToUnderlying s).app (op ⦋m.unop.len + 1⦌) ((arrowsMap hG hQ).app m t).1.1 from rfl,
      SSet.coneSlice.arrowsMap_app_val, ← hσ, discsMap_app_val]
    exact nerveToUnderlying_app_ofNerve c
  rw [← e]
  exact h.comp (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _))

end FactorizationHomology.Mfld2Op

end
