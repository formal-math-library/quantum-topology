import Canon.Bridge.Proofs.FactorizationHomology.Finality.SurfaceCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.EmbeddingCover
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Diagonal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.MemberSlices

/-!
# The disks over a surface are sifted

The diagonal property holds for the disks over a disjoint union of planes, passes to its open
subsets along the unions of boxes and from these to every surface along the open subsets inside
embedded disjoint unions of planes.  So the disks over every surface form a sifted simplicial set.

## Main results

* `FactorizationHomology.Surface.isDiagonalEquivalence_diskProj`
* `FactorizationHomology.Mfld2Op.isSifted_memberSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace
open CartesianMonoidalCategory (fst snd)
open SSet.coneSlice (Arrow point factorPart toPart arrowPart arrowPart_le)

universe u

noncomputable section

namespace SSet.coneSlice

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  [Quasicategory (SimplicialNerve C)] {y : (SimplicialNerve C) _⦋0⦌}
  {Q : (SimplicialNerve C) _⦋0⦌ → Prop}

/-- The slice over a vertex has the diagonal property in a full part containing the source of an
arrow through which every map to the vertex factors. -/
theorem isDiagonalEquivalence_toPart_fullSlice_of_factor (G : Arrow (point y))
    (hQ : ∀ z, point z = G.obj → Q z)
    (hall : ∀ (A : C) (L : SimplexCategoryᵒᵖ) (f : (SimplicialCategory.sHom A (point y)).obj L),
      f ∈ (factorPart G A).obj L) :
    IsDiagonalEquivalence (toPart (overVertex.fullSlice y Q) le_rfl) := by
  have := quasicategory_fullSubcomplex (X := SimplicialNerve C) Q
  have hle : overVertex.fullSlice y Q ≤ arrowPart G Q :=
    fun m σ hσ => ⟨fun a L p => hall _ L _, hσ⟩
  have : IsIso (Subcomplex.homOfLE hle) :=
    ⟨Subcomplex.homOfLE arrowPart_le, rfl, rfl⟩
  exact IsDiagonalEquivalence.of_iso (asIso (Subcomplex.homOfLE hle)).symm
    ((Iso.inv_comp_eq _).2 rfl)
    (isDiagonalEquivalence_landing_factorPart G hQ (toPart (arrowPart G Q) arrowPart_le))

omit [Quasicategory (SimplicialNerve C)] in
/-- The part of a slice with vertices in a class has a vertex at an arrow from the class. -/
theorem nonempty_fullSlice_of_arrow (G : Arrow (point y)) (hQ : ∀ z, point z = G.obj → Q z) :
    Nonempty ((overVertex.fullSlice y Q : SSet.{u + 1}) _⦋0⦌) :=
  ⟨⟨arrowVertex G, (contract_mem G hQ _ _ _ fun _ ha => absurd ha (by simp [oneTime])).2⟩⟩

end SSet.coneSlice

namespace FactorizationHomology.Surface

variable {s : Bool}

theorem toContinuousMap_comp_apply {A B E : Surface.{u} s} (a : A ⟶ B) (b : B ⟶ E) (x : A) :
    Hom.toContinuousMap (a ≫ b) x = Hom.toContinuousMap b (Hom.toContinuousMap a x) :=
  congrArg (fun c : C(A, E) => c x) (Hom.toContinuousMap_comp a b)

/-- The disks over a surface which is the image of a disjoint union of planes have the diagonal
property. -/
theorem isDiagonalEquivalence_diskProj_of_surjective {D N : Surface.{u} s}
    (hD : D.IsDiskUnion false) (g : D ⟶ N)
    (hg : Function.Surjective (Hom.toContinuousMap g)) :
    SSet.IsDiagonalEquivalence (diskProj N) := by
  refine SSet.coneSlice.isDiagonalEquivalence_toPart_fullSlice_of_factor (embeddingArrow g)
    (fun z hz => (congrArg (IsDiskUnion (s := s) false) hz).mpr hD) fun A L f => ?_
  refine (congrFun (rangePart_eq_factorPart g hg.range_eq) A).le L ?_
  exact fun t => Set.subset_univ _

/-- The disks over a surface have the diagonal property if those over the members of a family of
opens closed under meets, containing every finite set of points in planes in a member, have it. -/
theorem isDiagonalEquivalence_diskProj_of_family {M : Surface.{u} s} (B : Set (Opens M))
    (hB : ∀ V ∈ B, ∀ W ∈ B, V ⊓ W ∈ B)
    (hcover : ∀ P : Set M, P.Finite →
      (∀ x ∈ P, ∃ f : plane.{u} s ⟶ M, x ∈ Set.range (Hom.toContinuousMap f)) →
        ∃ V ∈ B, P ⊆ (V : Set M))
    (hD : ∀ V ∈ B, SSet.IsDiagonalEquivalence (diskProj (M.restrict V))) :
    SSet.IsDiagonalEquivalence (diskProj M) := by
  refine isDiagonalEquivalence_diskProj_of_opens (T := nerve (ULift.{u + 1} B))
    (fun t => (t.obj 0).down.1) (fun e => ?_) (fun t => hD _ (t.obj 0).down.2) ?_ ?_
  · exact Subtype.coe_le_coe.2 (ULift.down_le.2 (leOfHom e.hom))
  · exact fun D hD' => isWeakEquivalence_snd_rangeUp hB hcover hD'
  · exact fun D D' h h' => isWeakEquivalence_snd_rangeUp_pair hB hcover h h'

/-- The disks over an open subset of a disjoint union of planes have the diagonal property. -/
theorem isDiagonalEquivalence_diskProj_of_hom {D U : Surface.{u} s}
    (hD : D.IsDiskUnion false) (f : U ⟶ D) :
    SSet.IsDiagonalEquivalence (diskProj U) := by
  obtain ⟨B, hinf, hdisk, hbasis⟩ := hD.exists_box_family
  let pre : Opens D → Opens U := fun W =>
    ⟨Hom.toContinuousMap f ⁻¹' (W : Set D), W.2.preimage (Hom.toContinuousMap f).continuous⟩
  refine isDiagonalEquivalence_diskProj_of_family
    {V | ∃ W ∈ B, (W : Set D) ⊆ Set.range (Hom.toContinuousMap f) ∧ V = pre W} ?_
    (fun P hP _ => ?_) ?_
  · rintro _ ⟨W, hW, hWf, rfl⟩ _ ⟨W', hW', -, rfl⟩
    exact ⟨W ⊓ W', hinf W hW W' hW', fun x hx => hWf hx.1, rfl⟩
  · obtain ⟨W, hW, hPW, hWf⟩ := hbasis _ (Hom.isOpenEmbedding f).isOpen_range _
      (hP.image (Hom.toContinuousMap f)) (Set.image_subset_range _ _)
    exact ⟨_, ⟨W, hW, hWf, rfl⟩, fun x hx => hPW ⟨x, hx, rfl⟩⟩
  · rintro _ ⟨W, hW, hWf, rfl⟩
    obtain ⟨D', j, hD', hj⟩ := hdisk W hW
    obtain ⟨g, hg⟩ := exists_comp_eq_of_range_subset (U.ofRestrict (pre W) ≫ f) j <| by
      rw [hj]
      intro y hy
      obtain ⟨x, rfl⟩ := hWf hy
      refine ⟨⟨x, hy⟩, ?_⟩
      exact (toContinuousMap_comp_apply _ f _).trans
        (congrArg _ (toContinuousMap_ofRestrict U (pre W) ⟨x, hy⟩))
    refine isDiagonalEquivalence_diskProj_of_surjective hD' g fun x => ?_
    obtain ⟨y, hy⟩ : Hom.toContinuousMap f x.1 ∈ Set.range (Hom.toContinuousMap j) :=
      hj.symm ▸ x.2
    refine ⟨y, Subtype.ext ((Hom.injective f) ?_)⟩
    refine Eq.trans ?_ hy
    refine Eq.trans ?_ (congrArg (fun k => Hom.toContinuousMap k y) hg)
    exact (((toContinuousMap_comp_apply g _ y).trans (toContinuousMap_comp_apply _ f _)).trans
      (congrArg _ (toContinuousMap_ofRestrict U (pre W) _))).symm

theorem isDiskUnion_restrict_bot (M : Surface.{u} s) : (M.restrict ⊥).IsDiskUnion false :=
  ⟨0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    Set.eq_univ_of_forall fun x => absurd x.2 (Set.notMem_empty x.1)⟩

/-- The disks over every surface have the diagonal property. -/
theorem isDiagonalEquivalence_diskProj (M : Surface.{u} s) :
    SSet.IsDiagonalEquivalence (diskProj M) := by
  refine isDiagonalEquivalence_diskProj_of_family
    {V | ∃ (D : Surface.{u} s) (g : D ⟶ M), D.IsDiskUnion false ∧
      (V : Set M) ⊆ Set.range (Hom.toContinuousMap g)} ?_ (fun P hP hplane => ?_) ?_
  · rintro V ⟨D, g, hD, hV⟩ W -
    exact ⟨D, g, hD, fun x hx => hV hx.1⟩
  · obtain ⟨D, g, hD, hPg, -⟩ := exists_isDiskUnion_of_finite isOpen_univ hP
      (Set.subset_univ P) hplane
    exact ⟨⟨_, (Hom.isOpenEmbedding g).isOpen_range⟩, ⟨D, g, hD, subset_rfl⟩, hPg⟩
  · rintro V ⟨D, g, hD, hV⟩
    obtain ⟨f, -⟩ := exists_comp_eq_of_range_subset g (M.ofRestrict V) <| by
      rintro _ ⟨x, rfl⟩
      exact hV (Set.mem_of_eq_of_mem (toContinuousMap_ofRestrict M V x) x.2)
    exact isDiagonalEquivalence_diskProj_of_hom hD f

end FactorizationHomology.Surface

namespace SSet.overVertex

/-- A map of simplicial sets as one of the slices over a vertex and its image. -/
def sliceMap {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    overVertex x ⟶ overVertex (f.app _ x) where
  app _ := ↾fun σ => ⟨f.app _ σ.1,
    (NatTrans.naturality_apply f _ σ.1).symm.trans (congrArg (f.app _) σ.2)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun σ =>
    Subtype.ext (NatTrans.naturality_apply f _ σ.1)

instance {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (x : X _⦋0⦌) : IsIso (sliceMap f x) := by
  have hb : ∀ m, Function.Bijective (f.app m) := fun m => (isIso_iff_bijective _).1 inferInstance
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ h => ?_, fun τ => ?_⟩
  · exact Subtype.ext ((hb _).1 (congrArg Subtype.val h))
  · obtain ⟨σ, hσ⟩ := (hb _).2 τ.1
    refine ⟨⟨σ, (hb _).1 ?_⟩, Subtype.ext hσ⟩
    rw [NatTrans.naturality_apply, hσ]
    exact τ.2

end SSet.overVertex

namespace FactorizationHomology.Mfld2Op

open InfinityCat.OperadicNerve (toUnderlying)

variable {s : Bool}

/-- The coherent nerve of surfaces into the underlying ∞-category of their operadic nerve. -/
abbrev nerveToUnderlying (s : Bool) :
    SimplicialNerve (Surface.Cat.{u} s) ⟶
      (InfinityCat.underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) :=
  toUnderlying (Surface.forget.{u} s) fun f => Surface.injective_forget_map f

theorem nerveToUnderlying_nerveVertex (M : Surface.{u} s) :
    (nerveToUnderlying s).app _ (Surface.nerveVertex M) = Mfld2Op.vertex M :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- A simplex of surfaces consists of disks exactly if its image in the underlying ∞-category
does. -/
theorem nerveToUnderlying_mem_disksPart_iff {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Surface.Cat.{u} s)).obj m) :
    (nerveToUnderlying s).app m σ ∈ (disksPart s).obj m ↔
      σ ∈ ((SimplicialNerve (Surface.Cat.{u} s)).fullSubcomplex_o Surface.IsDiskVertex).obj m :=
  ⟨fun h i => h (SimplexCategory.const ⦋0⦌ m.unop i) (0 : Fin 1), fun h v _ => h (v.toOrderHom 0)⟩

/-- The disks over every surface are sifted. -/
theorem isSifted_memberSlice (M : Surface.{u} s) :
    SSet.IsSifted_o (memberSlice M : SSet.{u + 1}) := by
  let f := nerveToUnderlying.{u} s
  have : IsIso f := InfinityCat.OperadicNerve.isIso_toUnderlying _ _
  let x := Surface.nerveVertex M
  have hpre : ((disksPart s).preimage (SSet.overVertex.forget (f.app _ x))).preimage
      (SSet.overVertex.sliceMap f x) =
        SSet.overVertex.fullSlice x Surface.IsDiskVertex := by
    refine Subfunctor.ext (funext fun m => Set.ext fun σ => ?_)
    have hn : (SSet.overVertex.forget (f.app _ x)).app m
        ((SSet.overVertex.sliceMap f x).app m σ) = f.app m ((SSet.overVertex.forget x).app m σ) :=
      (NatTrans.naturality_apply f _ σ.1).symm
    refine Iff.trans (Iff.of_eq (congrArg (· ∈ (disksPart s).obj m) hn))
      ((nerveToUnderlying_mem_disksPart_iff _).trans ?_)
    exact ⟨SSet.coneSlice.mem_fullSlice_of_forget_mem, SSet.coneSlice.forget_mem_fullSubcomplex⟩
  have hs : SSet.IsSifted_o (SSet.overVertex.fullSlice x Surface.IsDiskVertex : SSet.{u + 1}) := by
    have := SSet.quasicategory_fullSubcomplex (X := SimplicialNerve (Surface.Cat.{u} s))
      Surface.IsDiskVertex
    refine (Surface.isDiagonalEquivalence_diskProj M).isSifted_of_rightFibration
      SSet.coneSlice.isRightFibration_toPart_fullSlice ?_
    let G := Surface.embeddingArrow (M.ofRestrict ⊥)
    have hG : ∀ z, point z = G.obj → Surface.IsDiskVertex z := fun z hz =>
      (congrArg (Surface.IsDiskUnion (s := s) false) hz).mpr (Surface.isDiskUnion_restrict_bot M)
    exact SSet.coneSlice.nonempty_fullSlice_of_arrow G hG
  rw [← hpre] at hs
  have e := SSet.preimageSubcomplexIso (asIso (SSet.overVertex.sliceMap f x))
    ((disksPart s).preimage (SSet.overVertex.forget (f.app _ x)))
  have key : ∀ v, v = Mfld2Op.vertex M →
      SSet.IsSifted_o ((disksPart s).preimage (SSet.overVertex.forget v) : SSet.{u + 1}) →
        SSet.IsSifted_o (memberSlice M : SSet.{u + 1}) := by
    rintro _ rfl h
    exact h
  exact key _ (nerveToUnderlying_nerveVertex M)
    (@SSet.IsSifted_o.of_isIso _ _ hs e.hom (Iso.isIso_hom e))

end FactorizationHomology.Mfld2Op
