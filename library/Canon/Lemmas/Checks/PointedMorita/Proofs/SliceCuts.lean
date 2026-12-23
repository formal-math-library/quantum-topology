/-
The value of a factorization algebra as a colimit over the complements of disjoint closed sets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.ColimitComparison
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.Checks.FactorizationHomology.Proofs.InterClosedCovers
import Canon.Lemmas.Checks.PointedMorita.CutSets
import Canon.Lemmas.InfinityCat.SectionKan.SlotTransport

/-!
# Codescent along disjoint closed sets

Let `Z` be a sequence of pairwise disjoint closed subsets of a space.  A finite set meets only
finitely many of them.  So the complements of finitely many members of the sequence in an open
subset `U` form a cover for which a factorization algebra has codescent, and the value at `U` is the
colimit of the values at them.  A map of values is then an equivalence as soon as it is one on all
of these complements.

## Main definitions and results

* `FactorizationHomology.sliceCut`: the complement of finitely many members of the sequence.
* `FactorizationHomology.exists_isColimitCocone_sliceTop`
* `FactorizationHomology.isInvertibleEdge_of_sliceCut`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  TopologicalSpace InfinityCat Function

noncomputable section

namespace FactorizationHomology

variable {X : Type} [TopologicalSpace X]

section Cuts

variable (U : Opens X) (Z : ℕ → Closeds X)

/-- The open subset `U` without the closed sets `Z i` with `i` in `K`. -/
def sliceCut (K : CutSet) : Opens X :=
  ⟨U \ ⋃ i ∈ K.1, (Z i : Set X), U.isOpen.sdiff (K.1.finite_toSet.isClosed_biUnion fun i _ =>
    (Z i).isClosed)⟩

theorem sliceCut_le (K : CutSet) : sliceCut U Z K ≤ U :=
  Set.sdiff_subset

theorem sliceCut_anti {K L : CutSet} (h : K ≤ L) : sliceCut U Z L ≤ sliceCut U Z K :=
  Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left h)

theorem sliceCut_mono {U V : Opens X} (h : U ≤ V) (K : CutSet) :
    sliceCut U Z K ≤ sliceCut V Z K :=
  Set.sdiff_subset_sdiff_left h

/-- The functor that removes members of the sequence from `U`. -/
def sliceFunctor : CutSetᵒᵖ ⥤ OpenFam X where
  obj K := OpenFam.single.obj (sliceCut U Z K.unop)
  map f := OpenFam.single.map (homOfLE (sliceCut_anti U Z (leOfHom f.unop)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusions in `U` of its complements. -/
def sliceTop : sliceFunctor U Z ⟶ (Functor.const CutSetᵒᵖ).obj (OpenFam.single.obj U) where
  app K := OpenFam.single.map (homOfLE (sliceCut_le U Z K.unop))
  naturality _ _ _ := rfl

/-- The complements in `U`, in the sieve that they generate. -/
def sliceSieve : CutSetᵒᵖ ⥤ OpenFam.Sieve (Set.range (sliceCut U Z)) where
  obj K := ⟨sliceCut U Z K.unop, _, ⟨K.unop, rfl⟩, le_rfl⟩
  map f := ⟨sliceCut_anti U Z (leOfHom f.unop)⟩

/-- The complements in `U` are cofinal in the sieve that they generate. -/
theorem isCofinal_sliceSieve : InfinityCat.IsCofinal (nerveMap (sliceSieve U Z)) :=
  Checks.isCofinal_nerveMap_of_isCofiltered.{0, 0} _ fun V =>
    { cone_objs := fun a b =>
        ⟨StructuredArrow.mk (Y := op (⟨a.right.unop.1 ∪ b.right.unop.1,
            a.right.unop.2.inl⟩ : CutSet)) (PLift.up fun y hy => ⟨(a.hom.down hy).1, by
              intro h
              obtain ⟨i, hi, hy'⟩ := Set.mem_iUnion₂.1 h
              rcases Finset.mem_union.1 hi with hi | hi
              · exact (a.hom.down hy).2 (Set.mem_iUnion₂.2 ⟨i, hi, hy'⟩)
              · exact (b.hom.down hy).2 (Set.mem_iUnion₂.2 ⟨i, hi, hy'⟩)⟩),
          StructuredArrow.homMk (homOfLE Finset.subset_union_left).op (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE Finset.subset_union_right).op (Subsingleton.elim _ _),
          trivial⟩
      cone_maps := fun a _ _ _ => ⟨a, 𝟙 a, congrArg (𝟙 a ≫ ·) (StructuredArrow.ext _ _
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))⟩
      nonempty := by
        obtain ⟨_, ⟨K, rfl⟩, h⟩ := V.exists_le
        exact ⟨StructuredArrow.mk (Y := op K) (PLift.up h)⟩ }

end Cuts

variable {Z : ℕ → Closeds X} {m : ℕ} {s : X → ℕ} {C : SymmetricMonoidalInfinityCategory.{0}}
  {A : nerve (OpenFam X) ⟶ C.total}

/-- A finite set does not meet all members of a sequence of disjoint sets. -/
theorem exists_forall_notMem (hZ : Pairwise (Disjoint on fun i => (Z i : Set X))) (t : Finset X) :
    ∃ i, ∀ y ∈ t, y ∉ Z i := by
  by_contra! h
  choose y hy hy' using h
  have hi : Function.Injective fun i => (⟨y i, hy i⟩ : t) := fun i j hij => by
    by_contra hne
    have e : y i = y j := congrArg Subtype.val hij
    exact Set.disjoint_left.1 (hZ hne) (hy' i) (e ▸ hy' j)
  exact not_injective_infinite_finite _ hi

/-- **The value at an open subset is the colimit of the values at its complements.** -/
theorem exists_isColimitCocone_sliceTop (U : Opens X)
    (hA : IsConstructibleFactorizationAlgebra m s C A) (hZ : Pairwise (Disjoint on fun i => (Z i : Set X))) :
    ∃ (h : nerve CutSetᵒᵖ ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{0}))
      (c : (underlying C.proj : SSet.{0}) _⦋0⦌),
      h ≫ (underlying C.proj).ι = nerveHomotopy (sliceTop U Z) ≫ A ∧
        c.1 = A.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenFam.single.obj U)) ∧
          IsColimitCocone h c := by
  have hin := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying C.proj : SSet.{0}) := quasicategory_fibre C.proj _
  have hS : ∀ W ∈ Set.range (sliceCut U Z), W ≤ U := by
    rintro _ ⟨K, rfl⟩
    exact sliceCut_le U Z K
  obtain ⟨h, c, h₁, h₂, h₃⟩ := hA.2.2.2.1 U _ hS fun t ht => by
    obtain ⟨i, hi⟩ := exists_forall_notMem hZ t
    refine ⟨_, ⟨⟨{i}, Finset.singleton_nonempty i⟩, rfl⟩, fun y hy => ⟨ht hy, fun h => ?_⟩⟩
    obtain ⟨j, hj, hy'⟩ := Set.mem_iUnion₂.1 h
    exact hi y hy (Finset.mem_singleton.1 hj ▸ hy')
  refine ⟨nerveMap (sliceSieve U Z) ▷ Δ[1] ≫ h, c, ?_, h₂,
    ((isCofinal_sliceSieve U Z).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
  rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-! ### Maps of values -/

section Square

variable (Z) {U V : Opens X}

/-- The complements in an open subset. -/
def sliceOpens (U : Opens X) : CutSetᵒᵖ ⥤ Opens X where
  obj K := sliceCut U Z K.unop
  map f := homOfLE (sliceCut_anti U Z (leOfHom f.unop))

/-- An open subset as a cocone over its complements. -/
def sliceCocone (U : Opens X) : Cocone (sliceOpens Z U) where
  pt := U
  ι := { app := fun K => homOfLE (sliceCut_le U Z K.unop) }

/-- Its inclusions are the ones of the families with one member. -/
theorem nerveCocone_sliceCocone (U : Opens X) :
    nerveCocone (sliceCocone Z U) ≫ nerveMap OpenFam.single = nerveHomotopy (sliceTop U Z) :=
  (nerveCocone_comp_nerveMap _ _).trans rfl

/-- The inclusions of the complements in those of a larger open subset. -/
def sliceOpensMap (h : U ≤ V) : sliceOpens Z U ⟶ sliceOpens Z V where
  app K := homOfLE (sliceCut_mono Z h K.unop)

/-- The inclusions of an open subset and of its complements in a larger one. -/
def sliceSquare (h : U ≤ V) : transformationFunctor (sliceCocone Z U).ι ⟶
    transformationFunctor (sliceCocone Z V).ι :=
  Functor.uncurry.map (ComposableArrows.homMk₁ (sliceOpensMap Z h)
    ((Functor.const CutSetᵒᵖ).map (homOfLE h)) rfl)

/-- The cocones of the complements, with the map between them. -/
def sliceCylinder (h : U ≤ V) : (nerve CutSetᵒᵖ ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve (Opens X) :=
  prismMap CutSetᵒᵖ 1 ▷ Δ[1] ≫ nerveHomotopy (sliceSquare Z h)

variable (h : U ≤ V)

/-- It starts at the cocone of the smaller open subset. -/
theorem ι₀_sliceCylinder : ι₀ ≫ sliceCylinder Z h = nerveCocone (sliceCocone Z U) := by
  rw [sliceCylinder, ι₀_comp_assoc, ι₀_nerveHomotopy]
  rfl

/-- It ends at the cocone of the larger open subset. -/
theorem ι₁_sliceCylinder : ι₁ ≫ sliceCylinder Z h = nerveCocone (sliceCocone Z V) := by
  rw [sliceCylinder, ι₁_comp_assoc, ι₁_nerveHomotopy]
  rfl

/-- On the diagrams it is given by the inclusions of the complements. -/
theorem ι₀_whiskerRight_sliceCylinder :
    ι₀ ▷ Δ[1] ≫ sliceCylinder Z h = nerveHomotopy (sliceOpensMap Z h) := by
  have e : (ι₀ : nerve CutSetᵒᵖ ⟶ _) ≫ prismMap _ 1 = nerveMap (Prod.sectR (0 : Fin 2) _) := by
    ext n σ
    rfl
  rw [sliceCylinder, ← comp_whiskerRight_assoc, e, whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-- At the vertices it is the inclusion of the one open subset in the other. -/
theorem ι₁_whiskerRight_sliceCylinder : ι₁ ▷ Δ[1] ≫ sliceCylinder Z h =
    snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge := by
  have e : (ι₁ : nerve CutSetᵒᵖ ⟶ _) ≫ prismMap _ 1 = nerveMap (Prod.sectR (1 : Fin 2) _) := by
    ext n σ
    rfl
  rw [sliceCylinder, ← comp_whiskerRight_assoc, e, whiskerRight_nerveMap_comp_nerveHomotopy]
  exact nerveHomotopy_const_map _

end Square

/-- **A map of values is an equivalence if it is one on all complements.** -/
theorem isInvertibleEdge_of_sliceCut (hA : IsConstructibleFactorizationAlgebra m s C A)
    {U V : Opens X} (h : U ≤ V) (hZ : Pairwise (Disjoint on fun i => (Z i : Set X)))
    (H : ∀ K : CutSet, IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE (sliceCut_mono Z h K))))))) :
    IsInvertibleEdge
      (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) := by
  have hp := C.isSymmetricMonoidal.isCoCartesianFibration
  have hin := hp.1
  have : Quasicategory (underlying C.proj : SSet.{0}) := quasicategory_fibre C.proj _
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve FinPtd.{0}))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  obtain ⟨k₀, c₀, hk₀, hc₀, hl₀⟩ := exists_isColimitCocone_sliceTop U hA hZ
  obtain ⟨k₁, c₁, hk₁, hc₁, hl₁⟩ := exists_isColimitCocone_sliceTop V hA hZ
  let B : nerve (Opens X) ⟶ (underlying C.proj : SSet.{0}) :=
    Subcomplex.lift (nerveMap OpenFam.single ≫ A) (range_le_fibre _ (NFin.pt 1) _ (by
      rw [Category.assoc, hA.2.1.1]
      rfl))
  have hB : B ≫ (underlying C.proj).ι = nerveMap OpenFam.single ≫ A := Subcomplex.lift_ι _ _
  have hE : ∀ {W W' : Opens X} (f : W ⟶ W'), (B.app (op ⦋1⦌) (nerve.edgeMk f).edge).1 =
      A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map f)) := fun f =>
    congrArg (A.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl rfl)
  have e₀ : ι₀ ≫ sliceCylinder Z h ≫ B = k₀ := (cancel_mono (underlying C.proj).ι).1 (by
    rw [← Category.assoc, ι₀_sliceCylinder, Category.assoc, hB, hk₀, ← nerveCocone_sliceCocone,
      Category.assoc])
  have e₁ : ι₁ ≫ sliceCylinder Z h ≫ B = k₁ := (cancel_mono (underlying C.proj).ι).1 (by
    rw [← Category.assoc, ι₁_sliceCylinder, Category.assoc, hB, hk₁, ← nerveCocone_sliceCocone,
      Category.assoc])
  have b₀ : B.app (op ⦋0⦌) (nerveEquiv.symm U) = c₀ := Subtype.ext hc₀.symm
  have b₁ : B.app (op ⦋0⦌) (nerveEquiv.symm V) = c₁ := Subtype.ext hc₁.symm
  subst b₀ b₁
  have key := IsColimitCocone.isInvertibleEdge_of_transformation (sliceCylinder Z h ≫ B)
    (e₀ ▸ hl₀) (e₁ ▸ hl₁) ?_ ((nerve.edgeMk (homOfLE h)).map B) ?_
  · exact isInvertibleEdge_of_edge_eq
      (f := ((nerve.edgeMk (homOfLE h)).map B).map (underlying C.proj).ι) (hE (homOfLE h))
      (key.map _)
  · intro k
    obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
    have hK : SSet.yonedaEquiv (lift (const (nerveEquiv.symm K)) (𝟙 Δ[1]) ≫
        ι₀ ▷ Δ[1] ≫ sliceCylinder Z h ≫ B) =
          B.app (op ⦋1⦌) (nerve.edgeMk ((sliceOpensMap Z h).app K)).edge := by
      rw [← Category.assoc (ι₀ ▷ Δ[1]), ι₀_whiskerRight_sliceCylinder, ← Category.assoc,
        SSet.yonedaEquiv_comp, component_nerveHomotopy]
      rfl
    rw [hK]
    refine hp.isInvertibleEdge_fibre _ (isCoCartesianEdge_of_isEquivalenceEdge hin ?_)
    rw [hE]
    exact (isInvertibleEdge_iff_isEquivalenceEdge _).1 (H K.unop)
  · rw [← Category.assoc, ι₁_whiskerRight_sliceCylinder, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    rfl

end FactorizationHomology
