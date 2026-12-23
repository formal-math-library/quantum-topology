/-
Continuity of functions on compactly generated products.
-/
import Canon.Lemmas.Topology.CompactlyGeneratedProd
import Canon.Topology.Category.CompactlyGenerated.PointedSmash

/-!
# Continuity on compactly generated products

`Topology.KContinuous` is continuity on all compact Hausdorff test spaces, that is, continuity for
the compactly generated topology of the domain.  For functions of two variables it is continuity on
the compactly generated product.

## Main statements

* `isGeneratedBy_prod_compact`: the product of a compactly generated space with a compact Hausdorff
  space is compactly generated.
* `continuous_kify_prod`: continuity on `k(T) × L`, `L` compact Hausdorff, may be tested on `K × L`
  for the compact Hausdorff spaces `K` over `T`.
* `kContinuous_quot_prod`: compactly generated products preserve quotient maps.
* `continuousOn_of_kContinuous`: a function that is continuous over a closed subspace.
-/

universe u

open KTop Topology

namespace ComplementaryLemmas.OrthogonalSmash

/-- The product of a compactly generated space with a compact Hausdorff space is compactly
generated. -/
theorem isGeneratedBy_prod_compact (T : Type u) (L : Type) [TopologicalSpace T]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] [IsGeneratedBy KTest.{u} T] :
    IsGeneratedBy KTest.{u} (T × L) := by
  have : CompactlyGeneratedSpace T := (KTop.isGeneratedBy_iff T).1 inferInstance
  have : IsGeneratedBy KTest.{u} (T × ULift.{u} L) :=
    (KTop.isGeneratedBy_iff _).2 compactlyGeneratedSpace_prod_of_compactSpace
  exact ((Homeomorph.refl T).prodCongr (Homeomorph.ulift (X := L))).isQuotientMap.isGeneratedBy

/-- A map on `T × L`, `L` compact Hausdorff, that is continuous on `K × L` for every compact
Hausdorff space `K` over `T` is continuous from `k(T) × L` to the compactly generated target. -/
theorem continuous_kify_prod {T T' : Type u} {L : Type} [TopologicalSpace T] [TopologicalSpace T']
    [TopologicalSpace L] [CompactSpace L] [T2Space L] {g : T × L → T'}
    (hg : ∀ (K : CompHaus.{u}) (f : C(K, T)), Continuous fun p : K × L => g (f p.1, p.2)) :
    Continuous fun p : WithGeneratedByTopology KTest.{u} T × L =>
      (toK (g (fromK p.1, p.2)) : WithGeneratedByTopology KTest.{u} T') := by
  have := isGeneratedBy_prod_compact (WithGeneratedByTopology KTest.{u} T) L
  refine (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u})
    fun p : WithGeneratedByTopology KTest.{u} T × L => g (fromK p.1, p.2)).2
      ((IsGeneratedBy.continuous_iff KTest.{u} _).2 fun K f => ?_)
  exact (hg K ⟨fun z => fromK (f z).1, WithGeneratedByTopology.continuous_equiv.comp
    f.continuous.fst⟩).comp (continuous_id.prodMk f.continuous.snd)

/-- Compactly generated products preserve quotient maps: a function of two variables in quotients of
compactly generated spaces is continuous on the compactly generated product once it is so before the
quotients are taken. -/
theorem kContinuous_quot_prod {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace Z] [IsGeneratedBy KTest.{u} S] [IsGeneratedBy KTest.{u} T]
    {r : S → S → Prop} {s : T → T → Prop} {f : Quot r × Quot s → Z}
    (hf : KContinuous.{u} fun p : S × T => f (Quot.mk r p.1, Quot.mk s p.2)) :
    KContinuous.{u} f := by
  have h1 : Continuous fun x : Pr (GeneratedByTopCat.of (Quot r)) (GeneratedByTopCat.of (Quot s)) =>
      toK (T := Z) (f (fromP x)) := by
    refine KTopStar.tensorQuot (GeneratedByTopCat.of (X := KTest.{u}) (Quot r))
      (GeneratedByTopCat.of T) (kify Z) s (fun x => toK (T := Z) (f (fromP x))) ?_
    have h2 : Continuous fun x : Pr (GeneratedByTopCat.of (X := KTest.{u}) T)
        (GeneratedByTopCat.of (Quot r)) =>
          toK (T := Z) (f ((fromP x).2, Quot.mk s (fromP x).1)) := by
      refine KTopStar.tensorQuot (GeneratedByTopCat.of (X := KTest.{u}) T)
        (GeneratedByTopCat.of S) (kify Z) r
          (fun x => toK (T := Z) (f ((fromP x).2, Quot.mk s (fromP x).1))) ?_
      exact continuous_toK_comp (A := Pr (GeneratedByTopCat.of (X := KTest.{u}) T)
        (GeneratedByTopCat.of S)) _ (continuous_comp_fromK
          (fun p : T × S => f (Quot.mk r p.2, Quot.mk s p.1))
            (hf.comp continuous_swap.continuousGeneratedBy))
    exact h2.comp (plift (psnd _ _) (pfst _ _)).hom.hom.continuous
  intro K g
  exact (WithGeneratedByTopology.continuous_from_iff (X := KTest.{u}) (Y := Quot r × Quot s)
    (fun x => f (fromK x))).1 ((WithGeneratedByTopology.continuous_equiv (X := KTest.{u})
      (Y := Z)).comp h1) g

/-- A function whose restriction to a closed subspace is continuous on compact Hausdorff test
spaces is continuous on the part of each test space that lies over the subspace. -/
theorem continuousOn_of_kContinuous {P Q W : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace W] {i : P → Q} (hi : IsClosedEmbedding i) {h : Q → W}
    (hh : KContinuous.{u} fun x => h (i x)) (K : CompHaus.{u}) (f : C(K, Q)) :
    ContinuousOn (fun x => h (f x)) (f ⁻¹' Set.range i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace (f ⁻¹' Set.range i) :=
    isCompact_iff_compactSpace.1 (hi.isClosed_range.preimage f.continuous).isCompact
  choose s hs using fun x : f ⁻¹' Set.range i => x.2
  have hsc : Continuous s := hi.isEmbedding.continuous_iff.2 (by
    rw [show i ∘ s = fun x : f ⁻¹' Set.range i => f x from funext hs]
    exact f.continuous.comp continuous_subtype_val)
  exact (hh (i := CompHaus.of (f ⁻¹' Set.range i)) ⟨s, hsc⟩).congr fun x => congrArg h (hs x)

end ComplementaryLemmas.OrthogonalSmash
