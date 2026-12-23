import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Level
import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Ran.Sanity

/-!
# Level structures over the Ran space

A map `S → X` has the same graph as its restriction to `S_red`. On the affine line the function
`x (x - 1)` off `{0, 1}` and the function `1 + x` on the formal disc of `0` give a level structure on
the trivial bundle that does not come from a global trivialisation.
-/

namespace AlgebraicGeometry

open CategoryTheory Limits Opposite AlgebraicGeometry.Prestack
open AlgebraicGeometry.AffineScheme

universe u

noncomputable section

variable {X B : Scheme.{u}} {p : X ⟶ B}

theorem isClosedImmersion_fromReduction (S : AffineScheme.{u}) :
    IsClosedImmersion (forgetToScheme.map (fromReduction.app S)) := by
  have h : IsClosedImmersion (Spec.map (CommRingCat.toReduction.app
      (equivCommRingCat.functor.obj S).unop)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have h₂ : IsIso (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) := inferInstance
  have h₃ : IsClosedImmersion (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S))
    h h₃

theorem surjective_fromReduction (S : AffineScheme.{u}) :
    Function.Surjective (forgetToScheme.map (fromReduction.app S)) := by
  have h : Function.Surjective (Spec.map (CommRingCat.toReduction.app
      (equivCommRingCat.functor.obj S).unop)) :=
    (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical le_rfl).2
  have h₂ : IsIso (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) := inferInstance
  have h₃ : Function.Surjective (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)) :=
    (forgetToScheme.map (equivCommRingCat.unitIso.inv.app S)).surjective
  intro y
  obtain ⟨z, rfl⟩ := h₃ y
  obtain ⟨w, rfl⟩ := h z
  exact ⟨w, Scheme.Hom.comp_apply _ _ _⟩

/-- For `p` separated the union of the graphs of the members of `x` is closed. -/
theorem coe_ranClosedGraph [IsSeparated p] {S : AffineOver B} (x : (ran p).obj (op S)) :
    (ranClosedGraph x : Set ↥(pullback S.hom p)) = ⋃ a ∈ x.1, Set.range (redGraph a) := by
  refine (x.2.1.isClosed_biUnion fun a _ => ?_).closure_eq
  have : IsClosedImmersion (redGraph a ≫ pullback.fst _ p) := by
    rw [redGraph, pullback.lift_fst]
    exact isClosedImmersion_fromReduction S.left
  have := IsClosedImmersion.of_comp (redGraph a) (pullback.fst _ p)
  exact (redGraph a).isClosedEmbedding.isClosed_range

/-- The restriction to `S_red` of a map `S → X`. -/
def redPoint {S : AffineOver B} (a : (pointsOver p).obj (op S)) : (redPointsOver p).obj (op S) :=
  ⟨forgetToScheme.map (fromReduction.app S.left) ≫ a.1, by rw [Category.assoc, a.2]⟩

/-- The point of the Ran space given by a finite set of maps `S → X`. -/
def redRan {S : AffineOver B} (x : (ranPoints p).obj (op S)) : (ran p).obj (op S) :=
  ⟨redPoint '' x.1, x.2.1.image _, x.2.2.image _⟩

/-- A map `S → X` has the same graph as its restriction to `S_red`. -/
theorem range_redGraph_redPoint {S : AffineOver B} (a : (pointsOver p).obj (op S)) :
    Set.range (redGraph (redPoint a)) = Set.range (ranGraph a) := by
  have h : redGraph (redPoint a) = forgetToScheme.map (fromReduction.app S.left) ≫ ranGraph a := by
    apply pullback.hom_ext
    · rw [Category.assoc, redGraph, ranGraph, pullback.lift_fst, pullback.lift_fst]
      exact (Category.comp_id _).symm
    · rw [Category.assoc, redGraph, ranGraph, pullback.lift_snd, pullback.lift_snd]
      rfl
  rw [h]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := surjective_fromReduction S.left t
    exact ⟨t, Scheme.Hom.comp_apply _ _ _⟩

/-- Off the graphs of maps `S → X` the two versions of the Ran space agree: the bundles with a
trivialisation there are the points of `RanGrassmannian`. -/
theorem ranOpenComplement_redRan {S : AffineOver B} (x : (ranPoints p).obj (op S)) :
    ranOpenComplement (redRan x) = ratDomain x := by
  refine TopologicalSpace.Opens.ext (congrArg (fun s => (closure s)ᶜ) ?_)
  change ⋃ a ∈ redPoint '' x.1, Set.range (redGraph a) = _
  rw [Set.biUnion_image]
  simp only [range_redGraph_redPoint]

/-- Over every point `(z, x)` of `Z^⊆` lies the trivial bundle with its unit section, on the formal
disc of `z` and off the graph of `x`. In particular this holds if `z` and `x` come from maps `S → X`
that agree on `S_red` but differ on `S`. -/
def DeRhamLevelGrassmannian.unit [IsSeparated p] (𝒢 : Over X) [GrpObj 𝒢] [Flat 𝒢.hom]
    [LocallyOfFinitePresentation 𝒢.hom] {Z : (AffineOver B)ᵒᵖ ⥤ Type u} (f : Z ⟶ ran p)
    {S : AffineOver B} (q : (ranSubsetPairOver p f).toFunctor.obj (op S)) :
    DeRhamLevelGrassmannian p 𝒢 f S where
  pt := q
  torsor := Scheme.Torsor.trivial 𝒢 (Over.mk (pullback.snd S.hom p))
  triv := (ranOpenComplement q.1.2).ι ≫
    Scheme.Torsor.unitSection 𝒢 (Over.mk (pullback.snd S.hom p))
  triv_proj := by
    rw [Category.assoc, Scheme.Torsor.unitSection_proj]
    exact Category.comp_id _
  level :=
    { triv V _ v _ := v ≫ Scheme.Torsor.unitSection 𝒢 (Over.mk (pullback.snd S.hom p))
      triv_proj V _ v _ := by
        rw [Category.assoc, Scheme.Torsor.unitSection_proj]
        exact Category.comp_id _
      comp_triv w v _ _ := (Category.assoc _ _ _).symm }

namespace RanGrassmannianModel

/-- The graph of `0` lies in the open subset of the affine line where `1 + x` is invertible. -/
theorem ranClosedGraph_zero_subset :
    (ranClosedGraph (redRan ranZero) : Set ↥(pullback testS.hom affineLine)) ⊆
      Set.range onePlusOpen.ι := by
  rw [coe_ranClosedGraph, Scheme.Opens.range_ι]
  intro y hy
  obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := Set.mem_iUnion₂.1 hy
  rw [range_redGraph_redPoint, Set.mem_singleton_iff.1 ha] at hy
  obtain ⟨s, rfl⟩ := hy
  by_contra h
  have h₀ := mem_asIdeal_ranGraph 0 s
  have h₁ := Ideal.sub_mem _ (mem_asIdeal_of_not_mem_basicOpen _ h) h₀
  rw [map_zero, sub_zero, add_sub_cancel_left] at h₁
  exact ((pullback.snd testS.hom affineLine) (ranGraph (pointAt 0) s)).isPrime.ne_top
    ((Ideal.eq_top_iff_one _).2 h₁)

/-- On the affine line over `ℚ`: the trivial `𝔾_m`-bundle with the trivialisation `x (x - 1)` off
`{0, 1}` and the trivialisation `1 + x` on the formal disc of `0`. -/
def levelPair : DeRhamLevelGrassmannian affineLine gmA1 (𝟙 (ran affineLine)) testS where
  pt := ⟨(redRan ranZero, redRan ranPair),
    Set.image_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))⟩
  torsor := trivialGm
  triv := gmSection (ranOpenComplement (redRan ranPair)).ι
    (isUnit_of_le_basicOpen _ ((ranOpenComplement_redRan ranPair).le.trans ratDomain_pair_le)).unit
  triv_proj := gmSection_proj _ _
  level :=
    { triv V _ v hv := IsOpenImmersion.lift onePlusOpen.ι v (hv.trans ranClosedGraph_zero_subset) ≫
        gmSection onePlusOpen.ι (isUnit_of_le_basicOpen onePlusOpen le_rfl).unit
      triv_proj V _ v hv := by
        rw [Category.assoc, gmSection_proj, IsOpenImmersion.lift_fac]
      comp_triv w v hv hw := by
        rw [← Category.assoc]
        congr 1
        rw [← cancel_mono onePlusOpen.ι, Category.assoc, IsOpenImmersion.lift_fac,
          IsOpenImmersion.lift_fac] }

end RanGrassmannianModel

end

end AlgebraicGeometry
