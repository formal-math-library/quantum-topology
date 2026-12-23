/-
A functor with excision that is not the factorization homology of its restriction to the disks.
-/
import Canon.Bridge.Proofs.InfinityCat.LeftKanExtensionInvariant
import Canon.FactorizationHomology.Models.SurfaceMonoidValues
import Canon.FactorizationHomology.SurfaceExcision.Proofs
import Canon.InfinityCat.Models.TypeProductsColimits
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.EqualValues
import Canon.Lemmas.Checks.Proofs.FactorizationHomology.SequenceValues
import Canon.Lemmas.InfinityCat.LeftKanExtensionLegs

/-!
# Excision does not determine a functor beyond the finitary surfaces

The sequences of chains on the components of a surface, with values in the integers modulo two, are
a symmetric monoidal functor on surfaces with the three properties of the excision theorem.  On a
surface with infinitely many components some sequence of chains does not come from finitely many
disks, so the functor is not the factorization homology of its restriction to the disks.

## Main results

* `Checks.BeyondFinitary.exists_not_areNaturallyEquivalentOver`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
open Checks.ComponentsExact Checks.SequenceValues

namespace Checks.BeyondFinitary

variable {s : Bool} {A : Type} [AddCommMonoid A]

/-- A finite disjoint union of planes has finitely many components. -/
theorem finite_planeComponents {D : Surface.{0} s} (h : D.IsDiskUnion false) :
    Finite (ConnectedComponents D.planePoints) := by
  obtain ⟨k, σ, φ, hσ, -, -, hcover⟩ := h
  have key : ∀ τ, τ = ∅ → ∀ (ψ : Surface.disk.{0} s τ ⟶ D) (x y : D.planePoints),
      x.1 ∈ Set.range (Surface.Hom.toContinuousMap ψ) →
      y.1 ∈ Set.range (Surface.Hom.toContinuousMap ψ) →
        ConnectedComponents.mk x = ConnectedComponents.mk y := by
    rintro _ rfl ψ x y hx hy
    obtain ⟨x, rfl⟩ := mem_range_planePointsMap ψ hx
    obtain ⟨y, rfl⟩ := mem_range_planePointsMap ψ hy
    exact congrArg (Surface.planePointsMap ψ).continuous.connectedComponentsMap
      ((Surface.subsingleton_planeComponents_plane.{0} s).elim (ConnectedComponents.mk x)
        (ConnectedComponents.mk y))
  choose r hr using ConnectedComponents.surjective_coe (α := D.planePoints)
  choose a ha using fun c => Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ (r c).1)
  refine Finite.of_injective a fun c c' hc => ?_
  rw [← hr c, ← hr c']
  exact key _ (Finset.mem_singleton.1 (hσ (a c))) (φ (a c)) _ _ (ha c) (hc ▸ ha c')

/-- The strips have infinitely many components. -/
theorem infinite_components_strips (s : Bool) : Infinite
    (ConnectedComponents ((Surface.plane.{0} s).restrict (Surface.strips s)).planePoints) := by
  by_contra h
  have := not_infinite_iff_finite.1 h
  exact (infinite_planeComponents_strips (s := s) (ZMod 2)).not_finite
    (Finite.of_equiv _ Finsupp.equivFunOnFinite.symm)

/-- The functor of sequences of chains at a chain of morphisms of surfaces. -/
theorem inv_app_sequencesOf {h : sequencesOf A s ≫ TypeProd.proj = (Mfld2Op.{0} s).2} {d : ℕ}
    (x : (nerve (Surface.{0} s)) _⦋d⦌) :
    TypeProd.underlyingIso.inv.app _ ((underlyingMap (sequencesOf A s) h).app _
      ((OperadicNerve.ofNerveUnderlying (U := Surface.forget.{0} s)
        (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.Hom.injective f).app _ x)) =
      (nerveMap (values A s)).app _ x :=
  TypeProd.underlyingIso_inv_app_eq _ _ (congrArg
    (fun φ : nerve (Surface.{0} s) ⟶ nerve TypeProd => φ.app _ x) (ofNerve_comp_sequencesOf A s))

/-- The sequences of chains on the strips are not the colimit of those on the disks in them: a
sequence that meets infinitely many strips does not come from a disjoint union of disks. -/
theorem not_isLeftKanExtendedAt_sequencesOf [Nontrivial A]
    (h : sequencesOf A s ≫ TypeProd.proj = (Mfld2Op.{0} s).2) :
    ¬ IsLeftKanExtendedAt TypeProd.proj (Mfld2Op.{0} s).2 (Disk2Op.{0} s false) (sequencesOf A s)
      (Mfld2Op.vertex ((Surface.plane.{0} s).restrict (Surface.strips s))) := by
  intro hk
  let M := (Surface.plane.{0} s).restrict (Surface.strips s)
  have key := hk.hom_ext_of_nerve TypeProd.underlyingIso h (a := (values A s).obj M) (b := Prop)
    ?_ (f₁ := ↾fun _ => True) (f₂ := ↾fun x : ℕ → Chains A M =>
      (⋃ n, ((x n).support : Set (ConnectedComponents M.planePoints))).Finite) ?_
  · have := infinite_components_strips s
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    let c := Infinite.natEmbedding (ConnectedComponents M.planePoints)
    have h₁ : (⋃ n, ((Finsupp.single (c n) a).support :
        Set (ConnectedComponents M.planePoints))).Finite :=
      (ConcreteCategory.congr_hom key fun n => Finsupp.single (c n) a).mp trivial
    refine Set.infinite_range_of_injective c.injective (h₁.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, by simp [Finsupp.support_single, ha]⟩
  · exact (inv_app_sequencesOf (h := h) (nerveEquiv.symm M)).trans (ComposableArrows.ext₀ rfl)
  · intro ε h₀ h₁ T g hg
    obtain ⟨D, φ, rfl⟩ := OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁
      (fun _ _ f => Surface.Hom.injective f) ε M (congrArg Subtype.val h₀)
    have hD : D.IsDiskUnion false := (vertex_mem_fullSubcomplex_iff _).1
      ((congrArg (· ∈ (Disk2Op.{0} s false).obj (op ⦋0⦌))
        (OperadicNerve.val_δ_one_ofNerveUnderlying_app_mk₁ (U := Surface.forget.{0} s)
          (hC := Surface.continuous_comp.{0} s) (fun _ _ f => Surface.Hom.injective f) φ)).mp h₁)
        (0 : Fin 1)
    have hg' := ((inv_app_sequencesOf (h := h) (ComposableArrows.mk₁ φ)).trans
      (nerveMap_app_mk₁ _ _)).symm.trans hg
    obtain rfl : (values A s).obj D = T := congrArg (fun t : ComposableArrows Type 1 => t.obj 0) hg'
    obtain rfl := mk₁_injective hg'
    have := finite_planeComponents hD
    refine ConcreteCategory.hom_ext _ _ fun y => propext ⟨fun _ => ?_, fun _ => trivial⟩
    refine (Set.finite_range (Surface.planePointsMap φ).continuous.connectedComponentsMap).subset
      (Set.iUnion_subset fun n t ht => ?_)
    classical
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (s := y n) ht)
    exact ⟨c, hc⟩

/-- The sequences of chains are a symmetric monoidal functor on surfaces. -/
theorem isSymMonFunctor_sequencesOf (A : Type) [AddCommMonoid A] (s : Bool) :
    IsSymMonFunctor (Mfld2Op.{0} s).2 TypeProd.proj (sequencesOf A s) :=
  have h := (EqualValues.isSurfaceFactorizationHomologyFunctor_ofMonoid s A).1
  ⟨(Category.assoc _ _ _).trans ((congrArg (Mfld2Op.ofMonoid s A ≫ ·)
    isSymMonFunctor_famSequences.1).trans h.1), fun e he =>
      isSymMonFunctor_famSequences.2 _ (h.2 e he)⟩

/-- **Beyond the finitary surfaces excision does not determine the functor.**  There are an algebra
on the disks, its factorization homology, and another symmetric monoidal functor on surfaces that
has the three properties of the excision theorem for the same algebra, and the two functors are not
equivalent. -/
theorem exists_not_areNaturallyEquivalentOver (s : Bool) :
    ∃ (A : (Disk2Op.{0} s false : SSet.{1}) ⟶ nerve TypeProd)
      (F G : (Mfld2Op.{0} s).1 ⟶ nerve TypeProd),
      IsSurfaceFactorizationHomologyFunctor.{0, 0} s false TypeProd.proj A F ∧
        IsSymMonFunctor (Mfld2Op.{0} s).2 TypeProd.proj G ∧
          Bridge.HasExcisionProperties s TypeProd.proj A G ∧
            ¬ AreNaturallyEquivalentOver TypeProd.proj G F := by
  have hA := EqualValues.isSurfaceFactorizationHomologyFunctor_ofMonoid s (ZMod 2)
  have hP := Bridge.hasExcisionProperties_of_independence hA
    (Bridge.areNaturallyEquivalentOver_preimage_coordinates hA)
  have hG := isSymMonFunctor_sequencesOf (ZMod 2) s
  have hB : IsDiskAlgebra s false TypeProd.proj ((Disk2Op.{0} s false).ι ≫
      sequencesOf (ZMod 2) s) :=
    ⟨TypeProd.isSymmetricMonoidal_proj, by rw [Category.assoc, hG.1], fun e he =>
      isSymMonFunctor_famSequences.2 _ ((isDiskAlgebra_ofMonoid (ZMod 2) false).2.2 e he)⟩
  obtain ⟨F, hF⟩ := (surface_factorizationHomology_excision_proved s TypeProd.proj (fun K hK =>
    have := hK (op ⦋0⦌); TypeProd.isCompatibleWithColimitsOfShape_proj K) _ hB).1
  refine ⟨_, F, _, hF, hG, ⟨hasDiskValues_sequencesOf hP.1, hasProductAlgebras_sequencesOf hP.2.1,
    hasCollarExcision_sequencesOf hP.2.2 hG⟩, fun h => ?_⟩
  exact not_isLeftKanExtendedAt_sequencesOf hG.1
    ((hF.2.1 _ inferInstance).of_areNaturallyEquivalentOver hF.1.1 h.symm_of_nerve)

end Checks.BeyondFinitary
