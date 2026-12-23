/-
Intersection numbers of classes of an open piece of a manifold.
-/
import Canon.Knot.Solvable.Statements.IntersectionNumber.Witnesses.NumberChange
import Canon.Lemmas.TopologicalTheories.CG.Piece.TubeCocycle

/-!
# Intersection numbers of classes of an open piece

An orientation-preserving open embedding `f : T → X` keeps the intersection numbers, and the images
of the classes of `T` have intersection number zero with the classes of the complement of `f(T)`.

## Main results

* `MixedLemmas.IsIntersectionNumber.map_isOpenEmbedding`
* `MixedLemmas.IsIntersectionNumber.zero_of_disjoint`
-/

open AlgebraicTopology CategoryTheory Manifold.IsHomologyIntersectionForm Set TopManifold Topology

noncomputable section

namespace MixedLemmas

variable {T X Y : Type} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The value of a cocycle on the image of a class is the value of its pull-back. -/
theorem singularCocycleEval_map (f : C(X, Y)) (φ : singularCocyclesB ℤ Y ℤ k)
    (ψ : singularCocyclesB ℤ X ℤ k)
    (h : (ψ : singularCochain X ℤ k) = singularCochainMap ℤ ℤ k f φ) (y) :
    singularCocycleEval ℤ k φ ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom y) =
        singularCocycleEval ℤ k ψ y := by
  have h1 := singularCohomologyB.kronecker_map (R := ℤ) f (Submodule.Quotient.mk φ) y
  rw [singularCohomologyB.map_mk] at h1
  exact h1.symm.trans (congrArg (fun φ => singularCocycleEval ℤ k φ y)
    (Subtype.ext ((coe_singularCocycleMap ℤ ℤ k f φ).trans h.symm)))

/-- An open embedding restricts to an open embedding of the interiors. -/
theorem exists_isOpenEmbedding_manifoldInterior (n : ℕ) {f : C(T, X)} (hf : IsOpenEmbedding f) :
    ∃ g : C(↥(manifoldInterior n T), ↥(manifoldInterior n X)),
      IsOpenEmbedding g ∧ ∀ p, (g p : X) = f p := by
  let g : C(↥(manifoldInterior n T), ↥(manifoldInterior n X)) :=
    ⟨fun p => ⟨f p, (mem_manifoldInterior_iff_of_isOpenEmbedding hf p.1).2 p.2⟩, by fun_prop⟩
  refine ⟨g, ⟨.of_comp g.continuous continuous_subtype_val (hf.isEmbedding.comp .subtypeVal), ?_⟩,
    fun _ => rfl⟩
  rw [show range g = Subtype.val ⁻¹' range f from Set.ext fun q => ⟨?_, ?_⟩]
  · exact hf.isOpen_range.preimage continuous_subtype_val
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨⟨p, (mem_manifoldInterior_iff_of_isOpenEmbedding hf p).1 (hp ▸ q.2)⟩, Subtype.ext hp⟩

variable [T2Space X] {f : C(T, X)} (hf : IsOpenEmbedding f) {oT : Orientation (k + k) T}
  {o : Orientation (k + k) X} (ho : oT.PreservesOn o f univ)
  {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of T)} {m : ℤ}

include hf ho

/-- The dual cocycle of the image of a class of an open piece. -/
theorem IsIntersectionNumber.exists_dual_map (h : IsIntersectionNumber oT x y m) :
    IsIntersectionNumber o
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom x)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom f)).hom y) m ∧
      ∃ α : relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ (Subtype.val ⁻¹' (range f)ᶜ) k,
        ∀ z, IsIntersectionNumber o
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom f)).hom x)
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom z)
          (singularCocycleEval ℤ k ⟨α.1, α.2.2⟩ z) := by
  have : T2Space T := hf.isEmbedding.t2Space
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  obtain ⟨g, hg, hgf⟩ := exists_isOpenEmbedding_manifoldInterior (k + k) hf
  obtain ⟨φ, hφ, hφK, hφα⟩ := FarTopology.CG.exists_pushedCochain hg hK α.2.2
    (mem_relativeCochains_iff_isVanishingOn.1 α.2.1)
  have hφα' : singularCochainMap ℤ ℤ k g φ = α.1 := funext hφα
  have hφ' : φ ∈ relativeCocycles ℤ ↥(manifoldInterior (k + k) X) ℤ (g '' K)ᶜ k :=
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ⟩
  have hsq : ∀ z, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)).hom z) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom z) := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun h => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom h)).hom z) (ContinuousMap.ext hgf)
  have hgK : ∀ p ∈ Kᶜ, g p ∈ (g '' K)ᶜ := fun p hp hq => hp (hg.injective.mem_set_image.1 hq)
  have key : ∀ z, IsIntersectionNumber o _
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom z)
      (singularCocycleEval ℤ k ⟨φ, hφ⟩ z) := fun z => by
    refine ⟨_, z, g '' K, singularChainPush (k + k) g μ, ⟨φ, hφ'⟩, hsq x', rfl,
      hK.image g.continuous, ?_, ?_, IsCapClass.map g (hφα'.symm ▸ hcap), rfl⟩
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ _ hgK hμ
    · rintro _ ⟨p, hp, rfl⟩
      have hp' := singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hμ
      refine (map_relChainClass (S := {p}ᶜ) (T := {g p}ᶜ) g (fun q hq h => hq (hg.injective h))
        hp').symm.trans ?_
      refine PreservesOn.map_eq ho isOpen_univ id continuous_id Function.injective_id
        (fun _ => trivial) g g.continuous hg.injective hgf p _ ?_
      rw [hμo p hp]
      exact homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
        (fun y => (oT.toFun y).val) p
  refine ⟨?_, ⟨φ, ?_⟩, key⟩
  · have h1 := key ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)).hom y')
    rwa [hsq, singularCocycleEval_map g ⟨φ, hφ⟩ ⟨α.1, α.2.2⟩ hφα'.symm] at h1
  · refine ⟨mem_relativeCochains_iff_isVanishingOn.2 (hφK.mono ?_), hφ⟩
    rintro q hq ⟨p, -, rfl⟩
    exact hq ⟨p, (hgf p).symm⟩

/-- **An orientation-preserving open embedding keeps the intersection numbers.** -/
theorem IsIntersectionNumber.map_isOpenEmbedding (h : IsIntersectionNumber oT x y m) :
    IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom y) m :=
  (h.exists_dual_map hf ho).1

/-- **Classes of disjoint sets have intersection number zero.** -/
theorem IsIntersectionNumber.zero_of_disjoint (h : IsIntersectionNumber oT x y m) {S : Type}
    [TopologicalSpace S] (s : C(S, X)) (hs : ∀ u, s u ∈ manifoldInterior (k + k) X)
    (hsf : ∀ u, s u ∉ range f) (z) :
    IsIntersectionNumber o
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom s)).hom z) 0 := by
  obtain ⟨-, α, hα⟩ := h.exists_dual_map hf ho
  let s' : C(S, ↥(manifoldInterior (k + k) X)) := ⟨fun u => ⟨s u, hs u⟩, by fun_prop⟩
  have h1 := hα ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom s')).hom z)
  rw [singularCocycleEval_map s' ⟨α.1, α.2.2⟩ 0 (funext fun σ =>
    (mem_relativeCochains_iff_forall.1 α.2.1 _ fun t => by
      rw [toMap_singularSimplexMap]
      exact hsf _).symm), ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
    show singularCocycleEval ℤ k (0 : singularCocyclesB ℤ S ℤ k) z = 0 from
      LinearMap.congr_fun (map_zero (singularCocycleKronecker (X := S) (A := ℤ) ℤ k)) z] at h1
  exact h1

end MixedLemmas
