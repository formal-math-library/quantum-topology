/-
Intersection numbers under multiples, homeomorphisms and changes of orientation.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.MixedLemmas.HalfSolvable.IntersectionNumber
import Canon.TopManifold.OrientationPreserving.Sanity

/-!
# Intersection numbers under changes of the data

Intersection numbers are bilinear, the opposite orientation changes their sign, and
orientation-preserving homeomorphisms keep them.

## Main results

* `MixedLemmas.IsIntersectionNumber.zsmul_left`, `MixedLemmas.IsIntersectionNumber.zsmul_right`,
  `MixedLemmas.IsIntersectionNumber.add_right`
* `MixedLemmas.IsIntersectionNumber.neg_orientation`
* `MixedLemmas.IsIntersectionNumber.map`
-/

open AlgebraicTopology CategoryTheory Manifold.IsHomologyIntersectionForm Set TopManifold

noncomputable section

namespace MixedLemmas

section CapClass

variable {X : Type} [TopologicalSpace X] {p q : ℕ} {μ : singularChain X (p + q)}
  {α : singularCochain X ℤ q} {x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}

/-- A multiple of a cochain has that multiple of the cap class. -/
theorem isCapClass_zsmul (h : IsCapClass μ α x) (n : ℤ) : IsCapClass μ (n • α) (n • x) := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨n • c, map_zsmul _ _ _, fun φ => ?_⟩
  rw [map_zsmul, map_zsmul, hc, map_zsmul, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun σ _ => smul_comm _ _ _

/-- The opposites of a chain and a cochain have the same cap class. -/
theorem isCapClass_neg_neg (h : IsCapClass μ α x) : IsCapClass (-μ) (-α) x := by
  obtain ⟨c, rfl, hc⟩ := h
  refine ⟨c, rfl, fun φ => ?_⟩
  rw [hc, map_neg, map_neg, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, ← Finsupp.sum_neg]
  exact Finsupp.sum_congr fun σ _ => by simp

end CapClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The evaluation of a multiple of a cocycle. -/
theorem singularCocycleEval_zsmul (n : ℤ) {α : singularCochain X ℤ k}
    (hα : α ∈ singularCocyclesB ℤ X ℤ k) (hn : n • α ∈ singularCocyclesB ℤ X ℤ k) (y) :
    singularCocycleEval ℤ k ⟨n • α, hn⟩ y = n * singularCocycleEval ℤ k ⟨α, hα⟩ y := by
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ k y
  rw [singularCocycleEval_homologyπ, singularCocycleEval_homologyπ, map_zsmul, LinearMap.smul_apply,
    smul_eq_mul]

namespace IsIntersectionNumber

variable {o : Orientation (k + k) X} {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)} {m : ℤ}

/-- Multiples of the first class. -/
theorem zsmul_left (h : IsIntersectionNumber o x y m) (n : ℤ) :
    IsIntersectionNumber o (n • x) y (n * m) := by
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  exact ⟨n • x', y', K, μ, n • α, map_zsmul _ _ _, rfl, hK, hμ, hμo, isCapClass_zsmul hcap n,
    singularCocycleEval_zsmul n α.2.2 _ y'⟩

/-- Multiples of the second class. -/
theorem zsmul_right (h : IsIntersectionNumber o x y m) (n : ℤ) :
    IsIntersectionNumber o x (n • y) (n * m) := by
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  exact ⟨x', n • y', K, μ, α, rfl, map_zsmul _ _ _, hK, hμ, hμo, hcap, map_zsmul _ _ _⟩

/-- Sums of second classes. -/
theorem add_right (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k) {y₁ : _} {m₁ : ℤ}
    (h : IsIntersectionNumber o x y m) (h₁ : IsIntersectionNumber o x y₁ m₁) :
    IsIntersectionNumber o x (y + y₁) (m + m₁) := by
  obtain ⟨-, z', -, -, -, -, rfl, -⟩ := id h₁
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  refine ⟨x', y' + z', K, μ, α, rfl, map_add _ _ _, hK, hμ, hμo, hcap, ?_⟩
  rw [map_add, IsIntersectionNumber.eq hX hk h₁ ⟨x', z', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩]

/-- The opposite orientation changes the sign. -/
theorem neg_orientation {o' : Orientation (k + k) X}
    (ho : ∀ p, (o'.toFun p).val = -(o.toFun p).val) (h : IsIntersectionNumber o x y m) :
    IsIntersectionNumber o' x y (-m) := by
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  refine ⟨x', y', K, -μ, -α, rfl, rfl, hK, ?_, fun p hp => ?_, isCapClass_neg_neg hcap, ?_⟩
  · rw [map_neg]
    exact neg_mem hμ
  · rw [ho, ← hμo p hp, ← neg_one_zsmul μ, relChainClass_zsmul (singularChainsIn_mono
      (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hμ), neg_one_zsmul]
  · have := singularCocycleEval_zsmul (-1) α.2.2 (zsmul_mem α.2.2 _) y'
    simpa using this

/-- An orientation-preserving homeomorphism keeps the intersection numbers. -/
theorem map [T2Space X] {o' : Orientation (k + k) Y} (f : X ≃ₜ Y) (hf : o.PreservesOn o' f univ)
    (h : IsIntersectionNumber o x y m) :
    IsIntersectionNumber o'
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (f : C(X, Y)))).hom x)
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (f : C(X, Y)))).hom y) m := by
  obtain ⟨x', y', K, μ, α, rfl, rfl, hK, hμ, hμo, hcap, rfl⟩ := h
  let g : ↥(manifoldInterior (k + k) X) ≃ₜ ↥(manifoldInterior (k + k) Y) :=
    f.subtype fun x => (mem_manifoldInterior_iff_of_isOpenEmbedding f.isOpenEmbedding x).symm
  have hg : MapsTo (g.symm : C(↥(manifoldInterior (k + k) Y), ↥(manifoldInterior (k + k) X)))
      (g '' K)ᶜ Kᶜ := fun q hq hqK => hq ⟨_, hqK, g.apply_symm_apply q⟩
  have hsq : ∀ z, (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (g : C(↥(manifoldInterior (k + k) X), ↥(manifoldInterior (k + k) Y))))).hom
            z) = (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f : C(X, Y)))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom z) := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hgK : ∀ p ∈ Kᶜ, g p ∈ (g '' K)ᶜ := fun p hp hq => hp (g.injective.mem_set_image.1 hq)
  have hinv : singularCochainMap ℤ ℤ k
      (g : C(↥(manifoldInterior (k + k) X), ↥(manifoldInterior (k + k) Y)))
      (relativeCocycleMap ℤ ℤ k _ hg α).1 = α.1 := by
    show singularCochainMap ℤ ℤ k _ (singularCochainMap ℤ ℤ k _ α.1) = _
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, g.symm_comp_toContinuousMap,
      singularCochainMap_id, LinearMap.id_apply]
  refine ⟨_, _, g '' K, singularChainPush (k + k) (g : C(_, _)) μ,
    relativeCocycleMap ℤ ℤ k _ hg α, hsq x', hsq y', hK.image g.continuous, ?_, ?_,
    IsCapClass.map _ (hinv.symm ▸ hcap), ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _ hgK hμ
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hμ
    refine (map_relChainClass (S := {p}ᶜ) (T := {g p}ᶜ)
      (g : C(↥(manifoldInterior (k + k) X), ↥(manifoldInterior (k + k) Y)))
      (fun q hq h => hq (g.injective h)) hp').symm.trans ?_
    refine PreservesOn.map_eq hf isOpen_univ id continuous_id Function.injective_id
      (fun _ => trivial) g g.continuous g.injective (fun _ => rfl) p _ ?_
    rw [hμo p hp]
    exact homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
      (fun y => (o.toFun y).val) p
  · have h1 := singularCohomologyB.kronecker_map (R := ℤ)
      (g : C(↥(manifoldInterior (k + k) X), ↥(manifoldInterior (k + k) Y)))
      (Submodule.Quotient.mk ⟨_, (relativeCocycleMap ℤ ℤ k _ hg α).2.2⟩) y'
    rw [singularCohomologyB.map_mk] at h1
    refine h1.symm.trans (congrArg (fun φ => singularCocycleEval ℤ k φ y') (Subtype.ext ?_))
    exact (coe_singularCocycleMap ℤ ℤ k _ _).trans hinv

end IsIntersectionNumber

end MixedLemmas
