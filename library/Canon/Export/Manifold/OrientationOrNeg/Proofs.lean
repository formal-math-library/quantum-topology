/-
Proof that homeomorphisms of connected closed oriented three-manifolds preserve or reverse
orientation.
-/
import Canon.Export.Manifold.OrientationOrNeg.Statements
import Canon.Lemmas.Export.LocalDegreePreserves
import Canon.Lemmas.Export.LocalDegreeFundamental
import Canon.Lemmas.Export.LocalDegreeAbsolute
import Canon.Lemmas.TopManifold.Closed

/-!
# Preserving or reversing orientation: proof

One point decides, and the fundamental class is detected by the points.
-/

universe u

namespace Export.Manifold

open AlgebraicTopology CategoryTheory Set Topology TopManifold

/-- A homeomorphism of connected closed oriented three-manifolds preserves orientation or
reverses it, not both, and this is read off its effect on the fundamental classes.

Route: departs from the older theorem
`Canon.isTopologicallyOrientationPreserving_or_neg_of_homeomorph`, on smooth manifolds: here
directly in local homology. At one point exactly one orientation of the target is matched
(`Export.matches_or_neg`), and one point decides (`Export.matches_of_preconnectedSpace`).
Existence, uniqueness and naturality of fundamental classes are `Export.exists_class_univ`,
`Export.class_univ_unique`, `Export.map_class_univ_iff` and `Export.toAlong_natural`. -/
theorem preservesOrientation_or_neg_of_homeomorph_proved {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] (hM : TopManifold.IsClosedManifold 3 M)
    (hN : TopManifold.IsClosedManifold 3 N) [ConnectedSpace M] [ConnectedSpace N]
    (o : TopManifold.ROrientation ℤ 3 M) (o' : TopManifold.ROrientation ℤ 3 N) (h : M ≃ₜ N) :
    Xor' (∀ x, PreservesOrientationAt o o' h x)
        (∀ x, PreservesOrientationAt o (reverseOrientation o') h x) ∧
      (∃! z, IsFundamentalClass o z) ∧ (∃! z', IsFundamentalClass o' z') ∧
      ∀ z z', IsFundamentalClass o z → IsFundamentalClass o' z' →
        ((∀ x, PreservesOrientationAt o o' h x) ↔
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = z') ∧
        ((∀ x, PreservesOrientationAt o (reverseOrientation o') h x) ↔
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = -z') ∧
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = z' ∨
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
            (TopCat.ofHom (h : C(M, N)))).hom z = -z') := by
  have := hM.compactSpace
  have := hM.t2Space
  have := hN.compactSpace
  have := hN.t2Space
  have cM := fun x => hM.exists_chart x
  have cN := fun x => hN.exists_chart x
  have he : IsOpenEmbedding ((univ : Set M).domRestrict h) :=
    h.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  -- one point decides
  have spread : ∀ ν : ROrientation ℤ 3 N, ∀ x, PreservesOrientationAt o ν h x →
      ∀ y, PreservesOrientationAt o ν h y := fun ν x hx y => by
    have : PreconnectedSpace ↥(univ : Set M) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_univ
    exact (Export.preservesOrientationAt_iff_matches isOpen_univ he o ν (mem_univ y)).2
      (Export.matches_of_preconnectedSpace cM cN (Export.isLocallyConsistent_toFun o)
        (Export.isLocallyConsistent_toFun ν)
        ((Export.preservesOrientationAt_iff_matches isOpen_univ he o ν (mem_univ x)).1 hx)
        ⟨y, mem_univ y⟩)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨hone, hnot⟩ := Export.matches_or_neg (j := (Subtype.val : ↥(univ : Set M) → M))
    (hj := isOpen_univ.isOpenEmbedding_subtypeVal) (hg := he)
    (μ := fun y => (o.toFun y).val) (μ' := fun y => (o'.toFun y).val) cN
    (fun y => (o.toFun y).span_eq_top) ⟨x₀, mem_univ x₀⟩ (o'.toFun (h x₀)) rfl
  have e₁ := Export.preservesOrientationAt_iff_matches isOpen_univ he o o' (mem_univ x₀)
  have e₂ := Export.preservesOrientationAt_iff_matches isOpen_univ he o (reverseOrientation o')
    (mem_univ x₀)
  have hor : (∀ x, PreservesOrientationAt o o' h x) ∨
      ∀ x, PreservesOrientationAt o (reverseOrientation o') h x :=
    hone.imp (fun k => spread o' x₀ (e₁.2 k)) (fun k => spread _ x₀ (e₂.2 k))
  have hexcl : ¬ ((∀ x, PreservesOrientationAt o o' h x) ∧
      ∀ x, PreservesOrientationAt o (reverseOrientation o') h x) := fun k =>
    hnot ⟨e₁.1 (k.1 x₀), e₂.1 (k.2 x₀)⟩
  -- fundamental classes
  have uniq : ∀ (X : Type u) [TopologicalSpace X], IsClosedManifold 3 X →
      ∀ ν : ROrientation ℤ 3 X, ∃! z, IsFundamentalClass ν z := fun X _ hX ν => by
    have := hX.compactSpace
    have := hX.t2Space
    obtain ⟨w, hw⟩ := Export.exists_class_univ (m := 2) (fun x => hX.exists_chart x)
      (Export.isLocallyConsistent_toFun ν)
    obtain ⟨z, rfl⟩ := (Export.bijective_toAlong 3 X).2 w
    exact ⟨z, (Export.isFundamentalClass_iff_restrict ν z).2 hw, fun z' hz' =>
      (Export.bijective_toAlong 3 X).1 (Export.class_univ_unique (fun x => hX.exists_chart x)
        fun x => ((Export.isFundamentalClass_iff_restrict ν z').1 hz' x).trans (hw x).symm)⟩
  have hm : MapsTo (h : C(M, N)) (univ : Set M)ᶜ (univ : Set N)ᶜ :=
    fun y hy => absurd (mem_univ y) hy
  -- preservation everywhere is the equation of fundamental classes
  have fund : ∀ (ν : ROrientation ℤ 3 N) (z z'), IsFundamentalClass o z →
      IsFundamentalClass ν z' → ((∀ x, PreservesOrientationAt o ν h x) ↔
        (((singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
          (TopCat.ofHom (h : C(M, N)))).hom z = z') := fun ν z z' hz hz' => by
    have k := Export.map_class_univ_iff cN (h : C(M, N)) h.injective h.surjective hm
      ((Export.isFundamentalClass_iff_restrict o z).1 hz)
      ((Export.isFundamentalClass_iff_restrict ν z').1 hz')
    rw [Export.toAlong_natural (h : C(M, N)) hm z] at k
    refine Iff.trans (forall_congr' fun x => ?_)
      (k.trans (Export.bijective_toAlong 3 N).1.eq_iff)
    refine (Export.preservesOrientationAt_iff_matches isOpen_univ he o ν (mem_univ x)).trans ?_
    constructor
    · rintro ⟨α, h₁, h₂⟩
      refine Eq.trans ?_ h₂
      refine (congrArg (homologyAlong.map ℤ (h : C(M, N)) h.continuous h.injective x 3).hom
        h₁.symm).trans ?_
      exact homologyAlong.map_map ℤ Subtype.val continuous_subtype_val Subtype.val_injective h
        h.continuous h.injective ⟨x, mem_univ x⟩ 3 α
    · intro hx
      obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ (Subtype.val : ↥(univ : Set M) → M)
        isOpen_univ.isOpenEmbedding_subtypeVal ⟨x, mem_univ x⟩ 3).2 (o.toFun x).val
      refine ⟨α, hα, Eq.trans ?_ hx⟩
      refine Eq.trans ?_ (congrArg (homologyAlong.map ℤ (h : C(M, N)) h.continuous h.injective x
        3).hom hα)
      exact (homologyAlong.map_map ℤ Subtype.val continuous_subtype_val Subtype.val_injective h
        h.continuous h.injective ⟨x, mem_univ x⟩ 3 α).symm
  have hneg : ∀ z', IsFundamentalClass o' z' → IsFundamentalClass (reverseOrientation o') (-z') :=
    fun z' hz' => (Export.isFundamentalClass_iff_restrict _ _).2 fun x => by
      erw [map_neg, map_neg, (Export.isFundamentalClass_iff_restrict o' z').1 hz' x]
      rfl
  refine ⟨?_, uniq M hM o, uniq N hN o', fun z z' hz hz' => ?_⟩
  · exact hor.elim (fun k => Or.inl ⟨k, fun k' => hexcl ⟨k, k'⟩⟩)
      (fun k => Or.inr ⟨k, fun k' => hexcl ⟨k', k⟩⟩)
  · have p := fund o' z z' hz hz'
    have q := fund (reverseOrientation o') z (-z') hz (hneg z' hz')
    exact ⟨p, q, hor.imp p.1 q.1⟩

end Export.Manifold
