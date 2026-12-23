/-
Squares of relative classes of two solutions glued along solid tori.
-/
import Canon.Bridge.Proofs.Knot.Solvable.BoundaryClass
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.Topology.DeformsInto
import Canon.TopManifold.Spin

/-!
# Cup squares on two spin manifolds glued along solid tori

Let `W` be the union of compact spin 4-manifolds `W₁` and `W₂` which meet in a solid torus of
their boundaries, `B` the union of the two boundaries.  A relative class of degree two of
`(W, ∂W)` restricts to zero on `(B, ∂W)`: by excision this is a class of `M₁ = ∂W₁` relative to the
complement of the solid torus, it dies in `M₁` and the first cohomology of the complement comes
from `M₁`.  So the class comes from `(W, B)`, where its square is detected in the two pieces.

Route: collars of the two boundaries make `B` a deformation retract of an open set, so excision
splits the cohomology of `(W, B)` between the pieces; no intersection form is used.

## Main results

* `AlgebraicTopology.exists_cocycle_sub_mem_oneCoboundaries`: a map bijective on first integral
  homology is surjective on first cohomology with coefficients modulo two.
* `AlgebraicTopology.relativeCohomology.eq_zero_of_map_eq_zero`: classes are detected in pieces.
* `TopManifold.cochainCup_self_mem_relativeCoboundaries_of_splice`: the squares vanish.
-/

open Set Function Topology CategoryTheory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

open _root_.SingularSimplex

/-- **A map bijective on first integral homology is surjective on first cohomology modulo
two.** -/
theorem exists_cocycle_sub_mem_oneCoboundaries {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    (hf : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)))
    {r : singularCochain X (ZMod 2) 1} (hr : r ∈ singularCocyclesB (ZMod 2) X (ZMod 2) 1) :
    ∃ θ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1,
      singularCochainMap (ZMod 2) (ZMod 2) 1 f θ - r ∈
        singularCoboundariesB (ZMod 2) X (ZMod 2) 1 := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  have := (NatIso.isIso_map_iff (intCoefficientIso 1) (TopCat.ofHom f)).2 this
  have hb := ConcreteCategory.bijective_of_isIso
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f))
  -- cycles of `Y` come from cycles of `X`
  have hsurj : ∀ z : relativeCycles Y (∅ : Set Y) 1, ∃ a w,
      singularChainBoundary X 1 a = 0 ∧
      singularChainBoundary Y 2 w = (z : singularChain Y 1) - singularChainPush 1 f a := by
    intro z
    have hz : singularChainBoundary Y 1 z.1 = 0 :=
      eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set Y))) z.2 z.2
    obtain ⟨x, hx⟩ := hb.2 (chainClass Y 1 z.1)
    obtain ⟨a, ha, rfl⟩ := exists_chainClass_eq x
    rw [map_chainClass f ha] at hx
    have hfa : singularChainBoundary Y 1 (singularChainPush 1 f a) = 0 := by
      rw [singularChainBoundary_singularChainPush, ha, map_zero]
    obtain ⟨w, hw⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero
      (z := z.1 - singularChainPush 1 f a) (by rw [map_sub, hz, hfa, sub_zero])
      (by rw [chainClass_sub hz hfa, ← hx, sub_self])
    exact ⟨a, w, ha, hw⟩
  -- the value of the cocycle on a cycle of `X` depends only on the class of its image
  have hwell : ∀ a w, singularChainBoundary X 1 a = 0 →
      singularChainBoundary Y 2 w = singularChainPush 1 f a →
      Finsupp.linearCombination ℤ r a = 0 := by
    intro a w ha hw
    obtain ⟨v, hv⟩ := exists_singularChainBoundary_eq_of_chainClass_eq_zero ha
      (hb.1 (((map_chainClass f ha).trans
        (by rw [← hw, chainClass_singularChainBoundary])).trans (map_zero _).symm))
    rw [← hv, ← linearCombination_singularCoboundary_eq (R := ZMod 2),
      show singularCoboundary (ZMod 2) X (ZMod 2) 1 r = 0 from hr]
    rw [Finsupp.linearCombination_zero, LinearMap.zero_apply]
  choose a w ha hw using hsurj
  have hadd : ∀ z z', Finsupp.linearCombination ℤ r (a (z + z')) =
      Finsupp.linearCombination ℤ r (a z) + Finsupp.linearCombination ℤ r (a z') := by
    intro z z'
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine hwell _ (w z + w z' - w (z + z'))
      (by simp only [map_sub, map_add, ha, add_zero, sub_zero]) ?_
    simp only [map_sub, map_add, hw, Submodule.coe_add]
    abel
  let l : relativeCycles Y (∅ : Set Y) 1 →ₗ[ℤ] ZMod 2 :=
    (AddMonoidHom.mk' (fun z => Finsupp.linearCombination ℤ r (a z)) hadd).toIntLinearMap
  have hlB : ∀ (v : singularChain Y 2) (z : relativeCycles Y (∅ : Set Y) 1),
      (z : singularChain Y 1) = singularChainBoundary Y 2 v → l z = 0 := by
    intro v z hz
    exact hwell _ (v - w z) (ha z) (by rw [map_sub, hw, ← hz, sub_sub_cancel])
  obtain ⟨θ, hθ, hθl⟩ := exists_mem_relativeCocycles_eq_int l
    (fun z hz => hlB 0 z (by
      rw [map_zero, eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set Y))) hz hz])) hlB
  have hθ2 : θ ∈ singularCocyclesB (ZMod 2) Y (ZMod 2) 1 :=
    (singularCocycles_one_eq (ZMod 2) Y (ZMod 2)).ge
      ((SingularCochain.mem_oneCocyclesSubmodule (ZMod 2)).2
        ((SingularCochain.mem_oneCocyclesSubmodule ℤ).1
          ((singularCocycles_one_eq ℤ Y (ZMod 2)).le hθ.2)))
  refine ⟨θ, hθ2, ?_⟩
  set d := singularCochainMap (ZMod 2) (ZMod 2) 1 f θ - r
  have hd : d ∈ SingularCochain.oneCocycles X (ZMod 2) := by
    refine (SingularCochain.mem_oneCocyclesSubmodule (ZMod 2)).1
      ((singularCocycles_one_eq (ZMod 2) X (ZMod 2)).le (LinearMap.mem_ker.2 ?_))
    rw [map_sub, ← singularCochainMap_singularCoboundary,
      show singularCoboundary (ZMod 2) Y (ZMod 2) 1 θ = 0 from hθ2,
      show singularCoboundary (ZMod 2) X (ZMod 2) 1 r = 0 from hr, map_zero, sub_zero]
  refine (singularCoboundaries_one_eq (ZMod 2) X (ZMod 2)).ge
    ((SingularCochain.mem_oneCoboundariesSubmodule (ZMod 2)).2
      (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨d, hd⟩ fun x γ => ?_))
  have hγ : singularChainBoundary X 1 (Finsupp.single (ofPath γ) 1) = 0 := by
    rw [singularChainBoundary_single_succ, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    simp
  have hfγ : singularChainBoundary Y 1 (singularChainPush 1 f (Finsupp.single (ofPath γ) 1)) = 0 :=
    by rw [singularChainBoundary_singularChainPush, hγ, map_zero]
  let z : relativeCycles Y (∅ : Set Y) 1 := ⟨_, mem_relativeCycles.2 (by
    rw [hfγ]; exact Submodule.zero_mem _)⟩
  have h1 := hθl z
  have h2 : Finsupp.linearCombination ℤ r (a z - Finsupp.single (ofPath γ) 1) = 0 := by
    refine hwell _ (-w z) (by rw [map_sub, ha, hγ, sub_zero]) ?_
    rw [map_neg, map_sub, hw]
    abel
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_single, one_smul] at h2
  show singularCochainMap (ZMod 2) (ZMod 2) 1 f θ (ofPath γ) - r (ofPath γ) = 0
  rw [sub_eq_zero, singularCochainMap_apply_eq_linearCombination, h1]
  exact h2

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
  {A : Type} [AddCommGroup A] [Module R A]

/-- The product of a relative coboundary and a relative cocycle is a relative coboundary. -/
private theorem cochainCupAux_mem_relativeCoboundaries_left {B C : Type} [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] {S : Set X} (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCoboundaries R X A S p) (hψ : ψ ∈ relativeCocycles R X B S q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ relativeCoboundaries R X C S N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left m hφ hψ
  rw [mem_relativeCoboundaries_iff]
  exact ⟨θ, hθ.1, h⟩

/-- The product of a relative cocycle and a relative coboundary is a relative coboundary. -/
private theorem cochainCupAux_mem_relativeCoboundaries_right {B C : Type} [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] {S : Set X} (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} {ψ : singularCochain X B q}
    (hφ : φ ∈ relativeCocycles R X A S p) (hψ : ψ ∈ relativeCoboundaries R X B S q) (N : ℕ)
    (hN : N = p + q) : cochainCupAux m p q N φ ψ ∈ relativeCoboundaries R X C S N := by
  subst hN
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right m hφ hψ
  rw [mem_relativeCoboundaries_iff]
  exact ⟨θ, hθ.1, h⟩

/-- The cohomology of a set relative to a set into which it deforms vanishes. -/
theorem relativeCohomology.subsingleton_of_deformsInto {Q T : Set X} (h : DeformsInto Q T)
    (k : ℕ) : Subsingleton (relativeCohomology R ↥Q A (Subtype.val ⁻¹' T) k) := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  exact relativeCohomology.subsingleton_of_homotopy R A k ⟨fun p => ⟨H p, hQ p⟩, by fun_prop⟩
    (fun x => Subtype.ext (h0 x))
    (fun t x hx => show H (t, x) ∈ T from (hT t x hx).symm ▸ hx) h1

/-- If `Q` deforms into its subset `T`, the classes of `(X, Q)` and of `(X, T)` correspond. -/
theorem relativeCohomology.bijective_map_id_of_deformsInto {Q T : Set X} (h : DeformsInto Q T)
    (n : ℕ) (hid : MapsTo (ContinuousMap.id X) T Q) :
    Bijective (relativeCohomology.map R A n (ContinuousMap.id X) hid) :=
  relativeCohomology.bijective_map_id_of_subsingleton R A
    (relativeCohomology.subsingleton_of_deformsInto h) n hid

/-- **Classes are detected in two pieces.**  The open sets `U₁` and `U₂` cover the space and meet
in `N`, outside `N` they consist of interior points of the ranges of two embedded pieces.  A class
relative to `N` which dies in both pieces is zero. -/
theorem relativeCohomology.eq_zero_of_map_eq_zero {X₁ X₂ : Type} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {U₁ U₂ N : Set X} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : U₁ ∪ U₂ = univ) (hN : U₁ ∩ U₂ = N) {e₁ : C(X₁, X)} {e₂ : C(X₂, X)}
    (he₁ : IsEmbedding e₁) (he₂ : IsEmbedding e₂) (he₁U : range e₁ ⊆ U₁)
    (he₂U : range e₂ ⊆ U₂) (hint₁ : U₁ ⊆ interior (range e₁) ∪ N)
    (hint₂ : U₂ ⊆ interior (range e₂) ∪ N) {n : ℕ} (c : relativeCohomology R X A N n)
    (h₁ : relativeCohomology.map R A n e₁ (mapsTo_preimage e₁ N) c = 0)
    (h₂ : relativeCohomology.map R A n e₂ (mapsTo_preimage e₂ N) c = 0) : c = 0 := by
  have piece : ∀ {Y : Type} [TopologicalSpace Y] {U : Set X} (e : C(Y, X)), IsOpen U → N ⊆ U →
      IsOpen N → IsEmbedding e → range e ⊆ U → U ⊆ interior (range e) ∪ N →
      relativeCohomology.map R A n e (mapsTo_preimage e N) c = 0 →
      relativeCohomology.map R A n ((ContinuousMap.id X).restrict U)
        (S := Subtype.val ⁻¹' N) (T := N) (fun x hx => hx) c = 0 := by
    intro Y _ U e hU hNU hNo he heU hint h
    let e' : C(Y, U) := ⟨codRestrict e U fun y => heU (mem_range_self y), by fun_prop⟩
    have he' : IsEmbedding e' := he.codRestrict U _
    have hcov' : interior (range e') ∪ interior (Subtype.val ⁻¹' N : Set U) = univ := by
      refine eq_univ_of_forall fun x => (hint x.2).imp (fun hx => ?_) fun hx => ?_
      · refine (preimage_interior_subset_interior_preimage continuous_subtype_val :
          _ ⊆ interior (Subtype.val ⁻¹' range e)) hx |> fun h => interior_mono ?_ h
        rintro y ⟨v, hv⟩
        exact ⟨v, Subtype.ext hv⟩
      · rwa [(hNo.preimage continuous_subtype_val).interior_eq]
    refine (relativeCohomology.bijective_map_excision R A e' he' _ hcov' n
      (mapsTo_preimage e' _)).1 ?_
    rw [map_zero]
    exact (relativeCohomology.map_map R A n ((ContinuousMap.id X).restrict U) e'
      (fun x hx => hx) (mapsTo_preimage e' _) c (fun x hx => hx)).trans h
  have hNo : IsOpen N := hN ▸ hU₁.inter hU₂
  have r₁ := piece e₁ hU₁ (hN ▸ inter_subset_left) hNo he₁ he₁U hint₁ h₁
  have r₂ := piece e₂ hU₂ (hN ▸ inter_subset_right) hNo he₂ he₂U hint₂ h₂
  have hid : MapsTo (ContinuousMap.id X) N U₂ := fun x hx => (hN.symm.subset hx).2
  obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A n hid
    (fun x hx => hx) c r₂
  let ι : C(U₁, X) := (ContinuousMap.id X).restrict U₁
  have hpre : MapsTo ι (Subtype.val ⁻¹' N) U₂ := fun x hx => hid hx
  have h0 : relativeCohomology.map R A n ι hpre c' = 0 := by
    rw [← hc'] at r₁
    exact (relativeCohomology.map_map R A n (ContinuousMap.id X) ι hid (fun x hx => hx) c'
      hpre).symm.trans r₁
  have hrange : range ι = U₁ := Subtype.range_coe
  have hset : (Subtype.val ⁻¹' N : Set U₁) = ι ⁻¹' U₂ := by
    ext x
    exact ⟨fun hx => hid hx, fun hx => hN.subset ⟨x.2, hx⟩⟩
  have hinj : Injective (relativeCohomology.map R A n ι hpre) := by
    have key : ∀ (S : Set U₁) (hS : MapsTo ι S U₂), S = ι ⁻¹' U₂ →
        Injective (relativeCohomology.map R A n ι hS) := by
      rintro S hS rfl
      refine (relativeCohomology.bijective_map_excision R A ι IsEmbedding.subtypeVal U₂ ?_ n hS).1
      rw [hrange, hU₁.interior_eq, hU₂.interior_eq, hcov]
    exact key _ hpre hset
  rw [← hc', hinj (h0.trans (map_zero _).symm), map_zero]

end AlgebraicTopology

namespace Set.DeformsInto

variable {X : Type*} [TopologicalSpace X] {S Q T : Set X}

/-- A deformation inside a subspace. -/
theorem preimage_val (h : DeformsInto Q T) (hQS : Q ⊆ S) :
    DeformsInto (Subtype.val ⁻¹' Q : Set S) (Subtype.val ⁻¹' T) := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  exact ⟨⟨fun p => ⟨H (p.1, ⟨p.2.1.1, p.2.2⟩), hQS (hQ _)⟩, by fun_prop⟩,
    fun x => Subtype.ext (h0 _), fun p => hQ _, fun t x hx => Subtype.ext (hT t _ hx),
    fun x => h1 _⟩

end Set.DeformsInto

namespace TopManifold

open AlgebraicTopology

/-- A closed set which meets an embedded solid torus in its rim is a deformation retract of its
union with the outer half of the solid torus. -/
theorem deformsInto_union_annulus {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : Circle × ℂ → X} (hg : IsEmbedding g) {T : Set X} (hT : IsClosed T)
    (hgT : ∀ u, ‖u.2‖ ≤ 1 → (g u ∈ T ↔ ‖u.2‖ = 1)) :
    DeformsInto (T ∪ g '' {u | 1 / 2 < ‖u.2‖ ∧ ‖u.2‖ ≤ 1}) T := by
  let Q' : Set (Circle × ℂ) := {u | 1 / 2 < ‖u.2‖ ∧ ‖u.2‖ ≤ 1}
  let T' : Set (Circle × ℂ) := {u | ‖u.2‖ = 1}
  have hd : DeformsInto (g '' Q') (g '' T') := by
    have h := ((deformsInto_of_subset (subset_univ (univ : Set Circle))).prod
      deformsInto_inner).image hg
    convert h using 2 <;> ext u <;> simp [Q', T']
  have hZ : IsClosed (g '' {u | ‖u.2‖ ≤ 1}) := by
    have hK : IsCompact ({u | ‖u.2‖ ≤ 1} : Set (Circle × ℂ)) := by
      convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 1) using 1
      ext u
      simp
    exact (hK.image hg.continuous).isClosed
  have hTQ : g '' T' ⊆ g '' Q' := by
    refine image_mono fun u (hu : ‖u.2‖ = 1) => ?_
    show 1 / 2 < ‖u.2‖ ∧ ‖u.2‖ ≤ 1
    rw [hu]; norm_num
  have hTT : g '' T' ⊆ T := image_subset_iff.2 fun u (hu : ‖u.2‖ = 1) => (hgT u hu.le).2 hu
  have h := DeformsInto.union hT hZ subset_rfl
    (image_mono fun u (hu : u ∈ Q') => hu.2) subset_rfl hTQ ?_
    (deformsInto_of_subset (Q := T) subset_rfl) hd
  · rwa [union_eq_left.2 hTT] at h
  · rintro x ⟨⟨hxT, u, hu, rfl⟩, -⟩
    exact ⟨hxT, mem_image_of_mem g ((hgT u hu).1 hxT)⟩

variable {M₁ M₂ M W₁ W₂ W : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]

/-- **The squares vanish.**  Spin manifolds `W₁` and `W₂` meeting in a solid torus of their
boundaries, whose complement in `∂W₁` has the first homology of `∂W₁`, form a manifold on which
the squares of relative classes modulo two vanish. -/
theorem cochainCup_self_mem_relativeCoboundaries_of_splice
    (hW₁ : IsSpinFourManifold W₁) (hW₂ : IsSpinFourManifold W₂)
    (hW : IsTopologicalManifold 4 W)
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hb₁ : range i₁ = boundary 4 W₁) (hb₂ : range i₂ = boundary 4 W₂)
    (hiH₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i₁)))
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hX₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((ContinuousMap.id M₁).restrict (z₁ '' {u | ‖u.2‖ < 1})ᶜ))))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (hcov : range a₁ ∪ range a₂ = univ)
    {e₁ : C(W₁, W)} {e₂ : C(W₂, W)} (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hecov : range e₁ ∪ range e₂ = univ)
    (hemeet : ∀ x y, e₁ x = e₂ y ↔
      ∃ u : Circle × ℂ, ‖u.2‖ ≤ 1 ∧ i₁ (z₁ u) = x ∧ i₂ (z₂ u) = y)
    {i : C(M, W)} (hib : range i = boundary 4 W)
    (hia₁ : ∀ x, i (a₁ x) = e₁ (i₁ x.1)) (hia₂ : ∀ y, i (a₂ y) = e₂ (i₂ y.1))
    {φ : singularCochain W (ZMod 2) 2}
    (hφ : φ ∈ relativeCocycles (ZMod 2) W (ZMod 2) (boundary 4 W) 2) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) W (ZMod 2) (boundary 4 W) 4 := by
  rw [← hib] at hφ ⊢
  obtain ⟨hm₁, hc₁, -, hsq₁⟩ := hW₁
  obtain ⟨hm₂, hc₂, -, hsq₂⟩ := hW₂
  have := hm₁.2.1
  have := hW.2.1
  obtain ⟨k₁, hk₁, hk₁0, -, hk₁o⟩ := exists_boundaryCollar hm₁
  obtain ⟨k₂, hk₂, hk₂0, -, hk₂o⟩ := exists_boundaryCollar hm₂
  have : T2Space M₁ := hi₁.t2Space
  -- the sets
  set D : Set W := range i
  let g : Circle × ℂ → W := fun u => e₁ (i₁ (z₁ u))
  have hg : IsEmbedding g := he₁.isEmbedding.comp (hi₁.comp hz₁.isEmbedding)
  set B : Set W := e₁ '' boundary 4 W₁ ∪ e₂ '' boundary 4 W₂
  let Q₁ : Set W₁ := k₁ '' {p | (p.2 : ℝ) < 1}
  let Q₂ : Set W₂ := k₂ '' {p | (p.2 : ℝ) < 1}
  have hT₁ : boundary 4 W₁ ⊆ Q₁ := fun x hx =>
    ⟨(⟨x, hx⟩, 0), show ((0 : I) : ℝ) < 1 from zero_lt_one, hk₁0 _⟩
  have hT₂ : boundary 4 W₂ ⊆ Q₂ := fun x hx =>
    ⟨(⟨x, hx⟩, 0), show ((0 : I) : ℝ) < 1 from zero_lt_one, hk₂0 _⟩
  let U₁ : Set W := range e₁ ∪ e₂ '' Q₂
  let U₂ : Set W := range e₂ ∪ e₁ '' Q₁
  set N : Set W := e₁ '' Q₁ ∪ e₂ '' Q₂
  have hmeet₁ : ∀ x y, e₁ x = e₂ y → x ∈ boundary 4 W₁ ∧ y ∈ boundary 4 W₂ := fun x y h => by
    obtain ⟨u, -, rfl, rfl⟩ := (hemeet x y).1 h
    exact ⟨hb₁ ▸ mem_range_self _, hb₂ ▸ mem_range_self _⟩
  have hU₁ : IsOpen U₁ := isOpen_union_image he₂ hecov hk₂o
    fun y ⟨x, hx⟩ => hT₂ (hmeet₁ x y hx).2
  have hU₂ : IsOpen U₂ := isOpen_union_image he₁ ((union_comm _ _).trans hecov) hk₁o
    fun x ⟨y, hy⟩ => hT₁ (hmeet₁ x y hy.symm).1
  have hUU : U₁ ∪ U₂ = univ :=
    eq_univ_of_forall fun x => (hecov.symm.subset (mem_univ x)).imp Or.inl Or.inl
  have hN : U₁ ∩ U₂ = N := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨h₁, h₂⟩
      rcases h₂ with h₂ | h₂
      · rcases h₁ with ⟨v, rfl⟩ | h₁
        · obtain ⟨y, hy⟩ := h₂
          exact Or.inl (mem_image_of_mem e₁ (hT₁ (hmeet₁ v y hy.symm).1))
        · exact Or.inr h₁
      · exact Or.inl h₂
    · rintro x (h | h)
      · exact ⟨Or.inl (image_subset_range _ _ h), Or.inr h⟩
      · exact ⟨Or.inr h, Or.inl (image_subset_range _ _ h)⟩
  have hBN : B ⊆ N := union_subset_union (image_mono hT₁) (image_mono hT₂)
  -- the collars deform onto the boundaries
  have hcollar : ∀ {V : Type} [TopologicalSpace V] (k : C(boundary 4 V × I, V)), IsEmbedding k →
      (∀ y, k (y, 0) = y) → DeformsInto (k '' {p | (p.2 : ℝ) < 1}) (boundary 4 V) := by
    intro V _ k hk hk0
    have h := ((deformsInto_of_subset (subset_univ (univ : Set (boundary 4 V)))).prod
      deformsInto_Iio_zero).image hk
    convert h using 1
    · congr 1
      ext p
      simp
    · ext x
      constructor
      · intro hx
        exact ⟨(⟨x, hx⟩, 0), ⟨trivial, rfl⟩, hk0 _⟩
      · rintro ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩
        exact (hk0 y).symm ▸ y.2
  have hd₁ := hcollar k₁ hk₁.isEmbedding hk₁0
  have hd₂ := hcollar k₂ hk₂.isEmbedding hk₂0
  have hNB : DeformsInto N B := by
    refine (hd₁.image he₁.isEmbedding).union he₁.isClosed_range he₂.isClosed_range
      (image_subset_range _ _) (image_subset_range _ _) (image_mono hT₁) (image_mono hT₂) ?_
      (hd₂.image he₂.isEmbedding)
    rintro x ⟨⟨⟨v, rfl⟩, y, hy⟩, -⟩
    exact ⟨mem_image_of_mem e₁ (hmeet₁ v y hy.symm).1,
      hy ▸ mem_image_of_mem e₂ (hmeet₁ v y hy.symm).2⟩
  -- the boundary of `W` and the solid torus
  have hgZ : ∀ u, ‖u.2‖ ≤ 1 → (g u ∈ D ↔ ‖u.2‖ = 1) := by
    intro u hu
    constructor
    · rintro ⟨p, hp⟩
      refine hu.antisymm (not_lt.1 fun hlt => ?_)
      rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [hia₁] at hp
        exact x.2 ⟨u, hlt, (hi₁.injective (he₁.injective hp)).symm⟩
      · rw [hia₂] at hp
        obtain ⟨u', -, h1, h2⟩ := (hemeet _ _).1 hp.symm
        obtain rfl := hz₁.injective (hi₁.injective h1)
        exact y.2 ⟨u', hlt, hi₂.injective h2⟩
    · intro hu1
      have hx : z₁ u ∈ (z₁ '' {u | ‖u.2‖ < 1})ᶜ := fun ⟨u', hu', h⟩ => by
        rw [hz₁.injective h] at hu'
        exact absurd hu1 hu'.ne
      exact ⟨a₁ ⟨z₁ u, hx⟩, hia₁ _⟩
  have hDB : D ⊆ B := by
    rintro _ ⟨p, rfl⟩
    rcases hcov.symm.subset (mem_univ p) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl (hia₁ x ▸ mem_image_of_mem e₁ (hb₁ ▸ mem_range_self _))
    · exact Or.inr (hia₂ y ▸ mem_image_of_mem e₂ (hb₂ ▸ mem_range_self _))
  have hgB : ∀ u, g u ∈ B := fun u => Or.inl (mem_image_of_mem e₁ (hb₁ ▸ mem_range_self _))
  have hBD : B ⊆ D ∪ g '' {u | ‖u.2‖ ≤ 1} := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨p, rfl⟩ := hb₁.symm.subset hx
      by_cases hp : p ∈ z₁ '' {u | ‖u.2‖ < 1}
      · obtain ⟨u, hu, rfl⟩ := hp
        exact Or.inr ⟨u, show ‖u.2‖ ≤ 1 from le_of_lt hu, rfl⟩
      · exact Or.inl ⟨a₁ ⟨p, hp⟩, hia₁ _⟩
    · obtain ⟨p, rfl⟩ := hb₂.symm.subset hx
      by_cases hp : p ∈ z₂ '' {u | ‖u.2‖ < 1}
      · obtain ⟨u, hu, rfl⟩ := hp
        exact Or.inr ⟨u, show ‖u.2‖ ≤ 1 from le_of_lt hu,
          (hemeet _ _).2 ⟨u, le_of_lt hu, rfl, rfl⟩⟩
      · exact Or.inl ⟨a₂ ⟨p, hp⟩, hia₂ _⟩
  have hDc : IsClosed D :=
    hib ▸ isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  set Z₀ : Set W := g '' {u | ‖u.2‖ ≤ 1 / 2}
  let V : Set B := Subtype.val ⁻¹' Z₀ᶜ
  have hK : ∀ r : ℝ, IsCompact ({u | ‖u.2‖ ≤ r} : Set (Circle × ℂ)) := fun r => by
    convert (isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) r) using 1
    ext u
    simp
  have hZ₀ : IsClosed Z₀ := ((hK _).image hg.continuous).isClosed
  have hDZ₀ : ∀ x ∈ D, x ∉ Z₀ := by
    rintro _ hx ⟨u, hu : ‖u.2‖ ≤ 1 / 2, rfl⟩
    have := (hgZ u (hu.trans (by norm_num))).1 hx
    linarith
  have hV : DeformsInto V (Subtype.val ⁻¹' D) := by
    have h := (deformsInto_union_annulus hg hDc hgZ).preimage_val (S := B)
      (union_subset hDB (image_subset_iff.2 fun u _ => hgB u))
    convert h using 1
    ext x
    constructor
    · intro hx
      rcases hBD x.2 with h | ⟨u, hu, hux⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, ⟨not_le.1 fun hle => hx ⟨u, hle, hux⟩, hu⟩, hux⟩
    · rintro (h | ⟨u, hu, hux⟩) ⟨u', hu', hux'⟩
      · exact hDZ₀ _ h ⟨u', hu', hux'⟩
      · rw [hg.injective (hux'.trans hux.symm)] at hu'
        exact absurd hu.1 (not_lt.2 hu')
  -- pulled back to `M₁` relative to the complement of the solid torus, the class is zero
  let j : C(M₁, B) := ⟨fun p => ⟨e₁ (i₁ p), Or.inl (mem_image_of_mem e₁ (hb₁ ▸ mem_range_self p))⟩,
    by fun_prop⟩
  have hje : IsEmbedding j := (he₁.isEmbedding.comp hi₁).codRestrict B _
  let X₁ : Set M₁ := (z₁ '' {u | ‖u.2‖ < 1})ᶜ
  let β : singularCochain W₁ (ZMod 2) 2 := singularCochainMap (ZMod 2) (ZMod 2) 2 e₁ φ
  have hβ : β ∈ singularCocyclesB (ZMod 2) W₁ (ZMod 2) 2 := LinearMap.mem_ker.2 (by
    rw [← singularCochainMap_singularCoboundary, hφ.2, map_zero])
  have hjD : MapsTo (e₁.comp i₁) X₁ D := fun p hp =>
    ⟨a₁ ⟨p, hp⟩, hia₁ _⟩
  obtain ⟨η, hη⟩ := LinearMap.mem_range.1
    (singularCochainMap_mem_singularCoboundariesB_two hm₁ hi₁ hb₁ hiH₁ hβ)
  let ι : C(X₁, M₁) := (ContinuousMap.id M₁).restrict X₁
  have hφX : singularCochainMap (ZMod 2) (ZMod 2) 2 ι
      (singularCochainMap (ZMod 2) (ZMod 2) 2 i₁ β) = 0 := by
    have : singularCochainMap (ZMod 2) (ZMod 2) 2 (e₁.comp i₁) φ ∈
        relativeCochains (ZMod 2) M₁ (ZMod 2) X₁ 2 :=
      singularCochainMap_mem_relativeCochains_of_mapsTo _ _ 2 _ hjD hφ.1
    rw [singularCochainMap_comp] at this
    exact mem_relativeCochains_iff_restrict_eq_zero.1 this
  obtain ⟨θ, hθ, hθη⟩ := exists_cocycle_sub_mem_oneCoboundaries ι hX₁
    (r := singularCochainMap (ZMod 2) (ZMod 2) 1 ι η) (LinearMap.mem_ker.2 (by
      rw [← singularCochainMap_singularCoboundary, hη, hφX]))
  obtain ⟨f, hf⟩ := LinearMap.mem_range.1 hθη
  let η' := η - θ + singularCoboundary (ZMod 2) M₁ (ZMod 2) 0
    (singularCochainExtend (ZMod 2) (ZMod 2) 0 ι f)
  have hη'X : η' ∈ relativeCochains (ZMod 2) M₁ (ZMod 2) X₁ 1 := by
    rw [mem_relativeCochains_iff_restrict_eq_zero]
    simp only [η', map_add, map_sub]
    rw [singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 0 ι Subtype.val_injective, hf]
    abel
  have hjφ : singularCochainMap (ZMod 2) (ZMod 2) 2 (e₁.comp i₁) φ ∈
      relativeCoboundaries (ZMod 2) M₁ (ZMod 2) X₁ 2 := by
    refine mem_relativeCoboundaries_succ_iff.2 ⟨η', hη'X, ?_⟩
    simp only [η', map_add, map_sub]
    rw [hη, show singularCoboundary (ZMod 2) M₁ (ZMod 2) 1 θ = 0 from hθ,
      singularCoboundary_sq_apply, singularCochainMap_comp]
    simp [β]
  -- the restriction of the class to `(B, ∂W)` is zero
  let c₀ : relativeCohomology (ZMod 2) W (ZMod 2) D 2 := Submodule.Quotient.mk ⟨φ, hφ⟩
  let ιB : C(B, W) := (ContinuousMap.id W).restrict B
  have hιB : MapsTo ιB (Subtype.val ⁻¹' D) D := fun x hx => hx
  have hBzero : relativeCohomology.map (ZMod 2) (ZMod 2) 2 ιB hιB c₀ = 0 := by
    have hidV : MapsTo (ContinuousMap.id B) (Subtype.val ⁻¹' D) V := fun x hx => hDZ₀ _ hx
    obtain ⟨c, hc⟩ := (relativeCohomology.bijective_map_id_of_deformsInto hV 2 hidV).2
      (relativeCohomology.map (ZMod 2) (ZMod 2) 2 ιB hιB c₀)
    have hexc : interior (range j) ∪ interior V = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x.1 ∈ Z₀
      · have hxD : x ∈ (Subtype.val ⁻¹' Dᶜ : Set B) := fun h => hDZ₀ _ h hx
        rw [← (hDc.isOpen_compl.preimage continuous_subtype_val).interior_eq] at hxD
        refine Or.inl (interior_mono ?_ hxD)
        intro y hy
        obtain h | ⟨u, -, hu⟩ := hBD y.2
        · exact absurd h hy
        · exact ⟨z₁ u, Subtype.ext hu⟩
      · exact Or.inr ((hZ₀.isOpen_compl.preimage continuous_subtype_val).interior_eq.symm ▸ hx)
    have hX' : DeformsInto (j ⁻¹' V) X₁ := by
      have h := deformsInto_union_annulus (T := X₁) hz₁.isEmbedding
        (hz₁.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl fun u hu => ?_
      · convert h using 1
        ext p
        constructor
        · intro hp
          by_cases hpX : p ∈ z₁ '' {u | ‖u.2‖ < 1}
          · obtain ⟨u, hu, rfl⟩ := hpX
            exact Or.inr ⟨u, ⟨not_le.1 fun hle => hp ⟨u, hle, rfl⟩, le_of_lt hu⟩, rfl⟩
          · exact Or.inl hpX
        · rintro (hp | ⟨u, hu, rfl⟩) ⟨u', hu' : ‖u'.2‖ ≤ 1 / 2, h'⟩
          · exact hp ⟨u', lt_of_le_of_lt hu' (by norm_num),
              hi₁.injective (he₁.injective h')⟩
          · rw [hz₁.injective (hi₁.injective (he₁.injective h'))] at hu'
            exact absurd hu.1 (not_lt.2 hu')
      · exact ⟨fun h => hu.antisymm (not_lt.1 fun hlt => h ⟨u, hlt, rfl⟩),
          fun h1 ⟨u', hu', h⟩ => by rw [hz₁.injective h] at hu'; exact absurd h1 hu'.ne⟩
    have hjX : MapsTo j X₁ (Subtype.val ⁻¹' D) := fun p hp => hjD hp
    have hidM : MapsTo (ContinuousMap.id M₁) X₁ (j ⁻¹' V) := fun p hp => hidV (hjX hp)
    have hzero : c = 0 := by
      refine (relativeCohomology.bijective_map_excision (ZMod 2) (ZMod 2) j hje V hexc 2
        (mapsTo_preimage j V)).1 ?_
      refine (relativeCohomology.bijective_map_id_of_deformsInto hX' 2 hidM).1 ?_
      rw [map_zero, map_zero, relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 j
        (ContinuousMap.id M₁) (mapsTo_preimage j V) hidM c (fun p hp => hidM hp)]
      have h : relativeCohomology.map (ZMod 2) (ZMod 2) 2 j hjX
          (relativeCohomology.map (ZMod 2) (ZMod 2) 2 ιB hιB c₀) = 0 := by
        rw [relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 ιB j hιB hjX c₀ hjD]
        exact (relativeCohomology.mk_eq_zero_iff
          (relativeCocycleMap (ZMod 2) (ZMod 2) 2 (ιB.comp j) hjD ⟨φ, hφ⟩)).2 hjφ
      rw [← hc, relativeCohomology.map_map (ZMod 2) (ZMod 2) 2 (ContinuousMap.id B) j hidV hjX c
        (fun p hp => hidM hp)] at h
      exact h
    rw [← hc, hzero, map_zero]
  -- so the class comes from a cocycle vanishing on the collars
  obtain ⟨cB, hcB⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero (ZMod 2)
    (ZMod 2) 2 (S := B) (T := D) (fun x hx => hDB hx) hιB c₀ hBzero
  obtain ⟨cN, hcN⟩ := (relativeCohomology.bijective_map_id_of_deformsInto hNB 2
    (fun x hx => hBN hx)).2 cB
  obtain ⟨⟨ψ, hψ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ cN
  subst hcN
  replace hcB := (relativeCohomology.mk_eq_mk_iff
    (relativeCocycleMap (ZMod 2) (ZMod 2) 2 (ContinuousMap.id W) (fun x hx => hDB hx)
      (relativeCocycleMap (ZMod 2) (ZMod 2) 2 (ContinuousMap.id W) (fun x hx => hBN hx) ⟨ψ, hψ⟩))
    ⟨φ, hφ⟩).1 hcB
  change singularCochainMap (ZMod 2) (ZMod 2) 2 (ContinuousMap.id W)
    (singularCochainMap (ZMod 2) (ZMod 2) 2 (ContinuousMap.id W) ψ) - φ ∈
      relativeCoboundaries (ZMod 2) W (ZMod 2) D 2 at hcB
  rw [singularCochainMap_id, LinearMap.id_apply, LinearMap.id_apply] at hcB
  let m := LinearMap.mul (ZMod 2) (ZMod 2)
  have hDN : D ⊆ N := hDB.trans hBN
  have hψD : ψ ∈ relativeCocycles (ZMod 2) W (ZMod 2) D 2 :=
    ⟨relativeCochains_le_of_subset hDN 2 hψ.1, hψ.2⟩
  have hdiff : cochainCup m 2 2 ψ ψ - cochainCup m 2 2 φ φ ∈
      relativeCoboundaries (ZMod 2) W (ZMod 2) D 4 := by
    have h := Submodule.add_mem _
      (cochainCupAux_mem_relativeCoboundaries_left m hcB hψD 4 rfl)
      (cochainCupAux_mem_relativeCoboundaries_right m hφ hcB 4 rfl)
    rw [cochainCup_eq_cochainCupAux]
    convert h using 1
    simp only [map_sub, LinearMap.sub_apply]
    abel
  have hψψ : cochainCup m 2 2 ψ ψ ∈ relativeCocycles (ZMod 2) W (ZMod 2) N 4 :=
    ⟨cochainCup_mem_relativeCochains_left m 2 hψ.1 ψ, cochainCup_mem_singularCocycles m hψ.2 hψ.2⟩
  -- on each piece the square vanishes
  have hint : ∀ {V₁ V₂ : Type} [TopologicalSpace V₁] [TopologicalSpace V₂] (f₁ : C(V₁, W))
      (f₂ : C(V₂, W)), IsClosed (range f₂) → range f₁ ∪ range f₂ = univ →
      range f₁ ∩ range f₂ ⊆ N → ∀ P : Set W, P ⊆ N → range f₁ ∪ P ⊆ interior (range f₁) ∪ N := by
    intro V₁ V₂ _ _ f₁ f₂ hf₂ hf hff P hP x hx
    rcases hx with hx | hx
    · by_cases hx' : x ∈ range f₂
      · exact Or.inr (hff ⟨hx, hx'⟩)
      · exact Or.inl (interior_mono (fun y hy => (hf.symm.subset (mem_univ y)).resolve_right hy)
          (hf₂.isOpen_compl.interior_eq.symm ▸ hx'))
    · exact Or.inr (hP hx)
  have hmeetN : range e₁ ∩ range e₂ ⊆ N := by
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    exact Or.inl (mem_image_of_mem e₁ (hT₁ (hmeet₁ x y hy.symm).1))
  have hzeroN : (Submodule.Quotient.mk ⟨_, hψψ⟩ : relativeCohomology (ZMod 2) W (ZMod 2) N 4) =
      0 := by
    have key : ∀ {X : Type} [TopologicalSpace X] (e : C(X, W)) (T : Set X),
        (∀ χ ∈ relativeCocycles (ZMod 2) X (ZMod 2) T 2,
          cochainCup m 2 2 χ χ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) T 4) →
        T ⊆ e ⁻¹' N → DeformsInto (e ⁻¹' N) T →
        relativeCohomology.map (ZMod 2) (ZMod 2) 4 e (mapsTo_preimage e N)
          (Submodule.Quotient.mk ⟨_, hψψ⟩) = 0 := by
      intro X _ e T hsq hT hd
      refine (relativeCohomology.bijective_map_id_of_deformsInto hd 4 (fun x hx => hT hx)).1 ?_
      rw [map_zero, relativeCohomology.map_map (ZMod 2) (ZMod 2) 4 e (ContinuousMap.id X)
        (mapsTo_preimage e N) (fun x hx => hT hx) _ (fun x hx => hT hx)]
      refine (relativeCohomology.mk_eq_zero_iff (relativeCocycleMap (ZMod 2) (ZMod 2) 4
        (e.comp (ContinuousMap.id X)) (fun x hx => hT hx) ⟨_, hψψ⟩)).2 ?_
      have hχ : singularCochainMap (ZMod 2) (ZMod 2) 2 e ψ ∈
          relativeCocycles (ZMod 2) X (ZMod 2) T 2 :=
        ⟨singularCochainMap_mem_relativeCochains_of_mapsTo _ _ 2 e (fun x hx => hT hx) hψ.1,
          LinearMap.mem_ker.2 (by rw [← singularCochainMap_singularCoboundary, hψ.2, map_zero])⟩
      have h := hsq _ hχ
      rw [← singularCochainMap_cochainCup] at h
      exact h
    have hpre₁ : e₁ ⁻¹' N = Q₁ := by
      ext x
      constructor
      · rintro (⟨y, hy, h⟩ | ⟨y, -, h⟩)
        · rwa [← he₁.injective h]
        · exact hT₁ (hmeet₁ x y h.symm).1
      · exact fun hx => Or.inl (mem_image_of_mem e₁ hx)
    have hpre₂ : e₂ ⁻¹' N = Q₂ := by
      ext y
      constructor
      · rintro (⟨x, -, h⟩ | ⟨x, hx, h⟩)
        · exact hT₂ (hmeet₁ x y h).2
        · rwa [← he₂.injective h]
      · exact fun hy => Or.inr (mem_image_of_mem e₂ hy)
    exact relativeCohomology.eq_zero_of_map_eq_zero hU₁ hU₂ hUU hN he₁.isEmbedding
      he₂.isEmbedding subset_union_left subset_union_left
      (hint e₁ e₂ he₂.isClosed_range hecov hmeetN _ fun x hx => Or.inr hx)
      (hint e₂ e₁ he₁.isClosed_range ((union_comm _ _).trans hecov)
        (by rwa [inter_comm]) _ fun x hx => Or.inl hx)
      _ (key e₁ _ hsq₁ (hpre₁ ▸ hT₁) (hpre₁ ▸ hd₁)) (key e₂ _ hsq₂ (hpre₂ ▸ hT₂) (hpre₂ ▸ hd₂))
  obtain ⟨ζ, hζ, hζψ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 hzeroN)
  exact sub_sub_cancel (cochainCup m 2 2 ψ ψ) (cochainCup m 2 2 φ φ) ▸ Submodule.sub_mem _
    (mem_relativeCoboundaries_succ_iff.2 ⟨ζ, relativeCochains_le_of_subset hDN 3 hζ, hζψ⟩) hdiff

end TopManifold

end
