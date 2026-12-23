/-
Two factorization homologies with the same values that are not equivalent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Main
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.Coordinates
import Canon.FactorizationHomology.Models.SurfaceMonoidValues
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.DiskPieces
import Canon.Lemmas.FactorizationHomology.SurfaceSymMon
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Models.FurtherTheory.SetCentres.Total

/-!
# Excision and the values alone do not determine a functor on surfaces

A functor on surfaces with the properties of the excision theorem is determined on the finitary
surfaces when its restriction to the disks is known as an algebra.  It is not enough to know its
values: the booleans are a commutative monoid with `xor` and one with `or`, and the factorization
homologies with these coefficients have the same value at every surface, and are not equivalent on
the finitary surfaces.

## Main results

* `Checks.EqualValues.exists_same_values`
-/

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
open TopologicalSpace FurtherTheory.SetCentres
open scoped Manifold ContDiff

namespace Checks.EqualValues

variable {s : Bool}

/-- A finite disjoint union of disks is finitary. -/
theorem isFinitary_of_isDiskUnion {b : Bool} {M : Surface.{0} s} (h : M.IsDiskUnion b) :
    M.IsFinitary := by
  obtain ⟨k, σ, φ, -, -, hd, hc⟩ := h
  have hφ a := Surface.Hom.isEmbedding (φ a)
  let U (a : Fin k) : Opens M := ⟨Set.range (Surface.Hom.toContinuousMap (φ a)),
    (hφ a).2.isOpenMap.isOpen_range⟩
  refine ⟨k, U, ?_, fun t ht hne => ?_⟩
  · exact Opens.ext ((Opens.coe_iSup U).trans hc)
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨x, hx⟩ := hne
    have hx' b (hb : b ∈ t) : x ∈ U b := Finset.inf_le (f := U) hb hx
    have ht b (hb : b ∈ t) : b = a := by
      by_contra hba
      exact Set.disjoint_left.1 (hd hba) (hx' b hb) (hx' a ha)
    have hU : t.inf U = U a := le_antisymm (Finset.inf_le ha)
      (Finset.le_inf fun b hb => (congrArg U (ht b hb)).ge)
    obtain ⟨V, hV, ⟨Ψ⟩⟩ := Surface.exists_diffeomorph_image (hφ a).2 (hφ a).1 ⊤
    have hVU : V = U a := Opens.ext (hV.trans Set.image_univ)
    rw [hU, ← hVU]
    exact ⟨σ a, ⟨Ψ.symm.trans (Manifold.diffeomorphOpensTop _ _ _).symm⟩⟩

/-- Maps to the nerve of a category that are naturally equivalent take an edge to isomorphic
morphisms. -/
theorem nonempty_arrow_iso {D : Type 1} [Category.{0} D] {K S : SSet.{1}} {q : nerve D ⟶ S}
    {F G : K ⟶ nerve D} (h : AreNaturallyEquivalentOver q F G) {x y : K _⦋0⦌} (e : Edge x y)
    {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : F.app _ e.edge = ComposableArrows.mk₁ f)
    (hg : G.app _ e.edge = ComposableArrows.mk₁ g) : Nonempty (Arrow.mk f ≅ Arrow.mk g) := by
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  have hi x : IsIso (nerve.homEquiv (componentEdge H h₀ h₁ x)) :=
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' _) (component_eq_app_σ H x) (hH x))
  have hf' : Arrow.mk (nerve.homEquiv (e.map F)) = Arrow.mk f :=
    congrArg (fun s : ComposableArrows D 1 => Arrow.mk s.hom)
      ((nerve.mk₁_homEquiv_apply (e.map F)).trans ((ComposableArrows.mk₁_hom _).trans hf))
  have hg' : Arrow.mk (nerve.homEquiv (e.map G)) = Arrow.mk g :=
    congrArg (fun s : ComposableArrows D 1 => Arrow.mk s.hom)
      ((nerve.mk₁_homEquiv_apply (e.map G)).trans ((ComposableArrows.mk₁_hom _).trans hg))
  rw [← hf', ← hg']
  exact ⟨Arrow.isoMk (@asIso _ _ _ _ _ (hi x)) (@asIso _ _ _ _ _ (hi y))
    (homEquiv_map_comp_componentEdge H h₀ h₁ e).symm⟩

/-- Whether some value of a map is taken exactly once can be seen on the map of one-member
families. -/
theorem existsUnique_of_iso {S T S' T' : Type} {φ : S ⟶ T} {ψ : S' ⟶ T'}
    (i : Arrow.mk (TypeProd.single.map φ) ≅ Arrow.mk (TypeProd.single.map ψ))
    (h : ∃ t, ∃! x, φ x = t) : ∃ t, ∃! x, ψ x = t := by
  obtain ⟨t, x, hx, hu⟩ := h
  have hl := (isIso_iff_bijective (total.map i.hom.left)).1 inferInstance
  have hr := (isIso_iff_bijective (total.map i.hom.right)).1 inferInstance
  have hw (z : Fin 1 → S) (j : Fin 1) : ψ (total.map i.hom.left z j) =
      total.map i.hom.right (fun j => φ (z j)) j :=
    congrFun (ConcreteCategory.congr_hom (congrArg total.map i.hom.w) z) j
  refine ⟨total.map i.hom.right (fun _ => t) (0 : Fin 1),
    total.map i.hom.left (fun _ => x) (0 : Fin 1), (hw _ _).trans ?_, fun x' hx' => ?_⟩
  · rw [hx]
  · obtain ⟨z, hz⟩ := hl.2 fun _ => x'
    have h₁ : (fun j => φ (z j)) = fun _ => t := hr.1 (funext fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ((hw z _).symm.trans (congrArg ψ (congrFun hz (0 : Fin 1)))).trans hx')
    obtain rfl : z = fun _ => x := funext fun j => hu _ (congrFun h₁ j)
    exact (congrFun hz (0 : Fin 1)).symm

/-- The map of two points to a point takes some value exactly once on finitely supported functions
when the addition does. -/
theorem existsUnique_mapDomain_iff {X Y A : Type} [AddCommMonoid A] [Subsingleton Y] {a : Fin 2 → X}
    (ha : Function.Bijective a) (f : X → Y) :
    (∃ t, ∃! c : X →₀ A, Finsupp.mapDomain f c = t) ↔ ∃ t, ∃! p : A × A, p.1 + p.2 = t := by
  let e : (X →₀ A) ≃ A × A := ((Finsupp.domCongr (Equiv.ofBijective a ha).symm).toEquiv.trans
    Finsupp.equivFunOnFinite).trans (piFinTwoEquiv fun _ => A)
  have : Unique Y := ⟨⟨f (a 0)⟩, fun _ => Subsingleton.elim _ _⟩
  let e' : (Y →₀ A) ≃ A := Finsupp.uniqueEquiv (f (a 0))
  refine e'.exists_congr fun t => e.existsUnique_congr fun c => ?_
  rw [← e'.apply_eq_iff_eq]
  exact Iff.of_eq (congrArg (· = e' t) (mapDomain_two_apply ha f c _))

/-- The functors of the two monoid structures on the booleans are not equivalent on the finitary
surfaces. -/
theorem not_areNaturallyEquivalentOver (s : Bool) : ¬ AreNaturallyEquivalentOver TypeProd.proj
    ((Mfld2Op.finitary.{0} s).ι ≫ @Mfld2Op.ofMonoid s Bool boolOrMonoid)
    ((Mfld2Op.finitary.{0} s).ι ≫ @Mfld2Op.ofMonoid s Bool boolXorMonoid) := by
  intro h
  obtain ⟨S, hS, g, a, ha⟩ := exists_two_planes s false
  have hpl : (Surface.plane.{0} s).IsDiskUnion false :=
    Surface.IsDiskUnion.of_mem_models (by decide)
  let ε := (OperadicNerve.ofNerveUnderlying (U := Surface.forget.{0} s)
    (hC := Surface.continuous_comp.{0} s) fun _ _ f => Surface.Hom.injective f).app
      (op ⦋1⦌) (ComposableArrows.mk₁ g)
  have hε : ε.1 ∈ (Disk2Op.{0} s false).obj (op ⦋1⦌) := by
    have h1 : ε.1 = OperadicNerve.edge _ := OperadicNerve.ofNerveUnderlying_app_mk₁
      (U := Surface.forget.{0} s) (hC := Surface.continuous_comp.{0} s)
      (fun _ _ f => Surface.Hom.injective f) g
    exact h1 ▸ edge_mem_disk2Op _ (fun _ => hS) fun _ => hpl
  obtain ⟨i⟩ := nonempty_arrow_iso h
    (Edge.mk' (X := (Mfld2Op.finitary.{0} s : SSet.{1}))
      ⟨ε.1, fun v i => isFinitary_of_isDiskUnion (hε v i)⟩)
    ((@Mfld2Op.ofMonoid_app_edge s Bool boolOrMonoid _ _ g).trans (nerveMap_app_mk₁ _ _))
    ((@Mfld2Op.ofMonoid_app_edge s Bool boolXorMonoid _ _ g).trans (nerveMap_app_mk₁ _ _))
  let f := (Surface.planePointsMap g).continuous.connectedComponentsMap
  have h₁ := existsUnique_of_iso i ((@existsUnique_mapDomain_iff _ _ Bool boolOrMonoid _ _ ha f).2
    ⟨false, (false, false), rfl, fun p hp => Prod.ext (Bool.or_eq_false_iff.1 hp).1
      (Bool.or_eq_false_iff.1 hp).2⟩)
  obtain ⟨t, p, hp, hu⟩ := (@existsUnique_mapDomain_iff _ _ Bool boolXorMonoid _ _ ha f).1 h₁
  have h₂ : (!p.1, !p.2) = p := hu _ ((Bool.not_bne_not p.1 p.2).trans hp)
  exact Bool.not_ne_self p.1 (congrArg Prod.fst h₂)

/-- The functor of a commutative monoid is the factorization homology with coefficients in its
restriction to the disks. -/
theorem isSurfaceFactorizationHomologyFunctor_ofMonoid (s : Bool) (A : Type) [AddCommMonoid A] :
    IsSurfaceFactorizationHomologyFunctor.{0, 0} s false TypeProd.proj
      ((Disk2Op.{0} s false).ι ≫ Mfld2Op.ofMonoid s A) (Mfld2Op.ofMonoid s A) := by
  refine ⟨⟨Mfld2Op.ofMonoid_comp_proj A, fun e he => ?_⟩,
    isLeftKanExtendedFromDisk2_ofMonoid A false, areNaturallyEquivalentOver_self _ _⟩
  exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (Surface.planeComponents s)
      (isConstantOnEdges_planeComponents s) (fun _ => True)
      ⟨(Surface.plane.{0} s).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun W => Surface.nonempty_unique_hom_of_isEmpty _ W⟩
      (fun X Y _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion X Y
        ⟨S, inl, inr, trivial, h⟩)
      (fun _ _ _ _ hS => Surface.bijective_planeComponents_of_isDisjointUnion hS)
      ⟨e, fun _ _ => trivial⟩ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he))

/-- **The values do not determine the functor.**  There are two factorization homologies of surfaces
with the same values, so that the second has the properties of the excision theorem for the
coefficients of the first when these are only compared with its values, and they are not equivalent
on the finitary surfaces. -/
theorem exists_same_values (s : Bool) : ∃ F G : (Mfld2Op.{0} s).1 ⟶ nerve TypeProd,
    (∀ M, G.app _ (Mfld2Op.pt M) = F.app _ (Mfld2Op.pt M)) ∧
      IsSurfaceFactorizationHomologyFunctor.{0, 0} s false TypeProd.proj
        ((Disk2Op.{0} s false).ι ≫ F) F ∧
      IsSymMonFunctor (Mfld2Op.{0} s).2 TypeProd.proj G ∧
      Bridge.HasExcisionProperties s TypeProd.proj ((Disk2Op.{0} s false).ι ≫ G) G ∧
      ¬ AreNaturallyEquivalentOver TypeProd.proj ((Mfld2Op.finitary.{0} s).ι ≫ G)
        ((Mfld2Op.finitary.{0} s).ι ≫ F) := by
  have hG := @isSurfaceFactorizationHomologyFunctor_ofMonoid s Bool boolOrMonoid
  exact ⟨_, _, fun M => (ofMonoid_bool_app_pt_eq M).symm,
    @isSurfaceFactorizationHomologyFunctor_ofMonoid s Bool boolXorMonoid, hG.1,
    Bridge.hasExcisionProperties_of_independence hG
      (Bridge.areNaturallyEquivalentOver_preimage_coordinates hG),
    not_areNaturallyEquivalentOver s⟩

end Checks.EqualValues
