import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.ElementsClasses
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The map to the reduced components of the line

All natural transformations `A ⟶ (π₀ A)_red` that induce quotients by nilradicals induce the
same map on `π₀` at an algebra equivalent to the discrete polynomial algebra in one variable over
an infinite field: two of them differ by an automorphism of `k[X]` that commutes with all its
endomorphisms, and the constants show that it is the identity.

## Main results

* `DerivedGeometry.animatedAlgebras.reductionClass_eq`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u}

/-- An endomorphism of the polynomial algebra over an infinite field that commutes with all
endomorphisms is the identity. -/
theorem eq_id_of_forall_comm [Field k] [Infinite k] {U : CommAlgCat.{u} k}
    (i : U ≅ CommAlgCat.of k (Polynomial k)) (σ : U ⟶ U) (h : ∀ u : U ⟶ U, u ≫ σ = σ ≫ u) :
    σ = 𝟙 U := by
  let τ := i.inv ≫ σ ≫ i.hom
  have hτ : ∀ u : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k),
      u ≫ τ = τ ≫ u := fun u => by
    have := congrArg (fun φ => i.inv ≫ φ ≫ i.hom) (h (i.hom ≫ u ≫ i.inv))
    simpa [τ] using this
  have hX : τ.hom (Polynomial.X : Polynomial k) = Polynomial.X := by
    refine Polynomial.funext fun c => ?_
    have hu := congrArg (fun φ : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k) =>
      φ.hom (Polynomial.X : Polynomial k))
        (hτ (CommAlgCat.ofHom (Polynomial.aeval (Polynomial.C c))))
    change τ.hom (Polynomial.aeval (Polynomial.C c) (Polynomial.X : Polynomial k)) =
      Polynomial.aeval (Polynomial.C c) (τ.hom Polynomial.X) at hu
    rw [Polynomial.aeval_X, Polynomial.C_eq_algebraMap, AlgHom.commutes, Polynomial.aeval_algebraMap_apply] at hu
    simpa using (congrArg (Polynomial.eval c) hu).symm
  have hid : τ = 𝟙 _ := CommAlgCat.hom_ext (Polynomial.algHom_ext hX)
  have := congrArg (fun φ => i.hom ≫ φ ≫ i.inv) hid
  simpa [τ] using this

namespace animatedAlgebras

variable [CommRing k]

/-- The map `π₀ B ⟶ π₀ ((π₀ B)_red)` of a natural transformation to the reduced components. -/
def reductionClass {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : IsReductionTransformation k θ) (B : (animatedAlgebras k) _⦋0⦌) :
    nerveEquiv ((piZero k).app _ B) ⟶ nerveEquiv ((piZero k).app _ ((reducedPoints k).app _ B)) :=
  nerve.homEquiv ((MapEdge.component θ hθ.1 hθ.2.1 B).map (piZero k))

variable {θ θ' : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}

/-- The maps commute with the maps of components. -/
theorem reductionClass_naturality (hθ : IsReductionTransformation k θ)
    {B B' : (animatedAlgebras k) _⦋0⦌} (f : Edge B B') :
    nerve.homEquiv (f.map (piZero k)) ≫ reductionClass hθ B' =
      reductionClass hθ B ≫ nerve.homEquiv ((f.map (reducedPoints k)).map (piZero k)) := by
  have := animatedAlgebras.quasicategory k
  have h := homMk_component_square θ hθ.1 hθ.2.1 f
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        (MapEdge.component θ hθ.1 hθ.2.1 B).toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (animatedAlgebras k))
        (f.map (reducedPoints k)).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (f.map (𝟙 (animatedAlgebras k)))
    (MapEdge.component θ hθ.1 hθ.2.1 B') d).2 (h.symm.trans hd.symm)
  exact (nerve.homEquiv_comp (t.map (piZero k))).trans (nerve.homEquiv_comp (s.map (piZero k))).symm

/-- Where the components are reduced the maps are isomorphisms. -/
theorem isIso_reductionClass (hθ : IsReductionTransformation k θ)
    (B : (animatedAlgebras k) _⦋0⦌)
    [IsReduced (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k)] :
    IsIso (reductionClass hθ B) := by
  obtain ⟨hs, hk⟩ := surjective_and_ker_eq_nilradical_homEquiv
    (e := (MapEdge.component θ hθ.1 hθ.2.1 B).map (piZero k)) (hθ.2.2 B)
  have hk' : RingHom.ker (reductionClass hθ B).hom =
      nilradical (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k) := hk
  rw [nilradical_eq_zero, Ideal.zero_eq_bot] at hk'
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 hk', hs⟩

/-- The image of an invertible edge is an isomorphism. -/
theorem isIso_homEquiv_map {X : SSet.{u + 1}} (F : X ⟶ nerve (CommAlgCat.{u} k))
    {x y : X _⦋0⦌} {e : Edge x y} (he : InfinityCat.IsInvertibleEdge e) :
    IsIso (nerve.homEquiv (e.map F)) :=
  isIso_homEquiv_of_isInvertibleEdge (he.map F)

end animatedAlgebras

namespace animatedAlgebras

variable [Field k] [CharZero k] {θ θ' : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}

omit [CharZero k] in
/-- The components of an animated algebra equivalent to the discrete polynomial algebra are
reduced. -/
theorem isReduced_piZero_of_edge {A : (animatedAlgebras k) _⦋0⦌}
    {g : Edge A ((ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))}
    (hg : InfinityCat.IsInvertibleEdge g) :
    IsReduced (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k) := by
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have := isIso_homEquiv_of_isInvertibleEdge (hg.map (piZero k))
  let j : nerveEquiv ((piZero k).app _ A) ≅ CommAlgCat.of k (Polynomial k) :=
    asIso (nerve.homEquiv (g.map (piZero k))) ≪≫ eqToIso (congrArg
      (fun φ : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) =>
        nerveEquiv (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))) hΦ) ≪≫
      ε.app _
  exact isReduced_of_injective j.hom.hom (ConcreteCategory.bijective_of_isIso j.hom).1

/-- At an algebra whose components are the polynomials in one variable and whose endomorphisms all
come from edges, the map does not depend on the transformation. -/
theorem reductionClass_eq_of_iso (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') {b : (animatedAlgebras k) _⦋0⦌}
    (i : (nerveEquiv ((piZero k).app _ b) : CommAlgCat.{u} k) ≅ CommAlgCat.of k (Polynomial k))
    (hf : ∀ v : (nerveEquiv ((piZero k).app _ b) : CommAlgCat.{u} k) ⟶ nerveEquiv _,
      ∃ f : Edge b b, nerve.homEquiv (f.map (piZero k)) = v) :
    reductionClass hθ b = reductionClass hθ' b := by
  have hred : IsReduced (nerveEquiv ((piZero k).app _ b) : CommAlgCat.{u} k) :=
    isReduced_of_injective i.hom.hom (ConcreteCategory.bijective_of_isIso i.hom).1
  have := isIso_reductionClass hθ b
  have := isIso_reductionClass hθ' b
  refine (IsIso.comp_inv_eq _).1 ?_ |>.trans (Category.id_comp _)
  refine eq_id_of_forall_comm i _ fun v => ?_
  obtain ⟨f, rfl⟩ := hf v
  have e₂ : nerve.homEquiv ((f.map (reducedPoints k)).map (piZero k)) ≫
      inv (reductionClass hθ' b) =
        inv (reductionClass hθ' b) ≫ nerve.homEquiv (f.map (piZero k)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, reductionClass_naturality hθ' f,
      IsIso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv (reductionClass hθ' b))
    (reductionClass_naturality hθ f)).trans ((Category.assoc _ _ _).trans
      ((congrArg (reductionClass hθ b ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))

/-- **The map to the reduced components of the line does not depend on the transformation.** -/
theorem reductionClass_eq (hθ : IsReductionTransformation k θ)
    (hθ' : IsReductionTransformation k θ') {A : (animatedAlgebras k) _⦋0⦌}
    {g : Edge A ((ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))}
    (hg : InfinityCat.IsInvertibleEdge g) : reductionClass hθ A = reductionClass hθ' A := by
  obtain ⟨Φ, ⟨ε⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have hU : nerveEquiv ((piZero k).app _ ((ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))) =
        Φ.obj (CommAlgCat.of k (Polynomial k)) :=
    congrArg (fun φ : nerve (CommAlgCat.{u} k) ⟶ nerve (CommAlgCat.{u} k) =>
      nerveEquiv (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))) hΦ
  have hb := reductionClass_eq_of_iso hθ hθ' (eqToIso hU ≪≫ ε.app _) fun v => by
    -- every endomorphism comes from an edge
    let h : CommAlgCat.of k (Polynomial k) ⟶ CommAlgCat.of k (Polynomial k) :=
      (eqToIso hU ≪≫ ε.app _).inv ≫ v ≫ (eqToIso hU ≪≫ ε.app _).hom
    refine ⟨(nerve.edgeMk h).map (ofAlgebraFunctor k), ?_⟩
    have := homEquiv_map_eq_of_eq hΦ (nerve.edgeMk h)
    rw [homEquiv_map_nerveMap, nerve.homEquiv_edgeMk] at this
    refine this.trans ?_
    have hn : Φ.map h = ε.hom.app _ ≫ h ≫ ε.inv.app _ := (NatIso.naturality_2 ε h).symm
    change eqToHom hU ≫ Φ.map h ≫ eqToHom hU.symm = v
    rw [hn]
    simp [h]
  have hA := reductionClass_naturality hθ g
  rw [hb, reductionClass_naturality hθ' g] at hA
  have := isIso_homEquiv_map (piZero k) (hg.map (reducedPoints k))
  exact ((cancel_mono _).1 hA).symm

end animatedAlgebras

end DerivedGeometry

end
