/-
Every pointed Riemann surface is a member of a holomorphic family.
-/
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Fibre
import Canon.Lemmas.FloerAnalysis.Stab.SewingType
import Canon.Lemmas.Vertex.MovingPoints

/-!
# The constant family of a pointed Riemann surface

The constant family of a pointed Riemann surface over an open set of parameters is a holomorphic
family, and its surfaces are isomorphic to the given one.

* `isOfType_of_hasGenus`: Riemann surfaces of genus `g` are closed surfaces of genus `g`.
* `productIso`: the surfaces of a family of points that move on a fixed surface.
* `constantFamily`: the constant family.
* `constantIso`: its surfaces are isomorphic to the given one.
* `constantMap`, `mdifferentiable_constantMap`: isomorphisms of surfaces that depend holomorphically
  on parameters give holomorphic maps of constant families.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.ConfigurationFamily

open CFT SubmersionFibre StableMappingClass.Moduli.PolygonModel

/-- A Riemann surface of genus `g` is a closed surface of genus `g`. -/
theorem isOfType_of_hasGenus {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}
    (h : Surface.HasGenus X g) : Surface.IsOfType X g 0 0 := by
  obtain ⟨B, rfl, ⟨e⟩⟩ := h
  have hB := holes_eq_zero_of_forall_isPlanarAt B fun x => by
    rw [← Surface.isPlanarAt_homeomorph_iff e.symm]
    exact FloerAnalysis.Stab.isPlanarAt_of_chartedSpace _
  exact (isOfType_closedSurface B.genus).of_homeomorph ((carrierHomeomorph B hB).symm.trans e.symm)

variable {g n k : ℕ}

/-- The surfaces of a family of points that move on a fixed surface are isomorphic to this
surface. -/
def productIso {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] (hS : Surface.IsOfType S g 0 0) (U : Opens (Fin k → ℂ)) (p : Fin n → U → S)
    (hp : ∀ i, MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (p i))
    (hinj : ∀ b, Function.Injective fun i => p i b) (b : (productFamily hS U p hp hinj).base) :
    RiemannSurface.Biholomorph S (fibre (productFamily hS U p hp hinj) b).surface.carrier where
  toFun s := ⟨(s, b), rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  mdifferentiable_toFun := by
    refine mdifferentiable_of_val (proj_eq_iff _ b) (exists_isFibredChart _) ?_
    rw [modelWithCornersSelf_prod]
    exact mdifferentiable_id.prodMk mdifferentiable_const
  mdifferentiable_invFun := by
    have h := mdifferentiable_incl (productFamily hS U p hp hinj) b
    rw [modelWithCornersSelf_prod] at h
    exact mdifferentiable_fst.comp h

variable (S : PointedRiemannSurface g n) (U : Opens (Fin k → ℂ))

/-- A pointed Riemann surface is compact. -/
theorem compactSpace_surface : CompactSpace S.surface.carrier :=
  (isOfType_of_hasGenus S.surface.hasGenus).compactSpace

/-- The **constant family** of a pointed Riemann surface. -/
def constantFamily : ConfigurationFamily g n k :=
  have := compactSpace_surface S
  productFamily (isOfType_of_hasGenus S.surface.hasGenus) U (fun i _ => S.mark i)
    (fun _ => mdifferentiable_const) fun _ => S.mark.injective

/-- The surfaces of the constant family are **isomorphic to the given surface**. -/
def constantIso (b : (constantFamily S U).base) :
    RiemannSurface.Biholomorph S.surface.carrier
      (fibre (constantFamily S U) b).surface.carrier :=
  have := compactSpace_surface S
  productIso (isOfType_of_hasGenus S.surface.hasGenus) U (fun i _ => S.mark i)
    (fun _ => mdifferentiable_const) (fun _ => S.mark.injective) b

/-- The isomorphisms with the surfaces of the constant family respect the marked points. -/
theorem constantIso_mark (b : (constantFamily S U).base) (i : Fin n) :
    (constantIso S U b).toEquiv (S.mark i) = (fibre (constantFamily S U) b).mark i :=
  rfl

variable {S} {T : PointedRiemannSurface g n} {l : ℕ} (V : Opens (Fin l → ℂ))

/-- An isomorphism of two surfaces as an isomorphism of surfaces of their constant families. -/
def constantMap (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (b : (constantFamily S U).base) (c : (constantFamily T V).base) :
    RiemannSurface.Biholomorph (fibre (constantFamily S U) b).surface.carrier
      (fibre (constantFamily T V) c).surface.carrier where
  toEquiv := ((constantIso S U b).toEquiv.symm.trans e.toEquiv).trans (constantIso T V c).toEquiv
  mdifferentiable_toFun := ((constantIso T V c).mdifferentiable_toFun.comp
    e.mdifferentiable_toFun).comp (constantIso S U b).mdifferentiable_invFun
  mdifferentiable_invFun := ((constantIso S U b).mdifferentiable_toFun.comp
    e.mdifferentiable_invFun).comp (constantIso T V c).mdifferentiable_invFun

/-- The isomorphisms of the surfaces of constant families respect the marked points. -/
theorem constantMap_mark {e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier}
    {i : Fin n} (he : e.toEquiv (S.mark i) = T.mark i) (b : (constantFamily S U).base)
    (c : (constantFamily T V).base) :
    (constantMap U V e b c).toEquiv ((fibre (constantFamily S U) b).mark i) =
      (fibre (constantFamily T V) c).mark i :=
  congrArg (constantIso T V c).toEquiv he

/-- **Isomorphisms of surfaces that depend holomorphically on parameters** give holomorphic maps of
the constant families. -/
theorem mdifferentiable_constantMap
    {a : U → RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier}
    (ha : MDifferentiable (𝓘(ℂ).prod 𝓘(ℂ, Fin k → ℂ)) 𝓘(ℂ)
      fun x : S.surface.carrier × U => (a x.2).toEquiv x.1) (c : (constantFamily T V).base) :
    MDifferentiable 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × (Fin l → ℂ))
      fun x : (constantFamily S U).total => incl (constantFamily T V) c
        ((constantMap U V (a x.2) ((constantFamily S U).proj x) c).toEquiv ⟨x, rfl⟩) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  exact ha.prodMk mdifferentiable_const

end ComplementaryLemmas.ConfigurationFamily
