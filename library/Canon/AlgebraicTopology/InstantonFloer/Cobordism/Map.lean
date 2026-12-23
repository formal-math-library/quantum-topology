import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Cobordism maps in instanton Floer homology

Signed counts of isolated points of moduli spaces, the maps of chain groups and of homology that
they give, and the same for families of metrics and perturbations, also over a simplicial set.
-/

open AlgebraicTopology

namespace InstantonFloer.Cobordism

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ β, InvolutiveNeg (Λ₀ β)]

/-- The map of chain groups of one oriented point between the critical points `β₁` and `β₀`: it
carries the summand of `β₁` to that of `β₀` by the bijection `e` of the orientations, and the other
summands to zero. -/
def pointMap {β₁ : Cr₁} {β₀ : Cr₀} (e : Λ₁ β₁ ≃ Λ₀ β₀) (he : ∀ o, e (-o) = -e o) :
    FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  (DirectSum.of (fun β => oddFunctions (Λ₀ β)) β₀).comp
    ((oddFunctions.map e he).toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom β₁))

variable (Λ₁ Λ₀) in
/-- The orientations of a family of isolated points of moduli spaces: the critical points at the two
ends of every point and the bijection between the orientations of these two. -/
structure OrientedPoints (P : Type) where
  /-- The critical point at the first end. -/
  src : P → Cr₁
  /-- The critical point at the second end. -/
  tgt : P → Cr₀
  /-- The bijection of the orientations of the critical points. -/
  e : ∀ p, Λ₁ (src p) ≃ Λ₀ (tgt p)
  he : ∀ p o, e p (-o) = -e p o

/-- The map of chain groups that counts the points with their signs: the sum of the maps of all
points. -/
def OrientedPoints.count {P : Type} [Fintype P] (O : OrientedPoints Λ₁ Λ₀ P) :
    FloerChainGroup Λ₁ →+ FloerChainGroup Λ₀ :=
  ∑ p, pointMap (O.e p) (O.he p)

variable {M₁ M₀ B₁ B₀ : Type} [Fintype M₁] [Fintype M₀] [TopologicalSpace B₁]
  [TopologicalSpace B₀]

/-- A finite family of oriented points whose count commutes with the Floer differentials. -/
structure CobordismMap (D₁ : FloerData Λ₁ M₁ B₁) (D₀ : FloerData Λ₀ M₀ B₀) (P : Type)
    [Fintype P] extends OrientedPoints Λ₁ Λ₀ P where
  comm : toOrientedPoints.count.comp (floerDifferential D₁) =
    (floerDifferential D₀).comp toOrientedPoints.count

/-- The map of instanton Floer homology that the count gives. -/
def CobordismMap.homologyMap {D₁ : FloerData Λ₁ M₁ B₁} {D₀ : FloerData Λ₀ M₀ B₀} {P : Type}
    [Fintype P] (c : CobordismMap D₁ D₀ P) :
    InstantonFloerHomology D₁ →+ InstantonFloerHomology D₀ :=
  QuotientAddGroup.map _ _ ((c.count.comp (floerDifferential D₁).ker.subtype).codRestrict _
    fun x => by
      change floerDifferential D₀ (c.count x.1) = 0
      rw [← AddMonoidHom.comp_apply, ← c.comm, AddMonoidHom.comp_apply,
        AddMonoidHom.mem_ker.1 x.2, map_zero])
    fun x hx => by
      obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1 hx)
      refine AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2
        (AddMonoidHom.mem_range.2 ⟨c.count y, ?_⟩))
      change _ = c.count x.1
      rw [← hy, ← AddMonoidHom.comp_apply, ← c.comm, AddMonoidHom.comp_apply]

set_option quotPrecheck false in
local notation "𝐇₁" Y => ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)

/-- The group of the restrictions to `Y`, along `i`, of the homomorphisms in `φ` from the first
homology of the cobordism to `ZMod 2`. -/
noncomputable def restrictPhi {Y Wt : Type} [TopologicalSpace Y] [TopologicalSpace Wt]
    (i : C(Y, Wt)) (φ : AddSubgroup ((𝐇₁ Wt) →+ ZMod 2)) : AddSubgroup ((𝐇₁ Y) →+ ZMod 2) :=
  φ.map { toFun := fun f => f.comp (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom i)).hom.toAddMonoidHom
          map_zero' := AddMonoidHom.ext fun _ => rfl
          map_add' := fun _ _ => AddMonoidHom.ext fun _ => rfl }

variable {EG G : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace G]

variable {𝒜 Ω Ω' Ω₂ U₁ U₀ : Type} [AddCommGroup Ω] [Module ℝ Ω] [AddTorsor Ω 𝒜]
  [AddCommGroup Ω'] [Module ℝ Ω'] [AddCommGroup Ω₂] [Module ℝ Ω₂] [AddCommGroup U₁] [Module ℝ U₁]
  [AddCommGroup U₀] [Module ℝ U₀]

/-- The perturbation of the equation at the member `γ` of a family: the primary terms `V₁` and `V₀`
of the ends are the same for all members, the secondary terms `V₁'` and `V₀'` depend on `γ`. -/
def familyPerturbation (c : EndCutoffs) (ext₁ : (ℝ → U₁) →ₗ[ℝ] Ω') (ext₀ : (ℝ → U₀) →ₗ[ℝ] Ω')
    (V₁ : 𝒜 → ℝ → U₁) (V₁' : G → 𝒜 → ℝ → U₁) (V₀ : 𝒜 → ℝ → U₀) (V₀' : G → 𝒜 → ℝ → U₀)
    (γ : G) : 𝒜 → Ω' :=
  perturbation c ext₁ ext₀ V₁ (V₁' γ) V₀ (V₀' γ)

variable {𝒢 : Type} [Group 𝒢] [MulAction 𝒢 𝒜]

variable (𝒢₁ : Subgroup 𝒢) in
/-- The moduli space of a family of metrics and perturbations over `G`: the pairs of a class of
connections and a member `γ` of the family such that the class lies in the moduli space of `γ`. -/
def parametrizedModuliSpace (A₀ : 𝒜) (L : Submodule ℝ Ω) (F : 𝒜 → Ω₂)
    (proj : G → Ω₂ →ₗ[ℝ] Ω') (pert : G → 𝒜 → Ω') :
    Set (ConfigurationSpace 𝒢₁ A₀ L × G) :=
  {p | p.1 ∈ moduliSpace 𝒢₁ A₀ L (fun A => proj p.2 (F A)) (pert p.2)}

variable {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- The connection `A` solves the equation of the member `γ` of a family, and the derivatives `D` in
the direction of the connections and `Dγ` in that of the family together are surjective. -/
def IsParametrizedRegular (F : 𝒜 → Ω₂) (proj : G → Ω₂ →ₗ[ℝ] Ω') (pert : G → 𝒜 → Ω')
    (D : G → 𝒜 → E' →L[ℝ] F') (Dγ : G → 𝒜 → EG →L[ℝ] F') (A : 𝒜) (γ : G) : Prop :=
  IsPerturbedASD (fun A => proj γ (F A)) (pert γ) A ∧
    Function.Surjective ((D γ A).coprod (Dγ γ A))

end InstantonFloer.Cobordism

namespace InstantonFloer.Cobordism

open Simplicial
open scoped TensorProduct

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ β, InvolutiveNeg (Λ₀ β)] {M₁ M₀ B₁ B₀ : Type}
  [Fintype M₁] [Fintype M₀] [TopologicalSpace B₁] [TopologicalSpace B₀]

/-- The counts of the moduli spaces of a family over a simplicial set `X`: for every simplex with an
orientation a finite family of oriented points. The counts over the vertices commute with the Floer
differentials, and the count over a simplex is a homotopy for the alternating sum of those over its
faces. -/
structure SimplicialFamilyMaps (X : SSet.{0}) (D₁ : FloerData Λ₁ M₁ B₁)
    (D₀ : FloerData Λ₀ M₀ B₀) where
  /-- The two orientations of a simplex. -/
  ξ : ∀ d, X _⦋d⦌ → Type
  [neg : ∀ d σ, InvolutiveNeg (ξ d σ)]
  two : ∀ d σ (o o' : ξ d σ), o' = o ∨ o' = -o
  ne_neg : ∀ d σ (o : ξ d σ), o ≠ -o
  nonempty : ∀ d σ, Nonempty (ξ d σ)
  /-- The orientation of a face that an orientation of the simplex gives. -/
  face : ∀ d (i : Fin (d + 2)) (σ : X _⦋d + 1⦌), ξ (d + 1) σ ≃ ξ d (X.δ i σ)
  face_neg : ∀ d i σ (o : ξ (d + 1) σ), face d i σ (-o) = -face d i σ o
  face_face : ∀ d (i j : Fin (d + 2)) (_ : i ≤ j) (σ : X _⦋d + 2⦌) (o : ξ (d + 2) σ),
    HEq (face d i _ (face (d + 1) j.succ σ o)) (face d j _ (face (d + 1) i.castSucc σ o))
  /-- The isolated points over a simplex. -/
  P : ∀ d, X _⦋d⦌ → Type
  [fintype : ∀ d σ, Fintype (P d σ)]
  /-- The orientations of these points, for an orientation of the simplex. -/
  pts : ∀ d σ, ξ d σ → OrientedPoints Λ₁ Λ₀ (P d σ)
  count_neg : ∀ d σ (o : ξ d σ), (pts d σ (-o)).count = -(pts d σ o).count
  comm_zero : ∀ σ (o : ξ 0 σ), (pts 0 σ o).count.comp (floerDifferential D₁) =
    (floerDifferential D₀).comp (pts 0 σ o).count
  chainHomotopy : ∀ d σ (o : ξ (d + 1) σ),
    (∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • (pts d (X.δ i σ) (face d i σ o)).count) +
      ((-1 : ℤ) ^ (d + 1)) • (pts (d + 1) σ o).count.comp (floerDifferential D₁) =
    (floerDifferential D₀).comp (pts (d + 1) σ o).count

attribute [instance] SimplicialFamilyMaps.neg SimplicialFamilyMaps.fintype

variable {X : SSet.{0}} {D₁ : FloerData Λ₁ M₁ B₁} {D₀ : FloerData Λ₀ M₀ B₀}

open Classical in
/-- The boundary map of the chains of `X` with coefficients in the orientations of the simplices:
the alternating sum over the faces. -/
noncomputable def SimplicialFamilyMaps.boundary (F : SimplicialFamilyMaps X D₁ D₀) (d : ℕ) :
    (DirectSum (X _⦋d + 1⦌) fun σ => oddFunctions (F.ξ (d + 1) σ)) →+
      DirectSum (X _⦋d⦌) fun σ => oddFunctions (F.ξ d σ) :=
  DirectSum.toAddMonoid fun σ => ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (DirectSum.of (fun τ => oddFunctions (F.ξ d τ)) (X.δ i σ)).comp
      (oddFunctions.map (F.face d i σ) (F.face_neg d i σ)).toAddMonoidHom

open Classical in
/-- The map from the chains of `X` of dimension `d`, tensored with the Floer chains of the first
end, to the Floer chains of the second end that the counts give. -/
noncomputable def SimplicialFamilyMaps.chainMap (F : SimplicialFamilyMaps X D₁ D₀) (d : ℕ) :
    (DirectSum (X _⦋d⦌) fun σ => oddFunctions (F.ξ d σ)) ⊗[ℤ] FloerChainGroup Λ₁ →+
      FloerChainGroup Λ₀ :=
  (TensorProduct.lift (DirectSum.toModule ℤ _ _ fun σ =>
    LinearMap.smulRight ((Pi.evalAddMonoidHom (fun _ => ℤ) (F.nonempty d σ).some).comp
      (oddFunctions (F.ξ d σ)).subtype).toIntLinearMap
      (F.pts d σ (F.nonempty d σ).some).count.toIntLinearMap)).toAddMonoidHom

end InstantonFloer.Cobordism
