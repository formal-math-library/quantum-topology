import Canon.AGS.ModuliAlgebra
import Canon.DefectTQFT.AGS.FatGraph
import Canon.FurtherTheory.AGS.CurveMonodromy
import Canon.Surface.Basic
import Canon.Surface.MappingClassGroup

/-!
# Moduli algebras and lifts of mapping classes

The moduli algebra of a surface with marked points is a `*`-algebra onto which the gauge invariant
elements of the loop algebra project.  A diffeomorphism of a surface with punctures and a fat graph
lifts to an automorphism of the free group on the loops that fixes the loop around the cilium.  Both
are after Alekseev and Schomerus.

## Main definitions

* `DefectTQFT.AGS.IsModuliProjection k θ F g K π`: `π` is the projection of the invariant elements
  of the loop algebra of genus `g` to the moduli algebra with the labels `K`.
* `DefectTQFT.AGS.boundaryMod g m`: the mapping class group of the surface without the disc, by its
  automorphisms of the free group on the loops.
* `DefectTQFT.AGS.IsLiftAlong g e f ρ`: `ρ` lifts `f` along a map, without marked points.
* `DefectTQFT.AGS.IsLift g m e f ρ`: `ρ` lifts `f` for a fat graph with `m` punctures.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.AGS

/-- Over a complex modular category with the twist `θ`, the linear map `π` is the projection of the
gauge invariant elements `A_{g,m}` of the loop algebra of genus `g` with `m` marked points onto the
moduli algebra `𝔸` for the labels `K`, for `k = ℂ` their quotient by the flatness relations
(`Supplements.AGS.isModuliProjection_iff_relations`).  It projects onto the part cut out by `χ⁰`
of the loop around the cilium and by `χ^(K ν)` of the loop `M_ν` around the `ν`-th marked point.
The algebra `𝔸` has a `*` to which `π` carries the one that adjoints of the morphisms give to the
loop algebra.

The source's `*`, for which the adjoint of the matrix `M` of a loop is `κ⁻¹ R M⁻¹ R⁻¹ κ`
(`FurtherTheory.AGS.IsSourceStar`), is on the invariant elements the one used here
(`FurtherTheory.AGS.star_value_eq`).  So `π` carries it to a `*` of `𝔸`
(`FurtherTheory.AGS.exists_star_of_isModuliProjection`), the only one that `π` respects
(`DefectTQFT.AGS.IsModuliProjection.existsUnique_star`).

See more: alekseev-schomerus-representation-theory-chern p.36
See more: alekseev-schomerus-representation-theory-chern p.14
See more: alekseev-schomerus-representation-theory-chern p.39
Convention: `π` gives `𝔸` its `*`: one for all adjoints making the category unitary (the source's symmetry has some), any if none do; `k` is `ℂ`, or `ℝ` in it; `θ⁻¹` is the source's `v`, `κ` any root of it; the graph has the loops `M_m, …, M_1`, so `K` is reversed; `π` is `x ↦ χ⁰ ∏ χ^(K ν) x` up to isomorphism. -/
def IsModuliProjection (k : Type w) [RCLike k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [Linear ℂ C]
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (θ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C)
    (g : ℕ) {m : ℕ} (K : Fin m → TensorCat.SimpleClass C) {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]
    (π : (𝟙_ C ⟶ (_root_.AGS.graphAlgebra F g m).X) →ₗ[k] 𝔸) : Prop :=
  TensorCat.IsModular ℂ θ ∧ (∀ (a : k) {X Y : C} (f : X ⟶ Y), a • f = RCLike.map k ℂ a • f) ∧
    ∃ (κ : 𝟭 C ≅ 𝟭 C) (M : _root_.AGS.Monodromy (_root_.AGS.graphAlgebra F g m).X),
      κ ≪≫ κ = θ.symm ∧ _root_.AGS.IsBoundaryMonodromy κ F g m M ∧
        _root_.AGS.IsCornerMap k (_root_.AGS.markedProjection ℂ κ F g (K ∘ Fin.rev) M) π ∧
        ∃ (_ : StarRing 𝔸) (_ : StarModule k 𝔸),
          ∀ [TensorCat.IsFusion ℂ C] [TensorCat.DaggerCategory C]
            [TensorCat.IsUnitaryBraidedFusion C] s, _root_.AGS.IsGraphStar κ F g m s →
              ∀ x, π (_root_.AGS.invariantStar s x) = star (π x)

/-- The element of the free group on the loops of the standard graph of genus `g` with `m` marked
points that runs around the cilium: the product of `a b⁻¹ a⁻¹ b` over the handles, followed by
the loops around the marked points, in their order. -/
def markedBoundaryWord (g : ℕ) : (m : ℕ) → FreeGroup (Fin (2 * g + m))
  | 0 => boundaryWord g
  | m + 1 => FreeGroup.map Fin.castSucc (markedBoundaryWord g m) *
      FreeGroup.of (Fin.last (2 * g + m))

/-- The mapping class group `M(g,m; B)` of the surface of genus `g` with `m` punctures and without
a disc, whose boundary `B` stays fixed pointwise, by its action on the fundamental group, the free
group on the loops of the standard graph: the automorphisms that fix the element around the
cilium and permute the loops around the punctures up to conjugation. -/
def boundaryMod (g m : ℕ) : Subgroup (MulAut (FreeGroup (Fin (2 * g + m)))) where
  carrier := {ρ | ρ (markedBoundaryWord g m) = markedBoundaryWord g m ∧
    ∃ σ : Equiv.Perm (Fin m), ∀ j, IsConj (ρ (FreeGroup.of (Fin.natAdd (2 * g) j)))
      (FreeGroup.of (Fin.natAdd (2 * g) (σ j)))}
  one_mem' := ⟨rfl, 1, fun _ => IsConj.refl _⟩
  mul_mem' := fun {ρ ρ'} h h' => ⟨by rw [MulAut.mul_apply, h'.1, h.1],
    h.2.choose * h'.2.choose, fun j =>
      (ρ.toMonoidHom.map_isConj (h'.2.choose_spec j)).trans (h.2.choose_spec _)⟩
  inv_mem' := fun {ρ} h => ⟨(MulEquiv.symm_apply_eq ρ).2 h.1.symm, h.2.choose⁻¹, fun j => by
    have h' := (ρ⁻¹).toMonoidHom.map_isConj (h.2.choose_spec (h.2.choose⁻¹ j))
    simpa using h'.symm⟩

/-- The automorphism `ρ` of the free group on the loops keeps every marked point: it carries the
loop around each to a conjugate of that loop. -/
def IsPureLift (g m : ℕ) (ρ : MulAut (FreeGroup (Fin (2 * g + m)))) : Prop :=
  ∀ j : Fin m, IsConj (ρ (FreeGroup.of (Fin.natAdd (2 * g) j)))
    (FreeGroup.of (Fin.natAdd (2 * g) j))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Along the map `e` of the graph to `S` the homeomorphism `f` acts on the fundamental group by the
automorphism `ρ` of the free group on the loops: for some path `γ` from the image of the vertex
back to it the action of `f` on the fundamental group of `S` at the vertex, brought back along
`γ`, carries every element `a` to `ρ a`. -/
def IsInducedAlong {n : ℕ} {P : GluingPattern n} (e : C(GluingPattern.Carrier.{0} P, S))
    (f : S ≃ₜ S) (ρ : MulAut (FreeGroup (Fin n))) : Prop :=
  ∃ γ : Path (f (e (basePoint P))) (e (basePoint P)),
    ∀ a, FundamentalGroup.Concat.map e rfl (graphClassHom _ (ρ a)) =
      FundamentalGroup.Concat.basepointChange γ
        (FundamentalGroup.Concat.map (f : C(S, S)) rfl
          (FundamentalGroup.Concat.map e rfl (graphClassHom _ a)))

/-- The automorphism `ρ` of the free group on the loops lifts the homeomorphism `f` along the map
`e`: it fixes the element around the cilium, and `f` acts by it on the fundamental group. -/
def IsLiftAlong (g : ℕ) (e : C(GluingPattern.Carrier.{0} (standardPattern g), S)) (f : S ≃ₜ S)
    (ρ : MulAut (FreeGroup (Fin (2 * g)))) : Prop :=
  ρ (boundaryWord g) = boundaryWord g ∧ IsInducedAlong e f ρ

variable [T2Space S]

/-- The plaquette of the fat graph `e` in which the cilium ends has no puncture. -/
def IsCiliumFilled {n : ℕ} {P : GluingPattern n} {o : Manifold.Orientation (𝓡 2) S}
    (e : FatGraph P o) : Prop :=
  ∀ x ∈ closure (e.toMap '' cilium P), x ∉ Set.range e.toMap →
    IsCompact (connectedComponentIn (Set.range e.toMap)ᶜ x)

/-- On the surface `S` of genus `g` with `m` punctures, the automorphism `ρ` of the free group on
the loops of the standard fat graph `e` is an element of the mapping class group `M(g,m; B)` of the
surface without a disc over the class of the diffeomorphism `f`, which may permute the punctures.
These automorphisms are the actions, on the fundamental group of the surface without the disc, of
the diffeomorphisms that fix its boundary pointwise and are isotopic to `f` on `S`
(`DefectTQFT.AGS.isLift_iff_exists_compl_disc`).  The disc is filled in where the cilium ends, so
this plaquette has no puncture, and `ρ` gives the action of `f` on the fundamental group of `S` up
to a change of base point.

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: `S` is the punctured surface, punctures not its points; an element of `M(g,m; B)` is given by its automorphism of the free group of the loops, fixing the boundary element and permuting the puncture loops up to conjugation; it lies over `f` when both act alike on `π₁(S)` up to change of base point. -/
def IsLift (g m : ℕ) {o : Manifold.Orientation (𝓡 2) S}
    (e : FatGraph (_root_.AGS.graphPattern g m) o) (f : Surface.diffeoGroup o (∅ : Set S))
    (ρ : MulAut (FreeGroup (Fin (2 * g + m)))) : Prop :=
  Surface.IsOfType S g 0 m ∧ IsCiliumFilled e ∧ ρ ∈ boundaryMod g m ∧
    IsInducedAlong e.toMap (f : S ≃ₜ S) ρ

end DefectTQFT.AGS
