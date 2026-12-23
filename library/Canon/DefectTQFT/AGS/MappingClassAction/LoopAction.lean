import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FurtherTheory.AGS.MarkedAction
import Canon.Lemmas.FurtherTheory.AGS.ModuliRestriction
import Mathlib.Algebra.Algebra.Equiv

/-!
# The action of the mapping classes on the loop algebra and on the moduli algebra

The automorphism of the free group on the loops that belongs to a mapping class acts on the loop
algebra by the monodromies of the images of the loops, and, through the projection to the moduli
algebra, on the moduli algebra, after Alekseev and Schomerus.

## Main definitions

* `DefectTQFT.AGS.IsInducedEndomorphism θ P F ρ φ`: `φ` is the endomorphism of the loop algebra
  induced by `ρ`.
* `DefectTQFT.AGS.loopAction hθ F g m`: the action of the mapping class group of the surface without
  the disc on the loop algebra.
* `DefectTQFT.AGS.moduliAction hπ`: the action of its pure elements on the moduli algebra.
* `DefectTQFT.AGS.MappingClassAction θ F g K e π H`: the action of the mapping classes on the
  moduli algebra.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open FurtherTheory.AGS (IsMonodromyEndomorphism)

noncomputable section

namespace DefectTQFT.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The endomorphism `φ` of the loop algebra is induced by the automorphism `ρ` of the free group on
the loops: one assignment `M` gives every element `w` its monodromy, and `φ` carries `M w` to
`M (ρ w)`. Equivalently `φ` carries some monodromy of every element to one of its image
(`DefectTQFT.isInducedEndomorphism_iff`). An element has only one monodromy, by
`DefectTQFT.curveMonodromy_unique`. For the standard graph of a surface less a disc, a ribbon twist
`θ` with a root `κ` and an automorphism `ρ` that fixes the loop round the disc, as those of mapping
classes do, this is the formula of the source: `φ` carries the monodromy of `w` that `κ` normalises
to that of `ρ w` (`FurtherTheory.AGS.isMonodromyEndomorphism_iff`).

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: an endomorphism of algebras; invertibility is not required here, the automorphisms of `MappingClassAction` being invertible by their type; `ρ` may be any endomorphism of the free group, a mapping class giving the one by which it acts on the loops. -/
def IsInducedEndomorphism {n : ℕ} (θ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) (ρ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (φ : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F) : Prop :=
  ∃ M : FreeGroup (Fin n) → _root_.AGS.Monodromy (GluingPattern.algebra P F).X,
    (∀ w, IsCurveMonodromy θ P F w (M w)) ∧
      ∀ w V, M w V ≫ φ.hom = M (ρ w) V

variable [Preadditive C]

section

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C]

/-- The mapping class group `M(g,m; B)` acts on the loop algebra of a modular category in exactly
one way such that `ρ` carries the monodromy of every element `w` to that of `ρ w`. -/
theorem existsUnique_loopAction {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular k θ)
    (F : BraidedCategory.CoendAlgebra C) (g m : ℕ) :
    ∃! Φ : boundaryMod g m →* Aut (_root_.AGS.graphAlgebra F g m), ∀ ρ : boundaryMod g m,
      IsMonodromyEndomorphism θ (_root_.AGS.graphPattern g m) F ρ.1.toMonoidHom (Φ ρ).hom :=
  FurtherTheory.AGS.existsUnique_monodromyAction hθ F (R := markedBoundaryWord g) rfl
    (fun _ => rfl) fun _ hρ => hρ

/-- The action of the mapping class group `M(g,m; B)` of the surface without a disc on the loop
algebra of a modular category with the twist `θ`: the automorphism of `ρ` carries the monodromy of
every element `w` of the fundamental group to that of `ρ w`.

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: elements of `M(g,m; B)` are given by their automorphisms of the free group on the loops, as in `IsLift`; products act as composites. -/
def loopAction {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModular k θ) (F : BraidedCategory.CoendAlgebra C)
    (g m : ℕ) : boundaryMod g m →* Aut (_root_.AGS.graphAlgebra F g m) :=
  (existsUnique_loopAction hθ F g m).choose

end

/-- The pure mapping class group `PM(g,m; B)`: the elements of `M(g,m; B)` that keep every marked
point. -/
def pureBoundaryMod (g m : ℕ) : Subgroup (boundaryMod g m) where
  carrier := {ρ | IsPureLift g m ρ.1}
  one_mem' := fun _ => IsConj.refl _
  mul_mem' := fun {ρ _} h h' j => (ρ.1.toMonoidHom.map_isConj (h' j)).trans (h j)
  inv_mem' := fun {ρ} h j => by simpa using ((ρ⁻¹).1.toMonoidHom.map_isConj (h j)).symm

variable [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {F : BraidedCategory.CoendAlgebra C} {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
  {π : (𝟙_ C ⟶ (_root_.AGS.graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}

/-- The pure mapping class group `PM(g,m; B)` acts on the moduli algebra `𝔸` in exactly one way such
that the projection `π` onto `𝔸` carries its action on the loop algebra to the one on `𝔸`. -/
theorem existsUnique_moduliAction (hπ : IsModuliProjection ℂ θ F g K π) :
    ∃! α : pureBoundaryMod g m →* (𝔸 ≃ₐ[ℂ] 𝔸), ∀ ρ x,
      α ρ (π x) = π (x ≫ (loopAction hπ.1 F g m ρ.1).hom.hom) := by
  obtain ⟨hθ, -, κ, M, hκ, hM, hc, -⟩ := hπ
  exact FurtherTheory.AGS.existsUnique_pureAction hθ (R := markedBoundaryWord g) rfl (fun _ => rfl)
    (r := fun ρ => ρ.1.1) (fun ρ => ρ.1.2.1) (fun ρ => ρ.2)
    (Φ := (loopAction hθ F g m).comp (pureBoundaryMod g m).subtype)
    (fun ρ => (existsUnique_loopAction hθ F g m).choose_spec.1 ρ.1) hκ hM hc

/-- The action of the pure mapping class group `PM(g,m; B)` on the moduli algebra `𝔸`: its action on
the loop algebra, restricted through the projection `π` onto `𝔸`. -/
def moduliAction (hπ : IsModuliProjection ℂ θ F g K π) : pureBoundaryMod g m →* (𝔸 ≃ₐ[ℂ] 𝔸) :=
  (existsUnique_moduliAction hπ).choose

/-- The action of the mapping classes of a surface with punctures on its moduli algebra `𝔸`, onto
which `π` projects the invariant elements of the loop algebra.  The group `H` of the pure mapping
classes, which keep every puncture, acts on `𝔸`: the class of `f` acts as every element of
`PM(g,m; B)` over `f` does.

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: the mapping class group is that of diffeomorphisms of the punctured surface up to smooth isotopy, `H` its subgroup `PM(g,m)` of the classes with a lift keeping every puncture, all classes for `m = 0`; elements of `M(g,m; B)` are given by their automorphisms, as in `IsLift`. -/
structure MappingClassAction {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S]
    (θ : 𝟭 C ≅ 𝟭 C) (F : BraidedCategory.CoendAlgebra C) (g : ℕ) {m : ℕ}
    (K : Fin m → TensorCat.SimpleClass C) {o : Manifold.Orientation (𝓡 2) S}
    (e : FatGraph (_root_.AGS.graphPattern g m) o) {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
    (π : (𝟙_ C ⟶ (_root_.AGS.graphAlgebra F g m).X) →ₗ[ℂ] 𝔸)
    (H : Subgroup (Surface.Mod o (∅ : Set S))) where
  /-- The map `π` is the projection onto the moduli algebra. -/
  isModuliProjection : IsModuliProjection ℂ θ F g K π
  /-- The classes in `H` are the pure ones. -/
  mem_iff (f : Surface.diffeoGroup o (∅ : Set S)) :
    QuotientGroup.mk f ∈ H ↔ ∃ ρ : pureBoundaryMod g m, IsLift g m e f ρ.1.1
  /-- The action on the moduli algebra. -/
  onModuliAlgebra : H →* (𝔸 ≃ₐ[ℂ] 𝔸)
  /-- A class acts on the moduli algebra as every pure element over it. -/
  onModuliAlgebra_mk (f : Surface.diffeoGroup o (∅ : Set S)) (hf : QuotientGroup.mk f ∈ H)
    (ρ : pureBoundaryMod g m) (hρ : IsLift g m e f ρ.1.1) :
    onModuliAlgebra ⟨_, hf⟩ = moduliAction isModuliProjection ρ

end DefectTQFT.AGS
