import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Relative

/-!
# Relative cohomology classes: pull-back and values on paths

For a pair `(X, S)` this file adds to `AlgebraicTopology.relativeCohomology` the pull-back along
a continuous map of pairs and, in degree one, the value of a class on a loop and on a path whose
two ends lie in `S`.

## Main definitions

* `AlgebraicTopology.relativeCohomology.map`: the homomorphism `H^n(Y, T; A) → H^n(X, S; A)`
  induced by a continuous map `f : X → Y` with `f(S) ⊆ T`.
* `AlgebraicTopology.relativeCohomology.IsPullbackOn`: a class of the complement of a set is
  the pull-back of a class of the complement of another set along a map of the ambient spaces.
* `AlgebraicTopology.relativeCohomology.forget`: the homomorphism `H^n(X, S; A) → H^n(X; A)`.
* `AlgebraicTopology.relativeCohomology.evalLoop`: the value of a class of `H^1(X, S; A)` on a
  loop of `X`.
* `AlgebraicTopology.relativeCohomology.evalPath`: the value of a class of `H^1(X, S; A)` on a
  path of `X` from a point of `S` to a point of `S`.
* `AlgebraicTopology.singularCohomologyB.evalLoop`: the value of a class of `H^1(X; A)` on a
  loop of `X`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The pull-back of cochains along a continuous map `f : X → Y` with `f(S) ⊆ T` sends the
relative cochains of `(Y, T)` to relative cochains of `(X, S)`. -/
theorem singularCochainMap_mem_relativeCochains_of_mapsTo {S : Set X} {T : Set Y} (n : ℕ)
    (f : C(X, Y)) (hf : Set.MapsTo f S T) {φ : singularCochain Y A n}
    (hφ : φ ∈ relativeCochains R Y A T n) :
    singularCochainMap R A n f φ ∈ relativeCochains R X A S n := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff] at hφ ⊢
  intro σ hσ
  rw [singularCochainMap_apply]
  exact hφ _ fun s => hf (hσ s)

/-- The pull-back of relative cocycles along a continuous map of pairs. -/
noncomputable def relativeCocycleMap {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Set.MapsTo f S T) : relativeCocycles R Y A T n →ₗ[R] relativeCocycles R X A S n :=
  (singularCochainMap R A n f).restrict fun φ hφ =>
    ⟨singularCochainMap_mem_relativeCochains_of_mapsTo R A n f hf hφ.1,
      show singularCoboundary R X A n (singularCochainMap R A n f φ) = 0 by
        rw [← singularCochainMap_singularCoboundary,
          show singularCoboundary R Y A n φ = 0 from hφ.2, map_zero]⟩

/-- The pull-back of relative cocycles sends relative coboundaries to relative coboundaries. -/
theorem relativeCoboundaries_le_comap_relativeCocycleMap {S : Set X} {T : Set Y} (n : ℕ)
    (f : C(X, Y)) (hf : Set.MapsTo f S T) :
    (relativeCoboundaries R Y A T n).submoduleOf (relativeCocycles R Y A T n) ≤
      ((relativeCoboundaries R X A S n).submoduleOf (relativeCocycles R X A S n)).comap
        (relativeCocycleMap R A n f hf) := by
  rintro ⟨φ, hφ⟩ hb
  change singularCochainMap R A n f φ ∈ relativeCoboundaries R X A S n
  change φ ∈ relativeCoboundaries R Y A T n at hb
  cases n with
  | zero =>
    have h0 : φ = 0 := hb
    subst h0
    rw [map_zero]
    exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨ψ, hψ, rfl⟩ := hb
    exact ⟨singularCochainMap R A m f ψ,
      singularCochainMap_mem_relativeCochains_of_mapsTo R A m f hf hψ,
      (singularCochainMap_singularCoboundary R A m f ψ).symm⟩

/-- The homomorphism `f^* : H^n(Y, T; A) → H^n(X, S; A)` induced on relative singular cohomology
by a continuous map `f : X → Y` that maps `S` into `T`: the class of a relative cocycle `φ` goes
to the class of `σ ↦ φ (f ∘ σ)`.  For an inclusion of pairs it is the restriction of classes. -/
noncomputable def relativeCohomology.map {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Set.MapsTo f S T) : relativeCohomology R Y A T n →ₗ[R] relativeCohomology R X A S n :=
  Submodule.mapQ _ _ (relativeCocycleMap R A n f hf)
    (relativeCoboundaries_le_comap_relativeCocycleMap R A n f hf)

/-- The class `c` of the complement of `P` in `X`, relative to `S`, is the pull-back along the
map `f : X → Y` of the class `c'` of the complement of `Q` in `Y`, relative to `T`: the map `f`
restricts to a continuous map from the complement of `P` to the complement of `Q` which maps `S`
into `T`, and the homomorphism induced by this restriction sends `c'` to `c`. -/
def relativeCohomology.IsPullbackOn {P : Set X} {Q : Set Y} {S : Set ↥Pᶜ} {T : Set ↥Qᶜ} (n : ℕ)
    (f : X → Y) (c : relativeCohomology R ↥Pᶜ A S n) (c' : relativeCohomology R ↥Qᶜ A T n) :
    Prop :=
  ∃ (ι : C(↥Pᶜ, ↥Qᶜ)) (hι : Set.MapsTo ι S T), (∀ x, (ι x : Y) = f x) ∧
    relativeCohomology.map R A n ι hι c' = c

variable (X) in
/-- The forgetful homomorphism `H^n(X, S; A) → H^n(X; A)`: the class of a relative cocycle goes
to its class as a cocycle of `X`. -/
noncomputable def relativeCohomology.forget (S : Set X) (n : ℕ) :
    relativeCohomology R X A S n →ₗ[R] singularCohomologyB R X A n :=
  Submodule.mapQ _ _ (Submodule.inclusion (inf_le_right : relativeCocycles R X A S n ≤ _)) <| by
    rintro ⟨φ, hφ⟩ hb
    change φ ∈ singularCoboundariesB R X A n
    change φ ∈ relativeCoboundaries R X A S n at hb
    cases n with
    | zero => exact hb
    | succ m =>
      obtain ⟨ψ, -, rfl⟩ := hb
      exact ⟨ψ, rfl⟩

variable {R A}

/-- A relative `0`-cochain of `(X, S)` vanishes at the points of `S`. -/
theorem relativeCochains_zero_vertexAt {S : Set X} {ψ : singularCochain X A 0}
    (hψ : ψ ∈ relativeCochains R X A S 0) {x : X} (hx : x ∈ S) :
    ψ (SingularSimplex.vertexAt x) = 0 := by
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff] at hψ
  exact hψ _ fun s => by simpa [SingularSimplex.vertexAt] using hx

variable (R A) in
/-- The value of a class of `H^1(X, S; A)` on a loop `γ` of `X`: the value of a relative cocycle
of the class on the singular simplex of `γ`.  It does not depend on the cocycle, since the
coboundary of a `0`-cochain takes the value `0` on a loop. -/
noncomputable def relativeCohomology.evalLoop (S : Set X) {x : X} (γ : Path x x) :
    relativeCohomology R X A S 1 →ₗ[R] A :=
  Submodule.liftQ _ ((LinearMap.proj (SingularSimplex.ofPath γ)).comp (Submodule.subtype _)) <| by
    rintro ⟨φ, hφ⟩ hb
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      relativeCoboundaries, Submodule.mem_map] at hb
    obtain ⟨ψ, -, rfl⟩ := hb
    simp [singularCoboundary_zero_ofPath]

variable (R A) in
/-- The value of a class of `H^1(X, S; A)` on a path `γ` of `X` from a point of `S` to a point
of `S`: the value of a relative cocycle of the class on the singular simplex of `γ`.  It does
not depend on the cocycle, since a relative `0`-cochain vanishes at the two ends of `γ`. -/
noncomputable def relativeCohomology.evalPath (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (γ : Path x y) : relativeCohomology R X A S 1 →ₗ[R] A :=
  Submodule.liftQ _ ((LinearMap.proj (SingularSimplex.ofPath γ)).comp (Submodule.subtype _)) <| by
    rintro ⟨φ, hφ⟩ hb
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      relativeCoboundaries, Submodule.mem_map] at hb
    obtain ⟨ψ, hψ, rfl⟩ := hb
    simp [singularCoboundary_zero_ofPath, relativeCochains_zero_vertexAt hψ hx,
      relativeCochains_zero_vertexAt hψ hy]

variable (R A) in
/-- The value of a class of `H^1(X; A)` on a loop `γ` of `X`: the value of a cocycle of the
class on the singular simplex of `γ`.  It does not depend on the cocycle, since the coboundary
of a `0`-cochain takes the value `0` on a loop. -/
noncomputable def singularCohomologyB.evalLoop {x : X} (γ : Path x x) :
    singularCohomologyB R X A 1 →ₗ[R] A :=
  Submodule.liftQ _ ((LinearMap.proj (SingularSimplex.ofPath γ)).comp (Submodule.subtype _)) <| by
    rintro ⟨φ, hφ⟩ hb
    simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      singularCoboundariesB, LinearMap.mem_range] at hb
    obtain ⟨ψ, rfl⟩ := hb
    simp [singularCoboundary_zero_ofPath]

/-- The value on a loop of the class of a cocycle is the value of the cocycle on the singular
simplex of the loop. -/
theorem singularCohomologyB.evalLoop_mk {x : X} (γ : Path x x) (φ : singularCocyclesB R X A 1) :
    singularCohomologyB.evalLoop R A γ (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  rfl

/-- The value on a loop of the class of a relative cocycle is the value of the cocycle on the
singular simplex of the loop. -/
theorem relativeCohomology.evalLoop_mk (S : Set X) {x : X} (γ : Path x x)
    (φ : relativeCocycles R X A S 1) :
    relativeCohomology.evalLoop R A S γ (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  rfl

/-- The value on a path between two points of `S` of the class of a relative cocycle is the
value of the cocycle on the singular simplex of the path. -/
theorem relativeCohomology.evalPath_mk (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (γ : Path x y) (φ : relativeCocycles R X A S 1) :
    relativeCohomology.evalPath R A S hx hy γ (Submodule.Quotient.mk φ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) :=
  rfl

/-- A relative class and its image in the cohomology of `X` have the same value on a loop. -/
theorem singularCohomologyB.evalLoop_forget (S : Set X) {x : X} (γ : Path x x)
    (c : relativeCohomology R X A S 1) :
    singularCohomologyB.evalLoop R A γ (relativeCohomology.forget R X A S 1 c) =
      relativeCohomology.evalLoop R A S γ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The value of a pulled-back class on a loop is the value of the class on the image loop. -/
theorem relativeCohomology.evalLoop_map {S : Set X} {T : Set Y} (f : C(X, Y))
    (hf : Set.MapsTo f S T) {x : X} (γ : Path x x) (c : relativeCohomology R Y A T 1) :
    relativeCohomology.evalLoop R A S γ (relativeCohomology.map R A 1 f hf c) =
      relativeCohomology.evalLoop R A T (γ.map f.continuous) c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change singularCochainMap R A 1 f (φ : singularCochain Y A 1) (SingularSimplex.ofPath γ) =
    (φ : singularCochain Y A 1) (SingularSimplex.ofPath (γ.map f.continuous))
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]

/-- The value of a pulled-back class on a path between base points is the value of the class on
the image path. -/
theorem relativeCohomology.evalPath_map {S : Set X} {T : Set Y} (f : C(X, Y))
    (hf : Set.MapsTo f S T) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (c : relativeCohomology R Y A T 1) :
    relativeCohomology.evalPath R A S hx hy γ (relativeCohomology.map R A 1 f hf c) =
      relativeCohomology.evalPath R A T (hf hx) (hf hy) (γ.map f.continuous) c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change singularCochainMap R A 1 f (φ : singularCochain Y A 1) (SingularSimplex.ofPath γ) =
    (φ : singularCochain Y A 1) (SingularSimplex.ofPath (γ.map f.continuous))
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]

end AlgebraicTopology
