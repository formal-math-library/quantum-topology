import Canon.CategoryTheory.Monoidal.Tannakian
import Canon.CategoryTheory.Linear.Semisimple

universe w v₁ v₂ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

section

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (D : Type u₂) [Category.{v₂} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- A *fibre functor* on `C` with values in the tensor category `D`: a `k`-linear, exact
(preserving finite limits and colimits), faithful symmetric tensor functor `C ⥤ D`. For
`C = Rep(G)` and `D = mod•-A` this is Ginzburg's `Γ_P`; for `D = Vect` the neutral case.
See more: Ginzburg, Perverse sheaves on a loop group and Langlands' duality, §7.2, unnumbered (p. 78).
Catalogue: rt-def-fibre-functor. -/
structure FiberFunctorWithValues where
  /-- The underlying functor. -/
  toFunctor : C ⥤ D
  /-- The symmetric tensor-functor structure. -/
  [braided : toFunctor.Braided]
  /-- Additivity. -/
  [additive : toFunctor.Additive]
  /-- `k`-linearity. -/
  [linear : toFunctor.Linear k]
  /-- Faithfulness. -/
  [faithful : toFunctor.Faithful]
  /-- Left exactness. -/
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  /-- Right exactness. -/
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]

attribute [instance] FiberFunctorWithValues.braided FiberFunctorWithValues.additive
  FiberFunctorWithValues.linear FiberFunctorWithValues.faithful
  FiberFunctorWithValues.preservesFiniteLimits FiberFunctorWithValues.preservesFiniteColimits

/-- A *`G`-torsor* (principal object) in the Tannakian category `S`, for `C = Rep(G)`: an exact
faithful `k`-linear tensor functor `ρ : Rep(G) ⥤ S`. For `S = Rep(ϖ₁(X, x))` these are the
representations `ϖ₁(X, x) → G` up to conjugacy, and principal `G`-bundles with extra structure.
See more: Simpson, Higgs bundles and local systems, §6 (Principal objects), unnumbered (p. 82).
Catalogue: rt-def-torsor-principal-g-bundle. -/
abbrev TannakianTorsor : Type _ := FiberFunctorWithValues k C D

end

/-- A *family of fibre functors* on `S` indexed by `Y`: an exact faithful tensor functor
`ω_Y : S ⥤ D` to the category `D` of (continuous, `C^∞`, analytic, locally constant or algebraic)
vector bundles on `Y`, such that each `ω_y = fib y ∘ ω_Y` (fibre at `y`) is exact and faithful,
hence a fibre functor.
See more: Simpson, Higgs bundles and local systems, §6, p. 83, prose.
Catalogue: rt-def-family-fiber-functors-parametrized-space-y. -/
structure FiberFunctorFamily (k : Type w) [Field k] (S : Type u₁) [Category.{v₁} S] [Preadditive S]
    [Linear k S] [MonoidalCategory S] [BraidedCategory S] (Y : Type u₃) (D : Type u₂)
    [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    (fib : Y → D ⥤ FGModuleCat.{w} k) [∀ y, (fib y).Braided] [∀ y, (fib y).Additive]
    [∀ y, (fib y).Linear k] extends FiberFunctorWithValues k S D where
  /-- Each `ω_y` is faithful. -/
  faithful_fiber (y : Y) : (toFunctor ⋙ fib y).Faithful
  /-- Each `ω_y` is left exact. -/
  preservesFiniteLimits_fiber (y : Y) : PreservesFiniteLimits (toFunctor ⋙ fib y)
  /-- Each `ω_y` is right exact. -/
  preservesFiniteColimits_fiber (y : Y) : PreservesFiniteColimits (toFunctor ⋙ fib y)

/-- A *`(G, v)`-torsor in `C`*: a tensor functor `p : Rep(G) ⥤ C` (`D = Rep(G)`) with a
`v`-structure `ψ_p : p ∘ v ≅ v ∘ p` (a tensor isomorphism), such that the fibre functor
`ω_x ∘ p` with its `v`-structure `ψ_{p,x} = ψ_x ∘ ω_x(ψ_p)` is isomorphic to `(ω_G, ψ_G)`.
Here `D` and `C` are `k`-linear braided categories, and the canonical fibre functor `ω_G` of
`Rep(G)` and the fibre functor `ω_x` of `C` at the base point are fibre functors with values in
`Vect_k` (`FiberFunctorWithValues`: exact, faithful, `k`-linear symmetric tensor functors).
The `v` of `Vect_k` is a tensor functor, and the `v`-structures `ψ_G`, `ψ_x` of these tensor
functors are tensor isomorphisms.
The `v`-structures are indexed by a type `ι`, as for `VTorsor`: `ι = Unit` for `v = C`, `σ` or
`τ`, and `ι = Fin 3` for `v = (C, σ, τ)`, where a `v`-structure is three isomorphisms `ψ^C`,
`ψ^σ`, `ψ^τ`. There is one `θ`, compatible with every `ψ_i`.
See more: Simpson, Higgs bundles and local systems, §6, p. 89, prose.
Catalogue: rt-def-torsor-tannakian-category-c. -/
structure VTorsorIn (k : Type w) [Field k] (ι : Type u₃) (D : Type u₁) [Category.{v₁} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] (C : Type u₂)
    [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    (vD : ι → D ⥤ D) [∀ i, (vD i).Monoidal] (vC : ι → C ⥤ C) [∀ i, (vC i).Monoidal]
    (vV : ι → FGModuleCat.{w} k ⥤ FGModuleCat.{w} k) [∀ i, (vV i).Monoidal]
    (ωG : FiberFunctorWithValues k D (FGModuleCat.{w} k))
    (ψG : ∀ i, vD i ⋙ ωG.toFunctor ≅ ωG.toFunctor ⋙ vV i) [∀ i, NatTrans.IsMonoidal (ψG i).hom]
    (ωx : FiberFunctorWithValues k C (FGModuleCat.{w} k))
    (ψx : ∀ i, vC i ⋙ ωx.toFunctor ≅ ωx.toFunctor ⋙ vV i)
    [∀ i, NatTrans.IsMonoidal (ψx i).hom] where
  /-- The tensor functor `p : Rep(G) ⥤ C`. -/
  toFunctor : D ⥤ C
  /-- Its symmetric tensor structure. -/
  [braided : toFunctor.Braided]
  /-- The `v`-structure `ψ_p : p ∘ v_i ≅ v_i ∘ p`, one for each `i`. -/
  ψ : ∀ i, vD i ⋙ toFunctor ≅ toFunctor ⋙ vC i
  /-- Each `ψ_p` is a tensor isomorphism. -/
  [isMonoidal_ψ : ∀ i, NatTrans.IsMonoidal (ψ i).hom]
  /-- Goodness: `(ω_x ∘ p, ψ_{p,x}) ≅ (ω_G, ψ_G)` as fibre functors with `v`-structure, by one
  `θ` for every `i`. -/
  good : ∃ θ : toFunctor ⋙ ωx.toFunctor ≅ ωG.toFunctor, NatTrans.IsMonoidal θ.hom ∧
    ∀ (i : ι) (X : D), θ.hom.app ((vD i).obj X) ≫ (ψG i).hom.app X =
      (ωx.toFunctor.map ((ψ i).hom.app X) ≫ (ψx i).hom.app (toFunctor.obj X)) ≫
        (vV i).map (θ.hom.app X)

attribute [instance] VTorsorIn.braided VTorsorIn.isMonoidal_ψ

/-- An object `V` of a neutral Tannakian category over a field `k` of characteristic `0` is
*reductive* (its monodromy group `M(V, ω)` is reductive): every `V^{⊗m} ⊗ (V^∨)^{⊗n}` is
semisimple, so every object of `⟨V⟩` (subquotients of these) is semisimple.
See more: Simpson, Higgs bundles and local systems, §6, p. 69, prose.
Catalogue: rt-def-reductive-object. -/
def IsReductiveObject (k : Type w) [Field k] [CharZero k] {C : Type u₁} [Category.{v₁} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] [RightRigidCategory C] [NeutralTannakianCategory k C] (V : C) : Prop :=
  ∀ m n : ℕ, IsSemisimpleObject ((fun X => V ⊗ X)^[m] ((fun X => Vᘁ ⊗ X)^[n] (𝟙_ C)))

end CategoryTheory

/-- A *Cartan triple* `(C, σ, τ)` on an abstract group `G`, as group automorphisms only:
commuting involutive automorphisms `σ`, `τ` of `G`, with `C = στ = τσ`. In the source `G` is a
complex reductive group, `σ` and `τ` are antilinear, `σ` is a real form and `τ` a compact real
form. Antilinearity and the compact-real-form condition are not encoded (an abstract group has
neither), so this is wider than the source's notion: `σ = τ = 1` is allowed.
See more: Simpson, Higgs bundles and local systems, p. 92, prose.
Catalogue: rt-def-torsor-2. -/
structure CartanTriple (G : Type u₁) [Group G] where
  /-- The involution `σ`. -/
  σ : MulAut G
  /-- The involution `τ`. -/
  τ : MulAut G
  σ_mul_σ : σ * σ = 1
  τ_mul_τ : τ * τ = 1
  σ_mul_τ : σ * τ = τ * σ

/-- The involution `C = στ` of a Cartan triple.
See more: Simpson, Higgs bundles and local systems, p. 92, prose.
Catalogue: rt-def-torsor-2. -/
def CartanTriple.c {G : Type u₁} [Group G] (K : CartanTriple G) : MulAut G := K.σ * K.τ

/-- A *`(G, v)`-torsor* (group-theoretic): a representation `ρ : Γ → G` (`Γ = ϖ₁(X, x)`, or its
reductive quotient) compatible with the `v`-structures `v` on `Γ` and `w` on `G`.
See more: Simpson, Higgs bundles and local systems, §6, p. 89, prose.
Catalogue: rt-def-torsor-3. -/
structure VTorsor {ι : Type u₃} {Γ : Type u₁} {G : Type u₂} [Group Γ] [Group G]
    (v : ι → MulAut Γ) (w : ι → MulAut G) where
  /-- The representation `ρ`. -/
  toHom : Γ →* G
  map_apply (i : ι) (γ : Γ) : toHom (v i γ) = w i (toHom γ)

namespace VTorsor

variable {ι : Type u₃} {Γ : Type u₁} {G : Type u₂} [Group Γ] [Group G] {v : ι → MulAut Γ}
  {w : ι → MulAut G}

/-- An isomorphism `ρ ⟶ ρ'` of `(G, v)`-torsors: `g ∈ G^v` with `g ρ = ρ' g`.
See more: Simpson, Higgs bundles and local systems, §6, p. 89, prose.
Catalogue: rt-def-torsor-3. -/
@[ext]
structure Hom (p q : VTorsor v w) where
  /-- The element `g`. -/
  elem : G
  fixed (i : ι) : w i elem = elem
  comm (γ : Γ) : elem * p.toHom γ = q.toHom γ * elem

/-- The groupoid of `(G, v)`-torsors; `g : ρ ⟶ ρ'` then `h : ρ' ⟶ ρ''` compose to `h g`.
See more: Simpson, Higgs bundles and local systems, §6, p. 89, prose.
Catalogue: rt-def-torsor-3. -/
instance : Groupoid (VTorsor v w) where
  Hom := Hom
  id p := ⟨1, fun i => map_one _, fun γ => by rw [one_mul, mul_one]⟩
  comp f g := ⟨g.elem * f.elem, fun i => by rw [map_mul, f.fixed, g.fixed],
    fun γ => by rw [mul_assoc, f.comm, ← mul_assoc, g.comm, mul_assoc]⟩
  id_comp f := Hom.ext (mul_one _)
  comp_id f := Hom.ext (one_mul _)
  assoc f g h := Hom.ext (mul_assoc _ _ _).symm
  inv f := ⟨f.elem⁻¹, fun i => by rw [map_inv, f.fixed],
    fun γ => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, f.comm, mul_inv_cancel_right]⟩
  inv_comp f := Hom.ext (mul_inv_cancel _)
  comp_inv f := Hom.ext (inv_mul_cancel _)

end VTorsor

/-- Catalogue: rt-def-torsor-2. -/
abbrev CartanTorsor {Γ : Type u₁} {G : Type u₂} [Group Γ] [Group G] (K : CartanTriple Γ)
    (L : CartanTriple G) : Type _ :=
  VTorsor ![K.c, K.σ, K.τ] ![L.c, L.σ, L.τ]
