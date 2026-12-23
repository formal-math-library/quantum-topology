import Canon.Geometry.Manifold.RiemannSurface.Basic

open TopologicalSpace

universe u v w

/-- A sheaf of `k`-algebras (of functions) on a topological space `X`: for each open `U ⊆ X` a
`k`-subalgebra `𝒪(U)` of the functions `U → k`, stable under restriction to smaller opens, such
that a function on `U` whose restrictions to the members of an open cover of `U` are sections is a
section (gluing).
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gathmann, Algebraic Geometry (class notes 2021), Ch. 4, Convention 4.2; Definition 4.1(c).
Catalogue: nt-def-sheaf-of-algebras. -/
structure SheafOfAlgebras (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] where
  /-- The `k`-algebra `𝒪(U)` of sections over the open set `U`. -/
  sections (U : Opens X) : Subalgebra k (U → k)
  /-- Restriction: `f ∈ 𝒪(U)` and `V ⊆ U` imply `f|_V ∈ 𝒪(V)`. -/
  restrict_mem {U V : Opens X} (h : V ≤ U) {f : U → k} (hf : f ∈ sections U) :
    (fun x : V => f ⟨x, h x.2⟩) ∈ sections V
  /-- Gluing: a function on `U` that is near every point of `U` a section is a section. -/
  mem_of_locally {U : Opens X} (f : U → k)
    (hf : ∀ x : U, ∃ (V : Opens X) (_ : x.1 ∈ V) (h : V ≤ U),
      (fun y : V => f ⟨y, h y.2⟩) ∈ sections V) : f ∈ sections U

namespace SheafOfAlgebras

variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
  {X' : Type w} [TopologicalSpace X']

/-- The open subset `{x ∈ Y | x ∈ U}` of `X` underlying an open subset `U` of the subspace `Y`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562; Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: nt-def-restriction-sheaf. -/
def ambientOpen (Y : Opens X) (U : Opens Y) : Opens X where
  carrier := {x | ∃ h : x ∈ Y, (⟨x, h⟩ : Y) ∈ U}
  is_open' := by
    convert Y.isOpen.isOpenMap_subtype_val _ U.isOpen using 1
    ext x
    exact ⟨fun ⟨h, hx⟩ => ⟨_, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩

/-- A point `x` of `X` lies in `ambientOpen Y U` exactly when `x ∈ Y` and `x`, as a point of `Y`,
lies in `U`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562; Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: nt-def-restriction-sheaf. -/
@[simp]
lemma mem_ambientOpen {Y : Opens X} {U : Opens Y} {x : X} :
    x ∈ ambientOpen Y U ↔ ∃ h : x ∈ Y, (⟨x, h⟩ : Y) ∈ U :=
  Iff.rfl

/-- The restriction `𝒪|Y` of a sheaf of `k`-algebras `𝒪` on `X` to an open subset `Y`: the sheaf on
`Y` with `(𝒪|Y)(U) = 𝒪(U)` for `U ⊆ Y` open, a function on `U` read on the same points of `X`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562; Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: nt-def-restriction-sheaf. -/
def restrict (O : SheafOfAlgebras k X) (Y : Opens X) : SheafOfAlgebras k Y where
  sections U :=
    { carrier := {g | (fun x : ambientOpen Y U => g ⟨⟨x.1, Exists.fst x.2⟩, Exists.snd x.2⟩) ∈
        O.sections (ambientOpen Y U)}
      mul_mem' := fun ha hb => (O.sections _).mul_mem ha hb
      add_mem' := fun ha hb => (O.sections _).add_mem ha hb
      algebraMap_mem' := fun c => (O.sections _).algebraMap_mem c }
  restrict_mem {U V} h g hg := by
    refine O.restrict_mem (U := ambientOpen Y U) ?_ hg
    rintro x ⟨hY, hV⟩
    exact ⟨hY, h hV⟩
  mem_of_locally {U} g hg := by
    refine O.mem_of_locally _ fun x => ?_
    obtain ⟨V, hV, hVU, hgV⟩ := hg ⟨⟨x.1, Exists.fst x.2⟩, Exists.snd x.2⟩
    refine ⟨ambientOpen Y V, ⟨_, hV⟩, ?_, hgV⟩
    rintro y ⟨hY, hyV⟩
    exact ⟨hY, hVU hyV⟩

/-- A continuous map `φ : X → X'` is a morphism of ringed spaces `(X, 𝒪) → (X', 𝒪')` if for every
open `U' ⊆ X'` and every `f ∈ 𝒪'(U')` the function `f ∘ φ` lies in `𝒪(φ⁻¹(U'))`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gathmann, Algebraic Geometry (class notes 2021), Ch. 4, Convention 4.2; Definition 4.1(c).
Catalogue: nt-def-morphism-of-ringed-spaces. -/
def IsHom (O : SheafOfAlgebras k X) (O' : SheafOfAlgebras k X') (φ : C(X, X')) : Prop :=
  ∀ ⦃U' : Opens X'⦄ ⦃f : U' → k⦄, f ∈ O'.sections U' →
    (fun x : Opens.comap φ U' => f ⟨φ x, x.2⟩) ∈ O.sections (Opens.comap φ U')

/-- A morphism of ringed spaces `(X, 𝒪) → (X', 𝒪')`: a continuous map `X → X'` such that, for
every open `U' ⊆ X'` and every `f ∈ 𝒪'(U')`, composing `f` with the map gives a section of `𝒪`
over the preimage of `U'`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gathmann, Algebraic Geometry (class notes 2021), Ch. 4, Convention 4.2; Definition 4.1(c).
Catalogue: nt-def-morphism-of-ringed-spaces. -/
structure Hom (O : SheafOfAlgebras k X) (O' : SheafOfAlgebras k X') extends C(X, X') where
  /-- Composition with the map sends sections of `𝒪'` to sections of `𝒪`. -/
  isHom : IsHom O O' ⟨toFun, continuous_toFun⟩

/-- An isomorphism of ringed spaces `(X, 𝒪) ≅ (X', 𝒪')`: a homeomorphism `φ : X ≃ₜ X'` such that
`φ` and `φ⁻¹` are both morphisms of ringed spaces.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gathmann, Algebraic Geometry (class notes 2021), Ch. 4, Convention 4.2; Definition 4.1(c).
Catalogue: nt-def-isomorphism-of-ringed-spaces. -/
structure Iso (O : SheafOfAlgebras k X) (O' : SheafOfAlgebras k X') extends X ≃ₜ X' where
  /-- The homeomorphism `φ` is a morphism `(X, 𝒪) → (X', 𝒪')`. -/
  isHom_toFun : IsHom O O' ⟨toFun, continuous_toFun⟩
  /-- The inverse `φ⁻¹` is a morphism `(X', 𝒪') → (X, 𝒪)`. -/
  isHom_invFun : IsHom O' O ⟨invFun, continuous_invFun⟩

/-- The sheaf of holomorphic functions on `ℂ`: `𝒪(U)` is the `ℂ`-algebra of functions `f : U → ℂ`
on the open set `U ⊆ ℂ` that are holomorphic, i.e. whose extension by zero to `ℂ` is
complex-differentiable at every point of `U`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562; Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: nt-def-standard-ringed-space. -/
noncomputable def holomorphicFunctions : SheafOfAlgebras ℂ ℂ where
  sections U :=
    { carrier := {f | DifferentiableOn ℂ (Function.extend Subtype.val f 0) U}
      mul_mem' := fun {f g} hf hg => (DifferentiableOn.mul hf hg).congr fun x hx => by
        have e (φ : U → ℂ) : Function.extend Subtype.val φ 0 x = φ ⟨x, hx⟩ :=
          Subtype.val_injective.extend_apply φ 0 ⟨x, hx⟩
        simp only [e, Pi.mul_apply]
      add_mem' := fun {f g} hf hg => (DifferentiableOn.add hf hg).congr fun x hx => by
        have e (φ : U → ℂ) : Function.extend Subtype.val φ 0 x = φ ⟨x, hx⟩ :=
          Subtype.val_injective.extend_apply φ 0 ⟨x, hx⟩
        simp only [e, Pi.add_apply]
      algebraMap_mem' := fun c => (differentiableOn_const c).congr fun x hx => by
        have e (φ : U → ℂ) : Function.extend Subtype.val φ 0 x = φ ⟨x, hx⟩ :=
          Subtype.val_injective.extend_apply φ 0 ⟨x, hx⟩
        simp only [e, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }
  restrict_mem {U V} h f hf := by
    refine (DifferentiableOn.mono hf fun x hx => h hx).congr fun x hx => ?_
    have eV (φ : V → ℂ) : Function.extend Subtype.val φ 0 x = φ ⟨x, hx⟩ :=
      Subtype.val_injective.extend_apply φ 0 ⟨x, hx⟩
    have eU (φ : U → ℂ) : Function.extend Subtype.val φ 0 x = φ ⟨x, h hx⟩ :=
      Subtype.val_injective.extend_apply φ 0 ⟨x, h hx⟩
    rw [eV, eU]
  mem_of_locally {U} f hf := by
    intro x hx
    obtain ⟨V, hxV, hVU, hV⟩ := hf ⟨x, hx⟩
    have hV' : DifferentiableOn ℂ (Function.extend Subtype.val (fun y : V => f ⟨y, hVU y.2⟩) 0)
      V := hV
    refine ((hV'.differentiableAt (V.isOpen.mem_nhds hxV)).congr_of_eventuallyEq ?_)
      |>.differentiableWithinAt
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    have eV (φ : V → ℂ) : Function.extend Subtype.val φ 0 y = φ ⟨y, hy⟩ :=
      Subtype.val_injective.extend_apply φ 0 ⟨y, hy⟩
    have eU (φ : U → ℂ) : Function.extend Subtype.val φ 0 y = φ ⟨y, hVU hy⟩ :=
      Subtype.val_injective.extend_apply φ 0 ⟨y, hVU hy⟩
    rw [eV, eU]

/-- The standard ringed space `(V, 𝒪_V)` on an open subset `V` of `ℂ`: `𝒪_V(U)` is the `ℂ`-algebra
of holomorphic functions `U → ℂ` for every open `U ⊆ V`, i.e. the restriction to `V` of the sheaf of
holomorphic functions on `ℂ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 16.
See more: Gallier, The Classification Theorem for Compact Surfaces And A Detour On Fractals,
arXiv:0805.0562; Benedetti, Lectures on Differential Topology, arXiv:1907.10297.
Catalogue: nt-def-standard-ringed-space. -/
noncomputable def standardRingedSpace (V : Opens ℂ) : SheafOfAlgebras ℂ V :=
  holomorphicFunctions.restrict V

end SheafOfAlgebras
