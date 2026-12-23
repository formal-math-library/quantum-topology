import Canon.AlgebraicGeometry.GIT.Quotient
import Canon.Topology.Sheaves.LocalSystem.Monodromy
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

universe u

open CategoryTheory

open scoped commutatorElement

namespace AlgebraicGeometry.Space

variable {k : CommRingCat.{u}}

/-- The representation variety `Hom(Γ, G)`: its functor of points `A ↦ Hom(Γ, G(A))`.
See more: ben-zvi-nadler-betti, §3.1, unnumbered.
See more: bzbj-quantum-character-varieties, §1.3, unnumbered, p. 6.
See more: agkrrv-restricted-variation, §4.6.3, unnumbered.
See more: simpson-moduli-ii, p. 11, prose (§6, "The Betti moduli spaces").
Catalogue: rt-def-representation-variety. -/
def representations (Γ : Type u) [Group Γ] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Space k where
  obj A := Γ →* G.obj A
  map f := ↾fun ρ => (G.map f).hom.comp ρ
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => MonoidHom.ext fun _ => by
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.CompTriple.comp_eq,
      TypeCat.ofHom_apply, id_apply]
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => MonoidHom.ext fun _ => by
    simp only [Functor.map_comp, GrpCat.hom_comp, TypeCat.ofHom_apply, MonoidHom.coe_comp,
      Function.comp_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

variable (Γ : Type u) [Group Γ] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The general linear group functor `A ↦ GL_n(A)`.
See more: simpson-moduli-ii, p. 11, prose (§6, "The Betti moduli spaces").
Catalogue: rt-con-representation-variety-scheme-hom. -/
noncomputable def generalLinear (n : ℕ) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Matrix.GeneralLinearGroup (Fin n) A)
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map f.hom.toRingHom)
  map_id _ := GrpCat.hom_ext Matrix.GeneralLinearGroup.map_id
  map_comp _ _ := GrpCat.hom_ext (Matrix.GeneralLinearGroup.map_comp _ _)

/-- The action `g · ρ = g ρ g⁻¹` of `G` on `Hom(Γ, G)` by conjugation (`Ad(G)`).
See more: agkrrv-restricted-variation, §4.6.3, unnumbered.
See more: simpson-moduli-ii, p. 11, prose (§6, "The Betti moduli spaces").
Catalogue: rt-con-representation-variety. -/
def conjAction : GroupAction G (representations Γ G) where
  smul A g (ρ : Γ →* G.obj A) := MonoidHom.mk' (fun γ => g * ρ γ * g⁻¹) fun a b => by
    simp only [map_mul, mul_assoc, inv_mul_cancel_left]
  one_smul A (ρ : Γ →* G.obj A) := MonoidHom.ext fun γ => by
    simp only [one_mul, inv_one, mul_one, MonoidHom.mk'_apply]
  mul_smul A g h (ρ : Γ →* G.obj A) := MonoidHom.ext fun γ => by
    simp only [mul_assoc, mul_inv_rev, MonoidHom.mk'_apply]
  naturality {A _} f g (ρ : Γ →* G.obj A) := MonoidHom.ext fun γ =>
    (by simp only [map_mul, map_inv] :
      G.map f (g * ρ γ * g⁻¹) = G.map f g * G.map f (ρ γ) * (G.map f g)⁻¹)

variable {Γ G}

/-- The `G`-invariant functions `inv_G R` on a representation scheme `Spec R`: those `f` with
`φ(f) = φ'(f)` whenever the points `φ, φ'` of `Spec R` give conjugate representations.
See more: agkrrv-restricted-variation, §4.6.3, unnumbered.
See more: simpson-1992-higgs-local-systems, p. 21, prose.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-con-betti-moduli-space. -/
def conjInvariants {R : CommAlgCat.{u} k} (e : (representations Γ G).CorepresentableBy R) :
    Subalgebra k R :=
  ⨅ (A : CommAlgCat.{u} k) (g : G.obj A) (φ : R ⟶ A),
    AlgHom.equalizer φ.hom (e.homEquiv.symm ((conjAction Γ G).smul A g (e.homEquiv φ))).hom

/-- The Betti moduli space (character variety) `M_B = Hom(Γ, G) // Ad(G) = Spec (inv_G R)`.
See more: simpson-1992-higgs-local-systems, p. 21, prose.
See more: simpson-moduli-ii, p. 12, prose (§6).
See more: simpson-moduli-i, p. 47, prose (Introduction).
Catalogue: rt-def-betti-moduli-space-representations. -/
noncomputable def characterVariety {R : CommAlgCat.{u} k}
    (e : (representations Γ G).CorepresentableBy R) : Scheme.{u} :=
  Spec (.of (conjInvariants e))

variable (G) in
/-- The representation variety of a genus-`g` surface group:
`{(x₁, y₁, …, x_g, y_g) ∈ G^{2g} | [x₁, y₁] ⋯ [x_g, y_g] = e}`, the fibre of the product of
commutators `G^{2g} → G` over `e`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (11.1), §11.1.2.
See more: ben-zvi-sakellaridis-venkatesh-relative, §11.3(i), unnumbered, prose.
Catalogue: rt-def-representation-variety-2. -/
def surfaceRepresentations (g : ℕ) : Space k where
  obj A := {x : Fin g → G.obj A × G.obj A // (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod = 1}
  map f := ↾fun x => ⟨fun i => (G.map f (x.1 i).1, G.map f (x.1 i).2), by
    simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
      map_one] using congrArg (G.map f).hom x.2⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => by
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply, Prod.mk.eta,
      Subtype.coe_eta, TypeCat.ofHom_apply, id_apply])
  map_comp f f' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun i => by
    simp only [Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply,
      TypeCat.ofHom_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk])

/-- The Betti representation space `R_B(X, x, G) = Hom(π₁(X^an, x), G)`; `R_B(X, x, n)` for
`G = GL_n`.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-betti-representation-space-r-b. -/
noncomputable def bettiRepresentationSpace (X : Over (Spec (.of ℂ))) (x : ComplexPoints X)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) : Space (.of ℂ) :=
  representations (FundamentalGroup (ComplexPoints X) x) G

variable (Γ G) in
/-- The action `γ · ρ = ρ ∘ μ(γ)⁻¹` of `π` on `Hom(Γ, G)` through `μ : π → Aut(Γ)`.
See more: simpson-moduli-ii, p. 56-57, prose (§9).
Catalogue: rt-def-betti-representation-space-r-b-hom. -/
def precompAction {π : Type u} [Group π] (μ : π →* MulAut Γ) :
    GroupAction ((Functor.const _).obj (GrpCat.of π)) (representations Γ G) where
  smul A γ (ρ : Γ →* G.obj A) := MonoidHom.mk' (fun δ => ρ ((μ γ).symm δ)) fun a b => by
    simp only [map_mul]
  one_smul A (ρ : Γ →* G.obj A) := MonoidHom.ext fun δ => by
    simp only [map_one, MulAut.one_def, MulEquiv.refl_symm, MulEquiv.refl_apply,
      MonoidHom.mk'_apply]
  mul_smul A γ γ' (ρ : Γ →* G.obj A) := MonoidHom.ext fun δ => by
    simp only [Functor.const_obj_obj, map_mul, MulAut.mul_def, MulEquiv.symm_trans_apply,
      MonoidHom.mk'_apply]
  naturality _ _ _ := MonoidHom.ext fun _ => rfl

/-- The relative Betti representation space `R_B(X/S, ξ, G)` of `f : X^an → S^an` with section
`ξ`, at `t`: the monodromy `π₁(S, t) → Aut(π₁(X_t, ξ(t)))` (each `[γ]` acts by the end-map `h` of a
lift `Φ` of `γ` to `X` starting at `X_t ⊆ X` and tracing `ξ ∘ γ`), acting on `R(Γ, G)` via
`precompAction`.
See more: simpson-moduli-ii, p. 56-57, prose (§9).
Catalogue: rt-def-betti-representation-space-r-b-hom. -/
structure RelativeBettiRepresentationSpace {E S : TopCat.{u}} (f : E ⟶ S) (ξ : S ⟶ E)
    (hξ : ∀ s, f (ξ s) = s) (t : S) where
  /-- The monodromy `π₁(S, t) → Aut(π₁(X_t, ξ(t)))`. -/
  lift : FundamentalGroup S t →* MulAut (FundamentalGroup {z : E // f z = t} ⟨ξ t, hξ t⟩)
  /-- Each value is transport along a lift of the loop following the section. -/
  isTransport : ∀ γ : Path t t, ∃ (Φ : C(unitInterval × {z : E // f z = t}, E))
    (h : C({z : E // f z = t}, {z : E // f z = t})) (hx : h ⟨ξ t, hξ t⟩ = ⟨ξ t, hξ t⟩),
    (∀ s z, f (Φ (s, z)) = γ s) ∧ (∀ z, Φ (0, z) = z.1) ∧ (∀ z, (h z).1 = Φ (1, z)) ∧
    (∀ s, Φ (s, ⟨ξ t, hξ t⟩) = ξ (γ s)) ∧ ∀ δ, lift (FundamentalGroup.fromPath (.mk γ)) δ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl _).cast hx rfl)
        (FundamentalGroup.map h _ δ)

/-- The relative Betti representation space `R_B(X/S, ξ, G)` at `t`, bundled: the representation
space `R(π₁(X_t, ξ(t)), G)` with the action `[γ] · ρ = ρ ∘ M.lift([γ])⁻¹` of `π₁(S, t)` through the
monodromy of `M` (`precompAction` at `M.lift`); `R_B(X/S, ξ, n)` for `G = GL_n`.
See more: simpson-moduli-ii, p. 56-57, prose (§9).
See more: simpson-moduli-ii, p. 14, prose (§6).
Catalogue: rt-def-betti-representation-space-r-b-hom,
rt-def-relative-betti-representation-space-r-b. -/
noncomputable def RelativeBettiRepresentationSpace.action {E S : TopCat.{u}} {f : E ⟶ S} {ξ : S ⟶ E}
    {hξ : ∀ s, f (ξ s) = s} {t : S} (M : RelativeBettiRepresentationSpace f ξ hξ t)
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    GroupAction ((Functor.const _).obj (GrpCat.of (FundamentalGroup S t)))
      (representations (FundamentalGroup {z : E // f z = t} ⟨ξ t, hξ t⟩) G) :=
  precompAction _ G M.lift

/-- The relative moduli space `M_B(X/S, G)` at `t` (so `M_B(X/S, n)` for `G = GL_n`): the action of
`π₁(S, t)` on `M_B(X_t) = Spec (inv_G R)` through the outer monodromy, `[γ]` acting by
`f ↦ f(− ∘ ψ)` for every lift `ψ ∈ Aut(Γ)` of its monodromy.
See more: simpson-moduli-ii, p. 14, prose (§6).
Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
structure RelativeBettiModuliSpace {E S : TopCat.{u}} (f : E ⟶ S) (t : S) (x : {z : E // f z = t})
    {R : CommAlgCat.{u} k}
    (e : (representations (FundamentalGroup {z : E // f z = t} x) G).CorepresentableBy R) where
  /-- The outer monodromy of the fibration. -/
  monodromy : TopCat.FiberMonodromy f t x
  /-- The action of `π₁(S, t)` on the coordinate ring of `M_B(X_t)`. -/
  action : FundamentalGroup S t →* (conjInvariants e ≃ₐ[k] conjInvariants e)
  /-- It is precomposition with any lift of the outer monodromy. -/
  action_spec : ∀ γ (ψ : MulAut (FundamentalGroup {z : E // f z = t} x)),
    (QuotientGroup.mk ψ : OuterAut _) = monodromy.toHom γ → ∀ (h : conjInvariants e)
      (A : CommAlgCat.{u} k) (φ : R ⟶ A),
      φ (action γ h : R) = e.homEquiv.symm ((e.homEquiv φ).comp ψ.toMonoidHom) h

variable (Γ G) in
/-- The character stack `Ch_G(Γ) = [Hom(Γ, G)/G]` (for `Γ = π₁(X)`: the stack `LS^Betti_G` of
Betti `G`-local systems), as the quotient prestack: objects `(A, ρ : Γ → G(A))`.
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
structure CharacterStack where
  /-- The test algebra `A`. -/
  base : CommAlgCat.{u} k
  /-- The representation `ρ : Γ → G(A)`. -/
  rep : Γ →* G.obj base

/-- A morphism `(A, ρ) ⟶ (B, σ)`: `f : A → B` and `g ∈ G(B)` with `g f_*(ρ) g⁻¹ = σ`.
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
@[ext] structure CharacterStack.Hom (ρ σ : CharacterStack Γ G) where
  /-- The map of test algebras. -/
  base : ρ.base ⟶ σ.base
  /-- The conjugating element. -/
  conj : G.obj σ.base
  /-- `g f_*(ρ) g⁻¹ = σ`. -/
  conj_spec : ∀ γ, conj * G.map base (ρ.rep γ) = σ.rep γ * conj

/-- The category structure of the character prestack.
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
instance : Category (CharacterStack Γ G) where
  Hom := CharacterStack.Hom
  id ρ := ⟨𝟙 _, 1, fun γ => by
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply, one_mul,
      mul_one]⟩
  comp m m' := ⟨m.base ≫ m'.base, m'.conj * G.map m'.base m.conj, fun γ => by
    rw [Functor.map_comp, GrpCat.comp_apply, mul_assoc, ← map_mul, m.conj_spec, map_mul,
      ← mul_assoc, m'.conj_spec, mul_assoc]⟩
  id_comp m := CharacterStack.Hom.ext (Category.id_comp _) (by simp only [map_one, mul_one])
  comp_id m := CharacterStack.Hom.ext (Category.comp_id _) (by
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply, one_mul])
  assoc m m' m'' := CharacterStack.Hom.ext (Category.assoc _ _ _) (by
    simp only [map_mul, Functor.map_comp, GrpCat.hom_comp, MonoidHom.coe_comp,
      Function.comp_apply, mul_assoc])

variable (Γ G) in
/-- The projection `Ch_G(Γ) → CommAlgCat k`, `(A, ρ) ↦ A`, `(f, g) ↦ f`: the character prestack
as a category over the test algebras (cofibred over `CommAlgCat k`, i.e. over affine schemes).
See more: glc-i-construction-functor, §0.2.3, unnumbered.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
def CharacterStack.proj : CharacterStack Γ G ⥤ CommAlgCat.{u} k where
  obj ρ := ρ.base
  map m := CharacterStack.Hom.base m
  map_id _ := rfl
  map_comp _ _ := rfl

end AlgebraicGeometry.Space
