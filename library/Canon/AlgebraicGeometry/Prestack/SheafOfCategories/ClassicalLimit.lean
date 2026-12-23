import Canon.AlgebraicGeometry.Prestack.SheafOfCategories.Functor
import Canon.AlgebraicGeometry.Prestack.OneAffineness
import Canon.RingTheory.FilteredRing.ClassicalLimit
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Sites.Point.Monoidal
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Topology.Sheaves.Points
import Mathlib.Topology.Sheaves.Stalks

universe w u v v'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial SSet

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] (F : Type u) [AddCommGroup F] [Module k F] [TopologicalSpace F]

/-- A *c-lattice* of a linearly topologized space `F` is an open subspace `P` with
`P/(P ∩ U)` finite-dimensional for every open subspace `U`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.14.2, unnumbered.
Catalogue: rt-def-cl-f-module-scheme-y. -/
def IsCLattice (P : Submodule k F) : Prop :=
  IsOpen (P : Set F) ∧ ∀ U : Submodule k F, IsOpen (U : Set F) →
    FiniteDimensional k (P ⧸ U.comap P.subtype)

/-- The continuous dual `F^*`, the functionals on `F` with open kernel.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.14.2, unnumbered.
Catalogue: rt-def-cl-f-module-scheme-y. -/
abbrev OpenKernelDual : Type u := {φ : Module.Dual k F // IsOpen (LinearMap.ker φ : Set F)}

/-- A `Cl_F`-module on a `k`-scheme `Y` (`k`-structure `σ`), for `F` a Tate space. This is a
`ℤ`-graded `O_Y`-module `C·` with `O_Y`-linear operators `f : C^{n+1} → C^n` for `f ∈ F` and
`φ : C^n → C^{n+1}` for `φ ∈ F^*`, both `k`-linear in the generator, with the Clifford relations
`f² = 0`, `φ² = 0` and `fφ + φf = ⟨φ, f⟩`. The action is continuous: every local section is
killed by an open subspace of `F` and by `P^⊥` for some c-lattice `P`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.14.2, unnumbered.
Catalogue: rt-def-cl-f-module-scheme-y. -/
structure CliffordModule (Y : Scheme.{u}) (σ : k →+* Γ(Y, ⊤)) where
  /-- The graded pieces `C^n`. -/
  obj (n : ℤ) : Y.Modules
  /-- The action of `f ∈ F`, of degree `-1`. -/
  lower (n : ℤ) (f : F) : obj (n + 1) ⟶ obj n
  /-- The action of `φ ∈ F^*`, of degree `+1`. -/
  raise (n : ℤ) (φ : OpenKernelDual k F) : obj n ⟶ obj (n + 1)
  lower_linear (n : ℤ) (a : k) (f f' : F) (U : Y.Opens) (s : Γ(obj (n + 1), U)) :
    (lower n (a • f + f')).app U s =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (σ a) • (lower n f).app U s +
        (lower n f').app U s
  raise_linear (n : ℤ) (a : k) (φ φ' φ'' : OpenKernelDual k F) (h : φ''.1 = a • φ.1 + φ'.1)
    (U : Y.Opens) (s : Γ(obj n, U)) : (raise n φ'').app U s =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (σ a) • (raise n φ).app U s +
        (raise n φ').app U s
  lower_sq (n : ℤ) (f : F) (U : Y.Opens) (s : Γ(obj (n + 1 + 1), U)) :
    (lower n f).app U ((lower (n + 1) f).app U s) = 0
  raise_sq (n : ℤ) (φ : OpenKernelDual k F) (U : Y.Opens) (s : Γ(obj n, U)) :
    (raise (n + 1) φ).app U ((raise n φ).app U s) = 0
  clifford (n : ℤ) (f : F) (φ : OpenKernelDual k F) (U : Y.Opens) (s : Γ(obj (n + 1), U)) :
    (lower (n + 1) f).app U ((raise (n + 1) φ).app U s) + (raise n φ).app U ((lower n f).app U s) =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (σ (φ.1 f)) • s
  lower_continuous (n : ℤ) (U : Y.Opens) (s : Γ(obj (n + 1), U)) :
    ∃ P : Submodule k F, IsOpen (P : Set F) ∧ ∀ f ∈ P, (lower n f).app U s = 0
  raise_continuous (n : ℤ) (U : Y.Opens) (s : Γ(obj n, U)) :
    ∃ P : Submodule k F, IsCLattice k F P ∧
      ∀ φ : OpenKernelDual k F, (∀ f ∈ P, φ.1 f = 0) → (raise n φ).app U s = 0

variable {k F} in
/-- `λ_P(C·)` on sections, for a c-lattice `P ⊆ F`: the `Γ(Y, U)`-submodule of `Γ(C^{n+1}, U)`
of the sections killed by every `f ∈ P` and by every `φ ∈ P^⊥ ⊆ F^*`. This is the degree-`(n+1)`
part of `λ_P(C·)` over `U`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.14.2, unnumbered.
Catalogue: rt-def-cl-f-module-scheme-y. -/
def CliffordModule.lambda {Y : Scheme.{u}} {σ : k →+* Γ(Y, ⊤)} (C : CliffordModule k F Y σ)
    (P : Submodule k F) (n : ℤ) (U : Y.Opens) : Submodule Γ(Y, U) Γ(C.obj (n + 1), U) where
  carrier := {s | (∀ f ∈ P, (C.lower n f).app U s = 0) ∧
    ∀ φ : OpenKernelDual k F, (∀ f ∈ P, φ.1 f = 0) → (C.raise (n + 1) φ).app U s = 0}
  add_mem' {s s'} hs hs' := ⟨fun f hf => by simp [hs.1 f hf, hs'.1 f hf],
    fun φ hφ => by simp [hs.2 φ hφ, hs'.2 φ hφ]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  smul_mem' r s hs := ⟨fun f hf => by simp [Modules.Hom.app_smul, hs.1 f hf],
    fun φ hφ => by simp [Modules.Hom.app_smul, hs.2 φ hφ]⟩

end AlgebraicGeometry.Scheme

/-- The fiber functor `ω_x : Sh(X) → Vect` of evaluation at a point `x`: the pullback along
`{x} ↪ X`, followed by `Sh({x}) = Vect`: the stalk at `x`, on `X.Sheaf (ModuleCat k)` (stated
as the site sheaves it unfolds to, so that `Sheaf.monoidalCategory` applies). It is a tensor
functor (`TopCat.Sheaf.stalkMonoidal`), as Simpson's fiber functor is, and on local systems in
degree `0` it is Simpson's fiber functor.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
abbrev TopCat.Sheaf.fiberFunctor (k : Type u) [Field k] {X : TopCat.{u}} (x : X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  sheafToPresheaf _ _ ⋙ TopCat.Presheaf.stalkFunctor _ x

namespace TopCat.Sheaf

open TopologicalSpace

variable (k : Type u) [Field k] {X : TopCat.{u}} (x : X)

/-- An open neighbourhood of `x` as an element of the fibre of Mathlib's point
`Opens.pointGrothendieckTopology x` of the site of `X`.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
def openNhdsToElements : OpenNhds x ⥤ (Opens.pointGrothendieckTopology x).fiber.Elements where
  obj U := ⟨U.1, ⟨⟨U.2⟩⟩⟩
  map f := ⟨(OpenNhds.inclusion x).map f, Subsingleton.elim _ _⟩

/-- The open neighbourhoods of `x` are the elements of the fibre of the point `x`.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
def openNhdsEquivElements : OpenNhds x ≌ (Opens.pointGrothendieckTopology x).fiber.Elements where
  functor := openNhdsToElements x
  inverse :=
    { obj U := ⟨U.1, U.2.down.down⟩
      map f := homOfLE (leOfHom f.1) }
  unitIso := NatIso.ofComponents fun _ => Iso.refl _
  counitIso := NatIso.ofComponents fun _ => Iso.refl _

/-- `openNhdsToElements` is final, being an equivalence.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
instance : (openNhdsToElements x).op.Final :=
  inferInstanceAs (openNhdsEquivElements x).functor.op.Final

/-- The stalk at `x` agrees with Mathlib's fibre functor `Point.presheafFiber` of the
point `Opens.pointGrothendieckTopology x`: both are colimits over the neighbourhoods of `x`.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
def stalkFunctorIsoPresheafFiber :
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x ≅
      (Opens.pointGrothendieckTopology x).presheafFiber :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ _).obj
    (CategoryOfElements.π (Opens.pointGrothendieckTopology x).fiber).op)
    (Functor.Final.colimIso (openNhdsToElements x).op)

attribute [local instance] Sheaf.monoidalCategory

/-- The tensor structure of the fiber functor `ω_x` (the stalk on sheaves of `k`-modules):
`ω_x(A ⊗ B) ≅ ω_x A ⊗ ω_x B` and `ω_x(1) ≅ k`, for the sheafified tensor product. It is Mathlib's
monoidal structure of `Point.sheafFiber`, transported along `stalkFunctorIsoPresheafFiber`.
See more: Simpson, Higgs bundles and local systems, p. 43, prose.
Catalogue: rt-con-fiber-functor-point. -/
instance stalkMonoidal :
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).Monoidal :=
  Functor.Monoidal.transport
    (F := (Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{u} k))
    (Functor.isoWhiskerLeft (sheafToPresheaf _ _) (stalkFunctorIsoPresheafFiber k x)).symm

end TopCat.Sheaf

namespace WeilSheaf

/-- For `σ ∈ W` of degree `1` and `t ∈ G` with `t m(h) t⁻¹ = m(σ h σ⁻¹)`, the extension
`g ↦ m(g σ^{-deg g}) t^{deg g}` of `m : ker deg →* G` to `W`, with `σ ↦ t`.
See more: Deligne, La conjecture de Weil II, (1.1.12), p. 152.
Catalogue: rt-con-fiber-x-functor-lisse-weil-sheaves-w-representations. -/
def extendOfDegOne {W : Type v} [Group W] {G : Type u} [Group G] (deg : W →* Multiplicative ℤ)
    {σ : W} (hσ : deg σ = Multiplicative.ofAdd 1) (m : deg.ker →* G) (t : G)
    (h : ∀ k : deg.ker, t * m k * t⁻¹ = m (MulAut.conjNormal σ k)) : W →* G :=
  have hk (g : W) : g * σ ^ (-Multiplicative.toAdd (deg g)) ∈ deg.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_zpow, hσ]
    apply Multiplicative.toAdd.injective
    simp
  have hc (a : ℤ) (k : deg.ker) : t ^ a * m k * t ^ (-a) = m (MulAut.conjNormal (σ ^ a) k) := by
    induction a using Int.induction_on generalizing k with
    | zero => simp
    | succ a ih =>
      have e : σ ^ ((a : ℤ) + 1) = σ * σ ^ (a : ℤ) := by rw [add_comm, zpow_add, zpow_one]
      rw [e, map_mul, MulAut.mul_apply, ← h, ← ih]
      group
    | pred a ih =>
      have h' (k : deg.ker) : t⁻¹ * m k * t = m (MulAut.conjNormal σ⁻¹ k) := by
        have := h (MulAut.conjNormal σ⁻¹ k)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
        rw [← this]
        group
      have e : σ ^ (-(a : ℤ) - 1) = σ⁻¹ * σ ^ (-(a : ℤ)) := by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      rw [e, map_mul, MulAut.mul_apply, ← h', ← ih]
      group
  { toFun g := m ⟨_, hk g⟩ * t ^ Multiplicative.toAdd (deg g)
    map_one' := by
      simp only [map_one, toAdd_one, neg_zero, zpow_zero, mul_one]
      exact (congrArg m (Subtype.ext rfl)).trans (map_one m)
    map_mul' g g' := by
      have hm : m ⟨_, hk (g * g')⟩ = m ⟨_, hk g⟩ *
          m (MulAut.conjNormal (σ ^ Multiplicative.toAdd (deg g)) ⟨_, hk g'⟩) := by
        rw [← map_mul]
        congr 1
        ext
        simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, toAdd_mul, neg_add]
        group
      rw [hm, ← hc, map_mul, toAdd_mul, zpow_add]
      group }

/-- The fibre-level Weil datum of the lisse Weil sheaves `𝒲` on `X₀`, with fibre functor
`ω : A ↦ A_x`. The kernel of `deg : W(X₀, x) → ℤ` is `π₁(X, x)`, which acts on `A_x` through the
monodromy `mono`. The Frobenius lift `σ` has degree `1`, and the Weil structure read on the fibre
is `frob`. Both `mono` and `frob` are natural in `A`, and `frob ∘ mono(g) ∘ frob⁻¹ = mono(σgσ⁻¹)`.
See more: Deligne, La conjecture de Weil II, (1.1.12), p. 152.
Catalogue: rt-con-fiber-x-functor-lisse-weil-sheaves-w-representations. -/
structure FiberDatum (Λ : Type u) [Field Λ] {W : Type v} [Group W] (deg : W →* Multiplicative ℤ)
    {𝒲 : Type w} [Category.{v'} 𝒲] (ω : 𝒲 ⥤ ModuleCat.{u} Λ) where
  /-- The monodromy of `π₁(X, x) = ker deg` on the fibre `A_x`. -/
  mono (A : 𝒲) : Representation Λ deg.ker (ω.obj A)
  /-- A Frobenius lift, an element of degree `1`. -/
  σ : W
  deg_σ : deg σ = Multiplicative.ofAdd 1
  /-- The Weil structure read on the fibre `A_x`. -/
  frob (A : 𝒲) : ω.obj A ≅ ω.obj A
  mono_natural {A B : 𝒲} (u : A ⟶ B) (g : deg.ker) :
    (ω.map u).hom ∘ₗ mono A g = mono B g ∘ₗ (ω.map u).hom
  frob_natural {A B : 𝒲} (u : A ⟶ B) : ω.map u ≫ (frob B).hom = (frob A).hom ≫ ω.map u
  frob_conj (A : 𝒲) (g : deg.ker) :
    (frob A).hom.hom ∘ₗ mono A g ∘ₗ (frob A).inv.hom =
      mono A ⟨σ * g * σ⁻¹, deg.normal_ker.conj_mem _ g.2 σ⟩

/-- The fibre-at-`x` functor, sending a lisse Weil sheaf to a representation of the Weil group
`W = W(X₀, x)`. The representation on `A_x` is `g ↦ mono(g σ^{-deg g}) ∘ frob^{deg g}`:
`π₁(X, x) = ker deg` acts by the monodromy and `σ` by the Weil structure. Morphisms of Weil
sheaves act equivariantly.
See more: Deligne, La conjecture de Weil II, (1.1.12), p. 152.
Catalogue: rt-con-fiber-x-functor-lisse-weil-sheaves-w-representations. -/
def FiberDatum.toRep {Λ : Type u} [Field Λ] {W : Type v} [Group W] {deg : W →* Multiplicative ℤ}
    {𝒲 : Type w} [Category.{v'} 𝒲] {ω : 𝒲 ⥤ ModuleCat.{u} Λ} (D : FiberDatum Λ deg ω) :
    𝒲 ⥤ Rep.{u} Λ W :=
  let t (A : 𝒲) : (Module.End Λ (ω.obj A))ˣ :=
    ⟨(D.frob A).hom.hom, (D.frob A).inv.hom,
      by rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id]; rfl,
      by rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id]; rfl⟩
  let ρ (A : 𝒲) : Representation Λ W (ω.obj A) :=
    (Units.coeHom _).comp (extendOfDegOne deg D.deg_σ (Representation.asGroupHom (D.mono A)) (t A)
      fun k => Units.ext (by
        rw [Units.val_mul, Units.val_mul, Representation.asGroupHom_apply,
          Representation.asGroupHom_apply, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        change (D.frob A).hom.hom ∘ₗ D.mono A k ∘ₗ (D.frob A).inv.hom = _
        rw [D.frob_conj]
        exact congrArg _ (Subtype.ext (MulAut.conjNormal_apply _ _).symm)))
  have hT {A B : 𝒲} (u : A ⟶ B) (n : ℤ) :
      (ω.map u).hom ∘ₗ (↑(t A ^ n) : Module.End Λ (ω.obj A)) = ↑(t B ^ n) ∘ₗ (ω.map u).hom := by
    have h1 : (ω.map u).hom ∘ₗ (D.frob A).hom.hom = (D.frob B).hom.hom ∘ₗ (ω.map u).hom := by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, D.frob_natural]
    have h2 : (ω.map u).hom ∘ₗ (D.frob A).inv.hom = (D.frob B).inv.hom ∘ₗ (ω.map u).hom := by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
      congr 1
      rw [Iso.inv_comp_eq, ← Category.assoc, ← D.frob_natural, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
      exact congrArg (LinearMap.comp _) h1 |>.trans rfl
    | pred n ih =>
      rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc]
      exact congrArg (LinearMap.comp _) h2 |>.trans rfl
  { obj A := Rep.of (ρ A)
    map {A B} u := Rep.ofHom
      { toLinearMap := (ω.map u).hom
        isIntertwining' g := by
          change (ω.map u).hom ∘ₗ (_ * _) = (_ * _) ∘ₗ (ω.map u).hom
          rw [Representation.asGroupHom_apply, Representation.asGroupHom_apply,
            Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
            D.mono_natural, LinearMap.comp_assoc, hT, LinearMap.comp_assoc] }
    map_id A := by
      ext
      simp
    map_comp u u' := by
      ext
      simp }

/-- The representation of `W(X₀, x)` on the fibre `A_x` of a lisse Weil sheaf `A`: the object part
of the fibre-at-`x` functor, `g ↦ mono(g σ^{-deg g}) ∘ frob^{deg g}`.
See more: Deligne, La conjecture de Weil II, (1.1.12), p. 152.
Catalogue: rt-con-fiber-x-functor-lisse-weil-sheaves-w-representations. -/
def FiberDatum.rep {Λ : Type u} [Field Λ] {W : Type v} [Group W] {deg : W →* Multiplicative ℤ}
    {𝒲 : Type w} [Category.{v'} 𝒲] {ω : 𝒲 ⥤ ModuleCat.{u} Λ} (D : FiberDatum Λ deg ω) (A : 𝒲) :
    Representation Λ W (ω.obj A) :=
  (D.toRep.obj A).ρ

end WeilSheaf

namespace HarishChandraPair

variable (k : Type u) [CommRing k]

/-- The morphism `ā^cl : (Sym̄ g)^g → P(g, K)`: the class modulo the closed ideal `J = Sym̄ g · k`
of a `g`-invariant (`Z`) in the completed symmetric algebra `S = Sym̄ g`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
section reference ending in 1.2.7, (17).
Catalogue: rt-con-morphisms-cl-infinite-dimensional-setting. -/
def classicalCenterMap {S : Type v} [CommRing S] [Algebra k S] (Z : Subalgebra k S)
    (J : Ideal S) : Z →ₐ[k] S ⧸ J :=
  (Ideal.Quotient.mkₐ k J).comp Z.val

/-- The morphism `ā : Center Ū g → D(g, K)`: a central `z` of the completed enveloping algebra
`A = Ū g` acts on the vacuum module `Ū g / Ī` (`Ī` the closed left ideal `Ū g · k`) by an
endomorphism, which is the class of `z` under `(Ū g / Ī)^K ⊆ End(Ū g / Ī)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
section reference ending in 1.2.7, (17).
Catalogue: rt-con-morphisms-cl-infinite-dimensional-setting. -/
def centerMap {A : Type v} [Ring A] [Algebra k A] (I : Submodule A A) :
    Subalgebra.center k A →ₐ[k] Module.End A (A ⧸ I) where
  toFun z :=
    { toFun := fun m => (z : A) • m
      map_add' := smul_add _
      map_smul' := fun a m => by
        rw [RingHom.id_apply, smul_smul, smul_smul, Subalgebra.mem_center_iff.mp z.2 a] }
  map_one' := LinearMap.ext fun m => one_smul A m
  map_mul' z₁ z₂ := LinearMap.ext fun m => mul_smul (z₁ : A) z₂ m
  map_zero' := LinearMap.ext fun m => zero_smul A m
  map_add' z₁ z₂ := LinearMap.ext fun m => add_smul (z₁ : A) z₂ m
  commutes' c := LinearMap.ext fun m => algebraMap_smul A c m

end HarishChandraPair

/-- The factorization algebra `Ω ∈ Whit_!(M)`, obtained by applying the lax monoidal (unital
factorization) functor `J = J^{−,∞/2}_Whit : Whit_!(L(G))^{−,∞/2} → Whit_!(M)` to the unit
algebra; it is a unital algebra through the lax structure of `J`. The hom universes of `𝒜` and
`ℬ` are independent.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III, §B.2.9.
Catalogue: rt-def-factorization-algebra-7. -/
def Whittaker.omega {𝒜 : Type u} [Category.{v} 𝒜] [MonoidalCategory 𝒜] {ℬ : Type w}
    [Category.{v'} ℬ] [MonoidalCategory ℬ] (J : 𝒜 ⥤ ℬ) [J.LaxMonoidal] : Mon ℬ :=
  J.mapMon.obj (Mon.trivial 𝒜)

end
