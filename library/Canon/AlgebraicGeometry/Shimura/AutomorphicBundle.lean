import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.LinearAlgebraicGroup.Representation
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Rep.Basic

noncomputable section

open CategoryTheory TensorProduct LinearMap.GeneralLinearGroup
open LinearMap (GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The Hodge filtration of `x : 𝕊(ℂ) → GL(V_ℂ)`: `Fil^p(µ_x) = ⊕_{n ≤ -p} V_n`, `V_n` the space on
which `µ_x(z) = x(z, 1)` is `z^n`; for `x = h_ℂ` it is `⊕_{p' ≥ p} V^{p',q'}`.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-con-borel-embedding. -/
def hodgeFiltration (x : ℂˣ × ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ (n : ℤ) (_ : n ≤ -p), ⨅ z : ℂˣ,
    Module.End.eigenspace (x (z, 1) : Module.End ℂ (ℂ ⊗[ℚ] V)) ((z : ℂ) ^ n)

/-- The Borel embedding `β : X → Fl_{G,µ}^std(ℂ)`, `h ↦ Fil^•(µ_h)`, with values in the descending
filtrations of `V_ℂ` (`Fl` is not laid out; the image is the `G(ℂ)`-orbit of `Fil^•(µ_{h₀})`).
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-con-borel-embedding. -/
def borelEmbedding (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) (x : shimuraDomain G h) :
    ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) :=
  hodgeFiltration x.1

/-- `β : V_ℂ ≅ V_ℂ` carries `Fil^•(µ_x)` to `Fil^•(µ_{x₀})`, every step.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (preceding Lemma 2.3.4).
Catalogue: nt-def-p-std-torsor-pdr-of-hodge-filtered-de-rham-frames. -/
def IsHodgeFrame (x₀ x : ℂˣ × ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))
    (β : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : Prop :=
  ∀ p, (hodgeFiltration x p).map (β : Module.End ℂ (ℂ ⊗[ℚ] V)) = hodgeFiltration x₀ p

/-- `P_µ^std(ℂ)`: the `g ∈ G(ℂ)` stabilising the descending filtration `Fil^•(µ)`, `µ = µ_{h₀}`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (preceding Lemma 2.3.4).
Catalogue: nt-def-p-std-torsor-pdr-of-hodge-filtered-de-rham-frames. -/
def parabolicStd (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    Subgroup (GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) where
  carrier := {g | g ∈ G.points ℂ ∧ IsHodgeFrame h.hodgeActionC h.hodgeActionC g}
  one_mem' := ⟨one_mem _, fun p => by rw [Units.val_one, Module.End.one_eq_id, Submodule.map_id]⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun p => by
    rw [Units.val_mul, Module.End.mul_eq_comp, Submodule.map_comp, hb.2 p, ha.2 p]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun p => by
    conv_lhs => rw [← ha.2 p]
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Module.End.one_eq_id, Submodule.map_id]⟩

/-- The unipotent radical `U ⊆ P_µ^std(ℂ)`: `(u - 1) Fil^p(µ) ⊆ Fil^{p+1}(µ)` (trivial on `gr^•`).
See more: caraiani-scholze-generic-part, §2.3, unnumbered (following Lemma 2.3.4).
Catalogue: nt-con-m-torsor-mdr-via-pushout-of-pdr. -/
def unipotentRadicalStd (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V) :
    Subgroup (parabolicStd G h) where
  carrier := {g | ∀ p, ∀ v ∈ hodgeFiltration h.hodgeActionC p,
    ((g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : Module.End ℂ (ℂ ⊗[ℚ] V)) v - v ∈
      hodgeFiltration h.hodgeActionC (p + 1)}
  one_mem' p v _ := by
    simp only [OneMemClass.coe_one, Units.val_one, Module.End.one_apply, sub_self, zero_mem]
  mul_mem' {a b} ha hb p v hv := by
    have := add_mem (a.2.2 (p + 1) ▸ Submodule.mem_map_of_mem (hb p v hv)) (ha p v hv)
    rwa [map_sub, sub_add_sub_cancel] at this
  inv_mem' {a} ha p v hv := by
    have hw := ha p _ ((a⁻¹).2.2 p ▸ Submodule.mem_map_of_mem hv)
    have e : ((a : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : Module.End ℂ (ℂ ⊗[ℚ] V))
        ((((a⁻¹ : parabolicStd G h) : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :
          Module.End ℂ (ℂ ⊗[ℚ] V)) v) = v :=
      congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] V) => f v) (Units.mul_inv _)
    rw [e] at hw
    rw [← neg_sub]
    exact neg_mem hw

variable (G : AlgebraicSubgroup ℚ V) (h : HodgeStructure ℚ V)
  (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)))

/-- The standard principal bundle `G_dR` on `ℂ`-points: classes `[x, a, β]` of frames `β ∈ G(ℂ)` of
`V_dR` at `[x, a]` respecting the Hodge tensors (not the filtration); `G(ℂ)` acts on the left.
See more: caraiani-scholze-generic-part, Remark 2.1.5 (construction given in the proof of
Lemma 2.3.5).
Catalogue: nt-def-standard-principal-bundle. -/
def StandardPrincipalBundle : Type :=
  Quot fun y y' : {y : (shimuraDomain G h × G.points 𝔸f) × GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) //
      y.2 ∈ G.points ℂ} => ∃ q ∈ G.points ℚ, ∃ k ∈ K,
    (y'.1.1.1 : ℂˣ × ℂˣ →* _) =
      (MulAut.conj (glMap (Algebra.ofId ℚ ℂ) q)).toMonoidHom.comp y.1.1.1 ∧
    (y'.1.1.2 : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) = glMap (Algebra.ofId ℚ 𝔸f) q * y.1.1.2 * k ∧
    y'.1.2 = y.1.2 * (glMap (Algebra.ofId ℚ ℂ) q)⁻¹

/-- `P_dR` on `ℂ`-points: classes `[x, a, β]` of frames `β ∈ G(ℂ)` with `β(Fil^•(µ_x)) = Fil^•(µ)`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (preceding Lemma 2.3.4).
Catalogue: nt-def-p-std-torsor-pdr-of-hodge-filtered-de-rham-frames. -/
def HodgeFrameTorsor : Type :=
  Quot fun y y' : {y : (shimuraDomain G h × G.points 𝔸f) × GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) //
      y.2 ∈ G.points ℂ ∧ IsHodgeFrame h.hodgeActionC y.1.1 y.2} => ∃ q ∈ G.points ℚ, ∃ k ∈ K,
    (y'.1.1.1 : ℂˣ × ℂˣ →* _) =
      (MulAut.conj (glMap (Algebra.ofId ℚ ℂ) q)).toMonoidHom.comp y.1.1.1 ∧
    (y'.1.1.2 : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) = glMap (Algebra.ofId ℚ 𝔸f) q * y.1.1.2 * k ∧
    y'.1.2 = y.1.2 * (glMap (Algebra.ofId ℚ ℂ) q)⁻¹

/-- `G(ℂ)` acts on `G_dR` on the left, `g · [x, a, β] = [x, a, gβ]`.
See more: caraiani-scholze-generic-part, Remark 2.1.5 (construction given in the proof of
Lemma 2.3.5).
Catalogue: nt-def-standard-principal-bundle. -/
instance StandardPrincipalBundle.instMulAction :
    MulAction (G.points ℂ) (StandardPrincipalBundle G h K) where
  smul g := Quot.lift (fun y => Quot.mk _ ⟨(y.1.1, g * y.1.2), mul_mem g.2 y.2⟩)
    fun _ _ ⟨q, hq, k, hk, h₁, h₂, h₃⟩ => Quot.sound ⟨q, hq, k, hk, h₁, h₂,
      (congrArg (HMul.hMul (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))) h₃).trans (mul_assoc ..).symm⟩
  one_smul := Quot.ind fun _ => congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (one_mul _)))
  mul_smul _ _ := Quot.ind fun _ => congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (mul_assoc ..)))

/-- `P_µ^std(ℂ)` acts on `P_dR` on the left, `p · [x, a, β] = [x, a, pβ]`: a torsor when `G(ℚ)`
acts freely on `X × G(𝔸_f)/K` (`IsFreeAt` at every point, which neat `K` gives in the source's
Hodge-type setting); in general the stabiliser of `[x, a, β]` is `βΓ_{x,a}β⁻¹`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (preceding Lemma 2.3.4).
Catalogue: nt-def-p-std-torsor-pdr-of-hodge-filtered-de-rham-frames. -/
instance HodgeFrameTorsor.instMulAction :
    MulAction (parabolicStd G h) (HodgeFrameTorsor G h K) where
  smul g := Quot.lift (fun y => Quot.mk _ ⟨(y.1.1, g * y.1.2), mul_mem g.2.1 y.2.1, fun p => by
      rw [Units.val_mul, Module.End.mul_eq_comp, Submodule.map_comp, y.2.2 p, g.2.2 p]⟩)
    fun _ _ ⟨q, hq, k, hk, h₁, h₂, h₃⟩ => Quot.sound ⟨q, hq, k, hk, h₁, h₂,
      (congrArg (HMul.hMul (g : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V))) h₃).trans (mul_assoc ..).symm⟩
  one_smul := Quot.ind fun _ => congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (one_mul _)))
  mul_smul _ _ := Quot.ind fun _ => congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (mul_assoc ..)))

variable {G h K}

/-- The projection `P_dR → Sh_K(ℂ)`, `[x, a, β] ↦ [x, a]`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (preceding Lemma 2.3.4).
Catalogue: nt-def-p-std-torsor-pdr-of-hodge-filtered-de-rham-frames. -/
def HodgeFrameTorsor.proj : HodgeFrameTorsor G h K → ShimuraPoints G h K :=
  Quot.lift (fun y => Quot.mk _ y.1.1) fun _ _ ⟨q, hq, k, hk, h₁, h₂, _⟩ =>
    Quot.sound ⟨q, hq, k, hk, h₁, h₂⟩

/-- The projection `G_dR → Sh_K(ℂ)`, `[x, a, β] ↦ [x, a]`.
See more: caraiani-scholze-generic-part, Remark 2.1.5 (construction given in the proof of
Lemma 2.3.5).
Catalogue: nt-def-standard-principal-bundle. -/
def StandardPrincipalBundle.proj : StandardPrincipalBundle G h K → ShimuraPoints G h K :=
  Quot.lift (fun y => Quot.mk _ y.1.1) fun _ _ ⟨q, hq, k, hk, h₁, h₂, _⟩ =>
    Quot.sound ⟨q, hq, k, hk, h₁, h₂⟩

/-- The pushout `P_dR → G_dR = P_dR ×^{P_µ^std} G`, `[x, a, β] ↦ [x, a, β]` (forget that `β`
respects the filtration); it is `P_µ^std(ℂ)`-equivariant.
See more: caraiani-scholze-generic-part, Remark 2.1.5 (construction given in the proof of
Lemma 2.3.5).
Catalogue: nt-def-standard-principal-bundle. -/
def HodgeFrameTorsor.toStandardPrincipalBundle :
    HodgeFrameTorsor G h K → StandardPrincipalBundle G h K :=
  Quot.lift (fun y => Quot.mk _ ⟨y.1, y.2.1⟩) fun _ _ ⟨q, hq, k, hk, h₁, h₂, h₃⟩ =>
    Quot.sound ⟨q, hq, k, hk, h₁, h₂, h₃⟩

/-- The map `G_dR → Fl_{G,µ}^std(ℂ)`, `[x, a, β] ↦ β Fil^•(µ_x) = Fil^•(µ_{βxβ⁻¹})`, with values in
the descending filtrations of `V_ℂ` (as for `borelEmbedding`; `Fl` is not laid out).
See more: caraiani-scholze-generic-part, Remark 2.1.5 (construction given in the proof of
Lemma 2.3.5).
Catalogue: nt-def-standard-principal-bundle. -/
def StandardPrincipalBundle.toFiltration :
    StandardPrincipalBundle G h K → ℤ → Submodule ℂ (ℂ ⊗[ℚ] V) :=
  Quot.lift (fun y => hodgeFiltration ((MulAut.conj y.1.2).toMonoidHom.comp y.1.1.1))
    fun _ _ ⟨_, _, _, _, h₁, _, h₃⟩ => congrArg hodgeFiltration (MonoidHom.ext fun z => by
      simp only [h₃, h₁, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left])

variable (G h K) in
/-- `M_dR = P_dR ×^{P_µ^std} M_µ`, `M_µ = P_µ^std/U`: the `U`-orbits of `P_dR` (frames of `gr^•`).
See more: caraiani-scholze-generic-part, §2.3, unnumbered (following Lemma 2.3.4).
Catalogue: nt-con-m-torsor-mdr-via-pushout-of-pdr. -/
def LeviFrameTorsor : Type :=
  MulAction.orbitRel.Quotient (unipotentRadicalStd G h) (HodgeFrameTorsor G h K)

/-- The projection `M_dR → Sh_K(ℂ)`, `U[x, a, β] ↦ [x, a]`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (following Lemma 2.3.4).
Catalogue: nt-con-m-torsor-mdr-via-pushout-of-pdr. -/
def LeviFrameTorsor.proj : LeviFrameTorsor G h K → ShimuraPoints G h K :=
  Quotient.lift HodgeFrameTorsor.proj fun _ b ⟨_, e⟩ => by
    subst e; induction b using Quot.ind; rfl

/-- `P_µ^std(ℂ)` acts on `M_dR = U\P_dR` on the left, `p · U t = U pt` (`U` is normal in
`P_µ^std`), and `U` acts trivially: the action of `M_µ = P_µ^std/U`.
See more: caraiani-scholze-generic-part, §2.3, unnumbered (following Lemma 2.3.4).
Catalogue: nt-con-m-torsor-mdr-via-pushout-of-pdr. -/
instance LeviFrameTorsor.instMulAction :
    MulAction (parabolicStd G h) (LeviFrameTorsor G h K) where
  smul p := Quotient.map (p • ·) fun _ b ⟨u, e⟩ => ⟨⟨p * u * p⁻¹, fun k v hv => by
      have hu : ∀ k, ∀ v ∈ hodgeFiltration h.hodgeActionC k,
          (((u : parabolicStd G h) : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :
            Module.End ℂ (ℂ ⊗[ℚ] V)) v - v ∈ hodgeFiltration h.hodgeActionC (k + 1) := u.2
      have hw := hu k _ ((p⁻¹).2.2 k ▸ Submodule.mem_map_of_mem hv)
      have e' : ((p : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : Module.End ℂ (ℂ ⊗[ℚ] V))
          ((((p⁻¹ : parabolicStd G h) : GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) :
            Module.End ℂ (ℂ ⊗[ℚ] V)) v) = v :=
        congrArg (fun f : Module.End ℂ (ℂ ⊗[ℚ] V) => f v) (Units.mul_inv _)
      have := p.2.2 (k + 1) ▸ Submodule.mem_map_of_mem hw
      rwa [map_sub, e'] at this⟩, by
    subst e
    change (p * u * p⁻¹ : parabolicStd G h) • p • b = p • (u : parabolicStd G h) • b
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]⟩
  one_smul := Quotient.ind fun _ => congrArg Quotient.mk'' (one_smul _ _)
  mul_smul _ _ := Quotient.ind fun _ => congrArg Quotient.mk'' (mul_smul _ _ _)

variable (K) in
/-- The automorphic vector bundle `V(ξ) = P_dR ×^{P_µ^std} ξ` (`(t, w) ~ (pt, ξ(p)w)`), over
`Sh_K(ℂ)`; it is `G(ℚ)\(W(ξ)|_X × G(𝔸_f)/K)` with `W(ξ) = G(ℂ) ×^{P_µ^std} ξ` on `Fl`.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-def-automorphic-vector-bundle. -/
def AutomorphicVectorBundle {W : Type} [AddCommGroup W] [Module ℂ W]
    (ξ : Representation ℂ (parabolicStd G h) W) : Type :=
  Quot fun y y' : HodgeFrameTorsor G h K × W => ∃ p, y' = (p • y.1, ξ p y.2)

/-- The projection `V(ξ) → Sh_K(ℂ)`, `[t, w] ↦ π(t)`.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-def-automorphic-vector-bundle. -/
def AutomorphicVectorBundle.proj {W : Type} [AddCommGroup W] [Module ℂ W]
    {ξ : Representation ℂ (parabolicStd G h) W} :
    AutomorphicVectorBundle K ξ → ShimuraPoints G h K :=
  Quot.lift (fun y => y.1.proj) fun y _ ⟨p, e⟩ => by
    subst e; obtain ⟨⟨t⟩, w⟩ := y; rfl

open scoped Classical in
variable (G h) in
/-- The representations of the algebraic group `P_µ^std`, among those of its group of complex
points: the space has finite dimension and the matrix coefficients are regular functions, that
is, `LinearAlgebraicGroup.IsRational` holds when `P_µ^std(ℂ) ⊆ GL(V_ℂ)` is read as a group of
matrices in a basis of `V`.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-def-automorphic-vector-bundle. -/
def _root_.ComplementaryLemmas.ShimuraDatum.algebraicReps :
    ObjectProperty (Rep.{0} ℂ (parabolicStd G h)) := fun ξ =>
  FiniteDimensional ℂ ξ ∧ LinearAlgebraicGroup.IsRational
    ((parabolicStd G h).map (toMatrixGL ℂ).toMonoidHom)
    (ξ.ρ.comp ((toMatrixGL ℂ).subgroupMap (parabolicStd G h)).symm.toMonoidHom)

open ComplementaryLemmas.ShimuraDatum

variable (G h K) in
/-- `ξ ↦ V(ξ)` on `Rep_ℂ(P_µ^std)`, the algebraic representations of finite dimension, with
`f ↦ ([t, w] ↦ [t, f w])`. The value is the set of points of the total space of `V(ξ)`, over
`Sh_K(ℂ)`. Any level `K` is allowed; for `K` sufficiently small, as in the source, the fibres are
copies of the space of `ξ`. The topology, the complex and the algebraic structure of the bundle
are not part of the value.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-def-automorphic-vector-bundle. -/
def AutomorphicVectorBundle.functor :
    (algebraicReps G h).FullSubcategory ⥤ Over (ShimuraPoints G h K) where
  obj ξ := Over.mk (TypeCat.ofHom (AutomorphicVectorBundle.proj (K := K) (ξ := ξ.obj.ρ)))
  map f := Over.homMk
    (TypeCat.ofHom (Quot.lift (fun y => Quot.mk _ (y.1, f.hom.hom.toLinearMap y.2))
      fun y y' ⟨p, e⟩ => Quot.sound ⟨p, by
        rw [e]; exact Prod.ext rfl (LinearMap.congr_fun (f.hom.hom.isIntertwining' p) y.2)⟩))
    (by ext ⟨y⟩; rfl)
  map_id _ := by ext ⟨y⟩; rfl
  map_comp _ _ := by ext ⟨y⟩; rfl

variable (G h) in
/-- The representations of `P_µ^std` inflated from `M_µ = P_µ^std/U`: `U` acts trivially.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-con-automorphic-vector-bundle-functor. -/
def inflatedFromLevi : ObjectProperty (Rep.{0} ℂ (parabolicStd G h)) :=
  fun ξ => ∀ u : unipotentRadicalStd G h, ξ.ρ u = 1

variable (G h K) in
/-- `f_∞ : Rep(M_µ) ↪ Rep(P_µ^std) → {automorphic vector bundles on Sh_K}`, `ξ ↦ V(ξ)`, where a
representation of the algebraic group `M_µ = P_µ^std/U` is an algebraic representation of
`P_µ^std` of finite dimension on which `U` acts trivially, and `V(ξ)` is given by its points, as
in `AutomorphicVectorBundle.functor`.
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-con-automorphic-vector-bundle-functor. -/
def automorphicVectorBundleFunctor :
    (inflatedFromLevi G h ⊓ algebraicReps G h).FullSubcategory ⥤ Over (ShimuraPoints G h K) :=
  ObjectProperty.ιOfLE inf_le_right ⋙ AutomorphicVectorBundle.functor G h K

end ShimuraDatum
