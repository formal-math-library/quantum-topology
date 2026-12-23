import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

universe w v v' u u'

namespace CategoryTheory
open TensorProduct

/-- A *differential graded category* over `k`: each `X ⟶ Y` is the internal direct sum of the
`homDeg X Y i`, `i ≥ 0`; composition adds degrees, `𝟙 X` has degree `0`; `d` has degree `+1`,
`d ∘ d = 0`, `d (𝟙 X) = 0`, and `d(f g) = d(f) g + (-1)^{|f|} f d(g)` (`f` is `g` in `f ≫ g`).
See more: Simpson, Higgs bundles and local systems, §3 (Differential graded categories), prose.
Catalogue: rt-def-differential-graded-category-2. -/
class DGCategory (k : outParam (Type w)) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] where
  homDeg : ∀ X Y : C, ℕ → Submodule k (X ⟶ Y)
  isInternal : ∀ X Y : C, DirectSum.IsInternal (homDeg X Y)
  id_mem : ∀ X : C, 𝟙 X ∈ homDeg X X 0
  comp_mem : ∀ {X Y Z : C} {i j : ℕ} {f : X ⟶ Y} {g : Y ⟶ Z},
    f ∈ homDeg X Y i → g ∈ homDeg Y Z j → f ≫ g ∈ homDeg X Z (i + j)
  d : ∀ X Y : C, (X ⟶ Y) →ₗ[k] (X ⟶ Y)
  d_mem : ∀ {X Y : C} {i : ℕ} {f : X ⟶ Y}, f ∈ homDeg X Y i → d X Y f ∈ homDeg X Y (i + 1)
  d_d : ∀ {X Y : C} (f : X ⟶ Y), d X Y (d X Y f) = 0
  d_id : ∀ X : C, d X X (𝟙 X) = 0
  d_comp : ∀ {X Y Z : C} {i : ℕ} (f : X ⟶ Y) {g : Y ⟶ Z}, g ∈ homDeg Y Z i →
    d X Z (f ≫ g) = f ≫ d Y Z g + (-1 : k) ^ i • (d X Y f ≫ g)

namespace DGCategory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- The degree-`i` cycles `Z^i(X, Y) = Hom^i(X, Y) ∩ ker d`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-not-ext-groups. -/
def cycles (i : ℕ) (X Y : C) : Submodule k (X ⟶ Y) := homDeg X Y i ⊓ LinearMap.ker (d X Y)

/-- The degree-`i` boundaries `Hom^i(X, Y) ∩ im d` (equal to `d(Hom^{i-1})`, and `0` for `i = 0`).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-not-ext-groups. -/
def boundaries (i : ℕ) (X Y : C) : Submodule k (X ⟶ Y) := homDeg X Y i ⊓ LinearMap.range (d X Y)

/-- `Ext^i(X, Y) = H^i(Hom^•(X, Y), d)`, the cycles modulo the boundaries, a `k`-module.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-not-ext-groups. -/
abbrev Ext (i : ℕ) (X Y : C) : Type v :=
  cycles i X Y ⧸ (boundaries i X Y).comap (cycles i X Y).subtype

/-- Objects are *isomorphic* via an isomorphism closed of degree `0` (its inverse then is too).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-def-natural-isomorphism-between-functors-differential-graded-cat. -/
def Isomorphic (X Y : C) : Prop := ∃ e : X ≅ Y, e.hom ∈ homDeg X Y 0 ∧ d X Y e.hom = 0

/-- A *splitting* of `M →a U →b N`: degree-`0` `g : U → M`, `h : N → U` with `ga = 1`, `bh = 1`,
`gh = 0`, `ag + hb = 1`.
See more: Simpson, Higgs bundles and local systems, §3, prose (before Lemma 3.1).
Catalogue: rt-def-extension-differential-graded-category. -/
structure Extension.Splitting {M U N : C} (a : M ⟶ U) (b : U ⟶ N) where
  g : U ⟶ M
  h : N ⟶ U
  g_mem : g ∈ homDeg U M 0
  h_mem : h ∈ homDeg N U 0
  a_g : a ≫ g = 𝟙 M
  h_b : h ≫ b = 𝟙 N
  h_g : h ≫ g = 0
  sum : g ≫ a + b ≫ h = 𝟙 U

/-- An *extension* `M →a U →b N`: `a`, `b` closed of degree `0`, `b ∘ a = 0`, and a splitting
exists (the splitting itself is not part of the data).
See more: Simpson, Higgs bundles and local systems, §3, prose (before Lemma 3.1).
Catalogue: rt-def-extension-differential-graded-category. -/
structure Extension (M N : C) where
  U : C
  a : M ⟶ U
  b : U ⟶ N
  a_mem : a ∈ homDeg M U 0
  b_mem : b ∈ homDeg U N 0
  d_a : d M U a = 0
  d_b : d U N b = 0
  a_b : a ≫ b = 0
  exists_splitting : Nonempty (Extension.Splitting a b)

/-- The cocycle `δ = g ∘ d(h) ∈ Hom^1(N, M)` of a splitting.
See more: Simpson, Higgs bundles and local systems, §3, prose (before Lemma 3.1).
Catalogue: rt-def-extension-differential-graded-category. -/
def Extension.Splitting.δ {M U N : C} {a : M ⟶ U} {b : U ⟶ N} (s : Extension.Splitting a b) :
    N ⟶ M :=
  d N U s.h ≫ s.g

/-- `ξ ∈ Ext^1(N, M)` is *the class of* `E`: for some splitting of `E`, `ξ = [g d(h)]`.
See more: Simpson, Higgs bundles and local systems, §3, prose (before Lemma 3.1).
Catalogue: rt-def-extension-differential-graded-category. -/
def Extension.HasClass {M N : C} (E : Extension M N) (ξ : Ext 1 N M) : Prop :=
  ∃ (s : Extension.Splitting E.a E.b) (hs : s.δ ∈ cycles 1 N M),
    Submodule.Quotient.mk ⟨s.δ, hs⟩ = ξ

variable (k C) in
/-- *Complete*: `Ext^1(N, M)` classifies extensions (every class is the class of an extension).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-def-complete-differential-graded-category. -/
def IsComplete : Prop :=
  ∀ (M N : C) (ξ : Ext 1 N M), ∃ E : Extension M N, E.HasClass ξ

/-- Multiply the degree-`i` component of a morphism by `c i` (via the direct sum decomposition).
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable def gradedScale (c : ℕ → k) (X Y : C) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) :=
  DirectSum.coeLinearMap (homDeg X Y) ∘ₗ DirectSum.lmap (fun i => c i • LinearMap.id) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (homDeg X Y))
      (isInternal X Y)).symm.toLinearMap

/-- The Koszul sign operator `f ↦ (-1)^{|f|} f`, extended linearly.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable abbrev parity (X Y : C) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) := gradedScale (fun i => (-1) ^ i) X Y

variable (k) in
/-- The Hom module `Hom(U ⊠ U', V ⊠ V') = Hom(U, V) ⊗_k Hom(U', V')` of the exterior tensor square.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
abbrev ExtTensorHom (U U' V V' : C) : Type v := (U ⟶ V) ⊗[k] (U' ⟶ V')

/-- `Hom^n(U ⊠ U', V ⊠ V') = ⊕_{i + j = n} Hom^i(U, V) ⊗ Hom^j(U', V')`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
def extTensorHomDeg (U U' V V' : C) (n : ℕ) : Submodule k (ExtTensorHom k U U' V V') :=
  ⨆ (p : ℕ × ℕ) (_ : p.1 + p.2 = n),
    Submodule.map₂ (TensorProduct.mk k _ _) (homDeg U V p.1) (homDeg U' V' p.2)

/-- The differential `d(a ⊠ a') = d(a) ⊠ a' + (-1)^{|a|} a ⊠ d(a')` of `V ⊠ V`.
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable def extTensorD (U U' V V' : C) :
    ExtTensorHom k U U' V V' →ₗ[k] ExtTensorHom k U U' V V' :=
  TensorProduct.map (d U V) LinearMap.id + TensorProduct.map (parity U V) (d U' V')

/-- Koszul-signed composition `(a ⊠ a')(b ⊠ b') = (-1)^{|a'||b|} ab ⊠ a'b'` of `V ⊠ V`, i.e.
`(b ⊗ b') ≫ (a ⊗ a') = (-1)^{|b||a'|} (b ≫ a) ⊗ (b' ≫ a')` (`b` split into even and odd parts).
See more: Simpson, Higgs bundles and local systems, p. 40, prose.
Catalogue: rt-con-deligne-tensor-product-categories. -/
noncomputable def extTensorComp (U U' V V' W W' : C) :
    ExtTensorHom k U U' V V' →ₗ[k] ExtTensorHom k V V' W W' →ₗ[k] ExtTensorHom k U U' W W' :=
  TensorProduct.lift
    (((TensorProduct.mapBilinear (σ₁₂ := RingHom.id k) _ _ _ _).compl₂ (Linear.comp U' V' W')).comp
        (Linear.comp U V W ∘ₗ (LinearMap.id - gradedScale (fun i => if Even i then 0 else 1) U V)) +
      ((TensorProduct.mapBilinear (σ₁₂ := RingHom.id k) _ _ _ _).compl₂
        ((Linear.comp U' V' W').compl₂ (parity V' W'))).comp
        (Linear.comp U V W ∘ₗ gradedScale (fun i => if Even i then 0 else 1) U V))

end DGCategory

open DGCategory
variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C] (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D] [DGCategory k D]

/-- A *functor of d.g.c.'s*: a `k`-linear functor preserving the degree and commuting with `d`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-def-natural-isomorphism-between-functors-differential-graded-cat. -/
structure DGFunctor extends C ⥤ D where
  map_add : ∀ {X Y : C} (f g : X ⟶ Y), toFunctor.map (f + g) = toFunctor.map f + toFunctor.map g
  map_smul : ∀ {X Y : C} (r : k) (f : X ⟶ Y), toFunctor.map (r • f) = r • toFunctor.map f
  map_mem : ∀ {X Y : C} {i : ℕ} {f : X ⟶ Y}, f ∈ homDeg X Y i →
    toFunctor.map f ∈ homDeg (toFunctor.obj X) (toFunctor.obj Y) i
  map_d : ∀ {X Y : C} (f : X ⟶ Y), toFunctor.map (d X Y f) = d _ _ (toFunctor.map f)

namespace DGFunctor
variable {k C D}

/-- A *natural isomorphism* `F ≅ G`: isomorphisms `γ_U : F U ≅ G U`, closed of degree `0`, natural
with respect to all morphisms of all degrees.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-def-natural-isomorphism-between-functors-differential-graded-cat. -/
structure NatIso (F G : DGFunctor k C D) where
  app : ∀ X : C, F.obj X ≅ G.obj X
  app_mem : ∀ X : C, (app X).hom ∈ homDeg (F.obj X) (G.obj X) 0
  d_app : ∀ X : C, d (F.obj X) (G.obj X) (app X).hom = 0
  naturality : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ (app Y).hom = (app X).hom ≫ G.map f

/-- *Quasi-fully-faithful*: each `Ext^i(X, Y) → Ext^i(FX, FY)` is injective (a cycle whose image
bounds, bounds) and surjective (every cycle of `FX → FY` is cohomologous to an image).
See more: Simpson, Higgs bundles and local systems, p. 34, prose.
Catalogue: rt-def-quasi-fully-faithful-functor. -/
def QuasiFullyFaithful (F : DGFunctor k C D) : Prop :=
  ∀ (i : ℕ) (X Y : C), (∀ z ∈ cycles i X Y, F.map z ∈ boundaries i _ _ → z ∈ boundaries i X Y) ∧
    ∀ w ∈ cycles i (F.obj X) (F.obj Y), ∃ z ∈ cycles i X Y, F.map z - w ∈ boundaries i _ _

/-- `F` is a *quasi-equivalence*: quasi-fully-faithful and surjective on isomorphism classes.
See more: Simpson, Higgs bundles and local systems, p. 34, prose.
Catalogue: rt-def-quasi-equivalence-differential-graded-categories. -/
def IsQuasiEquivalence (F : DGFunctor k C D) : Prop :=
  F.QuasiFullyFaithful ∧ ∀ Y : D, ∃ X : C, Isomorphic (F.obj X) Y

end DGFunctor
end CategoryTheory
