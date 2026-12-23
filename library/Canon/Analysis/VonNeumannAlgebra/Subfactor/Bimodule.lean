import Canon.Analysis.VonNeumannAlgebra.Subfactor
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Homomorphisms and bimodules of von Neumann algebras

Von Neumann algebras are the objects of two bicategories. In the first one the 1-morphisms are the
normal unital `*`-homomorphisms and the 2-morphisms are their intertwiners. In the second one the
1-morphisms are the bimodules, composed by Connes fusion, and the 2-morphisms are the bounded maps
that commute with both actions. This file has the first bicategory and, for the second one, the
categories of bimodules and the composition.

## Main definitions

* `VonNeumannAlgebra.NormalStarAlgHom`: a normal unital `*`-homomorphism `M → N`.
* `VonNeumannAlgCat`: the von Neumann algebras, which form a bicategory.
* `VonNeumannAlgebra.Bimodule`: a Hilbert space on which `M` acts from the left and `N` from the
  right, both normally, such that the two actions commute.
* `VonNeumannAlgebra.StandardForm`: a standard form of `M`, with its space `L²(M)`.
* `VonNeumannAlgebra.RelativeTensorProduct`: the Connes fusion of an `M`-`N` bimodule with an
  `N`-`P` bimodule.

## See more

* U. Haagerup, *The standard form of von Neumann algebras*
* A. Connes, *Noncommutative geometry*, Appendix V.B
-/
universe u

open Filter Topology CategoryTheory
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A map `f` from `M` to operators is *normal* if `‖f x‖ ≤ ‖x‖` and if it is continuous on the unit
ball for the weak operator topologies. For a `*`-homomorphism this is continuity for the ultraweak
topologies. -/
def IsNormalMap {M : VonNeumannAlgebra H} (f : M.toStarSubalgebra → (K →L[ℂ] K)) : Prop :=
  (∀ x, ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖) ∧ ∀ x : M.toStarSubalgebra, ‖(x : H →L[ℂ] H)‖ ≤ 1 →
    Tendsto (fun y => ContinuousLinearMapWOT.ofCLM (f y))
      (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖(y : H →L[ℂ] H)‖ ≤ 1})
      (𝓝 (ContinuousLinearMapWOT.ofCLM (f x)))

/-- A normal unital `*`-homomorphism from `M` to `N`. Here `M` and `N` are any von Neumann algebras,
not only factors, and may act on different Hilbert spaces. Normality is stated: the homomorphism is
continuous on the unit ball for the weak operator topologies. This is ultraweak continuity of its
vector functionals (`FurtherNotions.NormalHomLaws.exists_normalStarAlgHom_iff`). Equivalently, the
homomorphism preserves the suprema of directed sets of operators
(`VonNeumannAlgebra.isNormalMap_iff_isLUB`). These homomorphisms are the objects of a category,
whose morphisms are the intertwiners. -/
structure NormalStarAlgHom (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) where
  /-- The underlying unital `*`-homomorphism. -/
  toStarAlgHom : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra
  isNormal : IsNormalMap fun x => (toStarAlgHom x : K →L[ℂ] K)

namespace NormalStarAlgHom

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

instance : CoeFun (NormalStarAlgHom M N) (fun _ => M.toStarSubalgebra → N.toStarSubalgebra) :=
  ⟨fun ρ => ρ.toStarAlgHom⟩

/-- The identity of `M`. -/
protected def id (M : VonNeumannAlgebra H) : NormalStarAlgHom M M :=
  ⟨StarAlgHom.id ℂ _, fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩

/-- The composite `σ ∘ ρ`. -/
def comp (σ : NormalStarAlgHom N P) (ρ : NormalStarAlgHom M N) : NormalStarAlgHom M P :=
  ⟨σ.toStarAlgHom.comp ρ.toStarAlgHom, fun x => (σ.isNormal.1 _).trans (ρ.isNormal.1 x),
    fun x hx => (σ.isNormal.2 (ρ x) ((ρ.isNormal.1 x).trans hx)).comp <| tendsto_inf.2
      ⟨tendsto_comap_iff.2 (ρ.isNormal.2 x hx), tendsto_principal.2 <| mem_inf_of_right <|
        mem_principal.2 fun y hy => (ρ.isNormal.1 y).trans hy⟩⟩

/-- The intertwiners from `ρ` to `σ`: the elements `t` of `N` with `t ρ(x) = σ(x) t` for all `x`. -/
def intertwiners (ρ σ : NormalStarAlgHom M N) : Submodule ℂ N.toStarSubalgebra where
  carrier := {t | ∀ x, t * ρ x = σ x * t}
  add_mem' {s t} hs ht x := by rw [add_mul, mul_add, hs x, ht x]
  zero_mem' x := by rw [zero_mul, mul_zero]
  smul_mem' c t ht x := by rw [smul_mul_assoc, mul_smul_comm, ht x]

@[simp] lemma mem_intertwiners {ρ σ : NormalStarAlgHom M N} {t : N.toStarSubalgebra} :
    t ∈ intertwiners ρ σ ↔ ∀ x, t * ρ x = σ x * t := Iff.rfl

noncomputable instance : Category (NormalStarAlgHom M N) where
  Hom ρ σ := intertwiners ρ σ
  id ρ := ⟨1, mem_intertwiners.2 fun x => by rw [one_mul, mul_one]⟩
  comp s t := ⟨t.1 * s.1, mem_intertwiners.2 fun x => by
    rw [mul_assoc, mem_intertwiners.1 s.2 x, ← mul_assoc, mem_intertwiners.1 t.2 x, mul_assoc]⟩
  id_comp s := Subtype.ext (mul_one s.1)
  comp_id s := Subtype.ext (one_mul s.1)
  assoc r s t := Subtype.ext (mul_assoc t.1 s.1 r.1).symm

/-- An intertwiner from `σ` to `σ'` is one from `σ ∘ ρ` to `σ' ∘ ρ`. -/
def whiskerLeft (ρ : NormalStarAlgHom M N) {σ σ' : NormalStarAlgHom N P}
    (t : intertwiners σ σ') : intertwiners (σ.comp ρ) (σ'.comp ρ) :=
  ⟨t.1, mem_intertwiners.2 fun x => mem_intertwiners.1 t.2 (ρ x)⟩

/-- The image under `σ` of an intertwiner from `ρ` to `ρ'`, an intertwiner from `σ ∘ ρ` to
`σ ∘ ρ'`. -/
def whiskerRight {ρ ρ' : NormalStarAlgHom M N} (s : intertwiners ρ ρ')
    (σ : NormalStarAlgHom N P) : intertwiners (σ.comp ρ) (σ.comp ρ') :=
  ⟨σ s.1, mem_intertwiners.2 fun x => by
    show σ.toStarAlgHom s.1 * σ.toStarAlgHom (ρ.toStarAlgHom x) =
      σ.toStarAlgHom (ρ'.toStarAlgHom x) * σ.toStarAlgHom s.1
    rw [← map_mul, ← map_mul, mem_intertwiners.1 s.2 x]⟩

end NormalStarAlgHom

/-- A bimodule of von Neumann algebras: a Hilbert space with a normal unital `*`-action of `M` from
the left and one of `N` from the right that commute.  Isomorphic bimodules are unitarily equivalent
(`FurtherNotions.BimoduleMaps.nonempty_iso_iff`). -/
structure Bimodule (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) where
  /-- The Hilbert space. -/
  space : Type u
  [normedAddCommGroup : NormedAddCommGroup space]
  [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  /-- The action of `M` from the left. -/
  left : M.toStarSubalgebra →⋆ₐ[ℂ] (space →L[ℂ] space)
  /-- The action of `N` from the right. -/
  right : N.toStarSubalgebra →⋆ₐ[ℂ] (space →L[ℂ] space)ᵐᵒᵖ
  left_normal : IsNormalMap fun x => left x
  right_normal : IsNormalMap fun y => (right y).unop
  left_right_comm : ∀ x y, left x * (right y).unop = (right y).unop * left x

attribute [instance] Bimodule.normedAddCommGroup Bimodule.innerProductSpace
  Bimodule.completeSpace

namespace Bimodule

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A morphism of bimodules: a bounded linear map that commutes with both actions. The morphisms
from the standard bimodule of `M` to itself are exactly the elements of the centre of `M`
(`FurtherNotions.BimoduleMaps.exists_hom_toCLM_eq_iff`).

Convention: these are the 2-morphisms of the bicategory of bimodules and nothing else. Its 1-morphisms are `Bimodule`, composed by `RelativeTensorProduct`; the bicategory itself is `BimoduleBicategory`. -/
@[ext] structure Hom (X Y : Bimodule M N) where
  /-- The underlying bounded linear map. -/
  toCLM : X.space →L[ℂ] Y.space
  comp_left : ∀ x, toCLM ∘L X.left x = Y.left x ∘L toCLM
  comp_right : ∀ y, toCLM ∘L (X.right y).unop = (Y.right y).unop ∘L toCLM

instance : Category.{u} (Bimodule M N) where
  Hom := Hom
  id X := ⟨ContinuousLinearMap.id ℂ _,
    fun x => by simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
    fun y => by simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]⟩
  comp f g := ⟨g.toCLM ∘L f.toCLM,
    fun x => by rw [ContinuousLinearMap.comp_assoc, f.comp_left, ← ContinuousLinearMap.comp_assoc,
      g.comp_left, ContinuousLinearMap.comp_assoc],
    fun y => by rw [ContinuousLinearMap.comp_assoc, f.comp_right,
      ← ContinuousLinearMap.comp_assoc, g.comp_right, ContinuousLinearMap.comp_assoc]⟩
  id_comp f := Hom.ext f.toCLM.comp_id
  comp_id f := Hom.ext f.toCLM.id_comp
  assoc f g h := Hom.ext (ContinuousLinearMap.comp_assoc h.toCLM g.toCLM f.toCLM).symm

end Bimodule

/-- A standard form of the von Neumann algebra `M` in the sense of Haagerup: a faithful normal
representation of `M` on a Hilbert space `L²(M)`, with an antiunitary involution `J` and a self-dual
cone `P`, such that `J M J` is the commutant of `M`, `J c J = c*` for `c` in the centre, `J` fixes
the cone pointwise and `a J a J` maps it into itself. The right action of `y` is `J y* J`, which
makes `L²(M)` an `M`-`M` bimodule, the unit for the relative tensor product.

The standard form is a structure and not a chosen space: any two are related by exactly one unitary
that respects the representation, `J` and the cone
(`VonNeumannAlgebra.StandardForm.exists_unitary`, `VonNeumannAlgebra.StandardForm.unitary_unique`),
and an algebra on a separable space has one (`VonNeumannAlgebra.nonempty_standardForm`). -/
structure StandardForm (M : VonNeumannAlgebra H) where
  /-- The Hilbert space `L²(M)`. -/
  space : Type u
  [normedAddCommGroup : NormedAddCommGroup space]
  [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  /-- The representation of `M` on `L²(M)`. -/
  rep : M.toStarSubalgebra →⋆ₐ[ℂ] (space →L[ℂ] space)
  rep_injective : Function.Injective rep
  rep_normal : IsNormalMap fun x => rep x
  mem_range_rep : ∀ z, z ∈ Set.centralizer (Set.centralizer (Set.range rep)) → z ∈ Set.range rep
  /-- The antiunitary involution. -/
  J : space ≃ₗᵢ⋆[ℂ] space
  J_J : ∀ ξ, J (J ξ) = ξ
  /-- The self-dual cone. -/
  cone : Set space
  cone_eq : cone = {ξ | ∀ η ∈ cone, 0 ≤ ⟪ξ, η⟫_ℂ}
  /-- The right action `ξ y = J y* J ξ`. -/
  right : M.toStarSubalgebra →⋆ₐ[ℂ] (space →L[ℂ] space)ᵐᵒᵖ
  right_apply : ∀ y ξ, (right y).unop ξ = J (rep (star y) (J ξ))
  right_normal : IsNormalMap fun y => (right y).unop
  mem_commutant : ∀ z, z ∈ Set.centralizer (Set.range rep) ↔ ∃ y, (right y).unop = z
  right_of_mem_center : ∀ c : M.toStarSubalgebra, (c : H →L[ℂ] H) ∈ M.commutant →
    (right c).unop = rep c
  J_of_mem_cone : ∀ ξ ∈ cone, J ξ = ξ
  mul_right_mem_cone : ∀ (a : M.toStarSubalgebra) ξ, ξ ∈ cone →
    rep a ((right (star a)).unop ξ) ∈ cone

attribute [instance] StandardForm.normedAddCommGroup StandardForm.innerProductSpace
  StandardForm.completeSpace

namespace StandardForm

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- The standard bimodule `L²(M)`. -/
def toBimodule (S : StandardForm M) : Bimodule M M where
  space := S.space
  left := S.rep
  right := S.right
  left_normal := S.rep_normal
  right_normal := S.right_normal
  left_right_comm x y := (S.mem_commutant _).2 ⟨y, rfl⟩ (S.rep x) ⟨x, rfl⟩

/-- The bounded maps `L²(N) → X` that commute with the right actions of `N`. They stand for the
bounded vectors of `X`. -/
def boundedVectors (S : StandardForm N) (X : Bimodule M N) :
    Submodule ℂ (S.space →L[ℂ] X.space) where
  carrier := {ξ | ∀ y, ξ ∘L (S.right y).unop = (X.right y).unop ∘L ξ}
  add_mem' {a b} ha hb y := by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ha y, hb y]
  zero_mem' y := by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  smul_mem' c ξ hξ y := by
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hξ y]

@[simp] lemma mem_boundedVectors {S : StandardForm N} {X : Bimodule M N}
    {ξ : S.space →L[ℂ] X.space} :
    ξ ∈ S.boundedVectors X ↔ ∀ y, ξ ∘L (S.right y).unop = (X.right y).unop ∘L ξ := Iff.rfl

/-- The `N`-valued inner product `ξ* ξ'` of two bounded vectors: the element of `N` that acts on
`L²(N)` as this operator. It is the only element `y` of `N` with `⟪v, y v'⟫ = ⟪ξ v, ξ' v'⟫` for all
`v`, `v'` (`VonNeumannAlgebra.StandardForm.eq_innerN_iff`). -/
noncomputable def innerN {S : StandardForm N} {X : Bimodule M N}
    (ξ ξ' : S.boundedVectors X) : N.toStarSubalgebra :=
  Classical.choose <| S.mem_range_rep
    (ContinuousLinearMap.adjoint (ξ : S.space →L[ℂ] X.space) ∘L ξ') <|
    Set.mem_centralizer_iff.2 fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    have hS : ContinuousLinearMap.adjoint (S.right (star y)).unop = (S.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have hX : ContinuousLinearMap.adjoint (X.right (star y)).unop = (X.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have h := congrArg (fun A => ContinuousLinearMap.adjoint A) (mem_boundedVectors.1 ξ.2 (star y))
    simp only [ContinuousLinearMap.adjoint_comp, hS, hX] at h
    simp only [ContinuousLinearMap.mul_def]
    rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc,
      ← mem_boundedVectors.1 ξ'.2 y, ContinuousLinearMap.comp_assoc]

lemma rep_innerN {S : StandardForm N} {X : Bimodule M N} (ξ ξ' : S.boundedVectors X) :
    S.rep (innerN ξ ξ') = ContinuousLinearMap.adjoint (ξ : S.space →L[ℂ] X.space) ∘L ξ' :=
  Classical.choose_spec
    (p := fun y => S.rep y = ContinuousLinearMap.adjoint (ξ : S.space →L[ℂ] X.space) ∘L ξ') _

end StandardForm

open StandardForm in
/-- A relative tensor product, or Connes fusion, of an `M`-`N` bimodule `X` and an `N`-`P` bimodule
`Y` over the standard form `S` of `N`: an `M`-`P` bimodule with elements `ξ ⊠ η`, for a bounded
vector `ξ` of `X` and a vector `η` of `Y`, that span a dense subspace, have the inner products
`⟪ξ ⊠ η, ξ' ⊠ η'⟫ = ⟪η, (ξ* ξ') η'⟫` and on which `M` acts through `ξ` and `P` through `η`.

This is a realisation of the product, for any von Neumann algebras. One exists over each standard
form (`VonNeumannAlgebra.StandardForm.nonempty_relativeTensorProduct`), and any two, also over
different standard forms, are isomorphic by a unitary map of bimodules
(`VonNeumannAlgebra.RelativeTensorProduct.exists_unitary_change`). The construction is symmetric:
the bounded vectors of `Y` for the other side give the same space
(`VonNeumannAlgebra.RelativeTensorProduct.exists_opposite`). -/
structure RelativeTensorProduct {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {P : VonNeumannAlgebra L} (S : StandardForm N) (X : Bimodule M N) (Y : Bimodule N P) where
  /-- The underlying `M`-`P` bimodule. -/
  toBimodule : Bimodule M P
  /-- The element `ξ ⊠ η`. -/
  tmul : S.boundedVectors X → Y.space → toBimodule.space
  inner_tmul : ∀ ξ ξ' η η', ⟪tmul ξ η, tmul ξ' η'⟫_ℂ = ⟪η, Y.left (innerN ξ ξ') η'⟫_ℂ
  dense_span : Dense (Submodule.span ℂ
    (Set.range fun p : S.boundedVectors X × Y.space => tmul p.1 p.2) : Set toBimodule.space)
  left_tmul : ∀ x (ξ ξ' : S.boundedVectors X) η, (ξ' : S.space →L[ℂ] X.space) = X.left x ∘L ξ →
    toBimodule.left x (tmul ξ η) = tmul ξ' η
  tmul_right : ∀ z ξ η, (toBimodule.right z).unop (tmul ξ η) = tmul ξ ((Y.right z).unop η)

end VonNeumannAlgebra

/-- The type of von Neumann algebras, each with the Hilbert space on which it acts. It is a
bicategory: the 1-morphisms are the normal unital `*`-homomorphisms and the 2-morphisms are the
intertwiners.  Two of them are equivalent exactly if the algebras are `*`-isomorphic
(`FurtherNotions.NormalHomLaws.nonempty_equivalence_iff`).

Convention: these are the objects alone, and they are all von Neumann algebras; the factors among them are `FactorAlgCat`. The 1-morphisms are `NormalStarAlgHom`, the 2-morphisms its intertwiners, in the instance `VonNeumannAlgCat.bicategory`. -/
structure VonNeumannAlgCat where
  /-- The Hilbert space on which the algebra acts. -/
  space : Type u
  [normedAddCommGroup : NormedAddCommGroup space]
  [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  /-- The von Neumann algebra. -/
  alg : VonNeumannAlgebra space

attribute [instance] VonNeumannAlgCat.normedAddCommGroup VonNeumannAlgCat.innerProductSpace
  VonNeumannAlgCat.completeSpace

namespace VonNeumannAlgCat

open VonNeumannAlgebra VonNeumannAlgebra.NormalStarAlgHom

/-- The strict bicategory of von Neumann algebras, normal unital `*`-homomorphisms and
intertwiners. -/
noncomputable instance bicategory : Bicategory.{u, u} VonNeumannAlgCat.{u} where
  Hom P Q := NormalStarAlgHom P.alg Q.alg
  id P := NormalStarAlgHom.id P.alg
  comp ρ σ := σ.comp ρ
  whiskerLeft ρ _ _ t := NormalStarAlgHom.whiskerLeft ρ t
  whiskerRight s σ := NormalStarAlgHom.whiskerRight s σ
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := by
    apply Subtype.ext; show Subtype.val η = 1 * Subtype.val η * 1; simp only [one_mul, mul_one]
  comp_whiskerLeft _ _ _ _ η := by
    apply Subtype.ext; show Subtype.val η = 1 * Subtype.val η * 1; simp only [one_mul, mul_one]
  id_whiskerRight _ g := by apply Subtype.ext; exact map_one g.toStarAlgHom
  comp_whiskerRight η θ i := by
    apply Subtype.ext; exact map_mul i.toStarAlgHom (Subtype.val θ) (Subtype.val η)
  whiskerRight_id η := by
    apply Subtype.ext; show Subtype.val η = 1 * Subtype.val η * 1; simp only [one_mul, mul_one]
  whiskerRight_comp η g h := by
    apply Subtype.ext
    show h.toStarAlgHom (g.toStarAlgHom (Subtype.val η)) =
      1 * h.toStarAlgHom (g.toStarAlgHom (Subtype.val η)) * 1
    simp only [one_mul, mul_one]
  whisker_assoc _ _ _ η h := by
    apply Subtype.ext
    show h.toStarAlgHom (Subtype.val η) = 1 * h.toStarAlgHom (Subtype.val η) * 1
    simp only [one_mul, mul_one]
  whisker_exchange {_ _ _ _ _ h i} η θ := by
    apply Subtype.ext
    show i.toStarAlgHom (Subtype.val η) * Subtype.val θ =
      Subtype.val θ * h.toStarAlgHom (Subtype.val η)
    exact (mem_intertwiners.1 (Subtype.property θ) (Subtype.val η)).symm
  pentagon _ _ _ i := by
    apply Subtype.ext; show 1 * 1 * i.toStarAlgHom 1 = 1 * 1; simp only [map_one, mul_one]
  triangle _ g := by
    apply Subtype.ext; show 1 * 1 = g.toStarAlgHom 1; simp only [map_one, mul_one]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inclusion of a von Neumann subalgebra. -/
def inclusion {N M : VonNeumannAlgebra H} (h : N ≤ M) :
    (⟨H, N⟩ : VonNeumannAlgCat.{u}) ⟶ ⟨H, M⟩ :=
  (⟨StarSubalgebra.inclusion fun _ hx => h hx, fun _ => le_rfl,
    fun _ _ => tendsto_comap.mono_left inf_le_left⟩ : NormalStarAlgHom N M)

end VonNeumannAlgCat

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- The adjoint operator of a morphism of bimodules, a morphism in the other direction. -/
def Hom.adjoint {X Y : Bimodule M N} (s : X ⟶ Y) : Y ⟶ X :=
  ⟨ContinuousLinearMap.adjoint s.toCLM, fun x => by
    have hX : ContinuousLinearMap.adjoint (X.left (star x)) = X.left x := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
    have hY : ContinuousLinearMap.adjoint (Y.left (star x)) = Y.left x := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, star_star]
    have h := congrArg ContinuousLinearMap.adjoint (s.comp_left (star x))
    simp only [ContinuousLinearMap.adjoint_comp, hX, hY] at h
    exact h.symm, fun y => by
    have hX : ContinuousLinearMap.adjoint (X.right (star y)).unop = (X.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have hY : ContinuousLinearMap.adjoint (Y.right (star y)).unop = (Y.right y).unop := by
      rw [← ContinuousLinearMap.star_eq_adjoint, map_star, MulOpposite.unop_star, star_star]
    have h := congrArg ContinuousLinearMap.adjoint (s.comp_right (star y))
    simp only [ContinuousLinearMap.adjoint_comp, hX, hY] at h
    exact h.symm⟩

end VonNeumannAlgebra.Bimodule

end
