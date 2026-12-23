import Canon.AlgebraicGeometry.Modules.TensorTwist
import Canon.AlgebraicGeometry.Stack.BunG
import Canon.Skein.Cluster.FockGoncharov.Torus
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pseudofunctor

attribute [-instance] CoGrothendieck.categoryStruct

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The pseudofunctor `T ↦ Mod(X ×_S T)` on `(Sch/S)ᵒᵖ`, with the pullback functors.
See more: fgv-whittaker-patterns, §0.3, unnumbered.
See more: frenkel-lectures-langlands-cft, §3.3, p. 39, prose.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
See more: zhu-intro-affine-grassmannians, §0.1, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
def relativeModules : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1} :=
  (Over.pullback p ⋙ Over.forget X).op.toPseudofunctor.comp
    (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁)

/-- Cartesian morphisms of families of modules: `(f, φ) : (T', M') → (T, M)` with
`φ : M' ≅ (1 × f)^* M` an isomorphism.
See more: fgv-whittaker-patterns, §0.3, unnumbered.
See more: frenkel-lectures-langlands-cft, §3.3, p. 39, prose.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
See more: zhu-intro-affine-grassmannians, §0.1, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
def relativeModules.cartesian :
    MorphismProperty (CoGrothendieck (relativeModules p)) :=
  fun _ _ f ↦ IsIso f.fiber

/-- Identities are cartesian and cartesian morphisms compose.
See more: fgv-whittaker-patterns, §0.3, unnumbered.
See more: frenkel-lectures-langlands-cft, §3.3, p. 39, prose.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
See more: zhu-intro-affine-grassmannians, §0.1, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
instance : (relativeModules.cartesian p).IsMultiplicative where
  id_mem a := show IsIso (((relativeModules p).mapId ⟨op a.base⟩).inv.toNatTrans.app a.fiber) from
    inferInstance
  comp_mem {_ _ c} f g hf hg := by
    have h₁ : IsIso f.fiber := hf
    have h₂ : IsIso (((relativeModules p).map f.base.op.toLoc).toFunctor.map g.fiber) := by
      have : IsIso g.fiber := hg
      exact Functor.map_isIso _ _
    have h₃ : IsIso (((relativeModules p).mapComp g.base.op.toLoc
      f.base.op.toLoc).inv.toNatTrans.app c.fiber) := inferInstance
    exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₂ h₃)

/-- `Bun_n`, the moduli stack of rank `n` vector bundles on `X`, fibred in groupoids over
`Sch/S`: pairs `(T, M)` with `M` locally free of rank `n` on `X ×_S T`, and cartesian morphisms.
See more: fgv-whittaker-patterns, §0.3, unnumbered.
See more: frenkel-lectures-langlands-cft, §3.3, p. 39, prose.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
See more: zhu-intro-affine-grassmannians, §0.1, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
abbrev BunVect (n : ℕ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun a : WideSubcategory (relativeModules.cartesian p) ↦
    Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj a.obj.base).left) n
      a.obj.fiber

/-- `𝔾_m = torusScheme R ℤ = Spec R[t, t⁻¹]` is a group scheme over `Spec R`, by Mathlib's
Hopf algebra `R[ℤ]` (`instGrpObjSpecAsOverSpec`).
See more: gaitsgory-recent-progress-bourbaki, §1.1.1, unnumbered.
See more: gaitsgory-rozenblyum-vol1, §2.6, Example (II).
See more: gaitsgory-seminar-notes-2009, §1.1, unnumbered.
Catalogue: rt-con-picard-stack. -/
instance instGrpObjMultiplicativeGroup (R : CommRingCat.{u}) :
    GrpObj (Over.mk (torusScheme R ℤ ↘ Spec R)) :=
  inferInstanceAs (GrpObj ((Spec _).asOver (Spec R)))

/-- The Picard stack `Pic(X) = Bun_{𝔾_m}` of `X → Spec R`: families of `𝔾_m`-torsors (line
bundles).
See more: gaitsgory-recent-progress-bourbaki, §1.1.1, unnumbered.
See more: gaitsgory-rozenblyum-vol1, §2.6, Example (II).
See more: gaitsgory-seminar-notes-2009, §1.1, unnumbered.
Catalogue: rt-con-picard-stack. -/
abbrev Pic {R : CommRingCat.{u}} (q : X ⟶ Spec R) : Type (u + 1) :=
  BunG q (torusScheme R ℤ ↘ Spec R)

/-- The fibre `Mod(X ×_S T)` of `relativeModules` is abelian.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
instance (T : Over S) : Abelian ((relativeModules p).obj ⟨op T⟩) :=
  inferInstanceAs (Abelian ((Over.pullback p).obj T).left.Modules)

/-- `Bun_{n₁} ×_{Sch/S} Bun_{n₂}`, the fibre product of `Bun_{n₁}` and `Bun_{n₂}` over `Sch/S`:
pairs `(M₁, M₂)` of vector bundles of ranks `n₁`, `n₂` on `X ×_S T` over one test scheme `T`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
structure BunVectPair (n₁ n₂ : ℕ) where
  /-- The test scheme `T`. -/
  base : Over S
  /-- The rank-`n₁` bundle `M₁`. -/
  fst : (relativeModules p).obj ⟨op base⟩
  /-- The rank-`n₂` bundle `M₂`. -/
  snd : (relativeModules p).obj ⟨op base⟩
  fst_rank : Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj base).left) n₁ fst
  snd_rank : Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj base).left) n₂ snd

namespace BunVectPair

/-- A morphism of `Bun_{n₁} ×_{Sch/S} Bun_{n₂}` over `f : T' → T`: cartesian morphisms of the two
bundles over the same `f`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
@[ext]
structure Hom {n₁ n₂ : ℕ} (a b : BunVectPair p n₁ n₂) where
  /-- On `M₁`. -/
  fst : (⟨a.base, a.fst⟩ : CoGrothendieck (relativeModules p)) ⟶ ⟨b.base, b.fst⟩
  /-- On `M₂`. -/
  snd : (⟨a.base, a.snd⟩ : CoGrothendieck (relativeModules p)) ⟶ ⟨b.base, b.snd⟩
  base_eq : fst.base = snd.base
  cartesian : relativeModules.cartesian p fst ∧ relativeModules.cartesian p snd

/-- The identity morphism of `Bun_{n₁} ×_{Sch/S} Bun_{n₂}`: the identity on both bundles.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
protected def Hom.id {n₁ n₂ : ℕ} (a : BunVectPair p n₁ n₂) : Hom p a a :=
  ⟨𝟙 _, 𝟙 _, rfl, MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _⟩

/-- Composition of morphisms of `Bun_{n₁} ×_{Sch/S} Bun_{n₂}`, on `M₁` and on `M₂`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
protected def Hom.comp {n₁ n₂ : ℕ} {a b c : BunVectPair p n₁ n₂} (f : Hom p a b)
    (g : Hom p b c) : Hom p a c :=
  ⟨f.fst ≫ g.fst, f.snd ≫ g.snd,
    show f.fst.base ≫ g.fst.base = f.snd.base ≫ g.snd.base by rw [f.base_eq, g.base_eq],
    MorphismProperty.comp_mem _ _ _ f.cartesian.1 g.cartesian.1,
    MorphismProperty.comp_mem _ _ _ f.cartesian.2 g.cartesian.2⟩

section Plumbing
variable {n₁ n₂ : ℕ} {a b c : BunVectPair p n₁ n₂}

/-- The `M₁`-component of the identity is the identity.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.id_fst (a : BunVectPair p n₁ n₂) : (Hom.id p a).fst = 𝟙 _ := rfl
/-- The `M₂`-component of the identity is the identity.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.id_snd (a : BunVectPair p n₁ n₂) : (Hom.id p a).snd = 𝟙 _ := rfl
/-- The `M₁`-component of a composite is the composite of the components.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.comp_fst (f : Hom p a b) (g : Hom p b c) : (Hom.comp p f g).fst = f.fst ≫ g.fst := rfl
/-- The `M₂`-component of a composite is the composite of the components.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.comp_snd (f : Hom p a b) (g : Hom p b c) : (Hom.comp p f g).snd = f.snd ≫ g.snd := rfl

end Plumbing

/-- `Bun_{n₁} ×_{Sch/S} Bun_{n₂}` as a category (fibred in groupoids over `Sch/S`).
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
instance (n₁ n₂ : ℕ) : Category (BunVectPair p n₁ n₂) where
  Hom := Hom p
  id := Hom.id p
  comp := Hom.comp p
  id_comp f := Hom.ext (by rw [Hom.comp_fst, Hom.id_fst, Category.id_comp])
    (by rw [Hom.comp_snd, Hom.id_snd, Category.id_comp])
  comp_id f := Hom.ext (by rw [Hom.comp_fst, Hom.id_fst, Category.comp_id])
    (by rw [Hom.comp_snd, Hom.id_snd, Category.comp_id])
  assoc f g h := Hom.ext (by rw [Hom.comp_fst, Hom.comp_fst, Hom.comp_fst, Hom.comp_fst,
      Category.assoc])
    (by rw [Hom.comp_snd, Hom.comp_snd, Hom.comp_snd, Hom.comp_snd, Category.assoc])

end BunVectPair

/-- `Fl^n_{n₁,n₂}` (`n = n₁ + n₂`): families over `T` of short exact sequences
`0 → M₁ → M → M₂ → 0` on `X ×_S T` of vector bundles of ranks `n₁`, `n`, `n₂`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
structure VectExtension (n₁ n₂ : ℕ) where
  /-- The test scheme `T`. -/
  base : Over S
  /-- The subbundle `M₁`. -/
  sub : (relativeModules p).obj ⟨op base⟩
  /-- The middle term `M`. -/
  mid : (relativeModules p).obj ⟨op base⟩
  /-- The quotient `M₂`. -/
  quot : (relativeModules p).obj ⟨op base⟩
  /-- `M₁ → M`. -/
  ι : sub ⟶ mid
  /-- `M → M₂`. -/
  π : mid ⟶ quot
  zero : ι ≫ π = 0
  shortExact : (ShortComplex.mk ι π zero).ShortExact
  sub_rank : Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj base).left) n₁ sub
  mid_rank : Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj base).left) (n₁ + n₂)
    mid
  quot_rank : Scheme.Modules.IsLocallyFreeOfRank (Y := ((Over.pullback p).obj base).left) n₂ quot

namespace VectExtension

/-- A morphism of `Fl^n_{n₁,n₂}` over `f : T' → T`: cartesian morphisms of the three terms over
the same `f` commuting with `ι` and `π`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
@[ext]
structure Hom {n₁ n₂ : ℕ} (a b : VectExtension p n₁ n₂) where
  /-- On `M₁`. -/
  sub : (⟨a.base, a.sub⟩ : CoGrothendieck (relativeModules p)) ⟶ ⟨b.base, b.sub⟩
  /-- On `M`. -/
  mid : (⟨a.base, a.mid⟩ : CoGrothendieck (relativeModules p)) ⟶ ⟨b.base, b.mid⟩
  /-- On `M₂`. -/
  quot : (⟨a.base, a.quot⟩ : CoGrothendieck (relativeModules p)) ⟶ ⟨b.base, b.quot⟩
  sub_base : sub.base = mid.base
  quot_base : quot.base = mid.base
  comm_ι : CommSq (Y := ⟨a.base, a.mid⟩) (Z := ⟨b.base, b.mid⟩) sub
    ((CoGrothendieck.ι (relativeModules p) a.base).map a.ι)
    ((CoGrothendieck.ι (relativeModules p) b.base).map b.ι) mid
  comm_π : CommSq (Y := ⟨a.base, a.quot⟩) (Z := ⟨b.base, b.quot⟩) mid
    ((CoGrothendieck.ι (relativeModules p) a.base).map a.π)
    ((CoGrothendieck.ι (relativeModules p) b.base).map b.π) quot
  cartesian : relativeModules.cartesian p sub ∧ relativeModules.cartesian p mid ∧
    relativeModules.cartesian p quot

/-- The identity morphism of `Fl^n_{n₁,n₂}`: the identity on each of the three terms.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
protected def Hom.id {n₁ n₂ : ℕ} (a : VectExtension p n₁ n₂) : Hom p a a :=
  ⟨𝟙 _, 𝟙 _, 𝟙 _, rfl, rfl,
    ⟨(Category.id_comp (X := (⟨a.base, a.sub⟩ : CoGrothendieck (relativeModules p)))
      (Y := ⟨a.base, a.mid⟩) ((CoGrothendieck.ι (relativeModules p) a.base).map a.ι)).trans
      (Category.comp_id (X := (⟨a.base, a.sub⟩ : CoGrothendieck (relativeModules p)))
      (Y := ⟨a.base, a.mid⟩) ((CoGrothendieck.ι (relativeModules p) a.base).map a.ι)).symm⟩,
    ⟨(Category.id_comp (X := (⟨a.base, a.mid⟩ : CoGrothendieck (relativeModules p)))
      (Y := ⟨a.base, a.quot⟩) ((CoGrothendieck.ι (relativeModules p) a.base).map a.π)).trans
      (Category.comp_id (X := (⟨a.base, a.mid⟩ : CoGrothendieck (relativeModules p)))
      (Y := ⟨a.base, a.quot⟩) ((CoGrothendieck.ι (relativeModules p) a.base).map a.π)).symm⟩,
    ⟨MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _, MorphismProperty.id_mem _ _⟩⟩

/-- Composition of morphisms of `Fl^n_{n₁,n₂}`, termwise on `M₁`, `M` and `M₂`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
protected def Hom.comp {n₁ n₂ : ℕ} {a b c : VectExtension p n₁ n₂} (f : Hom p a b)
    (g : Hom p b c) : Hom p a c :=
  ⟨f.sub ≫ g.sub, f.mid ≫ g.mid, f.quot ≫ g.quot,
    show f.sub.base ≫ g.sub.base = f.mid.base ≫ g.mid.base by rw [f.sub_base, g.sub_base],
    show f.quot.base ≫ g.quot.base = f.mid.base ≫ g.mid.base by rw [f.quot_base, g.quot_base],
    f.comm_ι.horiz_comp g.comm_ι, f.comm_π.horiz_comp g.comm_π,
    ⟨MorphismProperty.comp_mem _ _ _ f.cartesian.1 g.cartesian.1, MorphismProperty.comp_mem _ _ _
      f.cartesian.2.1 g.cartesian.2.1, MorphismProperty.comp_mem _ _ _ f.cartesian.2.2
      g.cartesian.2.2⟩⟩

section Plumbing
variable {n₁ n₂ : ℕ} {a b c : VectExtension p n₁ n₂}

/-- The `M₁`-component of the identity is the identity.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.id_sub (a : VectExtension p n₁ n₂) : (Hom.id p a).sub = 𝟙 _ := rfl
/-- The `M`-component of the identity is the identity.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.id_mid (a : VectExtension p n₁ n₂) : (Hom.id p a).mid = 𝟙 _ := rfl
/-- The `M₂`-component of the identity is the identity.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.id_quot (a : VectExtension p n₁ n₂) : (Hom.id p a).quot = 𝟙 _ := rfl
/-- The `M₁`-component of a composite is the composite of the components.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.comp_sub (f : Hom p a b) (g : Hom p b c) : (Hom.comp p f g).sub = f.sub ≫ g.sub := rfl
/-- The `M`-component of a composite is the composite of the components.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.comp_mid (f : Hom p a b) (g : Hom p b c) : (Hom.comp p f g).mid = f.mid ≫ g.mid := rfl
/-- The `M₂`-component of a composite is the composite of the components.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
lemma Hom.comp_quot (f : Hom p a b) (g : Hom p b c) :
    (Hom.comp p f g).quot = f.quot ≫ g.quot := rfl

end Plumbing

/-- `Fl^n_{n₁,n₂}` as a category (fibred in groupoids over `Sch/S`).
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
instance (n₁ n₂ : ℕ) : Category (VectExtension p n₁ n₂) where
  Hom := Hom p
  id := Hom.id p
  comp := Hom.comp p
  id_comp f := Hom.ext (by rw [Hom.comp_sub, Hom.id_sub, Category.id_comp])
    (by rw [Hom.comp_mid, Hom.id_mid, Category.id_comp])
    (by rw [Hom.comp_quot, Hom.id_quot, Category.id_comp])
  comp_id f := Hom.ext (by rw [Hom.comp_sub, Hom.id_sub, Category.comp_id])
    (by rw [Hom.comp_mid, Hom.id_mid, Category.comp_id])
    (by rw [Hom.comp_quot, Hom.id_quot, Category.comp_id])
  assoc f g h := Hom.ext (by rw [Hom.comp_sub, Hom.comp_sub, Hom.comp_sub, Hom.comp_sub,
      Category.assoc])
    (by rw [Hom.comp_mid, Hom.comp_mid, Hom.comp_mid, Hom.comp_mid, Category.assoc])
    (by rw [Hom.comp_quot, Hom.comp_quot, Hom.comp_quot, Hom.comp_quot, Category.assoc])

/-- `p_{n₁,n₂} : Fl^n_{n₁,n₂} → Bun_n`, remembering the middle term `M`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def toMid (n₁ n₂ : ℕ) : VectExtension p n₁ n₂ ⥤ BunVect p (n₁ + n₂) where
  obj a := ⟨⟨⟨a.base, a.mid⟩⟩, a.mid_rank⟩
  map f := ObjectProperty.homMk ⟨f.mid, f.cartesian.2.1⟩
  map_id a := ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
    ((Hom.id_mid p a).trans (eq_of_heq (congr_arg_heq CategoryStruct.id rfl))))
  map_comp f g := ObjectProperty.hom_ext _ (WideSubcategory.hom_ext _
    ((Hom.comp_mid p f g).trans (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))))

/-- `q_{n₁,n₂} : Fl^n_{n₁,n₂} → Bun_{n₁} ×_{Sch/S} Bun_{n₂}`, remembering `(M₁, M₂)` over the
same `T`, and a morphism's two components over the same `T' → T`.
See more: gaitsgory-vanishing-conjecture, §6.1, unnumbered (p. 39, prose).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def toSubQuot (n₁ n₂ : ℕ) : VectExtension p n₁ n₂ ⥤ BunVectPair p n₁ n₂ where
  obj a := ⟨a.base, a.sub, a.quot, a.sub_rank, a.quot_rank⟩
  map f := ⟨f.sub, f.quot, f.sub_base.trans f.quot_base.symm, f.cartesian.1, f.cartesian.2.2⟩
  map_id a := BunVectPair.Hom.ext
    ((Hom.id_sub p a).trans (eq_of_heq (congr_arg_heq CategoryStruct.id rfl)))
    ((Hom.id_quot p a).trans (eq_of_heq (congr_arg_heq CategoryStruct.id rfl)))
  map_comp f g := BunVectPair.Hom.ext
    ((Hom.comp_sub p f g).trans (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))
    ((Hom.comp_quot p f g).trans (eq_of_heq (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)))

end VectExtension

/-- Change of group along `i : 𝒫 → 𝒢` (`P ↪ G` or `P ↠ M`): a `𝒫`-torsor `E` and a
`𝒢`-torsor `F` on `X ×_S T` with a `𝒫`-equivariant `φ : E → F` over `X ×_S T`, so that
`F ≅ E ×^𝒫 𝒢`.
See more: gaitsgory-outline-gl2, §6.2.1.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
structure Bun.Induction {ℋ 𝒢 : Over X} [GrpObj ℋ] [GrpObj 𝒢] (i : ℋ ⟶ 𝒢) [IsMonHom i] where
  /-- The test scheme `T`. -/
  base : Over S
  /-- The `𝒫`-torsor `E`. -/
  torsor : Scheme.Torsor ℋ ((Over.pullback p).obj base)
  /-- The induced `𝒢`-torsor `F`. -/
  induced : Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- The equivariant map `φ : E → F`. -/
  map : torsor.tot ⟶ induced.tot
  map_proj : map ≫ induced.proj = torsor.proj
  smul_map : ModObj.smul (M := ℋ) (X := torsor.tot) ≫ map =
    (i ⊗ₘ map) ≫ ModObj.smul (M := 𝒢) (X := induced.tot)

namespace Bun.Induction

variable {ℋ 𝒢 : Over X} [GrpObj ℋ] [GrpObj 𝒢] {i : ℋ ⟶ 𝒢} [IsMonHom i]

/-- A morphism of `Bun.Induction`: morphisms of `Bun_𝒫` and `Bun_𝒢` over the same `T' → T`
commuting with `φ`.
See more: gaitsgory-outline-gl2, §6.2.1.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
@[ext]
structure Hom (a b : Bun.Induction p i) where
  /-- On the `𝒫`-torsors. -/
  src : (⟨a.base, a.torsor⟩ : Bun p ℋ) ⟶ ⟨b.base, b.torsor⟩
  /-- On the `𝒢`-torsors. -/
  tgt : (⟨a.base, a.induced⟩ : Bun p 𝒢) ⟶ ⟨b.base, b.induced⟩
  base_eq : src.base = tgt.base
  map_comm : a.map ≫ tgt.tot = src.tot ≫ b.map

/-- `Bun.Induction` as a category (fibred in groupoids over `Sch/S`).
See more: gaitsgory-outline-gl2, §6.2.1.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
instance : Category (Bun.Induction p i) where
  Hom := Hom p
  id a := ⟨𝟙 _, 𝟙 _, rfl, show a.map ≫ 𝟙 _ = 𝟙 _ ≫ a.map by
    simp only [Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.src ≫ g.src, f.tgt ≫ g.tgt,
    show f.src.base ≫ g.src.base = f.tgt.base ≫ g.tgt.base by rw [f.base_eq, g.base_eq],
    show _ ≫ f.tgt.tot ≫ g.tgt.tot = (f.src.tot ≫ g.src.tot) ≫ _ by
      rw [← Category.assoc, f.map_comm, Category.assoc, g.map_comm, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The leg `Bun.Induction i → Bun_𝒫`, `(E, F, φ) ↦ E`. At an arbitrary group scheme `𝒢` it need not be one.
See more: gaitsgory-outline-gl2, §6.2.1.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
def toSource : Bun.Induction p i ⥤ Bun p ℋ where
  obj a := ⟨a.base, a.torsor⟩
  map f := f.src
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The leg `Bun.Induction i → Bun_𝒢`, `(E, F, φ) ↦ F`: `p_P` for `i = (P ↪ G)`, `q_P` for
`i = (P ↠ M)`, read through `toSource` where that is an equivalence (`𝒢` affine over `X`).
See more: gaitsgory-outline-gl2, §6.2.1.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
def toTarget : Bun.Induction p i ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.induced⟩
  map f := f.tgt
  map_id _ := rfl
  map_comp _ _ := rfl

end Bun.Induction

/-- `Hom_0(M, M')(T)`: maps `φ : M_T → M'_T` on `X ×_S T` injective on every fibre `X_t`,
`t ∈ T` (the `T`-points of the open subset of injective maps in `Hom(M, M')`).
See more: fgv-whittaker-patterns, §2.4.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def injectiveBundleMaps (M M' : X.Modules) (T : Over S) :
    Set ((Scheme.Modules.pullback ((Over.pullback p).obj T).hom).obj M ⟶
      (Scheme.Modules.pullback ((Over.pullback p).obj T).hom).obj M') :=
  {φ | ∀ t : T.left, Mono ((Scheme.Modules.pullback ((Over.pullback p).map (Over.homMk
    (U := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)) (T.left.fromSpecResidueField t)
      rfl)).left).map φ)}

/-- `π : Hom_0(M, M') → Coh_0`: a fibrewise injection `φ : M_T → M'_T` goes to its cokernel
`M'_T/M_T = coker φ` on `X ×_S T`, an arbitrary `O`-module here. When `X` is a curve and `M`, `M'`
are vector bundles of the same rank, `coker φ` is a torsion sheaf, of degree
`d = deg M' - deg M`, a point of `Coh_0^d`. `Coh_0` is realised upstream (`Laumon.TorsionSheaves`,
`Laumon.IsTorsionFamily`, length `d` for `Coh_0^d`); missing are the degree of bundles and the
theorem that `coker φ` is a torsion family.
See more: fgv-whittaker-patterns, §2.4.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
def injectiveBundleMaps.torsionQuotient {M M' : X.Modules} {T : Over S}
    (φ : injectiveBundleMaps p M M' T) : ((Over.pullback p).obj T).left.Modules :=
  cokernel φ.1

end AlgebraicGeometry
