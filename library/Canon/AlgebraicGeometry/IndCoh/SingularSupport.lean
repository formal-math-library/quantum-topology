import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

universe w u' v u

open CategoryTheory Limits Opposite Simplicial TopologicalSpace

namespace CategoryTheory.Functor
/-- The subfunctor of `F : D ⥤ SSet` cut out by vertex properties `P d` stable under the
transition maps, `d ↦` the full simplicial subset of `F d` on the vertices satisfying `P d`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def restrictFullSubcomplex {D : Type*} [Category D] (F : D ⥤ SSet.{u'})
    (P : ∀ d, (F.obj d) _⦋0⦌ → Prop)
    (hP : ∀ {d d' : D} (g : d ⟶ d') (x : (F.obj d) _⦋0⦌), P d x → P d' ((F.map g).app _ x)) :
    D ⥤ SSet.{u'} where
  obj d := (F.obj d).fullSubcomplex (P d)
  map {d d'} g := SSet.Subcomplex.lift (((F.obj d).fullSubcomplex (P d)).ι ≫ F.map g) <| by
    rintro n _ ⟨σ, rfl⟩ f
    change P d' ((F.obj d').map f.op ((F.map g).app n σ.1))
    rw [← types_comp_apply ((F.map g).app n) ((F.obj d').map f.op), ← (F.map g).naturality,
      types_comp_apply]
    exact hP g _ (σ.2 f)
  map_id d := by
    ext n σ
    apply Subtype.ext
    change (F.map (𝟙 d)).app n σ.1 = σ.1
    rw [F.map_id]
    rfl
  map_comp {d d' d''} g g' := by
    ext n σ
    apply Subtype.ext
    change (F.map (g ≫ g')).app n σ.1 = (F.map g').app n ((F.map g).app n σ.1)
    rw [F.map_comp]
    rfl
end CategoryTheory.Functor

namespace AlgebraicGeometry
set_option linter.checkUnivs false in
/-- A singular-support formalism on a category `C` of quasi-smooth DG schemes: `Z ↦ IndCoh(Z)` a
quasi-category with `!`-pullback `g^!`; the poset `sing Z` of conical Zariski-closed
`Y ⊂ Sing(Z)` (top `Sing(Z)`) with pullback `g^* Y = closure of Sing(g)(Y ×_Z Z')`; the vertices
of `IndCoh_Y(Z)`, monotone in `Y`, everything for `Y = Sing(Z)`, and carried by `g^!` into
`IndCoh_{g^* Y}(Z')`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
structure SingularSupportFormalism (C : Type u) [Category.{v} C] where
  /-- `Z ↦ IndCoh(Z)`, `g ↦ g^!`. -/
  indCoh : Cᵒᵖ ⥤ SSet.{u'}
  quasicategory (Z : Cᵒᵖ) : (indCoh.obj Z).Quasicategory
  /-- `Z ↦ {Y ⊂ Sing(Z) conical Zariski-closed}`, `g ↦ g^*`. -/
  sing : Cᵒᵖ ⥤ Type w
  [order (Z : Cᵒᵖ) : PartialOrder (sing.obj Z)]
  [orderTop (Z : Cᵒᵖ) : OrderTop (sing.obj Z)]
  /-- `M ∈ IndCoh_Y(Z)`, i.e. `SingSupp(M) ⊆ Y`, for a vertex `M` of `IndCoh(Z)`. -/
  bounded {Z : Cᵒᵖ} : sing.obj Z → (indCoh.obj Z) _⦋0⦌ → Prop
  bounded_mono {Z : Cᵒᵖ} {Y Y' : sing.obj Z} : Y ≤ Y' → bounded Y ≤ bounded Y'
  bounded_top {Z : Cᵒᵖ} (M : (indCoh.obj Z) _⦋0⦌) : bounded ⊤ M
  bounded_map {Z Z' : Cᵒᵖ} (g : Z ⟶ Z') (Y : sing.obj Z) (M : (indCoh.obj Z) _⦋0⦌) :
    bounded Y M → bounded (sing.map g Y) ((indCoh.map g).app _ M)

namespace SingularSupportFormalism
attribute [instance] order orderTop
variable {C : Type u} [Category.{v} C] (P : SingularSupportFormalism.{w, u'} C) (f : Arrow C)
  [∀ n : ℕ, HasWidePullback.{0} f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]

/-- The augmented Čech nerve `Z^• → Z₂` of `f : Z₁ → Z₂` as a functor
`AugmentedSimplexCategory ⥤ Cᵒᵖ` (the initial object goes to `Z₂`, `⦋n⦌` to `Z₁^{×_{Z₂}(n+1)}`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
noncomputable abbrev cechDiagram : AugmentedSimplexCategory ⥤ Cᵒᵖ :=
  AugmentedSimplexCategory.equivAugmentedCosimplicialObject.inverse.obj f.augmentedCechNerve.rightOp

/-- The bounds `Y^•`: `Y^a ⊂ Sing(Z^a)` is the pullback of `Y ⊂ Sing(Z₂)` along the augmentation
`Z^a → Z₂` (so `Y^a = Y` at the augmentation level). Here `f` is any arrow with the wide
pullbacks; no smoothness is assumed, and `Y^a` is a preimage of `Y` only in the smooth case.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
noncomputable def cechBound (Y : P.sing.obj (op f.right)) (a : AugmentedSimplexCategory) :
    P.sing.obj ((cechDiagram f).obj a) :=
  P.sing.map ((cechDiagram f).map (WithInitial.starInitial.to a)) Y

/-- The augmented cosimplicial ∞-category `IndCoh_{Y^•}(Z^•)` over the Čech nerve of
`f : Z₁ → Z₂`: level `a` is the full simplicial subset of `IndCoh(Z^a)` on the vertices bounded
by `Y^a`, with `!`-pullback along the structure maps, augmented by `IndCoh_Y(Z₂)`.
Nothing requires `f` to be smooth or a smooth cover; that is the intended input, not a hypothesis.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
noncomputable def cechIndCoh (Y : P.sing.obj (op f.right)) :
    CosimplicialObject.Augmented SSet.{u'} :=
  AugmentedSimplexCategory.equivAugmentedCosimplicialObject.functor.obj <|
    (cechDiagram f ⋙ P.indCoh).restrictFullSubcomplex (fun a ↦ P.bounded (P.cechBound f Y a))
      fun {a b} θ M hM ↦ by
        have e : P.cechBound f Y b =
            P.sing.map ((cechDiagram f).map θ) (P.cechBound f Y a) := by
          rw [cechBound, ← WithInitial.starInitial.hom_ext (WithInitial.starInitial.to a ≫ θ)
            (WithInitial.starInitial.to b), Functor.map_comp, Functor.map_comp]
          rfl
        rw [e]
        exact P.bounded_map ((cechDiagram f).map θ) _ M hM
end SingularSupportFormalism
end AlgebraicGeometry

namespace Submodule
variable {A : Type u} [Ring A] (I : Submodule A A)

/-- The idealizer `D̃ = {d ∈ A | I d ⊆ I}` of a left ideal `I`, the largest subring in
which `I` is a two-sided ideal (BD: the normalizer of `I = D_S Θ_{S/Y}` in `D_S`).
This is the ring-level normalizer, for one ring `A` and any left ideal `I`, both free. The source
prints sheaves of associative algebras on `S_ét`: `D̃_S ⊂ D_S` is the normalizer of the left ideal
`I = D_S Θ_{S/Y}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-s-acting-d-s-i-endomorphism-identification. -/
def idealizer : Subring A where
  carrier := {d | ∀ x ∈ I, x * d ∈ I}
  mul_mem' {a b} ha hb x hx := by rw [← mul_assoc]; exact hb _ (ha x hx)
  one_mem' x hx := by rwa [mul_one]
  add_mem' {a b} ha hb x hx := by rw [mul_add]; exact I.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := by rw [mul_zero]; exact I.zero_mem
  neg_mem' {a} ha x hx := by rw [mul_neg]; exact I.neg_mem (ha x hx)

/-- `I` as a two-sided ideal of its idealizer `D̃`, `{d ∈ D̃ | d ∈ I}`.
Ring-level form: `A` is one ring and `I` a free left ideal; the printed case is the regime
`A = Γ(U, D_S)`, `I = Γ(U, D_S Θ_{S/Y})` on an affine chart, and the sheaf form is not built.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-s-acting-d-s-i-endomorphism-identification. -/
def idealizerIdeal : TwoSidedIdeal I.idealizer :=
  .mk' {d | (d : A) ∈ I} I.zero_mem (fun hx hy ↦ I.add_mem hx hy) (fun hx ↦ I.neg_mem hx)
    (fun {x _} hy ↦ I.smul_mem (x : A) hy) (fun {_ y} hx ↦ y.2 _ hx)

/-- `(D_Y)_S = D̃ ⧸ I`, the quotient ring of the idealizer `D̃` of `I` by `I`.
Ring-level form: `A` is one ring and `I` a free left ideal; the source's `(D_Y)_S = D̃_S / I` is a
sheaf of algebras on `S_ét`, met here only in the regime `A = Γ(U, D_S)`,
`I = Γ(U, D_S Θ_{S/Y})` on an affine chart `U`; the sheaf form is not built.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-s-acting-d-s-i-endomorphism-identification. -/
abbrev IdealizerQuotient : Type u := I.idealizerIdeal.ringCon.Quotient

/-- The right action of `D̃` on the `A`-module `A ⧸ I`, `[x] · d = [x d]`, as a ring map
`D̃ → End_A(A ⧸ I)ᵐᵒᵖ`; it kills `I`.
The printed action is that of `(D_Y)_S = D̃ ⧸ I`; it is realised by `quotientRightActionEquiv`
as the lift of this map through the quotient by `I`. Here `A` is a single ring (in the printed
case the sections of `D_S` on an affine chart), not the sheaf `D_S` on `S_ét`, and `I` is a free
parameter, not built as `D_S Θ_{S/Y}`; a statement of the source's identification must supply
`A = Γ(U, D_S)`, `I = Γ(U, D_S Θ_{S/Y})` and show that the sheaf normalizer agrees with the
idealizer on sections.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-s-acting-d-s-i-endomorphism-identification. -/
def quotientRightAction : I.idealizer →+* (Module.End A (A ⧸ I))ᵐᵒᵖ where
  toFun d := .op (I.mapQ I (LinearMap.toSpanSingleton A A (d : A)) fun x hx ↦ d.2 x hx)
  map_one' := by
    congr 1; ext; change Quotient.mk ((1 : A) • (1 : A)) = Quotient.mk (1 : A)
    rw [one_smul]
  map_mul' d e := by
    congr 1; ext
    change Quotient.mk ((1 : A) • ((d : A) * e)) = Quotient.mk (((1 : A) • (d : A)) • (e : A))
    simp only [smul_eq_mul, one_mul]
  map_zero' := by
    congr 1; ext; change Quotient.mk ((1 : A) • (0 : A)) = _
    simp only [smul_eq_mul, mul_zero, Quotient.mk_zero, LinearMap.zero_comp, LinearMap.zero_apply]
  map_add' d e := by
    congr 1; ext; change Quotient.mk ((1 : A) • ((d : A) + e)) =
      (Quotient.mk ((1 : A) • (d : A)) : A ⧸ I) + Quotient.mk ((1 : A) • (e : A))
    simp only [smul_eq_mul, one_mul, Quotient.mk_add]

/-- The right action of `(D_Y)_S = D̃ ⧸ I` on the `A`-module `A ⧸ I`, `[x] · [d] = [x d]`,
identifies `(D_Y)_S` with `End_A(A ⧸ I)ᵐᵒᵖ`.
This is the ring-level form, for one ring `A` and any left ideal `I`. The source states it for
sheaves of associative algebras on `S_ét` with `I = D_S·Θ_{S/Y}`. That sheaf form is not built
here; the printed case is the regime `A = Γ(U, D_S)`, `I = Γ(U, D_S Θ_{S/Y})` on an affine
chart `U`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-s-acting-d-s-i-endomorphism-identification. -/
noncomputable def quotientRightActionEquiv :
    I.IdealizerQuotient ≃+* (Module.End A (A ⧸ I))ᵐᵒᵖ := by
  have hker (d : I.idealizer) : I.quotientRightAction d = 0 ↔ (d : A) ∈ I := by
    refine ⟨fun h ↦ ?_, fun h ↦ MulOpposite.unop_injective ?_⟩
    · have h1 := congrArg (fun φ ↦ φ.unop (Quotient.mk (1 : A))) h
      change Quotient.mk ((1 : A) • (d : A)) = (0 : A ⧸ I) at h1
      rwa [one_smul, Quotient.mk_eq_zero] at h1
    · ext
      change Quotient.mk ((1 : A) • (d : A)) = 0
      rw [one_smul, Quotient.mk_eq_zero]
      exact h
  have hc : I.idealizerIdeal.ringCon = RingCon.ker I.quotientRightAction := by
    refine RingCon.ext fun x y ↦ ?_
    rw [TwoSidedIdeal.rel_iff, RingCon.ker_apply, ← sub_eq_zero, ← map_sub, hker]
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hsurj : Function.Surjective I.quotientRightAction := by
    intro φ
    obtain ⟨d, hd⟩ := Quotient.mk_surjective I (φ.unop (Quotient.mk 1))
    have key (x : A) : Quotient.mk (x * d) = φ.unop (Quotient.mk x) := by
      rw [show (Quotient.mk x : A ⧸ I) = x • Quotient.mk 1 by
        rw [← Quotient.mk_smul, smul_eq_mul, mul_one], map_smul, ← hd, ← Quotient.mk_smul,
        smul_eq_mul]
    have hmem : d ∈ I.idealizer := fun x hx ↦ by
      rw [← Quotient.mk_eq_zero I, key, (Quotient.mk_eq_zero I).2 hx, map_zero]
    refine ⟨⟨d, hmem⟩, MulOpposite.unop_injective ?_⟩
    ext
    change Quotient.mk ((1 : A) • d) = φ.unop (Quotient.mk 1)
    rw [one_smul, hd]
  exact RingEquiv.ofBijective (I.idealizerIdeal.ringCon.lift I.quotientRightAction hc.le)
    (RingCon.lift_bijective_iff.2 ⟨hc, hsurj⟩)
end Submodule

namespace TopCat.Sheaf
/-- `K ∈ D(X_an; k)` is constructible relative to `alg`: cohomologically bounded, and for a finite
partition of `X` into strata taken from `alg` each `H^i(K)|_S` is locally constant with
finite-dimensional stalks. `X` is `X(ℂ)` with the analytic topology. The admissible strata
`alg` are data supplied by the caller; this is constructibility (`K ∈ Shv_et(X)`) only when
`alg` is the set of Zariski-locally-closed subsets of `X(ℂ)`, and nothing in the type enforces
that. For a larger `alg`, e.g. `Set.univ`, the property is weaker: a sum of skyscraper sheaves
at infinitely many isolated points, such as the points `1/n` in `ℂ`, then satisfies it.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
def IsAnalyticConstructible {k : Type u} [Field k] {X : TopCat.{u}} (alg : Set (Set X))
    [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))] :
    ObjectProperty (DerivedCategory (X.Sheaf (ModuleCat.{u} k))) := fun K ↦
  (∃ a b : ℤ, ∀ i : ℤ, (i < a ∨ b < i) →
    IsZero ((DerivedCategory.homologyFunctor _ i).obj K)) ∧
  ∃ S : Set (Set X), S.Finite ∧ S ⊆ alg ∧ S.PairwiseDisjoint id ∧ ⋃₀ S = Set.univ ∧
    ∀ (i : ℤ), ∀ s ∈ S,
      let F := (pullback (ModuleCat.{u} k) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
        TopCat.of s ⟶ X)).obj ((DerivedCategory.homologyFunctor _ i).obj K)
      F.IsLocallyConstant ∧ ∀ x : TopCat.of s, Module.Finite k (F.presheaf.stalk x)
end TopCat.Sheaf
