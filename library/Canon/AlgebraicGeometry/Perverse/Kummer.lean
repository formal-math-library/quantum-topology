import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.AlgebraicGeometry.Perverse.Lisse
import Canon.NumberTheory.LocalField.TameInertia
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.LocallyConstant.Algebra

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A scheme `P` over `X` on which the group `A` acts by `X`-morphisms (left action). For
the Lang torsor `P = J`, `π = L` and `A = J(F_q)`; for the Kummer covering `A = μ_n^I`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
structure GroupActionOver (A : Type*) [Group A] (X : Scheme.{u}) where
  /-- The total space `P`. -/
  P : Scheme.{u}
  /-- The structure map `π : P ⟶ X`. -/
  π : P ⟶ X
  /-- The action of `a ∈ A`. -/
  act : A → (P ⟶ P)
  act_π (a : A) : act a ≫ π = π
  act_one : act 1 = 𝟙 P
  act_mul (a b : A) : act (a * b) = act b ≫ act a

namespace GroupActionOver

variable {A : Type*} [Group A] {X : Scheme.{u}} (T : GroupActionOver A X)

/-- `T` as an object of Mathlib's `Action (Over X) A`: `P ⟶ X` with `a ↦ act a` in `End (P/X)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def toAction : Action (Over X) A where
  V := Over.mk T.π
  ρ :=
    { toFun a := Over.homMk (T.act a) (T.act_π a)
      map_one' := by
        apply Over.OverMorphism.ext
        simp only [Over.homMk_left, T.act_one, End.one_def, Over.id_left, Over.mk_left]
      map_mul' a b := by
        apply Over.OverMorphism.ext
        simp only [Over.homMk_left, T.act_mul, End.mul_def, Over.comp_left] }

/-- An object of Mathlib's `Action (Over X) A` as a `GroupActionOver A X`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def ofAction (M : Action (Over X) A) : GroupActionOver A X where
  P := M.V.left
  π := M.V.hom
  act a := (M.ρ a).left
  act_π a := Over.w (M.ρ a)
  act_one := by rw [M.ρ.map_one]; rfl
  act_mul a b := by rw [M.ρ.map_mul, End.mul_def]; rfl

variable (A X) in
/-- `GroupActionOver A X` is Mathlib's `Action (Over X) A`, field for field (`End` composes as
`f * g = g ≫ f`, which is `act_mul`); both round trips are the identity by definition.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def equivAction : GroupActionOver A X ≃ Action (Over X) A where
  toFun := toAction
  invFun := ofAction
  left_inv _ := rfl
  right_inv _ := rfl

/-- `a ∈ A` acting on `P ×_X U` through the factor `P`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def actBaseChange (U : X.Etale) (a : A) : pullback T.π U.hom ⟶ pullback T.π U.hom :=
  pullback.map _ _ _ _ (T.act a) (𝟙 _) (𝟙 X) (by rw [T.act_π, Category.comp_id])
    (by simp only [Category.id_comp, Category.comp_id])

/-- The base change `P ×_X V ⟶ P ×_X U` of a morphism `g : V ⟶ U` of `X_et`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def baseChangeMap {U V : X.Etale} (g : V ⟶ U) : pullback T.π V.hom ⟶ pullback T.π U.hom :=
  pullback.map _ _ _ _ (𝟙 _) g.left (𝟙 X)
    (by simp only [Category.id_comp, Category.comp_id])
    (by rw [Category.comp_id]; exact (MorphismProperty.Over.w g).symm)

/-- The restriction of `T` along a group homomorphism `φ : B →* A`: `b` acts as `φ b` (Mathlib's
`Action.res`). The Kummer covering of order `n` is a `μ_n(Γ(X, 𝒪_X))`-torsor; for `X` over `k`
Laumon lets `μ_n(k)` act on it through `k → Γ(X, 𝒪_X)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
abbrev res {B : Type*} [Group B] (φ : B →* A) : GroupActionOver B X where
  P := T.P
  π := T.π
  act b := T.act (φ b)
  act_π b := T.act_π (φ b)
  act_one := by rw [map_one, T.act_one]
  act_mul a b := by rw [map_mul, T.act_mul]

variable {R : Type u} [CommRing R]

/-- The sections over `U` of the pushout along `ψ`: the locally constant `f : P ×_X U → R` (the
sections of the constant sheaf `R`) with `f(a·y) = ψ(a)⁻¹ f(y)` (a section `[y, f(y)]` of
`P ×^A R`, `(a·y, r) ~ (y, ψ(a) r)`).
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def isotypicSections (ψ : A →* Rˣ) (U : X.Etale) :
    Submodule R (LocallyConstant (pullback T.π U.hom : Scheme.{u}) R) where
  carrier := {f | ∀ a y, f (T.actBaseChange U a y) = (↑((ψ a)⁻¹) : R) * f y}
  add_mem' hf hg a y := by
    simp only [LocallyConstant.coe_add, Pi.add_apply, hf a y, hg a y, mul_add]
  zero_mem' a y := by simp only [LocallyConstant.coe_zero, Pi.zero_apply, mul_zero]
  smul_mem' c _ hf a y := by
    simp only [LocallyConstant.coe_smul, Pi.smul_apply, smul_eq_mul, hf a y, mul_left_comm]

/-- The presheaf `U ↦ isotypicSections ψ U` on `X_et`, restriction by base change; for an
`A`-torsor `P`, its sheafification is the pushout `P ×^A R` of `P` along `ψ`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def isotypicPresheaf (ψ : A →* Rˣ) : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R where
  obj U := ModuleCat.of R (T.isotypicSections ψ U.unop)
  map {U V} g := ModuleCat.ofHom
    { toFun f := ⟨f.1.comap ⟨T.baseChangeMap g.unop, (T.baseChangeMap g.unop).continuous⟩,
        fun a y => by
          have h : T.actBaseChange V.unop a ≫ T.baseChangeMap g.unop =
              T.baseChangeMap g.unop ≫ T.actBaseChange U.unop a := by
            apply pullback.hom_ext <;>
              simp only [actBaseChange, baseChangeMap, pullback.map, Category.assoc,
                pullback.lift_fst, pullback.lift_snd, Category.comp_id, pullback.lift_fst_assoc,
                pullback.lift_snd_assoc]
          simp only [LocallyConstant.coe_comap, ContinuousMap.coe_mk, Function.comp_apply]
          rw [← Hom.comp_apply, h, Hom.comp_apply]
          exact f.2 a _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id U := by
    have e : (𝟙 U.unop : U.unop ⟶ U.unop).left = 𝟙 _ := rfl
    have h : T.baseChangeMap (𝟙 U.unop) = 𝟙 _ := by
      apply pullback.hom_ext
      · simp only [baseChangeMap, pullback.map, pullback.lift_fst, Category.comp_id,
          Category.id_comp]
      · simp only [baseChangeMap, pullback.map, e, pullback.lift_snd]
        exact Category.comp_id _
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (LocallyConstant.ext fun y => ?_))
    change f.1 (T.baseChangeMap (𝟙 U.unop) y) = f.1 y
    rw [h]
    rfl
  map_comp {U V W} g g' := by
    have e : (g'.unop ≫ g.unop).left = g'.unop.left ≫ g.unop.left := rfl
    have h : T.baseChangeMap (g'.unop ≫ g.unop) =
        T.baseChangeMap g'.unop ≫ T.baseChangeMap g.unop := by
      apply pullback.hom_ext <;>
        simp only [baseChangeMap, pullback.map, e, pullback.lift_fst, pullback.lift_snd,
          Category.comp_id, Category.assoc, pullback.lift_snd_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (LocallyConstant.ext fun y => ?_))
    change f.1 (T.baseChangeMap (g'.unop ≫ g.unop) y) = f.1 (T.baseChangeMap g.unop
      (T.baseChangeMap g'.unop y))
    rw [h, Hom.comp_apply]

/-- The presheaf of sections of `L_χ`: the isotypic presheaf of `ψ = χ⁻¹` (Laumon pushes the
Lang extension `1 → J(F_q) → J →^L J → 1` out along `χ⁻¹`), so sections satisfy
`f(a·y) = χ(a) f(y)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def langPresheaf {A : Type*} [CommGroup A] {J : Scheme.{u}} (T : GroupActionOver A J)
    (χ : A →* Rˣ) : J.Etaleᵒᵖ ⥤ ModuleCat.{u} R :=
  T.isotypicPresheaf χ⁻¹

/-- The rank-one local system `L_χ` on `J` attached to `χ : J(F_q) → R^×`: the pushout of the
Lang torsor `T` (`L : J → J`, `J(F_q)` acting by translation) along `χ⁻¹`, an étale sheaf on `J`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), second paragraph.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
def langLocalSystem {A : Type*} [CommGroup A] {J : Scheme.{u}} (T : GroupActionOver A J)
    (χ : A →* Rˣ) : Sheaf J.smallEtaleTopology (ModuleCat.{u} R) :=
  (presheafToSheaf _ _).obj (T.langPresheaf χ)

end GroupActionOver

variable (X : Scheme.{u}) (I : Type u)

/-- The `n`-th power map `T_i ↦ T_i^n` of `𝔸^I_X` over `X`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerPowerMap (n : ℕ) : 𝔸(I; X) ⟶ 𝔸(I; X) :=
  AffineSpace.homOfVector (𝔸(I; X) ↘ X) fun i => AffineSpace.coord X i ^ n

/-- The scaling `T_i ↦ ζ_i T_i` of `𝔸^I_X` by functions `ζ_i` on `X`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerScale {I : Type u} (ζ : I → Γ(X, ⊤)) : 𝔸(I; X) ⟶ 𝔸(I; X) :=
  AffineSpace.homOfVector (𝔸(I; X) ↘ X) fun i =>
    (𝔸(I; X) ↘ X).appTop (ζ i) * AffineSpace.coord X i

variable {I} (t : I → Γ(X, ⊤)) (n : ℕ)

/-- Deligne's Kummer covering `X_n = {T_i^n = t_i} ⊂ 𝔸^I_X`, the fibre product of the section
`t : X → 𝔸^I_X` and the `n`-th power map; étale over `X - D` when `n` is invertible on `X`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
abbrev kummerCovering : Scheme.{u} :=
  pullback (AffineSpace.homOfVector (𝟙 X) t) (kummerPowerMap X I n)

/-- The projection `π : X_n ⟶ X`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerCoveringπ : X.kummerCovering t n ⟶ X := pullback.fst _ _

/-- The coordinate `T_i = t_i^{1/n}` on `X_n`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerCoordinate (i : I) : Γ(X.kummerCovering t n, ⊤) :=
  (pullback.snd (AffineSpace.homOfVector (𝟙 X) t) (kummerPowerMap X I n)).appTop
    (AffineSpace.coord X i)

/-- The section `T_i = 0` of `π` over `E = ∩ V(t_i)` (`n ≠ 0`), with `E` the closed subscheme
cut out by the ideal `(t_i)_i` of `Γ(X, 𝒪_X)`: the map `E ⟶ X_n` induced by the closed immersion
`E ⟶ X` and the zero section of `𝔸^I_X`. The restriction to `E` of a sheaf on `X_n` is its
inverse image along this section.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerZeroSection (hn : n ≠ 0) :
    (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subscheme ⟶ X.kummerCovering t n :=
  pullback.lift (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subschemeι
    (AffineSpace.homOfVector (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subschemeι 0)
    (by
      have hE : ∀ i, (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subschemeι.appTop
          (t i) = 0 := fun i => by
        set ι := (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subschemeι
        apply (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subscheme.IsSheaf.section_ext
        intro x _
        obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι x)) isOpen_univ
        refine ⟨ι ⁻¹ᵁ U, le_top, hxU, ?_⟩
        have hmem : X.presheaf.map (homOfLE le_top).op (t i) ∈
            (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).ideal ⟨U, hU⟩ := by
          rw [IdealSheafData.ofIdealTop_ideal]
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
        rw [← IdealSheafData.ker_subschemeι
          (IdealSheafData.ofIdealTop (Ideal.span (Set.range t)))] at hmem
        have h0 := Hom.ideal_ker_le ι ⟨U, hU⟩ hmem
        rw [RingHom.mem_ker] at h0
        have hnat := congrArg (fun φ => φ (t i))
          (congrArg CommRingCat.Hom.hom (Hom.naturality ι (homOfLE (le_top : U ≤ ⊤)).op))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
        rw [hnat] at h0
        rw [map_zero]
        exact h0
      apply AffineSpace.hom_ext
      · simp only [Category.assoc, AffineSpace.homOfVector_over, kummerPowerMap, Category.comp_id]
      · intro i
        simp only [Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
          kummerPowerMap, map_pow, Pi.zero_apply, zero_pow hn]
        exact hE i)

set_option backward.isDefEq.respectTransparency false in
/-- The action of `(μ_n)^I` on `X_n` over `X`, `ζ · T_i = ζ_i T_i`, with `μ_n = μ_n(Γ(X, 𝒪_X))`.
See more: Deligne, La conjecture de Weil II, §1.7.8, unnumbered (Variante).
Catalogue: rt-con-kummer-covering. -/
def kummerAction : GroupActionOver (I → rootsOfUnity n Γ(X, ⊤)) X where
  P := X.kummerCovering t n
  π := X.kummerCoveringπ t n
  act ζ := pullback.map _ _ _ _ (𝟙 X) (X.kummerScale fun i => ((ζ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤)))
    (𝟙 _) (by simp only [Category.id_comp, Category.comp_id]) (by
      apply AffineSpace.hom_ext
      · simp only [kummerPowerMap, Category.comp_id, comp_over, kummerScale]
      · intro i
        have hζ : ((ζ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) ^ n = 1 := (mem_rootsOfUnity' n _).1 (ζ i).2
        simp only [Category.comp_id, Hom.comp_appTop, CommRingCat.comp_apply, kummerScale,
          kummerPowerMap, AffineSpace.homOfVector_appTop_coord, map_pow, mul_pow]
        rw [← map_pow, hζ, map_one, one_mul])
  act_π ζ := by
    simp only [pullback.map, Category.comp_id, kummerCoveringπ, limit.lift_π,
      PullbackCone.mk_π_app]
  act_one := by
    apply pullback.hom_ext
    · simp only [pullback.map, Category.comp_id, Pi.one_apply, OneMemClass.coe_one, Units.val_one,
        limit.lift_π, PullbackCone.mk_π_app, Category.id_comp]
    · apply AffineSpace.hom_ext
      · simp only [pullback.map, Category.comp_id, kummerScale, Pi.one_apply, OneMemClass.coe_one,
          Units.val_one, map_one, one_mul, limit.lift_π, PullbackCone.mk_π_app, Category.assoc,
          comp_over, Category.id_comp]
      · intro i
        simp only [pullback.map, Category.comp_id, kummerScale, Pi.one_apply, OneMemClass.coe_one,
          Units.val_one, map_one, one_mul, limit.lift_π, PullbackCone.mk_π_app, Hom.comp_app,
          TopologicalSpace.Opens.map_top, CommRingCat.hom_comp, RingHom.coe_comp,
          Function.comp_apply, AffineSpace.homOfVector_appTop_coord, Category.id_comp]
  act_mul ζ ξ := by
    have hs : ∀ (v : I → Γ(𝔸(I; X), ⊤)) (z : Γ(X, ⊤)), (AffineSpace.homOfVector (𝔸(I; X) ↘ X)
        v).appTop ((𝔸(I; X) ↘ X).appTop z) = (𝔸(I; X) ↘ X).appTop z := fun v z => by
      rw [← CommRingCat.comp_apply, ← Hom.comp_appTop, AffineSpace.homOfVector_over]
    apply pullback.hom_ext
    · simp only [pullback.map, Category.comp_id, Pi.mul_apply, Subgroup.coe_mul, Units.val_mul,
        limit.lift_π, PullbackCone.mk_π_app, Category.assoc]
    · apply AffineSpace.hom_ext
      · simp only [pullback.map, Category.comp_id, kummerScale, Pi.mul_apply, Subgroup.coe_mul,
          Units.val_mul, map_mul, limit.lift_π, PullbackCone.mk_π_app, Category.assoc, comp_over,
          limit.lift_π_assoc, cospan_right]
      · intro i
        simp only [pullback.map, Category.comp_id, kummerScale, Pi.mul_apply, Subgroup.coe_mul,
          Units.val_mul, map_mul, mul_assoc, limit.lift_π, PullbackCone.mk_π_app, Hom.comp_app,
          TopologicalSpace.Opens.map_top, CommRingCat.hom_comp, RingHom.coe_comp,
          Function.comp_apply, AffineSpace.homOfVector_appTop_coord, Category.assoc,
          limit.lift_π_assoc, cospan_right, Hom.comp_base, TopologicalSpace.Opens.map_comp_obj,
          hs]

variable {R : Type u} [CommRing R]

/-- The presheaf of sections of `K_χ(t)`: the isotypic presheaf for `χ⁻¹` of the Kummer covering
`T^n = t` of `X`, on which `G` acts through `ι : G →* μ_n(Γ(X, 𝒪_X))`; its sections satisfy
`f(ι(g)·y) = χ(g) f(y)`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
def kummerPresheaf {G : Type*} [Group G] (t : Γ(X, ⊤)ˣ) (ι : G →* rootsOfUnity n Γ(X, ⊤))
    (χ : G →* Rˣ) : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R :=
  ((X.kummerAction (fun _ : PUnit.{u + 1} => (t : Γ(X, ⊤))) n).res
    ((Pi.constMonoidHom PUnit.{u + 1} _).comp ι)).isotypicPresheaf χ⁻¹

/-- The Kummer sheaf `K_χ(t)` of one finite level `n`: the pushout along `χ⁻¹` of the Kummer
covering `T^n = t`, on which the group `G` of `χ` acts through `ι : G →* μ_n(Γ(X, 𝒪_X))`
(Laumon §1.1.3: `1 → μ_n → 𝔾_m →^{[n]} 𝔾_m → 1`, `N = q - 1`, `k = F_q`). For `X` over `k`
the intended instance is `G = μ_n(k)` with `ι` induced by `k → Γ(X, 𝒪_X)`: then it is Laumon's
`K_χ` for `X = 𝔾_{m,k}`, `t = T` (`χ` of order dividing `n`), and `K_χ(f) = f^*K_χ` is the
Kummer sheaf of `t = f` with the same `ι` and `χ`, also on disconnected `X`. It is Laumon's
rank-one sheaf when `n` is invertible on `X` and, at every geometric point `x̄`, `G → μ_n(κ(x̄))`
is onto with `χ` trivial on its kernel (for `X` over `k`: `n` prime to `p` and `k` contains a
primitive `n`-th root of unity). Otherwise its rank at `x̄` is `n / |image|` if `χ` kills the
kernel and `0` if not. The `ℓ`-adic `K_χ` is `AdicKummerSheaf`, whose levels are these sheaves.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
def kummerSheaf {G : Type*} [Group G] (t : Γ(X, ⊤)ˣ) (ι : G →* rootsOfUnity n Γ(X, ⊤))
    (χ : G →* Rˣ) : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  (presheafToSheaf _ _).obj (X.kummerPresheaf n t ι χ)

variable (k : Type*) [CommRing k] (S : Set ℕ)

/-- The projection `lim_{N ∈ S} μ_N(k) → μ_N(k)` to the level `N ∈ S`, for a commutative ring
`k` (Laumon: a field `k`, `S = I(k)`). On a scheme `X` with `φ : k →+* Γ(X, 𝒪_X)`, `μ_N(k)` acts
on the Kummer covering of order `N` through `restrictRootsOfUnity φ N`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
def kummerLevelProj (N : S) : rootsOfUnityLimitOn k S →* rootsOfUnity (N : ℕ) k where
  toFun x := ⟨x.1 N, (mem_rootsOfUnity _ _).2 (x.2 N N).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {O : Type u} [CommRing O] (ϖ : O)

/-- A continuous `ϖ`-adic character `χ` of `lim_{N ∈ S} μ_N(k)` (Laumon:
`lim_{N ∈ I(k)} μ_N(k)`, `O = O_{E_χ}`, `ϖ` a uniformiser) with its finite levels: for every
`m` an order `N_m ∈ S` and a character `χ_m` of `μ_{N_m}(k)` with values in `(O/ϖ^{m+1})^×`
such that `χ ≡ χ_m ∘ pr_{N_m} mod ϖ^{m+1}`. Continuity of `χ` for the profinite and `ϖ`-adic
topologies is exactly that such `N_m` exist. The data involve no scheme, so the same levels
serve every `X` over `k`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
structure KummerCharacterLevels (χ : rootsOfUnityLimitOn k S →* Oˣ) where
  /-- The order `N_m ∈ S` of the Kummer covering used at level `m`. -/
  order : ℕ → S
  /-- The character `χ_m` of `μ_{N_m}(k)` with values in `(O/ϖ^{m+1})^×`. -/
  level : ∀ m, rootsOfUnity (order m : ℕ) k →* (O ⧸ Ideal.span {ϖ ^ (m + 1)})ˣ
  /-- `χ` reduces to `χ_m ∘ pr_{N_m}` modulo `ϖ^{m+1}`. -/
  level_comp : ∀ m x, level m (kummerLevelProj k S (order m) x) =
    Units.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)})).toMonoidHom (χ x)

variable {X k S ϖ} {χ : rootsOfUnityLimitOn k S →* Oˣ}

/-- The presheaf of level `m` of the `ϖ`-adic Kummer sheaf: the Kummer presheaf of order `N_m`
for `χ_m`, with `μ_{N_m}(k)` acting through `φ : k →+* Γ(X, 𝒪_X)` and coefficients
`O/ϖ^{m+1}`, as a presheaf of `O`-modules (scalars restricted along `O → O/ϖ^{m+1}`).
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
def kummerLevelPresheaf (φ : k →+* Γ(X, ⊤)) (t : Γ(X, ⊤)ˣ)
    (L : KummerCharacterLevels k S ϖ χ) (m : ℕ) : X.Etaleᵒᵖ ⥤ ModuleCat.{u} O :=
  X.kummerPresheaf (L.order m) t (restrictRootsOfUnity φ (L.order m)) (L.level m) ⋙
    ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk (Ideal.span {ϖ ^ (m + 1)}))

/-- The level `m` of the `ϖ`-adic Kummer sheaf: the finite-level Kummer sheaf of order `N_m` for
`χ_m`, with coefficients `O/ϖ^{m+1}`, as a sheaf of `O`-modules (the sheafification over `O` of
`kummerLevelPresheaf`; restriction of scalars commutes with sheafification).
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
def kummerLevelSheaf (φ : k →+* Γ(X, ⊤)) (t : Γ(X, ⊤)ˣ) (L : KummerCharacterLevels k S ϖ χ)
    (m : ℕ) : Sheaf X.smallEtaleTopology (ModuleCat.{u} O) :=
  (presheafToSheaf _ _).obj (X.kummerLevelPresheaf φ t L m)

/-- Laumon's `K_χ(t)` for a continuous `ϖ`-adic character `χ` of `lim_{N ∈ S} μ_N(k)`, acting on
the Kummer coverings of `X` through `φ : k →+* Γ(X, 𝒪_X)`: a `ϖ`-adic sheaf (`AdicSheaf`,
levels `F_m` over `O/ϖ^{m+1}` with `F_{m+1}/ϖ^{m+1} ≅ F_m`) whose `m`-th level is identified
with the Kummer sheaf of order `N_m` for `χ_m`. For `X = 𝔾_{m,k}`, `t = T`, `S = I(k)` (the `N`
prime to `p` with a primitive `N`-th root of unity in `k`) this is Laumon's `K_χ`, and for
`f : Y ⟶ 𝔾_{m,k}` his `K_χ(f)` is the one for `Y`, `t = f` with the same `χ` and `L`;
`K_χ ⊗ E_χ` is the `ℚ_ℓ`-sheaf.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Remarque (1.1.3.7).
Catalogue: rt-def-kummer-sheaf. -/
structure AdicKummerSheaf (φ : k →+* Γ(X, ⊤)) (t : Γ(X, ⊤)ˣ)
    (L : KummerCharacterLevels k S ϖ χ) extends AdicSheaf X.smallEtaleTopology O ϖ where
  /-- The `m`-th level is the Kummer sheaf of order `N_m` for `χ_m`. -/
  levelIso : ∀ m, level m ≅ X.kummerLevelSheaf φ t L m

end AlgebraicGeometry.Scheme

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The multiplicativity defect `Θ(L) = m^*L ⊗ pr₁^*L^∨ ⊗ pr₂^*L^∨` on `J × J`, for `m` the
group law of `J` and `L^∨` the dual of `L` (a right dual).
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, Exemple (1.1.3), paragraph introducing Θ(L).
Catalogue: rt-con-multiplicativity-defect-sheaf-rank-1-local-system-commutativ. -/
def multiplicativityDefect (J : C) [MonObj J] (L : F.D J) [hL : HasRightDual L] :
    F.D (J ⊗ J) :=
  (F.pull (MonObj.mul : J ⊗ J ⟶ J)).obj L ⊗
    (F.pull (fst J J)).obj (HasRightDual.rightDual L) ⊗
      (F.pull (snd J J)).obj (HasRightDual.rightDual L)

end CategoryTheory.ShriekSheafFormalism
