import Canon.RepresentationTheory.GeometricLanglands.WeakAction.Derived
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Localization.Construction
import Canon.RepresentationTheory.GeometricLanglands.Satake.SphericalPerverse
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Sites.Canonical

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj Opposite

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- `s^*g^* ≅ 𝟭` on `D(X)` for a section `s` of `g` (`s ≫ g = 𝟙`), by `pullComp`, `pullId`.
See more: mirkovic-vilonen-geometric-satake, §2, p.6, prose.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered (end of section).
See more: zhu-intro-affine-grassmannians, §A.1.1, unnumbered (p. 85).
Catalogue: rt-def-equivariant-perverse-sheaf. -/
def pullSection {X Y : C} (s : X ⟶ Y) (g : Y ⟶ X) (h : s ≫ g = 𝟙 X) :
    F.pull g ⋙ F.pull s ≅ 𝟭 (F.D X) :=
  (F.pullComp s g).symm ≪≫ eqToIso (by rw [h]) ≪≫ F.pullId X

/-- `M ∈ D(X)` is `K`-equivariant for `a : K × X → X`: there is `φ : a^*M ≅ p^*M` (`p` the
projection) whose restriction to `{1} × X`, along `x ↦ (1, x)`, is the identity of `M`.
See more: mirkovic-vilonen-geometric-satake, §2, p.6, prose.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered (end of section).
See more: zhu-intro-affine-grassmannians, §A.1.1, unnumbered (p. 85).
Catalogue: rt-def-equivariant-perverse-sheaf. -/
def IsUnitalEquivariant (K X : C) [MonObj K] [ModObj K X] : ObjectProperty (F.D X) := fun M =>
  ∃ φ : (F.pull γ[K, X]).obj M ≅ (F.pull (snd K X)).obj M,
    (F.pull ((λ_ X).inv ≫ η[K] ▷ X)).mapIso φ ≪≫ (F.pullSection _ _
        (by simp only [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd])).app M =
      (F.pullSection ((λ_ X).inv ≫ η[K] ▷ X) γ[K, X]
        (by simp only [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id])).app M

/-- `P_K(X, k)`: the full subcategory of `P_S(X, k)` (the heart `perv`) on the `K`-equivariant
objects.
See more: mirkovic-vilonen-geometric-satake, §2, p.6, prose.
See more: ginzburg-perverse-loop-group, §6.2, unnumbered (end of section).
See more: zhu-intro-affine-grassmannians, §A.1.1, unnumbered (p. 85).
Catalogue: rt-def-equivariant-perverse-sheaf. -/
abbrev EquivariantPerverse (K : C) {X : C} [MonObj K] [ModObj K X] (perv : ObjectProperty (F.D X)) :
    Type _ :=
  (perv ⊓ F.IsUnitalEquivariant K X).FullSubcategory

end CategoryTheory.ShriekSheafFormalism

namespace ComplementaryLemmas.EquivariantDerived

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- `q : E → B` is a principal `T`-bundle, locally trivial for the topology `J` on `C`.
The space `B` has a covering by maps `u : U → B` over each of which there is a section
`s : U → E` such that `(t, x) ↦ t·s(x)` identifies `T × U` with the part of `E` over `U`.
See more: ginzburg-perverse-loop-group, §8.1, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5. -/
def IsPrincipal (J : GrothendieckTopology C) (T : C) {E B : C} [GrpObj T] [ModObj T E]
    (q : E ⟶ B) : Prop :=
  ∃ S ∈ J B, ∀ ⦃U : C⦄ (u : U ⟶ B), S u →
    ∃ s : U ⟶ E, IsPullback (T ◁ s ≫ γ[T, E]) (snd T U) q u

end ComplementaryLemmas.EquivariantDerived

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- `q : E × Y → Z` is balanced for the diagonal `T`-action: `q(t·e, t·y) = q(e, y)`.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5. -/
def ModObj.IsBalanced (T : C) {E Y Z : C} [GrpObj T] [ModObj T E] [ModObj T Y] (q : E ⊗ Y ⟶ Z) :
    Prop :=
  lift (lift (fst _ _) (snd _ _ ≫ fst E Y) ≫ γ[T, E])
      (lift (fst _ _) (snd _ _ ≫ snd E Y) ≫ γ[T, Y]) ≫ q = snd T (E ⊗ Y) ≫ q

/-- Approximations of the Borel construction `ET ×_T Y` (BL), for a group object `T` of a category
`C` of spaces with a subcanonical topology `J` (for topological spaces, open coverings): principal
`T`-bundles `ET_n → BT_n`, locally trivial for `J`, `T`-equivariant maps `ET_n → ET_{n+1}`, the
quotients `π_n : ET_n × Y → YT_n = ET_n ×_T Y` (a coequalizer of the diagonal action and the
projection `T × ET_n × Y ⇉ ET_n × Y`), and `i_n : YT_n → YT_{n+1}` compatible with the `π_n`, with
a base point `pt → ET_0` (so every `ET_n` is nonempty, through the `ET_n → ET_{n+1}`). That `T`
acts freely on `ET_n` is a consequence, but a free action need not come from a bundle: the quotient
of the line by a dense group of translations has no open sets besides the empty set and the whole
space. The cohomological part of the `n`-acyclicity of `ET_n` is relative to a sheaf formalism,
`BorelApproximation.IsAcyclic`. Without the base point `ET_n = ∅` is admitted, and over it every
`M ∈ D(Y)` would be `T`-equivariant.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5. -/
structure BorelApproximation (J : GrothendieckTopology C) [J.Subcanonical] (T Y : C) [GrpObj T]
    [ModObj T Y] where
  /-- `ET_n`. -/ E : ℕ → C
  /-- The action `T × ET_n → ET_n` of `T` on `ET_n`. -/
  [mod : ∀ n, ModObj T (E n)]
  /-- `BT_n`. -/ BT : ℕ → C
  /-- The projection `ET_n → BT_n`. -/ proj (n : ℕ) : E n ⟶ BT n
  isPrincipal (n : ℕ) : ComplementaryLemmas.EquivariantDerived.IsPrincipal J T (proj n)
  /-- A base point of `ET_0`: nonemptiness of every `ET_n`. -/
  base : 𝟙_ C ⟶ E 0
  /-- `YT_n`. -/ YT : ℕ → C
  /-- `π_n`. -/ quot (n : ℕ) : E n ⊗ Y ⟶ YT n
  isBalanced (n : ℕ) : ModObj.IsBalanced T (quot n)
  isQuotient (n : ℕ) : IsColimit (Cofork.ofπ (quot n) (isBalanced n))
  /-- `ET_n → ET_{n+1}`. -/ eIncl (n : ℕ) : E n ⟶ E (n + 1)
  eIncl_equivariant (n : ℕ) : γ[T, E n] ≫ eIncl n = T ◁ eIncl n ≫ γ[T, E (n + 1)]
  /-- `i_n`. -/ incl (n : ℕ) : YT n ⟶ YT (n + 1)
  comm (n : ℕ) : quot n ≫ incl n = eIncl n ▷ Y ≫ quot (n + 1)

attribute [instance] BorelApproximation.mod

/-- The approximation is `n`-acyclic relative to the sheaf formalism `F` (BL; Ginzburg §8.1, the
approximations `ET_n → BT_n` of the universal bundle): for every `n`, `H^0(ET_n) = H^0(pt)`
(pullback along `ET_n → pt`, read through the unit constraint `𝟙 ≅ f^*𝟙` of the monoidal functor
`f^*`, is bijective on `End(𝟙)`) and `H^i(ET_n) = 0` for `0 < i ≤ n` (`Hom(𝟙, 𝟙[i])` in `D(ET_n)`
is a subsingleton).
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5, rt-def-equivariant-derived-category-7. -/
def BorelApproximation.IsAcyclic (F : ShriekSheafFormalism.{w} C) {J : GrothendieckTopology C}
    [J.Subcanonical] {T Y : C} [GrpObj T] [ModObj T Y] (A : BorelApproximation J T Y) : Prop :=
  ∀ n : ℕ,
    Function.Bijective (fun f : 𝟙_ (F.D (𝟙_ C)) ⟶ 𝟙_ (F.D (𝟙_ C)) =>
      (Functor.Monoidal.εIso (F.pull (toUnit (A.E n)))).hom ≫ (F.pull (toUnit (A.E n))).map f ≫
        (Functor.Monoidal.εIso (F.pull (toUnit (A.E n)))).inv) ∧
    ∀ i : ℤ, 0 < i → i ≤ n → Subsingleton (𝟙_ (F.D (A.E n)) ⟶ (𝟙_ (F.D (A.E n)))⟦i⟧)

end CategoryTheory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

variable {J : GrothendieckTopology C} [J.Subcanonical] {T Y : C} [GrpObj T] [ModObj T Y]

/-- A `T`-equivariant complex on `Y` (BL), over an approximation `A` that is `n`-acyclic relative
to `F` (`hA`): `M ∈ D(Y)`, `MT_n ∈ D(YT_n)`, `φ_n : MT_n ≅ i_n^*MT_{n+1}`,
`ψ_n : ρ_n^*M ≅ π_n^*MT_n` with `ψ_{n+1}` restricted to `ET_n × Y` equal to `π_n^*φ_n ∘ ψ_n`.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5, rt-def-equivariant-derived-category-7. -/
structure EquivariantComplex (A : BorelApproximation J T Y) (hA : A.IsAcyclic F) where
  /-- `M`. -/ obj : F.D Y
  /-- `MT_n`. -/ objT (n : ℕ) : F.D (A.YT n)
  /-- `φ_n`. -/ transIso (n : ℕ) : objT n ≅ (F.pull (A.incl n)).obj (objT (n + 1))
  /-- `ψ_n`. -/ quotIso (n : ℕ) :
    (F.pull (snd (A.E n) Y)).obj obj ≅ (F.pull (A.quot n)).obj (objT n)
  compat (n : ℕ) : (F.pullComp (A.eIncl n ▷ Y) (snd _ Y)).symm.app obj ≪≫
      eqToIso (by rw [whiskerRight_snd]) ≪≫ quotIso n ≪≫ (F.pull (A.quot n)).mapIso (transIso n) =
    (F.pull (A.eIncl n ▷ Y)).mapIso (quotIso (n + 1)) ≪≫
      (F.pullComp (A.eIncl n ▷ Y) (A.quot (n + 1))).symm.app _ ≪≫ eqToIso (by rw [← A.comm]) ≪≫
        (F.pullComp (A.quot n) (A.incl n)).app _

variable {F} {A : BorelApproximation J T Y} {hA : A.IsAcyclic F}

/-- Morphisms of `D_T(Y)`: `f : M → M'`, `f_n : MT_n → MT'_n` commuting with the `φ_n`, `ψ_n`.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5, rt-def-equivariant-derived-category-7. -/
@[ext]
structure EquivariantComplex.Hom (K L : F.EquivariantComplex A hA) where
  /-- `f`. -/ hom : K.obj ⟶ L.obj
  /-- `f_n`. -/ homT (n : ℕ) : K.objT n ⟶ L.objT n
  comm_trans (n : ℕ) : homT n ≫ (L.transIso n).hom =
    (K.transIso n).hom ≫ (F.pull (A.incl n)).map (homT (n + 1))
  comm_quot (n : ℕ) : (F.pull (snd _ Y)).map hom ≫ (L.quotIso n).hom =
    (K.quotIso n).hom ≫ (F.pull (A.quot n)).map (homT n)

/-- The equivariant derived category `D_T(Y)` of Bernstein–Lunts.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5, rt-def-equivariant-derived-category-7. -/
instance EquivariantComplex.instCategory : Category (F.EquivariantComplex A hA) where
  Hom := EquivariantComplex.Hom
  id K := ⟨𝟙 _, fun _ ↦ 𝟙 _,
    fun _ ↦ by simp only [Category.id_comp, Functor.map_id, Category.comp_id],
    fun _ ↦ by simp only [Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun n ↦ f.homT n ≫ g.homT n,
    fun n ↦ by simp only [Functor.map_comp, Category.assoc, g.comm_trans, reassoc_of% f.comm_trans],
    fun n ↦ by simp only [Functor.map_comp, Category.assoc, g.comm_quot, reassoc_of% f.comm_quot]⟩
  id_comp f := EquivariantComplex.Hom.ext (Category.id_comp _) (funext fun _ ↦ Category.id_comp _)
  comp_id f := EquivariantComplex.Hom.ext (Category.comp_id _) (funext fun _ ↦ Category.comp_id _)
  assoc f g h :=
    EquivariantComplex.Hom.ext (Category.assoc _ _ _) (funext fun _ ↦ Category.assoc _ _ _)

variable (F A hA) in
/-- The forgetful functor `D_T(Y) → D(Y)`, `(M, MT_n, φ_n, ψ_n) ↦ M`.
See more: ginzburg-perverse-loop-group, §8.2, unnumbered.
Catalogue: rt-def-equivariant-derived-category-5, rt-def-equivariant-derived-category-7. -/
def EquivariantComplex.forget : F.EquivariantComplex A hA ⥤ F.D Y where
  obj K := K.obj
  map f := f.hom

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGroupScheme.WeakAction

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}}

/-- `C' = C'_pt ⊆ C` is invariant under the action: the family `C'_S ⊆ QCoh_S ⊗ C` is stable under
base change and `act*_S` sends `C'_S` into `C'_{S×H}` up to isomorphism, so that the action of `H`
restricts to `C'`, compatibly with `C' ⊆ C`. `IsInvariant a P` is invariance of the family `P`,
which must realise `P S = QCoh_S ⊗ C'` (data in this model). Invariance of `C'` alone cannot be
defined in this 1-categorical model: asking only for some family `P` with `P pt = C'` reduces to
stability of `C'` under the `k`-points of `H`.
See more: arinkin-gaitsgory-singular-support, §A.1.2, unnumbered.
Catalogue: rt-def-invariant-full-subcategory-group-action. -/
def IsInvariant (a : WeakAction k A F) (P : ∀ R : CommAlgCat.{u} k, ObjectProperty (F.obj R)) :
    Prop :=
  (∀ {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R), P R X →
      (P R').isoClosure ((F.map f).toFunctor.obj X)) ∧
    ∀ (R : CommAlgCat.{u} k) (X : F.obj R), P R X → (P (prodH k A R)).isoClosure ((a.act R).obj X)

variable (k A) in
/-- `(f × id) ∘ p_S = p_{S'} ∘ f` for `f : S' → S` (`r ↦ f r ⊗ 1`).
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem comp_projH {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    f ≫ projH k A R' = projH k A R ≫ prodMapH k A f := by
  ext r
  simp only [CommAlgCat.coe_tensorObj, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
    AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    CommAlgCat.whiskerRight_hom, Algebra.TensorProduct.map_comp_includeLeft]

variable (k A) in
/-- `p_S ∘ 1 = id` (`r ↦ ε(1) r = r`).
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem projH_comp_unitSection (R : CommAlgCat.{u} k) :
    projH k A R ≫ unitSection k A R = 𝟙 R := by
  ext r
  change Coalgebra.counit (R := k) (1 : A) • r = r
  rw [Bialgebra.counit_one, one_smul]

variable (k A) in
/-- `p_S ∘ p_{S×H} = (id × mult) ∘ p_S` (`r ↦ r ⊗ 1 ⊗ 1 = r ⊗ Δ(1)`).
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
theorem projH_comp_projH (R : CommAlgCat.{u} k) :
    projH k A R ≫ projH k A (prodH k A R) = projH k A R ≫ multH k A R := by
  ext r
  change (r ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) =
    (Algebra.TensorProduct.assoc k k k R A A).symm (r ⊗ₜ Coalgebra.comul (R := k) (1 : A))
  simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.assoc_symm_tmul]

variable (A) in
/-- The trivial weak action of `H` on a family `S ↦ QCoh_S ⊗ C`: `act*_S = p*_S`, with the
constraints the canonical identifications `p*_{S'} ∘ f^* = (f × id)^* ∘ p*_S`, `1^* ∘ p*_S = id`
and `p*_{S×H} ∘ p*_S = (id × mult)^* ∘ p*_S`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
def trivialActionOn (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) : WeakAction k A F where
  act R := tautological k A F R
  baseChange f := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← F.map_comp, ← F.map_comp,
      comp_projH])
  unitIso R := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← F.map_comp, projH_comp_unitSection, F.map_id]; rfl)
  assocIso R := eqToIso (by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, ← F.map_comp, ← F.map_comp,
      projH_comp_projH])
  baseChange_id _ _ := by simp only [Functor.comp_obj, eqToIso.hom, eqToHom_app]
  baseChange_comp _ _ _ := by
    simp only [Functor.comp_obj, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
  unit_natural _ _ := by
    simp only [Functor.comp_obj, Functor.id_obj, eqToIso.hom, eqToHom_app, eqToHom_map,
      eqToHom_trans]
  assoc_natural _ _ := by
    simp only [Functor.comp_obj, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]
  unit_right _ _ := by
    simp only [Functor.comp_obj, Functor.id_obj, eqToIso.hom, eqToHom_app, eqToHom_map,
      eqToHom_trans]
  unit_left _ _ := by
    simp only [Functor.comp_obj, Functor.id_obj, eqToIso.hom, eqToIso.inv, eqToHom_app,
      eqToHom_map, eqToHom_trans]
  pentagon _ _ := by
    simp only [Functor.comp_obj, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

/-- A trivialisation of the weak action, `act*_S ≅ p*_S` (the action of `H` is trivial),
carrying the base change isomorphisms, the unit constraint and the associativity constraint to the
canonical identifications `p*_{S'} ∘ f^* = (f × id)^* ∘ p*_S`, `1^* ∘ p*_S = id` and
`p*_{S×H} ∘ p*_S = (id × mult)^* ∘ p*_S`.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
structure TrivialActionDatum (a : WeakAction k A F) where
  /-- `act*_S ≅ p*_S`. -/
  iso (R : CommAlgCat.{u} k) : a.act R ≅ tautological k A F R
  baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj R) :
    (a.baseChange f).hom.app X ≫ (F.map (prodMapH k A f)).toFunctor.map ((iso R).hom.app X) =
      (iso R').hom.app ((F.map f).toFunctor.obj X) ≫ eqToHom (by
        rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
          show f ≫ projH k A R' = projH k A R ≫ prodMapH k A f by
            ext
            simp only [CommAlgCat.coe_tensorObj, CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
              AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
              CommAlgCat.whiskerRight_hom, Algebra.TensorProduct.map_comp_includeLeft]])
  unit (R : CommAlgCat.{u} k) (X : F.obj R) :
    (a.unitIso R).hom.app X =
      (F.map (unitSection k A R)).toFunctor.map ((iso R).hom.app X) ≫ eqToHom (by
        rw [Functor.id_obj, ← Cat.Hom.comp_obj, ← F.map_comp,
          show projH k A R ≫ unitSection k A R = 𝟙 R by
            ext r
            change Coalgebra.counit (R := k) (1 : A) • r = r
            rw [Bialgebra.counit_one, one_smul], F.map_id]
        rfl)
  assoc (R : CommAlgCat.{u} k) (X : F.obj R) :
    (a.assocIso R).hom.app X ≫ (F.map (multH k A R)).toFunctor.map ((iso R).hom.app X) =
      (a.act (prodH k A R)).map ((iso R).hom.app X) ≫
        (iso (prodH k A R)).hom.app ((tautological k A F R).obj X) ≫ eqToHom (by
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp,
            show projH k A R ≫ projH k A (prodH k A R) = projH k A R ≫ multH k A R by
              ext r
              change (r ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) =
                (Algebra.TensorProduct.assoc k k k R A A).symm
                  (r ⊗ₜ Coalgebra.comul (R := k) (1 : A))
              simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def,
                Algebra.TensorProduct.assoc_symm_tmul]])

variable (A) in
/-- The identity trivialisation of the trivial weak action `trivialActionOn A F`: `act*_S = p*_S`
by the identity.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
def TrivialActionDatum.refl (F : CommAlgCat.{u} k ⥤ Cat.{v, w}) :
    TrivialActionDatum (trivialActionOn A F) where
  iso _ := Iso.refl _
  baseChange _ _ := by
    simp only [trivialActionOn, Functor.comp_obj, eqToIso.hom, eqToHom_app, Iso.refl_hom,
      NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  unit _ _ := by
    simp only [trivialActionOn, Functor.comp_obj, Functor.id_obj, eqToIso.hom, eqToHom_app,
      Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  assoc _ _ := by
    simp only [trivialActionOn, Functor.comp_obj, eqToIso.hom, eqToHom_app, Iso.refl_hom,
      NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- The trivial equivariant structure `X ↦ (X, act*X ≅ p*X)` of a trivialised weak
action, `C → C^{w,H}`; its cocycle condition is the compatibility with the associativity
constraint and base change.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
def TrivialActionDatum.functor {a : WeakAction k A F} (t : TrivialActionDatum a) :
    F.obj (pt k) ⥤ a.WeaklyEquivariant where
  obj X :=
    { obj := X
      iso := (t.iso (pt k)).app X
      cocycle := by
        rw [Iso.app_hom, ← Category.assoc, t.assoc, t.baseChange, Category.assoc, Category.assoc,
          eqToHom_trans] }
  map f := ⟨f, (t.iso (pt k)).hom.naturality f⟩

variable {a : WeakAction k A F} [Abelian (F.obj (pt k))] [Abelian a.WeaklyEquivariant]
  [a.forget.Additive]

/-- The trivial equivariant structure `X ↦ (X, act*X ≅ p*X)` of a trivialised weak action
is additive.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
instance TrivialActionDatum.functor_additive (t : TrivialActionDatum a) : t.functor.Additive where
  map_add {X Y f g} := WeaklyEquivariant.Hom.ext (by
    change f + g = a.forget.map (t.functor.map f + t.functor.map g)
    rw [a.forget.map_add]
    rfl)

/-- The trivialisation `t` is the identity: for every `S`, `act*_S = p*_S` and `t` is the identity
along that equality. With the fields of `TrivialActionDatum` this forces the constraints of `a` to
be the canonical identifications, so `a` is `trivialActionOn A F` and `t` is
`TrivialActionDatum.refl A F`; a trivialisation twisted by a character of `H` is excluded.
See more: frenkel-gaitsgory-local-geometric-langlands, §20.9, unnumbered.
Catalogue: rt-def-invariants-functor-x-h-h-1-derived-functor. -/
def TrivialActionDatum.IsIdentity (t : TrivialActionDatum a) : Prop :=
  ∀ R : CommAlgCat.{u} k, ∃ h : a.act R = tautological k A F R, t.iso R = eqToIso h

end AlgebraicGeometry.AffineGroupScheme.WeakAction
