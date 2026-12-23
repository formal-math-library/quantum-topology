import Canon.CategoryTheory.Triangulated.Recollement
import Canon.CategoryTheory.Triangulated.Filtered
import Canon.CategoryTheory.Triangulated.TStructure.Realization
import Mathlib.Order.WithBotTop

universe w v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace TStructure

variable (t : TStructure C)

/-- `V^{[a,b]}` for `a, b ∈ ℤ̄`: the union of the `V^{≥m} ∩ V^{≤n}` over integers
`a ≤ m`, `n ≤ b`. For `a ≠ +∞` and `b ≠ -∞` it contains the zero objects (also when `a > b`);
for `a = +∞` or `b = -∞` it is empty. `V^{[0,0]}` is the heart and `V^{[-∞,+∞]}` the bounded
objects.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.5.
Catalogue: rt-con-setup-canonical-filtrations-v-f-v-f-can-heart-c. -/
def interval (a b : EInt) : ObjectProperty C := fun X =>
  ∃ m n : ℤ, a ≤ (m : EInt) ∧ (n : EInt) ≤ b ∧ t.ge m X ∧ t.le n X

/-- An object `X` has cohomological dimension `≤ n` if `Hom(X, Y) = 0` for every `Y` in
`C^{<-n} = C^{≤-n-1}`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems
with restricted variation and geometric Langlands theory with nilpotent singular support*,
§E.1.6, unnumbered.
Catalogue: rt-def-cohomological-dimension-object-t-structured-category. -/
def HasCohomologicalDimensionLE (X : C) (n : ℤ) : Prop :=
  ∀ Y : C, t.lt (-n) Y → ∀ f : X ⟶ Y, f = 0

/-- `k` is an upper bound for the cohomological dimension of `X`: `Hom(X, Y⟦k'⟧) = 0` for every
`Y` in the heart and every `k' > k`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction*, §D.2.1.
Catalogue: rt-def-finite-cohomological-dimension-object-stable-category. -/
def IsCohomologicalDimensionUpperBound (X : C) (k : ℤ) : Prop :=
  ∀ Y : C, t.heart Y → ∀ k' : ℤ, k < k' → ∀ f : X ⟶ Y⟦k'⟧, f = 0

/-- `X` has finite cohomological dimension: its cohomological dimension has an upper bound.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction*, §D.2.1.
Catalogue: rt-def-finite-cohomological-dimension-object-stable-category. -/
def HasFiniteCohomologicalDimension (X : C) : Prop :=
  ∃ k : ℤ, t.IsCohomologicalDimensionUpperBound X k

end TStructure

namespace Recollement

variable {DF DU : Type*} [Category* DF] [Category* DU] [Preadditive DF] [Preadditive DU]
  [HasZeroObject DF] [HasZeroObject DU] [HasShift DF ℤ] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated DU]
  (R : Recollement DF C DU) (tU : TStructure DU) (tF : TStructure DF)

/-- The lower half of the glued t-structure: `P^{≤n} = {K | j^*K ∈ P_U^{≤n}, i^*K ∈ P_F^{≤n}}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.4.9.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §6.2.2, unnumbered.
Catalogue: rt-def-gluing-t-structures. -/
def gluedLE (n : ℤ) : ObjectProperty C := fun K =>
  tU.le n (R.jUpperStar.obj K) ∧ tF.le n (R.iUpperStar.obj K)

/-- The upper half of the glued t-structure: `P^{≥n} = {K | j^*K ∈ P_U^{≥n}, i^!K ∈ P_F^{≥n}}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.4.9.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §6.2.2, unnumbered.
Catalogue: rt-def-gluing-t-structures. -/
def gluedGE (n : ℤ) : ObjectProperty C := fun K =>
  tU.ge n (R.jUpperStar.obj K) ∧ tF.ge n (R.iUpperShriek.obj K)

end Recollement

end CategoryTheory.Triangulated

namespace CochainComplex.Filtered

open Opposite

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The short exact sequence `0 → Gr^{p+1} K → F^p K / F^{p+2} K → Gr^p K → 0` of a finitely
filtered complex (`CochainComplex.gr` and the two-step `CochainComplex.subquotient`); the
connecting morphism of its triangle is the differential of `G(K, F)` in BBD 3.1.7.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.7, unnumbered.
Catalogue: rt-con-realization-functor-real. -/
noncomputable def grShortComplex (X : Filtered A) (p : ℤ) :
    ShortComplex (CochainComplex A ℤ) where
  X₁ := (gr (p + 1)).obj X.obj
  X₂ := (subquotient (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2
    (by omega : p ≤ p + 1 + 1)))).obj X.obj
  X₃ := (gr p).obj X.obj
  f := cokernel.map (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p + 1 ≤ p + 1 + 1)))).op)
    (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1 + 1)))).op) (𝟙 _)
    (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op) (by
    rw [Category.id_comp, ← Functor.map_comp]; rfl)
  g := cokernel.map (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1 + 1)))).op)
    (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p ≤ p + 1)))).op)
    (X.obj.map (homOfLE (WithBot.coe_le_coe.2
      (WithTop.coe_le_coe.2 (by omega : p + 1 ≤ p + 1 + 1)))).op) (𝟙 _) (by
    rw [Category.comp_id, ← Functor.map_comp]; rfl)
  zero := by
    apply coequalizer.hom_ext
    change cokernel.π (X.obj.map (homOfLE _).op) ≫ _ = cokernel.π _ ≫ 0
    simp only [cokernel.map, comp_zero]
    erw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
    rw [Category.id_comp]
    apply cokernel.condition

end CochainComplex.Filtered

namespace FilteredDerivedCategory

open CategoryTheory.Triangulated

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  (V : ObjectProperty (DerivedCategory A))

/-- `V_F`: the finitely filtered objects `(K, F)` all of whose graded pieces `Gr_F^p K` lie
in `V`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.5.
Catalogue: rt-con-setup-canonical-filtrations-v-f-v-f-can-heart-c. -/
def grIn : ObjectProperty (FilteredDerivedCategory A) := fun K => ∀ p : ℤ, V ((gr p).obj K)

variable {V} [V.IsTriangulated] (tV : TStructure V.FullSubcategory)

/-- `V^{[a,b]}F` (`a, b ∈ ℤ̄`): the finitely filtered objects all of whose graded pieces
`Gr_F^p K` lie (up to isomorphism) in `V^{[a,b]}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.5.
Catalogue: rt-con-setup-canonical-filtrations-v-f-v-f-can-heart-c. -/
def grInterval (a b : EInt) : ObjectProperty (FilteredDerivedCategory A) := fun K =>
  ∀ p : ℤ, ((tV.interval a b).map V.ι) ((gr p).obj K)

/-- A filtered object is canonical if, for the increasing filtration `T_i = F^{-i}`, every
`(Gr^T_i K)[i]` lies (up to isomorphism) in the heart `C` of `V`; then `T_i K = τ≤i K`.
The canonical objects form the category `VF_can` of BBD 3.1.6.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.5, unnumbered.
Catalogue: rt-def-canonical-filtration. -/
def IsCanonical (K : FilteredDerivedCategory A) : Prop :=
  ∀ i : ℤ, tV.heart.map V.ι (((gr (-i)).obj K)⟦i⟧)

/-- The equivalence `G` of BBD 3.1.8 from bête filtered objects (`(Gr_F^p K)[p]` in the heart
for every `p`) to bounded complexes of objects of the heart, with `G(K, F)^p ≅ (Gr_F^p K)[p]`
naturally, and with the differential of `G(K, F)` from degree `p` to `p + 1` the `p`-th shift
of the connecting morphism of the triangle of `0 → Gr^{p+1} → F^p/F^{p+2} → Gr^p → 0` (3.1.7),
for every bête `(K, F)` given by a filtered complex; `(Gr^{p+1} K)[1][p]` is identified with
`(Gr^{p+1} K)[p+1]` by `shiftFunctorAdd'`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.9.
Catalogue: rt-con-realization-functor-real. -/
structure BeteEquivalence where
  /-- The equivalence `G`. -/
  equivalence : (ObjectProperty.FullSubcategory fun K : FilteredDerivedCategory A =>
      ∀ p : ℤ, tV.heart.map V.ι (((gr p).obj K)⟦p⟧)) ≌
    (ObjectProperty.FullSubcategory fun X : CochainComplex tV.heart.FullSubcategory ℤ =>
      ∃ a b : ℤ, X.IsStrictlyGE a ∧ X.IsStrictlyLE b)
  /-- `G(K, F)^p ≅ (Gr_F^p K)[p]`, naturally in `(K, F)`. -/
  grIso (p : ℤ) : equivalence.functor ⋙ ObjectProperty.ι _ ⋙ HomologicalComplex.eval _ _ p ⋙
      tV.heart.ι ⋙ V.ι ≅ ObjectProperty.ι _ ⋙ gr p ⋙ shiftFunctor (DerivedCategory A) p
  /-- The differential `d^p : G(K, F)^p ⟶ G(K, F)^{p+1}`, transported by `grIso p` and
  `grIso (p + 1)`, is `δ[p]` for the connecting morphism `δ : Gr^p K ⟶ Gr^{p+1} K[1]` of
  `0 → Gr^{p+1} K → F^p K / F^{p+2} K → Gr^p K → 0`, for any proof `hS` that this sequence
  (`CochainComplex.Filtered.grShortComplex X p`) is short exact. -/
  d_eq (X : CochainComplex.Filtered A)
      (hX : ∀ p : ℤ, tV.heart.map V.ι
        (((gr p).obj ((CochainComplex.Filtered.quasiIso A).Q.obj X))⟦p⟧)) (p : ℤ)
      (hS : (CochainComplex.Filtered.grShortComplex X p).ShortExact) :
    ((grIso p).app ⟨_, hX⟩).inv ≫
        V.ι.map (tV.heart.ι.map ((equivalence.functor.obj ⟨_, hX⟩).obj.d p (p + 1))) ≫
        ((grIso (p + 1)).app ⟨_, hX⟩).hom =
      (DerivedCategory.triangleOfSES hS).mor₃⟦p⟧' ≫
        (shiftFunctorAdd' (DerivedCategory A) 1 p (p + 1) (by omega)).inv.app _

/-- The realization functor `real = ω ∘ G⁻¹ : Cᵇ(C) ⥤ D`: it sends a bounded complex `K` to the
underlying object of the bête filtered object `G⁻¹K`, with the filtration forgotten. In the code
it is the inverse of the equivalence `G`, followed by the inclusion of the full subcategory and
the forgetful functor to `DerivedCategory A`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.9.
Catalogue: rt-con-realization-functor-real. -/
noncomputable def BeteEquivalence.realization (G : BeteEquivalence tV) :
    (ObjectProperty.FullSubcategory fun X : CochainComplex tV.heart.FullSubcategory ℤ =>
      ∃ a b : ℤ, X.IsStrictlyGE a ∧ X.IsStrictlyLE b) ⥤ DerivedCategory A :=
  G.equivalence.inverse ⋙ ObjectProperty.ι _ ⋙ forget A

end FilteredDerivedCategory
