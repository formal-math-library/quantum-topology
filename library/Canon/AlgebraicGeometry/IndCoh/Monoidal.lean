import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Comon_
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

namespace CategoryTheory

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟] [MonoidalCategory 𝒟]

/-- `'IndCoh_*(L∇(Ǧ/Ň_P⁻)) = IndCoh_*(L∇Ǧ) ⊗_{IndCoh_*(L∇Ň_P⁻)} Vect`: for algebras `G`, `N` of
`𝒟`, the right `N`-action on `G` restricted along `ι : N → G` and the left `N`-action on the unit
`Vect` through the augmentation `ε : N → 𝟙`, the coequalizer of `(g · ι n) ⊗ v` and `g ⊗ ε(n) v`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture III: compatibility with
parabolic induction, §A.3.1–A.3.2, formula (A.4).
Catalogue: rt-def-first-definition-indcoh. -/
noncomputable def Mon.tensorOverAugmentation [HasCoequalizers 𝒟] (G N : Mon 𝒟) (ι : N ⟶ G)
    (ε : N ⟶ Mon.trivial 𝒟) : 𝒟 :=
  coequalizer ((G.X ◁ ι.hom ≫ MonObj.mul) ▷ 𝟙_ 𝒟)
    ((α_ G.X N.X (𝟙_ 𝒟)).hom ≫ G.X ◁ ((ρ_ N.X).hom ≫ ε.hom))

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- The monoidal structure on `IndCoh^!(S)`, functorially in `S`: `F = IndCoh^! : Cᵒᵖ ⥤ 𝒟` with
its external product `⊠` as lax monoidal structure lifts to `Cᵒᵖ ⥤ Alg(𝒟)`, with product
`F(S) ⊗ F(S) → F(S × S) → F(S)` (`⊠`, then `Δ_S^!`) and unit `𝟙 → F(pt) → F(S)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.6.1, unnumbered.
Catalogue: rt-con-monoidal-structure-indcoh-eventually-coconnective-affine-sch. -/
noncomputable def Functor.diagonalMon (F : Cᵒᵖ ⥤ 𝒟) [F.LaxMonoidal] : Cᵒᵖ ⥤ Mon 𝒟 :=
  (cartesianComon C ⋙ Comon.ComonToMonOpOp C).leftOp ⋙ F.mapMon

/-- In a braided cartesian `C`, every object `S` is a commutative monoid of `Cᵒᵖ` through
its diagonal, functorially in `S`: the lift of `(cartesianComon C ⋙ Comon.ComonToMonOpOp C).leftOp`
through `CommMon.forget₂Mon`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.6.2, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestacks-unit-y. -/
noncomputable def CartesianMonoidalCategory.diagonalCommMonOp [BraidedCategory C] :
    Cᵒᵖ ⥤ CommMon Cᵒᵖ where
  obj S :=
    letI : MonObj S := Comon.ComonToMonOpOpObjMon ((cartesianComon C).obj S.unop)
    haveI : IsCommMonObj S := ⟨by
      apply Quiver.Hom.unop_inj
      change lift (𝟙 S.unop) (𝟙 S.unop) ≫ (β_ S.unop S.unop).hom = lift (𝟙 S.unop) (𝟙 S.unop)
      ext <;> simp only [Category.assoc, braiding_hom_fst, braiding_hom_snd, lift_fst,
        lift_snd]⟩
    CommMon.mk S
  map f := CommMon.homMk ((cartesianComon C ⋙ Comon.ComonToMonOpOp C).leftOp.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The symmetric monoidal structure on `IndCoh^!(Y)` (`Y` a prestack), functorially in `Y`: for
`F` lax braided, `F` lifts to `Cᵒᵖ ⥤ ComAlg(𝒟)`, `Y ↦` the commutative algebra `F(Y)` with product
`Δ_Y^! ∘ ⊠` and unit `ω_Y = p_Y^!(k)`, the image of the unit `𝟙 → F(pt)` of `⊠` along
`p_Y : Y → pt`, and `f ↦ f^!` a map of commutative algebras.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.6.2, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestacks-unit-y. -/
noncomputable def Functor.diagonalCommMon [BraidedCategory C] [BraidedCategory 𝒟]
    (F : Cᵒᵖ ⥤ 𝒟) [F.LaxBraided] : Cᵒᵖ ⥤ CommMon 𝒟 :=
  CartesianMonoidalCategory.diagonalCommMonOp ⋙ F.mapCommMon

/-- The right action of an algebra `A` on a right dual `Aᵈ` (`IndCoh_*(S)` is dual to
`IndCoh^!(S)`), `φ · a` with `⟨φ · a, b⟩ = ⟨φ, a b⟩`, the transpose of the regular action; a right
module for every algebra, no braiding needed.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.6.6, unnumbered.
Catalogue: rt-con-action-indcoh-indcoh. -/
noncomputable def Mon.dualRightAction (A : Mon 𝒟) (Ad : 𝒟) [ExactPairing A.X Ad] :
    Ad ⊗ A.X ⟶ Ad :=
  tensorRightHomEquiv (Ad ⊗ A.X) A.X Ad (𝟙_ 𝒟)
    ((α_ Ad A.X A.X).hom ≫ Ad ◁ MonObj.mul ≫ ε_ A.X Ad) ≫ (λ_ Ad).hom

/-- The action of `IndCoh^!(S)` on `IndCoh_*(S)`: for a commutative algebra `A` (`IndCoh^!(S)` is
symmetric monoidal) with right dual `Aᵈ` (`IndCoh_*(S)` is dual to `IndCoh^!(S)`), the left action
`a · φ` with `⟨a · φ, b⟩ = ⟨φ, a b⟩`: the right action `Mon.dualRightAction` made left through the
braiding of `𝒟`, a left action because `A` is commutative.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §A.6.6, unnumbered.
Catalogue: rt-con-action-indcoh-indcoh. -/
noncomputable def Mon.dualAction [BraidedCategory 𝒟] (A : Mon 𝒟) [IsCommMonObj A.X] (Ad : 𝒟)
    [ExactPairing A.X Ad] : A.X ⊗ Ad ⟶ Ad :=
  (β_ A.X Ad).hom ≫ A.dualRightAction Ad

/-- The coaction of `IndCoh^!(Hecke^{spec,loc}_Ǧ)` on `IndCoh^!(Op^{mon-free}_Ǧ)` obtained
by passing to dual functors from an action `A ⊗ N → N` (`A = IndCoh_*(Hecke)`,
`N = IndCoh_*(Op^{mon-free})`, duals `Aᵈ`, `Nᵈ`): `Nᵈ → Aᵈ ⊗ Nᵈ` with
`⟨c(φ), a ⊗ n⟩ = ⟨φ, a · n⟩`. Only this dualisation step of the construction is realised.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.8.6, unnumbered.
Catalogue: rt-con-induced-action-indcoh-indcoh-identification. -/
noncomputable def dualCoaction [BraidedCategory 𝒟] {A N Ad Nd : 𝒟} [ExactPairing A Ad]
    [ExactPairing N Nd] (act : A ⊗ N ⟶ N) : Nd ⟶ Ad ⊗ Nd :=
  tensorRightHomEquiv Nd (A ⊗ N) (Nd ⊗ Ad) (𝟙_ 𝒟) (Nd ◁ act ≫ ε_ N Nd) ≫ (λ_ _).hom ≫
    (β_ Nd Ad).hom

end CategoryTheory

/-- `Y ⊆ Spec A` is conical Zariski-closed (`A` graded): the zero locus of homogeneous
elements.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.3, unnumbered.
Catalogue: rt-con-coarse-support-suppa-f-indcoh. -/
def PrimeSpectrum.IsConicalClosed {A : Type w} [CommRing A] (𝒜 : ℕ → AddSubgroup A)
    (Y : Set (PrimeSpectrum A)) : Prop :=
  ∃ s : Set A, (∀ a ∈ s, SetLike.IsHomogeneousElem 𝒜 a) ∧ Y = PrimeSpectrum.zeroLocus s

namespace CategoryTheory

variable {A : Type w} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
  (E : Type u) [Category.{v} E] [Preadditive E] [HasShift E ℤ]

/-- An evenly graded commutative `A` acting on a DG category `C` through an `E₂`-map
`A → HC(C)`, on the homotopy category `E`: `a ∈ 𝒜 i` (degree `2i`) acts by `a : Id → [2i]`,
additively, unitally and multiplicatively, and through the graded centre: compatibly with the
shifts (`a` on `X[m]` is `a[m]` on `X`, up to `[2i][m] ≅ [m][2i]`; no sign, `2i` being even).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.3 (with §3.1.1), unnumbered.
Catalogue: rt-con-coarse-support-suppa-f-indcoh. -/
structure EvenCentralAction where
  /-- `a ∈ 𝒜 i ↦ (a : Id → [2i])`. -/
  act (i : ℕ) : 𝒜 i →+ (𝟭 E ⟶ shiftFunctor E (2 * (i : ℤ)))
  act_one (X : E) : (act 0 ⟨1, SetLike.GradedOne.one_mem⟩).app X =
    (shiftFunctorZero' E (2 * ((0 : ℕ) : ℤ)) (by omega)).inv.app X
  act_mul (i j : ℕ) (a : 𝒜 i) (b : 𝒜 j) (X : E) :
    (act (i + j) ⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩).app X =
      (act i a).app X ≫ (act j b).app (X⟦2 * (i : ℤ)⟧) ≫
        (shiftFunctorAdd' E (2 * (i : ℤ)) (2 * (j : ℤ)) (2 * ((i + j : ℕ) : ℤ))
          (by push_cast; ring)).inv.app X
  act_shift (i : ℕ) (a : 𝒜 i) (m : ℤ) (X : E) :
    (act i a).app (X⟦m⟧) =
      ((act i a).app X)⟦m⟧' ≫ (shiftFunctorComm E (2 * (i : ℤ)) m).hom.app X

namespace EvenCentralAction

variable {𝒜 E} (φ : EvenCentralAction 𝒜 E)

/-- The support of `End^*(F) = ⨁ₙ Hom(F, F[n])` over `A`: the primes containing the
annihilator of some homogeneous `x`, `a` acting componentwise.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.3, unnumbered.
Catalogue: rt-con-coarse-support-suppa-f-indcoh. -/
def endSupport (F : E) : Set (PrimeSpectrum A) :=
  {p | ∃ (n : ℤ) (x : F ⟶ F⟦n⟧), ∀ a : A,
    (∀ i, x ≫ (φ.act i (DirectSum.decompose 𝒜 a i)).app (F⟦n⟧) = 0) → a ∈ p.asIdeal}

/-- `C_Y` (AG §3.3.1, through §3.1.6): for `a` homogeneous vanishing on `Y`, `C_{Y_a}` is
the left orthogonal of `C_{Spec A - Y_a}`, the objects on which `a` acts invertibly, and `C_Y` is
the intersection of the `C_{Y_a}`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.3 (with §§3.1.6, 3.3.1), unnumbered.
Catalogue: rt-con-coarse-support-suppa-f-indcoh. -/
def withSupport (Y : Set (PrimeSpectrum A)) : ObjectProperty E :=
  fun F => ∀ (i : ℕ) (a : 𝒜 i), Y ⊆ PrimeSpectrum.zeroLocus {(a : A)} →
    ∀ t : E, IsIso ((φ.act i a).app t) → ∀ f : F ⟶ t, f = 0

/-- The coarse support `supp_A(F) ⊆ Spec A` of `F`: the intersection of the conical
Zariski-closed `Y` with `F ∈ C_Y`; the least such `Y` only when `C_{Y₁} ∩ C_{Y₂} = C_{Y₁ ∩ Y₂}`,
which fails over a bare preadditive `E`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.3, unnumbered.
Catalogue: rt-con-coarse-support-suppa-f-indcoh. -/
def coarseSupport (F : E) : Set (PrimeSpectrum A) :=
  ⋂ (Y : Set (PrimeSpectrum A)) (_ : PrimeSpectrum.IsConicalClosed 𝒜 Y)
    (_ : φ.withSupport Y F), Y

/-- `(IndCoh(G_{pt/V}) ⊗ IndCoh(Z))_Y`: for `A = HC(pt/V) ⊗ Γ(U, O_U)` acting on
`IndCoh(G_{pt/V}) ⊗ IndCoh(Z)`, the full subcategory of `F` with `supp_A(F) ⊆ Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.6.2, unnumbered.
Catalogue: rt-con-coarse-support-suppa-subcategory-indcoh-y. -/
def supportSubcategory (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) : ObjectProperty E :=
  fun F => φ.coarseSupport F ⊆ Y.1

end EvenCentralAction

end CategoryTheory
