import Canon.AlgebraicTopology.DoldKan.Monoidal
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory

noncomputable section

namespace DGNerve

/-- The coefficient category `ModuleCat ℤ`, universe `0`: Mathlib's monoidal structure on
`ModuleCat.{v} R` needs `R : Type v`, and `ℤ : Type`. -/
abbrev A := ModuleCat.{0} ℤ

/-- The levelwise (functor-category) monoidal structure on simplicial `ℤ`-modules; scoped. -/
scoped instance instMonoidalSimplicialObject : MonoidalCategory (SimplicialObject A) :=
  inferInstanceAs (MonoidalCategory (SimplexCategoryᵒᵖ ⥤ A))

/-- `- ⊗ X` preserves colimits in `ModuleCat ℤ`, through the braiding; scoped. Mathlib's
monoidal structure on `ChainComplex A ℤ` needs it. -/
scoped instance instPreservesColimitsTensorRight (X : A) : PreservesColimits (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

section M1

variable (X Y : SimplicialObject A)

/-- The pointwise tensor `X ⊗ Y` as the diagonal of `curriedTensor` (Canon's AW input). -/
abbrev diag : SimplicialObject A := X.prod' Y ⋙ Functor.uncurry.obj (curriedTensor A)

/-- The chain complex `C_*(X) ⊗ C_*(Y)`, `mapBifunctor` of `curriedTensor`. -/
abbrev tensorC : ChainComplex A ℕ :=
  mapBifunctor ((alternatingFaceMapComplex A).obj X) ((alternatingFaceMapComplex A).obj Y)
    (curriedTensor A) (ComplexShape.down ℕ)

/-- H1: the degreewise Alexander–Whitney maps `AW_p` commute with the differentials
(Construction 1.2.3.22). -/
def AWComm : Prop := ∀ p : ℕ,
  SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y (p + 1) ≫ (tensorC X Y).d (p + 1) p =
    ((alternatingFaceMapComplex A).obj (diag X Y)).d (p + 1) p ≫
      SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y p

/-- M1: the Alexander–Whitney chain map `C_*(X ⊗ Y) → C_*(X) ⊗ C_*(Y)`.
Only `F = ⊗` on `ModuleCat ℤ`; the print (Lurie, HA, Construction 1.2.3.22) has any multi-additive
`F`. -/
def alexanderWhitney (h : AWComm X Y) :
    (alternatingFaceMapComplex A).obj (diag X Y) ⟶ tensorC X Y where
  f p := SimplicialObject.alexanderWhitneyApp (curriedTensor A) X Y p
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    exact h j

/-- The projection `π : C_*(X) → N_*(X)` onto Mathlib's normalized Moore complex. -/
abbrev πN (X : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj X ⟶ (normalizedMooreComplex A).obj X :=
  DoldKan.PInftyToNormalizedMooreComplex X

/-- M2: the normalized AW chain map `N_*(X ⊗ Y) → N_*(X) ⊗ N_*(Y)`: `u ≫ AW ≫ (π ⊗ π)`. -/
def normalizedAW (h : AWComm X Y) :
    (normalizedMooreComplex A).obj (diag X Y) ⟶
      (normalizedMooreComplex A).obj X ⊗ (normalizedMooreComplex A).obj Y :=
  inclusionOfMooreComplexMap (diag X Y) ≫ alexanderWhitney X Y h ≫
    mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ)

/-- H2f: `AW ≫ (π ⊗ π)` kills the degenerate part: `P_∞ ≫ AW ≫ (π⊗π) = AW ≫ (π⊗π)`. -/
def AWPInfty (h : AWComm X Y) : Prop :=
  DoldKan.PInfty ≫ alexanderWhitney X Y h ≫
      mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ) =
    alexanderWhitney X Y h ≫ mapBifunctorMap (πN X) (πN Y) (curriedTensor A) (ComplexShape.down ℕ)

end M1

section M3

/-- `X ⊗ Y` is the diagonal of `curriedTensor` (objects equal; maps by `tensorHom_def`). -/
def diagIso (X Y : SimplicialObject A) : X ⊗ Y ≅ diag X Y :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    change (X.map f ⊗ₘ Y.map f) ≫ 𝟙 _ = 𝟙 _ ≫ (X.map f ▷ _ ≫ _ ◁ Y.map f)
    rw [Category.comp_id, Category.id_comp, tensorHom_def]

/-- The normalized complex functor `N` (Mathlib's `normalizedMooreComplex`). -/
abbrev NA : SimplicialObject A ⥤ ChainComplex A ℕ := normalizedMooreComplex A

/-- The degree-0 part of `N(𝟙)` maps into `𝟙 = ℤ[0]` by the inclusion `N_0 ⊆ 𝟙_0 = ℤ`. -/
abbrev ηN0 : (NA.obj (𝟙_ (SimplicialObject A))).X 0 ⟶ 𝟙_ A :=
  (inclusionOfMooreComplexMap (𝟙_ (SimplicialObject A))).f 0

/-- The cycle condition making `ηN0` a chain map to `ℤ[0]` (`N_1(𝟙) = 0`). -/
def EtaCycle : Prop := (NA.obj (𝟙_ (SimplicialObject A))).d 1 0 ≫ ηN0 = 0

/-- The oplax unit `η : N(𝟙) → 𝟙 = ℤ[0]`, built from `ηN0` (not a free argument). -/
def ηN (h : EtaCycle) : NA.obj (𝟙_ (SimplicialObject A)) ⟶ 𝟙_ (ChainComplex A ℕ) :=
  mkHomToSingle ηN0 fun i hi ↦ by
    obtain rfl : i = 1 := hi.symm
    exact h

variable (hAW : ∀ X Y : SimplicialObject A, AWComm X Y)

/-- The oplax structure map `δ_{X,Y} : N(X ⊗ Y) → N X ⊗ N Y`. -/
def δN (X Y : SimplicialObject A) : NA.obj (X ⊗ Y) ⟶ NA.obj X ⊗ NA.obj Y :=
  NA.map (diagIso X Y).hom ≫ normalizedAW X Y (hAW X Y)

/-- H2a: naturality of AW in the left variable (Remark 1.2.3.24). -/
def AWNatL : Prop := ∀ {X X' : SimplicialObject A} (f : X ⟶ X') (Y : SimplicialObject A),
  NA.map (f ▷ Y) ≫ δN hAW X' Y = δN hAW X Y ≫ NA.map f ▷ _

/-- H2b: naturality of AW in the right variable (Remark 1.2.3.24). -/
def AWNatR : Prop := ∀ (X : SimplicialObject A) {Y Y' : SimplicialObject A} (g : Y ⟶ Y'),
  NA.map (X ◁ g) ≫ δN hAW X Y' = δN hAW X Y ≫ _ ◁ NA.map g

/-- H2c: coassociativity of AW against Mathlib's associators (Remark 1.2.3.25). -/
def AWCoassoc : Prop := ∀ X Y Z : SimplicialObject A,
  δN hAW (X ⊗ Y) Z ≫ δN hAW X Y ▷ _ ≫ (α_ _ _ _).hom =
    NA.map (α_ X Y Z).hom ≫ δN hAW X (Y ⊗ Z) ≫ _ ◁ δN hAW Y Z

/-- H2d: left counit law of AW against the built `ηN`. -/
def AWCounitL (hη : EtaCycle) : Prop := ∀ X : SimplicialObject A,
  (λ_ (NA.obj X)).inv = NA.map (λ_ X).inv ≫ δN hAW _ X ≫ ηN hη ▷ _

/-- H2e: right counit law of AW against the built `ηN`. -/
def AWCounitR (hη : EtaCycle) : Prop := ∀ X : SimplicialObject A,
  (ρ_ (NA.obj X)).inv = NA.map (ρ_ X).inv ≫ δN hAW X _ ≫ _ ◁ ηN hη

end M3

/-- The laws of M1–M3, one `Prop` (later fields name earlier proofs). -/
structure NLaws : Prop where
  /-- H1. -/
  aw : ∀ X Y : SimplicialObject A, AWComm X Y
  /-- H2f. -/
  pInfty : ∀ X Y : SimplicialObject A, AWPInfty X Y (aw X Y)
  /-- `N_1(𝟙) = 0`. -/
  eta : EtaCycle
  /-- H2a. -/
  natL : AWNatL aw
  /-- H2b. -/
  natR : AWNatR aw
  /-- H2c. -/
  coassoc : AWCoassoc aw
  /-- H2d. -/
  counitL : AWCounitL aw eta
  /-- H2e. -/
  counitR : AWCounitR aw eta

/-- M3: `N` is oplax monoidal via the normalized AW maps.
At `A = ModuleCat ℤ` only; the print (Lurie, HA, Example 1.2.3.26) has any additive
idempotent-complete monoidal `A`. -/
@[instance_reducible]
def nOplax (L : NLaws) : NA.OplaxMonoidal where
  η := ηN L.eta
  δ := δN L.aw
  δ_natural_left f Y := (L.natL f Y).symm
  δ_natural_right X g := (L.natR X g).symm
  oplax_associativity X Y Z := L.coassoc X Y Z
  oplax_left_unitality X := L.counitL X
  oplax_right_unitality X := L.counitR X

/-- M3: `Γ` is lax monoidal, the mate of `nOplax` along Mathlib's Dold–Kan equivalence.
At `A = ModuleCat ℤ` only; the print (Lurie, HA, Example 1.2.3.26) has any additive
idempotent-complete monoidal `A`. -/
@[instance_reducible]
def gammaLax (L : NLaws) : (Idempotents.DoldKan.Γ (C := A)).LaxMonoidal :=
  letI : (Abelian.DoldKan.equivalence (A := A)).functor.OplaxMonoidal := nOplax L
  (Abelian.DoldKan.equivalence (A := A)).toAdjunction.rightAdjointLaxMonoidal

/-- The forgetful functor `ModuleCat ℤ → Set` is lax monoidal: the mate of Mathlib's monoidal
free-module functor (`ModuleCat.adj`). Built by Mathlib; its values are pinned by `ForgetPin`. -/
@[instance_reducible]
def forgetLax : (CategoryTheory.forget A).LaxMonoidal :=
  (ModuleCat.adj ℤ).rightAdjointLaxMonoidal

/-- The values of `forgetLax`: `ε(*) = 1` and `μ(m, n) = m ⊗ n` (a Prop). -/
def ForgetPin : Prop :=
  (∀ u, (forgetLax.ε : 𝟙_ (Type) ⟶ _) u = (1 : ℤ)) ∧
    ∀ (M N : A) (m : M) (n : N),
      (forgetLax.μ M N : (_ : Type) ⟶ _) (m, n) = (m ⊗ₜ[ℤ] n : TensorProduct ℤ M N)

/-- `Fun(Δ^op, ModuleCat ℤ) → Set_Δ`, levelwise underlying set. -/
abbrev UFun : SimplicialObject A ⥤ SSet.{0} :=
  (SimplicialObject.whiskering A (Type 0)).obj (CategoryTheory.forget A)

/-- `UFun` is lax monoidal, levelwise `forgetLax` (Mathlib's `whiskeringRight`). -/
@[instance_reducible]
def uFunLax : UFun.LaxMonoidal :=
  letI := forgetLax
  Functor.LaxMonoidal.whiskeringRight (CategoryTheory.forget A)

end DGNerve

end
