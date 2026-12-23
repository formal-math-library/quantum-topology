import Canon.RingTheory.FormalGroup.LubinTate
import Canon.AlgebraicTopology.ComplexOriented.FormalGroupLaw
import Mathlib.AlgebraicTopology.EilenbergSteenrod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Polynomial.Laurent

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace TopPair.HomologyPretheory

/-- The homology theory `Φ ∘ E` obtained by applying a functor `Φ : C ⥤ D` that preserves zero
morphisms to a homology theory `E` valued in `C`, for example `R ⊗_{MU_*} (-)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def postcomp
    {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    {κ : Type*} {s : ComplexShape κ}
    (K : HomologyPretheory.{u} A s) (T : A ⥤ B) [T.PreservesZeroMorphisms] :
    HomologyPretheory.{u} B s where
  Hₚ i := K.Hₚ i ⋙ T
  H i := K.H i ⋙ T
  iso i := Functor.isoWhiskerRight (K.iso i) T ≪≫ Functor.associator _ _ _
  δ i j := Functor.whiskerRight (K.δ i j) T ≫ (Functor.associator _ _ _).hom
  shape_δ i j hij := by
    have vanish := K.shape_δ i j hij
    ext P
    simp only [vanish, Functor.comp_obj, Functor.whiskerRight_zero, zero_comp, zero_app]

end TopPair.HomologyPretheory

namespace FormalGroup

section

variable {A : Type*} [CommRing A]

/-- The group of strict automorphisms of a formal group law `Γ`: the automorphisms `f` of `Γ`
with `f'(0) = 1`. For the Honda formal group law `F_n` over `𝔽_{p^n}` this is the `n`-th Morava
stabilizer group `S_n ⊆ Aut(F_n)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.4, unnumbered.
Catalogue: ht-def-morava-stabilizer-group-3. -/
def FGL.strictAut (G : FGL A) : Subgroup (Aut G) :=
  have linearPart (g h : PowerSeries A) (h₀ : h.constantCoeff = 0) :
      PowerSeries.coeff 1 (g.subst h) = PowerSeries.coeff 1 g * PowerSeries.coeff 1 h := by
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h₀),
      finsum_eq_single _ 1]
    · simp only [pow_one, smul_eq_mul]
    · intro d hd
      -- powers of `h` other than the first have no linear term
      obtain ⟨q, rfl⟩ : PowerSeries.X ∣ h := PowerSeries.X_dvd_iff.mpr h₀
      rcases Nat.lt_or_gt_of_ne hd with lo | hi
      · obtain rfl : d = 0 := Nat.lt_one_iff.mp lo
        simp only [pow_zero, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, smul_eq_mul,
          mul_zero]
      · simp only [mul_pow, PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr hi, ↓reduceIte,
          smul_eq_mul, mul_zero]
  { carrier := {α | PowerSeries.coeff 1 (FormalGroup.Iso.hom α.hom) = 1}
    mul_mem' := fun {α β} (hα : PowerSeries.coeff 1 (FormalGroup.Iso.hom α.hom) = 1)
        (hβ : PowerSeries.coeff 1 (FormalGroup.Iso.hom β.hom) = 1) ↦ by
      change PowerSeries.coeff 1
        ((FormalGroup.Iso.hom α.hom).subst (FormalGroup.Iso.hom β.hom)) = 1
      rw [linearPart _ _ (FormalGroup.Iso.constantCoeff_hom β.hom), hα, hβ, one_mul]
    one_mem' :=
      PowerSeries.coeff_one_X
    inv_mem' := fun {α} (hα : PowerSeries.coeff 1 (FormalGroup.Iso.hom α.hom) = 1) ↦ by
      have cancel := congrArg (fun e : G ⟶ G ↦ (FormalGroup.Iso.hom e).coeff 1) α.hom_inv_id
      change PowerSeries.coeff 1 ((FormalGroup.Iso.hom α.inv).subst
        (FormalGroup.Iso.hom α.hom)) = PowerSeries.coeff 1 PowerSeries.X at cancel
      rw [linearPart _ _ (FormalGroup.Iso.constantCoeff_hom α.hom), hα, mul_one,
        PowerSeries.coeff_one_X] at cancel
      exact cancel }

/-- A formal group law `F` over `R` satisfies Landweber's condition: for every prime `p` and
every `k ≥ 0`, `v_k` is a non-zero-divisor on `R ⧸ (v_0, …, v_{k-1})`, where `v_i` is the
coefficient of `x^{p^i}` in the `p`-series `[p]_F(x)` (so `v_0 = p`). This is the
regular-sequence form; the flatness form (`Spec R → M_FG` flat) is stated separately.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def FGL.IsLandweberExact (Γ : FGL A) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∀ m : ℕ,
    IsSMulRegular
      (A ⧸ Ideal.span
        ((fun i ↦ PowerSeries.coeff (ℓ ^ i) (Γ.toFormalGroup.nSeries ℓ)) '' Set.Iio m))
      (PowerSeries.coeff (ℓ ^ m) (Γ.toFormalGroup.nSeries ℓ))

end

/-- `MU_*` through Quillen's theorem: a commutative ring `L` with a formal group law `F` over
`L` that is universal, i.e. every formal group law `G` over a ring `R` is `φ_* F` for a unique
ring map `φ : L → R` (its classifying map).
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 1.
Catalogue: ht-not-mu-module-structure-from-a-degree-2-formal-group-law. -/
structure UniversalFGL where
  /-- The ring `L ≅ MU_*`. -/
  L : Type u
  [commRing : CommRing L]
  /-- The universal formal group law over `L`. -/
  F : FGL L
  /-- Every formal group law is classified by a unique ring map out of `L`. -/
  isUniversal (B : Type u) [CommRing B] (Γ : FGL B) :
    ∃! θ : L →+* B, (FGL.baseChange θ).obj F = Γ

attribute [instance] UniversalFGL.commRing

namespace UniversalFGL

variable (U : UniversalFGL.{u}) {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

variable (V : UniversalFGL.{u}) {A : Type u} [CommRing A] {κ : Type*} {s : ComplexShape κ}

/-- The classifying map `MU_* → R` of a formal group law `G` over `R`: the unique ring map
carrying the universal law to `G`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 1.
Catalogue: ht-not-mu-module-structure-from-a-degree-2-formal-group-law. -/
def classify (Γ : FGL A) : V.L →+* A :=
  (V.isUniversal A Γ).exists.choose

/-- The `MU_*`-module structure on `R` given by a formal group law `G` over `R`: `a • r` is
`φ_G(a) r` for the classifying map `φ_G : MU_* → R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 1.
Catalogue: ht-not-mu-module-structure-from-a-degree-2-formal-group-law. -/
@[instance_reducible]
def module (Γ : FGL A) : Module V.L A :=
  (V.classify Γ).toModule

/-- The Landweber homology theory `X ↦ R ⊗_{MU_*}^{G} MU_*(X)` of a formal group law `G` over
`R`: the base change of `H` along the classifying map of `G`, degree by degree. In the
even-periodic encoding `G` is of degree `0` over the ungraded ring `R` and `H` is `MUP_*(-)`,
whose groups are modules over `MUP_0 ≅ MU_*`, so the degree-`i` group is `R ⊗_{MU_*} MUP_i(X)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def landweberTheory
    (K : TopPair.HomologyPretheory.{u} (ModuleCat.{u} V.L) s)
    (Γ : FGL A) : TopPair.HomologyPretheory.{u} (ModuleCat.{u} A) s :=
  K.postcomp <| ModuleCat.extendScalars <| V.classify Γ

/-- `MU_*MU` through the universal isomorphism of formal group laws (in the even-periodic
encoding `MUP_0 MUP`): a ring `W` with ring maps `η_L, η_R : MU_* → W` and an isomorphism
`η_L^* F → η_R^* F` of the universal law such that every isomorphism `g : G → G'` of formal
group laws over a ring `R` is `φ_*` of it for a unique ring map `φ : W → R`, where
`φ ∘ η_L` and `φ ∘ η_R` classify `G` and `G'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Theorem 6.2.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
structure UniversalIso where
  /-- The ring `W ≅ MU_*MU`. -/
  W : Type u
  [commRing : CommRing W]
  /-- The left unit `η_L : MU_* → MU_*MU`. -/
  ηL : V.L →+* W
  /-- The right unit `η_R : MU_* → MU_*MU`. -/
  ηR : V.L →+* W
  /-- The universal isomorphism `η_L^* F → η_R^* F`. -/
  iso :
    (FGL.baseChange ηL).obj V.F ⟶
      (FGL.baseChange ηR).obj V.F
  /-- Every isomorphism of formal group laws is classified by a unique ring map out of `W`. -/
  isUniversal (B : Type u) [CommRing B] (Γ Γ' : FGL B) (t : Γ ⟶ Γ') :
    ∃! θ : W →+* B,
      θ.comp ηL = V.classify Γ ∧
      θ.comp ηR = V.classify Γ' ∧
      PowerSeries.map θ (FormalGroup.Iso.hom iso) = FormalGroup.Iso.hom t

attribute [instance] UniversalIso.commRing

variable {U V}

/-- The map `MU_*MU → R` classifying an isomorphism `g : G → G'` of formal group laws over `R`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Theorem 6.2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def UniversalIso.classify (W : U.UniversalIso) {G G' : FGL R} (g : G ⟶ G') : W.W →+* R :=
  (W.isUniversal R G G' g).exists.choose

/-- The map `R ⊗_{MU_*}^{f} M → R ⊗_{MU_*}^{f'} M`, `r ⊗ m ↦ Σ r φ(w_k) ⊗ m_k` where
`ρ(m) = Σ w_k ⊗ m_k`: a coaction `ρ : M → MU_*MU ⊗_{MU_*} M` followed by base change along
a ring map `φ : MU_*MU → R` with `φ ∘ η_L = f` and `φ ∘ η_R = f'`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def UniversalIso.coactionBaseChange (W : U.UniversalIso) {M : ModuleCat.{u} U.L}
    (ρ : M ⟶ (ModuleCat.restrictScalars W.ηL).obj ((ModuleCat.extendScalars W.ηR).obj M))
    {f f' : U.L →+* R} (φ : W.W →+* R) (hL : φ.comp W.ηL = f) (hR : φ.comp W.ηR = f') :
    (ModuleCat.extendScalars f).obj M ⟶ (ModuleCat.extendScalars f').obj M :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    (ρ ≫ (ModuleCat.restrictScalars W.ηL).map
      (((ModuleCat.extendRestrictScalarsAdj W.ηR).homEquiv _ _).symm
        ((ModuleCat.extendRestrictScalarsAdj f').unit.app M ≫
          (ModuleCat.restrictScalarsComp' W.ηR φ f' hR.symm).hom.app _)) ≫
      (ModuleCat.restrictScalarsComp' W.ηL φ f hL.symm).inv.app _)

/-- A coaction of `MU_*MU` on `H = MU_*(-)`: in each degree a natural `MU_*`-linear map
`H_i(X, A) → MU_*MU ⊗_{MU_*} H_i(X, A)` (the comultiplication), where the tensor product is
formed with `η_R` and `MU_*` acts on it through `η_L`. These maps commute with the boundary maps
`H_i(X, A) → H_j(A)` of the long exact sequences, and they satisfy the comodule laws in
classifying-map form: the counit law (base change along the map `MU_*MU → MU_*` classifying
the identity of the universal law is the identity) and coassociativity (base change along the
map classifying `g ≫ g'` is base change along the map classifying `g` followed by base change
along the map classifying `g'`).
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
structure Coaction (W : U.UniversalIso) (H : TopPair.HomologyPretheory.{u} (ModuleCat.{u} U.L) c)
    where
  /-- The coaction `H_i(-) → MU_*MU ⊗_{MU_*} H_i(-)`. -/
  coact (i : ι) :
    H.Hₚ i ⟶ H.Hₚ i ⋙ ModuleCat.extendScalars W.ηR ⋙ ModuleCat.restrictScalars W.ηL
  /-- The coaction commutes with the boundary map of a pair `(X, A)`, read as a map
  `H_i(X, A) → H_j(A, ∅)`. -/
  coact_δ (i j : ι) (X : TopPair.{u}) :
    ((H.δ i j).app X ≫ (H.iso j).hom.app (TopPair.proj₂.obj X)) ≫
        (coact j).app (TopPair.incl.obj (TopPair.proj₂.obj X)) =
      (coact i).app X ≫ (ModuleCat.restrictScalars W.ηL).map ((ModuleCat.extendScalars W.ηR).map
        ((H.δ i j).app X ≫ (H.iso j).hom.app (TopPair.proj₂.obj X)))
  /-- Counit: base change along the map classifying `𝟙 F` of the universal law is the
  identity. -/
  counit (i : ι) (X : TopPair.{u}) :
    W.coactionBaseChange ((coact i).app X) (W.classify (𝟙 U.F))
      (W.isUniversal U.L U.F U.F (𝟙 U.F)).exists.choose_spec.1
      (W.isUniversal U.L U.F U.F (𝟙 U.F)).exists.choose_spec.2.1 = 𝟙 _
  /-- Coassociativity: base change along the map classifying `g ≫ g'` is base change along the
  map classifying `g` followed by base change along the map classifying `g'`. -/
  coassoc (i : ι) (X : TopPair.{u}) {R : Type u} [CommRing R] {G G' G'' : FGL R} (g : G ⟶ G')
    (g' : G' ⟶ G'') :
    W.coactionBaseChange ((coact i).app X) (W.classify (g ≫ g'))
        (W.isUniversal R G G'' (g ≫ g')).exists.choose_spec.1
        (W.isUniversal R G G'' (g ≫ g')).exists.choose_spec.2.1 =
      W.coactionBaseChange ((coact i).app X) (W.classify g)
          (W.isUniversal R G G' g).exists.choose_spec.1
          (W.isUniversal R G G' g).exists.choose_spec.2.1 ≫
        W.coactionBaseChange ((coact i).app X) (W.classify g')
          (W.isUniversal R G' G'' g').exists.choose_spec.1
          (W.isUniversal R G' G'' g').exists.choose_spec.2.1

/-- Let `ψ : M → MU_*MU ⊗_{MU_*} M` be a coaction and `θ : MU_*MU → A` a ring map, and put
`a = θ ∘ η_L`, `b = θ ∘ η_R`. Applying `ψ` and then changing base along `θ` yields a map
`A ⊗_{MU_*}^{a} M → A ⊗_{MU_*}^{b} M`. On elements it is `r ⊗ x ↦ Σ r θ(w_k) ⊗ x_k`, where
`ψ(x) = Σ w_k ⊗ x_k`.
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
def coactionBaseChange (Q : V.UniversalIso) {M : ModuleCat.{u} V.L}
    (ψ : M ⟶
      (ModuleCat.restrictScalars Q.ηL).obj ((ModuleCat.extendScalars Q.ηR).obj M))
    {a b : V.L →+* A} (θ : Q.W →+* A)
    (ha : θ.comp Q.ηL = a) (hb : θ.comp Q.ηR = b) :
    (ModuleCat.extendScalars a).obj M ⟶ (ModuleCat.extendScalars b).obj M :=
  ((ModuleCat.extendRestrictScalarsAdj a).homEquiv _ _).symm <|
    ψ ≫ (ModuleCat.restrictScalars Q.ηL).map
        (((ModuleCat.extendRestrictScalarsAdj Q.ηR).homEquiv _ _).symm <|
          (ModuleCat.extendRestrictScalarsAdj b).unit.app M ≫
            (ModuleCat.restrictScalarsComp' Q.ηR θ b hb.symm).hom.app _) ≫
      (ModuleCat.restrictScalarsComp' Q.ηL θ a ha.symm).inv.app _

/-- The equivalences of Landweber theories `R ⊗^{F} MU_*(-) ≅ R ⊗^{G} MU_*(-)` induced by
isomorphisms `g : F → G` of Landweber-exact formal group laws over `R`: in each degree, the
coaction `MU_*(X) → MU_*MU ⊗_{MU_*} MU_*(X)` followed by base change along the map
`MU_*MU → R` classifying `g` (so, by the comodule laws of the coaction, compatible with
identities and composition). In the even-periodic
encoding these are all isomorphisms of degree-`0` laws (strict isomorphisms of the degree `-2`
laws of the source).
See more: Rezk, Notes on the Hopkins–Miller theorem, Remark 6.6, item 2.
Catalogue: ht-con-equivalence-of-homology-theories-from-a-strict-isomorphism-o. -/
structure LandweberEquivalence
    {Q : V.UniversalIso} {K : TopPair.HomologyPretheory.{u} (ModuleCat.{u} V.L) s}
    (γ : Coaction Q K) (B : Type u) [CommRing B] where
  /-- The equivalence induced by an isomorphism `g : F → G`. -/
  equiv {Γ Γ' : FGL B}
    (ex : Γ.IsLandweberExact) (ex' : Γ'.IsLandweberExact) (t : Γ ⟶ Γ') :
    V.landweberTheory K Γ ≅ V.landweberTheory K Γ'
  /-- In each degree, `equiv g` is the coaction followed by base change along the map
  classifying `g`. -/
  equiv_eq {Γ Γ' : FGL B}
    (ex : Γ.IsLandweberExact) (ex' : Γ'.IsLandweberExact) (t : Γ ⟶ Γ')
    (j : κ) (P : TopPair.{u}) :
    ((equiv ex ex' t).hom.homₚ j).app P =
      Q.coactionBaseChange ((γ.coact j).app P) (Q.classify t)
        (Q.isUniversal B Γ Γ' t).exists.choose_spec.1
        (Q.isUniversal B Γ Γ' t).exists.choose_spec.2.1

end UniversalFGL

/-- The degree `-2` law `F̄(x, y) = u⁻¹ F(u x, u y)` over `E(k, Γ)_* = E(k, Γ)[u^±]` built
from a universal deformation `F` of `(k, Γ)` over `E(k, Γ)`, with `u = T 1`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.7, unnumbered (Construction of the
functor).
Catalogue: ht-con-morava-e-theory-functor. -/
def UniversalDeformation.periodicLaw
    {κ : Type u} [Field κ] {G : FGL κ} (X : UniversalDeformation.{u, v} G) :
    FGL (LaurentPolynomial X.E) :=
  ((FGL.baseChange LaurentPolynomial.C).obj X.toDef.G).periodicityTwist
    ⟨LaurentPolynomial.T 1,
      LaurentPolynomial.T (-1),
      by simp only [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by simp only [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

variable {p n : ℕ} [Fact p.Prime]

open ChangeOfRings in
/-- The Morava `E`-theory functor `E : FG^op → {homology theories}` for a choice `D` of universal
deformations with Lubin–Tate maps `L`: a functor whose value at `(k, Γ)` is the Landweber theory
`E(k, Γ) ⊗_{MU_*} MUP_*(-)` of the degree-`0` universal deformation over `E(k, Γ)` (so
`E_0(pt) = E(k, Γ)`), and whose value at `α = (i, f) : (k₁, Γ₁) → (k₂, Γ₂)` is base
change along `ψ = L.map α : E(k₂, Γ₂) → E(k₁, Γ₁)` followed by the equivalence of
`g⁻¹`, for the lift `g : F₁ → ψ^* F₂` of `f`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §6.7, unnumbered (Construction of the
functor).
Catalogue: ht-con-morava-e-theory-functor. -/
structure MoravaETheory
    (V : UniversalFGL.{u}) {Q : V.UniversalIso}
    {K : TopPair.HomologyPretheory.{u} (ModuleCat.{u} V.L) (.down ℤ)}
    (γ : UniversalFGL.Coaction Q K)
    {X : ∀ x : FG.{u} p n, UniversalDeformation.{u, u} x.Γ}
    (Λ : LubinTateFunctor X)
    (exact : ∀ x : FG.{u} p n, (X x).toDef.G.IsLandweberExact)
    (ε : ∀ x : FG.{u} p n, UniversalFGL.LandweberEquivalence γ (X x).E) where
  /-- The functor `E`. -/
  toFunctor : (FG.{u} p n)ᵒᵖ ⥤
    TopPair.HomologyPretheory.{u} AddCommGrpCat.{u} (.down ℤ)
  /-- `E(k, Γ)` is the Landweber theory of the universal deformation over `E(k, Γ)`. -/
  objIso (x : FG.{u} p n) :
    toFunctor.obj (Opposite.op x) ≅
      (V.landweberTheory K (X x).toDef.G).postcomp
        (forget₂ (ModuleCat.{u} (X x).E) AddCommGrpCat)
  /-- Conjugated by `objIso`, `E(α)` sends `r ⊗ m` to the image of `ψ(r) ⊗ m` under the
  equivalence of `g⁻¹ : ψ^* F₂ → F₁`, for every lift `g` of `f`. -/
  map_eq {x y : FG.{u} p n} (φ : x ⟶ y)
    (ex : ((FGL.baseChange (Λ.map φ)).obj (X y).toDef.G).IsLandweberExact)
    (t : (X x).toDef.G ⟶ (FGL.baseChange (Λ.map φ)).obj (X y).toDef.G)
    (ht : PowerSeries.map (IsLocalRing.residue (X x).E) (FormalGroup.Iso.hom t) =
      PowerSeries.map (X x).toDef.i (FormalGroup.Iso.hom (FG.Hom.iso φ)))
    (d : ℤ) (P : TopPair.{u}) (c : (X y).E) (z : (K.Hₚ d).obj P) :
    (((objIso y).inv ≫ toFunctor.map φ.op ≫ (objIso x).hom).homₚ d).app P
        (c ⊗ₜ[V.L, V.classify (X y).toDef.G] z) =
      (((ε x).equiv ex (exact x) (Groupoid.inv t)).hom.homₚ d).app P
        (Λ.map φ c ⊗ₜ[V.L, V.classify ((FGL.baseChange (Λ.map φ)).obj (X y).toDef.G)] z)

end FormalGroup
