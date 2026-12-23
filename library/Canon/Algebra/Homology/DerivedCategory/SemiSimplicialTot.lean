import Canon.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Localization.Construction

universe v u

open CategoryTheory Limits Simplicial

/-- The setting of BBD 3.2.6: additive fibres `A(n)` over `Δ_n` (`n ≥ 0`) and `A(-1)` (`B`),
additive inverse images `p(a)^*` along increasing injections `a : Δ_n → Δ_m` with comparison
isomorphisms satisfying the pseudofunctor coherences, and for `e_n : Δ_{-1} → Δ_n` the adjoint
pair `p(e_n)^* ⊣ p(e_n)_#` with comparisons `p(a)^*p(e_n)^* ≅ p(e_m)^*` compatible with them.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
structure SimplicialFiberedSystem (B : Type u) [Category.{v} B] [Preadditive B] where
  /-- The fibre `A(n)` over `Δ_n`. -/
  fiber : ℕ → Type u
  /-- The category structure of the fibre `A(n)`. -/
  [cat : ∀ n, Category.{v} (fiber n)]
  /-- The fibres are additive (preadditive). -/
  [preadditive : ∀ n, Preadditive (fiber n)]
  /-- The inverse image `p(a)^*`. -/
  pull {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : fiber n ⥤ fiber m
  /-- The inverse images `p(a)^*` are additive. -/
  [pull_additive : ∀ {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ), (pull a).Additive]
  /-- `p(γ ≫ β)^* ≅ p(β)^* ∘ p(γ)^*`. -/
  pullComp {n k m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) (β : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) : pull (γ ≫ β) ≅ pull γ ⋙ pull β
  /-- `p(Id)^* ≅ Id`. -/
  pullId (n : ℕ) : pull (𝟙 ⦋n⦌ₛ) ≅ 𝟭 (fiber n)
  /-- Associativity coherence of the comparison isomorphisms. -/
  pullComp_assoc {n k l m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) (β : ⦋k⦌ₛ ⟶ ⦋l⦌ₛ) (α : ⦋l⦌ₛ ⟶ ⦋m⦌ₛ)
      (X : fiber n) :
    (pullComp (γ ≫ β) α).hom.app X ≫ (pull α).map ((pullComp γ β).hom.app X) =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp γ (β ≫ α)).hom.app X ≫
        (pullComp β α).hom.app ((pull γ).obj X)
  /-- Left unit coherence. -/
  pullComp_id_left {n m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (X : fiber n) :
    (pullComp (𝟙 _) γ).hom.app X ≫ (pull γ).map ((pullId n).hom.app X) =
      eqToHom (by rw [Category.id_comp]; rfl)
  /-- Right unit coherence. -/
  pullComp_id_right {n m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) (X : fiber n) :
    (pullComp γ (𝟙 _)).hom.app X ≫ (pullId m).hom.app ((pull γ).obj X) =
      eqToHom (by rw [Category.comp_id]; rfl)
  /-- `p(e_n)^*`. -/
  pullBase (n : ℕ) : B ⥤ fiber n
  /-- The inverse images `p(e_n)^*` are additive. -/
  [pullBase_additive : ∀ n, (pullBase n).Additive]
  /-- `p(e_n)_#`. -/
  pushBase (n : ℕ) : fiber n ⥤ B
  /-- `p(e_n)^* ⊣ p(e_n)_#`. -/
  adj (n : ℕ) : pullBase n ⊣ pushBase n
  /-- `p(a)^* p(e_n)^* ≅ p(e_m)^*`. -/
  pullBaseComp {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) : pullBase n ⋙ pull a ≅ pullBase m
  /-- Compatibility of `p(a)^* p(e_n)^* ≅ p(e_m)^*` with composition (`e_m = a ∘ e_n`). -/
  pullBaseComp_comp {n k m : ℕ} (γ : ⦋n⦌ₛ ⟶ ⦋k⦌ₛ) (β : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ) (Y : B) :
    (pullBaseComp (γ ≫ β)).hom.app Y = (pullComp γ β).hom.app ((pullBase n).obj Y) ≫
      (pull β).map ((pullBaseComp γ).hom.app Y) ≫ (pullBaseComp β).hom.app Y
  /-- Compatibility of `p(a)^* p(e_n)^* ≅ p(e_m)^*` with `p(Id)^* ≅ Id`. -/
  pullBaseComp_id (n : ℕ) (Y : B) :
    (pullBaseComp (𝟙 ⦋n⦌ₛ)).hom.app Y = (pullId n).hom.app ((pullBase n).obj Y)

attribute [instance] SimplicialFiberedSystem.cat SimplicialFiberedSystem.preadditive
  SimplicialFiberedSystem.pull_additive SimplicialFiberedSystem.pullBase_additive

namespace SimplicialFiberedSystem

variable {B : Type u} [Category.{v} B] [Preadditive B] (S : SimplicialFiberedSystem B)

/-- Objects of `tot(A₊)`: families `(A_n)_{n ≥ 0}`, `A_n ∈ A(n)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
structure Tot where
  /-- The component in `A(n)`. -/
  obj (n : ℕ) : S.fiber n

/-- Morphisms of `tot(A₊)`: `∏_a Hom_a(A_n, B_m) = ∏_a Hom_{A(m)}(p(a)^*A_n, B_m)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
abbrev TotHom (X Y : S.Tot) : Type v :=
  ∀ (n m : ℕ) (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ), (S.pull a).obj (X.obj n) ⟶ Y.obj m

variable {S}

/-- Composition in `tot(A₊)`: `(g ∘ f)(a) = Σ_{a = γ ≫ β} g(β) ∘ p(β)^* f(γ)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable def TotHom.comp {X Y Z : S.Tot} (f : S.TotHom X Y) (g : S.TotHom Y Z) :
    S.TotHom X Z := fun _ _ a ↦
  letI := Fintype.ofFinite (SemiSimplexCategory.Factorization a)
  ∑ x : SemiSimplexCategory.Factorization a, eqToHom (by rw [x.2]) ≫
    (S.pullComp x.1.2.1 x.1.2.2).hom.app _ ≫ (S.pull x.1.2.2).map (f _ _ x.1.2.1) ≫ g _ _ x.1.2.2

open scoped Classical in
/-- The identity of `tot(A₊)`: `p(Id)^* ≅ Id` at `a = Id`, zero elsewhere.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable def TotHom.id (X : S.Tot) : S.TotHom X X := fun n m a ↦
  if h : n = m then by
    subst h; exact if h' : a = 𝟙 _ then eqToHom (by rw [h']) ≫ (S.pullId n).hom.app _ else 0
  else 0

/-- The `Id_{Δ_n}`-component of a morphism of `tot(A₊)`, read in `A(n)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable def TotHom.idComponent {X Y : S.Tot} (f : S.TotHom X Y) (n : ℕ) :
    X.obj n ⟶ Y.obj n :=
  (S.pullId n).inv.app _ ≫ f n n (𝟙 _)

/-- The term `e^*K` in degree `q`: the family `n ↦ p(e_n)^* K^{q-n}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
def eStarObj (S : SimplicialFiberedSystem B) (K : CochainComplex B ℤ) (q : ℤ) : S.Tot :=
  ⟨fun n ↦ (S.pullBase n).obj (K.X (q - n))⟩

/-- The differential of `e^*K`: `d(Id_{Δ_n}) = (-1)^n p(e_n)^* d_K`, `d(δ_i) = (-1)^i` times the
structure isomorphism `p(δ_i)^* p(e_n)^* ≅ p(e_{n+1})^*` (`∂_i^* = (-1)^i d(∂_i)`, printed
page 89), and the higher `d(a)` zero.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
noncomputable def eStarD (S : SimplicialFiberedSystem B) (K : CochainComplex B ℤ) (q : ℤ) :
    S.TotHom (S.eStarObj K q) (S.eStarObj K (q + 1)) := fun n m a ↦
  (S.pullBaseComp a).hom.app _ ≫
    if m = n then ((-1 : ℤ) ^ n) • (S.pullBase m).map (K.d (q - n) (q + 1 - m))
    else if h : m = n + 1 then SemiSimplexCategory.faceSign (SemiSimplexCategory.homEquiv a) •
      (S.pullBase m).map (K.XIsoOfEq (by omega)).hom
    else 0

/-- `e^*` on morphisms, in degree `q`: `p(e_n)^*φ` at `a = Id_{Δ_n}`, zero elsewhere.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
noncomputable def eStarMap (S : SimplicialFiberedSystem B) {K L : CochainComplex B ℤ}
    (φ : K ⟶ L) (q : ℤ) : S.TotHom (S.eStarObj K q) (S.eStarObj L q) := fun n m a ↦
  (S.pullBaseComp a).hom.app _ ≫
    if h : m = n then (S.pullBase m).map (φ.f (q - n) ≫ (L.XIsoOfEq (by omega)).hom) else 0

variable (S) in
/-- The identities of 3.2.7–3.2.10 used without proof by BBD: `tot(A₊)` is a category, the
`Id`-components compose, `e^*K` is a complex and `e^*φ` a chain map.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
class IsCoherent : Prop where
  /-- Left unit law of the 3.2.7 composition. -/
  id_comp {X Y : S.Tot} (f : S.TotHom X Y) : (TotHom.id X).comp f = f
  /-- Right unit law of the 3.2.7 composition. -/
  comp_id {X Y : S.Tot} (f : S.TotHom X Y) : f.comp (TotHom.id Y) = f
  /-- Associativity of the 3.2.7 composition. -/
  assoc {W X Y Z : S.Tot} (f : S.TotHom W X) (g : S.TotHom X Y) (h : S.TotHom Y Z) :
    (f.comp g).comp h = f.comp (g.comp h)
  /-- The `Id`-component of the identity is the identity. -/
  idComponent_id (X : S.Tot) (n : ℕ) : (TotHom.id X).idComponent n = 𝟙 _
  /-- The `Id`-component of a composite is the composite of the `Id`-components. -/
  idComponent_comp {X Y Z : S.Tot} (f : S.TotHom X Y) (g : S.TotHom Y Z) (n : ℕ) :
    (f.comp g).idComponent n = f.idComponent n ≫ g.idComponent n
  /-- Composition is additive in the first variable. -/
  add_comp {X Y Z : S.Tot} (f f' : S.TotHom X Y) (g : S.TotHom Y Z) :
    (f + f').comp g = f.comp g + f'.comp g
  /-- Composition is additive in the second variable. -/
  comp_add {X Y Z : S.Tot} (f : S.TotHom X Y) (g g' : S.TotHom Y Z) :
    f.comp (g + g') = f.comp g + f.comp g'
  /-- `d² = 0` for `e^*K`. -/
  eStarD_comp (K : CochainComplex B ℤ) (q : ℤ) : (S.eStarD K q).comp (S.eStarD K (q + 1)) = 0
  /-- `e^*φ` commutes with the differentials. -/
  eStarMap_comm {K L : CochainComplex B ℤ} (φ : K ⟶ L) (q : ℤ) :
    (S.eStarMap φ q).comp (S.eStarD L q) = (S.eStarD K q).comp (S.eStarMap φ (q + 1))

variable [S.IsCoherent]

/-- `tot(A₊)` is a category.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable instance : Category S.Tot where
  Hom := S.TotHom
  id := TotHom.id
  comp := TotHom.comp
  id_comp := IsCoherent.id_comp
  comp_id := IsCoherent.comp_id
  assoc := IsCoherent.assoc

/-- `tot(A₊)` is additive (preadditive).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable instance : Preadditive S.Tot where
  homGroup X Y := inferInstanceAs (AddCommGroup (S.TotHom X Y))
  add_comp _ _ _ := IsCoherent.add_comp
  comp_add _ _ _ := IsCoherent.comp_add

variable (S) in
/-- The row functor `tot(A₊) ⥤ A(n)`: `X ↦ X_n`, `f ↦ f(Id_{Δ_n})`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
noncomputable def row (n : ℕ) : S.Tot ⥤ S.fiber n where
  obj X := X.obj n
  map f := TotHom.idComponent f n
  map_id X := IsCoherent.idComponent_id X n
  map_comp f g := IsCoherent.idComponent_comp f g n

/-- The row functors are additive.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
instance (n : ℕ) : (S.row n).Additive where
  map_add := Preadditive.comp_add _ _ _ _ _ _

variable (S) in
open ZeroObject in
/-- The embedding `A(n) → tot(A₊)`: `A` goes to the family with `A` in degree `n` and `0`
elsewhere, and `f : A ⟶ A'` to the morphism that is `p(Id)^* A ≅ A` followed by `f` at
`Id_{Δ_n}` and zero elsewhere (the identity of `tot(A₊)` followed by `f` in degree `n`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.7.
Catalogue: rt-con-total-category-tot. -/
noncomputable def single [∀ k, HasZeroObject (S.fiber k)] (n : ℕ) : S.fiber n ⥤ S.Tot where
  obj A := ⟨fun k ↦ if h : n = k then h ▸ A else 0⟩
  map {A A'} f := fun k m a ↦ TotHom.id _ k m a ≫
    if h : n = m then
      h ▸ (eqToHom (by dsimp only; rw [dif_pos rfl]) ≫ f ≫
        eqToHom (by dsimp only; rw [dif_pos rfl]))
    else 0
  map_id A := by
    funext k m a
    change _ = TotHom.id _ k m a
    by_cases h : n = m
    · subst h
      rw [dif_pos rfl]
      simp
    · rw [dif_neg h, comp_zero]
      exact (((isZero_zero _).of_iso (eqToIso (dif_neg h))).eq_of_tgt _ _).symm
  map_comp {A₁ A₂ A₃} f g := by
    have key : ∀ {X Y Z : S.Tot} (φ : ∀ k, X.obj k ⟶ Y.obj k) (ψ : ∀ k, Y.obj k ⟶ Z.obj k),
        TotHom.comp (fun k m a ↦ TotHom.id X k m a ≫ φ m) (fun k m a ↦ TotHom.id Y k m a ≫ ψ m) =
          fun k m a ↦ TotHom.id X k m a ≫ φ m ≫ ψ m := by
      intro X Y Z φ ψ
      have nat : ∀ {j m : ℕ} (β : ⦋j⦌ₛ ⟶ ⦋m⦌ₛ),
          (S.pull β).map (φ j) ≫ TotHom.id Y j m β = TotHom.id X j m β ≫ φ m := by
        intro j m β
        by_cases h : j = m
        · subst h
          by_cases hβ : β = 𝟙 _
          · subst hβ
            simp [TotHom.id]
          · simp [TotHom.id, hβ]
        · simp [TotHom.id, h]
      funext k m a
      rw [← congrFun (congrFun (congrFun (IsCoherent.id_comp (TotHom.id X)) k) m) a]
      simp only [TotHom.comp, Preadditive.sum_comp, Functor.map_comp, Category.assoc]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [reassoc_of% nat]
    refine Eq.trans ?_ (key _ _).symm
    funext k m a
    refine congrArg (_ ≫ ·) ?_
    by_cases h : n = m
    · subst h
      simp
    · simp [h]

variable (S)

/-- Quasi-isomorphisms of `C(tot A₊)`: every `f(Id_{Δ_n}) : K'^{n,*} → L'^{n,*}` is a
quasi-isomorphism (the shift `[n]` of 3.2.8 does not affect this).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
def quasiIso [∀ n, CategoryWithHomology (S.fiber n)] :
    MorphismProperty (CochainComplex S.Tot ℤ) := fun _ _ f ↦
  ∀ n, QuasiIso (((S.row n).mapHomologicalComplex _).map f)

/-- `C(tot A₊)⁺`: `K^{n,m} = (K^{n+m})_n` vanishes for `m < M`, uniformly in `n`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
def totPlus : ObjectProperty (CochainComplex S.Tot ℤ) := fun K ↦
  ∃ M : ℤ, ∀ (n : ℕ) (m : ℤ), m < M → IsZero ((K.X (n + m)).obj n)

/-- `K(tot A₊)⁺`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
def homotopyPlus : ObjectProperty (HomotopyCategory S.Tot (.up ℤ)) := fun K ↦ S.totPlus K.as

/-- `D(tot A₊)⁺`: `K(tot A₊)⁺` localised at the quasi-isomorphisms (the derived category of the
source, p. 94).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.15.
Catalogue: rt-def-quasi-isomorphisms-derived-category-d. -/
abbrev DerivedPlus [∀ n, CategoryWithHomology (S.fiber n)] :=
  (MorphismProperty.inverseImage (fun _ _ f ↦ ∀ n, HomotopyCategory.quasiIso _ _
    (((S.row n).mapHomotopyCategory _).map f)) S.homotopyPlus.ι).Localization

variable {S}

/-- The complex `e^*K` of `C(tot A₊)` for `K ∈ C(A(-1))`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
noncomputable def eStar (S : SimplicialFiberedSystem B) [S.IsCoherent]
    (K : CochainComplex B ℤ) : CochainComplex S.Tot ℤ :=
  CochainComplex.of (S.eStarObj K) (S.eStarD K) (IsCoherent.eStarD_comp K)

/-- The chain map `e^*φ : e^*K ⟶ e^*L` for `φ : K ⟶ L` in `C(A(-1))`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.10.
Catalogue: rt-con-cosimplicial-realization-functor-e-tot. -/
noncomputable def eStarHom (S : SimplicialFiberedSystem B) [S.IsCoherent]
    {K L : CochainComplex B ℤ} (φ : K ⟶ L) : S.eStar K ⟶ S.eStar L :=
  CochainComplex.ofHom (S.eStarMap φ) fun q ↦ by
    simp only [eStar, CochainComplex.of_d]
    exact IsCoherent.eStarMap_comm φ q

/-- `e^*K` lies in `C(tot A₊)⁺` when `K` is strictly bounded below by `M`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eStarPlus (S : SimplicialFiberedSystem B) [S.IsCoherent]
    (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M] : S.totPlus.FullSubcategory :=
  ⟨S.eStar K, M, fun n _ _ ↦ (S.pullBase n).map_isZero (K.isZero_of_isStrictlyGE M _ (by omega))⟩

/-- An `a`-arrow `p(a)^*X ⟶ Y` transported to `p(e_n)_# X ⟶ p(e_m)_# Y` (⸢direct image⸣).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def transfer {n m : ℕ} (a : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ) {X : S.fiber n} {Y : S.fiber m}
    (f : (S.pull a).obj X ⟶ Y) : (S.pushBase n).obj X ⟶ (S.pushBase m).obj Y :=
  (S.adj m).homEquiv _ _
    ((S.pullBaseComp a).inv.app _ ≫ (S.pull a).map ((S.adj n).counit.app X) ≫ f)

/-- The lower bound `M` of an object `K` of `C(tot A₊)⁺`: `K^{n,m} = 0` for `m < M`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def totPlusBound (K : S.totPlus.FullSubcategory) : ℤ :=
  K.property.choose

variable [HasFiniteBiproducts B]

/-- `(e_#K)^p = ⊕_{n+m=p} p(e_n)_# K^{n,m}`, over `n ≤ p - M` for the bound `M` of `K`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eSharpX (K : S.totPlus.FullSubcategory) (p : ℤ) : B :=
  ⨁ fun n : Fin ((p - totPlusBound K).toNat + 1) ↦ (S.pushBase n).obj ((K.obj.X p).obj n)

/-- The differential `d = Σ_a p_#(d(a))` of `e_#K`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eSharpD (K : S.totPlus.FullSubcategory) (p : ℤ) :
    eSharpX K p ⟶ eSharpX K (p + 1) :=
  biproduct.matrix fun n m ↦
    letI := Fintype.ofFinite (⦋(n : ℕ)⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ)
    ∑ a : ⦋(n : ℕ)⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ,
      transfer a ((show S.TotHom _ _ from K.obj.d p (p + 1)) _ _ a)

/-- `e_#` on morphisms, in degree `p`: the matrix `Σ_a p_#(f(a))`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eSharpMap {K L : S.totPlus.FullSubcategory} (f : K ⟶ L) (p : ℤ) :
    eSharpX K p ⟶ eSharpX L p :=
  biproduct.matrix fun n m ↦
    letI := Fintype.ofFinite (⦋(n : ℕ)⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ)
    ∑ a : ⦋(n : ℕ)⦌ₛ ⟶ ⦋(m : ℕ)⦌ₛ, transfer a ((show S.TotHom _ _ from f.hom.f p) _ _ a)

/-- See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eSharp (K : S.totPlus.FullSubcategory)
    (h : ∀ p, eSharpD K p ≫ eSharpD K (p + 1) = 0) : CochainComplex B ℤ :=
  CochainComplex.of (eSharpX K) (eSharpD K) h

/-- See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def eSharpHom {K L : S.totPlus.FullSubcategory} (f : K ⟶ L)
    (hK : ∀ p, eSharpD K p ≫ eSharpD K (p + 1) = 0)
    (hL : ∀ p, eSharpD L p ≫ eSharpD L (p + 1) = 0)
    (hf : ∀ p, eSharpMap f p ≫ eSharpD L p = eSharpD K p ≫ eSharpMap f (p + 1)) :
    eSharp K hK ⟶ eSharp L hL :=
  CochainComplex.ofHom (eSharpMap f) fun p ↦ by
    simp only [eSharp, CochainComplex.of_d]
    exact hf p

/-- The components `K^p → p(e_0)_# p(e_0)^* K^p ⊆ (e_#e^*K)^p` of `a : K → e_#e^*K` (3.2.11.1).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def unitApp (S : SimplicialFiberedSystem B) [S.IsCoherent]
    (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M] (p : ℤ) :
    K.X p ⟶ eSharpX (S.eStarPlus K M) p :=
  (S.adj 0).unit.app (K.X p) ≫
    (S.pushBase 0).map ((S.pullBase 0).map (K.XIsoOfEq (by rw [Nat.cast_zero, sub_zero])).hom) ≫
    biproduct.ι (fun n : Fin ((p - totPlusBound (S.eStarPlus K M)).toNat + 1) ↦
      (S.pushBase n).obj (((S.eStarPlus K M).obj.X p).obj n)) ⟨0, Nat.succ_pos _⟩

/-- See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 3.2.11.
Catalogue: rt-def-bounded-below-total-complexes-direct-image-functor-e. -/
noncomputable def unit (S : SimplicialFiberedSystem B) [S.IsCoherent]
    (K : CochainComplex B ℤ) (M : ℤ) [K.IsStrictlyGE M]
    (h : ∀ p, eSharpD (S.eStarPlus K M) p ≫ eSharpD (S.eStarPlus K M) (p + 1) = 0)
    (hcomm : ∀ p, unitApp S K M p ≫ eSharpD (S.eStarPlus K M) p =
      K.d p (p + 1) ≫ unitApp S K M (p + 1)) :
    K ⟶ eSharp (S.eStarPlus K M) h :=
  CochainComplex.ofHom (unitApp S K M) fun p ↦ by
    simp only [eSharp, CochainComplex.of_d]
    exact hcomm p

end SimplicialFiberedSystem
