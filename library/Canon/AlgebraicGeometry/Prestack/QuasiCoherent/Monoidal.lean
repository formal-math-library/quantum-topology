import Canon.AlgebraicGeometry.Prestack.QuasiCoherent
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Functoriality
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.FintypeCat

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace SSet

section Plumbing

/-- The product of two quasi-categories is a quasi-category (horns fill componentwise).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
instance quasicategory_tensor (X Y : SSet.{u}) [Quasicategory X] [Quasicategory Y] :
    Quasicategory (X ⊗ Y) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ₁, e₁⟩ := Quasicategory.hornFilling' (σ₀ ≫ fst X Y) h0 hn
    obtain ⟨σ₂, e₂⟩ := Quasicategory.hornFilling' (σ₀ ≫ snd X Y) h0 hn
    exact ⟨lift σ₁ σ₂, CartesianMonoidalCategory.hom_ext _ _
      (by simpa only [Category.assoc, lift_fst] using e₁)
      (by simpa only [Category.assoc, lift_snd] using e₂)⟩

end Plumbing

/-- The product `B × C` of two quasi-categories as an object of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCat.prod (B C : QCat.{u}) : QCat.{u} :=
  ⟨B.obj ⊗ C.obj, @quasicategory_tensor _ _ B.property C.property⟩

/-- The pairing `⟨f, g⟩ : A → B × C` of two 1-cells of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCat.lift {A B C : QCat.{u}} (f : A ⟶ B) (g : A ⟶ C) : A ⟶ QCat.prod B C :=
  ObjectProperty.homMk (CartesianMonoidalCategory.lift f.hom g.hom)

/-- The 2-cells `f ⟹ g` of Mathlib's homotopy 2-category of quasi-categories.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
abbrev QCat.Hom₂ {A B : QCat.{u}} (f g : A ⟶ B) : Type u :=
  @Quiver.Hom (A ⟶ B) (Bicategory.homCategory (B := QCat.{u}) A B).toQuiver f g

/-- The pairing `Fun(A, B) × Fun(A, C) → Fun(A, B × C)` of internal homs.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def ihomPair (A B C : SSet.{u}) : (ihom A).obj B ⊗ (ihom A).obj C ⟶ (ihom A).obj (B ⊗ C) :=
  MonoidalClosed.curry (CartesianMonoidalCategory.lift (MonoidalClosed.uncurry (fst _ _))
    (MonoidalClosed.uncurry (snd _ _)))

/-- The pairing functor `Hom(A, B) × Hom(A, C) → Hom(A, B × C)` of the hom-categories of
the homotopy 2-category of `QCat` (`hoFunctor` preserves products).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCat.pairFunctor (A B C : QCat.{u}) :
    (A ⟶[Cat] B).α × (A ⟶[Cat] C).α ⥤ (A ⟶[Cat] QCat.prod B C).α :=
  (Functor.LaxMonoidal.μ hoFunctor.{u} _ _).toFunctor ⋙
    (hoFunctor.map (ihomPair A.obj B.obj C.obj)).toFunctor

section Plumbing

/-- `ihomPair` sends the points of `f` and `g` to the point of `⟨f, g⟩`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
theorem ihomPair_point {A B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    (λ_ (𝟙_ SSet)).inv ≫ (MonoidalClosed.curry ((ρ_ A).hom ≫ f) ⊗ₘ
      MonoidalClosed.curry ((ρ_ A).hom ≫ g)) ≫ ihomPair A B C =
      MonoidalClosed.curry ((ρ_ A).hom ≫ CartesianMonoidalCategory.lift f g) := by
  rw [ihomPair, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  congr 1

/-- `hoFunctor` on objects respects composition.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
theorem hoFunctor_map_comp_obj {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (x : hoFunctor.obj X) :
    (hoFunctor.map (p ≫ q)).toFunctor.obj x =
      (hoFunctor.map q).toFunctor.obj ((hoFunctor.map p).toFunctor.obj x) := by
  rw [hoFunctor.map_comp]; rfl

/-- The product comparison of `hoFunctor` at the unit point.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
theorem hoFunctor_μ_ε (t : (𝟙_ Cat.{u, u} : Cat)) :
    (Functor.LaxMonoidal.μ hoFunctor.{u} (𝟙_ SSet) (𝟙_ SSet)).toFunctor.obj
      ((Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t,
        (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t) =
      (hoFunctor.map (λ_ (𝟙_ SSet)).inv).toFunctor.obj
        ((Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t) := by
  have h := congrArg (fun F : (𝟙_ Cat ⊗ hoFunctor.obj (𝟙_ SSet.{u}) : Cat) ⟶
      hoFunctor.obj (𝟙_ SSet.{u}) => F.toFunctor.obj
    (t, (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t))
    (Functor.LaxMonoidal.left_unitality hoFunctor.{u} (𝟙_ SSet))
  have h' : (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t =
      (hoFunctor.map (λ_ (𝟙_ SSet)).hom).toFunctor.obj
        ((Functor.LaxMonoidal.μ hoFunctor.{u} (𝟙_ SSet) (𝟙_ SSet)).toFunctor.obj
          ((Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t,
            (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj t)) := h
  conv_rhs => rw [h', ← hoFunctor_map_comp_obj, Iso.hom_inv_id, hoFunctor.map_id]
  rfl

/-- The pairing functor sends `(f, g)` to `⟨f, g⟩`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
theorem QCat.pairFunctor_obj {A B C : QCat.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    (QCat.pairFunctor A B C).obj
      (CatEnrichedOrdinary.homEquiv (C := QCat) f, CatEnrichedOrdinary.homEquiv (C := QCat) g) =
      CatEnrichedOrdinary.homEquiv (C := QCat) (QCat.lift f g) := by
  have e := congrArg (fun F : (hoFunctor.obj (𝟙_ SSet.{u}) ⊗ hoFunctor.obj (𝟙_ SSet.{u}) : Cat) ⟶
      hoFunctor.obj ((ihom A.obj).obj B.obj ⊗ (ihom A.obj).obj C.obj) => F.toFunctor.obj
    ((Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj ⟨⟨⟨⟩⟩⟩,
      (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj ⟨⟨⟨⟩⟩⟩))
    (Functor.LaxMonoidal.μ_natural hoFunctor.{u}
      (MonoidalClosed.curry ((ρ_ A.obj).hom ≫ f.hom))
      (MonoidalClosed.curry ((ρ_ A.obj).hom ≫ g.hom)))
  change (hoFunctor.map (ihomPair A.obj B.obj C.obj)).toFunctor.obj _ = _
  refine (congrArg _ e).trans ?_
  change (hoFunctor.map (ihomPair A.obj B.obj C.obj)).toFunctor.obj
    ((hoFunctor.map (MonoidalClosed.curry ((ρ_ A.obj).hom ≫ f.hom) ⊗ₘ
      MonoidalClosed.curry ((ρ_ A.obj).hom ≫ g.hom))).toFunctor.obj
      ((Functor.LaxMonoidal.μ hoFunctor.{u} (𝟙_ SSet) (𝟙_ SSet)).toFunctor.obj
        ((Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj ⟨⟨()⟩⟩,
          (Functor.LaxMonoidal.ε hoFunctor.{u}).toFunctor.obj ⟨⟨()⟩⟩))) = _
  erw [hoFunctor_μ_ε]
  rw [← hoFunctor_map_comp_obj, ← hoFunctor_map_comp_obj, ihomPair_point]
  rfl

end Plumbing

/-- The pairing `⟨α, β⟩ : ⟨f, g⟩ ⟹ ⟨f', g'⟩` of two 2-cells `α : f ⟹ f'`, `β : g ⟹ g'`
into a product, in the homotopy 2-category of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCat.pair₂ {A B C : QCat.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C} (α : QCat.Hom₂ f f')
    (β : QCat.Hom₂ g g') : QCat.Hom₂ (QCat.lift f g) (QCat.lift f' g') :=
  CatEnrichedOrdinary.Hom.mk (C := QCat.{u}) (eqToHom (QCat.pairFunctor_obj f g).symm ≫
    (QCat.pairFunctor A B C).map (X := (_, _)) (Y := (_, _))
      (CatEnrichedOrdinary.Hom.base (C := QCat.{u}) α,
        CatEnrichedOrdinary.Hom.base (C := QCat.{u}) β) ≫
    eqToHom (QCat.pairFunctor_obj f' g'))

end SSet

namespace AlgebraicGeometry

/-- A prestack `Z` is *disjoint-union-local* when `Maps(S₁ ⊔ S₂, Z) → Maps(S₁, Z) × Maps(S₂, Z)`
is a bijection for every disjoint union `S₁ ⊔ S₂` of affine schemes (any coproduct cofan).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, B.3.2.
Catalogue: rt-def-disjoint-union-local-prestacks. -/
def IsDisjointUnionLocal (Z : AffineScheme.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ ⦃S₁ S₂ : AffineScheme.{u}⦄ (c : BinaryCofan S₁ S₂), IsColimit c →
    Function.Bijective fun z : Z.obj (op c.pt) => (Z.map c.inl.op z, Z.map c.inr.op z)

/-- `PreStk^{disj-loc}`, the full subcategory of disjoint-union-local prestacks.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, B.3.2.
Catalogue: rt-def-disjoint-union-local-prestacks. -/
abbrev DisjointUnionLocalPrestack := ObjectProperty.FullSubcategory IsDisjointUnionLocal.{u}

namespace AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- The structure maps of the symmetric monoidal structure on `QCoh_{Sch^aff}` and
`QCoh*_{Sch^aff}` for the Cartesian product: `F₁ ⊠ F₂ = p₁^* F₁ ⊗ p₂^* F₂ ∈ QCoh(S₁ × S₂)`, for
the absolute product `S₁ × S₂` of `AffineScheme` (over `Spec ℤ`, not `×_k`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.1.2.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-qcoh-affine-schemes. -/
def affineBoxProduct (S₁ S₂ : AffineScheme.{u}) :
    (Q.modules S₁).cat.carrier ⊗ (Q.modules S₂).cat.carrier ⟶ (Q.modules (S₁ ⨯ S₂)).cat.carrier :=
  lift (fst _ _ ≫ Q.pullback prod.fst) (snd _ _ ≫ Q.pullback prod.snd) ≫
    (Q.monoidal (S₁ ⨯ S₂)).tensor

variable {Y₁ Y₂ Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The external product along a pair of maps `p₁ : Z → Y₁`, `p₂ : Z → Y₂` of prestacks,
`(F₁, F₂) ↦ p₁^* F₁ ⊗ p₂^* F₂ ∈ QCoh(Z)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.1.3.
Catalogue: rt-con-right-lax-symmetric-monoidal-structure-qcoh-prestacks. -/
def boxProductAlong (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂) : Q.qcoh Y₁ ⊗ Q.qcoh Y₂ ⟶ Q.qcoh Z :=
  lift (fst _ _ ≫ Q.pullbackPrestack p₁) (snd _ _ ≫ Q.pullbackPrestack p₂) ≫ Q.tensor Z

/-- The structure maps `QCoh(Y₁) × QCoh(Y₂) → QCoh(Y₁ × Y₂)`, `F₁ ⊠ F₂ = p₁^* F₁ ⊗ p₂^* F₂`, of
the right-lax symmetric monoidal structure on `QCoh*_PreStk` for the Cartesian product (unit
`O_pt`); they commute strictly with `f^*`. `Y₁ × Y₂` is the absolute product of prestacks on
classical affines (over `Spec ℤ`, not `×_k`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.1.3.
Catalogue: rt-con-right-lax-symmetric-monoidal-structure-qcoh-prestacks. -/
def boxProduct (Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    Q.qcoh Y₁ ⊗ Q.qcoh Y₂ ⟶ Q.qcoh (Y₁ ⨯ Y₂) :=
  Q.boxProductAlong prod.fst prod.snd

/-- The structure maps of the symmetric monoidal structure on `QCoh*_{Sch^aft}`:
`F ⊠ F' = p^* F ⊗ p'^* F' ∈ QCoh(c)`, taken along any fan `X ← c → X'` in `Sch^aft` (no limit
condition is imposed on `c`; this is `QCoh(X ×_k X')` when `c` is a product).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.5, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-functor-qcoh-sch-aft. -/
def boxProductSchAft {k : Type u} [Field k] {X X' : SchAft k} (c : BinaryFan X X') :
    Q.qcoh (Scheme.toPrestack.obj X.left) ⊗ Q.qcoh (Scheme.toPrestack.obj X'.left) ⟶
      Q.qcoh (Scheme.toPrestack.obj c.pt.left) :=
  Q.boxProductAlong (Scheme.toPrestack.map c.fst.left) (Scheme.toPrestack.map c.snd.left)

variable (k : Type u) [Field k] [∀ Y : AffineScheme.{u}ᵒᵖ ⥤ Type u, (Q.qcoh Y).Quasicategory]

variable {k} in
/-- `QCoh(X) × QCoh(X')` as a quasi-category.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
abbrev qcohPairQCat (X X' : SchAft k) : QCat.{u + 1} :=
  QCat.prod ((Q.qcohStarSchAftQCat k).obj (op X)) ((Q.qcohStarSchAftQCat k).obj (op X'))

variable {k} in
/-- The projection `QCoh(X) × QCoh(X') → QCoh(X)` as a 1-cell of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def qcohPairFst (X X' : SchAft k) :
    Q.qcohPairQCat X X' ⟶ (Q.qcohStarSchAftQCat k).obj (op X) :=
  ObjectProperty.homMk (fst _ _)

variable {k} in
/-- The projection `QCoh(X) × QCoh(X') → QCoh(X')` as a 1-cell of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def qcohPairSnd (X X' : SchAft k) :
    Q.qcohPairQCat X X' ⟶ (Q.qcohStarSchAftQCat k).obj (op X') :=
  ObjectProperty.homMk (snd _ _)

variable {k} in
/-- `⊠` along a fan `X ← c → X'` as a 1-cell `QCoh(X) × QCoh(X') → QCoh(c)` of `QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def boxProductSchAftQCat {X X' : SchAft k} (c : BinaryFan X X') :
    Q.qcohPairQCat X X' ⟶ (Q.qcohStarSchAftQCat k).obj (op c.pt) :=
  ObjectProperty.homMk (Q.boxProductSchAft c)

variable {Q k} in
/-- The transpose `(f_* F ⊠ f'_* F') |_g → F ⊠ F'` of the comparison under `g^* ⊣ g_*`,
`⊠` whiskered with the pair of counits `f^* f_* → 𝟙`, `f'^* f'_* → 𝟙`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCohSchAft.pushBoxTranspose (P : Q.QCohSchAft k) {X X' Z Z' : SchAft k} (f : X ⟶ Z)
    (f' : X' ⟶ Z') (c : BinaryFan X X') (d : BinaryFan Z Z') (g : c.pt ⟶ d.pt)
    (hg : g ≫ d.fst = c.fst ≫ f ∧ g ≫ d.snd = c.snd ≫ f') :
    QCat.Hom₂ ((QCat.lift (Q.qcohPairFst X X' ≫ P.right f.op) (Q.qcohPairSnd X X' ≫ P.right f'.op) ≫
      Q.boxProductSchAftQCat d) ≫ (Q.qcohStarSchAftQCat k).map g.op) (Q.boxProductSchAftQCat c) :=
  letI (A B : QCat.{u + 1}) : Category (A ⟶ B) := Bicategory.homCategory A B
  eqToHom (ObjectProperty.hom_ext _ (by
      have hcomp {Y Y' Y'' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (p : Y ⟶ Y') (q : Y' ⟶ Y'') :
          Q.pullbackPrestack q ≫ Q.pullbackPrestack p = Q.pullbackPrestack (p ≫ q) :=
        (Q.qcohFunctor.map_comp q.op p.op).symm
      have htensor {Y Y' : AffineScheme.{u}ᵒᵖ ⥤ Type u} (p : Y' ⟶ Y) :
          Q.tensor Y ≫ Q.pullbackPrestack p =
            lift (fst _ _ ≫ Q.pullbackPrestack p) (snd _ _ ≫ Q.pullbackPrestack p) ≫
              Q.tensor Y' :=
        NatTrans.ext <| funext fun _ => ConcreteCategory.ext_apply fun _ => Subtype.ext <|
          NatTrans.ext <| funext fun _ => by
            change _ ◁ _ ≫ lift _ _ ≫ _ = lift (_ ≫ _) (_ ≫ _) ≫ _
            exact comp_lift_assoc _ _ _ _
      have e₁ : Scheme.toPrestack.map g.left ≫ Scheme.toPrestack.map d.fst.left =
          Scheme.toPrestack.map c.fst.left ≫ Scheme.toPrestack.map f.left :=
        (Scheme.toPrestack.map_comp _ _).symm.trans ((congrArg
          (fun h : c.pt ⟶ Z => Scheme.toPrestack.map h.left) hg.1).trans
            (Scheme.toPrestack.map_comp _ _))
      have e₂ : Scheme.toPrestack.map g.left ≫ Scheme.toPrestack.map d.snd.left =
          Scheme.toPrestack.map c.snd.left ≫ Scheme.toPrestack.map f'.left :=
        (Scheme.toPrestack.map_comp _ _).symm.trans ((congrArg
          (fun h : c.pt ⟶ Z' => Scheme.toPrestack.map h.left) hg.2).trans
            (Scheme.toPrestack.map_comp _ _))
      have key {T : SSet.{u + 1}} (a : T ⟶ Q.qcoh (Scheme.toPrestack.obj Z.left))
          (b : T ⟶ Q.qcoh (Scheme.toPrestack.obj Z'.left)) :
          lift a b ≫ Q.boxProductSchAft d ≫ Q.pullbackPrestack (Scheme.toPrestack.map g.left) =
            lift (a ≫ Q.pullbackPrestack (Scheme.toPrestack.map f.left))
              (b ≫ Q.pullbackPrestack (Scheme.toPrestack.map f'.left)) ≫
                Q.boxProductSchAft c := by
        simp only [boxProductSchAft, boxProductAlong, Category.assoc, htensor, comp_lift_assoc,
          lift_fst_assoc, lift_snd_assoc, hcomp]
        erw [e₁, e₂]
        rfl
      exact key _ _)) ≫
    Bicategory.whiskerRight (QCat.pair₂
      (Bicategory.whiskerLeft (Q.qcohPairFst X X') (P.adj f.op).counit)
      (Bicategory.whiskerLeft (Q.qcohPairSnd X X') (P.adj f'.op).counit))
      (Q.boxProductSchAftQCat c) ≫
    eqToHom (ObjectProperty.hom_ext _ (by
      change lift (fst _ _ ≫ 𝟙 _) (snd _ _ ≫ 𝟙 _) ≫ _ = _
      simp only [Category.comp_id, lift_fst_snd]
      exact Category.id_comp _))

variable {Q k} in
/-- The comparison `f_* F ⊠ f'_* F' → g_*(F ⊠ F')` obtained by passing to adjoints, for
`f : X → Z`, `f' : X' → Z'` and `g : c → d` over them: the 2-cell whose transpose under
`g^* ⊣ g_*` is `⊠` whiskered with the pair of counits `f^* f_* → 𝟙`, `f'^* f'_* → 𝟙`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §6.3.6, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-qcoh-sch-aft-obtained-passing-a. -/
def QCohSchAft.pushBox (P : Q.QCohSchAft k) {X X' Z Z' : SchAft k} (f : X ⟶ Z) (f' : X' ⟶ Z')
    (c : BinaryFan X X') (d : BinaryFan Z Z') (g : c.pt ⟶ d.pt)
    (hg : g ≫ d.fst = c.fst ≫ f ∧ g ≫ d.snd = c.snd ≫ f') :
    QCat.Hom₂ (QCat.lift (Q.qcohPairFst X X' ≫ P.right f.op) (Q.qcohPairSnd X X' ≫ P.right f'.op) ≫
      Q.boxProductSchAftQCat d) (Q.boxProductSchAftQCat c ≫ P.right g.op) :=
  (P.adj g.op).homEquiv₂ (P.pushBoxTranspose f f' c d g hg)

end AffineQCoh

end AlgebraicGeometry

/-- The functor `Δ → Fin`, `⦋n⦌ ↦ {0, …, n}`, forgetting the order.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.1, unnumbered.
Catalogue: rt-con-power-objects-c-i-induced-simplicial-object. -/
def SimplexCategory.toFintypeCat : SimplexCategory ⥤ FintypeCat.{0} where
  obj n := FintypeCat.of (Fin (n.len + 1))
  map f := FintypeCat.homMk f.toOrderHom
  map_id _ := FintypeCat.hom_ext _ _ fun _ => rfl
  map_comp _ _ := FintypeCat.hom_ext _ _ fun _ => rfl

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The power functor `Finᵒᵖ → C`, `I ↦ c^I = ∏_I c`, of an object `c` of a category with finite
products: `Maps(c', c^I) = Maps(I, Maps(c', c))`, and `J → I` gives the projection `c^I → c^J`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.1, unnumbered.
Catalogue: rt-con-power-objects-c-i-induced-simplicial-object. -/
def Limits.powerFunctor [HasFiniteProducts C] (c : C) : FintypeCat.{w}ᵒᵖ ⥤ C where
  obj I := ∏ᶜ fun _ : (unop I).obj => c
  map f := Pi.map' (fun j => f.unop j) fun _ => 𝟙 c
  map_id _ := Pi.hom_ext _ _ fun _ => by
    simp only [Pi.map'_comp_π, Category.comp_id, Category.id_comp]
    rfl
  map_comp _ _ := Pi.hom_ext _ _ fun _ => by
    simp only [Pi.map'_comp_π, Category.comp_id, Category.assoc]
    rfl

/-- The simplicial object `Δᵒᵖ → C`, `⦋n⦌ ↦ c^{n+1}`, the power functor of `c` composed with
`Δ → Fin`; faces and degeneracies are the projections and diagonals.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.1, unnumbered.
Catalogue: rt-con-power-objects-c-i-induced-simplicial-object. -/
def SimplicialObject.power [HasFiniteProducts C] (c : C) : SimplicialObject C :=
  SimplexCategory.toFintypeCat.op ⋙ Limits.powerFunctor c

end CategoryTheory

end
