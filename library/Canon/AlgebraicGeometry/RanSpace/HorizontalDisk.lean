import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra
import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk.Graph
import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Unique

/-!
# The factorization algebra of an affine D-scheme

Let `∇` be a flat connection along `X = Spec R` on an `R`-algebra `A`. A point over `S` of the
factorization space of `Spec A` consists of a finite set `x` of maps from the reduction of `S` to
`X` and of a horizontal section of `Spec A` over the formal completion of `X × S` along the graph of
`x`. Its algebra of functions is the commutative factorization algebra of `A`.

## Main definitions

* `ComplementaryLemmas.ArcPoint`: the points over `S` of the factorization space.
* `AlgebraicGeometry.FlatConnection.fact`: the factorization space.
-/

universe u

open CategoryTheory Opposite TensorProduct AlgebraicGeometry AlgebraicGeometry.Prestack
open AlgebraicGeometry.AffineScheme

noncomputable section

namespace ComplementaryLemmas

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]

/-- A point `x` over `S` of the Ran space of `X = Spec R` with a horizontal section of `Spec A` over
the formal completion of `X × S` along the graph of `x`.
See more: GLC II (Kac–Moody localization and the FLE), §B.4.2. -/
abbrev ArcPoint (nabla : Derivation k R R → A → A) (S : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ) :=
  Σ x : (ran (structureMap k R)).obj S,
    HorizontalSection nabla (functionsOn S.unop) (graphIdeal x)

namespace ArcPoint

variable {nabla : Derivation k R R → A → A} {S S' S'' : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ}

/-- Two sections agree on the intersection of their domains. -/
def Agree (t t' : ArcPoint nabla S) : Prop :=
  ∀ J (hJ : graphIdeal t.1 ≤ J.radical) (hJ' : graphIdeal t'.1 ≤ J.radical),
    t.2.toFun J hJ = t'.2.toFun J hJ'

theorem Agree.symm {t t' : ArcPoint nabla S} (h : Agree t t') : Agree t' t :=
  fun J hJ hJ' => (h J hJ' hJ).symm

theorem Agree.trans {t t' t'' : ArcPoint nabla S} (h : Agree t t') (h' : Agree t' t'')
    (e : t''.1.1 ⊆ t'.1.1) : Agree t t'' := fun J hJ hJ' =>
  have h₁ : graphIdeal t'.1 ≤ J.radical := (biInf_mono e).trans hJ'
  (h J hJ h₁).trans (h' J h₁ hJ')

theorem Agree.eq {t t' : ArcPoint nabla S} (h : Agree t t') (e : t.1 = t'.1) : t = t' := by
  obtain ⟨x, s⟩ := t
  obtain ⟨_, s'⟩ := t'
  obtain rfl : x = _ := e
  exact congrArg _ (HorizontalSection.ext (funext fun J => funext fun hJ => h J hJ hJ))

/-- The pullback of a point along a map of test schemes. -/
def map (g : S ⟶ S') (t : ArcPoint nabla S) : ArcPoint nabla S' :=
  ⟨(ran (structureMap k R)).map g t.1, t.2.map (functionsMap g.unop) (graphIdeal_le_comap g t.1)⟩

theorem map_id (t : ArcPoint nabla S) : t.map (𝟙 S) = t := by
  have e : (ran (structureMap k R)).map (𝟙 S) t.1 = t.1 := (ran (structureMap k R)).map_id_apply S _
  refine Agree.eq (fun J hJ hJ' => ?_) e
  exact t.2.toFun_map_of_eq_id (functionsMap_id _) (graphIdeal_le_comap (𝟙 S) t.1) hJ hJ'

theorem map_comp (g : S ⟶ S') (g' : S' ⟶ S'') (t : ArcPoint nabla S) :
    t.map (g ≫ g') = (t.map g).map g' := by
  have e : (ran (structureMap k R)).map (g ≫ g') t.1 = (ran (structureMap k R)).map g'
    ((ran (structureMap k R)).map g t.1) := (ran (structureMap k R)).map_comp_apply g g' _
  refine Agree.eq (fun J hJ hJ' => ?_) e
  exact t.2.toFun_map_of_eq_comp (functionsMap_comp _ _) (graphIdeal_le_comap g t.1)
    (graphIdeal_le_comap g' _) (graphIdeal_le_comap (g ≫ g') t.1) hJ hJ'

theorem Agree.map {t t' : ArcPoint nabla S} (h : Agree t t') (g : S ⟶ S') :
    Agree (t.map g) (t'.map g) := fun J _ _ =>
  congrArg (AlgHom.comp _) (h (J.comap _) _ _)

/-- The restriction of a point to a subset `x` of its support. -/
def restrict (t : ArcPoint nabla S) (x : (ran (structureMap k R)).obj S) (h : x.1 ⊆ t.1.1) :
    ArcPoint nabla S :=
  have hI : graphIdeal t.1 ≤ graphIdeal x := biInf_mono h
  ⟨x, { toFun J hJ := t.2.toFun J (hI.trans hJ)
        compatible hJ hJ' := t.2.compatible (hI.trans hJ) (hI.trans hJ')
        horizontal θ _ hJ hJ' := t.2.horizontal θ (hI.trans hJ) (hI.trans hJ') }⟩

theorem existsUnique_mul (t₁ t₂ : ArcPoint nabla S)
    (h : RanDisjoint (structureMap k R) t₁.1 t₂.1) :
    ∃! t : ArcPoint nabla S, t.1 = (ranUnion (structureMap k R)).app S (t₁.1, t₂.1) ∧
      Agree t t₁ ∧ Agree t t₂ := by
  obtain ⟨s, ⟨h₁, h₂⟩, hu⟩ := HorizontalSection.existsUnique_glue (graphIdeal_sup h)
    (graphIdeal_union t₁.1 t₂.1) t₁.2 t₂.2
  refine ⟨⟨_, s⟩, ⟨rfl, h₁, h₂⟩, ?_⟩
  rintro ⟨_, s'⟩ ⟨rfl, h₁, h₂⟩
  exact congrArg _ (hu s' ⟨h₁, h₂⟩)

/-- The section over a disjoint union with given restrictions to the two parts. -/
def mul (t₁ t₂ : ArcPoint nabla S) (h : RanDisjoint (structureMap k R) t₁.1 t₂.1) :
    ArcPoint nabla S :=
  (existsUnique_mul t₁ t₂ h).choose

section

variable {t₁ t₂ : ArcPoint nabla S} (h : RanDisjoint (structureMap k R) t₁.1 t₂.1)

theorem mul_fst : (mul t₁ t₂ h).1 = (ranUnion (structureMap k R)).app S (t₁.1, t₂.1) :=
  (existsUnique_mul t₁ t₂ h).choose_spec.1.1

theorem agree_mul_left : Agree (mul t₁ t₂ h) t₁ := (existsUnique_mul t₁ t₂ h).choose_spec.1.2.1

theorem agree_mul_right : Agree (mul t₁ t₂ h) t₂ := (existsUnique_mul t₁ t₂ h).choose_spec.1.2.2

theorem eq_mul {t : ArcPoint nabla S} (e : t.1 = (ranUnion (structureMap k R)).app S (t₁.1, t₂.1))
    (h₁ : Agree t t₁) (h₂ : Agree t t₂) : t = mul t₁ t₂ h :=
  (existsUnique_mul t₁ t₂ h).choose_spec.2 t ⟨e, h₁, h₂⟩

theorem subset_mul : t₁.1.1 ∪ t₂.1.1 ⊆ (mul t₁ t₂ h).1.1 := (congrArg Subtype.val (mul_fst h)).ge

end

theorem mul_assoc (t₁ t₂ t₃ : ArcPoint nabla S) (h₁₂ h h₂₃ h') :
    mul (mul t₁ t₂ h₁₂) t₃ h = mul t₁ (mul t₂ t₃ h₂₃) h' := by
  have e : (mul (mul t₁ t₂ h₁₂) t₃ h).1.1 = t₁.1.1 ∪ (t₂.1.1 ∪ t₃.1.1) := by
    rw [mul_fst, ← Set.union_assoc]
    exact congrArg (fun x : (ran (structureMap k R)).obj _ => x.1 ∪ t₃.1.1) (mul_fst h₁₂)
  have h₂ := (agree_mul_left h).trans (agree_mul_right h₁₂)
    (Set.subset_union_right.trans (subset_mul h₁₂))
  have hr : t₂.1.1 ∪ t₃.1.1 ⊆ (mul (mul t₁ t₂ h₁₂) t₃ h).1.1 := Set.subset_union_right.trans e.ge
  refine eq_mul h' (Subtype.ext (e.trans ?_)) ((agree_mul_left h).trans (agree_mul_left h₁₂)
    (Set.subset_union_left.trans (subset_mul h₁₂))) ?_
  · exact congrArg (fun x : (ran (structureMap k R)).obj _ => t₁.1.1 ∪ x.1) (mul_fst h₂₃).symm
  · rw [← eq_mul h₂₃ (t := restrict _ ((ranUnion (structureMap k R)).app _ (t₂.1, t₃.1)) hr) rfl
      (fun J _ hJ => h₂ J _ hJ) fun J _ hJ => agree_mul_right h J _ hJ]
    exact fun _ _ _ => rfl

end ArcPoint

end ComplementaryLemmas

namespace AlgebraicGeometry

open ComplementaryLemmas

variable {k R A : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  [Algebra k A] [IsScalarTower k R A]

/-- The commutative factorization algebra `Fact(A)` attached to the affine `D`-scheme `Spec A`
(connection `c`), given as the factorization space `Spec Fact(A)`: over a point `x` of the Ran space
it consists of the horizontal sections of `Spec A` over the formal completion of `X = Spec R` along
`x`, and over disjoint points it is the product.
Convention: the source also allows curves `X` that are not affine, and derived algebras `A`.
See more: GLC II (Kac–Moody localization and the FLE), §4.3.1–4.3.2 and §B.4.2.
Catalogue: rt-con-commutative-factorization-algebra-fact-attached-affine-d-sch. -/
def FlatConnection.fact (c : FlatConnection k R A) : FactorizationSpace (structureMap k R) where
  space :=
    { obj S := ArcPoint (fun θ => c θ) S
      map g := TypeCat.ofHom (ArcPoint.map g)
      map_id _ := ConcreteCategory.hom_ext _ _ ArcPoint.map_id
      map_comp g g' := ConcreteCategory.hom_ext _ _ (ArcPoint.map_comp g g') }
  toRan :=
    { app S := TypeCat.ofHom Sigma.fst
      naturality _ _ _ := rfl }
  fact :=
    { mul := ArcPoint.mul
      π_mul _ _ := ArcPoint.mul_fst
      mul_surjective t x y h e := by
        have e' : t.1 = (ranUnion (structureMap k R)).app _ (x, y) := e
        have hx : x.1 ⊆ t.1.1 := by
          rw [e']
          exact Set.subset_union_left
        have hy : y.1 ⊆ t.1.1 := by
          rw [e']
          exact Set.subset_union_right
        exact ⟨t.restrict x hx, t.restrict y hy, h, rfl, rfl,
          (ArcPoint.eq_mul (t₁ := t.restrict x hx) (t₂ := t.restrict y hy) h e (fun _ _ _ => rfl)
            fun _ _ _ => rfl).symm⟩
      mul_injective h h' e₁ e₂ e :=
        ⟨((ArcPoint.agree_mul_left h).symm.trans (e ▸ ArcPoint.agree_mul_left h')
          (e ▸ Set.subset_union_left.trans (ArcPoint.subset_mul h'))).eq e₁,
        ((ArcPoint.agree_mul_right h).symm.trans (e ▸ ArcPoint.agree_mul_right h')
          (e ▸ Set.subset_union_right.trans (ArcPoint.subset_mul h'))).eq e₂⟩
      map_mul g _ _ h h' := ArcPoint.eq_mul h'
        ((congrArg ((ran (structureMap k R)).map g) (ArcPoint.mul_fst h)).trans
          (NatTrans.naturality_apply (ranUnion (structureMap k R)) g _).symm)
        ((ArcPoint.agree_mul_left h).map g) ((ArcPoint.agree_mul_right h).map g)
      mul_comm _ _ h h' := ArcPoint.eq_mul h'
        ((ArcPoint.mul_fst h).trans (Subtype.ext (Set.union_comm _ _)))
        (ArcPoint.agree_mul_right h) (ArcPoint.agree_mul_left h)
      mul_assoc := ArcPoint.mul_assoc }

end AlgebraicGeometry
