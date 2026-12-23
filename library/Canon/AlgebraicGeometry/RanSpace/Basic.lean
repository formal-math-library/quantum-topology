import Canon.AlgebraicGeometry.DModule.DeRhamStack
import Canon.AlgebraicTopology.SemiSimplicialObject.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.Data.Set.Finite.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Prestack

open AffineScheme

/-- The functor sending `T` to the type of non-empty finite subsets of `T`,
functorial by images.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §4.1.1, p. 31.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §0.4.3, p. 10.
See more: GLC II (Kac–Moody localization and the FLE), B.1.1, p. 256.
Catalogue: rt-def-ran-space. -/
def nonemptyFiniteSubsets : Type u ⥤ Type u where
  obj T := {s : Set T // s.Finite ∧ s.Nonempty}
  map f := TypeCat.ofHom fun s => ⟨f '' s.1, s.2.1.image f, s.2.2.image f⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Set.image_id s.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Set.image_comp g f s.1)

/-- The *union map* `(x, y) ↦ x ∪ y` on `P ⋙ nonemptyFiniteSubsets`, for any set-valued `P`: the
commutative non-unital semigroup structure of a Ran space.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.1.1, p. 21.
See more: GLC II (Kac–Moody localization and the FLE), B.1.5(i), p. 257.
Catalogue: rt-con-union-map-ran-space. -/
def finiteSubsetsUnion {C : Type*} [Category C] (P : C ⥤ Type u) :
    (P ⋙ nonemptyFiniteSubsets) ⊗ (P ⋙ nonemptyFiniteSubsets) ⟶ P ⋙ nonemptyFiniteSubsets where
  app S := TypeCat.ofHom fun q : (P ⋙ nonemptyFiniteSubsets).obj S ×
      (P ⋙ nonemptyFiniteSubsets).obj S =>
    ⟨q.1.1 ∪ q.2.1, q.1.2.1.union q.2.2.1, q.1.2.2.mono Set.subset_union_left⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (by exact (Set.image_union _ _ _).symm)

/-- The `I`-th power `S ↦ (I → P(S))` of a set-valued functor `P`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2. -/
def functorPow {C : Type*} [Category C] (P : C ⥤ Type u) (I : Type) : C ⥤ Type u where
  obj S := I → P.obj S
  map g := TypeCat.ofHom fun t i => P.map g (t i)
  map_id _ := by
    ext t i
    simp only [CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
  map_comp f g := by
    ext t i
    simp only [Functor.map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk]

/-- The map `P^I → P ⋙ nonemptyFiniteSubsets`, `t ↦ {t i | i ∈ I}` (the range of the
tuple), for `I` finite and non-empty; at `P = Maps_B(-, X)` this is the map `Δ_I : X^I → Ran X`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2. -/
def functorPowToFiniteSubsets {C : Type*} [Category C] (P : C ⥤ Type u) (I : Type) [Finite I]
    [Nonempty I] : functorPow P I ⟶ P ⋙ nonemptyFiniteSubsets where
  app S := TypeCat.ofHom fun t => ⟨Set.range t, Set.finite_range t, Set.range_nonempty t⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (by
    change Set.range (fun i => P.map g (t i)) = P.map g '' Set.range t
    exact Set.range_comp' _ _)

/-- The test objects over `B`, affine schemes `S` with `σ : S ⟶ B`.
See more: GLC II (Kac–Moody localization and the FLE), B.1.1, p. 256.
Catalogue: rt-def-ran-space. -/
abbrev AffineOver (B : Scheme.{u}) : Type (u + 1) :=
  CostructuredArrow forgetToScheme B

variable {X B : Scheme.{u}}

/-- The reduced points over `B`, `(S, σ) ↦ {a : S_red → X | a ≫ p = (S_red ↪ S) ≫ σ}`,
i.e. `Maps_B(S, X_dR)`.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §4.1.1, p. 31.
See more: GLC II (Kac–Moody localization and the FLE), B.1.1, p. 256.
Catalogue: rt-def-ran-space. -/
def redPointsOver (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Type u where
  obj S := {a : forgetToScheme.obj (reduction.obj S.unop.left) ⟶ X //
    a ≫ p = forgetToScheme.map (fromReduction.app S.unop.left) ≫ S.unop.hom}
  map g := TypeCat.ofHom fun a => ⟨forgetToScheme.map (reduction.map g.unop.left) ≫ a.1, by
    rw [Category.assoc, a.2, ← Category.assoc, ← Functor.map_comp,
      fromReduction.naturality g.unop.left, Functor.map_comp, Category.assoc, Functor.id_map,
      CostructuredArrow.w]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change forgetToScheme.map (reduction.map (𝟙 _)) ≫ a.1 = a.1
    rw [reduction.map_id, forgetToScheme.map_id, Category.id_comp])
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change forgetToScheme.map (reduction.map (g.unop.left ≫ f.unop.left)) ≫ a.1 =
      forgetToScheme.map (reduction.map g.unop.left) ≫
        forgetToScheme.map (reduction.map f.unop.left) ≫ a.1
    rw [reduction.map_comp, forgetToScheme.map_comp, Category.assoc])

/-- The points over `B`, `(S, σ) ↦ {a : S → X | a ≫ p = σ}`, i.e. `Maps_B(S, X)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
See more: Gaitsgory, The contractibility of the space of rational maps, Remark 1.7.7, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def pointsOver (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Type u where
  obj S := {a : forgetToScheme.obj S.unop.left ⟶ X // a ≫ p = S.unop.hom}
  map g := TypeCat.ofHom fun a => ⟨forgetToScheme.map g.unop.left ≫ a.1, by
    rw [Category.assoc, a.2, CostructuredArrow.w]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change forgetToScheme.map (𝟙 _) ≫ a.1 = a.1
    rw [forgetToScheme.map_id, Category.id_comp])
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (by
    change forgetToScheme.map (g.unop.left ≫ f.unop.left) ≫ a.1 =
      forgetToScheme.map g.unop.left ≫ forgetToScheme.map f.unop.left ≫ a.1
    rw [forgetToScheme.map_comp, Category.assoc])

/-- The *Ran space* `Ran(X)` of `p : X ⟶ B`: its value on an affine `S` over `B` is the set of
non-empty finite subsets of `Maps_B(S, X_dR) = {a : S_red → X | a ≫ p = (S_red ↪ S) ≫ σ}`,
functorial by images.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §4.1.1, p. 31.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §0.4.3, p. 10.
See more: GLC II (Kac–Moody localization and the FLE), B.1.1, p. 256.
Catalogue: rt-def-ran-space. -/
def ran (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  redPointsOver p ⋙ nonemptyFiniteSubsets

/-- The *Ran space* `Ran X = colim_{(fSet)^op} X^I` of `p : X ⟶ B`, without the de Rham step:
on `(S, σ)` it is the set of nonempty finite subsets of `Maps_B(S, X)`, functorial by
images. It agrees with the de Rham `ran p` on reduced `S`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
See more: Gaitsgory, The contractibility of the space of rational maps, Remark 1.7.7, p. 19.
Catalogue: rt-con-ran-space-2, rt-con-ran-space, rt-con-space-rational-maps-maps-rat-ran-x. -/
def ranPoints (p : X ⟶ B) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  pointsOver p ⋙ nonemptyFiniteSubsets

/-- The power `X^I` of `p : X ⟶ B` over `B` (the fibre product of `I` copies of `X` over `B`),
`(S, σ) ↦ (I → Maps_B(S, X))`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2. -/
def pointsOverPow (p : X ⟶ B) (I : Type) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  functorPow (pointsOver p) I

/-- The de Rham power `(X^I)_dR` of `p : X ⟶ B` over `B`,
`(S, σ) ↦ (I → Maps_B(S, X_dR)) = (I → {a : S_red → X | a ≫ p = (S_red ↪ S) ≫ σ})`.
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §4.1.1, p. 31.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2, rt-def-ran-space. -/
def redPointsOverPow (p : X ⟶ B) (I : Type) : (AffineOver B)ᵒᵖ ⥤ Type u :=
  functorPow (redPointsOver p) I

/-- The map `Δ_I : X^I → Ran X` for a finite non-empty set `I`, sending a tuple of points to the
set of its entries (its range).
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2. -/
def powToRanPoints (p : X ⟶ B) (I : Type) [Finite I] [Nonempty I] :
    pointsOverPow p I ⟶ ranPoints p :=
  functorPowToFiniteSubsets (pointsOver p) I

/-- The de Rham map `Δ_I : (X^I)_dR → Ran X` into the de Rham Ran space, for a finite non-empty
set `I`, sending a tuple of points to the set of its entries (its range).
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §4.1.1, p. 31.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.2.3, p. 12.
Catalogue: rt-con-ran-space-2, rt-def-ran-space. -/
def powToRan (p : X ⟶ B) (I : Type) [Finite I] [Nonempty I] : redPointsOverPow p I ⟶ ran p :=
  functorPowToFiniteSubsets (redPointsOver p) I

/-- The *union map* `union : Ran X × Ran X → Ran X` of the Ran space (the product is over `B`).
See more: GLC II (Kac–Moody localization and the FLE), B.1.5(i), p. 257.
See more: Gaitsgory, The contractibility of the space of rational maps, §2.1.1, p. 21.
Catalogue: rt-con-union-map-ran-space. -/
def ranUnion (p : X ⟶ B) : ran p ⊗ ran p ⟶ ran p :=
  finiteSubsetsUnion (redPointsOver p)

/-- The *union map* `unionRan : Ran X × Ran X → Ran X` of the Ran space `colim X^I` without the de
Rham step (the product is over `B`).
See more: Gaitsgory, The contractibility of the space of rational maps, §2.1.1, p. 21.
Catalogue: rt-con-union-map-ran-space. -/
def ranPointsUnion (p : X ⟶ B) : ranPoints p ⊗ ranPoints p ⟶ ranPoints p :=
  finiteSubsetsUnion (pointsOver p)

/-- `Ran⊆`, the sub-prestack of `Ran X × Ran X` of the pairs `(x ⊆ y)`.
See more: GLC IV (ambidexterity), §B.3.6, unnumbered, p. 54.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
def ranSubset (p : X ⟶ B) : Subfunctor (ran p ⊗ ran p) where
  obj _ := {q | q.1.1 ⊆ q.2.1}
  map _ _ hq := Set.image_mono hq

/-- The *diagonal map* `diag : Ran → Ran⊆`, `x ↦ (x ⊆ x)`.
See more: GLC IV (ambidexterity), §B.3.6, unnumbered, p. 54.
Catalogue: rt-con-diagonal-map-diag-ran-ran-base-change-squares-jet-spaces. -/
def ranDiag (p : X ⟶ B) : ran p ⟶ (ranSubset p).toFunctor where
  app _ := TypeCat.ofHom fun x => ⟨(x, x), fun _ h => h⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The graph `S → S ×_B X` of a point `a : S → X` over `B`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ranGraph {p : X ⟶ B} {S : AffineOver B} (a : (pointsOver p).obj (op S)) :
    forgetToScheme.obj S.left ⟶ pullback S.hom p :=
  pullback.lift (𝟙 _) a.1 (by rw [Category.id_comp, a.2])

/-- The domain `U_x = (S ×_B X) − Γ_x` of regularity of a rational map with poles at
`x ∈ Ran X(S, σ)`: the complement of the closure of the union of the graphs of the
points of `x`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ratDomain {p : X ⟶ B} {S : AffineOver B} (x : (ranPoints p).obj (op S)) :
    (pullback S.hom p).Opens :=
  ⟨(closure (⋃ a ∈ x.1, Set.range (ranGraph a)))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The base change `g ×_B id : S' ×_B X → S ×_B X` of a map `g : S' ⟶ S` over `B`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ranBaseChange (p : X ⟶ B) {S S' : AffineOver B} (g : S' ⟶ S) :
    pullback S'.hom p ⟶ pullback S.hom p :=
  pullback.map _ _ _ _ (forgetToScheme.map g.left) (𝟙 X) (𝟙 B)
    (by rw [Category.comp_id, CostructuredArrow.w]) (by rw [Category.comp_id, Category.id_comp])

/-- The `(S, σ)`-points `(x, f)` of `Maps(X, Y)^rat_{Ran X}`: `x ∈ Ran X(S, σ)` and a
morphism `f : U_x → Y` over `B`.
See more: Gaitsgory, The contractibility of the space of rational maps, Remark 1.7.7, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
abbrev RatPoint (p : X ⟶ B) (Y : Over B) (S : AffineOver B) : Type u :=
  Σ x : (ranPoints p).obj (op S), {f : (ratDomain x).toScheme ⟶ Y.left //
    f ≫ Y.hom = (ratDomain x).ι ≫ pullback.fst S.hom p ≫ S.hom}

/-- The restriction `(x, f) ↦ (g^*x, f ∘ (g ×_B id))` along `g : S' ⟶ S`. For separated
`p` the graphs are closed and pull back into graphs, so `U_{g^*x} ⊆ (g ×_B id)⁻¹ U_x`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ratRestrict (p : X ⟶ B) [IsSeparated p] (Y : Over B) {S S' : AffineOver B} (g : S' ⟶ S)
    (m : RatPoint p Y S) : RatPoint p Y S' :=
  ⟨(ranPoints p).map g.op m.1,
    ⟨(ranBaseChange p g).resLE (ratDomain m.1) _ (by
        have hcl : ∀ {T : AffineOver B} (a : (pointsOver p).obj (op T)),
            IsClosed (Set.range (ranGraph a)) := fun a => by
          have : IsClosedImmersion (ranGraph a ≫ pullback.fst _ p) := by
            rw [show ranGraph a ≫ pullback.fst _ p = 𝟙 _ from pullback.lift_fst _ _ _]
            infer_instance
          have := IsClosedImmersion.of_comp (ranGraph a) (pullback.fst _ p)
          exact (ranGraph a).isClosedEmbedding.isClosed_range
        intro q hq hmem
        apply hq
        rw [(m.1.2.1.isClosed_biUnion fun a _ => hcl a).closure_eq] at hmem
        obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.1 hmem
        let a' : (pointsOver p).obj (op S') := (pointsOver p).map g.op a
        have hb1 : ranBaseChange p g ≫ pullback.fst S.hom p =
            pullback.fst S'.hom p ≫ forgetToScheme.map g.left := pullback.lift_fst _ _ _
        have hb2 : ranBaseChange p g ≫ pullback.snd S.hom p = pullback.snd S'.hom p ≫ 𝟙 X :=
          pullback.lift_snd _ _ _
        have hg1 : ranGraph a ≫ pullback.fst S.hom p = 𝟙 _ := pullback.lift_fst _ _ _
        have hg2 : ranGraph a ≫ pullback.snd S.hom p = a.1 := pullback.lift_snd _ _ _
        have hg1' : ranGraph a' ≫ pullback.fst S'.hom p = 𝟙 _ := pullback.lift_fst _ _ _
        have hg2' : ranGraph a' ≫ pullback.snd S'.hom p = forgetToScheme.map g.left ≫ a.1 :=
          pullback.lift_snd _ _ _
        have c := pullback.condition (f := ranBaseChange p g) (g := ranGraph a)
        have c1 := c =≫ pullback.fst S.hom p
        have c2 := c =≫ pullback.snd S.hom p
        simp only [Category.assoc, hb1, hg1, Category.comp_id] at c1
        simp only [Category.assoc, hb2, hg2, Category.comp_id] at c2
        have e : pullback.fst (ranBaseChange p g) (ranGraph a) =
            (pullback.fst _ _ ≫ pullback.fst S'.hom p) ≫ ranGraph a' := by
          apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, hg1', Category.comp_id]
          · rw [Category.assoc, Category.assoc, hg2', c2, ← reassoc_of% c1]
        have hq' : q ∈ Set.range (pullback.fst (ranBaseChange p g) (ranGraph a)) := by
          rw [Scheme.Pullback.range_fst]; exact hqa
        rw [e] at hq'
        obtain ⟨z, rfl⟩ := hq'
        exact subset_closure (Set.mem_biUnion (Set.mem_image_of_mem _ ha)
          ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩)) ≫ m.2.1, by
      rw [Category.assoc, m.2.2]
      erw [Scheme.Hom.resLE_comp_ι_assoc]
      rw [reassoc_of% (show ranBaseChange p g ≫ pullback.fst S.hom p =
        pullback.fst S'.hom p ≫ forgetToScheme.map g.left from pullback.lift_fst _ _ _),
        CostructuredArrow.w]⟩⟩

/-- The *space of rational maps* `Maps(X, Y)^rat_{Ran X}` for separated `p : X ⟶ B` and `Y` over
`B`: the `(S, σ)`-points are the pairs `(x, f)` of `x ∈ Ran X(S, σ)` (non-de-Rham Ran) and
`f : U_x → Y` over `B`, restricted along `g` by `f ∘ (g ×_B id)`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
See more: Gaitsgory, The contractibility of the space of rational maps, Remark 1.7.7, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ratMaps (p : X ⟶ B) [IsSeparated p] (Y : Over B) : (AffineOver B)ᵒᵖ ⥤ Type u where
  obj S := RatPoint p Y S.unop
  map g := TypeCat.ofHom (ratRestrict p Y g.unop)
  map_id S := ConcreteCategory.hom_ext _ _ fun m => by
    have key : ∀ {T T' : AffineOver B} (φ₁ φ₂ : pullback T'.hom p ⟶ pullback T.hom p)
          (hφ : φ₁ = φ₂) (V : (pullback T.hom p).Opens) (f : V.toScheme ⟶ Y.left)
          (x₁ x₂ : (ranPoints p).obj (op T')) (hx : x₁ = x₂)
          (C₁ : (ratDomain x₁).toScheme ⟶ V.toScheme) (C₂ : (ratDomain x₂).toScheme ⟶ V.toScheme)
          (h₁ : C₁ ≫ V.ι = (ratDomain x₁).ι ≫ φ₁) (h₂ : C₂ ≫ V.ι = (ratDomain x₂).ι ≫ φ₂)
          (f₁ f₂) (hf₁ : C₁ ≫ f = f₁) (hf₂ : C₂ ≫ f = f₂) (hh₁ hh₂),
          (⟨x₁, ⟨f₁, hh₁⟩⟩ : RatPoint p Y T') = ⟨x₂, ⟨f₂, hh₂⟩⟩ := by
        rintro T T' φ _ rfl V f x _ rfl C₁ C₂ h₁ h₂ _ _ rfl rfl _ _
        congr 2
        rw [(cancel_mono V.ι).1 (h₁.trans h₂.symm)]
    change ratRestrict p Y (𝟙 S.unop) m = m
    have hbc : ranBaseChange p (𝟙 S.unop) = 𝟙 _ :=
      pullback.hom_ext
        (by simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
          pullback.map_id, Category.id_comp])
        (by simp only [ranBaseChange, CostructuredArrow.id_left, CategoryTheory.Functor.map_id,
          pullback.map_id, Category.id_comp])
    exact key (ranBaseChange p (𝟙 S.unop)) (𝟙 _) hbc _ m.2.1 _ m.1
      (by simp only [ranPoints, op_unop, Functor.comp_obj, op_id, Functor.comp_map,
        CategoryTheory.Functor.map_id]; rfl) _
      (𝟙 _) (Scheme.Hom.resLE_comp_ι _ _) ((Category.id_comp _).trans (Category.comp_id _).symm)
      _ _ rfl (Category.id_comp _) _ _
  map_comp {S₁ S₂ S₃} f g := ConcreteCategory.hom_ext _ _ fun m => by
    have key : ∀ {T T' : AffineOver B} (φ₁ φ₂ : pullback T'.hom p ⟶ pullback T.hom p)
          (hφ : φ₁ = φ₂) (V : (pullback T.hom p).Opens) (f : V.toScheme ⟶ Y.left)
          (x₁ x₂ : (ranPoints p).obj (op T')) (hx : x₁ = x₂)
          (C₁ : (ratDomain x₁).toScheme ⟶ V.toScheme) (C₂ : (ratDomain x₂).toScheme ⟶ V.toScheme)
          (h₁ : C₁ ≫ V.ι = (ratDomain x₁).ι ≫ φ₁) (h₂ : C₂ ≫ V.ι = (ratDomain x₂).ι ≫ φ₂)
          (f₁ f₂) (hf₁ : C₁ ≫ f = f₁) (hf₂ : C₂ ≫ f = f₂) (hh₁ hh₂),
          (⟨x₁, ⟨f₁, hh₁⟩⟩ : RatPoint p Y T') = ⟨x₂, ⟨f₂, hh₂⟩⟩ := by
        rintro T T' φ _ rfl V f x _ rfl C₁ C₂ h₁ h₂ _ _ rfl rfl _ _
        congr 2
        rw [(cancel_mono V.ι).1 (h₁.trans h₂.symm)]
    change ratRestrict p Y (g.unop ≫ f.unop) m =
      ratRestrict p Y g.unop (ratRestrict p Y f.unop m)
    have hbc : ranBaseChange p g.unop ≫ ranBaseChange p f.unop =
        ranBaseChange p (g.unop ≫ f.unop) := by
      have e1 : ∀ {T T' : AffineOver B} (h : T' ⟶ T), ranBaseChange p h ≫ pullback.fst T.hom p =
          pullback.fst T'.hom p ≫ forgetToScheme.map h.left := fun h => pullback.lift_fst _ _ _
      have e2 : ∀ {T T' : AffineOver B} (h : T' ⟶ T),
          ranBaseChange p h ≫ pullback.snd T.hom p = pullback.snd T'.hom p := fun h =>
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      apply pullback.hom_ext
      · rw [Category.assoc, e1, reassoc_of% (e1 g.unop), e1, ← forgetToScheme.map_comp]
        rfl
      · rw [Category.assoc, e2, e2, e2]
    exact key (ranBaseChange p (g.unop ≫ f.unop)) _ hbc.symm _ m.2.1 _ _
      (by simp only [ranPoints, op_unop, Functor.comp_obj, op_comp, Quiver.Hom.op_unop,
        Functor.comp_map, Functor.map_comp]; rfl)
      _ _ (Scheme.Hom.resLE_comp_ι _ _) (Scheme.Hom.resLE_comp_ι _ _)
      _ _ rfl (Scheme.Hom.resLE_comp_resLE_assoc ..).symm _ _

/-- The map `f : Maps(X, Y)^rat_{Ran X} → Ran X`, `(x, f) ↦ x`.
See more: Gaitsgory, The contractibility of the space of rational maps, §1.7.6, p. 19.
Catalogue: rt-con-space-rational-maps-maps-rat-ran-x. -/
def ratToRan (p : X ⟶ B) [IsSeparated p] (Y : Over B) : ratMaps p Y ⟶ ranPoints p where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl

/-- The *unital structure* on `Maps(X, Y)^rat_{Ran X}`: the action of the semigroup `Ran X` by
enlarging the locus of irregularity, `(y, (x, f)) ↦ (y ∪ x, f|_{U_{y ∪ x}})`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.6.2, p. 8.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
def ratAct (p : X ⟶ B) [IsSeparated p] (Y : Over B) :
    ranPoints p ⊗ ratMaps p Y ⟶ ratMaps p Y where
  app S := TypeCat.ofHom fun q : (ranPoints p).obj S × RatPoint p Y S.unop =>
    ⟨(ranPointsUnion p).app S (q.1, q.2.1),
      ⟨(pullback S.unop.hom p).homOfLE (SetLike.coe_subset_coe.1 (Set.compl_subset_compl.2
          (closure_mono (Set.biUnion_subset_biUnion_left Set.subset_union_right)))) ≫ q.2.2.1,
        by rw [Category.assoc, q.2.2.2, Scheme.homOfLE_ι_assoc]⟩⟩
  naturality S S' g := ConcreteCategory.hom_ext _ _ fun q => by
    have key : ∀ {T T' : AffineOver B} (φ₁ φ₂ : pullback T'.hom p ⟶ pullback T.hom p)
          (hφ : φ₁ = φ₂) (V : (pullback T.hom p).Opens) (f : V.toScheme ⟶ Y.left)
          (x₁ x₂ : (ranPoints p).obj (op T')) (hx : x₁ = x₂)
          (C₁ : (ratDomain x₁).toScheme ⟶ V.toScheme) (C₂ : (ratDomain x₂).toScheme ⟶ V.toScheme)
          (h₁ : C₁ ≫ V.ι = (ratDomain x₁).ι ≫ φ₁) (h₂ : C₂ ≫ V.ι = (ratDomain x₂).ι ≫ φ₂)
          (f₁ f₂) (hf₁ : C₁ ≫ f = f₁) (hf₂ : C₂ ≫ f = f₂) (hh₁ hh₂),
          (⟨x₁, ⟨f₁, hh₁⟩⟩ : RatPoint p Y T') = ⟨x₂, ⟨f₂, hh₂⟩⟩ := by
        rintro T T' φ _ rfl V f x _ rfl C₁ C₂ h₁ h₂ _ _ rfl rfl _ _
        congr 2
        rw [(cancel_mono V.ι).1 (h₁.trans h₂.symm)]
    exact key (ranBaseChange p g.unop) _ rfl _ q.2.2.1 _ _
      (by exact Subtype.ext (Set.image_union _ _ _).symm) _ _
      (Scheme.Hom.resLE_comp_ι _ _) (Scheme.Hom.resLE_comp_ι _ _) _ _
      (Scheme.Hom.map_resLE_assoc ..).symm (Scheme.Hom.resLE_map_assoc ..).symm _ _

/-- The laws characterising the *unital structure* on `Maps(X, Y)^rat_{Ran X}`: an action of
`Ran X` whose pole set of `y · (x, f)` is `y ∪ x` and whose map agrees with `f` where both are
defined.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.6.2, p. 8.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
structure ratMaps.UnitalStructure (p : X ⟶ B) [IsSeparated p] (Y : Over B) where
  /-- The action `Ran X × Maps(X, Y)^rat_{Ran X} → Maps(X, Y)^rat_{Ran X}`. -/
  act : ranPoints p ⊗ ratMaps p Y ⟶ ratMaps p Y
  /-- The pole set of `y · (x, f)` is `y ∪ x`. -/
  fst_act (S : AffineOver B) (y : (ranPoints p).obj (op S)) (m : RatPoint p Y S) :
    (act.app (op S) (y, m)).1 = (ranPointsUnion p).app (op S) (y, m.1)
  /-- The map of `y · (x, f)` agrees with `f` on `U_{y · (x, f)} ∩ U_x`. -/
  act_agree (S : AffineOver B) (y : (ranPoints p).obj (op S)) (m : RatPoint p Y S) :
    (pullback S.hom p).homOfLE (inf_le_left (b := ratDomain m.1)) ≫
        (act.app (op S) (y, m)).2.1 =
      (pullback S.hom p).homOfLE inf_le_right ≫ m.2.1

/-- The unital structure of `Maps(X, Y)^rat_{Ran X}`, given by `ratAct`.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.6.2, p. 8.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
def ratUnital (p : X ⟶ B) [IsSeparated p] (Y : Over B) : ratMaps.UnitalStructure p Y where
  act := ratAct p Y
  fst_act _ _ _ := rfl
  act_agree _ _ _ := Scheme.homOfLE_homOfLE_assoc _ _ _ _

/-- The face map of the bar construction along an injection `e : [n] ↪ [m]`,
`(g_1, …, g_m; (x, f)) ↦ (h_1, …, h_n; (T ∪ x, f|_{U_{T ∪ x}}))`. Here `h_k` is the union
(`ranPointsUnion`) of the `g_j` over the gap `e(k - 1) < j ≤ e(k)` of `e`, and the union `T` of
the `g_j` with `j > e(n)` acts on `(x, f)` as in `ratAct` (`T = ∅` acts trivially).
See more: Gaitsgory, The contractibility of the space of rational maps, §0.6.2, p. 8.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
def ratBarFace (p : X ⟶ B) [IsSeparated p] (Y : Over B) {n m : ℕ}
    (e : Fin (n + 1) ↪o Fin (m + 1)) (S : (AffineOver B)ᵒᵖ)
    (q : (Fin m → (ranPoints p).obj S) × RatPoint p Y S.unop) :
    (Fin n → (ranPoints p).obj S) × RatPoint p Y S.unop :=
  (fun k => ⟨⋃ j ∈ {j : Fin m | (e k.castSucc : ℕ) ≤ j ∧ (j : ℕ) < e k.succ}, (q.1 j).1,
      (Set.toFinite _).biUnion fun j _ => (q.1 j).2.1, by
        have h1 : (e k.castSucc : ℕ) < e k.succ := e.strictMono k.castSucc_lt_succ
        have h2 : (e k.succ : ℕ) ≤ m := (e k.succ).is_le
        exact Set.nonempty_biUnion.2
          ⟨⟨e k.castSucc, by omega⟩, And.intro le_rfl h1, (q.1 _).2.2⟩⟩,
    ⟨⟨(⋃ j ∈ {j : Fin m | (e (Fin.last n) : ℕ) ≤ j}, (q.1 j).1) ∪ q.2.1.1,
        ((Set.toFinite _).biUnion fun j _ => (q.1 j).2.1).union q.2.1.2.1,
        q.2.1.2.2.mono Set.subset_union_right⟩,
      ⟨(pullback S.unop.hom p).homOfLE (SetLike.coe_subset_coe.1 (Set.compl_subset_compl.2
          (closure_mono (Set.biUnion_subset_biUnion_left Set.subset_union_right)))) ≫ q.2.2.1,
        by rw [Category.assoc, q.2.2.2, Scheme.homOfLE_ι_assoc]⟩⟩)

/-- The *bar semi-simplicial object* `⋯ Ran X × Maps(X, Y)^rat_{Ran X} ⇉ Maps(X, Y)^rat_{Ran X}`
of the unital structure, in prestacks over `B`: level `n` is `(Ran X)^n × Maps(X, Y)^rat_{Ran X}`
(the power `functorPow (ranPoints p) (Fin n)`), and the face along an injection `e : [n] ↪ [m]`
is `ratBarFace`, built from the union `ranPointsUnion` and the action `ratAct`. In level `1` the
two faces are the projection to `Maps(X, Y)^rat_{Ran X}` and the action.
See more: Gaitsgory, The contractibility of the space of rational maps, §0.6.2, p. 8.
Catalogue: rt-con-unital-structure-introduction-s-preview. -/
def ratBar (p : X ⟶ B) [IsSeparated p] (Y : Over B) :
    SemiSimplicialObject ((AffineOver B)ᵒᵖ ⥤ Type u) :=
  have key : ∀ {T T' : AffineOver B} (φ₁ φ₂ : pullback T'.hom p ⟶ pullback T.hom p)
      (hφ : φ₁ = φ₂) (V : (pullback T.hom p).Opens) (f : V.toScheme ⟶ Y.left)
      (x₁ x₂ : (ranPoints p).obj (op T')) (hx : x₁ = x₂)
      (C₁ : (ratDomain x₁).toScheme ⟶ V.toScheme) (C₂ : (ratDomain x₂).toScheme ⟶ V.toScheme)
      (h₁ : C₁ ≫ V.ι = (ratDomain x₁).ι ≫ φ₁) (h₂ : C₂ ≫ V.ι = (ratDomain x₂).ι ≫ φ₂)
      (f₁ f₂) (hf₁ : C₁ ≫ f = f₁) (hf₂ : C₂ ≫ f = f₂) (hh₁ hh₂),
      (⟨x₁, ⟨f₁, hh₁⟩⟩ : RatPoint p Y T') = ⟨x₂, ⟨f₂, hh₂⟩⟩ := by
    rintro T T' φ _ rfl V f x _ rfl C₁ C₂ h₁ h₂ _ _ rfl rfl _ _
    congr 2
    rw [(cancel_mono V.ι).1 (h₁.trans h₂.symm)]
  have cover : ∀ {N M : ℕ} (e : Fin (N + 1) ↪o Fin (M + 1)) (a : Fin (N + 1)) (j : Fin M),
      (e a : ℕ) ≤ j → (∃ i : Fin N, (a : ℕ) ≤ i ∧ (e i.castSucc : ℕ) ≤ j ∧ (j : ℕ) < e i.succ) ∨
        (e (Fin.last N) : ℕ) ≤ j := by
    intro N M e a j hj
    obtain ⟨i₀, hi₀, hmax⟩ : ∃ i₀ ∈ Finset.univ.filter fun i : Fin (N + 1) => a ≤ i ∧ (e i : ℕ) ≤ j,
        ∀ i ∈ Finset.univ.filter fun i : Fin (N + 1) => a ≤ i ∧ (e i : ℕ) ≤ j, i ≤ i₀ :=
      have ha := Finset.mem_filter.2 ⟨Finset.mem_univ a, le_rfl, hj⟩
      ⟨_, Finset.max'_mem _ ⟨a, ha⟩, fun i hi => Finset.le_max' _ i hi⟩
    have hi₀' := (Finset.mem_filter.1 hi₀).2
    by_cases hl : (i₀ : ℕ) < N
    · refine Or.inl ⟨⟨i₀, hl⟩, Fin.le_def.1 hi₀'.1, hi₀'.2, ?_⟩
      by_contra hc
      have := Fin.le_def.1 (hmax (⟨i₀, hl⟩ : Fin N).succ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, Fin.le_def.2 (by
          have := Fin.le_def.1 hi₀'.1
          simp only [Fin.val_succ]
          omega), by omega⟩))
      simp only [Fin.val_succ] at this
      omega
    · have : i₀ = Fin.last N := Fin.ext (by have := i₀.is_le; simp only [Fin.val_last]; omega)
      exact Or.inr (this ▸ hi₀'.2)
  have hid : ∀ {n : ℕ} (S : (AffineOver B)ᵒᵖ)
      (q : (Fin n → (ranPoints p).obj S) × RatPoint p Y S.unop),
      ratBarFace p Y (RelEmbedding.refl _) S q = q := by
    intro n S q
    refine Prod.ext (funext fun k => Subtype.ext (Set.ext fun a => ?_)) ?_
    · simp only [ratBarFace, RelEmbedding.refl_apply, Set.mem_iUnion, Set.mem_ofPred_eq,
        exists_prop, Fin.val_castSucc, Fin.val_succ]
      constructor
      · rintro ⟨j, ⟨h1, h2⟩, h⟩
        obtain rfl : j = k := Fin.ext (by omega)
        exact h
      · exact fun h => ⟨k, ⟨le_rfl, Nat.lt_succ_self _⟩, h⟩
    · exact key (𝟙 _) (𝟙 _) rfl _ q.2.2.1 _ q.2.1
        (Subtype.ext (Set.union_eq_right.2 (Set.iUnion₂_subset fun j hj => absurd hj (by
          simp only [Set.mem_ofPred_eq, RelEmbedding.refl_apply, Fin.val_last, not_le]
          exact j.is_lt))))
        _ (𝟙 _) (by simp only [Scheme.homOfLE_ι, Category.comp_id])
        ((Category.id_comp _).trans (Category.comp_id _).symm) _ _ rfl (Category.id_comp _) _ _
  have hcomp : ∀ {n₀ n₁ n₂ : ℕ} (e₁ : Fin (n₁ + 1) ↪o Fin (n₀ + 1))
      (e₂ : Fin (n₂ + 1) ↪o Fin (n₁ + 1)) (S : (AffineOver B)ᵒᵖ)
      (q : (Fin n₀ → (ranPoints p).obj S) × RatPoint p Y S.unop),
      ratBarFace p Y (e₂.trans e₁) S q = ratBarFace p Y e₂ S (ratBarFace p Y e₁ S q) := by
    intro n₀ n₁ n₂ e₁ e₂ S q
    have mono : ∀ {a b : Fin (n₁ + 1)}, a ≤ b → (e₁ a : ℕ) ≤ e₁ b := fun h =>
      Fin.le_def.1 (e₁.monotone h)
    refine Prod.ext (funext fun k => Subtype.ext (Set.ext fun a => ?_)) ?_
    · simp only [ratBarFace, RelEmbedding.coe_trans, Function.comp_apply, Set.mem_iUnion,
        Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨j, ⟨hj1, hj2⟩, ha⟩
        rcases cover e₁ (e₂ k.castSucc) j hj1 with ⟨i, hi1, hi2, hi3⟩ | hl
        · refine ⟨i, ⟨hi1, ?_⟩, j, ⟨hi2, hi3⟩, ha⟩
          by_contra hc
          have := mono (a := e₂ k.succ) (b := i.castSucc)
            (Fin.le_def.2 (by simp only [Fin.val_castSucc]; omega))
          omega
        · have := mono (Fin.le_last (e₂ k.succ))
          omega
      · rintro ⟨i, ⟨hi1, hi2⟩, j, ⟨hj1, hj2⟩, ha⟩
        refine ⟨j, ⟨?_, ?_⟩, ha⟩
        · have := mono (a := e₂ k.castSucc) (b := i.castSucc) (Fin.le_def.2 hi1)
          omega
        · have := mono (a := i.succ) (b := e₂ k.succ)
            (Fin.le_def.2 (by simp only [Fin.val_succ]; omega))
          omega
    · refine key (𝟙 _) (𝟙 _) rfl _ q.2.2.1 _ _ (Subtype.ext (Set.ext fun a => ?_)) _ _
        (by simp only [Scheme.homOfLE_ι, Category.comp_id])
        (by simp only [Scheme.homOfLE_ι, Category.comp_id]) _ _ rfl
        (Scheme.homOfLE_homOfLE_assoc _ _ _ _).symm _ _
      simp only [ratBarFace, RelEmbedding.coe_trans, Function.comp_apply, Set.mem_union,
        Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro (⟨j, hj, ha⟩ | ha)
        · rcases cover e₁ (e₂ (Fin.last n₂)) j hj with ⟨i, hi1, hi2, hi3⟩ | hl
          · exact Or.inl ⟨i, hi1, j, ⟨hi2, hi3⟩, ha⟩
          · exact Or.inr (Or.inl ⟨j, hl, ha⟩)
        · exact Or.inr (Or.inr ha)
      · rintro (⟨i, hi, j, ⟨hj1, hj2⟩, ha⟩ | ⟨j, hj, ha⟩ | ha)
        · exact Or.inl ⟨j, (mono (a := e₂ (Fin.last n₂)) (b := i.castSucc)
            (Fin.le_def.2 hi)).trans hj1, ha⟩
        · exact Or.inl ⟨j, (mono (Fin.le_last _)).trans hj, ha⟩
        · exact Or.inr ha
  { obj n := functorPow (ranPoints p) (Fin n.unop.len) ⊗ ratMaps p Y
    map {n n'} e :=
      { app S := TypeCat.ofHom (ratBarFace p Y (SemiSimplexCategory.homEquiv e.unop) S)
        naturality S S' g := ConcreteCategory.hom_ext _ _ fun q => by
          refine Prod.ext (funext fun k => Subtype.ext (Set.image_iUnion₂ _ _).symm) ?_
          exact key (ranBaseChange p g.unop) _ rfl _ q.2.2.1 _ _
            (Subtype.ext (by
              change (⋃ j ∈ _, (pointsOver p).map g '' (q.1 j).1) ∪
                  (pointsOver p).map g '' q.2.1.1 =
                (pointsOver p).map g '' ((⋃ j ∈ _, (q.1 j).1) ∪ q.2.1.1)
              rw [Set.image_union, Set.image_iUnion₂])) _ _
            (Scheme.Hom.resLE_comp_ι _ _) (Scheme.Hom.resLE_comp_ι _ _) _ _
            (Scheme.Hom.map_resLE_assoc ..).symm (Scheme.Hom.resLE_map_assoc ..).symm _ _ }
    map_id n := by
      ext S q
      exact (congrArg (fun e => ratBarFace p Y e S q) (SemiSimplexCategory.homEquiv_id _)).trans
        (hid S q)
    map_comp f g := by
      ext S q
      exact (congrArg (fun e => ratBarFace p Y e S q)
        (SemiSimplexCategory.homEquiv_comp g.unop f.unop)).trans
        (hcomp (SemiSimplexCategory.homEquiv f.unop) (SemiSimplexCategory.homEquiv g.unop) S q) }

end AlgebraicGeometry.Prestack

end
