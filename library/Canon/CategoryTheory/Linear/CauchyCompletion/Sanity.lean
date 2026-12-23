import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.CategoryTheory.Linear.CauchyCompletion
import Canon.Lemmas.Supplements.CauchyAgreement.Equivalence
import Mathlib.CategoryTheory.Idempotents.Biproducts

noncomputable section

universe w u v

open CategoryTheory Idempotents Limits

namespace CategoryTheory.CauchyCompletionSanity

/-- Property: `Ĉ` has finite biproducts, here for `C` with its objects in a universe `max 1 u`,
that of `Ĉ`. The idempotent completion alone does not have this: in that of a one-object category
on `ℚ` no object is the sum of two copies of `⋆`. -/
theorem hasFiniteBiproducts (k : Type w) [CommRing k] (C : Type (max 1 u)) [Category.{v} C]
    [Preadditive C] [Linear k C] : HasFiniteBiproducts (cauchyCompletion k C) :=
  inferInstanceAs (HasFiniteBiproducts (Karoubi (Mat_ C)))

section Properties

variable (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- Property: idempotents split in `Ĉ`. The biproduct completion alone does not have this: the
idempotent `(1, 0)` on the one-object category on `ℚ × ℚ` has no image among the finite sums. -/
theorem isIdempotentComplete : IsIdempotentComplete (cauchyCompletion k C) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi (Mat_ C)))


/-- The inclusion `i : C ⥤ Ĉ` is full. -/
instance incl_full : (cauchyCompletion.incl k C).Full :=
  inferInstanceAs (Mat_.embedding C ⋙ toKaroubi (Mat_ C)).Full

/-- The inclusion `i : C ⥤ Ĉ` is faithful. -/
instance incl_faithful : (cauchyCompletion.incl k C).Faithful :=
  inferInstanceAs (Mat_.embedding C ⋙ toKaroubi (Mat_ C)).Faithful

/-- Property: `i` is a bijection `Hom(x, y) → Hom(i x, i y)`, so `C` is a full subcategory of
`Ĉ`. -/
theorem incl_map_bijective (X Y : C) :
    Function.Bijective fun f : X ⟶ Y => (cauchyCompletion.incl k C).map f :=
  ⟨(cauchyCompletion.incl k C).map_injective, (cauchyCompletion.incl k C).map_surjective⟩

variable {C}

/-- Every object of `Ĉ` is a retract of a finite sum of objects `i x`: there are finitely many
`a j : P ⟶ i (X j)` and `b j : i (X j) ⟶ P` with `∑ j, a j ≫ b j = 𝟙 P`. -/
theorem exists_sum_comp_eq_id (P : cauchyCompletion k C) :
    ∃ (J : Type) (_ : Fintype J) (X : J → C)
      (a : ∀ j, P ⟶ (cauchyCompletion.incl k C).obj (X j))
      (b : ∀ j, (cauchyCompletion.incl k C).obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P := by
  let Q : Karoubi (Mat_ C) := P
  let e := Mat_.isoBiproductEmbedding Q.X
  refine ⟨Q.X.ι, Q.X.fintype, Q.X.X,
    fun j => Karoubi.decompId_i Q ≫
      (toKaroubi (Mat_ C)).map (e.hom ≫ biproduct.π (fun i => (Mat_.embedding C).obj (Q.X.X i)) j),
    fun j => (toKaroubi (Mat_ C)).map
        (biproduct.ι (fun i => (Mat_.embedding C).obj (Q.X.X i)) j ≫ e.inv) ≫
      Karoubi.decompId_p Q, ?_⟩
  have h : ∑ j, (e.hom ≫ biproduct.π (fun i => (Mat_.embedding C).obj (Q.X.X i)) j) ≫
      biproduct.ι (fun i => (Mat_.embedding C).obj (Q.X.X i)) j ≫ e.inv = 𝟙 Q.X := by
    have := biproduct.total (f := fun i => (Mat_.embedding C).obj (Q.X.X i))
    calc _ = e.hom ≫ (∑ j, biproduct.π (fun i => (Mat_.embedding C).obj (Q.X.X i)) j ≫
          biproduct.ι (fun i => (Mat_.embedding C).obj (Q.X.X i)) j) ≫ e.inv := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = 𝟙 Q.X := by rw [this, Category.id_comp, e.hom_inv_id]
  change ∑ j, (Karoubi.decompId_i Q ≫ (toKaroubi (Mat_ C)).map
      (e.hom ≫ biproduct.π (fun i => (Mat_.embedding C).obj (Q.X.X i)) j)) ≫
      (toKaroubi (Mat_ C)).map (biproduct.ι (fun i => (Mat_.embedding C).obj (Q.X.X i)) j ≫ e.inv) ≫
        Karoubi.decompId_p Q = 𝟙 Q
  calc _ = Karoubi.decompId_i Q ≫ (toKaroubi (Mat_ C)).map (∑ j,
        (e.hom ≫ biproduct.π (fun i => (Mat_.embedding C).obj (Q.X.X i)) j) ≫
          biproduct.ι (fun i => (Mat_.embedding C).obj (Q.X.X i)) j ≫ e.inv) ≫
        Karoubi.decompId_p Q := by
        rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Functor.map_comp, Category.assoc]
    _ = 𝟙 Q := by
        rw [h, Functor.map_id]
        exact (congrArg (Karoubi.decompId_i Q ≫ ·) (Category.id_comp (Karoubi.decompId_p Q))).trans
          (Karoubi.decompId Q).symm

/-- The category of `Ĉ` is the one of the source: a morphism is a matrix `f` with `p ≫ f = f` and
`f ≫ p' = f`, the identity of an object is its idempotent, and composition multiplies matrices,
composing entries in `C` and adding in its hom-spaces. -/
theorem hom_comp_id {P Q R : cauchyCompletion k C} (f : P ⟶ Q) (g : Q ⟶ R) :
    ((P : Karoubi (Mat_ C)).p ≫ f.f = f.f ∧ f.f ≫ (Q : Karoubi (Mat_ C)).p = f.f) ∧
      (𝟙 P : P ⟶ P).f = (P : Karoubi (Mat_ C)).p ∧
      ∀ i l, (f ≫ g).f i l = ∑ j, f.f i j ≫ g.f j l :=
  ⟨⟨Karoubi.p_comp f, Karoubi.comp_p f⟩, rfl, fun _ _ => rfl⟩

end Properties

section Enriched

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance 10] ComplementaryLemmas.CompactProjective.linearEnrichment

/-- **Agreement with profunctors.** For small `C` the Cauchy completion `Ĉ` is equivalent, as a
category enriched in `k`-modules, to that of the presheaves of modules on `C` that have a right
adjoint as profunctors from the point to `C`. The equivalence carries the inclusion of `C` into `Ĉ`
to the Yoneda embedding. -/
theorem exists_isEquivalence_enrichedCauchyCompletion (k : Type w) [CommRing k] (C : Type w)
    [SmallCategory C] [Preadditive C] [Linear k C] :
    ∃ Φ : EnrichedFunctor (ModuleCat.{w} k) (cauchyCompletion k C)
        (enrichedCauchyCompletion (ModuleCat.{w} k) C), Φ.IsEquivalence ∧
      Nonempty ((ComplementaryLemmas.CompactProjective.linearFunctor (cauchyCompletion.incl k C)).comp
        (ModuleCat.{w} k) Φ ≅ Supplements.CauchyAgreement.yoneda k C) :=
  Supplements.CauchyAgreement.exists_isEquivalence k C

end Enriched

section Values

variable (k : Type) [Field k]

/-- The idempotent `(1, 0)` of `End(⋆) = k × k` in `SingleObj (k × k)`. -/
def idemFst : SingleObj.star (k × k) ⟶ SingleObj.star (k × k) := ((1 : k), (0 : k))

/-- The image of `(1, 0)` in the Cauchy completion of `SingleObj (k × k)`. -/
def splitImage : cauchyCompletion k (SingleObj (k × k)) :=
  (⟨(Mat_.embedding (SingleObj (k × k))).obj (SingleObj.star (k × k)),
    (Mat_.embedding (SingleObj (k × k))).map (idemFst k), by
      rw [← Functor.map_comp]; congr 1
      change ((1 : k), (0 : k)) * ((1 : k), (0 : k)) = ((1 : k), (0 : k)); simp⟩ :
    Karoubi (Mat_ (SingleObj (k × k))))

/-- Agreement: `incl` is Mathlib's `Mat_.embedding` followed by `toKaroubi`, on `(1, 0)`. -/
theorem incl_map_idemFst :
    ((cauchyCompletion.incl k (SingleObj (k × k))).map (idemFst k)).f =
      (Mat_.embedding (SingleObj (k × k))).map (idemFst k) :=
  rfl

/-- Example and non-example: in the completion of the one-object category on `k × k`, the image
of the idempotent `(1, 0)` is an object that no finite sum of copies of `⋆` gives: an isomorphism
with a sum of `n` copies would make `(n, n) = (1, 0)` in `k × k`. So the completion is more than
the finite sums. -/
theorem isEmpty_splitImage_iso_toKaroubi (M : Mat_ (SingleObj (k × k))) :
    IsEmpty (splitImage k ≅
      ((toKaroubi (Mat_ (SingleObj (k × k)))).obj M : cauchyCompletion k (SingleObj (k × k)))) := by
  refine ⟨fun e => ?_⟩
  let a : M.ι → k × k := fun j => e.inv.f j PUnit.unit
  let b : M.ι → k × k := fun j => e.hom.f PUnit.unit j
  have ha : ∀ j : M.ι, b j * a j = 1 := fun j =>
    (Finset.sum_singleton (fun _ : PUnit => b j * a j) PUnit.unit).symm.trans
      ((congrFun (congrFun (congrArg Karoubi.Hom.f e.inv_hom_id) j) j).trans
        (Mat_.id_apply_self M j))
  have hb : ∑ j : M.ι, a j * b j = ((1 : k), (0 : k)) :=
    congrFun (congrFun (congrArg Karoubi.Hom.f e.hom_inv_id) PUnit.unit) PUnit.unit
  have hc : ∑ j : M.ι, a j * b j = (Fintype.card M.ι : k × k) := by
    rw [Finset.sum_congr rfl fun j _ => (mul_comm (a j) (b j)).trans (ha j)]
    simp
  rw [hc] at hb
  have h2 : (Fintype.card M.ι : k) = 0 := by simpa using congrArg _root_.Prod.snd hb
  have h1 : (Fintype.card M.ι : k) = 1 := by simpa using congrArg _root_.Prod.fst hb
  rw [h2] at h1
  exact zero_ne_one h1

end Values

end CategoryTheory.CauchyCompletionSanity

end
