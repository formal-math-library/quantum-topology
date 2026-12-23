/-
Gluing morphisms along fppf covering sieves.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Chart
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over

/-!
# Gluing morphisms along covering sieves

Let `R` be a covering sieve of `Y` and `q : Z ⟶ Y` a morphism over a base `B`.  Morphisms out of
`Z` are the compatible families of morphisms out of the base changes of `Z` to the members of `R`.

## Main results

* `AlgebraicGeometry.SieveDescent.existsUnique_glue`.
* `AlgebraicGeometry.SieveDescent.hom_ext_of_isPullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.SieveDescent

variable {B : Scheme.{u}} {Y : Over B} {R : Sieve Y.left}

/-- A member of a sieve on `Y` as a scheme over the base. -/
abbrev member (i : R.arrows.category) : Over B :=
  Over.mk (i.obj.hom ≫ Y.hom)

/-- The map of a member to `Y`. -/
abbrev memberι (i : R.arrows.category) : member i ⟶ Y :=
  Over.homMk i.obj.hom rfl

/-- The map of members over the base given by a map of the sieve's category. -/
abbrev memberMap {i j : R.arrows.category} (a : i ⟶ j) : member i ⟶ member j :=
  Over.homMk a.hom.left (by
    change _ ≫ _ ≫ Y.hom = _
    rw [← Category.assoc, Over.w a.hom]
    rfl)

/-- The maps of members commute with the maps to `Y`. -/
theorem memberMap_memberι {i j : R.arrows.category} (a : i ⟶ j) :
    memberMap a ≫ memberι j = memberι i :=
  Over.OverMorphism.ext (Over.w a.hom)

set_option backward.isDefEq.respectTransparency.types false in
/-- Morphisms out of `Z` agree if they agree on the base changes to a covering sieve. -/
theorem hom_ext_of_isPullback (hR : R ∈ Scheme.fppfTopology Y.left) {Z W : Over B} (q : Z ⟶ Y)
    {Zi : R.arrows.category → Over B} {qi : ∀ i, Zi i ⟶ member i} {z : ∀ i, Zi i ⟶ Z}
    (hz : ∀ i, IsPullback (z i) (qi i) q (memberι i)) {m n : Z ⟶ W}
    (h : ∀ i, z i ≫ m = z i ≫ n) : m = n := by
  refine Over.OverMorphism.ext (((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology) (yoneda.obj W.left)) _
    (Scheme.fppfTopology.pullback_stable q.left hR)).isSeparatedFor.ext fun U t ht ↦ ?_)
  let i : R.arrows.category := obj (t ≫ q.left) ht
  let T : Over B := Over.mk (t ≫ Z.hom)
  let l : T ⟶ Zi i := (hz i).lift (Over.homMk t rfl) (Over.homMk (𝟙 U) (by
    change 𝟙 U ≫ (t ≫ q.left) ≫ Y.hom = t ≫ Z.hom
    rw [Category.id_comp, Category.assoc, Over.w q]))
    (Over.OverMorphism.ext (Category.id_comp _).symm)
  have hl : l ≫ z i = Over.homMk t rfl := (hz i).lift_fst _ _ _
  have := congrArg (fun f : T ⟶ W ↦ f.left) ((Category.assoc l (z i) m).trans
    ((congrArg (l ≫ ·) (h i)).trans (Category.assoc l (z i) n).symm))
  rw [hl] at this
  exact this

set_option backward.isDefEq.respectTransparency.types false in
/-- Compatible morphisms out of the base changes of `Z` to a covering sieve glue uniquely. -/
theorem existsUnique_glue (hR : R ∈ Scheme.fppfTopology Y.left) {Z W : Over B} (q : Z ⟶ Y)
    {Zi : R.arrows.category → Over B} {qi : ∀ i, Zi i ⟶ member i} {z : ∀ i, Zi i ⟶ Z}
    (hz : ∀ i, IsPullback (z i) (qi i) q (memberι i)) (m : ∀ i, Zi i ⟶ W)
    (hm : ∀ {i j} (a : i ⟶ j) (v : Zi i ⟶ Zi j), v ≫ z j = z i →
      v ≫ qi j = qi i ≫ memberMap a → v ≫ m j = m i) :
    ∃! n : Z ⟶ W, ∀ i, z i ≫ n = m i := by
  let T {U : Scheme.{u}} (t : U ⟶ Z.left) : Over B := Over.mk (t ≫ Z.hom)
  let l {U : Scheme.{u}} (t : U ⟶ Z.left) (ht : R (t ≫ q.left)) :
      T t ⟶ Zi (obj (t ≫ q.left) ht) :=
    (hz _).lift (Over.homMk t rfl) (Over.homMk (𝟙 U) (by
      change 𝟙 U ≫ (t ≫ q.left) ≫ Y.hom = t ≫ Z.hom
      rw [Category.id_comp, Category.assoc, Over.w q]))
      (Over.OverMorphism.ext (Category.id_comp _).symm)
  let x : Presieve.FamilyOfElements (yoneda.obj W.left) (R.pullback q.left).arrows :=
    fun U t ht ↦ (l t ht ≫ m _).left
  have hx : x.SieveCompatible := fun U U' t g ht ↦ by
    let i := obj (t ≫ q.left) ht
    let i' := obj ((g ≫ t) ≫ q.left) (by rw [Category.assoc]; exact R.downward_closed ht g)
    let a : i' ⟶ i := homMk g (Category.assoc g t q.left).symm
    let v : Zi i' ⟶ Zi i := (hz i).lift (z i') (qi i' ≫ memberMap a) (by
      rw [Category.assoc, memberMap_memberι, (hz i').w])
    let gT : T (g ≫ t) ⟶ T t := Over.homMk g (Category.assoc g t Z.hom).symm
    have e : l (g ≫ t) i'.property ≫ v = gT ≫ l t ht := by
      apply (hz i).hom_ext
      · simp only [v, l, Category.assoc, IsPullback.lift_fst]
        rw [(hz i').lift_fst, (hz i).lift_fst]
        exact Over.OverMorphism.ext rfl
      · simp only [v, l, Category.assoc, IsPullback.lift_snd, reassoc_of% (hz i').lift_snd]
        rw [(hz i).lift_snd]
        exact Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    change (l (g ≫ t) i'.property ≫ m i').left = (gT ≫ l t ht ≫ m i).left
    rw [← hm a v ((hz i).lift_fst _ _ _) ((hz i).lift_snd _ _ _), ← Category.assoc, e,
      Category.assoc]
  obtain ⟨n₀, hn₀, -⟩ := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fppfTopology) (yoneda.obj W.left)) _
    (Scheme.fppfTopology.pullback_stable q.left hR) x
    ((Presieve.compatible_iff_sieveCompatible x).2 hx)
  have hB : n₀ ≫ W.hom = Z.hom :=
    ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj B)) _ (Scheme.fppfTopology.pullback_stable q.left hR)).isSeparatedFor.ext
      fun U t ht ↦ by
        change t ≫ n₀ ≫ W.hom = t ≫ Z.hom
        rw [← Category.assoc, show t ≫ n₀ = _ from hn₀ t ht]
        exact Over.w (l t ht ≫ m _)
  suffices hex : ∀ i, z i ≫ (Over.homMk n₀ hB : Z ⟶ W) = m i from
    ⟨_, hex, fun n hn ↦ hom_ext_of_isPullback hR q hz fun i ↦ (hn i).trans (hex i).symm⟩
  intro i
  refine Over.OverMorphism.ext ?_
  have ht : R ((z i).left ≫ q.left) := by
    rw [← Over.comp_left, (hz i).w]
    exact R.downward_closed i.property _
  let i' := obj ((z i).left ≫ q.left) ht
  let a : i' ⟶ i := homMk (qi i).left (congrArg (fun f ↦ f.left) (hz i).w).symm
  let e : Zi i ⟶ T (z i).left := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (z i)))
  let v : Zi i' ⟶ Zi i := (hz i).lift (z i') (qi i' ≫ memberMap a) (by
    rw [Category.assoc, memberMap_memberι, (hz i').w])
  have he : e ≫ l (z i).left ht ≫ v = 𝟙 (Zi i) := by
    apply (hz i).hom_ext
    · simp only [v, l, Category.assoc, IsPullback.lift_fst, Category.id_comp]
      rw [(hz i').lift_fst]
      exact Over.OverMorphism.ext (Category.id_comp _)
    · simp only [v, l, Category.assoc, IsPullback.lift_snd, Category.id_comp,
        reassoc_of% (hz i').lift_snd]
      exact Over.OverMorphism.ext ((Category.id_comp _).trans (Category.id_comp _))
  change (z i).left ≫ n₀ = _
  refine (hn₀ (z i).left ht).trans ?_
  change (l (z i).left ht ≫ m i').left = _
  rw [← Category.id_comp (m i), ← he, Category.assoc, Category.assoc,
    hm a v ((hz i).lift_fst _ _ _) ((hz i).lift_snd _ _ _)]
  exact (Category.id_comp _).symm

end AlgebraicGeometry.SieveDescent
