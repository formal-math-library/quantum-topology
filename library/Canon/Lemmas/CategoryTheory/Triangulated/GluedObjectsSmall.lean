import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Objects glued from finitely many small classes form a small class

Let restrictions `L i` of a triangulated category to finitely many categories have fully faithful
right adjoints `R i`, detect zero together, and be such that an object killed by `L j` stays so
after `L i` and `R i`.  Restricting the cones of the units one part after the other kills every
object, so each object is an iterated extension of pushforwards from the parts.  Hence morphism
sets are small when they are in the parts, and the objects restricting into classes that are
small up to isomorphism form such a class; this is the induction over a finite affine cover.

## Main results

* `CategoryTheory.Triangulated.locallySmall_of_localisations`: small morphism sets.
* `CategoryTheory.Triangulated.essentiallySmall_of_localisations`: small classes.
-/

universe w v₁ v₂ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

open Limits Pretriangulated ZeroObject

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {κ : Type u₃} [Finite κ] {A : κ → Type u₂} [∀ i, Category.{v₂} (A i)] [∀ i, Preadditive (A i)]
  [∀ i, HasShift (A i) ℤ] [∀ i, HasZeroObject (A i)]
  [∀ i (n : ℤ), (shiftFunctor (A i) n).Additive] [∀ i, Pretriangulated (A i)]
  [∀ i, LocallySmall.{w} (A i)]
  {L : ∀ i, T ⥤ A i} {R : ∀ i, A i ⥤ T} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated] [∀ i, (R i).Full] [∀ i, (R i).Faithful]
  (hzero : ∀ X, (∀ i, IsZero ((L i).obj X)) → IsZero X)
  (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))

include hker in
omit [Finite κ] [∀ i, LocallySmall.{w} (A i)] in
/-- The cone of a unit is killed on its own part, and wherever the object is. -/
theorem isZero_obj_cone_unit {i : κ} {X Q : T} {q : (R i).obj ((L i).obj X) ⟶ Q}
    {δ : Q ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk ((adj i).unit.app X) q δ ∈ distTriang T) {j : κ}
    (hj : j = i ∨ IsZero ((L j).obj X)) : IsZero ((L j).obj Q) := by
  refine (Triangle.isZero₃_iff_isIso₁ _ ((L j).map_distinguished _ hT)).2 ?_
  change IsIso ((L j).map ((adj i).unit.app X))
  rcases hj with rfl | hj
  · have : IsIso ((adj j).counit.app ((L j).obj X)) := NatIso.isIso_app_of_isIso _ _
    rw [show (L j).map ((adj j).unit.app X) = inv ((adj j).counit.app ((L j).obj X)) from
      IsIso.eq_inv_of_inv_hom_id ((adj j).left_triangle_components X)]
    infer_instance
  · exact ⟨0, hj.eq_of_src _ _, (hker i j X hj).eq_of_src _ _⟩

include adj hzero hker in
/-- **Small morphism sets.**  A category glued from finitely many locally small ones is locally
small. -/
theorem locallySmall_of_localisations : LocallySmall.{w} T := by
  suffices h : ∀ (l : List κ) (X : T), (∀ i, i ∉ l → IsZero ((L i).obj X)) →
      ∀ Y, Small.{w} (Y ⟶ X) by
    obtain ⟨_⟩ := nonempty_fintype κ
    exact ⟨fun Y X => h Finset.univ.toList X (fun i hi => absurd (by simp) hi) Y⟩
  intro l
  induction l with
  | nil =>
    intro X hX Y
    have hX₀ := hzero X fun i => hX i List.not_mem_nil
    have : Subsingleton (Y ⟶ X) := ⟨hX₀.eq_of_tgt⟩
    infer_instance
  | cons i l ih =>
    intro X hX Y
    obtain ⟨Q, q, δ, hT⟩ := distinguished_cocone_triangle ((adj i).unit.app X)
    have hQ : ∀ j, j ∉ l → IsZero ((L j).obj (Q⟦(-1 : ℤ)⟧)) := fun j hj => by
      refine IsZero.of_iso ?_ (((L j).commShiftIso (-1 : ℤ)).app Q)
      refine (shiftFunctor (A j) (-1 : ℤ)).map_isZero (isZero_obj_cone_unit adj hker hT ?_)
      rcases eq_or_ne j i with h | h
      · exact Or.inl h
      · exact Or.inr (hX j (by simp [h, hj]))
    have := ih _ hQ Y
    have : Small.{w} (Y ⟶ (R i).obj ((L i).obj X)) := small_map ((adj i).homEquiv _ _).symm
    have hT' := inv_rot_of_distTriang _ hT
    let m : Q⟦(-1 : ℤ)⟧ ⟶ X := (Triangle.mk ((adj i).unit.app X) q δ).invRotate.mor₁
    classical
    let s : (Y ⟶ (R i).obj ((L i).obj X)) → (Y ⟶ X) := fun g =>
      if h : ∃ f : Y ⟶ X, f ≫ (adj i).unit.app X = g then h.choose else 0
    refine small_of_surjective (α := (Y ⟶ (R i).obj ((L i).obj X)) × (Y ⟶ Q⟦(-1 : ℤ)⟧))
      (f := fun p => s p.1 + p.2 ≫ m) fun f => ?_
    have he : ∃ f' : Y ⟶ X, f' ≫ (adj i).unit.app X = f ≫ (adj i).unit.app X := ⟨f, rfl⟩
    have hs : s (f ≫ (adj i).unit.app X) ≫ (adj i).unit.app X = f ≫ (adj i).unit.app X := by
      simp only [s]
      rw [dif_pos he]
      exact he.choose_spec
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT' (f - s (f ≫ (adj i).unit.app X))
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hs.symm))
    exact ⟨⟨f ≫ (adj i).unit.app X, g⟩, (sub_eq_iff_eq_add'.1 hg).symm⟩

include adj hzero hker in
/-- **Classes glued from small classes are small.**  Up to isomorphism there is a small set of
objects with restrictions in classes that are small up to isomorphism. -/
theorem essentiallySmall_of_localisations (P : ∀ i, ObjectProperty (A i))
    [∀ i, ObjectProperty.EssentiallySmall.{w} (P i)] :
    ObjectProperty.EssentiallySmall.{w} (fun X : T => ∀ i, P i ((L i).obj X)) := by
  have := locallySmall_of_localisations adj hzero hker
  suffices h : ∀ (l : List κ) (P : ∀ i, ObjectProperty (A i)),
      (∀ i, ObjectProperty.EssentiallySmall.{w} (P i)) → ObjectProperty.EssentiallySmall.{w}
        (fun X : T => (∀ i, P i ((L i).obj X)) ∧ ∀ i, i ∉ l → IsZero ((L i).obj X)) by
    obtain ⟨_⟩ := nonempty_fintype κ
    have := h Finset.univ.toList P ‹_›
    exact .of_le (Q := fun X : T => (∀ i, P i ((L i).obj X)) ∧
      ∀ i, i ∉ Finset.univ.toList → IsZero ((L i).obj X))
      fun X hX => ⟨hX, fun i hi => absurd (by simp) hi⟩
  intro l
  induction l with
  | nil =>
    intro P _
    exact ⟨ObjectProperty.ofObj (fun _ : PUnit.{w + 1} => (0 : T)), inferInstance,
      fun X ⟨_, hX⟩ => ⟨0, ⟨⟨⟩⟩, ⟨(hzero X fun i => hX i List.not_mem_nil).iso (isZero_zero T)⟩⟩⟩
  | cons i l ih =>
    intro P hP
    choose QP hQP hle using fun j => ObjectProperty.EssentiallySmall.exists_small_le'.{w} (P j)
    -- the classes of the cones on the parts
    let cone (j : κ) : (Σ a : Subtype (QP i), Σ b : Subtype (QP j),
        Shrink.{w} (b.1 ⟶ (L j).obj ((R i).obj a.1))) → A j :=
      fun c => (distinguished_cocone_triangle ((equivShrink.{w} _).symm c.2.2)).choose
    obtain ⟨QT, hQT, hQTle⟩ := (ih (fun j => (ObjectProperty.ofObj (cone j)).isoClosure)
      fun j => inferInstance).exists_small_le'
    let fib : (Σ a : Subtype (QP i), Σ q : Subtype QT, Shrink.{w} ((R i).obj a.1 ⟶ q.1)) → T :=
      fun d => (distinguished_cocone_triangle₁ ((equivShrink.{w} _).symm d.2.2)).choose
    refine ⟨ObjectProperty.ofObj fib, inferInstance, fun X ⟨hXP, hX⟩ => ?_⟩
    obtain ⟨Q, q, δ, hT⟩ := distinguished_cocone_triangle ((adj i).unit.app X)
    obtain ⟨a, ha, ⟨ea⟩⟩ := hle i _ (hXP i)
    let e₂ : (R i).obj ((L i).obj X) ≅ (R i).obj a := (R i).mapIso ea
    have hQcone : ∀ j, (ObjectProperty.ofObj (cone j)).isoClosure ((L j).obj Q) := fun j => by
      obtain ⟨b, hb, ⟨eb⟩⟩ := hle j _ (hXP j)
      let g : b ⟶ (L j).obj ((R i).obj a) :=
        eb.inv ≫ (L j).map ((adj i).unit.app X) ≫ ((L j).mapIso e₂).hom
      let c : Σ a : Subtype (QP i), Σ b : Subtype (QP j),
          Shrink.{w} (b.1 ⟶ (L j).obj ((R i).obj a.1)) :=
        ⟨⟨a, ha⟩, ⟨b, hb⟩, equivShrink.{w} _ g⟩
      obtain ⟨p, δ', hc⟩ :=
        (distinguished_cocone_triangle ((equivShrink.{w} _).symm c.2.2)).choose_spec
      obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ ((L j).map_distinguished _ hT) hc
        (Arrow.isoMk eb ((L j).mapIso e₂) (by
          change eb.hom ≫ (equivShrink.{w} _).symm (equivShrink.{w} _ g) =
            (L j).map ((adj i).unit.app X) ≫ ((L j).mapIso e₂).hom
          rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
      exact ⟨cone j c, ⟨c⟩, ⟨Triangle.π₃.mapIso e⟩⟩
    obtain ⟨q₀, hq₀, ⟨eQ⟩⟩ := hQTle Q ⟨hQcone, fun j hj => isZero_obj_cone_unit adj hker hT <| by
      rcases eq_or_ne j i with h | h
      · exact Or.inl h
      · exact Or.inr (hX j (by simp [h, hj]))⟩
    let f : (R i).obj a ⟶ q₀ := e₂.inv ≫ q ≫ eQ.hom
    let d : Σ a : Subtype (QP i), Σ q : Subtype QT, Shrink.{w} ((R i).obj a.1 ⟶ q.1) :=
      ⟨⟨a, ha⟩, ⟨q₀, hq₀⟩, equivShrink.{w} _ f⟩
    obtain ⟨_, _, hd⟩ :=
      (distinguished_cocone_triangle₁ ((equivShrink.{w} _).symm d.2.2)).choose_spec
    obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (rot_of_distTriang _ hT)
      (rot_of_distTriang _ hd) (Arrow.isoMk e₂ eQ (by
        change e₂.hom ≫ (equivShrink.{w} _).symm (equivShrink.{w} _ f) = q ≫ eQ.hom
        rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]))
    exact ⟨fib d, ⟨d⟩, ⟨(shiftFunctor T (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e)⟩⟩

end CategoryTheory.Triangulated
