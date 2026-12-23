import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.Projection

/-!
# When the nerve of a category of operators is an ∞-operad

Let `P : D ⥤ FinPointed` be a functor. The nerve of `D` is an ∞-operad if inert maps have
coCartesian lifts, if each object is the relative product of its components, and if each finite
family of objects over `⟨1⟩` is the family of components of an object
(`isInfinityOperad_projection`).

If all maps of a base `B` have coCartesian lifts, the nerve of `D` is a coCartesian fibration
(`isCocartesianFibration_projection`).
-/

universe v u

open CategoryTheory Simplicial SSet Opposite InfinityCat

namespace ComplementaryLemmas.OperatorNerve

section Edges

variable {D : Type u} [Category.{v} D] {B : Type} [Category.{0} B] (P : D ⥤ B) {x y : D}

/-- The projection on the edge of a morphism. -/
theorem projection_app_mk₁ (f : x ⟶ y) : (projection P).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
    ULift.up (ComposableArrows.mk₁ (P.map f)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The edge of a morphism lies over the edge of `α` exactly if the morphism lies over `α`. -/
theorem projection_app_mk₁_eq_iff {b c : B} (α : b ⟶ c) (f : x ⟶ y) :
    (projection P).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ULift.up (ComposableArrows.mk₁ α) ↔
      ∃ (hx : P.obj x = b) (hy : P.obj y = c), P.map f = eqToHom hx ≫ α ≫ eqToHom hy.symm := by
  rw [projection_app_mk₁, ← mk₁_eq_mk₁_iff]
  exact ⟨congrArg ULift.down, congrArg ULift.up⟩

/-- An object lies over `b` exactly if its vertex lies over the vertex of `b`. -/
theorem projection_app_mk₀_eq_iff {b : B} : (projection P).app (op ⦋0⦌) (ComposableArrows.mk₀ x) =
    ULift.up (ComposableArrows.mk₀ b) ↔ P.obj x = b :=
  ⟨congrArg fun s : ULift (ComposableArrows B 0) => s.down.obj 0, fun h =>
    congrArg ULift.up (ComposableArrows.ext₀ h)⟩

/-- The nerve of a category in which all maps of the base have coCartesian lifts is a coCartesian
fibration. -/
theorem isCocartesianFibration_projection (h : ∀ (x : D) {b : B} (α : P.obj x ⟶ b),
    ∃ (y : D) (hy : P.obj y = b) (f : x ⟶ y), P.map f = α ≫ eqToHom hy.symm ∧
      IsCocartesianOver P f) : IsCocartesianFibration (projection P) := by
  refine ⟨innerFibrations_projection P, fun X ⟨g⟩ hg => ?_⟩
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective X
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective g
  obtain rfl : b = P.obj x := congrArg (fun s : ULift (ComposableArrows B 0) => s.down.obj 0) hg
  obtain ⟨y, rfl, f, hf, hf'⟩ := h x α
  rw [eqToHom_refl, Category.comp_id] at hf
  subst hf
  exact ⟨_, δ_one_mk₁ f, projection_app_mk₁ P f, (isCocartesianEdge_projection_iff P f).2 hf'⟩

variable {P}

/-- Two coCartesian morphisms with the same source and the same image differ by an isomorphism of
the targets. -/
theorem IsCocartesianOver.exists_iso {y' : D} {f : x ⟶ y} {f' : x ⟶ y'} (hf : IsCocartesianOver P f)
    (hf' : IsCocartesianOver P f') (h : P.obj y = P.obj y') (h' : P.map f ≫ eqToHom h = P.map f') :
    ∃ w : y ≅ y', f ≫ w.hom = f' := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hf f' _ h'
  obtain ⟨v, ⟨hv, hv'⟩, -⟩ := hf' f (eqToHom h.symm) (by rw [← h', Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id])
  refine ⟨⟨u, v, ?_, ?_⟩, hu'⟩
  · exact (hf f (𝟙 _) (Category.comp_id _)).unique
      ⟨by rw [P.map_comp, hu, hv, eqToHom_trans, eqToHom_refl], by rw [← Category.assoc, hu', hv']⟩
      ⟨P.map_id _, Category.comp_id _⟩
  · exact (hf' f' (𝟙 _) (Category.comp_id _)).unique
      ⟨by rw [P.map_comp, hu, hv, eqToHom_trans, eqToHom_refl], by rw [← Category.assoc, hv', hu']⟩
      ⟨P.map_id _, Category.comp_id _⟩

/-- Isomorphic components exhibit a relative product as well. -/
theorem IsProductOver.of_iso {n : ℕ} {y y' : Fin n → D} {e : ∀ i, x ⟶ y i} {e' : ∀ i, x ⟶ y' i}
    (he : IsProductOver P e) (w : ∀ i, y i ≅ y' i) (hw : ∀ i, e i ≫ (w i).hom = e' i) :
    IsProductOver P e' := by
  intro z α g hg
  have key : ∀ (f : z ⟶ x) i, f ≫ e i = g i ≫ (w i).inv ↔ f ≫ e' i = g i := fun f i => by
    rw [Iso.eq_comp_inv, Category.assoc, hw]
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := he α (fun i => g i ≫ (w i).inv) fun i => by
    rw [P.map_comp, ← hg i, Category.assoc, ← P.map_comp, ← hw i, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  exact ⟨f, ⟨hf, fun i => (key f i).1 (hf' i)⟩,
    fun f' h => hu f' ⟨h.1, fun i => (key f' i).2 (h.2 i)⟩⟩

end Edges

section Full

variable {D : Type u} [Category.{v} D] {B : Type} [Category.{0} B] {P : D ⥤ B}
  {Q : ObjectProperty D} {x : Q.FullSubcategory}

/-- CoCartesian morphisms stay coCartesian in a full subcategory. -/
theorem IsCocartesianOver.full {y : Q.FullSubcategory} {f : x ⟶ y}
    (hf : IsCocartesianOver P f.hom) : IsCocartesianOver (Q.ι ⋙ P) f := by
  intro z g w hw
  obtain ⟨h, ⟨hh, hh'⟩, hu⟩ := hf g.hom w hw
  exact ⟨ObjectProperty.homMk h, ⟨hh, ObjectProperty.hom_ext _ hh'⟩, fun k hk =>
    ObjectProperty.hom_ext _ (hu k.hom ⟨hk.1, congrArg (fun f => f.hom) hk.2⟩)⟩

/-- Relative products stay relative products in a full subcategory. -/
theorem IsProductOver.full {n : ℕ} {y : Fin n → Q.FullSubcategory} {e : ∀ i, x ⟶ y i}
    (he : IsProductOver P fun i => (e i).hom) : IsProductOver (Q.ι ⋙ P) e := by
  intro z α g hg
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := he α (fun i => (g i).hom) hg
  exact ⟨ObjectProperty.homMk f, ⟨hf, fun i => ObjectProperty.hom_ext _ (hf' i)⟩, fun k hk =>
    ObjectProperty.hom_ext _ (hu k.hom ⟨hk.1, fun i => congrArg (fun f => f.hom) (hk.2 i)⟩)⟩

end Full

variable {D : Type u} [Category.{v} D] {P : D ⥤ FinPointed}

/-- **The nerve of a category of operators is an ∞-operad** if inert maps have coCartesian lifts,
each object is the relative product of its components, and each family of objects over `⟨1⟩` is the
family of components of an object. -/
theorem isInfinityOperad_projection
    (h₁ : ∀ (x : D) {b : FinPointed} (α : P.obj x ⟶ b), FinPointed.inert α →
      ∃ (y : D) (hy : P.obj y = b) (f : x ⟶ y), P.map f = α ≫ eqToHom hy.symm ∧
        IsCocartesianOver P f)
    (h₂ : ∀ x : D, ∃ (y : Fin (P.obj x) → D) (hy : ∀ i, P.obj (y i) = FinPointed.of 1)
      (e : ∀ i, x ⟶ y i), IsProductOver P e ∧ ∀ i, IsCocartesianOver P (e i) ∧
        P.map (e i) = FinPointed.proj (P.obj x) i ≫ eqToHom (hy i).symm)
    (h₃ : ∀ (n : ℕ) (y : Fin n → D) (hy : ∀ i, P.obj (y i) = FinPointed.of 1),
      ∃ (x : D) (hx : P.obj x = FinPointed.of n) (e : ∀ i, x ⟶ y i), ∀ i,
        IsCocartesianOver P (e i) ∧
          P.map (e i) = eqToHom hx ≫ FinPointed.proj n i ≫ eqToHom (hy i).symm) :
    IsInfinityOperad (projection P) := by
  refine ⟨innerFibrations_projection P, ?_, ?_, ?_⟩
  · rintro X ⟨g⟩ hg' hg
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective X
    obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : b = P.obj x := congrArg (fun s : ULift (ComposableArrows _ 0) => s.down.obj 0) hg
    obtain ⟨y, rfl, f, hf, hf'⟩ := h₁ x α hg'
    rw [eqToHom_refl, Category.comp_id] at hf
    subst hf
    exact ⟨_, δ_one_mk₁ f, projection_app_mk₁ P f, (isCocartesianEdge_projection_iff P f).2 hf'⟩
  · intro n X E hX hE
    obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective X
    obtain rfl : P.obj x = n := (projection_app_mk₀_eq_iff P).1 hX
    obtain ⟨y, hy, e, he, he'⟩ := h₂ x
    have hE' : ∀ i, ∃ (z : D) (f : x ⟶ z), E i = ComposableArrows.mk₁ f := fun i => by
      obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective ((nerve D).δ 0 (E i))
      exact ⟨z, exists_eq_mk₁ (hE i).1 hz⟩
    choose z f hf using hE'
    obtain rfl : E = fun i => ComposableArrows.mk₁ (f i) := funext hf
    have hw : ∀ i, ∃ w : y i ≅ z i, e i ≫ w.hom = f i := fun i => by
      obtain ⟨_, hz, hfi⟩ := (projection_app_mk₁_eq_iff P _ _).1 (hE i).2.1
      refine (he' i).1.exists_iso ((isCocartesianEdge_projection_iff P _).1 (hE i).2.2)
        ((hy i).trans hz.symm) ?_
      rw [(he' i).2, hfi, Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    choose w hw using hw
    exact (he.of_iso w hw).isDiscreteRelativeLimit_projection
  · intro n Y hY
    choose y hy using fun i => ComposableArrows.mk₀_surjective (Y i)
    obtain rfl : Y = fun i => ComposableArrows.mk₀ (y i) := funext hy
    have hy' := fun i => (projection_app_mk₀_eq_iff P).1 (hY i)
    obtain ⟨x, hx, e, he⟩ := h₃ n y hy'
    exact ⟨ComposableArrows.mk₀ x, fun i => ComposableArrows.mk₁ (e i),
      (projection_app_mk₀_eq_iff P).2 hx, fun i => ⟨δ_one_mk₁ _, δ_zero_mk₁ _,
        (projection_app_mk₁_eq_iff P _ _).2 ⟨hx, hy' i, (he i).2⟩,
        (isCocartesianEdge_projection_iff P _).2 (he i).1⟩⟩

end ComplementaryLemmas.OperatorNerve
