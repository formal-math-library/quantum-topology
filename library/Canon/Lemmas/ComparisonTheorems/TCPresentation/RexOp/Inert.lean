/-
The coCartesian 1-cells of the category of operators over the inert maps.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.CoCartesian
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Strings

/-!
# Projections of families are coCartesian

In the category of operators of finitely cocomplete linear categories, a 1-cell that forgets some
members of a family and keeps the others is coCartesian.

* `ComparisonTheorems.TCPresentation.RexOp.isCoCartesianCell_of_comap`
-/

universe w

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open InfinityCat (FinPtd)

namespace RexOp

variable {k : Type w} [CommRing k]

/-- The functor that forgets some of the variables is full. -/
theorem full_comap {I J : Type} {C : I → Type (w + 1)} [∀ i, Category.{w} (C i)]
    [∀ i, HasZeroMorphisms (C i)] {e : J → I} (he : Function.Injective e) :
    (Pi.comap C e).Full := by
  classical
  refine ⟨fun {x y} g => ?_⟩
  have h : ∀ i, ∃ u : x i ⟶ y i, ∀ j, e j = i → g j ≍ u := fun i => by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨g j, fun j' h => by rw [he h]⟩
    · exact ⟨0, fun j h => absurd ⟨j, h⟩ hi⟩
  choose u hu using h
  exact ⟨u, funext fun j => (eq_of_heq (hu (e j) j rfl)).symm⟩

/-- Some members of a family, in some order. -/
abbrev select (X : RexOp.{w} k) {m : ℕ} (e : Fin m → Fin X.size) : RexOp.{w} k :=
  ⟨m, fun j => X.cat (e j)⟩

variable {X : RexOp.{w} k} {m : ℕ} {e : Fin m → Fin X.size}

/-- The selected members of a family can be put back in their places. -/
theorem exists_section (he : Function.Injective e) :
    ∃ σ : X.select e ⟶ X, (∀ j, σ.index j = some (e j)) ∧
      ∀ j, σ.functor ⋙ Pi.eval (fun i => (X.cat i : Type (w + 1))) (e j) =
        Pi.eval (fun j => (X.cat (e j) : Type (w + 1))) j := by
  have h : ∀ i, ∃ G : (∀ j : {j : Fin m // some (e j) = some i}, X.cat (e j)) ⥤ X.cat i,
      IsRightExactMultilinear k G ∧ ∀ (j : Fin m), e j = i →
        Pi.comap (fun j => (X.cat (e j) : Type (w + 1))) Subtype.val ⋙ G ≍
          Pi.eval (fun j => (X.cat (e j) : Type (w + 1))) j := fun i => by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨Pi.eval (fun j' : {j' : Fin m // some (e j') = some (e j)} =>
        (X.cat (e j') : Type (w + 1))) ⟨j, rfl⟩, isRightExactMultilinear_eval _ fun j' =>
          Subtype.ext (he (Option.some_injective _ j'.2)), fun j' h => ?_⟩
      obtain rfl := he h
      rfl
    · exact ⟨(Functor.const _).obj (X.nonempty_cat i).some,
        fun j => absurd ⟨j.1, Option.some_injective _ j.2⟩ hi, fun j h => absurd ⟨j, h⟩ hi⟩
  choose G hG hG' using h
  exact ⟨Hom.ofFamily (fun j => some (e j)) G hG, fun _ => rfl,
    fun j => eq_of_heq (hG' (e j) j rfl)⟩

/-- A 1-cell that forgets some members of a family is coCartesian. -/
theorem isCoCartesianCell_of_comap (he : Function.Injective e) {f : X ⟶ X.select e}
    (hf : ∀ i j, f.index i = some j ↔ i = e j)
    (hf' : f.functor = Pi.comap (fun i => (X.cat i : Type (w + 1))) e) :
    IsCoCartesianCell (π₀ := fun X : RexOp.{w} k => FinPtd.of.{w + 2} X.size)
      (fun {_ _} f => Hom.index f) f := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_section he
  have hσf : σ.functor ⋙ f.functor = 𝟭 _ := by
    rw [hf']
    exact Functor.pi_ext _ _ hσ'
  refine ⟨fun {Z} h b hb => ?_, fun {Z} g g' _ => ?_⟩
  · have hb' : (σ ≫ h).index = b := funext fun j => by
      change (σ.index j).bind h.index = b j
      rw [hσ j, ← hb]
      change (f.index (e j)).bind b = b j
      rw [(hf (e j) j).2 rfl, Option.bind_some]
    refine ⟨σ ≫ h, hb', ⟨eqToIso (hom_ext ((congrArg (f.index ≫ ·) hb').trans hb)
      (Functor.pi_ext _ _ fun l => ?_))⟩⟩
    obtain ⟨G, -, hG⟩ := h.2 l
    have h₁ : h.functor ⋙ Pi.eval (fun l => (Z.cat l : Type (w + 1))) l =
      Pi.comap (fun i => (X.cat i : Type (w + 1))) Subtype.val ⋙ G := hG
    have h₂ : (f.functor ⋙ σ.functor) ⋙ Pi.comap (fun i => (X.cat i : Type (w + 1)))
        (Subtype.val : {i // h.index i = some l} → Fin X.size) = Pi.comap _ Subtype.val := by
      refine Functor.pi_ext _ _ fun i => ?_
      obtain ⟨i, hi⟩ := i
      rw [← hb] at hi
      obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 hi
      obtain rfl := (hf i j).1 hj
      exact (congrArg (f.functor ⋙ ·) (hσ' j)).trans
        (congrArg (· ⋙ Pi.eval (fun j => (X.cat (e j) : Type (w + 1))) j) hf')
    change (f.functor ⋙ σ.functor) ⋙ h.functor ⋙ Pi.eval _ l = _
    rw [h₁]
    exact congrArg (· ⋙ G) h₂
  · have : f.functor.Full := hf' ▸ full_comap he
    have : f.functor.EssSurj := Functor.essSurj_of_surj fun y =>
      ⟨σ.functor.obj y, Functor.congr_obj hσf y⟩
    have hindex : ∀ {g g' : X.select e ⟶ Z}, (f ≫ g).index = (f ≫ g').index → g.index = g'.index :=
      fun {g g'} h => funext fun j => by
        have := congrFun h (e j)
        change (f.index (e j)).bind g.index = (f.index (e j)).bind g'.index at this
        rwa [(hf (e j) j).2 rfl] at this
    have : (Bicategory.precomp Z f).Full := ⟨fun {g g'} β => by
      obtain ⟨θ, hθ, -⟩ := existsUnique_whiskerLeft_eq f.functor β.natTrans
      exact ⟨⟨θ, hindex β.2⟩, hom₂_ext hθ⟩⟩
    have : (Bicategory.precomp Z f).Faithful := ⟨fun {g g'} θ θ' h => by
      obtain ⟨_, -, huniq⟩ := existsUnique_whiskerLeft_eq f.functor
        (G := g.functor) (G' := g'.functor) (Functor.whiskerLeft f.functor θ.natTrans)
      exact hom₂_ext ((huniq _ rfl).trans (huniq _ (congrArg Hom₂.natTrans h).symm).symm)⟩
    exact (Functor.FullyFaithful.ofFullyFaithful (Bicategory.precomp Z f)).isoEquiv.bijective

/-- A 1-cell that sends a family to some of its members is coCartesian. -/
theorem isCoCartesianCell_of_heq (he : Function.Injective e) {Y : Fin m → RexCat.{w, w, w + 1} k}
    {f : X ⟶ (⟨m, Y⟩ : RexOp.{w} k)} (hf : ∀ i j, f.index i = some j ↔ i = e j)
    (hY : ∀ j, Y j = X.cat (e j))
    (hf' : ∀ j, f.functor ⋙ Pi.eval (fun j => (Y j : Type (w + 1))) j ≍
      Pi.eval (fun i => (X.cat i : Type (w + 1))) (e j)) :
    IsCoCartesianCell (π₀ := fun X : RexOp.{w} k => FinPtd.of.{w + 2} X.size)
      (fun {_ _} f => Hom.index f) f := by
  obtain rfl : Y = fun j => X.cat (e j) := funext hY
  exact isCoCartesianCell_of_comap he hf (Functor.pi_ext _ _ fun j => eq_of_heq (hf' j))

end RexOp

end ComparisonTheorems.TCPresentation
