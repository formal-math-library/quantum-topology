import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.Action

/-!
# Triples of points

Let `X ⟶ S` be a morphism.  The products over `S` of three factors are cartesian squares in several
ways.
-/

universe v u

open CategoryTheory Limits

namespace ComplementaryLemmas.KernelConvolution

variable {C : Type u} [Category.{v} C]

/-- A square is cartesian if every pair of compatible maps comes from exactly one map. -/
lemma isPullback_of_existsUnique {P X Y Z : C} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) (h : ∀ {T : C} (x : T ⟶ X) (y : T ⟶ Y), x ≫ f = y ≫ g →
      ∃! t : T ⟶ P, t ≫ p = x ∧ t ≫ q = y) : IsPullback p q f g :=
  ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => (h s.fst s.snd s.condition).choose)
    (fun s => (h s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (h s.fst s.snd s.condition).choose_spec.1.2)
    fun s m h₁ h₂ => (h s.fst s.snd s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩

variable {X S : C} {f : X ⟶ S} {Γ Y : C} {π₁ π₂ : Γ ⟶ X}

/-- The triple `(x, y, z)` is given by `(x, z)` and `y`. -/
lemma isPullback_triple (hΓ : IsPullback π₁ π₂ f f) {p q m : Y ⟶ Γ}
    (hY : IsPullback p q π₂ π₁) (h₁ : m ≫ π₁ = p ≫ π₁) (h₂ : m ≫ π₂ = q ≫ π₂) :
    IsPullback m (p ≫ π₂) (π₁ ≫ f) f := by
  refine isPullback_of_existsUnique (by rw [reassoc_of% h₁, Category.assoc, hΓ.w])
    fun {T} s y e => ?_
  obtain ⟨p', hp₁, hp₂⟩ := hΓ.exists_lift (s ≫ π₁) y (by rw [Category.assoc, e])
  obtain ⟨q', hq₁, hq₂⟩ := hΓ.exists_lift y (s ≫ π₂) (by rw [Category.assoc, ← hΓ.w, e])
  obtain ⟨t, rfl, rfl⟩ := hY.exists_lift p' q' (by rw [hp₂, hq₁])
  simp only [Category.assoc] at hp₁ hp₂ hq₁ hq₂
  refine ⟨t, ⟨hΓ.hom_ext ?_ ?_, hp₂⟩, fun r hr => hY.hom_ext (hΓ.hom_ext ?_ ?_) (hΓ.hom_ext ?_ ?_)⟩
  · rw [Category.assoc, h₁, hp₁]
  · rw [Category.assoc, h₂, hq₂]
  · rw [Category.assoc, Category.assoc, hp₁, ← h₁, reassoc_of% hr.1]
  · rw [Category.assoc, Category.assoc, hp₂, hr.2]
  · rw [Category.assoc, Category.assoc, hq₁, ← hY.w, hr.2]
  · rw [Category.assoc, Category.assoc, hq₂, ← h₂, reassoc_of% hr.1]

variable [HasPullbacks C] {W Q : C} {a : W ⟶ X} {b : W ⟶ Q} {g : Q ⟶ S} {T : C}

/-- The triple `(x, y, q)` is given by `(x, y)` and `q`. -/
lemma IsComposite.isPullback_left (hW : IsPullback a b f g) {u : T ⟶ pullback f f} {w' w : T ⟶ W}
    (h : IsComposite f a b u w' w) (sq : IsPullback w (u ≫ pullback.snd f f) (a ≫ f) f) :
    IsPullback u (w ≫ b) (pullback.fst f f ≫ f) g := by
  refine isPullback_of_existsUnique (by rw [reassoc_of% h.fst, hW.w, Category.assoc])
    fun {T'} s y e => ?_
  obtain ⟨x, hx₁, hx₂⟩ := hW.exists_lift (s ≫ pullback.fst f f) y (by rw [Category.assoc, e])
  obtain ⟨t, rfl, ht⟩ := sq.exists_lift x (s ≫ pullback.snd f f)
    (by rw [reassoc_of% hx₁, pullback.condition, Category.assoc])
  refine ⟨t, ⟨pullback.hom_ext ?_ ?_, by rw [← hx₂, Category.assoc]⟩, fun r hr =>
    sq.hom_ext (hW.hom_ext ?_ ?_) ?_⟩
  · rw [Category.assoc, h.fst, ← hx₁, Category.assoc]
  · rw [Category.assoc, ht]
  · rw [hx₁, ← hr.1, Category.assoc, Category.assoc, h.fst]
  · rw [hx₂, ← hr.2, Category.assoc]
  · rw [ht, ← hr.1, Category.assoc]

/-- The triple `(x, y, z)` is given by `(y, z)` and `(x, z)`. -/
lemma IsComposite.isPullback_right {u v w : T ⟶ pullback f f}
    (h : IsComposite f (pullback.fst f f) (pullback.snd f f) u v w)
    (sq : IsPullback w (u ≫ pullback.snd f f) (pullback.fst f f ≫ f) f) :
    IsPullback v w (pullback.snd f f) (pullback.snd f f) := by
  refine isPullback_of_existsUnique h.rest fun {T'} s y e => ?_
  obtain ⟨t, rfl, ht⟩ := sq.exists_lift y (s ≫ pullback.fst f f)
    (by rw [pullback.condition, ← reassoc_of% e, Category.assoc, pullback.condition])
  refine ⟨t, ⟨pullback.hom_ext ?_ ?_, rfl⟩, fun r hr => sq.hom_ext hr.2 ?_⟩
  · rw [Category.assoc, ← h.snd, ht]
  · rw [Category.assoc, h.rest, e, Category.assoc]
  · rw [ht, ← hr.1, Category.assoc, h.snd]

end ComplementaryLemmas.KernelConvolution
