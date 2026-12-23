/-
Morphisms scaling the chains of a scheme with chains as points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ModelMaps
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Scaling

/-!
# The torus acting on a scheme of chains

Units attached naturally to the points of a scheme `G` over `ℂ`, compatible with `z`, give a
morphism `G ×_ℂ Y → Y` scaling the chain.  For the multiplicative group and the weights of the
source this is the torus action.  A closed subscheme whose condition the scalings keep is stable.

## Main results

* `CautisKamnitzer.exists_scaleHom`
* `AlgebraicGeometry.exists_lift_of_points`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

namespace AlgebraicGeometry

/-- A morphism over `ℂ` all whose points factor through a monomorphism factors through it. -/
theorem exists_lift_of_points {W X Y : Scheme.{0}} {w : W ⟶ Spec (.of ℂ)} {p : Y ⟶ Spec (.of ℂ)}
    (ι : X ⟶ Y) [Mono ι] (f : W ⟶ Y) (hf : f ≫ p = w)
    (h : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints w A),
      ∃ k, g.1 ≫ f = k ≫ ι) :
    ∃ l : W ⟶ X, l ≫ ι = f := by
  choose k hk using h
  obtain ⟨l, hl, hpts⟩ := exists_hom_of_natural (p := w) (p' := ι ≫ p)
    (fun A _ _ g => ⟨k A g, by rw [← Category.assoc, ← hk, Category.assoc, hf, g.2]⟩)
    fun A B _ _ _ _ e g g' he => (cancel_mono ι).1 ((hk B g').symm.trans (by
      show g'.1 ≫ f = (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ k A g) ≫ ι
      rw [he, Category.assoc, hk, Category.assoc]))
  refine ⟨l, eq_of_forall_complexAlgebraPoints (p := w) fun A _ _ g => ?_⟩
  rw [← Category.assoc, ← hpts, ← hk]

end AlgebraicGeometry

namespace CautisKamnitzer

variable {N n : ℕ} {G Y : Scheme.{0}} {r : G ⟶ Spec (.of ℂ)} {p : Y ⟶ Spec (.of ℂ)}

/-- Natural units on the points of `G` compatible with `z` give the morphism `G ×_ℂ Y → Y` scaling
the chains. -/
theorem exists_scaleHom (P : PointsModel N n p)
    (u : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints r A → Fin 2 × Fin N → Aˣ)
    (c : ∀ (A : Type) [CommRing A] [Algebra ℂ A], complexAlgebraPoints r A → Aˣ)
    (hu : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (t : complexAlgebraPoints r A),
      IsShiftCompatible (u A t) (c A t))
    (hnat : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
      (t : complexAlgebraPoints r A) (t' : complexAlgebraPoints r B),
        t'.1 = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ t.1 →
          ∀ i, u B t' i = Units.map (f.toRingHom : A →* B) (u A t i)) :
    ∃ act : pullback r p ⟶ Y, act ≫ p = pullback.snd r p ≫ p ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A]
        (g : complexAlgebraPoints (pullback.snd r p ≫ p) A) (t : complexAlgebraPoints r A)
        (y y' : complexAlgebraPoints p A), t.1 = g.1 ≫ pullback.fst r p →
          y.1 = g.1 ≫ pullback.snd r p → y'.1 = g.1 ≫ act →
            P.pointsEquiv A y' = (P.pointsEquiv A y).scale (hu A t) := by
  have hfst : pullback.fst r p ≫ r = pullback.snd r p ≫ p := pullback.condition
  choose G₁ hG₁ using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (g : complexAlgebraPoints (pullback.snd r p ≫ p) A) =>
      exists_point_comp (pullback.fst r p) hfst g
  choose G₂ hG₂ using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (g : complexAlgebraPoints (pullback.snd r p ≫ p) A) =>
      exists_point_comp (pullback.snd r p) rfl g
  obtain ⟨act, hact, hpts⟩ := exists_hom_of_natural (p := pullback.snd r p ≫ p) (p' := p)
    (fun A _ _ g => (P.pointsEquiv A).symm
      ((P.pointsEquiv A (G₂ A _ _ g)).scale (hu A (G₁ A _ _ g))))
    fun A B _ _ _ _ f g g' e => by
      rw [← pointsEquiv_symm_map P f]
      refine congrArg (fun L => ((P.pointsEquiv B).symm L).1) ?_
      have e₁ := hnat A B f (G₁ A _ _ g) (G₁ B _ _ g') (by rw [hG₁, hG₁, e, Category.assoc])
      have e₂ := pointsEquiv_eq_map P f (G₂ A _ _ g) (G₂ B _ _ g')
        (by rw [hG₂, hG₂, e, Category.assoc])
      have h' : IsShiftCompatible
          (fun i => Units.map (f.toRingHom : A →* B) (u A (G₁ A _ _ g) i))
          (Units.map (f.toRingHom : A →* B) (c A (G₁ A _ _ g))) := fun b j hj => by
        show Units.map (f.toRingHom : A →* B) (u A (G₁ A _ _ g) (b, ⟨j + 1, hj⟩)) = _
        rw [hu A (G₁ A _ _ g) b j hj, map_mul]
      rw [Chain.scale_map _ _ _ h', ← e₂]
      refine Chain.ext (funext fun i => ?_)
      show ((P.pointsEquiv B (G₂ B _ _ g')).space i).map _ =
        ((P.pointsEquiv B (G₂ B _ _ g')).space i).map _
      rw [funext e₁]
  refine ⟨act, hact, fun A _ _ g t y y' ht hy hy' => ?_⟩
  obtain rfl : t = G₁ A _ _ g := Subtype.ext (ht.trans (hG₁ A _ _ g).symm)
  obtain rfl : y = G₂ A _ _ g := Subtype.ext (hy.trans (hG₂ A _ _ g).symm)
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext (hy'.trans (hpts A g).symm)

end CautisKamnitzer
