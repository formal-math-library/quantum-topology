/-
The squares of a certificate off the surface of the target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.TwinSigns
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCrossings

/-!
# Certificate squares

In a tetrahedron of the target two crossed edges on the same sides are joined by two slides.  So
the slide walks of a certificate close to walks with null left sides, and the bound on walks with
homotopic sides makes them null off the surface with a bound, on both sides.

## Main results

* `LowDimensionalTopology.Tower.SlideWalk.rim_track`: a walk to a crossed edge of its tetrahedron.
* `LowDimensionalTopology.Tower.IsPulledCut.certificate_square`: a square of a certificate.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

section Walks

variable {U : Type*} {F : U → U → U → Prop} {Y : U → U → Prop}

/-- Walks in the surface follow one another. -/
theorem SlideWalk.trans {p q r : U × U} {k k' : ℕ} {L R L' R' : List U}
    (h : SlideWalk F Y p q k L R) (h' : SlideWalk F Y q r k' L' R') :
    SlideWalk F Y p r (k + k') (L ++ L'.tail) (R ++ R'.tail) := by
  induction h with
  | single a b _ =>
    obtain ⟨l, hl⟩ := exists_eq_cons h'.ends.1
    obtain ⟨t, ht⟩ := exists_eq_cons h'.ends.2.2.1
    subst hl ht
    simpa using h'
  | @cons a b p q k L R hs _ ih =>
    simpa [Nat.add_right_comm k 1 k'] using SlideWalk.cons hs (ih h')

/-- Two walks with homotopic left sides: bounded moves off the surface on both sides. -/
theorem SlideWalk.moves_both (hX : IsMarking F Y) {Φ : ℕ → ℕ}
    (hfill : ∀ {p q : U × U} {k k' : ℕ} {l r l' r' : List U}, SlideWalk F Y p q k l r →
      SlideWalk F Y p q k' l' r' → (∃ i, MovesWithin F i r r') →
      MovesWithin (offFaces F Y) (Φ (k + k')) l l')
    {p q : U × U} {k k' : ℕ} {l r l' r' : List U} (h : SlideWalk F Y p q k l r)
    (h' : SlideWalk F Y p q k' l' r') (hl : ∃ i, MovesWithin F i l l') :
    MovesWithin (offFaces F Y) (Φ (k + k')) l l' ∧
      MovesWithin (offFaces F Y) (Φ (k + k')) r r' := by
  have hr := hfill (h.swap hX) (h'.swap hX) hl
  exact ⟨hfill h h' ⟨_, hr.imp fun _ _ _ hF => hF.1⟩, hr⟩

end Walks

variable {w : ℕ} {dY d d₁ : ℕ × List (List ℕ)}
  {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
  {y : Fin (tetraList dY).length × Fin 10 → ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
  {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {Vd : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}
  {L q : (Fin (d₁.1 + 1) → ℝ) →ₗ[ℝ] Fin (d.1 + 1) → ℝ}
  {f₁ : Fin (d₁.1 + 1) → Fin (dY.1 + 1)}
  {π₁ : Fin (d₁.1 + 1) → Fin (d₁.1 + 1) → List (Fin (dY.1 + 1))}
  {pos : Fin (dY.1 + 1) → Fin (dY.1 + 1) → Prop} {Φ : ℕ → ℕ}
  (hY : IsTetrahedronList dY)
  (hV : ∀ (t : Fin (tetraList dY).length) (b : Fin 4), cornerLabel (tetraList dY) t b = V t b)
  (hmark : IsMarking (listFace dY) (IsCrossed V y))
  (hswap : ∀ a b, IsCrossed V y a b → (pos b a ↔ ¬ pos a b))
  (hside : ∀ p q, IsSlide (listFace dY) (IsCrossed V y) p q → (pos p.1 p.2 ↔ pos q.1 q.2))

include hY hV hmark hswap hside

/-- **Two crossed edges of a tetrahedron on the same sides are two slides apart.** -/
theorem exists_slide_in_tetrahedron {e : Fin (tetraList dY).length} {a a' b b' : Fin (dY.1 + 1)}
    (he : a ∈ range (V e) ∧ a' ∈ range (V e) ∧ b ∈ range (V e) ∧ b' ∈ range (V e))
    (ha : IsCrossed V y a a') (hb : IsCrossed V y b b') (hpos : pos a a' ↔ pos b b') :
    SlideWalk (listFace dY) (IsCrossed V y) (a, a') (b, b') 2 [a, a, b] [a', b', b'] := by
  obtain ⟨ha₁, ha₂, hb₁, hb₂⟩ := he
  have hf : ∀ {u v z : Fin (dY.1 + 1)}, u ∈ range (V e) → v ∈ range (V e) → z ∈ range (V e) →
      listFace dY u v z := fun hu hv hz => (listFace_iff_exists hY hV).2 ⟨e, hu, hv, hz⟩
  have hab : ¬ IsCrossed V y a b := fun hab => by
    have s₁ : IsSlide (listFace dY) (IsCrossed V y) (a, a') (a, b) :=
      ⟨ha, hab, Or.inl ⟨rfl, hf ha₁ ha₂ hb₁⟩⟩
    have s₂ : IsSlide (listFace dY) (IsCrossed V y) (a, b) (b', b) :=
      ⟨hab, hmark.symm hb, Or.inr ⟨rfl, hf ha₁ hb₂ hb₁⟩⟩
    have h := (hside _ _ s₁).trans (hside _ _ s₂)
    have h' := (hswap b b' hb)
    tauto
  have hab' : IsCrossed V y a b' :=
    (hmark.even (hf ha₁ hb₁ hb₂)).2 ⟨fun h => absurd h hab, fun h => absurd hb h⟩
  have s₁ : IsSlide (listFace dY) (IsCrossed V y) (a, a') (a, b') :=
    ⟨ha, hab', Or.inl ⟨rfl, hf ha₁ ha₂ hb₂⟩⟩
  have s₂ : IsSlide (listFace dY) (IsCrossed V y) (a, b') (b, b') :=
    ⟨hab', hb, Or.inr ⟨rfl, hf ha₁ hb₁ hb₂⟩⟩
  exact .cons s₁ (.cons s₂ (.single b b' hb))

variable (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁) (hmono : Monotone Φ)
  (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l')

include hmono hfill

/-- **A walk from a twin pair to a crossed edge of its tetrahedron** with null left side is null
off the surface on both sides. -/
theorem SlideWalk.rim_track {a a' : Fin (d₁.1 + 1)} {κ : Fin (dY.1 + 1) × Fin (dY.1 + 1)}
    {k : ℕ} {l r : List (Fin (dY.1 + 1))} {e : Fin (tetraList dY).length} (hk : k ≤ w)
    (hsl : SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') κ k l r)
    (he : f₁ a ∈ range (V e) ∧ f₁ a' ∈ range (V e) ∧ κ.1 ∈ range (V e) ∧ κ.2 ∈ range (V e))
    (hl : ∃ n, MovesWithin (listFace dY) n l [f₁ a, κ.1]) :
    MovesWithin (offFaces (listFace dY) (IsCrossed V y)) ((Φ (6 * w + 6) + 6 * w + 6) ^ 3)
        l [f₁ a, κ.1] ∧
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) ((Φ (6 * w + 6) + 6 * w + 6) ^ 3)
        r [f₁ a', κ.2] := by
  have hW := exists_slide_in_tetrahedron hY hV hmark hswap hside he hsl.cross.1 hsl.cross.2
    (hsl.side_iff hside)
  obtain ⟨n, hn⟩ := hl
  obtain ⟨h₁, h₂⟩ := hsl.moves_both hmark hfill hW ⟨n + 1, hn.trans
    (MovesWithin.of_move (.repeated [] [κ.1] (f₁ a))).symm⟩
  have hle : Φ (k + 2) + 1 ≤ (Φ (6 * w + 6) + 6 * w + 6) ^ 3 := by
    have := hmono (show k + 2 ≤ 6 * w + 6 by omega)
    exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact ⟨(h₁.trans (.of_move (.repeated [] [κ.1] (f₁ a)))).mono hle,
    (h₂.trans (.of_move (.repeated [f₁ a'] [] κ.2))).mono hle⟩

include hU

/-- **A square of a certificate** with null left side is null off the surface on both sides. -/
theorem IsPulledCut.certificate_square {a a' b b' : Fin (d₁.1 + 1)}
    {κ κ' : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
    {l r l' r' : List (Fin (dY.1 + 1))} {e : Fin (tetraList dY).length}
    (hab : listFace d₁ a a b) (hab' : listFace d₁ a' a' b') (hne : a ≠ a') (hne' : b ≠ b')
    (htw : IsTwin q a a') (htw' : IsTwin q b b') (hk : k ≤ w) (hk' : k' ≤ w)
    (hsl : SlideWalk (listFace dY) (IsCrossed V y) (f₁ a, f₁ a') κ k l r)
    (hsl' : SlideWalk (listFace dY) (IsCrossed V y) (f₁ b, f₁ b') κ' k' l' r')
    (he : κ.1 ∈ range (V e) ∧ κ.2 ∈ range (V e) ∧ κ'.1 ∈ range (V e) ∧ κ'.2 ∈ range (V e))
    (hnull : ∃ n, MovesWithin (listFace dY) n
      (l.reverse ++ (π₁ a b).tail ++ l'.tail) [κ.1, κ'.1]) :
    MovesWithin (offFaces (listFace dY) (IsCrossed V y)) ((Φ (6 * w + 6) + 6 * w + 6) ^ 3)
        (l.reverse ++ (π₁ a b).tail ++ l'.tail) [κ.1, κ'.1] ∧
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) ((Φ (6 * w + 6) + 6 * w + 6) ^ 3)
        (r.reverse ++ (π₁ a' b').tail ++ r'.tail) [κ.2, κ'.2] := by
  obtain ⟨k₀, hk₀, l₀, r₀, hsl₀, hl₀, hr₀⟩ :=
    hU.slide a a' b b' hne htw htw' hne' hab hab'
  have hbig := ((hsl.reverse hmark).trans hsl₀).trans hsl'
  have hpos : pos κ.1 κ.2 ↔ pos κ'.1 κ'.2 :=
    hbig.side_iff hside
  have hW := exists_slide_in_tetrahedron hY hV hmark hswap hside he hsl.cross.2 hsl'.cross.2 hpos
  -- the sides of the slide field in place of the walks of the list
  have hrepl : ∀ {c : Fin (dY.1 + 1)} {l p l₀ : List (Fin (dY.1 + 1))}
      (l' : List (Fin (dY.1 + 1))), l.head? = some c → p.head? = some c → l₀.head? = some c →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) w p l₀ →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) w (l.reverse ++ p.tail ++ l')
        (l.reverse ++ l₀.tail ++ l') := fun l' hl hp hl₀ h => by
    obtain ⟨u, rfl⟩ := exists_eq_cons hl
    obtain ⟨p, rfl⟩ := exists_eq_cons hp
    obtain ⟨v, rfl⟩ := exists_eq_cons hl₀
    simpa using h.congr u.reverse l'
  have h₁ := hrepl l'.tail hsl.ends.1 (hU.isWalkMap.ends a b).1 hsl₀.ends.1 hl₀
  have h₂ := hrepl r'.tail hsl.ends.2.2.1 (hU.isWalkMap.ends a' b').1 hsl₀.ends.2.2.1 hr₀
  obtain ⟨n, hn⟩ := hnull
  obtain ⟨h₃, h₄⟩ := hbig.moves_both hmark hfill hW
    ⟨_, (h₁.imp fun _ _ _ hF => hF.1).symm.trans (hn.trans
      (MovesWithin.of_move (.repeated [] [κ'.1] κ.1)).symm)⟩
  have hle : w + (Φ (k + k₀ + k' + 2) + 1) ≤ (Φ (6 * w + 6) + 6 * w + 6) ^ 3 := by
    have := hmono (show k + k₀ + k' + 2 ≤ 6 * w + 6 by omega)
    exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact ⟨(h₁.trans (h₃.trans (.of_move (.repeated [] [κ'.1] κ.1)))).mono hle,
    (h₂.trans (h₄.trans (.of_move (.repeated [κ.2] [] κ'.2)))).mono hle⟩

end LowDimensionalTopology.Tower
