import Canon.Lemmas.BordismPresentation.StringNet.Value.Cut
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineTurn

/-!
# Words for the cut at an end of an edge

Rotation and composition of values with legs in terms of the operations on words, a morphism on
one letter carried along a rotation, and the arrangement of the legs at a cut with one leg on it.

## Main results

* `BordismPresentation.StringNets.turn_insert`: a rotation past a morphism on one letter.
* `BordismPresentation.StringNets.glue_rot_eq`: two vertices across a cut with one leg.
* `BordismPresentation.StringNets.isCutLegs_singleton`: the legs at a cut with one leg on it.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A morphism on one letter is carried along a rotation past it. -/
theorem turn_insert {P Q U U' A : List (C × Bool)} {x y : C × Bool} {L L' M M' : List (C × Bool)}
    (c : 𝟙_ C ⟶ lineObj L) (g : listObj lineLetter [x] ⟶ listObj lineLetter [y])
    (k : L = P ++ ([x] ++ Q)) (k' : L' = P ++ ([y] ++ Q))
    (eU : U = P ++ [x]) (eU' : U' = P ++ [y]) (eA : A = Q ++ P)
    (h : L = U ++ Q) (h₁ : M = Q ++ U) (h' : L' = U' ++ Q) (h₁' : M' = Q ++ U')
    (l : M = A ++ ([x] ++ [])) (l' : M' = A ++ ([y] ++ [])) :
    linePairing.turn U' Q h' h₁' (c ≫ inWord (o := lineLetter) P Q k k' g) =
      linePairing.turn U Q h h₁ c ≫ inWord (o := lineLetter) A [] l l' g := by
  subst eU eU' eA
  have key := linePairing.turn_comp (U := Q) (V := P ++ [x]) (V' := P ++ [y]) (T := P) (B := Q)
    (A := Q ++ P) (W := []) h₁ h h₁' h' l l' rfl k k' (by simp) (by simp) (by simp)
    (linePairing.turn (P ++ [x]) Q h h₁ c) g
  rw [turn_turn] at key
  rw [← key]
  exact turn_turn _ _ _ _ _

/-- The rotation of values with legs is the turn of their colours. -/
theorem legCalculus_rot_eq (U V : List (Leg C)) (a : 𝟙_ C ⟶ legsObj (U ++ V)) :
    legCalculus.rot U V a =
      linePairing.turn (U.map Leg.colour) (V.map Leg.colour) List.map_append List.map_append a := by
  have e : ∀ {U' V' L M : List (C × Bool)} (ha : L = U' ++ V') (hb : V' ++ U' = M)
      (x : 𝟙_ C ⟶ lineObj L),
      lineCalculus.cast hb (rotateBy U' V' (lineCalculus.cast ha x)) =
        linePairing.turn U' V' ha hb.symm x := by
    intro U' V' L M ha hb x
    subst ha hb
    exact rotateBy_eq U' V' x
  exact e List.map_append List.map_append.symm a

/-- The composite of values along one leg. -/
theorem legCalculus_glue_eq (U X W : List (Leg C)) (a : 𝟙_ C ⟶ legsObj (U ++ X))
    (b : 𝟙_ C ⟶ legsObj (revFlip flipLeg X ++ W))
    (k : (U ++ X).map Leg.colour = U.map Leg.colour ++ (X.map Leg.colour ++ []))
    (k' : (U ++ W).map Leg.colour = U.map Leg.colour ++ (W.map Leg.colour ++ []))
    (h : (revFlip flipLeg X ++ W).map Leg.colour =
      revFlip opposite (X.map Leg.colour) ++ W.map Leg.colour) :
    legCalculus.glue U X W a b = a ≫ inWord (o := lineLetter) (U.map Leg.colour) [] k k'
      (linePairing.bend (X.map Leg.colour) h b) := by
  have e : ∀ {U' X' W' L M N : List (C × Bool)} (ha : L = U' ++ X')
      (hb : M = oppositeLine X' ++ W') (hc : U' ++ W' = N) (x : 𝟙_ C ⟶ lineObj L)
      (y : 𝟙_ C ⟶ lineObj M) (k : L = U' ++ (X' ++ [])) (k' : N = U' ++ (W' ++ []))
      (h : M = revFlip opposite X' ++ W'),
      lineCalculus.cast hc
          (glueLines U' X' W' (lineCalculus.cast ha x) (lineCalculus.cast hb y)) =
        x ≫ inWord (o := lineLetter) U' [] k k' (linePairing.bend X' h y) := by
    intro U' X' W' L M N ha hb hc x y k k' h
    subst ha hb hc
    exact glueLines_eq _ _ _ _ _ _ _ _
  exact e _ _ _ a b _ _ _

/-- A rotation between transports is a turn. -/
theorem cast_rot_cast {U V M M' : List (Leg C)} {L : List (C × Bool)} (e : L = M.map Leg.colour)
    (p : M = U ++ V) (p' : V ++ U = M') (f : 𝟙_ C ⟶ lineObj L)
    (h : L = U.map Leg.colour ++ V.map Leg.colour)
    (h' : M'.map Leg.colour = V.map Leg.colour ++ U.map Leg.colour) :
    legCalculus.cast p' (legCalculus.rot U V (legCalculus.cast p (f ≫ castLine e))) =
      linePairing.turn (U.map Leg.colour) (V.map Leg.colour) h h' f := by
  subst e p p'
  refine Eq.trans (congrArg (legCalculus.rot U V) ?_) (legCalculus_rot_eq U V f)
  exact Category.comp_id _

/-- **Two vertices across a cut with one leg**, the lower one read past that leg. -/
theorem glue_rot_eq {Lp Lq : List (Leg C)} {x t : Leg C} {P Q L₁ L₀ B : List (C × Bool)}
    (hP : Lp.map Leg.colour = P) (hQ : Lq.map Leg.colour = Q) (c : 𝟙_ C ⟶ lineObj L₁)
    (a : 𝟙_ C ⟶ lineObj B) (e₁ : L₁ = (Lp ++ x :: Lq).map Leg.colour)
    (e₀ : L₀ = (Lp ++ t :: Lq).map Leg.colour)
    (ea : B = (revFlip flipLeg [x] ++ [t]).map Leg.colour)
    (k : L₁ = P ++ ([x.colour] ++ Q)) (k' : L₀ = P ++ ([t.colour] ++ Q))
    (h : B = revFlip opposite [x.colour] ++ [t.colour])
    (p₁ : Lp ++ x :: Lq = (Lp ++ [x]) ++ Lq) (p₁' : Lq ++ (Lp ++ [x]) = (Lq ++ Lp) ++ [x])
    (p₀ : Lp ++ t :: Lq = (Lp ++ [t]) ++ Lq) (p₀' : Lq ++ (Lp ++ [t]) = (Lq ++ Lp) ++ [t]) :
    legCalculus.glue (Lq ++ Lp) [x] [t]
        (legCalculus.cast p₁' (legCalculus.rot (Lp ++ [x]) Lq
          (legCalculus.cast p₁ (c ≫ castLine e₁))))
        (a ≫ castLine ea) =
      legCalculus.cast p₀' (legCalculus.rot (Lp ++ [t]) Lq
        (legCalculus.cast p₀ ((c ≫ inWord (o := lineLetter) P Q k k'
          (linePairing.bend [x.colour] h a)) ≫ castLine e₀))) := by
  subst hP hQ e₁ e₀ ea
  erw [Category.comp_id a]
  refine (legCalculus_glue_eq _ _ _ _ _ (by simp) (by simp) (by simp [revFlip, flipLeg])).trans ?_
  rw [cast_rot_cast _ p₁ p₁' c (by simp) (by simp), cast_rot_cast _ p₀ p₀' _ (by simp) (by simp)]
  exact (turn_insert (x := x.colour) (y := t.colour) (U := (Lp ++ [x]).map Leg.colour)
    (U' := (Lp ++ [t]).map Leg.colour) (A := (Lq ++ Lp).map Leg.colour)
    (M := ((Lq ++ Lp) ++ [x]).map Leg.colour) (M' := ((Lq ++ Lp) ++ [t]).map Leg.colour)
    c (linePairing.bend [x.colour] h a) k k' (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp)
    (by simp)).symm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A rotation that keeps the last of different items keeps all. -/
theorem eq_of_isRotated_append_singleton {α : Type*} {A B : List α} {x : α}
    (hn : (A ++ [x]).Nodup) (h : (A ++ [x]) ~r (B ++ [x])) : A = B := by
  obtain ⟨n, hr⟩ := h
  have hlen : A.length = B.length := by simpa using congrArg List.length hr
  have hlast : ((A ++ [x]).rotate n)[A.length]'(by simp) = x := by
    simp [hr, hlen]
  rw [List.getElem_rotate] at hlast
  have h2 := (hn.getElem_inj_iff (i := (A.length + n) % (A ++ [x]).length) (j := A.length)
    (hi := Nat.mod_lt _ (by simp)) (hj := by simp)).1 (hlast.trans (by simp))
  have h0 : n % (A ++ [x]).length = 0 := by
    simp only [List.length_append, List.length_singleton] at h2 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show A.length < A.length + 1 by omega)] at h2
    have hm := Nat.mod_lt n (show A.length + 1 > 0 by omega)
    rcases Nat.lt_or_ge (A.length + n % (A.length + 1)) (A.length + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h2
      omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h2
      omega
  rw [← List.rotate_mod, h0, List.rotate_zero] at hr
  exact List.append_cancel_right hr

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {n : ℂ} {b : ℝ}

/-- **The legs at a cut with one leg on the line**, and one on the upper side. -/
theorem isCutLegs_singleton (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hn : n ≠ 0) (hl : ∃ m ∈ interior Q, (conj n * m).re = b) {A : List (Leg C)} {x t : Leg C}
    (H₁ : HasLegs G.toGraphData h (Q ∩ lowerSide n b) (A ++ [x]))
    (H₂ : HasLegs G.toGraphData h (Q ∩ upperSide n b) [flipLeg x, t])
    (hfr : ∀ z ∈ frontier Q, h z ∈ G.support → (conj n * z).re ≠ b)
    (hA : ∀ y ∈ A, (conj n * y.point).re ≠ b) (hx : (conj n * x.point).re = b) :
    IsCutLegs Q n b A [x] [t] := by
  obtain ⟨V, X, W, hc, r₁, r₂, -⟩ := exists_cutLegs G hd hQ hn hl H₁ H₂ hfr
  have hnd : (A ++ [x]).Nodup := H₁.nodup.of_map _
  have hVX := r₁.nodup_iff.1 hnd
  have hsub : ∀ y ∈ X, y = x := fun y hy => by
    rcases List.mem_append.1 (r₁.mem_iff.2 (List.mem_append_right V hy)) with h' | h'
    · exact absurd (hc.interior_line y hy).2 (hA y h')
    · exact List.mem_singleton.1 h'
  have hxX : x ∈ X := by
    rcases List.mem_append.1 (r₁.mem_iff.1 (List.mem_append_right A List.mem_cons_self)) with
      h' | h'
    · exact absurd hx (hc.off_line x (List.mem_append_left _ h'))
    · exact h'
  have hX : X = [x] := by
    rcases X with - | ⟨y, - | ⟨y', X⟩⟩
    · exact absurd hxX (by simp)
    · rw [hsub y List.mem_cons_self]
    · have := (List.nodup_cons.1 hVX.of_append_right).1
      exact absurd (by rw [hsub y List.mem_cons_self, hsub y' (by simp)]; simp) this
  subst hX
  obtain rfl := eq_of_isRotated_append_singleton hnd r₁
  have hr₂ : revFlip flipLeg [x] ++ W = flipLeg x :: W := by simp [revFlip]
  rw [hr₂] at r₂
  have hlen : W.length = 1 := by simpa using r₂.perm.length_eq.symm
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hlen
  have hw := r₂.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact absurd (show (conj n * (flipLeg x).point).re = b from hx)
      (hc.off_line _ (List.mem_append_right _ List.mem_cons_self))
  · exact hc

end BordismPresentation.StringNets
