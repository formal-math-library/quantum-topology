import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Value.Comap
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus

/-!
# The calculus of values on legs

The calculus of values with signed colours, pulled back to legs, is the one in which values of
graphs in pieces are rotated and composed at cuts.

## Main definitions and results

* `BordismPresentation.StringNets.legCalculus`: the calculus on legs.
* `BordismPresentation.StringNets.Turned`: two values with legs differ by a rotation.
* `BordismPresentation.StringNets.hasValue_rot`, `hasValue_glue`: the rules for rotation and cuts.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The leg seen from the other side. -/
abbrev flipLeg (x : Leg C) : Leg C :=
  ⟨x.point, opposite x.colour⟩

/-- The calculus of values on legs. -/
def legCalculus : GlueCalculus.{u, v} (Leg C) :=
  lineCalculus.comap Leg.colour flipLeg (fun _ => rfl) fun x => by simp [flipLeg, opposite]

/-- A transport of values in the calculus is a composite with an identity of lines. -/
theorem lineCalculus_cast {L L' : List (C × Bool)} (h : L = L') (a : 𝟙_ C ⟶ lineObj L) :
    (lineCalculus (C := C)).cast h a = a ≫ castLine h := by
  subst h
  exact (Category.comp_id a).symm

/-- A transport of values on legs is a composite with an identity of lines. -/
theorem legCalculus_cast {L L' : List (Leg C)} (h : L = L') (a : 𝟙_ C ⟶ legsObj L) :
    (legCalculus (C := C)).cast h a = a ≫ castLine (congrArg (List.map Leg.colour) h) := by
  subst h
  exact (Category.comp_id a).symm

/-- Two values with legs differ by a rotation. -/
def Turned (x y : Σ L : List (Leg C), legCalculus.Val L) : Prop :=
  ∃ (U V : List (Leg C)) (a : legCalculus.Val (U ++ V)),
    x = ⟨U ++ V, a⟩ ∧ y = ⟨V ++ U, legCalculus.rot U V a⟩

/-- Transports do not change a value with legs. -/
theorem sigma_cast {L L' : List (Leg C)} (e : L = L') (a : legCalculus.Val L) :
    (⟨L', legCalculus.cast e a⟩ : Σ L : List (Leg C), legCalculus.Val L) = ⟨L, a⟩ := by
  subst e
  rfl

theorem Turned.refl (x : Σ L : List (Leg C), legCalculus.Val L) : Turned x x :=
  ⟨[], x.1, x.2, rfl, by
    rw [show legCalculus.rot [] x.1 x.2 = legCalculus.cast (List.append_nil x.1).symm x.2 from
      legCalculus.rot_nil x.1 x.2, sigma_cast]⟩

theorem Turned.symm {x y : Σ L : List (Leg C), legCalculus.Val L} (h : Turned x y) :
    Turned y x := by
  obtain ⟨U, V, a, rfl, rfl⟩ := h
  exact ⟨V, U, _, rfl, by rw [legCalculus.rot_rot]⟩

/-- Two rotations make one when the second starts inside the part moved by the first. -/
theorem turned_rot_rot {U V T : List (Leg C)} (a : legCalculus.Val (U ++ (V ++ T)))
    (b : legCalculus.Val (V ++ (T ++ U)))
    (hb : b = legCalculus.cast (List.append_assoc V T U) (legCalculus.rot U (V ++ T) a)) :
    Turned ⟨U ++ (V ++ T), a⟩ ⟨(T ++ U) ++ V, legCalculus.rot V (T ++ U) b⟩ :=
  ⟨U ++ V, T, legCalculus.cast (List.append_assoc U V T).symm a, (sigma_cast _ a).symm, by
    rw [hb, legCalculus.rot_append U V T a, sigma_cast]⟩

theorem Turned.trans {x y z : Σ L : List (Leg C), legCalculus.Val L} (h : Turned x y)
    (h' : Turned y z) : Turned x z := by
  -- the case in which the second rotation starts inside the part moved by the first
  have main : ∀ {U V U' V' T : List (Leg C)} (a : legCalculus.Val (U ++ V))
      (a' : legCalculus.Val (U' ++ V')), V = U' ++ T →
      (⟨V ++ U, legCalculus.rot U V a⟩ : Σ L : List (Leg C), legCalculus.Val L) = ⟨U' ++ V', a'⟩ →
      Turned ⟨U ++ V, a⟩ ⟨V' ++ U', legCalculus.rot U' V' a'⟩ := by
    intro U V U' V' T a a' hV e
    subst hV
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl : T ++ U = V' := by simpa [List.append_assoc] using e1
    exact turned_rot_rot a a' (eq_of_heq (e2.symm.trans (GlueOps.cast_heq _ _ _).symm))
  obtain ⟨U, V, a, rfl, rfl⟩ := h
  obtain ⟨U', V', a', e, rfl⟩ := h'
  rcases List.append_eq_append_iff.1 (congrArg Sigma.fst e) with ⟨T, hU', hU⟩ | ⟨T, hV, -⟩
  · -- otherwise the rotations are read backwards
    refine Turned.symm ?_
    have := main (T := T) (legCalculus.rot U' V' a') (legCalculus.rot U V a) hU' (by
      rw [legCalculus.rot_rot]
      exact e.symm)
    rwa [legCalculus.rot_rot] at this
  · exact main a a' hV e

/-- Without repeated points a rotation to the same legs is the identity. -/
theorem Turned.eq {L : List (Leg C)} {a a' : legCalculus.Val L} (hL : L.Nodup)
    (h : Turned ⟨L, a⟩ ⟨L, a'⟩) : a = a' := by
  obtain ⟨U, V, b, e1, e2⟩ := h
  obtain ⟨h1, e1⟩ := Sigma.mk.inj_iff.1 e1
  obtain ⟨h2, e2⟩ := Sigma.mk.inj_iff.1 e2
  refine eq_of_heq (e1.trans (HEq.trans ?_ e2.symm))
  rcases U with - | ⟨x, U⟩
  · rw [show legCalculus.rot [] V b = legCalculus.cast (List.append_nil V).symm b from
      legCalculus.rot_nil V b]
    exact (GlueOps.cast_heq _ _ _).symm
  rcases V with - | ⟨y, V⟩
  · have h3 := legCalculus.rot_rot (x :: U) [] b
    have h4 : legCalculus.rot [] (x :: U) (legCalculus.rot (x :: U) [] b) =
        legCalculus.cast (List.append_nil _).symm (legCalculus.rot (x :: U) [] b) :=
      legCalculus.rot_nil (x :: U) _
    rw [h4] at h3
    exact (heq_of_eq h3).symm.trans (GlueOps.cast_heq _ _ _)
  · have hxy : x = y := by
      have := h1.symm.trans h2
      simp only [List.cons_append, List.cons.injEq] at this
      exact this.1
    rw [h1, hxy] at hL
    exact absurd (List.mem_append_right U List.mem_cons_self) (List.nodup_cons.1 hL).1

/-- A value can be turned to every rotation of its legs. -/
theorem exists_turned {L L' : List (Leg C)} (h : L ~r L') (a : legCalculus.Val L) :
    ∃ a', Turned ⟨L, a⟩ ⟨L', a'⟩ := by
  obtain ⟨i, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  exact ⟨_, L.take (i % L.length), L.drop (i % L.length),
    legCalculus.cast (List.take_append_drop _ L).symm a, (sigma_cast _ a).symm, rfl⟩

variable {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}

/-- A value with an equal list of legs. -/
theorem hasValue_cast {L L' : List (Leg C)} {a : 𝟙_ C ⟶ legsObj L} (e : L = L')
    (ha : HasValue G h Q L a) : HasValue G h Q L' (legCalculus.cast e a) := by
  subst e
  exact ha

/-- The rotation by one leg in the calculus is the rotation of lines. -/
theorem legCalculus_rot_singleton (x : Leg C) (L : List (Leg C))
    (a : 𝟙_ C ⟶ legsObj (x :: L)) :
    legCalculus.rot [x] L a =
      rotateLine x.colour (L.map Leg.colour) a ≫ castLine (by simp) := by
  show lineCalculus.cast _ (rotateBy [x.colour] (L.map Leg.colour) (lineCalculus.cast _ a)) = _
  simp [lineCalculus_cast, rotateBy]
  rfl

/-- A rotated value is a value. -/
theorem hasValue_rot : ∀ (U V : List (Leg C)) {a : 𝟙_ C ⟶ legsObj (U ++ V)},
    HasValue G h Q (U ++ V) a → HasValue G h Q (V ++ U) (legCalculus.rot U V a)
  | [], V, a, ha => by
    have e : legCalculus.rot [] V a = legCalculus.cast (List.append_nil V).symm a :=
      legCalculus.rot_nil V a
    rw [e]
    exact hasValue_cast _ ha
  | x :: U, V, a, ha => by
    have h1 : HasValue G h Q ((U ++ V) ++ [x]) (legCalculus.rot [x] (U ++ V) a) := by
      rw [legCalculus_rot_singleton]
      exact HasValue.rotate (a := x) (L := U ++ V) ha
    have e := legCalculus.rot_append [x] U V a
    have h2 := hasValue_rot U (V ++ [x]) (hasValue_cast (List.append_assoc U V [x]) h1)
    rw [e] at h2
    have h3 := hasValue_cast (List.append_assoc V [x] U) h2
    rw [GlueOps.cast_cast] at h3
    exact h3

/-- A value turned is a value. -/
theorem Turned.hasValue {x y : Σ L : List (Leg C), legCalculus.Val L} (ht : Turned x y)
    (hx : HasValue G h Q x.1 x.2) : HasValue G h Q y.1 y.2 := by
  obtain ⟨U, V, a, rfl, rfl⟩ := ht
  exact hasValue_rot U V hx

/-- The values of the two sides of a cut give the value of the piece. -/
theorem hasValue_glue {n : ℂ} {b : ℝ} {U X W : List (Leg C)}
    {a₁ : 𝟙_ C ⟶ legsObj (U ++ X)} {a₂ : 𝟙_ C ⟶ legsObj (revFlip flipLeg X ++ W)}
    (hn : n ≠ 0) (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hUW : ∀ x ∈ U ++ W, (conj n * x.point).re ≠ b)
    (hord : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im)
    (hex : ∃ m ∈ interior Q, ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧
      (conj n * t).re = b ∧ (conj n * t).im < (conj n * s).im ∧
      ((U.map Leg.point ++ t :: W.map Leg.point).map
        fun z => Complex.arg (-((z - m) / (s - m)))).Pairwise (· < ·))
    (h₁ : HasValue G h (Q ∩ {z | (conj n * z).re ≤ b}) (U ++ X) a₁)
    (h₂ : HasValue G h (Q ∩ {z | b ≤ (conj n * z).re}) (revFlip flipLeg X ++ W) a₂) :
    HasValue G h Q (U ++ W) (legCalculus.glue U X W a₁ a₂) := by
  have := HasValue.cut n b rfl rfl hn hX hUW hord hex h₁ h₂
  show HasValue G h Q (U ++ W) (lineCalculus.cast _ (glueLines (U.map Leg.colour)
    (X.map Leg.colour) (W.map Leg.colour) (lineCalculus.cast _ a₁) (lineCalculus.cast _ a₂)))
  simp only [lineCalculus_cast]
  erw [lineCalculus_cast]
  exact this

end BordismPresentation.StringNets
