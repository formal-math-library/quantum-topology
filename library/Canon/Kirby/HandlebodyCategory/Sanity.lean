import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.Kirby.HandleColouring
import Canon.Lemmas.Kirby.Handlebody.HandleTangles
import Canon.Lemmas.Kirby.SignatureBoundary
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Beside
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Stack
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoEquivalence
import Canon.Lemmas.FurtherNotions.KirbySum.Monoidal
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the category of 4-dimensional 2-handlebodies

Morphisms are the classes fixed by the identity diagrams; the identity diagram is a bottom arc and
a top arc through one dotted unknot, and differs from a pair of strands.

The category is that of relative 2-handlebodies.  A relative 2-handlebody is given by the feet of
its 1-handles and by a framed link for its 2-handles.  Up to 2-equivalence, with stacking as
composition and with the boundary connected sum, relative 2-handlebodies form an equivalent braided
monoidal category.

So a morphism is the class of an oriented smooth 4-manifold with boundary.  Composition glues these
manifolds, and the tensor product is their boundary connected sum.
-/

namespace Kirby.HandlebodyCategorySanity

open CategoryTheory MonoidalCategory KirbyTangleCat HandlebodyCat KirbyDiagram

/-- Two classes with an unequal colouring entry differ. -/
theorem homMk_ne {a b : ℕ} {f g : KirbyDiagram a b} (x : Fluxes a) (y : Fluxes b)
    (h : fluxEntry true f x y ≠ fluxEntry true g x y) : homMk f ≠ homMk g :=
  fun e =>
    h (congrFun (congrFun (fluxValue_eq_of_twoDeformation (lk := true) (Quotient.exact e)) x) y)

/-- The identity of one pair is not two parallel strands: fluxes need not pass straight up. -/
theorem idClass_ne_strands : homMk idDiagramOne ≠ homMk (KirbyDiagram.id 2) :=
  homMk_ne ![1, 2] ![1, 2] (by decide +kernel)

/-- Through the dotted unknot a flux `1` on the bottom arc forces the opposite one on the top
arc, with no phase. -/
theorem idDiagramOne_entry : fluxEntry true idDiagramOne ![1, 3] ![1, 3] = 1 := by
  decide +kernel

/-- The bottom arc joins the two bottom ends. -/
theorem idDiagramOne_entry_zero : fluxEntry true idDiagramOne ![1, 1] ![1, 1] = 0 := by
  decide +kernel

/-- The identity class of one pair is that diagram's. -/
theorem idClass_one : idClass 1 = homMk idDiagramOne :=
  eq_of_heq (id_zero_beside (homMk idDiagramOne))

/-- Morphisms are exactly the classes fixed by the identity diagrams on both sides. -/
theorem mem_range_tangle {g h : ℕ} (T : (KirbyTangleCat.mk (2 * g)) ⟶ ⟨2 * h⟩) :
    T ∈ Set.range (fun f : (HandlebodyCat.mk g) ⟶ ⟨h⟩ => tangle f) ↔
      idClass g ≫ T = T ∧ T ≫ idClass h = T := by
  refine ⟨?_, fun hT => ⟨ofTangle T (by rw [hT.2, hT.1]), rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact ⟨idClass_comp_tangle f, tangle_comp_idClass f⟩

/-- Two parallel strands are not an admissible tangle. -/
theorem strands_not_admissible :
    (𝟙 (KirbyTangleCat.mk 2)) ∉
      Set.range (fun f : (HandlebodyCat.mk 1) ⟶ ⟨1⟩ => tangle f) := by
  rw [mem_range_tangle]
  rintro ⟨h, -⟩
  rw [Category.comp_id, idClass_one] at h
  exact idClass_ne_strands h

/-- Every link diagram is a morphism from `0` to `0`. -/
theorem closed_admissible (T : KirbyDiagram 0 0) :
    tangle (ofDiagram (g := 0) (h := 0) T) = homMk T :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- A top arc alone is an admissible tangle, so its class itself is a morphism from genus `0` to
genus `1`: the identity diagram on top of it slides off and cancels. -/
theorem cup_admissible :
    homMk cup ∈ Set.range (fun f : (HandlebodyCat.mk 0) ⟶ ⟨1⟩ => tangle f) := by
  rw [mem_range_tangle]
  refine ⟨Category.id_comp _, ?_⟩
  rw [HandlebodyCat.idClass_one]
  exact cupOne_comp_proj

/-- A bottom arc through a dotted unknot is an admissible tangle, so its class is a morphism from
genus `1` to genus `0`. -/
theorem ringed_cap_admissible :
    homMk (((KirbyDiagram.id 1).tensor (ring 1)).comp cap) ∈
      Set.range (fun f : (HandlebodyCat.mk 1) ⟶ ⟨0⟩ => tangle f) := by
  rw [mem_range_tangle]
  refine ⟨?_, Category.comp_id _⟩
  rw [HandlebodyCat.idClass_one]
  exact proj_comp_counitTangle

/-- A 0-framed unknot is a morphism from `0` to `0` other than the identity. -/
theorem unknot_ne_id : ofDiagram (g := 0) (h := 0) (cup.comp cap) ≠ 𝟙 _ := by
  intro h
  have e := congrArg tangle h
  rw [closed_admissible] at e
  exact homMk_ne ![] ![] (f := cup.comp cap) (g := KirbyDiagram.id 0) (by decide +kernel) e

/-- Boundary connected sum adds genera, and its identity diagrams stand side by side. -/
theorem tangle_tensor_id (g h : ℕ) :
    tangle (𝟙 (HandlebodyCat.mk g) ⊗ₘ 𝟙 (HandlebodyCat.mk h)) = idClass (g + h) :=
  pairsTensor_idClass g h

/-- A change of the names of the ends does not change colours. -/
theorem classColours_eqToHom {G : Type*} [Group G] {a a' b b' : ℕ}
    (ha : (KirbyTangleCat.mk a) = ⟨a'⟩) (hb : (KirbyTangleCat.mk b') = ⟨b⟩)
    (x : (KirbyTangleCat.mk a') ⟶ ⟨b'⟩) (A B : List (Colour G)) :
    classColours (eqToHom ha ≫ x ≫ eqToHom hb) A B ↔ classColours x A B := by
  obtain rfl : a = a' := congrArg KirbyTangleCat.ends ha
  obtain rfl : b' = b := congrArg KirbyTangleCat.ends hb
  simp

/-- Horizontal juxtaposition goes from left to right: the pairs of the first morphism come
before those of the second. -/
theorem pairColours_tensorHom {G : Type*} [Group G] {X₁ Y₁ X₂ Y₂ : HandlebodyCat}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {p q p' q' : List (G × G)} (hf : pairColours f p q)
    (hg : pairColours g p' q') : pairColours (f ⊗ₘ g) (p ++ p') (q ++ q') := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hf
  obtain ⟨A', B', hA', hB', hAB'⟩ := hg
  refine ⟨A ++ A', B ++ B', spans_append.2 ⟨A, A', rfl, hA, hA'⟩,
    spans_append.2 ⟨B, B', rfl, hB, hB'⟩, (classColours_eqToHom _ _ _ _ _).2 ?_⟩
  change classColours (tangle f ⊗ₘ tangle g) _ _
  revert hAB hAB'
  refine Quotient.inductionOn₂ (tangle f) (tangle g) fun T T' hT hT' => ?_
  exact ⟨A, A', B, B', rfl, rfl, hT, hT'⟩

/-- A top arc from genus zero to genus one, through nothing but its identity diagram. -/
def topArc : (HandlebodyCat.mk 0) ⟶ ⟨1⟩ :=
  ofDiagram (g := 0) (h := 1) cup

/-- A top arc beside an identity is not the tangle with the identity on the left: of the two
pairs at the top it is the left one whose second entry must be trivial. -/
theorem topArc_tensor_side :
    tangle (topArc ⊗ₘ 𝟙 (HandlebodyCat.mk 1)) ≠
      pairsTensor (tangle (𝟙 (HandlebodyCat.mk 1))) (tangle topArc) := by
  intro h
  let k : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hf : pairColours topArc [] [((1 : Multiplicative (ZMod 2)), 1)] :=
    (pairColours_ofDiagram (g := 0) (h := 1) cup _ _).2
      ⟨[], _, rfl, spans_single.2 ⟨1, rfl⟩, rfl, ((1 : Multiplicative (ZMod 2)), 1),
        by rw [shift_eq_self.2 rfl]⟩
  obtain ⟨A, B, hA, hB, hc⟩ :=
    pairColours_tensorHom hf
      ((pairColours_id 1 [((1 : Multiplicative (ZMod 2)), k)] _).2 ⟨rfl, rfl⟩)
  rw [h] at hc
  obtain ⟨y, rfl⟩ := spans_single.1 hA
  obtain ⟨w, z, rfl⟩ := spans_pair.1 hB
  obtain ⟨X₁, X₂, Y₁, Y₂, hX, hY, hid, -⟩ := (classColours_eqToHom _ _ _ _ _).1 hc
  obtain ⟨p, hp, hs, hs'⟩ := (colours_idDiagram 1 _ _).1 hid
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 hp
  obtain ⟨a, rfl⟩ := spans_single.1 hs
  obtain ⟨b, rfl⟩ := spans_single.1 hs'
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hX hY
  have h₁ : [((1 : Multiplicative (ZMod 2)), k)] = [r] := spans_injective
    (spans_single.2 ⟨y, rfl⟩) (spans_single.2 ⟨a, by rw [hX.1, hX.2.1]⟩)
  have h₂ : [((1 : Multiplicative (ZMod 2)), (1 : Multiplicative (ZMod 2)))] = [r] :=
    spans_injective (spans_single.2 ⟨w, rfl⟩) (spans_single.2 ⟨b, by rw [hY.1, hY.2.1]⟩)
  exact absurd (congrArg Prod.snd (List.singleton_inj.1 (h₁.trans h₂.symm))) (by decide)

/-- The identity of two pairs does not send a flux of the first pair to the second. -/
theorem idDiagram_two_entry_zero :
    fluxEntry true (idDiagram 2) ![1, 3, 0, 0] ![0, 0, 1, 3] = 0 := by
  decide +kernel

/-- The identity of two pairs returns the fluxes of each pair. -/
theorem idDiagram_two_entry_one :
    fluxEntry true (idDiagram 2) ![1, 3, 0, 0] ![1, 3, 0, 0] = 1 := by
  decide +kernel

/-- A crossing of two pairs exchanges their fluxes. -/
theorem crossing_two_entry (w : Fluxes 4) (hw : w ≠ ![0, 0, 1, 3]) :
    fluxEntry true (crossing 2 2) w ![1, 3, 0, 0] = 0 := by
  revert w
  decide +kernel

/-- The braiding of two handles exchanges them: it is not the identity of genus two. -/
theorem braiding_ne_id : (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom ≠ 𝟙 _ := by
  intro h
  have e := congrArg tangle h
  have hb : braidClass 1 1 = homMk (crossing 2 2) :=
    (Category.id_comp _).trans (Category.comp_id _)
  change idClass (1 + 1) ≫ braidClass 1 1 = idClass (1 + 1) at e
  rw [hb] at e
  have hv := congrFun (congrFun (fluxValue_eq_of_twoDeformation (lk := true) (Quotient.exact e))
    (![1, 3, 0, 0] : Fluxes 4)) (![1, 3, 0, 0] : Fluxes 4)
  have hs : fluxValue true ((idDiagram 2).comp (crossing 2 2)) ![1, 3, 0, 0] ![1, 3, 0, 0] = 0 := by
    change ∑ z : Fluxes 4, fluxEntry true (idDiagram 2) ![1, 3, 0, 0] z *
      fluxEntry true (crossing 2 2) z ![1, 3, 0, 0] = 0
    rw [Finset.sum_eq_single (![0, 0, 1, 3] : Fluxes 4)]
    · rw [idDiagram_two_entry_zero, zero_mul]
    · intro z _ hz
      rw [crossing_two_entry z hz, mul_zero]
    · intro hz
      exact absurd (Finset.mem_univ _) hz
  exact absurd ((hs.symm.trans hv).trans idDiagram_two_entry_one) (by decide)

/-- Colours in the permutations of three points that pass through the inverse braiding of two
handles and not through the braiding. -/
theorem braiding_pairColours : ∃ p q : List (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)),
    pairColours (β_ (HandlebodyCat.mk 1) ⟨1⟩).inv p q ∧
      ¬ pairColours (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom p q := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let k : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨[(a, k), (1, a)], [(1, a), (a, k)], ?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_spans [(a, k), (1, a)]
    obtain ⟨y, z, rfl⟩ := spans_pair.1 hA
    have e : braidClassInv 1 1 = homMk (crossingInv 2 2) :=
      (Category.id_comp _).trans (Category.comp_id _)
    refine ⟨_, [shift a (1, z), bar (1, z), shift k (a, y), bar (a, y)], hA,
      spans_pair.2 ⟨z, y, rfl⟩, ?_⟩
    change classColours (idClass (1 + 1) ≫ braidClassInv 1 1) _ _
    rw [e]
    refine ⟨_, (colours_idDiagram 2 _ _).2 ⟨_, rfl, hA, hA⟩,
      [shift a (1, z), bar (1, z)], [shift k (a, y), bar (a, y)], rfl, rfl, rfl, ?_⟩
    simp [shift, bar]
  · rintro ⟨A, B, hA, hB, hc⟩
    have e : braidClass 1 1 = homMk (crossing 2 2) :=
      (Category.id_comp _).trans (Category.comp_id _)
    change classColours (idClass (1 + 1) ≫ braidClass 1 1) A B at hc
    rw [e] at hc
    obtain ⟨Z, hZ, u, v, hu, hv, rfl, rfl⟩ := hc
    obtain ⟨p, hp, hA', hZ'⟩ := (colours_idDiagram 2 _ _).1 hZ
    obtain rfl := spans_injective hA hA'
    obtain ⟨y, z, eZ⟩ := spans_pair.1 hZ'
    obtain ⟨y', z', eB⟩ := spans_pair.1 hB
    obtain ⟨u₁, u₂, rfl⟩ := List.length_eq_two.1 hu
    obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.1 hv
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at eZ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eZ
    simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, List.cons.injEq, and_true,
      charge_cons, charge_nil] at eB
    obtain ⟨e₁, e₂, -, -⟩ := eB
    simp only [shift, bar, Prod.mk.injEq, mul_one, inv_one] at e₁ e₂
    obtain ⟨-, e₂⟩ := e₂
    obtain ⟨-, e₁⟩ := e₁
    subst e₂
    have e₃ := congrArg (· * z⁻¹) e₁
    simp only [mul_assoc, mul_inv_cancel, mul_one] at e₃
    exact absurd e₃ (by simp only [a, k]; decide)

/-- The braiding tells which bundle passes over: it differs from its inverse, as colourings by
permutations of three points show. -/
theorem braiding_ne_inverse :
    (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom ≠ (β_ (HandlebodyCat.mk 1) ⟨1⟩).inv := by
  obtain ⟨p, q, hi, hh⟩ := braiding_pairColours
  exact fun h => hh (h ▸ hi)

/-- The first bundle passes over the second: the braiding is not the crossing in which the bundle
on the right passes over. -/
theorem braiding_not_under :
    (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom ≠ ofDiagram (g := 2) (h := 2) (crossingInv 2 2) := by
  intro h
  refine braiding_ne_inverse (h.trans (hom_ext ?_))
  have e : braidClassInv 1 1 = homMk (crossingInv 2 2) :=
    (Category.id_comp _).trans (Category.comp_id _)
  change idClass (1 + 1) ≫ homMk (crossingInv 2 2) ≫ idClass (1 + 1) =
    idClass (1 + 1) ≫ braidClassInv 1 1
  rw [← e, ← idClass_comp_braidClassInv 1 1, ← Category.assoc, idClass_comp_idClass]

/-- An object carries no more than its genus, and every genus occurs. -/
theorem genus_bijective : Function.Bijective HandlebodyCat.genus :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg HandlebodyCat.mk h, fun n => ⟨⟨n⟩, rfl⟩⟩

/-- The objects are the tensor powers of `1`: a sum with one more copy of it has genus one more,
and the empty sum is the unit. -/
theorem powers_of_one (n : ℕ) :
    𝟙_ HandlebodyCat = ⟨0⟩ ∧ HandlebodyCat.mk n ⊗ HandlebodyCat.one = ⟨n + 1⟩ :=
  ⟨rfl, rfl⟩

/-- Every genus is a number of copies of the genus of the object `1`, and in one way only. -/
theorem copies_of_one :
    ∀ X : HandlebodyCat, ∃! n : ℕ, X.genus = n * HandlebodyCat.one.genus :=
  fun X => ⟨X.genus, (Nat.mul_one _).symm, fun n h => (h.trans (Nat.mul_one n)).symm⟩

/-- The object `1` is not the empty sum. -/
theorem one_ne_empty : HandlebodyCat.one.genus ≠ 0 :=
  show (1 : ℕ) ≠ 0 by decide

/-- The identity of the object `1` is one bottom arc and one top arc through a dotted unknot. -/
theorem tangle_id_one : tangle (𝟙 HandlebodyCat.one) = homMk idDiagramOne :=
  idClass_one

/-- The inclusion into Kirby tangles respects composition. -/
theorem tangle_respects_comp {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    tangle (f ≫ g) = tangle f ≫ tangle g :=
  rfl

/-- The tensor product of any two morphisms is the first tangle to the left of the second. -/
theorem tangle_respects_tensor {X₁ Y₁ X₂ Y₂ : HandlebodyCat} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tangle (f ⊗ₘ g) = eqToHom (tensorObj_pairs X₁.genus X₂.genus) ≫ (tangle f ⊗ₘ tangle g) ≫
      eqToHom (tensorObj_pairs Y₁.genus Y₂.genus).symm :=
  rfl

/-- On closed diagrams equality of morphisms is 2-deformation: nothing more is identified. -/
theorem closed_eq_iff (T T' : KirbyDiagram 0 0) :
    ofDiagram (g := 0) (h := 0) T = ofDiagram (g := 0) (h := 0) T' ↔ TwoDeformation T T' := by
  refine ⟨fun h => ?_, fun h => hom_ext ?_⟩
  · have e : homMk T = homMk T' :=
      (closed_admissible T).symm.trans ((congrArg tangle h).trans (closed_admissible T'))
    exact Quotient.exact e
  · rw [closed_admissible, closed_admissible, homMk_sound h]

/-- An unequal colouring entry separates two morphisms from `0` to `0`. -/
theorem closed_ne {T T' : KirbyDiagram 0 0} (lk : Bool)
    (h : fluxEntry lk T ![] ![] ≠ fluxEntry lk T' ![] ![]) :
    ofDiagram (g := 0) (h := 0) T ≠ ofDiagram (g := 0) (h := 0) T' := fun e =>
  h (congrFun (congrFun (fluxValue_eq_of_twoDeformation ((closed_eq_iff T T').1 e)) ![]) ![])

/-- A charge with a given value on one side alone separates two morphisms from `0` to `0`. -/
theorem closed_ne_of_charges {T T' : KirbyDiagram 0 0} (v : ℤ)
    (h : charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) T [] [] v)
    (h' : ¬ charges (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ) T' [] [] v) :
    ofDiagram (g := 0) (h := 0) T ≠ ofDiagram (g := 0) (h := 0) T' := fun e =>
  h' ((TwoDeformation.charges_iff _ ((closed_eq_iff T T').1 e) _ _ _).1 h)

/-- `S¹ × B³` is not `S² × B²`: a dotted unknot may not be traded for a 0-framed one, as it may
be when only front boundaries count. -/
theorem dotted_ne_unknot :
    ofDiagram (g := 0) (h := 0) (ring 0) ≠ ofDiagram (g := 0) (h := 0) (cup.comp cap) :=
  closed_ne true (by decide +kernel)

/-- A separate unknot of framing one is not blown down: 2-deformations keep it. -/
theorem blowUp_ne_id :
    ofDiagram (g := 0) (h := 0)
        ((cup.comp ((bundleKink true 1).tensor (KirbyDiagram.id 1))).comp cap) ≠
      ofDiagram (g := 0) (h := 0) (KirbyDiagram.id 0) :=
  closed_ne_of_charges 1 ((charges_framedUnknot _ true _ _ _).2 ⟨rfl, rfl, 1, rfl⟩)
    (fun h => absurd h.2.2 (by decide))

/-- The two framings of an unknot differ: its self-crossing may not be changed. -/
theorem framing_sign :
    ofDiagram (g := 0) (h := 0)
        ((cup.comp ((bundleKink true 1).tensor (KirbyDiagram.id 1))).comp cap) ≠
      ofDiagram (g := 0) (h := 0)
        ((cup.comp ((bundleKink false 1).tensor (KirbyDiagram.id 1))).comp cap) :=
  closed_ne_of_charges 1 ((charges_framedUnknot _ true _ _ _).2 ⟨rfl, rfl, 1, rfl⟩) (fun h => by
    obtain ⟨-, -, c, hc⟩ := (charges_framedUnknot _ false _ _ _).1 h
    simp at hc
    nlinarith [mul_self_nonneg c])

/-- A 1-handle and a 2-handle running once through it cancel: a top arc stacked below a bottom arc
through a dotted unknot composes to the identity. -/
theorem cancelling_pair :
    ofDiagram (g := 0) (h := 1) cup ≫
      ofDiagram (g := 1) (h := 0) (((KirbyDiagram.id 1).tensor (ring 1)).comp cap) = 𝟙 _ := by
  obtain ⟨f, hf⟩ := cup_admissible
  obtain ⟨k, hk⟩ := ringed_cap_admissible
  refine hom_ext ?_
  rw [tangle_comp, tangle_id]
  have ef : tangle (ofDiagram (g := 0) (h := 1) cup) = homMk cup := by
    have e := (mem_range_tangle _).1 cup_admissible
    change idClass 0 ≫ homMk cup ≫ idClass 1 = _
    rw [e.2, e.1]
  have ek : tangle (ofDiagram (g := 1) (h := 0) (((KirbyDiagram.id 1).tensor (ring 1)).comp cap)) =
      homMk (((KirbyDiagram.id 1).tensor (ring 1)).comp cap) := by
    have e := (mem_range_tangle _).1 ringed_cap_admissible
    change idClass 1 ≫ homMk _ ≫ idClass 0 = _
    rw [e.2, e.1]
  rw [ef, ek]
  let T : MarkedStrand 0 0 0 0 := MarkedStrand.side (KirbyDiagram.id 0) (KirbyDiagram.id 0)
  have h := homMk_sound (TwoDeformation.cancel_pair T)
  have e₁ : (homMk (T.realize 1) : (KirbyTangleCat.mk 1) ⟶ ⟨1⟩) = strandsHom 1 := by
    change beside (beside (strandsHom 0) (strandsHom 1)) (strandsHom 0) = _
    rw [beside_id_zero]
    exact beside_id 0 1
  have e₀ : homMk (T.realize 0) = 𝟙 (KirbyTangleCat.mk 0) := by
    change beside (beside (strandsHom 0) (strandsHom 0)) (strandsHom 0) = _
    rw [beside_id_zero]
    exact beside_id 0 0
  rw [e₀] at h
  refine Eq.trans ?_ h
  change cupHom ≫ (beside (strandsHom 1) (ringHom 1) ≫ capHom) =
    beside (a := 0) (b := 0) (c := 0) (d := 2) (strandsHom 0) cupHom ≫
      ((beside (a := 1) (b := 1) (homMk (T.realize 1)) (ringHom 1)) ≫
        beside (a := 0) (b := 0) (c := 2) (d := 0) (strandsHom 0) capHom)
  rw [e₁, eq_of_heq (id_zero_beside cupHom), eq_of_heq (id_zero_beside capHom)]

/-- Every diagram of a morphism from `g` to `h` is an admissible Kirby tangle: its open components
are one arc for each pair of bottom ends and one for each pair of top ends. -/
theorem tangle_isAdmissible {g h : ℕ} (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩)
    {T : KirbyDiagram (2 * g) (2 * h)} (e : homMk T = tangle f) :
    FurtherTheory.KirbyArcs.IsAdmissible T :=
  FurtherTheory.KirbyArcs.isAdmissible_of_tangle f e

/-- Conversely every admissible Kirby tangle is a morphism: the morphisms from `g` to `h` are the
classes of admissible Kirby tangles. -/
theorem range_tangle_admissible (g h : ℕ) :
    Set.range (fun f : (HandlebodyCat.mk g) ⟶ ⟨h⟩ => tangle f) =
      homMk '' {T : KirbyDiagram (2 * g) (2 * h) | FurtherTheory.KirbyArcs.IsAdmissible T} :=
  FurtherTheory.KirbyArcs.range_tangle_eq g h

/-- The diagram of the identity of each genus is admissible. -/
theorem idDiagram_isAdmissible (s : ℕ) : FurtherTheory.KirbyArcs.IsAdmissible (idDiagram s) :=
  FurtherTheory.KirbyArcs.isAdmissible_idDiagram s

/-- Two parallel strands, whose arcs run from bottom to top, are not admissible. -/
theorem strands_not_admissibleArcs :
    ¬ FurtherTheory.KirbyArcs.IsAdmissible (KirbyDiagram.id (2 * 1)) :=
  FurtherTheory.KirbyArcs.not_isAdmissible_id 0

/-- A morphism is the class of each of its diagrams: with one it has exactly those that are related
to it by a 2-deformation. -/
theorem mem_representatives_iff {X Y : HandlebodyCat} (f : X ⟶ Y)
    {T U : KirbyDiagram (2 * X.genus) (2 * Y.genus)} (hT : T ∈ representatives f) :
    U ∈ representatives f ↔ TwoDeformation T U :=
  ⟨fun hU => Quotient.exact (hT.2.trans hU.2.symm),
    fun h => ⟨(FurtherTheory.KirbyArcs.isAdmissible_iff h).1 hT.1, (homMk_sound h).symm.trans hT.2⟩⟩

/-- The parallel strands, the identity among all Kirby tangles, are not among the diagrams of any
morphism. -/
theorem strands_not_mem_representatives (s : ℕ) (f : (HandlebodyCat.mk (s + 1)) ⟶ ⟨s + 1⟩) :
    KirbyDiagram.id (2 * (s + 1)) ∉ representatives f :=
  fun h => FurtherTheory.KirbyArcs.not_isAdmissible_id s h.1

/-- Every admissible Kirby tangle stands for exactly one morphism. -/
theorem existsUnique_mem_representatives {g h : ℕ} {T : KirbyDiagram (2 * g) (2 * h)}
    (hT : FurtherTheory.KirbyArcs.IsAdmissible T) :
    ∃! f : (HandlebodyCat.mk g) ⟶ ⟨h⟩, T ∈ representatives f := by
  obtain ⟨e₁, e₂⟩ := FurtherTheory.KirbyArcs.fixed_of_isAdmissible hT
  exact ⟨ofTangle (homMk T) (by rw [e₂, e₁]), ⟨hT, rfl⟩, fun f hf => hom_ext hf.2.symm⟩

/-- Every morphism is the class of an admissible Kirby tangle. -/
theorem representatives_nonempty {g h : ℕ} (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩) :
    (representatives f).Nonempty :=
  FurtherTheory.KirbyArcs.exists_isAdmissible_tangle f

/-- The first diagram of the source's figure is a diagram of the identity. -/
theorem idDiagram_mem_representatives (s : ℕ) :
    idDiagram s ∈ representatives (𝟙 (HandlebodyCat.mk s)) :=
  ⟨idDiagram_isAdmissible s, rfl⟩

/-- Stacking admissible Kirby tangles composes their classes. -/
theorem comp_mem_representatives {g h k : ℕ} {f : (HandlebodyCat.mk g) ⟶ ⟨h⟩}
    {f' : (HandlebodyCat.mk h) ⟶ ⟨k⟩} {T : KirbyDiagram (2 * g) (2 * h)}
    {U : KirbyDiagram (2 * h) (2 * k)} (hT : T ∈ representatives f) (hU : U ∈ representatives f') :
    T.comp U ∈ representatives (f ≫ f') := by
  have e : homMk (T.comp U) = tangle (f ≫ f') := congrArg₂ (· ≫ ·) hT.2 hU.2
  exact ⟨tangle_isAdmissible _ e, e⟩

/-- The braiding of the object `1` with itself is the crossing of one pair of strands over another,
below it the identity diagram of two pairs. -/
theorem crossing_mem_representatives :
    (idDiagram 2).comp (crossing 2 2) ∈ representatives (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom := by
  have e : homMk (crossing 2 2) = braidClass 1 1 :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : homMk ((idDiagram 2).comp (crossing 2 2)) = tangle (β_ (HandlebodyCat.mk 1) ⟨1⟩).hom :=
    congrArg (idClass 2 ≫ ·) e
  exact ⟨tangle_isAdmissible _ h, h⟩

/-- The inverse braiding of the object `1` with itself is the other crossing, below it the identity
diagram of two pairs. -/
theorem crossingInv_mem_representatives :
    (idDiagram 2).comp (crossingInv 2 2) ∈
      representatives (β_ (HandlebodyCat.mk 1) ⟨1⟩).inv := by
  have e : homMk (crossingInv 2 2) = braidClassInv 1 1 :=
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h : homMk ((idDiagram 2).comp (crossingInv 2 2)) =
      tangle (β_ (HandlebodyCat.mk 1) ⟨1⟩).inv :=
    congrArg (idClass 2 ≫ ·) e
  exact ⟨tangle_isAdmissible _ h, h⟩

section Handlebodies

open FurtherNotions.RelativeHandlebody

/-- **The category of relative 2-handlebodies is equivalent to that of admissible Kirby tangles** as
a braided monoidal category.  The equivalence keeps the genus. -/
theorem exists_braided_equivalence : ∃ e : Genus ≌ HandlebodyCat,
    Nonempty e.functor.Braided ∧ ∀ s : Genus, (e.functor.obj s).genus = s.handles :=
  ⟨handlebodyEquivalence, ⟨inferInstance⟩, fun _ => rfl⟩

/-- Two relative 2-handlebodies are one morphism exactly when isotopies of the attaching maps,
cancelling pairs of a 1-handle and a 2-handle, and slides of 1-handles and of 2-handles lead from
one to the other. -/
theorem handlebody_eq_iff {s t : Genus} {W W' : Handlebody s.handles t.handles} :
    Genus.homMk W = Genus.homMk W' ↔ Relation.EqvGen (fun V V' => V.IsIsotopic V' ∨
      V.IsCancellingPair V' ∨ V.IsOneHandleSlide V' ∨ V.IsSlide V') W W' :=
  Genus.homMk_eq_homMk_iff_eqvGen

/-- Relative 2-handlebodies are composed by stacking. -/
theorem handlebody_comp {s t u : Genus} (W : Handlebody s.handles t.handles)
    (W' : Handlebody t.handles u.handles) :
    Genus.homMk W ≫ Genus.homMk W' = Genus.homMk (W.stack W') :=
  Genus.homMk_comp_homMk W W'

/-- The tensor product of relative 2-handlebodies is their boundary connected sum. -/
theorem handlebody_tensor {s t s' t' : Genus} (W : Handlebody s.handles t.handles)
    (W' : Handlebody s'.handles t'.handles) :
    (Genus.homMk W ⊗ₘ Genus.homMk W') = Genus.homMk (W.beside W') :=
  Genus.homMk_tensorHom_homMk W W'

end Handlebodies

section Manifolds

open FurtherNotions.RelativeHandlebody Set Function
open scoped Manifold ContDiff

variable {g h k : ℕ} {f : (HandlebodyCat.mk g) ⟶ ⟨h⟩}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 4) X']
  [IsManifold (𝓡∂ 4) 1 X'] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o : Manifold.Orientation (𝓡∂ 4) X}
  {o' : Manifold.Orientation (𝓡∂ 4) X'} {oY : Manifold.Orientation (𝓡∂ 4) Y}

/-- The oriented 4-manifold with boundary `(X, o)` is a relative 2-handlebody of which the morphism
`f` is the class. -/
def IsHandlebodyOf (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩) (o : Manifold.Orientation (𝓡∂ 4) X) : Prop :=
  ∃ W : Handlebody g h, kirbyTangle W = tangle f ∧ ∃ n T p q, W.IsTotalSpace (n := n) o T p q

/-- Every morphism is the class of an oriented smooth 4-manifold with boundary. -/
theorem exists_isHandlebodyOf (f : (HandlebodyCat.mk g) ⟶ ⟨h⟩) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 4) X), IsHandlebodyOf f o := by
  obtain ⟨p, hp⟩ : ∃ p : (⟨g⟩ : Genus) ⟶ ⟨h⟩, handlebodyEquivalence.functor.map p = f :=
    handlebodyEquivalence.functor.map_surjective f
  obtain ⟨W, rfl⟩ := Genus.surjective_homMk p
  obtain ⟨X, t1, t2, t3, t4, t5, o, h⟩ := W.exists_isTotalSpace
  exact ⟨X, t1, t2, t3, t4, t5, o, W, congrArg tangle hp, h⟩

/-- The 4-manifold of a morphism is unique up to diffeomorphisms that preserve the orientation. -/
theorem IsHandlebodyOf.exists_diffeomorph (hX : IsHandlebodyOf f o) (hX' : IsHandlebodyOf f o') :
    ∃ F : X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X', o.Preserves o' F := by
  obtain ⟨W, hW, _, _, _, _, hX⟩ := hX
  obtain ⟨W', hW', _, _, _, _, hX'⟩ := hX'
  exact ((isKirbyValue_kirbyTangle.eq_iff W W').1 (hW.trans hW'.symm)).exists_diffeomorph hX hX'

/-- **Composition is gluing.**  The 4-manifold of a composite consists of those of its two parts, as
disjoint open subsets, and of their common frontier. -/
theorem IsHandlebodyOf.exists_gluing {f' : (HandlebodyCat.mk h) ⟶ ⟨k⟩} (hX : IsHandlebodyOf f o)
    (hX' : IsHandlebodyOf f' o') (hY : IsHandlebodyOf (f ≫ f') oY) :
    ∃ (i : X → Y) (i' : X' → Y), IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ i ∧ Injective i ∧
      o.Preserves oY i ∧ IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ i' ∧ Injective i' ∧
      o'.Preserves oY i' ∧ Disjoint (range i) (range i') ∧
      frontier (range i) = (range i ∪ range i')ᶜ ∧ frontier (range i') = (range i ∪ range i')ᶜ := by
  obtain ⟨W, hW, _, _, _, _, hX⟩ := hX
  obtain ⟨W', hW', _, _, _, _, hX'⟩ := hX'
  obtain ⟨V, hV, _, _, _, _, hY⟩ := hY
  obtain ⟨Z, _, _, _, _, _, oZ, _, _, hZ⟩ := hX.exists_stack hX'
  obtain ⟨i, i', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hX.exists_maps_stack hX' hZ
  have e : kirbyTangle (W.stack W') = kirbyTangle V := by
    rw [isKirbyValue_kirbyTangle.stack, hW, hW', hV, tangle_comp]
  obtain ⟨F, hF⟩ := ((isKirbyValue_kirbyTangle.eq_iff _ _).1 e).exists_diffeomorph hZ hY
  have hr : (range (F ∘ i) ∪ range (F ∘ i'))ᶜ = F '' (range i ∪ range i')ᶜ := by
    rw [range_comp, range_comp, ← image_union, image_compl_eq (f := F) F.bijective]
  refine ⟨F ∘ i, F ∘ i', fun x => (h1 x).comp _ _ (F.isLocalDiffeomorph _), F.injective.comp h2,
    fun x => (hF _).comp (h3 x) (F.mdifferentiable (by simp) _)
      ((h1 x).mdifferentiableAt (by simp)),
    fun x => (h4 x).comp _ _ (F.isLocalDiffeomorph _), F.injective.comp h5,
    fun x => (hF _).comp (h6 x) (F.mdifferentiable (by simp) _)
      ((h4 x).mdifferentiableAt (by simp)), ?_, ?_, ?_⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff F.injective).2 h7
  · rw [hr, h8, ← h9, range_comp]
    exact (F.toHomeomorph.image_frontier _).symm
  · rw [hr, h8, ← h10, range_comp]
    exact (F.toHomeomorph.image_frontier _).symm

/-- **The tensor product is the boundary connected sum.**  The 4-manifold of a tensor product
consists of those of its two factors, the first on the left, and of a wall between them, near which
it looks like the half-space of dimension four near that of dimension three. -/
theorem IsHandlebodyOf.exists_boundarySum {g' h' : ℕ} {f' : (HandlebodyCat.mk g') ⟶ ⟨h'⟩}
    (hX : IsHandlebodyOf f o) (hX' : IsHandlebodyOf f' o')
    (hY : IsHandlebodyOf (g := g + g') (h := h + h') (f ⊗ₘ f') oY) :
    ∃ (i : X → Y) (i' : X' → Y) (O : TopologicalSpace.Opens (EuclideanHalfSpace 4)) (J : O → Y),
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ i ∧ Injective i ∧ o.Preserves oY i ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ i' ∧ Injective i' ∧ o'.Preserves oY i' ∧
      Disjoint (range i) (range i') ∧ {x | face x 0 = 0} ⊆ (O : Set (EuclideanHalfSpace 4)) ∧
      IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ J ∧ Injective J ∧
      (∀ x : O, face x.1 0 < 0 → J x ∈ range i) ∧ (∀ x : O, 0 < face x.1 0 → J x ∈ range i') ∧
      J '' {x | face x.1 0 = 0} = (range i ∪ range i')ᶜ := by
  obtain ⟨W, hW, _, _, _, _, hX⟩ := hX
  obtain ⟨W', hW', _, _, _, _, hX'⟩ := hX'
  obtain ⟨V, hV, _, _, _, _, hY⟩ := hY
  obtain ⟨Z, _, _, _, _, _, oZ, _, _, hZ⟩ := hX.exists_beside hX'
  obtain ⟨i, i', O, J, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    hX.exists_maps_beside hX' hZ
  have e : kirbyTangle (W.beside W') = kirbyTangle V := by
    rw [kirbyTangle_beside, hW, hW', hV, tangle_tensorHom]
  obtain ⟨F, hF⟩ := ((isKirbyValue_kirbyTangle.eq_iff _ _).1 e).exists_diffeomorph hZ hY
  refine ⟨F ∘ i, F ∘ i', O, F ∘ J, fun x => (h1 x).comp _ _ (F.isLocalDiffeomorph _),
    F.injective.comp h2, fun x => (hF _).comp (h3 x) (F.mdifferentiable (by simp) _)
      ((h1 x).mdifferentiableAt (by simp)),
    fun x => (h4 x).comp _ _ (F.isLocalDiffeomorph _), F.injective.comp h5,
    fun x => (hF _).comp (h6 x) (F.mdifferentiable (by simp) _)
      ((h4 x).mdifferentiableAt (by simp)), ?_, h8,
    fun x => (h9 x).comp _ _ (F.isLocalDiffeomorph _), F.injective.comp h10, ?_, ?_, ?_⟩
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff F.injective).2 h7
  · exact fun x hx => (range_comp F i).ge (mem_image_of_mem F (h11 x hx))
  · exact fun x hx => (range_comp F i').ge (mem_image_of_mem F (h12 x hx))
  · rw [range_comp, range_comp, image_comp, h13, ← image_union, image_compl_eq (f := F) F.bijective]

end Manifolds

end Kirby.HandlebodyCategorySanity
