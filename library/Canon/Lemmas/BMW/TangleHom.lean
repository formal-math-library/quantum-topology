import Canon.BMW.TangleAlgebra
import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.Diagram.StripTangleMoves
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The map of Morton and Wassermann

The classes `G i` and `E i` in the Kauffman tangle algebra satisfy the relations of the
Birman–Wenzl–Murakami algebra of Goodman and Hauschild, for every commutative ring and all
parameters.  Each relation is a chain of local moves on two or three strands, or an exchange of
heights, carried to `n` strands by vertical strands on both sides.

## Main definitions

* `KauffmanTangleAlgebra.padHom`: vertical strands on both sides, as a map of algebras.
* `KauffmanTangleAlgebra.crossUnit`: a crossing as a unit, with the opposite crossing as inverse.
* `BWMAlgebra.toTangle`: the map from the algebra of generators and relations.
-/

open Diagram Diagram.Sliced

namespace KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R} {n k : ℕ}

/-- Diagrams of one tangle have one class. -/
theorem mk_congr {a b : List (List Elementary)} (h : SameTangle n a b) (ha : IsSliced a n n)
    (hb : IsSliced b n n) :
    mk lam δ z (StripTangle.mk a ha) = mk lam δ z (StripTangle.mk b hb) :=
  let ⟨_, _, e⟩ := h
  congrArg (mk lam δ z) e

/-- A curl `crossPos` over a minimum, removed from a diagram. -/
theorem mk_curl_pos (u v : List (List Elementary)) (l r : ℕ) {a b : List (List Elementary)}
    (ea : a = inContext u v l r [[.crossPos], [.min]]) (eb : b = inContext u v l r [[.min]])
    (ha : IsSliced a n n) (hb : IsSliced b n n) :
    mk lam δ z (StripTangle.mk a ha) =
      ((lam⁻¹ : Rˣ) : R) • mk lam δ z (StripTangle.mk b hb) := by
  subst ea eb
  have h : Rel R lam δ z n (diagram R ha) (((lam⁻¹ : Rˣ) : R) • diagram R hb) :=
    ⟨u, v, l, r, Or.inr (Or.inl ⟨ha, hb, rfl, rfl⟩)⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rw [map_smul] at h'
  exact h'

/-- A curl `crossNeg` over a minimum, removed from a diagram. -/
theorem mk_curl_neg (u v : List (List Elementary)) (l r : ℕ) {a b : List (List Elementary)}
    (ea : a = inContext u v l r [[.crossNeg], [.min]]) (eb : b = inContext u v l r [[.min]])
    (ha : IsSliced a n n) (hb : IsSliced b n n) :
    mk lam δ z (StripTangle.mk a ha) = (lam : R) • mk lam δ z (StripTangle.mk b hb) := by
  subst ea eb
  have h : Rel R lam δ z n (diagram R ha) ((lam : R) • diagram R hb) :=
    ⟨u, v, l, r, Or.inr (Or.inr (Or.inl ⟨ha, hb, rfl, rfl⟩))⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rw [map_smul] at h'
  exact h'

/-- A loop without crossings, removed from a diagram. -/
theorem mk_loop (u v : List (List Elementary)) (l r : ℕ) {a b : List (List Elementary)}
    (ea : a = inContext u v l r [[.max], [.min]]) (eb : b = inContext u v l r [])
    (ha : IsSliced a n n) (hb : IsSliced b n n) :
    mk lam δ z (StripTangle.mk a ha) = δ • mk lam δ z (StripTangle.mk b hb) := by
  subst ea eb
  have h : Rel R lam δ z n (diagram R ha) (δ • diagram R hb) :=
    ⟨u, v, l, r, Or.inr (Or.inr (Or.inr ⟨ha, hb, rfl, rfl⟩))⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rw [map_smul] at h'
  exact h'

/-- The skein relation in context. -/
theorem mk_skein (u v : List (List Elementary)) (l r : ℕ) {p m e i : List (List Elementary)}
    (ep : p = inContext u v l r [[.crossPos]]) (em : m = inContext u v l r [[.crossNeg]])
    (ee : e = inContext u v l r [[.min], [.max]]) (ei : i = inContext u v l r [[.id, .id]])
    (hp : IsSliced p n n) (hm : IsSliced m n n) (he : IsSliced e n n) (hi : IsSliced i n n) :
    mk lam δ z (StripTangle.mk p hp) - mk lam δ z (StripTangle.mk m hm) =
      z • (mk lam δ z (StripTangle.mk e he) - mk lam δ z (StripTangle.mk i hi)) := by
  subst ep em ee ei
  have h : Rel R lam δ z n (diagram R hp - diagram R hm) (z • (diagram R he - diagram R hi)) :=
    ⟨u, v, l, r, Or.inl ⟨hp, hm, he, hi, rfl, rfl⟩⟩
  have h' := RingQuot.mkAlgHom_rel R h
  rw [map_sub, map_smul, map_sub] at h'
  exact h'

/-- Vertical strands on both sides of a local word in context. -/
theorem map_pad_inContext (u v : List (List Elementary)) (l r l' r' : ℕ)
    (L : List (List Elementary)) :
    (inContext u v l r L).map (Sliced.pad l' r') =
      inContext (u.map (Sliced.pad l' r')) (v.map (Sliced.pad l' r')) (l' + l) (r + r') L := by
  simp [inContext, pad_pad, Function.comp_def]

variable (lam δ z)

/-- Vertical strands on both sides of every tangle, as a map of Kauffman tangle algebras. -/
noncomputable def padHom (l r : ℕ) (h : l + k + r = n) :
    KauffmanTangleAlgebra R lam δ z k →ₐ[R] KauffmanTangleAlgebra R lam δ z n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R (KauffmanTangleAlgebra R lam δ z n) (StripTangle k)
    ((mk lam δ z).comp (StripTangle.padHom l r h)), by
    have hd : ∀ {w : List (List Elementary)} (hw : IsSliced w k k),
        MonoidAlgebra.lift R (KauffmanTangleAlgebra R lam δ z n) (StripTangle k)
          ((mk lam δ z).comp (StripTangle.padHom l r h)) (diagram R hw) =
        mk lam δ z (StripTangle.mk (w.map (Sliced.pad l r)) (h ▸ isSliced_padded hw l r)) :=
      fun hw => MonoidAlgebra.lift_of _ _
    rintro x y ⟨u, v, l', r', ⟨hp, hm, he, hi, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
      ⟨hk, hc, rfl, rfl⟩⟩
    · simp only [map_sub, map_smul, hd]
      exact mk_skein _ _ _ _ (map_pad_inContext ..) (map_pad_inContext ..) (map_pad_inContext ..)
        (map_pad_inContext ..) _ _ _ _
    · simp only [map_smul, hd]
      exact mk_curl_pos _ _ _ _ (map_pad_inContext ..) (map_pad_inContext ..) _ _
    · simp only [map_smul, hd]
      exact mk_curl_neg _ _ _ _ (map_pad_inContext ..) (map_pad_inContext ..) _ _
    · simp only [map_smul, hd]
      exact mk_loop _ _ _ _ (map_pad_inContext ..) (map_pad_inContext ..) _ _⟩

/-- The map on the class of a diagram. -/
theorem padHom_mk (l r : ℕ) (h : l + k + r = n) (w : List (List Elementary))
    (hw : IsSliced w k k) :
    padHom lam δ z l r h (mk lam δ z (StripTangle.mk w hw)) =
      mk lam δ z (StripTangle.mk (w.map (Sliced.pad l r)) (h ▸ isSliced_padded hw l r)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- A single row padded twice. -/
theorem pad_place {i j : ℕ} (hi : i < k - 1) (hj : j < n - 1) (l r : ℕ) (h : l + k + r = n)
    (e : l + i = j) (x : Elementary) :
    Sliced.pad l r (place k ⟨i, hi⟩ x) = place n ⟨j, hj⟩ x := by
  simp only [place, pad_pad]
  congr 1
  omega

/-- The map sends a crossing to a crossing. -/
theorem padHom_G (i : Fin (k - 1)) (l r : ℕ) (h : l + k + r = n) (j : Fin (n - 1))
    (e : l + i.val = j.val) : padHom lam δ z l r h (G lam δ z i) = G lam δ z j := by
  refine (padHom_mk lam δ z l r h _ _).trans (congrArg (mk lam δ z) (Quotient.inductionOn
    (motive := fun _ => _) (1 : StripTangle n) fun _ => congrArg (Quotient.mk _) (Subtype.ext ?_)))
  simp [pad_place i.isLt j.isLt l r h e]

/-- The map sends a cup over a cap to a cup over a cap. -/
theorem padHom_E (i : Fin (k - 1)) (l r : ℕ) (h : l + k + r = n) (j : Fin (n - 1))
    (e : l + i.val = j.val) : padHom lam δ z l r h (E lam δ z i) = E lam δ z j := by
  refine (padHom_mk lam δ z l r h _ _).trans (congrArg (mk lam δ z) (congrArg (Quotient.mk _)
    (Subtype.ext ?_)))
  simp [pad_place i.isLt j.isLt l r h e]

/-- The class `X₋` of the opposite crossing of the strands `i` and `i + 1`. -/
noncomputable def crossNegClass (i : Fin (n - 1)) : KauffmanTangleAlgebra R lam δ z n :=
  padHom lam δ z i.val (n - 2 - i.val) (by omega)
    (mk lam δ z (StripTangle.mk [[.crossNeg]] (by decide) : StripTangle 2))

/-- A crossing as a unit, with the opposite crossing as its inverse. -/
noncomputable def crossUnit (i : Fin (n - 1)) : (KauffmanTangleAlgebra R lam δ z n)ˣ where
  val := G lam δ z i
  inv := crossNegClass lam δ z i
  val_inv := by
    rw [crossNegClass, ← padHom_G lam δ z (0 : Fin (2 - 1)) i.val (n - 2 - i.val) (by omega) i (by simp), ← map_mul,
      ← map_one (padHom lam δ z i.val (n - 2 - i.val) (by omega : i.val + 2 + (n - 2 - i.val) = n))]
    refine congrArg _ ((map_mul (mk lam δ z) _ _).symm.trans ?_)
    rw [← map_one (mk lam δ z)]
    exact mk_congr (sameTangle_second true [] [] 0 0 rfl rfl (by decide) (by decide) (by decide))
      (by decide) (by decide)
  inv_val := by
    rw [crossNegClass, ← padHom_G lam δ z (0 : Fin (2 - 1)) i.val (n - 2 - i.val) (by omega) i (by simp), ← map_mul,
      ← map_one (padHom lam δ z i.val (n - 2 - i.val) (by omega : i.val + 2 + (n - 2 - i.val) = n))]
    refine congrArg _ ((map_mul (mk lam δ z) _ _).symm.trans ?_)
    rw [← map_one (mk lam δ z)]
    exact mk_congr (sameTangle_second false [] [] 0 0 rfl rfl (by decide) (by decide) (by decide))
      (by decide) (by decide)

/-! ### Relations on two strands -/

/-- The square of the cup over a cap on two strands. -/
theorem E_mul_E_two :
    E lam δ z (0 : Fin (2 - 1)) * E lam δ z (0 : Fin (2 - 1)) =
      δ • E lam δ z (0 : Fin (2 - 1)) :=
  (map_mul (mk lam δ z) _ _).symm.trans (mk_loop [[.min]] [[.max]] 0 0 rfl rfl _ _)

/-- A crossing over a cup over a cap on two strands. -/
theorem G_mul_E_two :
    G lam δ z (0 : Fin (2 - 1)) * E lam δ z (0 : Fin (2 - 1)) =
      ((lam⁻¹ : Rˣ) : R) • E lam δ z (0 : Fin (2 - 1)) :=
  (map_mul (mk lam δ z) _ _).symm.trans (mk_curl_pos [] [[.max]] 0 0 rfl rfl _ _)

/-- A crossing under a cup over a cap on two strands: the curl is turned over. -/
theorem E_mul_G_two :
    E lam δ z (0 : Fin (2 - 1)) * G lam δ z (0 : Fin (2 - 1)) =
      ((lam⁻¹ : Rˣ) : R) • E lam δ z (0 : Fin (2 - 1)) := by
  have h₁ : SameTangle 2 [[.min], [.max], [.crossPos]]
      [[.min], [.max], [.id, .max, .id], [.crossPos, .id, .id], [.min, .id, .id]] :=
    (sameTangle_zigzag' [[.min], [.max]] [[.crossPos]] 0 1
        (a := [[.min], [.max], [.id, .max, .id], [.min, .id, .id], [.crossPos]])
        rfl rfl (by decide) (by decide) (by decide)).symm.trans <|
    (sameTangle_swap [.min] [.crossPos] [[.min], [.max], [.id, .max, .id]] [] 0 0
        (b := [[.min], [.max], [.id, .max, .id], [.id, .id, .crossPos], [.min, .id, .id]])
        rfl rfl (by decide) (by decide) (by decide)).trans <|
    (sameTangle_of_move (L := [[.id, .max], [.crossNeg, .id]]) (R := [[.max, .id], [.id, .crossPos]])
        (Or.inl (by decide)) [[.min], [.max]] [[.min, .id, .id]] 1 0
        (a := [[.min], [.max], [.id, .id, .max], [.id, .crossNeg, .id], [.min, .id, .id]])
        rfl rfl (by decide) (by decide)).symm.trans <|
    (sameTangle_swap [.max] [.max] [[.min]] [[.id, .crossNeg, .id], [.min, .id, .id]] 0 0
        (a := [[.min], [.max], [.id, .id, .max], [.id, .crossNeg, .id], [.min, .id, .id]])
        (b := [[.min], [.max], [.max, .id, .id], [.id, .crossNeg, .id], [.min, .id, .id]])
        rfl rfl (by decide) (by decide) (by decide)).trans <|
    (sameTangle_of_move (L := [[.id, .max], [.crossPos, .id]]) (R := [[.max, .id], [.id, .crossNeg]])
        (Or.inl (by decide)) [[.min], [.max]] [[.min, .id, .id]] 0 1
        (a := [[.min], [.max], [.id, .max, .id], [.crossPos, .id, .id], [.min, .id, .id]])
        rfl rfl (by decide) (by decide)).symm
  refine (map_mul (mk lam δ z) _ _).symm.trans ((mk_congr h₁ _ (by decide)).trans ?_)
  refine (mk_curl_pos [[.min], [.max], [.id, .max, .id]] [] 0 2
    (b := [[.min], [.max], [.id, .max, .id], [.min, .id, .id]]) rfl rfl _ (by decide)).trans ?_
  exact congrArg _ (mk_congr (sameTangle_zigzag' [[.min], [.max]] [] 0 1 rfl rfl (by decide)
    (by decide) (by decide)) _ _)

/-- The skein relation on two strands. -/
theorem skein_two :
    G lam δ z (0 : Fin (2 - 1)) -
        mk lam δ z (StripTangle.mk [[.crossNeg]] (by decide) : StripTangle 2) =
      z • (E lam δ z (0 : Fin (2 - 1)) - 1) := by
  have h1 : (1 : KauffmanTangleAlgebra R lam δ z 2) =
      mk lam δ z (StripTangle.mk [[.id, .id]] (by decide) : StripTangle 2) := by
    rw [← map_one (mk lam δ z)]
    exact (mk_congr (sameTangle_of_move (L := [[]]) (R := []) (Or.inl (by decide)) [] [] 2 0
      rfl rfl (by decide) (by decide)) (by decide) (by decide)).symm
  rw [h1]
  exact mk_skein [] [] 0 0 rfl rfl rfl rfl _ _ _ _

/-! ### Relations on three strands -/

/-- The braid relation on three strands. -/
theorem braid_three :
    G lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) =
      G lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) := by
  simp only [G, ← map_mul]
  exact mk_congr (sameTangle_of_move (L := [[.crossPos, .id], [.id, .crossPos], [.crossPos, .id]])
    (R := [[.id, .crossPos], [.crossPos, .id], [.id, .crossPos]]) (Or.inl (by decide)) [] [] 0 0
    rfl rfl (by decide) (by decide)) _ _

/-- A cup over a cap between two neighbouring ones: `e₁ e₂ e₁ = e₁`. -/
theorem e_e_e_three :
    E lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) =
      E lam δ z (0 : Fin (3 - 1)) := by
  simp only [E, ← map_mul]
  exact mk_congr
    ((sameTangle_zigzag [[.min, .id]] [[.id, .max], [.min, .id], [.max, .id]] 0 0
      (b := [[.min, .id], [.id, .max], [.min, .id], [.max, .id]]) rfl rfl (by decide) (by decide)
      (by decide)).trans
    (sameTangle_zigzag' [[.min, .id]] [[.max, .id]] 0 0 rfl rfl (by decide) (by decide)
      (by decide))) _ _

/-- A cup over a cap between two neighbouring ones: `e₂ e₁ e₂ = e₂`. -/
theorem e_e_e_three' :
    E lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) =
      E lam δ z (1 : Fin (3 - 1)) := by
  simp only [E, ← map_mul]
  exact mk_congr
    ((sameTangle_zigzag' [[.id, .min]] [[.max, .id], [.id, .min], [.id, .max]] 0 0
      (b := [[.id, .min], [.max, .id], [.id, .min], [.id, .max]]) rfl rfl (by decide) (by decide)
      (by decide)).trans
    (sameTangle_zigzag [[.id, .min]] [[.id, .max]] 0 0 rfl rfl (by decide) (by decide)
      (by decide))) _ _

/-- A crossing between two equal cups over caps: `e₁ g₂ e₁ = λ e₁`. -/
theorem e_g_e_three :
    E lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) =
      (lam : R) • E lam δ z (0 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  refine (mk_congr (sameTangle_of_move (L := [[.id, .max], [.crossNeg, .id]])
    (R := [[.max, .id], [.id, .crossPos]]) (Or.inl (by decide)) [[.min, .id]]
    [[.min, .id], [.max, .id]] 0 0
    (a := [[.min, .id], [.id, .max], [.crossNeg, .id], [.min, .id], [.max, .id]]) rfl rfl
    (by decide) (by decide)).symm _ (by decide)).trans ?_
  refine (mk_curl_neg [[.min, .id], [.id, .max]] [[.max, .id]] 0 1
    (b := [[.min, .id], [.id, .max], [.min, .id], [.max, .id]]) rfl rfl _ (by decide)).trans ?_
  exact congrArg _ (mk_congr (sameTangle_zigzag' [[.min, .id]] [[.max, .id]] 0 0 rfl rfl
    (by decide) (by decide) (by decide)) _ _)

/-- A crossing between two equal cups over caps: `e₂ g₁ e₂ = λ e₂`. -/
theorem e_g_e_three' :
    E lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) =
      (lam : R) • E lam δ z (1 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  refine (mk_congr (sameTangle_of_move (L := [[.id, .max], [.crossPos, .id]])
    (R := [[.max, .id], [.id, .crossNeg]]) (Or.inl (by decide)) [[.id, .min]]
    [[.id, .min], [.id, .max]] 0 0
    (b := [[.id, .min], [.max, .id], [.id, .crossNeg], [.id, .min], [.id, .max]]) rfl rfl
    (by decide) (by decide)) _ (by decide)).trans ?_
  refine (mk_curl_neg [[.id, .min], [.max, .id]] [[.id, .max]] 1 0
    (b := [[.id, .min], [.max, .id], [.id, .min], [.id, .max]]) rfl rfl _ (by decide)).trans ?_
  exact congrArg _ (mk_congr (sameTangle_zigzag [[.id, .min]] [[.id, .max]] 0 0 rfl rfl
    (by decide) (by decide) (by decide)) _ _)

/-- A cup over a cap above two crossings: `e₁ g₂ g₁ = e₁ e₂`. -/
theorem e_g_g_three :
    E lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) =
      E lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  exact mk_congr
    ((sameTangle_of_move (L := [[.id, .max], [.crossNeg, .id]])
      (R := [[.max, .id], [.id, .crossPos]]) (Or.inl (by decide)) [[.min, .id]]
      [[.crossPos, .id]] 0 0 (a := [[.min, .id], [.id, .max], [.crossNeg, .id], [.crossPos, .id]])
      (b := [[.min, .id], [.max, .id], [.id, .crossPos], [.crossPos, .id]]) rfl rfl
      (by decide) (by decide)).symm.trans <|
    (sameTangle_second false [[.min, .id], [.id, .max]] [] 0 1
      (b := [[.min, .id], [.id, .max]]) rfl rfl (by decide) (by decide) (by decide)).trans
    (sameTangle_zigzag [[.min, .id]] [[.id, .max]] 0 0 rfl rfl (by decide) (by decide)
      (by decide)).symm) _ _

/-- A cup over a cap above two crossings: `e₂ g₁ g₂ = e₂ e₁`. -/
theorem e_g_g_three' :
    E lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) =
      E lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  exact mk_congr
    ((sameTangle_of_move (L := [[.id, .max], [.crossPos, .id]])
      (R := [[.max, .id], [.id, .crossNeg]]) (Or.inl (by decide)) [[.id, .min]]
      [[.id, .crossPos]] 0 0
      (b := [[.id, .min], [.max, .id], [.id, .crossNeg], [.id, .crossPos]]) rfl rfl
      (by decide) (by decide)).trans <|
    (sameTangle_second false [[.id, .min], [.max, .id]] [] 1 0
      (b := [[.id, .min], [.max, .id]]) rfl rfl (by decide) (by decide) (by decide)).trans
    (sameTangle_zigzag' [[.id, .min]] [[.max, .id]] 0 0 rfl rfl (by decide) (by decide)
      (by decide)).symm) _ _

/-- A crossing at the right end of a minimum is the opposite crossing at its left end, between
two further rows. -/
theorem sameTangle_slide_min (x y : Elementary)
    (hm : IsLocalRegularMove [[.id, .max], [x, .id]] [[.max, .id], [.id, y]])
    (hx : ∀ b, x.ends b = 2) (hy : ∀ b, y.ends b = 2) (top bot : List Elementary)
    (htop : ∀ b, simpleEnds top b = 3) (hbot : simpleEnds bot true = 1)
    (hbot' : simpleEnds bot false = 3) :
    SameTangle 3 [top, [y, .id], [.id, .min], bot] [top, [.id, x], [.min, .id], bot] := by
  have hs : ∀ b : Bool, simpleEnds [Elementary.id] b = 1 := fun _ => rfl
  have e : ∀ b : Bool, Elementary.id.ends b = 1 := fun _ => rfl
  have e' : Elementary.min.ends true = 2 ∧ Elementary.min.ends false = 0 ∧
      Elementary.max.ends true = 0 ∧ Elementary.max.ends false = 2 := ⟨rfl, rfl, rfl, rfl⟩
  refine ((sameTangle_of_move (L := [[]]) (R := []) (Or.inl (by decide)) [top]
    [[y, .id], [.id, .min], bot] 3 0
    (a := [top, [.id, .id, .id], [y, .id], [.id, .min], bot]) rfl rfl ?_ ?_).symm).trans <|
    ((sameTangle_of_move (L := [[.id, .max], [.min, .id]]) (R := [[.id]])
    (Or.inl (by decide)) [top] [[y, .id], [.id, .min], bot] 0 2
    (a := [top, [.id, .max, .id, .id], [.min, .id, .id, .id], [y, .id], [.id, .min], bot])
    rfl rfl ?_ ?_).symm).trans <|
    (sameTangle_swap [.min] [y, .id] [top, [.id, .max, .id, .id]] [[.id, .min], bot] 0 0
    (b := [top, [.id, .max, .id, .id], [.id, .id, y, .id], [.min, .id, .id, .id], [.id, .min], bot])
    ?_ ?_ ?_ ?_ ?_).trans <|
    (sameTangle_swap [.min] [.id, .min] [top, [.id, .max, .id, .id], [.id, .id, y, .id]]
    [bot] 0 0
    (b := [top, [.id, .max, .id, .id], [.id, .id, y, .id], [.id, .id, .id, .min], [.min, .id], bot])
    ?_ ?_ ?_ ?_ ?_).trans <|
    (sameTangle_of_move hm [top] [[.id, .id, .id, .min], [.min, .id], bot] 1 1
    (a := [top, [.id, .id, .max, .id], [.id, x, .id, .id], [.id, .id, .id, .min], [.min, .id], bot])
    (b := [top, [.id, .max, .id, .id], [.id, .id, y, .id], [.id, .id, .id, .min], [.min, .id], bot])
    rfl rfl ?_ ?_).symm.trans <|
    (sameTangle_swap [x] [.min] [top, [.id, .id, .max, .id]] [[.min, .id], bot] 1 0
    (b := [top, [.id, .id, .max, .id], [.id, .id, .id, .min], [.id, x], [.min, .id], bot])
    ?_ ?_ ?_ ?_ ?_).trans <|
    sameTangle_zigzag [top] [[.id, x], [.min, .id], bot] 2 0 rfl rfl ?_ ?_ ?_
  all_goals
    simp [IsSliced, simpleEnds, pad, List.replicate_succ, hx, hy, e, e'] at htop hbot hbot' ⊢
  all_goals (try simp [htop]); omega

/-- Two crossings above a cup over a cap: `g₁ g₂ e₁ = e₂ e₁`. -/
theorem g_g_e_three :
    G lam δ z (0 : Fin (3 - 1)) * G lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) =
      E lam δ z (1 : Fin (3 - 1)) * E lam δ z (0 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  exact mk_congr
    ((sameTangle_slide_min .crossPos .crossNeg (Or.inl (by decide)) (fun _ => rfl) (fun _ => rfl)
      [.crossPos, .id] [.max, .id] (fun b => by cases b <;> decide) (by decide)
      (by decide)).symm.trans <|
    (sameTangle_second true [] [[.id, .min], [.max, .id]] 0 1
      (b := [[.id, .min], [.max, .id]]) rfl rfl (by decide) (by decide) (by decide)).trans
    (sameTangle_zigzag' [[.id, .min]] [[.max, .id]] 0 0 rfl rfl (by decide) (by decide)
      (by decide)).symm) _ _

/-- Two crossings above a cup over a cap: `g₂ g₁ e₂ = e₁ e₂`. -/
theorem g_g_e_three' :
    G lam δ z (1 : Fin (3 - 1)) * G lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) =
      E lam δ z (0 : Fin (3 - 1)) * E lam δ z (1 : Fin (3 - 1)) := by
  simp only [E, G, ← map_mul]
  exact mk_congr
    ((sameTangle_slide_min .crossNeg .crossPos (Or.inl (by decide)) (fun _ => rfl) (fun _ => rfl)
      [.id, .crossPos] [.id, .max] (fun b => by cases b <;> decide) (by decide)
      (by decide)).trans <|
    (sameTangle_second true [] [[.min, .id], [.id, .max]] 1 0
      (b := [[.min, .id], [.id, .max]]) rfl rfl (by decide) (by decide) (by decide)).trans
    (sameTangle_zigzag [[.min, .id]] [[.id, .max]] 0 0 rfl rfl (by decide) (by decide)
      (by decide)).symm) _ _

/-! ### Generators on distant strands -/

/-- The pieces at the two ends of `m + 4` strands: two rows that can be exchanged. -/
theorem sameTangle_far (m : ℕ) (a b : Elementary) (u v : List (List Elementary))
    {w w' : List (List Elementary)}
    (ew : w = u ++ [[a] ++ List.replicate (m + b.ends true) .id,
      List.replicate (a.ends false + m) .id ++ [b]] ++ v)
    (ew' : w' = u ++ [List.replicate (a.ends true + m) .id ++ [b],
      [a] ++ List.replicate (m + b.ends false) .id] ++ v)
    (hm : IsSliced (u ++ [[a] ++ (List.replicate m .id ++ [b])] ++ v) (m + 4) (m + 4))
    (hw : IsSliced w (m + 4) (m + 4)) (hw' : IsSliced w' (m + 4) (m + 4)) :
    SameTangle (m + 4) w w' := by
  have e1 : ∀ c, simpleEnds (List.replicate m Elementary.id ++ [b]) c = m + b.ends c := fun c => by
    simp [simpleEnds, show Elementary.id.ends c = 1 from rfl]
  have e2 : ∀ c, simpleEnds [a] c = a.ends c := fun c => by simp [simpleEnds]
  refine sameTangle_swap [a] (List.replicate m .id ++ [b]) u v 0 0 ?_ ?_ ?_ hw hw'
  · simp [ew, e1, e2, pad_zero_zero, ← List.replicate_append_replicate, List.append_assoc]
  · simp [ew', e1, e2, pad_zero_zero, ← List.replicate_append_replicate, List.append_assoc]
  · simpa [pad_zero_zero] using hm

/-- A crossing on the first two of `m + 4` strands commutes with one on the last two. -/
theorem g_g_far (m : ℕ) :
    G lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) * G lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) =
      G lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) *
        G lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) := by
  simp only [G, ← map_mul]
  refine mk_congr (sameTangle_far m .crossPos .crossPos [] [] ?_ ?_ ?_ ?_ ?_) _ _
  all_goals
    simp [place, IsSliced, simpleEnds, pad, Elementary.ends, Nat.add_comm 2]

/-- A crossing on the first two of `m + 4` strands commutes with a cup over a cap on the last
two. -/
theorem g_e_far (m : ℕ) :
    G lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) * E lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) =
      E lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) *
        G lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) := by
  simp only [E, G, ← map_mul]
  refine mk_congr ((sameTangle_far m .crossPos .min [] [List.replicate (m + 2) .id ++ [.max]]
    (w' := [List.replicate (2 + m) .id ++ [.min], [.crossPos] ++ List.replicate m .id,
      List.replicate (m + 2) .id ++ [.max]]) ?_ ?_ ?_ ?_ ?_).trans
    (sameTangle_far m .crossPos .max [List.replicate (2 + m) .id ++ [.min]] [] ?_ ?_ ?_ ?_ ?_)) _ _
  all_goals
    simp [place, IsSliced, simpleEnds, pad, Elementary.ends, Nat.add_comm 2]

/-- A cup over a cap on the first two of `m + 4` strands commutes with a crossing on the last
two. -/
theorem e_g_far (m : ℕ) :
    E lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) * G lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) =
      G lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) *
        E lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) := by
  simp only [E, G, ← map_mul]
  refine mk_congr ((sameTangle_far m .max .crossPos [[.min] ++ List.replicate (m + 2) .id] []
    (w' := [[.min] ++ List.replicate (m + 2) .id, List.replicate m .id ++ [.crossPos],
      [.max] ++ List.replicate (m + 2) .id]) ?_ ?_ ?_ ?_ ?_).trans
    (sameTangle_far m .min .crossPos [] [[.max] ++ List.replicate (m + 2) .id] ?_ ?_ ?_ ?_ ?_)) _ _
  all_goals
    simp [place, IsSliced, simpleEnds, pad, Elementary.ends, Nat.add_comm 2]

/-- A cup over a cap on the first two of `m + 4` strands commutes with one on the last two. -/
theorem e_e_far (m : ℕ) :
    E lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) * E lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) =
      E lam δ z (⟨m + 2, by omega⟩ : Fin (m + 4 - 1)) *
        E lam δ z (⟨0, by omega⟩ : Fin (m + 4 - 1)) := by
  simp only [E, ← map_mul]
  refine mk_congr ((sameTangle_far m .max .min [[.min] ++ List.replicate (m + 2) .id]
    [List.replicate (m + 2) .id ++ [.max]]
    (w' := [[.min] ++ List.replicate (m + 2) .id, List.replicate m .id ++ [.min],
      [.max] ++ List.replicate m .id, List.replicate (m + 2) .id ++ [.max]]) ?_ ?_ ?_ ?_ ?_).trans <|
    (sameTangle_far m .min .min [] [[.max] ++ List.replicate m .id,
      List.replicate (m + 2) .id ++ [.max]]
    (w' := [List.replicate (m + 2) .id ++ [.min], [.min] ++ List.replicate m .id,
      [.max] ++ List.replicate m .id, List.replicate (m + 2) .id ++ [.max]]) ?_ ?_ ?_ ?_ ?_).trans <|
    (sameTangle_far m .max .max [List.replicate (m + 2) .id ++ [.min], [.min] ++ List.replicate m .id]
      []
    (w' := [List.replicate (m + 2) .id ++ [.min], [.min] ++ List.replicate m .id,
      List.replicate m .id ++ [.max], [.max] ++ List.replicate (m + 2) .id]) ?_ ?_ ?_ ?_ ?_).trans
    (sameTangle_far m .min .max [List.replicate (m + 2) .id ++ [.min]]
      [[.max] ++ List.replicate (m + 2) .id] ?_ ?_ ?_ ?_ ?_)) _ _
  all_goals
    simp [place, IsSliced, simpleEnds, pad, Elementary.ends, Nat.add_comm 2]

end KauffmanTangleAlgebra

namespace BWMAlgebra

open KauffmanTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ)

/-- Indices at distance one are neighbours. -/
theorem dist_one_cases {i j : Fin (n - 1)} (h : Nat.dist i.val j.val = 1) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [Nat.dist] at h
  omega

/-- The classes of the crossings and of the cups over caps satisfy the relations of Goodman and
Hauschild. -/
theorem relations_tangle :
    Relations lam δ z (crossUnit lam δ z (n := n)) (KauffmanTangleAlgebra.E lam δ z) := by
  have two : ∀ i : Fin (n - 1), i.val + 2 + (n - 2 - i.val) = n := fun i => by omega
  have three : ∀ i j : Fin (n - 1), i.val + 1 = j.val → i.val + 3 + (n - 3 - i.val) = n :=
    fun i j h => by omega
  have far : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      i.val + (j.val - i.val - 2 + 4) + (n - 2 - j.val) = n := fun i j h => by omega
  have pG : ∀ {k : ℕ} (i : Fin (k - 1)) (l r : ℕ) (h : l + k + r = n) (j : Fin (n - 1)),
      l + i.val = j.val → (crossUnit lam δ z j : KauffmanTangleAlgebra R lam δ z n) =
        padHom lam δ z l r h (KauffmanTangleAlgebra.G lam δ z i) :=
    fun i l r h j e => (padHom_G lam δ z i l r h j e).symm
  have pE : ∀ {k : ℕ} (i : Fin (k - 1)) (l r : ℕ) (h : l + k + r = n) (j : Fin (n - 1)),
      l + i.val = j.val → KauffmanTangleAlgebra.E lam δ z j =
        padHom lam δ z l r h (KauffmanTangleAlgebra.E lam δ z i) :=
    fun i l r h j e => (padHom_E lam δ z i l r h j e).symm
  refine
    { e_mul_e := fun i => ?_
      braid := fun i j h => ?_
      g_comm := fun i j h => ?_
      g_e_comm := fun i j h => ?_
      e_comm := fun i j h => ?_
      e_e_e := fun i j h => ?_
      g_g_e := fun i j h => ?_
      e_g_g := fun i j h => ?_
      skein := fun i => ?_
      g_mul_e := fun i => ?_
      e_mul_g := fun i => ?_
      e_g_e := fun i j h => ?_ }
  · rw [pE (0 : Fin (2 - 1)) _ _ (two i) i (by simp), ← map_mul, E_mul_E_two, map_smul]
  · rw [pG (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
      pG (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h)]
    simp only [← map_mul, braid_three]
  · rw [pG ⟨0, by omega⟩ _ _ (far i j h) i (by simp),
      pG ⟨j.val - i.val - 2 + 2, by omega⟩ _ _ (far i j h) j (by simp only; omega)]
    simp only [← map_mul, g_g_far]
  · rcases le_total i.val j.val with hij | hij
    · rw [Nat.dist_eq_sub_of_le hij] at h
      rw [pG ⟨0, by omega⟩ _ _ (far i j (by omega)) i (by simp),
        pE ⟨j.val - i.val - 2 + 2, by omega⟩ _ _ (far i j (by omega)) j (by simp only; omega)]
      simp only [← map_mul, g_e_far]
    · rw [Nat.dist_eq_sub_of_le_right hij] at h
      rw [pE ⟨0, by omega⟩ _ _ (far j i (by omega)) j (by simp),
        pG ⟨i.val - j.val - 2 + 2, by omega⟩ _ _ (far j i (by omega)) i (by simp only; omega)]
      simp only [← map_mul, e_g_far]
  · rw [pE ⟨0, by omega⟩ _ _ (far i j h) i (by simp),
      pE ⟨j.val - i.val - 2 + 2, by omega⟩ _ _ (far i j h) j (by simp only; omega)]
    simp only [← map_mul, e_e_far]
  · rcases dist_one_cases n h with h | h
    · rw [pE (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h)]
      simp only [← map_mul, e_e_e_three]
    · rw [pE (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h)]
      simp only [← map_mul, e_e_e_three']
  · rcases dist_one_cases n h with h | h
    · rw [pG (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pG (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h),
        pE (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h)]
      simp only [← map_mul, g_g_e_three]
    · rw [pG (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp),
        pG (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h),
        pE (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h)]
      simp only [← map_mul, g_g_e_three']
  · rcases dist_one_cases n h with h | h
    · rw [pG (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pG (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h),
        pE (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h)]
      simp only [← map_mul, e_g_g_three]
    · rw [pG (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp),
        pG (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h),
        pE (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp),
        pE (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h)]
      simp only [← map_mul, e_g_g_three']
  · show KauffmanTangleAlgebra.G lam δ z i - crossNegClass lam δ z i = _
    rw [← padHom_G lam δ z (0 : Fin (2 - 1)) _ _ (two i) i (by simp),
      ← padHom_E lam δ z (0 : Fin (2 - 1)) _ _ (two i) i (by simp), crossNegClass, ← map_sub,
      skein_two, map_smul, map_sub, map_one]
  · rw [pG (0 : Fin (2 - 1)) _ _ (two i) i (by simp), pE (0 : Fin (2 - 1)) _ _ (two i) i (by simp),
      ← map_mul, G_mul_E_two, map_smul]
  · rw [pG (0 : Fin (2 - 1)) _ _ (two i) i (by simp), pE (0 : Fin (2 - 1)) _ _ (two i) i (by simp),
      ← map_mul, E_mul_G_two, map_smul]
  · rcases dist_one_cases n h with h | h
    · rw [pE (0 : Fin (3 - 1)) _ _ (three i j h) i (by simp),
        pG (1 : Fin (3 - 1)) _ _ (three i j h) j (by simpa using h)]
      simp only [← map_mul, e_g_e_three, map_smul]
    · rw [pE (1 : Fin (3 - 1)) _ _ (three j i h) i (by simpa using h),
        pG (0 : Fin (3 - 1)) _ _ (three j i h) j (by simp)]
      simp only [← map_mul, e_g_e_three', map_smul]

/-- The map of Morton and Wassermann from the algebra of generators and relations to the algebra
of tangles: `g i ↦ G i`, `e i ↦ E i`. -/
noncomputable def toTangle :
    BWMAlgebra R lam δ z n →ₐ[R] KauffmanTangleAlgebra R lam δ z n :=
  lift (relations_tangle lam δ z n)

/-- The map of Morton and Wassermann sends `g i` to `G i`. -/
theorem toTangle_g (i : Fin (n - 1)) :
    toTangle lam δ z n (g lam δ z i) = KauffmanTangleAlgebra.G lam δ z i :=
  lift_g _ i

/-- The map of Morton and Wassermann sends `e i` to `E i`. -/
theorem toTangle_e (i : Fin (n - 1)) :
    toTangle lam δ z n (e lam δ z i) = KauffmanTangleAlgebra.E lam δ z i :=
  lift_e _ i

end BWMAlgebra
