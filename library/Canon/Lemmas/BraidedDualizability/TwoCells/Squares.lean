/-
Pasting lemmas for the comparisons that define associators and induced functors.
-/
import Canon.PrTensor.InducedFunctor
import Canon.TensorCat.BimoduleAssociator

/-!
# Pasting comparisons

Comparisons of composites of bimodule categories are pasted from squares `x ≫ e' = e ≫ t`,
and, for the two outer actions, from squares `x ≫ δ ≫ F e = e' ≫ t` with an endofunctor `F`.

* `TwoCells.Squares`: the pasting lemmas, for arbitrary categories.
* `TwoCells.exists_associator_laws`: the laws of an associator, one variable at a time.
* `TwoCells.exists_induced_id_right_laws`, `TwoCells.exists_induced_id_left_laws`: the laws of
  a functor induced by a functor and an identity functor.
-/

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

namespace Squares

universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L] {J : Type u₃}
  [Category.{v₃} J] {U : Type u₄} [Category.{v₄} U] {K' : Type u₅} [Category.{v₅} K']
  {L' : Type u₆} [Category.{v₆} L'] {U' : Type u₇} [Category.{v₇} U']

/-- Two squares are pasted along their common side. -/
theorem paste {a₁ a₂ b₁ b₂ c₁ c₂ : K} {x : a₁ ⟶ a₂} {y : b₁ ⟶ b₂} {z : c₁ ⟶ c₂} {c : a₁ ⟶ b₁}
    {c' : a₂ ⟶ b₂} {d : b₁ ⟶ c₁} {d' : b₂ ⟶ c₂} (h : x ≫ c' = c ≫ y) (h' : y ≫ d' = d ≫ z) :
    x ≫ c' ≫ d' = (c ≫ d) ≫ z := by
  rw [reassoc_of% h, h', Category.assoc]

/-- The image of a square. -/
theorem image (G : K ⥤ L) {a₁ a₂ b₁ b₂ : K} {x : a₁ ⟶ a₂} {y : b₁ ⟶ b₂} {c : a₁ ⟶ b₁}
    {c' : a₂ ⟶ b₂} (h : x ≫ c' = c ≫ y) : G.map x ≫ G.map c' = G.map c ≫ G.map y := by
  rw [← G.map_comp, h, G.map_comp]

/-- A square, and a square at the image of its second side. -/
theorem step (G : K ⥤ L) {a₁ a₂ b₁ b₂ : K} {c₁ c₂ : L} {x : a₁ ⟶ a₂} {y : b₁ ⟶ b₂}
    {z : c₁ ⟶ c₂} {c : a₁ ⟶ b₁} {c' : a₂ ⟶ b₂} {d : G.obj b₁ ⟶ c₁} {d' : G.obj b₂ ⟶ c₂}
    (h : x ≫ c' = c ≫ y) (h' : G.map y ≫ d' = d ≫ z) :
    G.map x ≫ G.map c' ≫ d' = (G.map c ≫ d) ≫ z :=
  paste (image G h) h'

/-- An action square, and an action square at the image of its second side. -/
theorem act_step (G : K ⥤ L) {F : K ⥤ K} {F' : L ⥤ L} {a b p q s : K} {o u : L}
    {x : a ⟶ b} {δ : b ⟶ F.obj p} {e : p ⟶ q} {e' : a ⟶ s} {t : s ⟶ F.obj q}
    {δG : G.obj (F.obj p) ⟶ F'.obj (G.obj p)} {δG' : G.obj (F.obj q) ⟶ F'.obj (G.obj q)}
    {c : G.obj q ⟶ o} {c' : G.obj s ⟶ u} {w : u ⟶ F'.obj o}
    (h : x ≫ δ ≫ F.map e = e' ≫ t)
    (hn : G.map (F.map e) ≫ δG' = δG ≫ F'.map (G.map e))
    (h' : G.map t ≫ δG' ≫ F'.map c = c' ≫ w) :
    G.map x ≫ (G.map δ ≫ δG) ≫ F'.map (G.map e ≫ c) = (G.map e' ≫ c') ≫ w := by
  rw [Functor.map_comp F', Category.assoc, ← reassoc_of% hn, ← G.map_comp_assoc,
    ← G.map_comp_assoc, Category.assoc, h, G.map_comp, Category.assoc, h', Category.assoc]

/-- Three action squares, pasted along two functors. -/
theorem act_step₂ (G : K ⥤ L) (G₂ : L ⥤ U) {F : K ⥤ K} {F' : L ⥤ L} {F'' : U ⥤ U}
    {a b p q s : K} {o u : L} {o' u' : U}
    {x : a ⟶ b} {δ : b ⟶ F.obj p} {e : p ⟶ q} {e' : a ⟶ s} {t : s ⟶ F.obj q}
    {δG : G.obj (F.obj p) ⟶ F'.obj (G.obj p)} {δG' : G.obj (F.obj q) ⟶ F'.obj (G.obj q)}
    {c : G.obj q ⟶ o} {c' : G.obj s ⟶ u} {w : u ⟶ F'.obj o}
    {δK : G₂.obj (F'.obj (G.obj p)) ⟶ F''.obj (G₂.obj (G.obj p))}
    {δK' : G₂.obj (F'.obj o) ⟶ F''.obj (G₂.obj o)}
    {d : G₂.obj o ⟶ o'} {d' : G₂.obj u ⟶ u'} {v : u' ⟶ F''.obj o'}
    (h : x ≫ δ ≫ F.map e = e' ≫ t)
    (hn : G.map (F.map e) ≫ δG' = δG ≫ F'.map (G.map e))
    (h' : G.map t ≫ δG' ≫ F'.map c = c' ≫ w)
    (hn' : G₂.map (F'.map (G.map e ≫ c)) ≫ δK' = δK ≫ F''.map (G₂.map (G.map e ≫ c)))
    (h'' : G₂.map w ≫ δK' ≫ F''.map d = d' ≫ v) :
    G₂.map (G.map x) ≫ (G₂.map (G.map δ) ≫ G₂.map δG ≫ δK) ≫
        F''.map (G₂.map (G.map e ≫ c) ≫ d) = (G₂.map (G.map e' ≫ c') ≫ d') ≫ v := by
  rw [← G₂.map_comp_assoc (G.map δ)]
  exact act_step G₂ (act_step G h hn h') hn' h''

/-- Two isomorphisms to a common target intertwine the sources of two action squares. -/
theorem act_cancel {F : K ⥤ K} {a b p a' b' p' c d : K} {x : a ⟶ b} {y : a' ⟶ b'}
    {δ : b ⟶ F.obj p} {δ' : b' ⟶ F.obj p'} {τ : c ⟶ F.obj d} {s : p ≅ d} {s' : a ≅ c}
    {r : p' ≅ d} {r' : a' ≅ c} (h : x ≫ δ ≫ F.map s.hom = s'.hom ≫ τ)
    (h' : y ≫ δ' ≫ F.map r.hom = r'.hom ≫ τ) :
    x ≫ δ ≫ F.map (s ≪≫ r.symm).hom = (s' ≪≫ r'.symm).hom ≫ y ≫ δ' := by
  rw [Iso.trans_hom, F.map_comp, reassoc_of% h, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    Iso.symm_hom, cancel_epi s'.hom, ← cancel_epi r'.hom, ← reassoc_of% h', ← F.map_comp,
    r.hom_inv_id, F.map_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- A square followed by the image of the inverse of its last side. -/
theorem move_inv (G : K ⥤ L) {a b : K} {p r : L} {x : p ⟶ G.obj a} {y : p ⟶ r} {z : r ⟶ G.obj b}
    {δ : a ⟶ b} {μ : b ⟶ a} (h : x ≫ G.map δ = y ≫ z) (hδ : δ ≫ μ = 𝟙 a) :
    x = y ≫ z ≫ G.map μ := by
  rw [← Category.assoc, ← h, Category.assoc, ← G.map_comp, hδ, G.map_id, Category.comp_id]

/-- The form of `move_inv` for a composite. -/
theorem move_inv₂ (G : K ⥤ L) {a b : K} {p q r : L} {g : p ⟶ q} {e : q ⟶ G.obj a} {y : p ⟶ r}
    {z : r ⟶ G.obj b} {δ : a ⟶ b} {μ : b ⟶ a} (h : g ≫ e ≫ G.map δ = y ≫ z)
    (hδ : δ ≫ μ = 𝟙 a) : g ≫ e = y ≫ z ≫ G.map μ :=
  move_inv G ((Category.assoc _ _ _).trans h) hδ

/-- A square followed by the image of a second square. -/
theorem lift (G : K ⥤ L) {a₁ a₂ : L} {b₁ b₂ c₁ c₂ : K} {x : a₁ ⟶ a₂} {u : b₁ ⟶ b₂}
    {f : a₁ ⟶ G.obj b₁} {f' : a₂ ⟶ G.obj b₂} {t : c₁ ⟶ c₂} {e : b₁ ⟶ c₁} {e' : b₂ ⟶ c₂}
    (h : x ≫ f' = f ≫ G.map u) (h' : u ≫ e' = e ≫ t) :
    x ≫ f' ≫ G.map e' = (f ≫ G.map e) ≫ G.map t :=
  paste h (image G h')

/-- The image of a composite, from the squares of its two factors. -/
theorem split (H : K ⥤ L) (G : J ⥤ K) {a b c : J} {r₁ r₂ r₃ : L} {p : a ⟶ b} {q : b ⟶ c}
    {e₁ : H.obj (G.obj a) ⟶ r₁} {e₂ : H.obj (G.obj b) ⟶ r₂} {e₃ : H.obj (G.obj c) ⟶ r₃}
    {t : r₁ ⟶ r₂} {t' : r₂ ⟶ r₃} (h : H.map (G.map p) ≫ e₂ = e₁ ≫ t)
    (h' : H.map (G.map q) ≫ e₃ = e₂ ≫ t') :
    H.map (G.map (p ≫ q)) ≫ e₃ = e₁ ≫ t ≫ t' := by
  rw [G.map_comp, H.map_comp, Category.assoc, h', reassoc_of% h]

/-- The image of a composite ending in a further morphism, with targets in the image of `M`. -/
theorem split_after (H : K ⥤ L) (G : J ⥤ K) (M : U ⥤ L) {a b c : J} {d : K} {r₁ r₂ r₃ : U}
    {p : a ⟶ b} {q : b ⟶ c} {r : G.obj c ⟶ d} {e₁ : H.obj (G.obj a) ⟶ M.obj r₁}
    {e₂ : H.obj (G.obj b) ⟶ M.obj r₂} {e₃ : H.obj d ⟶ M.obj r₃} {u : r₁ ⟶ r₂} {v : r₂ ⟶ r₃}
    (h : H.map (G.map p) ≫ e₂ = e₁ ≫ M.map u)
    (h' : H.map (G.map q ≫ r) ≫ e₃ = e₂ ≫ M.map v) :
    H.map (G.map (p ≫ q) ≫ r) ≫ e₃ = e₁ ≫ M.map (u ≫ v) := by
  rw [G.map_comp, Category.assoc, H.map_comp, Category.assoc, h', reassoc_of% h, M.map_comp]

/-- A composite whose last factor is natural, with targets in the image of `M`. -/
theorem split_before (H : K ⥤ L) (M : U ⥤ L) {a b c d : K} {r₁ r₂ r₃ : U} {p : a ⟶ b}
    {q : b ⟶ c} {r : c ⟶ d} {e₁ : H.obj a ⟶ M.obj r₁} {e₂ : H.obj c ⟶ M.obj r₂}
    {e₃ : H.obj d ⟶ M.obj r₃} {u : r₁ ⟶ r₂} {v : r₂ ⟶ r₃}
    (h : H.map (p ≫ q) ≫ e₂ = e₁ ≫ M.map u) (h' : H.map r ≫ e₃ = e₂ ≫ M.map v) :
    H.map (p ≫ q ≫ r) ≫ e₃ = e₁ ≫ M.map (u ≫ v) := by
  rw [← Category.assoc p q r, H.map_comp, Category.assoc, h', reassoc_of% h, M.map_comp]

/-- A balancing square preceded by the natural square of its first factor. -/
theorem lift_bal (H : K ⥤ L) (G : J ⥤ L) {a b c : K} {j₁ j₂ j₃ i₁ i₂ : J}
    {v : a ⟶ b} {p : b ⟶ c} {f₁ : H.obj a ⟶ G.obj j₁} {f₂ : H.obj b ⟶ G.obj j₂} {l l' : L}
    {f₃ : H.obj c ⟶ l} {u : j₁ ⟶ j₂} {w : j₂ ⟶ j₃} {z : G.obj j₃ ⟶ l} {E : l ⟶ l'}
    {ē : j₃ ⟶ i₂} {e' : j₁ ⟶ i₁} {t : i₁ ⟶ i₂} {z' : G.obj i₂ ⟶ l'}
    (h₁ : H.map v ≫ f₂ = f₁ ≫ G.map u) (h₂ : H.map p ≫ f₃ = f₂ ≫ G.map w ≫ z)
    (hz : z ≫ E = G.map ē ≫ z') (h₃ : u ≫ w ≫ ē = e' ≫ t) :
    H.map (v ≫ p) ≫ f₃ ≫ E = (f₁ ≫ G.map e') ≫ G.map t ≫ z' := by
  rw [H.map_comp, Category.assoc, reassoc_of% h₂, hz, reassoc_of% h₁]
  simp only [← G.map_comp_assoc, Category.assoc, h₃]

/-- An action square preceded by the natural square of its first factor. -/
theorem lift_act (H : K ⥤ L) (G : J ⥤ L) {F : L ⥤ L} {a b c : K} {j₁ j₂ j₃ i₁ i₂ : J}
    {v : a ⟶ b} {p : b ⟶ c} {f₁ : H.obj a ⟶ G.obj j₁} {f₂ : H.obj b ⟶ G.obj j₂} {o l l' : L}
    {δ : H.obj c ⟶ F.obj o} {f₃ : o ⟶ l} {u : j₁ ⟶ j₂} {w : j₂ ⟶ j₃}
    {z : G.obj j₃ ⟶ F.obj l} {E : l ⟶ l'} {ē : j₃ ⟶ i₂} {e' : j₁ ⟶ i₁} {t : i₁ ⟶ i₂}
    {z' : G.obj i₂ ⟶ F.obj l'} (h₁ : H.map v ≫ f₂ = f₁ ≫ G.map u)
    (h₂ : H.map p ≫ δ ≫ F.map f₃ = f₂ ≫ G.map w ≫ z) (hz : z ≫ F.map E = G.map ē ≫ z')
    (h₃ : u ≫ w ≫ ē = e' ≫ t) :
    H.map (v ≫ p) ≫ δ ≫ F.map (f₃ ≫ E) = (f₁ ≫ G.map e') ≫ G.map t ≫ z' := by
  rw [H.map_comp, Category.assoc, F.map_comp, reassoc_of% h₂, hz, reassoc_of% h₁]
  simp only [← G.map_comp_assoc, Category.assoc, h₃]

/-- An action square followed by a natural square of its last side. -/
theorem act_post {F : L ⥤ L} {a b o s l l' m : L} {x : a ⟶ b} {δ : b ⟶ F.obj o} {f : o ⟶ l}
    {f' : a ⟶ s} {z : s ⟶ F.obj l} {E : l ⟶ l'} {E' : s ⟶ m} {z' : m ⟶ F.obj l'}
    (h : x ≫ δ ≫ F.map f = f' ≫ z) (hz : z ≫ F.map E = E' ≫ z') :
    x ≫ δ ≫ F.map (f ≫ E) = (f' ≫ E') ≫ z' := by
  rw [F.map_comp, reassoc_of% h, hz, Category.assoc]

/-- An action square preceded by the natural square of a first factor. -/
theorem act_pre (H : K ⥤ L) (G : J ⥤ K) {F : L ⥤ L} {a b c : J} {d : K} {o l r₁ r₂ : L}
    {p : a ⟶ b} {q : b ⟶ c} {r : G.obj c ⟶ d} {δ : H.obj d ⟶ F.obj o} {e : o ⟶ l}
    {e₁ : H.obj (G.obj a) ⟶ r₁} {e₂ : H.obj (G.obj b) ⟶ r₂} {t : r₁ ⟶ r₂} {t' : r₂ ⟶ F.obj l}
    (h : H.map (G.map p) ≫ e₂ = e₁ ≫ t)
    (h' : H.map (G.map q ≫ r) ≫ δ ≫ F.map e = e₂ ≫ t') :
    H.map (G.map (p ≫ q) ≫ r) ≫ δ ≫ F.map e = e₁ ≫ t ≫ t' := by
  rw [G.map_comp, Category.assoc, H.map_comp, Category.assoc, h', reassoc_of% h]

/-- An action square preceded by a natural morphism, with targets in the image of `M`. -/
theorem act_merge (H : K ⥤ L) (M : U ⥤ L) {F : L ⥤ L} {a b c : K} {o l : L} {r₁ r₂ r₃ : U}
    {p : a ⟶ b} {q : b ⟶ c} {δ : H.obj c ⟶ F.obj o} {e : o ⟶ l} {e₁ : H.obj a ⟶ M.obj r₁}
    {e₂ : H.obj b ⟶ M.obj r₂} {u : r₁ ⟶ r₂} {v : r₂ ⟶ r₃} {z : M.obj r₃ ⟶ F.obj l}
    (h : H.map p ≫ e₂ = e₁ ≫ M.map u) (h' : H.map q ≫ δ ≫ F.map e = e₂ ≫ M.map v ≫ z) :
    H.map (p ≫ q) ≫ δ ≫ F.map e = e₁ ≫ M.map (u ≫ v) ≫ z := by
  rw [H.map_comp, Category.assoc, h', reassoc_of% h, M.map_comp, Category.assoc]

/-- The square of a balancing followed by a natural morphism. -/
theorem bal_step (H : K ⥤ L) (G : J ⥤ K) (M : U ⥤ L) {a b c : J} {r : L} {r₁ r₂ r₃ : U}
    {p : a ⟶ b} {q : b ⟶ c} {g : H.obj (G.obj a) ⟶ r} {gm : H.obj (G.obj b) ⟶ M.obj r₁}
    {g' : H.obj (G.obj c) ⟶ M.obj r₃} {δ : r₁ ⟶ r₂} {μ : r₂ ⟶ r₁} {w : r₁ ⟶ r₃}
    {B : r ⟶ M.obj r₂} (h₁ : H.map (G.map p) ≫ gm ≫ M.map δ = g ≫ B)
    (h₂ : H.map (G.map q) ≫ g' = gm ≫ M.map w) (hδ : δ ≫ μ = 𝟙 r₁) :
    H.map (G.map (p ≫ q)) ≫ g' = g ≫ B ≫ M.map (μ ≫ w) := by
  rw [G.map_comp, H.map_comp, Category.assoc, h₂, M.map_comp μ w, ← reassoc_of% h₁,
    ← M.map_comp_assoc δ, hδ, M.map_id, Category.id_comp]

/-- The square of a balancing carried through an induced functor and a comparison. -/
theorem bal_induced (H : K ⥤ L) (M : J ⥤ K) (M' : U ⥤ L) {a : K} {n₁ n₂ : J}
    {r r' : L} {o₁ o₂ o₃ s t : U} {B : a ⟶ M.obj n₁} {v : n₁ ⟶ n₂} {f : H.obj a ⟶ r}
    {fm : H.obj (M.obj n₁) ⟶ M'.obj o₁} {f' : H.obj (M.obj n₂) ⟶ M'.obj o₂} {δ : o₁ ⟶ o₃}
    {μ : o₃ ⟶ o₁} {av : o₁ ⟶ o₂} {e' : o₂ ⟶ t} {e : o₃ ⟶ s} {μ' : s ⟶ t}
    {B' : r ⟶ M'.obj o₃} {E : r ⟶ r'} {B'' : r' ⟶ M'.obj s}
    (h₁ : H.map B ≫ fm ≫ M'.map δ = f ≫ B') (h₂ : H.map (M.map v) ≫ f' = fm ≫ M'.map av)
    (hδ : δ ≫ μ = 𝟙 o₁) (hB : B' ≫ M'.map e = E ≫ B'') (h₃ : μ ≫ av ≫ e' = e ≫ μ') :
    H.map (B ≫ M.map v) ≫ f' ≫ M'.map e' = (f ≫ E) ≫ B'' ≫ M'.map μ' := by
  have h : H.map B ≫ fm = f ≫ B' ≫ M'.map μ := move_inv M' (by rw [Category.assoc, h₁]) hδ
  rw [H.map_comp, Category.assoc, reassoc_of% h₂, reassoc_of% h, ← M'.map_comp av e',
    ← M'.map_comp μ, h₃, M'.map_comp, reassoc_of% hB, Category.assoc]

/-- A trailing image of an identity is dropped. -/
theorem of_comp_map_id {G : K ⥤ L} {a : K} {p q : L} {x : p ⟶ q} {f : q ⟶ G.obj a}
    {y : p ⟶ G.obj a} (h : x ≫ f ≫ G.map (𝟙 a) = y) : x ≫ f = y := by
  simpa using h

/-- An intermediate image of an identity is dropped. -/
theorem of_map_id_comp {G : K ⥤ L} {a : K} {p r : L} {x : p ⟶ r} {f : p ⟶ G.obj a}
    {z : G.obj a ⟶ r} (h : x = f ≫ G.map (𝟙 a) ≫ z) : x = f ≫ z := by
  simpa using h

/-- An action square read at the inverses of its lineators. -/
theorem inv_act (H : K ⥤ L) {F : L ⥤ L} {a b : K} {o l s : L} {w : a ⟶ b} {r : b ⟶ a}
    {δ : H.obj b ⟶ F.obj o} {μ : F.obj o ⟶ H.obj b} {e : o ⟶ l} {e' : H.obj a ⟶ s}
    {δ' : s ⟶ F.obj l} {μ' : F.obj l ⟶ s} (h : H.map w ≫ δ ≫ F.map e = e' ≫ δ')
    (hμ : μ ≫ δ = 𝟙 _) (hr : r ≫ w = 𝟙 b) (hδ' : δ' ≫ μ' = 𝟙 s) :
    μ ≫ H.map r ≫ e' = F.map e ≫ μ' := by
  have h' : e' = H.map w ≫ δ ≫ F.map e ≫ μ' := by
    rw [reassoc_of% h, hδ', Category.comp_id]
  rw [h', ← H.map_comp_assoc, hr, H.map_id, Category.id_comp, reassoc_of% hμ]

end Squares

universe u

variable {k : Type u} [Field k] {C D E F : TensCat k}

section associator

variable {M : BimodCatB C D} {N : BimodCatB D E} {K : BimodCatB E F} {P : BimodCatB C E}
  {X : BimodCatB C F} {Q : BimodCatB D F} {Y : BimodCatB C F}
  {cP : BimodCatB.Composite M N P} {cX : BimodCatB.Composite P K X}
  {cQ : BimodCatB.Composite N K Q} {cY : BimodCatB.Composite M Q Y}

/-- The comparison of an associator, with its laws one variable at a time. -/
theorem exists_associator_laws {a : X ⟶ Y}
    (h : TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor) :
    ∃ e : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.obj
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≅
          (cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x),
      (∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.map
            ((cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x) ≫ (e m' n x).hom =
          (e m n x).hom ≫ (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x)) ∧
      (∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.map
            ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
          (e m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app x)) ∧
      (∀ (m : M.carrier) (n : N.carrier) {x x' : K.carrier} (g : x ⟶ x'),
        a.toBimoduleFunctor.toFunctor.map
            ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map g) ≫ (e m n x').hom =
          (e m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.obj n).map g)) ∧
      (∀ (m : M.carrier) (β : D.carrier) (n : N.carrier) (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.map
              ((cX.functor.functor.map (cP.functor.balancing m β n).hom).app x) ≫
            (e m (β ⊙ₗ n) x).hom ≫
              (cY.functor.functor.obj m).map (δₗ (cQ.functor.functor.flip.obj x) β n) =
          (e (m ⊙ᵣ β) n x).hom ≫
            (cY.functor.balancing m β ((cQ.functor.functor.obj n).obj x)).hom) ∧
      (∀ (m : M.carrier) (n : N.carrier) (γ : E.carrier) (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.map
                ((cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
              (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom) ≫
            (e m n (γ ⊙ₗ x)).hom =
          (e m (n ⊙ᵣ γ) x).hom ≫ (cY.functor.functor.obj m).map (cQ.functor.balancing n γ x).hom) ∧
      (∀ (α : C.carrier) (m : M.carrier) (n : N.carrier) (x : K.carrier),
        a.toBimoduleFunctor.toFunctor.map
                ((cX.functor.functor.map (δₗ (cP.functor.functor.flip.obj n) α m)).app x ≫
              δₗ (cX.functor.functor.flip.obj x) α ((cP.functor.functor.obj m).obj n)) ≫
            δₗ a.toBimoduleFunctor.toFunctor α
                ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
              α ⊴ₗ (e m n x).hom =
          (e (α ⊙ₗ m) n x).hom ≫
            δₗ (cY.functor.functor.flip.obj ((cQ.functor.functor.obj n).obj x)) α m) ∧
      ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier) (d : F.carrier),
        a.toBimoduleFunctor.toFunctor.map
              (δᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)) x d) ≫
            δᵣ a.toBimoduleFunctor.toFunctor
                ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) d ≫
              (e m n x).hom ⊵ᵣ d =
          (e m n (x ⊙ᵣ d)).hom ≫
            (cY.functor.functor.obj m).map (δᵣ (cQ.functor.functor.obj n) x d) ≫
            δᵣ (cY.functor.functor.obj m) ((cQ.functor.functor.obj n).obj x) d := by
  obtain ⟨-, -, -, -, e, hnat, hbal₁, hbal₂, hl, hr⟩ := h
  exact ⟨e, fun f n x => by simpa using hnat f (𝟙 n) (𝟙 x),
    fun m _ _ g x => by simpa using hnat (𝟙 m) g (𝟙 x),
    fun m n _ _ g => by simpa using hnat (𝟙 m) (𝟙 n) g, hbal₁, hbal₂, hl, hr⟩

end associator

section induced

variable {M M' : BimodCatB C D} {N N' : BimodCatB D E} {Q Q' : BimodCatB C E}

/-- The comparison of a functor induced by `G` and an identity, with its laws one variable at a
time. -/
theorem exists_induced_id_right_laws {c : BimodCatB.Composite M N Q}
    {c' : BimodCatB.Composite M' N Q'} {G : M ⟶ M'} {H : Q ⟶ Q'}
    (h : BimodCatB.IsInducedFunctor c c' G (𝟙 N) H) :
    ∃ f : ∀ (m : M.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
            (c'.functor.functor.obj (G.toBimoduleFunctor.toFunctor.obj m)).obj n,
      (∀ {m m' : M.carrier} (v : m ⟶ m') (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map v).app n) ≫ (f m' n).hom =
          (f m n).hom ≫ (c'.functor.functor.map (G.toBimoduleFunctor.toFunctor.map v)).app n) ∧
      (∀ (m : M.carrier) {n n' : N.carrier} (w : n ⟶ n'),
        H.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj m).map w) ≫ (f m n').hom =
          (f m n).hom ≫ (c'.functor.functor.obj (G.toBimoduleFunctor.toFunctor.obj m)).map w) ∧
      (∀ (m : M.carrier) (b : D.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map (c.functor.balancing m b n).hom ≫ (f m (b ⊙ₗ n)).hom =
          (f (m ⊙ᵣ b) n).hom ≫
              (c'.functor.functor.map (δᵣ G.toBimoduleFunctor.toFunctor m b)).app n ≫
            (c'.functor.balancing (G.toBimoduleFunctor.toFunctor.obj m) b n).hom) ∧
      (∀ (α : C.carrier) (m : M.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map (δₗ (c.functor.functor.flip.obj n) α m) ≫
            δₗ H.toBimoduleFunctor.toFunctor α ((c.functor.functor.obj m).obj n) ≫
            α ⊴ₗ (f m n).hom =
          (f (α ⊙ₗ m) n).hom ≫
              (c'.functor.functor.map (δₗ G.toBimoduleFunctor.toFunctor α m)).app n ≫
            δₗ (c'.functor.functor.flip.obj n) α (G.toBimoduleFunctor.toFunctor.obj m)) ∧
      ∀ (m : M.carrier) (n : N.carrier) (x : E.carrier),
        H.toBimoduleFunctor.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
            δᵣ H.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n) x ≫
            (f m n).hom ⊵ᵣ x =
          (f m (n ⊙ᵣ x)).hom ≫
              δᵣ (c'.functor.functor.obj (G.toBimoduleFunctor.toFunctor.obj m)) n x := by
  obtain ⟨f, hnat, hbal, hl, hr⟩ := h
  refine ⟨f, fun v n => ?_, fun m _ _ w => ?_, fun m b n => ?_, hl, fun m n x => ?_⟩
  · have w := hnat v (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at w
    exact w
  · have w' := hnat (𝟙 m) w
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at w'
    exact w'
  · exact Squares.of_comp_map_id (G := c'.functor.functor.obj _) (hbal m b n)
  · exact Squares.of_map_id_comp (G := c'.functor.functor.obj _) (hr m n x)

/-- The comparison of a functor induced by an identity and `G`, with its laws one variable at a
time. -/
theorem exists_induced_id_left_laws {c : BimodCatB.Composite M N Q}
    {c' : BimodCatB.Composite M N' Q'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (h : BimodCatB.IsInducedFunctor c c' (𝟙 M) G H) :
    ∃ f : ∀ (m : M.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
            (c'.functor.functor.obj m).obj (G.toBimoduleFunctor.toFunctor.obj n),
      (∀ {m m' : M.carrier} (v : m ⟶ m') (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map ((c.functor.functor.map v).app n) ≫ (f m' n).hom =
          (f m n).hom ≫ (c'.functor.functor.map v).app (G.toBimoduleFunctor.toFunctor.obj n)) ∧
      (∀ (m : M.carrier) {n n' : N.carrier} (w : n ⟶ n'),
        H.toBimoduleFunctor.toFunctor.map ((c.functor.functor.obj m).map w) ≫ (f m n').hom =
          (f m n).hom ≫ (c'.functor.functor.obj m).map (G.toBimoduleFunctor.toFunctor.map w)) ∧
      (∀ (m : M.carrier) (b : D.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map (c.functor.balancing m b n).hom ≫
            (f m (b ⊙ₗ n)).hom ≫
            (c'.functor.functor.obj m).map (δₗ G.toBimoduleFunctor.toFunctor b n) =
          (f (m ⊙ᵣ b) n).hom ≫
              (c'.functor.balancing m b (G.toBimoduleFunctor.toFunctor.obj n)).hom) ∧
      (∀ (α : C.carrier) (m : M.carrier) (n : N.carrier),
        H.toBimoduleFunctor.toFunctor.map (δₗ (c.functor.functor.flip.obj n) α m) ≫
            δₗ H.toBimoduleFunctor.toFunctor α ((c.functor.functor.obj m).obj n) ≫
            α ⊴ₗ (f m n).hom =
          (f (α ⊙ₗ m) n).hom ≫
              δₗ (c'.functor.functor.flip.obj (G.toBimoduleFunctor.toFunctor.obj n)) α m) ∧
      ∀ (m : M.carrier) (n : N.carrier) (x : E.carrier),
        H.toBimoduleFunctor.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
            δᵣ H.toBimoduleFunctor.toFunctor ((c.functor.functor.obj m).obj n) x ≫
            (f m n).hom ⊵ᵣ x =
          (f m (n ⊙ᵣ x)).hom ≫ (c'.functor.functor.obj m).map
              (δᵣ G.toBimoduleFunctor.toFunctor n x) ≫
            δᵣ (c'.functor.functor.obj m) (G.toBimoduleFunctor.toFunctor.obj n) x := by
  obtain ⟨f, hnat, hbal, hl, hr⟩ := h
  refine ⟨f, fun v n => ?_, fun m _ _ w => ?_, fun m b n => ?_, fun α m n => ?_, hr⟩
  · have w := hnat v (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at w
    exact w
  · have w' := hnat (𝟙 m) w
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at w'
    exact w'
  · exact Squares.of_map_id_comp (G := c'.functor.functor.flip.obj _) (hbal m b n)
  · exact Squares.of_map_id_comp (G := c'.functor.functor.flip.obj _) (hl α m n)

end induced

end BraidedDualizability.TwoCells
