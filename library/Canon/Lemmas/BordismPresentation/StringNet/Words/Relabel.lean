import Canon.Lemmas.BordismPresentation.StringNet.Words.Bend

/-!
# Words with relabelled letters

When every letter is replaced by another one with an isomorphic object, the products of words are
isomorphic.  If the coevaluations and evaluations of the letters correspond, then so do the bent and
the rotated values.

## Main definitions and results

* `BordismPresentation.StringNets.Relabelled`: morphisms that correspond.
* `BordismPresentation.StringNets.Relabelled.comp`, `Relabelled.inWord`: operations on them.
* `BordismPresentation.StringNets.LetterPairing.relabelled_bend`, `relabelled_turn`: bending and
  rotating.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w w' v u

variable {ι : Type w} {κ : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {o' : κ → C} {m : ι → κ} (e : ∀ l, o l ≅ o' (m l))

/-- The isomorphism between the products of a word and of the word of the new letters. -/
def relabel : ∀ L : List ι, listObj o L ≅ listObj o' (L.map m)
  | [] => Iso.refl _
  | l :: L => e l ⊗ᵢ relabel L

/-- The morphism `g` is the morphism `f` with new letters. -/
def Relabelled {L L' : List ι} {K K' : List κ} (h : L.map m = K) (h' : L'.map m = K')
    (f : listObj o L ⟶ listObj o L') (g : listObj o' K ⟶ listObj o' K') : Prop :=
  f ≫ (relabel e L').hom ≫ (castIso o' h').hom = (relabel e L).hom ≫ (castIso o' h).hom ≫ g

variable {e}

/-- The product of a concatenation with new letters. -/
theorem relabel_append (U V : List ι) (h : (U ++ V).map m = U.map m ++ V.map m) :
    (relabel e (U ++ V)).hom ≫ (castIso o' h).hom ≫ (appIso o' (U.map m) (V.map m)).hom =
      (appIso o U V).hom ≫ ((relabel e U).hom ⊗ₘ (relabel e V).hom) := by
  induction U with
  | nil =>
    change (relabel e V).hom ≫ 𝟙 _ ≫ (λ_ _).inv = (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (relabel e V).hom)
    rw [Category.id_comp, id_tensorHom, leftUnitor_inv_naturality]
  | cons l U ih =>
    have hc : ∀ {A B : List κ} (h : A = B) (h' : m l :: A = m l :: B),
        (castIso o' h').hom = o' (m l) ◁ (castIso o' h).hom := fun h _ => by
      subst h
      simp
    have ih := ih (by simp)
    change ((e l).hom ⊗ₘ (relabel e (U ++ V)).hom) ≫ (castIso o' h).hom ≫
        o' (m l) ◁ (appIso o' (U.map m) (V.map m)).hom ≫ (α_ _ _ _).inv =
      (o l ◁ (appIso o U V).hom ≫ (α_ _ _ _).inv) ≫
        (((e l).hom ⊗ₘ (relabel e U).hom) ⊗ₘ (relabel e V).hom)
    rw [hc (by simp) h, Category.assoc, ← associator_inv_naturality]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
    rw [← ih]

namespace Relabelled

variable {L L' L'' X Y U W : List ι} {K K' K'' X' Y' U' W' : List κ}

theorem comp {h : L.map m = K} {h' : L'.map m = K'} {h'' : L''.map m = K''}
    {f : listObj o L ⟶ listObj o L'} {f' : listObj o' K ⟶ listObj o' K'}
    {g : listObj o L' ⟶ listObj o L''} {g' : listObj o' K' ⟶ listObj o' K''}
    (hf : Relabelled e h h' f f') (hg : Relabelled e h' h'' g g') :
    Relabelled e h h'' (f ≫ g) (f' ≫ g') := by
  unfold Relabelled at *
  rw [Category.assoc, hg, ← Category.assoc, ← Category.assoc, Category.assoc f, hf]
  simp

theorem castIso {h : L.map m = K} {h' : L'.map m = K'} (k : L = L') (k' : K = K') :
    Relabelled e h h' (castIso o k).hom (castIso o' k').hom := by
  subst k h k'
  simp [Relabelled]

/-- A word on the left. -/
theorem onRight {hX : X.map m = X'} {hY : Y.map m = Y'} {f : listObj o X ⟶ listObj o Y}
    {f' : listObj o' X' ⟶ listObj o' Y'} (hf : Relabelled e hX hY f f') (U : List ι)
    (h : (U ++ X).map m = U.map m ++ X') (h' : (U ++ Y).map m = U.map m ++ Y') :
    Relabelled e h h' (StringNets.onRight U f) (StringNets.onRight (U.map m) f') := by
  subst hX hY
  unfold Relabelled at *
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] at hf
  rw [← cancel_mono (appIso o' (U.map m) (Y.map m)).hom]
  simp only [StringNets.onRight, Category.assoc, Iso.inv_hom_id, Category.comp_id, relabel_append]
  rw [reassoc_of% (relabel_append (e := e) U X h)]
  simp only [Iso.inv_hom_id_assoc, ← id_tensorHom, tensorHom_comp_tensorHom, hf, Category.id_comp,
    Category.comp_id]

/-- A word on the right. -/
theorem onLeft {hX : X.map m = X'} {hY : Y.map m = Y'} {f : listObj o X ⟶ listObj o Y}
    {f' : listObj o' X' ⟶ listObj o' Y'} (hf : Relabelled e hX hY f f') (W : List ι)
    (h : (X ++ W).map m = X' ++ W.map m) (h' : (Y ++ W).map m = Y' ++ W.map m) :
    Relabelled e h h' (StringNets.onLeft f W) (StringNets.onLeft f' (W.map m)) := by
  subst hX hY
  unfold Relabelled at *
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp] at hf
  rw [← cancel_mono (appIso o' (Y.map m) (W.map m)).hom]
  simp only [StringNets.onLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id, relabel_append]
  rw [reassoc_of% (relabel_append (e := e) X W h)]
  simp only [Iso.inv_hom_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hf, Category.id_comp,
    Category.comp_id]

/-- A morphism inside a word. -/
theorem inWord {hX : X.map m = X'} {hY : Y.map m = Y'} {f : listObj o X ⟶ listObj o Y}
    {f' : listObj o' X' ⟶ listObj o' Y'} (hf : Relabelled e hX hY f f') {hL : L.map m = K}
    {hL' : L'.map m = K'} (hU : U.map m = U') (hW : W.map m = W') {h : L = U ++ (X ++ W)}
    {h' : L' = U ++ (Y ++ W)} {k : K = U' ++ (X' ++ W')} {k' : K' = U' ++ (Y' ++ W')} :
    Relabelled e hL hL' (StringNets.inWord U W h h' f) (StringNets.inWord U' W' k k' f') := by
  subst hU hW
  exact (castIso h k).comp (((hf.onLeft W (by simp [hX]) (by simp [hY])).onRight U
    (by simp [hX]) (by simp [hY])).comp (castIso h'.symm k'.symm))

end Relabelled

namespace LetterPairing

variable {flip : ι → ι} {flip' : κ → κ} {P : LetterPairing o flip} {P' : LetterPairing o' flip'}
  (hm : ∀ l, m (flip l) = flip' (m l))

include hm in
/-- The opposite word with new letters. -/
theorem map_revFlip (X : List ι) : (revFlip flip X).map m = revFlip flip' (X.map m) := by
  simp [revFlip, List.map_reverse, Function.comp_def, hm]

variable (hu : ∀ l, Relabelled e (K := []) (K' := [flip' (m l), m l]) rfl (by simp [hm])
    (P.unit l) (P'.unit (m l)))
  (hc : ∀ l, Relabelled e (K := [m l, flip' (m l)]) (K' := []) (by simp [hm]) rfl
    (P.counit l) (P'.counit (m l)))

include hu in
/-- Cups with new letters. -/
theorem relabelled_cup : ∀ X : List ι, Relabelled e (K := []) rfl
    (by rw [List.map_append, map_revFlip hm]) (P.cup X) (P'.cup (X.map m))
  | [] => Relabelled.castIso rfl rfl
  | l :: X => (relabelled_cup X).comp ((hu l).inWord (map_revFlip hm X) rfl)

include hc in
/-- Caps with new letters. -/
theorem relabelled_cap : ∀ X : List ι, Relabelled e (K' := []) (by
    rw [List.map_append, map_revFlip hm]) rfl (P.cap X) (P'.cap (X.map m))
  | [] => Relabelled.castIso rfl rfl
  | l :: X => ((relabelled_cap X).inWord rfl (by simp [hm])).comp (hc l)

include hc in
/-- **A bent value with new letters.** -/
theorem relabelled_bend {X V L : List ι} {X' V' L' : List κ} (hX : X.map m = X')
    (hV : V.map m = V') (hL : L.map m = L') (h : L = revFlip flip X ++ V)
    (h' : L' = revFlip flip' X' ++ V') {b : listObj o [] ⟶ listObj o L}
    {b' : listObj o' [] ⟶ listObj o' L'} (hb : Relabelled e rfl hL b b') :
    Relabelled e hX hV (P.bend X h b) (P'.bend X' h' b') := by
  subst hX
  exact Relabelled.comp (h' := by simp [hL]) (hb.inWord rfl rfl)
    ((relabelled_cap hm hc X).inWord rfl hV)

include hu hc in
/-- **A rotated value with new letters.** -/
theorem relabelled_turn {U V L M : List ι} {U' V' L' M' : List κ} (hU : U.map m = U')
    (hV : V.map m = V') (hL : L.map m = L') (hM : M.map m = M') (h : L = U ++ V) (k : M = V ++ U)
    (h' : L' = U' ++ V') (k' : M' = V' ++ U') {a : listObj o [] ⟶ listObj o L}
    {a' : listObj o' [] ⟶ listObj o' L'} (ha : Relabelled e rfl hL a a') :
    Relabelled e rfl hM (P.turn U V h k a) (P'.turn U' V' h' k' a') := by
  subst hU
  exact (relabelled_cup hm hu U).comp
    ((relabelled_bend hm hc (map_revFlip hm U) hV hL _ _ ha).inWord rfl rfl)

end LetterPairing

end BordismPresentation.StringNets
