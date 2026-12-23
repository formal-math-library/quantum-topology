/-
The identity of the (3,3) move.
-/
import Canon.Lemmas.DouglasReutter.Moves.Contraction
import Canon.Lemmas.DouglasReutter.Moves.ThreeThree.Linear
import Canon.Lemmas.DouglasReutter.Moves.ThreeThree.Pasting

/-!
# The identity of the (3,3) move

Lemma 4.3.4 of Douglas and Reutter.  On either side two of the 10j symbols are merged by the
expansion along the short side of one of them, and the expansion along the short side of the
third gives the trace of one pasting of six cells against the cells of `0345`, `0235` and `0125`.
The two pastings are isotopic.

* `DouglasReutter.Moves.identityThreeThree`: the identity.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {a b c d e o02 o03 o04 o05 o13 o14 o15 o24 o25 o35 : B}
  {t012 : M.tensorObj a b ⟶ o02} {t013 : M.tensorObj a o13 ⟶ o03}
  {t014 : M.tensorObj a o14 ⟶ o04} {t015 : M.tensorObj a o15 ⟶ o05}
  {t023 : M.tensorObj o02 c ⟶ o03} {t024 : M.tensorObj o02 o24 ⟶ o04}
  {t025 : M.tensorObj o02 o25 ⟶ o05} {t034 : M.tensorObj o03 d ⟶ o04}
  {t035 : M.tensorObj o03 o35 ⟶ o05} {t045 : M.tensorObj o04 e ⟶ o05}
  {t123 : M.tensorObj b c ⟶ o13} {t124 : M.tensorObj b o24 ⟶ o14}
  {t125 : M.tensorObj b o25 ⟶ o15} {t134 : M.tensorObj o13 d ⟶ o14}
  {t135 : M.tensorObj o13 o35 ⟶ o15} {t145 : M.tensorObj o14 e ⟶ o15}
  {t234 : M.tensorObj c d ⟶ o24} {t235 : M.tensorObj c o35 ⟶ o25}
  {t245 : M.tensorObj o24 e ⟶ o25} {t345 : M.tensorObj d e ⟶ o35}

/-- The trace of the cells of two opposite 2-morphisms is their pairing. -/
theorem cellTrace_toCell_comp {p q r : B} {s : M.tensorObj a b ⟶ p} {s' : M.tensorObj p c ⟶ r}
    {u : M.tensorObj b c ⟶ q} {u' : M.tensorObj a q ⟶ r}
    (α : assocLeft M s s' ⟶ assocRight M u u') (β : assocRight M u u' ⟶ assocLeft M s s') :
    cellTrace h S (toCell α ≫ toCell' β) = h.tracePairing S _ _ β α :=
  congrArg h.endUnitEquiv (backTrace_congr S rfl rfl (heq_of_eq (eval_leftWord s s'))
    (comp_cell_heq rfl rfl (heq_of_eq (eval_leftWord s s')) (heq_of_eq (eval_rightWord u u'))
      (heq_of_eq (eval_leftWord s s')) (toCell_heq α) (toCell'_heq β)))

omit [IsAlgClosed k] in
/-- The positive symbol is linear in the cell of `0234`. -/
theorem posValue_isLinearMap_b₁ [IsAlgClosed k]
    (a₄ : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (a₂ : assocLeft M t013 t034 ⟶ assocRight M t134 t014)
    (a₀ : assocLeft M t123 t134 ⟶ assocRight M t234 t124)
    (b₃ : assocRight M t124 t014 ⟶ assocLeft M t012 t024) :
    IsLinearMap k (posValue h S t012 t123 t234 t013 t023 t124 t134 t014 t024 t034 a₄ a₂ a₀ b₃) :=
  isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ a₄ a₂ a₀ b₃)

/-- The positive symbol is linear in the cell of `0124`. -/
theorem posValue_isLinearMap_b₃ (a₄ : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (a₂ : assocLeft M t013 t034 ⟶ assocRight M t134 t014)
    (a₀ : assocLeft M t123 t134 ⟶ assocRight M t234 t124)
    (b₁ : assocRight M t234 t024 ⟶ assocLeft M t023 t034) :
    IsLinearMap k (fun b₃ : assocRight M t124 t014 ⟶ assocLeft M t012 t024 =>
      posValue h S t012 t123 t234 t013 t023 t124 t134 t014 t024 t034 a₄ a₂ a₀ b₃ b₁) :=
  isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ a₄ a₂ a₀ b₁)

/-- A contraction of products with a linear factor is linear. -/
theorem isLinearMap_contraction_mul {A X : B} {f g : A ⟶ X} {V : Type*} [AddCommGroup V]
    [Module k V] {φ : (f ⟶ g) → (g ⟶ f) → V → k} (hφ : ∀ x y, IsLinearMap k (φ x y))
    {ψ : (f ⟶ g) → k} :
    IsLinearMap k fun v => contraction h S f g fun x y => φ x y v * ψ x := by
  constructor <;> intros <;>
    simp only [contraction, (hφ _ _).map_add, (hφ _ _).map_smul, add_mul, smul_mul_assoc,
      Finset.sum_add_distrib, Finset.smul_sum]

/-- The word of a simple triangle is simple. -/
theorem simple_eval_tri {p : B} {t : M.tensorObj a b ⟶ p} (ht : Simple t) :
    Simple (tri t []).eval := by
  rw [eval_tri_nil]
  exact ht

/-- A contraction of zeros is zero. -/
theorem contraction_eq_zero {A X : B} {f g : A ⟶ X} {φ : (f ⟶ g) → (g ⟶ f) → k}
    (hφ : ∀ x y, φ x y = 0) : contraction h S f g φ = 0 :=
  Finset.sum_eq_zero fun _ _ => hφ _ _

section Merge

variable {A X A' X' : B} {f g : A ⟶ X} {f' g' : A' ⟶ X'}
  {z : (g' ⟶ f') → (g ⟶ f) → k} {W : (f ⟶ g) → (f' ⟶ g') → k} (D : k)

/-- A double contraction collapses against a pairing on its outer space. -/
theorem contraction_collapse_outer {v : (f' ⟶ g') → k} (c : g ⟶ f)
    (hz : ∀ y, IsLinearMap k (z y))
    (hW : ∀ e e', D * W e e' = h.tracePairing S g f c e * v e') :
    D * contraction h S f g (fun e d => contraction h S f' g' fun e' d' => z d' d * W e e') =
      contraction h S f' g' fun e' d' => z d' c * v e' := by
  refine Eq.trans ?_ (contraction_mul_tracePairing h S f g
    (IsLinearMap.mk' (fun d => contraction h S f' g' fun e' d' => z d' d * v e')
      (isLinearMap_contraction_mul h S fun _ y => hz y)) c)
  simp only [contraction, Finset.mul_sum, IsLinearMap.mk'_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, hW]
  ring

/-- A double contraction collapses against a pairing on its inner space. -/
theorem contraction_collapse_inner {v : (f ⟶ g) → k} (c : g' ⟶ f')
    (hz : ∀ x, IsLinearMap k fun y => z y x)
    (hW : ∀ e e', D * W e e' = v e * h.tracePairing S g' f' c e') :
    D * contraction h S f g (fun e d => contraction h S f' g' fun e' d' => z d' d * W e e') =
      contraction h S f g fun e d => z c d * v e := by
  simp only [contraction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (congrArg (fun x => x * _)
    (contraction_mul_tracePairing h S f' g' (IsLinearMap.mk' _ (hz (homDual h S f g i))) c))
  simp only [contraction, IsLinearMap.mk'_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, hW]
  ring

end Merge

include h in
/-- Through the short side of `01345` the pasting gives the symbol of `01235` and a pairing. -/
theorem dim_mul_cellTrace_left (h035 : Simple t035)
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (a1235 : assocLeft M t123 t135 ⟶ assocRight M t235 t125)
    (e0345 : assocLeft M t034 t045 ⟶ assocRight M t345 t035)
    (e0135 : assocLeft M t013 t035 ⟶ assocRight M t135 t015)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    h.dim S t035 * cellTrace h S (headLeft (toCell a0123) t034 t045 ≫
        (shortPath (toCell e0345) (toCell e0135)).pre ((tri t123 [d, e]).tensL [a]) ≫
          tailLeft t345 t015 (toCell a1235) ≫
            bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) =
      h.tracePairing S _ _ b0345 e0345 *
        posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 t035 a0123 e0135 a1235
          b0125 b0235 := by
  have := simple_eval_tri h035
  rw [comp_assoc₄, headLeft_shortPath_tailLeft, bigBack,
    ← show h.dim S (tri t035 []).eval = h.dim S t035 from congrArg (h.dim S) (eval_tri_nil _)]
  refine (dim_mul_cellTrace_shortGen (p := leftWord t012 t023) (q := tri t345 [])
    (A := leftWord t034 t045) (C := targetWord t235 t125 t015) (F := tri t035 [])
    h S _ _ _ _).trans ?_
  rw [cellTrace_toCell_comp, posValue_eq_cellTrace]

include h in
/-- Through another short side of `01345` the pasting has trace zero. -/
theorem cellTrace_left_eq_zero {t035' : M.tensorObj o03 o35 ⟶ o05} (h035 : Simple t035)
    (h035' : Simple t035') (hne : IsEmpty (t035' ≅ t035))
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (a1235 : assocLeft M t123 t135 ⟶ assocRight M t235 t125)
    (e0345 : assocLeft M t034 t045 ⟶ assocRight M t345 t035')
    (e0135 : assocLeft M t013 t035' ⟶ assocRight M t135 t015)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    cellTrace h S (headLeft (toCell a0123) t034 t045 ≫
        (shortPath (toCell e0345) (toCell e0135)).pre ((tri t123 [d, e]).tensL [a]) ≫
          tailLeft t345 t015 (toCell a1235) ≫
            bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) = 0 := by
  have := simple_eval_tri h035
  have := simple_eval_tri h035'
  rw [comp_assoc₄, headLeft_shortPath_tailLeft, bigBack]
  exact cellTrace_shortGen_eq_zero (p := leftWord t012 t023) (q := tri t345 [])
    (A := leftWord t034 t045) (C := targetWord t235 t125 t015) (F := tri t035' [])
    (F' := tri t035 []) h S ⟨fun η => hne.false
      (eqToIso (eval_tri_nil t035').symm ≪≫ η ≪≫ eqToIso (eval_tri_nil t035))⟩ _ _ _ _

include h in
/-- Through the short side of `01245` the pasting gives the symbol of `02345` and a pairing. -/
theorem dim_mul_cellTrace_right (h025 : Simple t025)
    (a0234 : assocLeft M t023 t034 ⟶ assocRight M t234 t024)
    (a2345 : assocLeft M t234 t245 ⟶ assocRight M t345 t235)
    (e0245 : assocLeft M t024 t045 ⟶ assocRight M t245 t025)
    (e0125 : assocLeft M t012 t025 ⟶ assocRight M t125 t015)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    h.dim S t025 * cellTrace h S (headRight t012 (toCell a0234) t045 ≫
        (shortPath (toCell e0245) (toCell e0125)).pre ((tri t234 [e]).tensL [a, b]) ≫
          tailRight (toCell a2345) t125 t015 ≫
            bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) =
      posValue h S t023 t234 t345 t024 t034 t235 t245 t025 t035 t045 a0234 e0245 a2345
          b0235 b0345 *
        h.tracePairing S _ _ b0125 e0125 := by
  have := simple_eval_tri h025
  rw [comp_assoc₄, headRight_shortPath_tailRight, bigBack_eq,
    ← show h.dim S (tri t025 []).eval = h.dim S t025 from congrArg (h.dim S) (eval_tri_nil _)]
  refine (dim_mul_cellTrace_shortGen (p := tri t012 []) (q := rightWord t345 t235)
    (A := sourceWord t023 t034 t045) (C := rightWord t125 t015) (F := tri t025 [])
    h S _ _ _ _).trans ?_
  exact congrArg₂ (· * ·) (posValue_eq_cellTrace h S a0234 e0245 a2345 b0235 b0345).symm
    (cellTrace_toCell_comp h S _ _)

include h in
/-- Through another short side of `01245` the pasting has trace zero. -/
theorem cellTrace_right_eq_zero {t025' : M.tensorObj o02 o25 ⟶ o05} (h025 : Simple t025)
    (h025' : Simple t025') (hne : IsEmpty (t025' ≅ t025))
    (a0234 : assocLeft M t023 t034 ⟶ assocRight M t234 t024)
    (a2345 : assocLeft M t234 t245 ⟶ assocRight M t345 t235)
    (e0245 : assocLeft M t024 t045 ⟶ assocRight M t245 t025')
    (e0125 : assocLeft M t012 t025' ⟶ assocRight M t125 t015)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    cellTrace h S (headRight t012 (toCell a0234) t045 ≫
        (shortPath (toCell e0245) (toCell e0125)).pre ((tri t234 [e]).tensL [a, b]) ≫
          tailRight (toCell a2345) t125 t015 ≫
            bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) = 0 := by
  have := simple_eval_tri h025
  have := simple_eval_tri h025'
  rw [comp_assoc₄, headRight_shortPath_tailRight, bigBack_eq]
  exact cellTrace_shortGen_eq_zero (p := tri t012 []) (q := rightWord t345 t235)
    (A := sourceWord t023 t034 t045) (C := rightWord t125 t015) (F := tri t025' [])
    (F' := tri t025 []) h S ⟨fun η => hne.false
      (eqToIso (eval_tri_nil t025').symm ≪≫ η ≪≫ eqToIso (eval_tri_nil t025))⟩ _ _ _ _

/-- A linear form on cells from a head, a whiskering and a tail. -/
noncomputable def whiskerForm {x y z : List B} (u : M.Word x y) {p q : M.Word y z}
    {w : M.Word x z} (H : Cell w (u.append p)) (T : Cell (u.append q) w) : Cell p q →ₗ[k] k :=
  (isLinearMap_cellTrace_comp h S H T).mk' _ ∘ₗ (isLinearMap_pre h u).mk' _

/-- The value of the linear form of a head, a whiskering and a tail. -/
theorem whiskerForm_apply {x y z : List B} (u : M.Word x y) {p q : M.Word y z} {w : M.Word x z}
    (H : Cell w (u.append p)) (T : Cell (u.append q) w) (α : Cell p q) :
    whiskerForm h S u H T α = cellTrace h S (H ≫ α.pre u ≫ T) :=
  rfl

include h in
/-- The symbols of `01345` and `01235`, contracted on `0135`, give one trace. -/
theorem contraction_posValue_left (h035 : Simple t035)
    (a0123 : assocLeft M t012 t023 ⟶ assocRight M t123 t013)
    (a0134 : assocLeft M t013 t034 ⟶ assocRight M t134 t014)
    (a0145 : assocLeft M t014 t045 ⟶ assocRight M t145 t015)
    (a1235 : assocLeft M t123 t135 ⟶ assocRight M t235 t125)
    (a1345 : assocLeft M t134 t145 ⟶ assocRight M t345 t135)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    contraction h S (assocLeft M t013 t035) (assocRight M t135 t015) (fun e0135 d0135 =>
        posValue h S t013 t134 t345 t014 t034 t135 t145 t015 t035 t045 a0134 a0145 a1345
            d0135 b0345 *
          posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 t035 a0123 e0135 a1235
            b0125 b0235) =
      cellTrace h S (middleLeft (toCell a0123) (toCell a0134) (toCell a0145) ≫
        ((shortPath (toCell a1345) (toCell a1235)).tensL [a]).post (tri t015 []) ≫
          bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) := by
  obtain ⟨R, i₀, hi₀⟩ := exists_homFamily_hom_eq h t035
  subst hi₀
  have key := sum_posValue_mul_cell h S R a0134 a0145 a1345
    (whiskerForm h S ((tri t123 [d, e]).tensL [a]) (headLeft (toCell a0123) t034 t045)
      (tailLeft t345 t015 (toCell a1235) ≫
        bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)))
  simp only [whiskerForm_apply] at key
  refine Eq.trans ?_ ((((Fintype.sum_eq_single i₀ ?zero).symm.trans key)).trans
    (congrArg (cellTrace h S) ((comp_assoc₄ _ _ _ _).trans
      ((comp_congr (headLeft_longPath_tailLeft _ _ _ _ _) rfl).trans (Category.assoc _ _ _)))))
  case zero =>
    exact fun i hi => mul_eq_zero_of_right _ (contraction_eq_zero h S fun _ _ =>
      contraction_eq_zero h S fun _ _ => mul_eq_zero_of_right _ (cellTrace_left_eq_zero h S
        (R.simple i₀) (R.simple i) ⟨fun η => hi (R.eq_of_iso i i₀ ⟨η⟩)⟩ _ _ _ _ _ _ _))
  refine (contraction_collapse_outer h S (h.dim S (R.hom i₀)) b0345
    (z := fun d3 d1 => posValue h S t013 t134 t345 t014 t034 t135 t145 t015 (R.hom i₀) t045
      a0134 a0145 a1345 d3 d1)
    (v := fun e3 => posValue h S t012 t123 t235 t013 t023 t125 t135 t015 t025 (R.hom i₀)
      a0123 e3 a1235 b0125 b0235) ?hz ?hW).symm
  · exact fun y => posValue_isLinearMap_b₁ h S a0134 a0145 a1345 y
  · exact fun _ _ => dim_mul_cellTrace_left h S (R.simple i₀) _ _ _ _ _ _ _

include h in
/-- The symbols of `02345` and `01245`, contracted on `0245`, give one trace. -/
theorem contraction_posValue_right (h025 : Simple t025)
    (a0124 : assocLeft M t012 t024 ⟶ assocRight M t124 t014)
    (a0145 : assocLeft M t014 t045 ⟶ assocRight M t145 t015)
    (a0234 : assocLeft M t023 t034 ⟶ assocRight M t234 t024)
    (a1245 : assocLeft M t124 t145 ⟶ assocRight M t245 t125)
    (a2345 : assocLeft M t234 t245 ⟶ assocRight M t345 t235)
    (b0125 : assocRight M t125 t015 ⟶ assocLeft M t012 t025)
    (b0235 : assocRight M t235 t025 ⟶ assocLeft M t023 t035)
    (b0345 : assocRight M t345 t035 ⟶ assocLeft M t034 t045) :
    contraction h S (assocLeft M t024 t045) (assocRight M t245 t025) (fun e0245 d0245 =>
        posValue h S t012 t124 t245 t014 t024 t125 t145 t015 t025 t045 a0124 a0145 a1245
            b0125 d0245 *
          posValue h S t023 t234 t345 t024 t034 t235 t245 t025 t035 t045 a0234 e0245 a2345
            b0235 b0345) =
      cellTrace h S (((shortPath (toCell a0234) (toCell a0124)).tensR [e]).post (tri t045 []) ≫
        middleRight (toCell a0145) (toCell a1245) (toCell a2345) ≫
          bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)) := by
  obtain ⟨R, i₀, hi₀⟩ := exists_homFamily_hom_eq h t025
  subst hi₀
  have key := sum_posValue_mul_cell h S R a0124 a0145 a1245
    (whiskerForm h S ((tri t234 [e]).tensL [a, b]) (headRight t012 (toCell a0234) t045)
      (tailRight (toCell a2345) t125 t015 ≫
        bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125)))
  simp only [whiskerForm_apply] at key
  refine Eq.trans ?_ ((((Fintype.sum_eq_single i₀ ?zero).symm.trans key)).trans
    (congrArg (cellTrace h S) ((comp_assoc₄ _ _ _ _).trans
      ((comp_congr (headRight_longPath_tailRight _ _ _ _ _) rfl).trans (Category.assoc _ _ _)))))
  case zero =>
    exact fun i hi => mul_eq_zero_of_right _ (contraction_eq_zero h S fun _ _ =>
      contraction_eq_zero h S fun _ _ => mul_eq_zero_of_right _ (cellTrace_right_eq_zero h S
        (R.simple i₀) (R.simple i) ⟨fun η => hi (R.eq_of_iso i i₀ ⟨η⟩)⟩ _ _ _ _ _ _ _))
  refine (contraction_collapse_inner h S (h.dim S (R.hom i₀)) b0125
    (z := fun d3 d1 => posValue h S t012 t124 t245 t014 t024 t125 t145 t015 (R.hom i₀) t045
      a0124 a0145 a1245 d3 d1)
    (v := fun e1 => posValue h S t023 t234 t345 t024 t034 t235 t245 (R.hom i₀) t035 t045
      a0234 e1 a2345 b0235 b0345) ?hz ?hW).symm
  · exact fun x => posValue_isLinearMap_b₃ h S a0124 a0145 a1245 x
  · exact fun _ _ => dim_mul_cellTrace_right h S (R.simple i₀) _ _ _ _ _ _ _

/-- Three nested contractions in the reverse order. -/
theorem contraction_comm₃ {A X A' X' A'' X'' : B} (f g : A ⟶ X) (f' g' : A' ⟶ X')
    (f'' g'' : A'' ⟶ X'')
    (Φ : (f ⟶ g) → (g ⟶ f) → (f' ⟶ g') → (g' ⟶ f') → (f'' ⟶ g'') → (g'' ⟶ f'') → k) :
    contraction h S f g (fun x y => contraction h S f' g' fun x' y' =>
        contraction h S f'' g'' fun x'' y'' => Φ x y x' y' x'' y'') =
      contraction h S f'' g'' fun x'' y'' => contraction h S f' g' fun x' y' =>
        contraction h S f g fun x y => Φ x y x' y' x'' y'' := by
  simp only [contraction]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

include h in
/-- **The identity of the (3,3) move** (Lemma 4.3.4 of Douglas and Reutter). -/
theorem identityThreeThree : IdentityThreeThree h S := by
  intro a o02 o03 o04 o05 b o13 o14 o15 c o24 o25 d o35 e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    t012 _ t013 _ t014 _ t015 _ t023 _ t025 h025 t034 _ t035 h035 t045 _ t123 _ t124 _
    t125 _ t134 _ t145 _ t234 _ t235 _ t245 _ t345 _
    a0123 b0125 a0134 a0145 b0235 b0345 a1234 a1245 a2345 R135 R024
  let Ψ : Cell (sourceWord t123 t134 t145) (targetWord t345 t235 t125) →ₗ[k] k :=
    (isLinearMap_cellTrace_comp h S (middleLeft (toCell a0123) (toCell a0134) (toCell a0145))
      (bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125))).mk' _ ∘ₗ
    (isLinearMap_post h (tri t015 [])).mk' _ ∘ₗ (isLinearMap_tensL h [a]).mk' _
  let Ψ' : Cell (sourceWord t012 t023 t034) (targetWord t234 t124 t014) →ₗ[k] k :=
    (isLinearMap_cellTrace_comp h S (𝟙 (firstWord t012 t023 t034 t045).eval)
      (middleRight (toCell a0145) (toCell a1245) (toCell a2345) ≫
        bigBack (toCell' b0345) (toCell' b0235) (toCell' b0125))).mk' _ ∘ₗ
    (isLinearMap_post h (tri t045 [])).mk' _ ∘ₗ (isLinearMap_tensR h [e]).mk' _
  have hl : ∀ i, _ = _ := fun i => contraction_comm₃ h S (assocLeft M t013 t035)
    (assocRight M (R135.hom i) t015) (assocLeft M t123 (R135.hom i)) (assocRight M t235 t125)
    (assocLeft M t134 t145) (assocRight M t345 (R135.hom i))
    fun a0135 b0135 a1235 b1235 a1345 b1345 =>
      posValue h S t123 t234 t345 t124 t134 t235 t245 t125 (R135.hom i) t145 a1234 a1245 a2345
          b1235 b1345 *
        posValue h S t013 t134 t345 t014 t034 (R135.hom i) t145 t015 t035 t045 a0134 a0145
          a1345 b0135 b0345 *
        posValue h S t012 t123 t235 t013 t023 t125 (R135.hom i) t015 t025 t035 a0123 a0135
          a1235 b0125 b0235
  have hr : ∀ i, _ = _ := fun i => contraction_comm h S (assocLeft M t012 (R024.hom i))
    (assocRight M t124 t014) (assocLeft M t023 t034) (assocRight M t234 (R024.hom i))
    fun a0124 b0124 a0234 b0234 =>
      contraction h S (assocLeft M (R024.hom i) t045) (assocRight M t245 t025) fun a0245 b0245 =>
        posValue h S t023 t234 t345 (R024.hom i) t034 t235 t245 t025 t035 t045 a0234 a0245 a2345
            b0235 b0345 *
          posValue h S t012 t124 t245 t014 (R024.hom i) t125 t145 t015 t025 t045 a0124 a0145 a1245
            b0125 b0245 *
          posValue h S t012 t123 t234 t013 t023 t124 t134 t014 (R024.hom i) t034 a0123 a0134 a1234
            b0124 b0234
  refine (Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (fun x => _ * x) ((hl i).trans ?_))
    (sum_posValue_mul_cell h S R135 a1234 a1245 a2345 Ψ)).trans (Eq.trans ?_
    ((sum_posValue_mul_cell h S R024 a0123 a0134 a1234 Ψ').symm.trans
      (Finset.sum_congr rfl fun i _ => congrArg (fun x => _ * x) ((hr i).trans ?_).symm)))
  · simp only [contraction]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    refine Eq.trans ?_ (congrArg (fun x => _ * x) (contraction_posValue_left h S h035
      a0123 a0134 a0145 _ _ b0125 b0235 b0345))
    simp only [contraction, Finset.mul_sum, mul_assoc]
  · refine congrArg (cellTrace h S) ((comp_congr₂ (middleLeft_longPath (toCell a0123)
      (toCell a0134) (toCell a0145) (toCell a1234) (toCell a1245) (toCell a2345))).trans ?_)
    exact (Category.id_comp _).symm
  · simp only [contraction]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    refine Eq.trans ?_ (congrArg (fun x => _ * x) ((contraction_posValue_right h S h025
      _ a0145 _ a1245 a2345 b0125 b0235 b0345).trans
        (congrArg (cellTrace h S) (Category.id_comp _).symm)))
    simp only [contraction, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

end DouglasReutter.Moves
