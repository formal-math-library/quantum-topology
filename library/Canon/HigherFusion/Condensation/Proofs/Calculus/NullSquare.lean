import Canon.HigherFusion.Condensation.Proofs.Calculus.Composition
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence

/-!
# Squares that factor through an equivalence, recognised on classes

A square of n-uple simplicial spaces from `φ : Q ⟶ Q'` to `φ₂ : R ⟶ R'` that factors through an
equivalence of two spaces has two properties: what `φ` identifies it identifies, and what comes
from `Q'` is reached by `φ₂`. This file records these properties by recursion on `n`, on objects
and on the spaces of arrows, without reference to a factorisation, and proves the closure
properties that make them usable: they pass to composites, and a levelwise weak equivalence after
the square can be cancelled.

## Main definitions

* `HigherFusion.Condensation.IsNullSquare φ φ₂ b b'`.

## Main results

* `HigherFusion.Condensation.IsNullSquare.postcomp`, `precomp`, `of_postcomp`
* `HigherFusion.Condensation.isNullSquare_of_levelwise`
* `HigherFusion.Condensation.isNullSquare_of_factor`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- The square `(b, b')` from `φ` to `φ₂` sends everything that `φ` identifies to equal classes and
has every class that comes from the target of `φ` in the image of `φ₂`: on homotopy classes of maps
out of any simplicial set for `n = 0`, and on path components of objects and recursively on the
spaces of arrows between objects of the source for `n + 1`. -/
def IsNullSquare : {n : ℕ} → {Q Q' R R' : NUpleSimplicialSpace.{u} n} →
    (Q ⟶ Q') → (R ⟶ R') → (Q ⟶ R) → (Q' ⟶ R') → Prop
  | 0, Q, Q', R, _, φ, φ₂, b, b' =>
    (∀ (T : SSet.{u}) (f g : T ⟶ Q.obj (op (zeroIndex 0))),
      HomotopyClass.mk (f ≫ φ.app _) = HomotopyClass.mk (g ≫ φ.app _) →
        HomotopyClass.mk (f ≫ b.app _) = HomotopyClass.mk (g ≫ b.app _)) ∧
      ∀ (T : SSet.{u}) (h : T ⟶ Q'.obj (op (zeroIndex 0))), ∃ f : T ⟶ R.obj (op (zeroIndex 0)),
        HomotopyClass.mk (f ≫ φ₂.app _) = HomotopyClass.mk (h ≫ b'.app _)
  | _ + 1, Q, Q', R, R', φ, φ₂, b, b' =>
    (∀ p q : Q.Obj, SSet.π₀.mk (objMap φ p) = SSet.π₀.mk (objMap φ q) →
        SSet.π₀.mk (objMap b p) = SSet.π₀.mk (objMap b q)) ∧
      (∀ y : Q'.Obj, ∃ x : R.Obj, SSet.π₀.mk (objMap φ₂ x) = SSet.π₀.mk (objMap b' y)) ∧
      ∀ (p q : Q.Obj) (p' q' : Q'.Obj) (p₁ q₁ : R.Obj) (p'' q'' : R'.Obj)
        (hp : objMap φ p = p') (hq : objMap φ q = q')
        (hp₁ : objMap b p = p₁) (hq₁ : objMap b q = q₁)
        (hp₂ : objMap φ₂ p₁ = p'') (hq₂ : objMap φ₂ q₁ = q'')
        (hp'' : objMap b' p' = p'') (hq'' : objMap b' q' = q''),
        IsNullSquare (homSpaceMapOfEq φ hp hq) (homSpaceMapOfEq φ₂ hp₂ hq₂)
          (homSpaceMapOfEq b hp₁ hq₁) (homSpaceMapOfEq b' hp'' hq'')

variable {n : ℕ}

/-- A commutative square induces commutative squares on spaces of arrows. -/
theorem homSpaceMapOfEq_square {X Y Z W : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    {g : Y ⟶ W} {h : X ⟶ Z} {k : Z ⟶ W} (w : f ≫ g = h ≫ k) {x x' : X.Obj} {y y' : Y.Obj}
    {z z' : Z.Obj} {v v' : W.Obj} (hy : objMap f x = y) (hy' : objMap f x' = y')
    (hz : objMap h x = z) (hz' : objMap h x' = z') (hg : objMap g y = v) (hg' : objMap g y' = v')
    (hk : objMap k z = v) (hk' : objMap k z' = v') :
    homSpaceMapOfEq f hy hy' ≫ homSpaceMapOfEq g hg hg' =
      homSpaceMapOfEq h hz hz' ≫ homSpaceMapOfEq k hk hk' := by
  have a : objMap (f ≫ g) x = v := (congrArg (objMap g) hy).trans hg
  have a' : objMap (f ≫ g) x' = v' := (congrArg (objMap g) hy').trans hg'
  have c : objMap (h ≫ k) x = v := (congrArg (objMap k) hz).trans hk
  have c' : objMap (h ≫ k) x' = v' := (congrArg (objMap k) hz').trans hk'
  exact ((homSpaceMapOfEq_comp f g hy hy' hg hg' a a').symm.trans
    (homSpaceMapOfEq_congr w a a' c c')).trans (homSpaceMapOfEq_comp h k hz hz' hk hk' c c')

/-- A null square followed by any square is null. -/
theorem IsNullSquare.postcomp : ∀ {n : ℕ} {Q Q' R R' S S' : NUpleSimplicialSpace.{u} n}
    {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {φ₃ : S ⟶ S'} {b : Q ⟶ R} {b' : Q' ⟶ R'} {c : R ⟶ S} {c' : R' ⟶ S'},
    IsNullSquare φ φ₂ b b' → b ≫ φ₂ = φ ≫ b' → c ≫ φ₃ = φ₂ ≫ c' →
    IsNullSquare φ φ₃ (b ≫ c) (b' ≫ c')
  | 0, _, _, _, _, _, _, φ, φ₂, φ₃, b, b', c, c', h, _, hc => by
    refine ⟨fun T f g hfg => ?_, fun T y => ?_⟩
    · simpa only [NatTrans.comp_app, Category.assoc] using
        HomotopyClass.mk_comp_congr_left (h.1 T f g hfg) (c.app _)
    · obtain ⟨f, hf⟩ := h.2 T y
      refine ⟨f ≫ c.app _, ?_⟩
      have e : c.app (op (zeroIndex 0)) ≫ φ₃.app _ = φ₂.app _ ≫ c'.app _ := by
        rw [← NatTrans.comp_app, hc, NatTrans.comp_app]
      rw [Category.assoc, e, NatTrans.comp_app]
      simpa only [Category.assoc] using HomotopyClass.mk_comp_congr_left hf (c'.app _)
  | n + 1, Q, Q', R, R', S, S', φ, φ₂, φ₃, b, b', c, c', h, hb, hc => by
    refine ⟨fun p q hpq => π₀_mk_objMap_congr c (h.1 p q hpq), fun y => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := h.2.1 y
      refine ⟨objMap c x, ?_⟩
      have e : objMap φ₃ (objMap c x) = objMap c' (objMap φ₂ x) :=
        congrArg (fun f => objMap f x) hc
      rw [e]
      exact π₀_mk_objMap_congr c' hx
    · intro p q p' q' s t s' t' hp hq hs ht hs₂ ht₂ hs' ht'
      have eb : ∀ {z : Q.Obj} {z' : Q'.Obj}, objMap φ z = z' →
          objMap φ₂ (objMap b z) = objMap b' z' := fun {z _} hz =>
        (congrArg (fun f => objMap f z) hb).trans (congrArg (objMap b') hz)
      rw [homSpaceMapOfEq_comp b c rfl rfl hs ht hs ht,
        homSpaceMapOfEq_comp b' c' rfl rfl hs' ht' hs' ht']
      exact (h.2.2 p q p' q' _ _ _ _ hp hq rfl rfl (eb hp) (eb hq) rfl rfl).postcomp
        (homSpaceMapOfEq_square hb rfl rfl hp hq (eb hp) (eb hq) rfl rfl)
        (homSpaceMapOfEq_square hc hs ht (eb hp) (eb hq) hs₂ ht₂ hs' ht')

/-- Any square followed by a null square is null. -/
theorem IsNullSquare.precomp : ∀ {n : ℕ} {P P' Q Q' R R' : NUpleSimplicialSpace.{u} n}
    {φ₀ : P ⟶ P'} {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : Q ⟶ R} {b' : Q' ⟶ R'},
    IsNullSquare φ φ₂ b b' → a ≫ φ = φ₀ ≫ a' →
    IsNullSquare φ₀ φ₂ (a ≫ b) (a' ≫ b')
  | 0, _, _, _, _, _, _, φ₀, φ, φ₂, a, a', b, b', h, ha => by
    refine ⟨fun T f g hfg => ?_, fun T y => ?_⟩
    · have e : a.app (op (zeroIndex 0)) ≫ φ.app _ = φ₀.app _ ≫ a'.app _ := by
        rw [← NatTrans.comp_app, ha, NatTrans.comp_app]
      simpa only [NatTrans.comp_app, Category.assoc] using h.1 T (f ≫ a.app _) (g ≫ a.app _) (by
        simpa only [Category.assoc, e] using HomotopyClass.mk_comp_congr_left hfg (a'.app _))
    · obtain ⟨f, hf⟩ := h.2 T (y ≫ a'.app _)
      exact ⟨f, by simpa only [NatTrans.comp_app, Category.assoc] using hf⟩
  | n + 1, P, P', Q, Q', R, R', φ₀, φ, φ₂, a, a', b, b', h, ha => by
    have ea : ∀ {z : P.Obj} {z' : P'.Obj}, objMap φ₀ z = z' →
        objMap φ (objMap a z) = objMap a' z' := fun {z _} hz =>
      (congrArg (fun f => objMap f z) ha).trans (congrArg (objMap a') hz)
    refine ⟨fun p q hpq => h.1 (objMap a p) (objMap a q) ?_, fun y => h.2.1 (objMap a' y), ?_⟩
    · rw [ea rfl, ea rfl]
      exact π₀_mk_objMap_congr a' hpq
    intro p q p' q' s t s' t' hp hq hs ht hs₂ ht₂ hs' ht'
    rw [homSpaceMapOfEq_comp a b rfl rfl hs ht hs ht,
      homSpaceMapOfEq_comp a' b' rfl rfl hs' ht' hs' ht']
    exact (h.2.2 _ _ _ _ s t s' t' (ea hp) (ea hq) hs ht hs₂ ht₂ hs' ht').precomp
      (homSpaceMapOfEq_square ha rfl rfl hp hq (ea hp) (ea hq) rfl rfl)

/-- A weak homotopy equivalence of Kan complexes induces a bijection of homotopy classes of maps
into its source and target. -/
theorem bijective_postcomp_of_isWeakEquivalence {A B : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] {w : A ⟶ B} (hw : IsWeakEquivalence w) (T : SSet.{u}) :
    Function.Bijective (HomotopyClass.postcomp T w) := by
  obtain ⟨v, h₁, h₂⟩ := hw.exists_homotopyInverse
  refine Function.bijective_iff_has_inverse.2
    ⟨HomotopyClass.postcomp T v, fun c => ?_, fun c => ?_⟩ <;>
  obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
  · simpa only [HomotopyClass.postcomp_mk, Category.assoc, Category.comp_id] using
      HomotopyClass.mk_comp_congr_right k h₁
  · simpa only [HomotopyClass.postcomp_mk, Category.assoc, Category.comp_id] using
      HomotopyClass.mk_comp_congr_right k h₂

/-- A levelwise weak equivalence of n-fold Segal spaces of Kan complexes, as a square from itself
to itself, is null. -/
theorem isNullSquare_of_levelwise : ∀ {n : ℕ} {Q Q' : NUpleSimplicialSpace.{u} n} (φ : Q ⟶ Q'),
    (∀ K, SSet.KanComplex (Q.obj K)) → (∀ K, SSet.KanComplex (Q'.obj K)) →
    (∀ K, IsWeakEquivalence (φ.app K)) → IsNullSquare φ φ (𝟙 Q) (𝟙 Q')
  | 0, _, _, φ, kQ, kQ', hφ => by
    have := kQ (op (zeroIndex 0))
    have := kQ' (op (zeroIndex 0))
    have hb := bijective_postcomp_of_isWeakEquivalence (hφ (op (zeroIndex 0)))
    refine ⟨fun T f g hfg => ?_, fun T y => ?_⟩
    · simpa using (hb T).1 (a₁ := HomotopyClass.mk f) (a₂ := HomotopyClass.mk g) hfg
    · obtain ⟨c, hc⟩ := (hb T).2 (HomotopyClass.mk y)
      obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
      exact ⟨f, by simpa using hc⟩
  | n + 1, Q, Q', φ, kQ, kQ', hφ => by
    refine ⟨fun p q hpq => (hφ (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_,
      fun y => exists_π₀_mk_objMap_eq φ hφ y, ?_⟩
    · rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    intro p q p' q' s t s' t' hp hq hs ht hs₂ ht₂ hs' ht'
    obtain rfl : p = s := hs
    obtain rfl : q = t := ht
    obtain rfl : p' = s' := hs'
    obtain rfl : q' = t' := ht'
    exact (congrArg₂ (IsNullSquare (homSpaceMapOfEq φ hp hq) (homSpaceMapOfEq φ hs₂ ht₂))
        (homSpaceMapOfEq_id p q _ _) (homSpaceMapOfEq_id p' q' _ _)).mpr
      (isNullSquare_of_levelwise _ (kanComplex_homSpace_obj kQ _ _)
        (kanComplex_homSpace_obj kQ' _ _)
        (isWeakEquivalence_homSpaceMapOfEq_app φ hp hq kQ kQ' hφ))

/-- A square that factors through a levelwise weak equivalence of spaces of Kan complexes is null. -/
theorem isNullSquare_of_factor {P P' Q Q' R R' : NUpleSimplicialSpace.{u} n} {φ₀ : P ⟶ P'}
    {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {a : P ⟶ Q} {a' : P' ⟶ Q'} {b : Q ⟶ R} {b' : Q' ⟶ R'}
    (kQ : ∀ K, SSet.KanComplex (Q.obj K)) (kQ' : ∀ K, SSet.KanComplex (Q'.obj K))
    (hφ : ∀ K, IsWeakEquivalence (φ.app K)) (ha : a ≫ φ = φ₀ ≫ a') (hb : b ≫ φ₂ = φ ≫ b') :
    IsNullSquare φ₀ φ₂ (a ≫ b) (a' ≫ b') := by
  simpa only [Category.id_comp] using ((isNullSquare_of_levelwise φ kQ kQ' hφ).postcomp
    ((Category.id_comp φ).trans (Category.comp_id φ).symm) hb).precomp ha

/-- A levelwise weak equivalence after a square can be cancelled. -/
theorem IsNullSquare.of_postcomp : ∀ {n : ℕ} {Q Q' R R' S S' : NUpleSimplicialSpace.{u} n}
    {φ : Q ⟶ Q'} {φ₂ : R ⟶ R'} {φ₃ : S ⟶ S'} {b : Q ⟶ R} {b' : Q' ⟶ R'} {w : R ⟶ S} {w' : R' ⟶ S'},
    IsNullSquare φ φ₃ (b ≫ w) (b' ≫ w') → b ≫ φ₂ = φ ≫ b' → w ≫ φ₃ = φ₂ ≫ w' →
    (∀ K, SSet.KanComplex (R.obj K)) → (∀ K, SSet.KanComplex (R'.obj K)) →
    (∀ K, SSet.KanComplex (S.obj K)) → (∀ K, SSet.KanComplex (S'.obj K)) →
    (∀ K, IsWeakEquivalence (w.app K)) → (∀ K, IsWeakEquivalence (w'.app K)) →
    IsNullSquare φ φ₂ b b'
  | 0, _, _, _, _, _, _, φ, φ₂, φ₃, b, b', w, w', h, _, hw, kR, kR', kS, kS', we, we' => by
    have := kR (op (zeroIndex 0))
    have := kR' (op (zeroIndex 0))
    have := kS (op (zeroIndex 0))
    have := kS' (op (zeroIndex 0))
    refine ⟨fun T f g hfg => (bijective_postcomp_of_isWeakEquivalence (we _) T).1 ?_,
      fun T y => ?_⟩
    · simpa only [HomotopyClass.postcomp_mk, NatTrans.comp_app, Category.assoc] using h.1 T f g hfg
    · obtain ⟨s, hs⟩ := h.2 T y
      obtain ⟨c, hc⟩ := (bijective_postcomp_of_isWeakEquivalence (we _) T).2 (HomotopyClass.mk s)
      obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
      refine ⟨f, (bijective_postcomp_of_isWeakEquivalence (we' _) T).1 ?_⟩
      have e : w.app (op (zeroIndex 0)) ≫ φ₃.app _ = φ₂.app _ ≫ w'.app _ := by
        rw [← NatTrans.comp_app, hw, NatTrans.comp_app]
      simp only [HomotopyClass.postcomp_mk, Category.assoc, ← e]
      refine Eq.trans ?_ (hs.trans (by simp only [NatTrans.comp_app]))
      simpa only [Category.assoc] using
        HomotopyClass.mk_comp_congr_left (hc.trans rfl) (φ₃.app _)
  | n + 1, Q, Q', R, R', S, S', φ, φ₂, φ₃, b, b', w, w', h, hb, hw, kR, kR', kS, kS', we, we' => by
    refine ⟨fun p q hpq => (we (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_, fun y => ?_, ?_⟩
    · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact h.1 p q hpq
    · obtain ⟨s, hs⟩ := h.2.1 y
      obtain ⟨x, hx⟩ := exists_π₀_mk_objMap_eq w we s
      refine ⟨x, (we' (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_⟩
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact ((congrArg SSet.π₀.mk (congrArg (fun f => objMap f x) hw)).symm.trans
        (π₀_mk_objMap_congr φ₃ hx)).trans hs
    · intro p q p' q' s t s' t' hp hq hs ht hs₂ ht₂ hs' ht'
      have ew : ∀ {z : R.Obj} {z' : R'.Obj}, objMap φ₂ z = z' →
          objMap φ₃ (objMap w z) = objMap w' z' := fun {z _} hz =>
        (congrArg (fun f => objMap f z) hw).trans (congrArg (objMap w') hz)
      have e₁ : objMap (b ≫ w) p = objMap w s := congrArg (objMap w) hs
      have e₂ : objMap (b ≫ w) q = objMap w t := congrArg (objMap w) ht
      have e₃ : objMap (b' ≫ w') p' = objMap w' s' := congrArg (objMap w') hs'
      have e₄ : objMap (b' ≫ w') q' = objMap w' t' := congrArg (objMap w') ht'
      have hh := h.2.2 p q p' q' _ _ _ _ hp hq e₁ e₂ (ew hs₂) (ew ht₂) e₃ e₄
      rw [homSpaceMapOfEq_comp b w hs ht rfl rfl e₁ e₂,
        homSpaceMapOfEq_comp b' w' hs' ht' rfl rfl e₃ e₄] at hh
      exact hh.of_postcomp (homSpaceMapOfEq_square hb hs ht hp hq hs₂ ht₂ hs' ht')
        (homSpaceMapOfEq_square hw rfl rfl hs₂ ht₂ (ew hs₂) (ew ht₂) rfl rfl)
        (kanComplex_homSpace_obj kR _ _) (kanComplex_homSpace_obj kR' _ _)
        (kanComplex_homSpace_obj kS _ _) (kanComplex_homSpace_obj kS' _ _)
        (isWeakEquivalence_homSpaceMapOfEq_app w rfl rfl kR kS we)
        (isWeakEquivalence_homSpaceMapOfEq_app w' rfl rfl kR' kS' we')

end HigherFusion.Condensation
