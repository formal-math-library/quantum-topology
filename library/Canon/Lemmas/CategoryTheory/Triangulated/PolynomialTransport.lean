import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLine

/-!
# Polynomiality and localisation through fully faithful functors

Polynomiality and localisation depend only on the object up to an isomorphism matching the
endomorphisms.  In a square of functors which commutes up to isomorphism and has fully faithful sides, a functor
is polynomial, or localises, at an endomorphism as soon as the opposite side is so at the
corresponding endomorphism.

## Main results

* `CategoryTheory.Functor.PolynomialAt.of_iso`, `CategoryTheory.Functor.LocalizesAt.of_iso`;
* `CategoryTheory.Functor.PolynomialAt.of_square`;
* `CategoryTheory.Functor.LocalizesAt.of_square`.
-/

namespace CategoryTheory.Functor

open Limits

section

variable {E E' : Type*} [Category* E] [Category* E'] [Preadditive E] [Preadditive E'] {G : E ⥤ E'}
  {U U' : E} (ε : U' ≅ U)

/-- Polynomiality passes along an isomorphism matching the endomorphisms. -/
theorem PolynomialAt.of_iso [G.Additive] {t : End (G.obj U)} {t' : End (G.obj U')}
    (ht : G.map ε.hom ≫ t = t' ≫ G.map ε.hom) (h : G.PolynomialAt t) : G.PolynomialAt t' := by
  refine ⟨fun W => ?_⟩
  let m := Finsupp.mapRange.addEquiv (ι := ℕ) (AddMonoidHom.toAddEquiv
    (Preadditive.leftComp W ε.inv) (Preadditive.leftComp W ε.hom)
    (AddMonoidHom.ext fun f => ε.hom_inv_id_assoc f)
    (AddMonoidHom.ext fun f => ε.inv_hom_id_assoc f))
  have hpow : ∀ i : ℕ, G.map ε.hom ≫ (t ^ i : End (G.obj U)) =
      (t' ^ i : End (G.obj U')) ≫ G.map ε.hom := fun i => by
    induction i with
    | zero => simp [End.one_def]
    | succ i hi =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, ht, Category.assoc, hi,
        Category.assoc]
  have hfac : (G.map ε.inv ≫ ·) ∘ ⇑(G.polynomialHom t' W) = ⇑(G.polynomialHom t W) ∘ ⇑m :=
    funext fun p => by
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [Function.comp_apply] at ha hb ⊢
        rw [_root_.map_add, _root_.map_add, _root_.map_add, Preadditive.comp_add, ha, hb]
      | single i f =>
        refine Eq.trans ?_ (congrArg (G.polynomialHom t W) (Finsupp.mapRange_single
          (f := Preadditive.leftComp W ε.inv) (hf := _root_.map_zero _))).symm
        rw [G.polynomialHom_single]
        simp only [Function.comp_apply, G.polynomialHom_single]
        change G.map ε.inv ≫ _ = _ ≫ G.map (ε.inv ≫ f)
        rw [← cancel_epi (G.map ε.hom), ← G.map_comp_assoc, ε.hom_inv_id, G.map_id,
          Category.id_comp, ← Category.assoc, hpow, Category.assoc, ← G.map_comp,
          ε.hom_inv_id_assoc]
  exact ((((G.mapIso ε).homFromEquiv (Z := G.obj W)).bijective).of_comp_iff' _).1
    (hfac ▸ (h.bijective W).comp m.bijective)

/-- Localisation passes along an isomorphism matching the endomorphisms. -/
theorem LocalizesAt.of_iso {a : End U} {a' : End U'} (ha : ε.hom ≫ a = a' ≫ ε.hom)
    (h : G.LocalizesAt a) : G.LocalizesAt a' := by
  have hpow : ∀ i : ℕ, ε.hom ≫ (a ^ i : End U) = (a' ^ i : End U') ≫ ε.hom := fun i => by
    induction i with
    | zero => simp [End.one_def]
    | succ i hi =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, ha, Category.assoc, hi,
        Category.assoc]
  refine ⟨?_, fun {Y} g => ?_, fun {Y} f hf => ?_⟩
  · have := h.isIso
    rw [show (a' : U' ⟶ U') = ε.hom ≫ a ≫ ε.inv by rw [← Category.assoc, ha]; simp,
      G.map_comp, G.map_comp]
    infer_instance
  · obtain ⟨N, f, hf⟩ := h.exists_map_eq (G.map ε.inv ≫ g)
    refine ⟨N, ε.hom ≫ f, ?_⟩
    rw [G.map_comp, ← hf, ← G.map_comp_assoc, hpow, G.map_comp_assoc, ← G.map_comp_assoc ε.hom,
      ε.hom_inv_id, G.map_id, Category.id_comp]
  · obtain ⟨N, hN⟩ := h.exists_pow_comp_eq_zero (ε.inv ≫ f)
      (by rw [G.map_comp, hf, comp_zero])
    refine ⟨N, ?_⟩
    have h' := congrArg (ε.hom ≫ ·) hN
    simp only [comp_zero] at h'
    rw [← Category.assoc, hpow, Category.assoc, ε.hom_inv_id_assoc] at h'
    exact h'

end

variable {C C' E E' : Type*} [Category* C] [Category* C'] [Category* E] [Category* E']
  [Preadditive C] [Preadditive C'] [Preadditive E] [Preadditive E']
  {P : C ⥤ C'} {G : E ⥤ E'} {V : C ⥤ E} {V' : C' ⥤ E'} (e : P ⋙ V' ≅ V ⋙ G)

/-- **Polynomiality** is reflected along fully faithful functors. -/
theorem PolynomialAt.of_square [P.Additive] [G.Additive] [V.Additive] [V'.Additive] [V.Full]
    [V.Faithful] [V'.Full] [V'.Faithful] {U : C} {t : End (P.obj U)}
    {t' : End (G.obj (V.obj U))} (ht : V'.map t ≫ e.hom.app U = e.hom.app U ≫ t')
    (h : G.PolynomialAt t') : P.PolynomialAt t := by
  refine ⟨fun W => ?_⟩
  let m := Finsupp.mapRange.addEquiv (ι := ℕ) (AddEquiv.ofBijective (V.mapAddHom (X := U) (Y := W))
    ((FullyFaithful.ofFullyFaithful V).map_bijective U W))
  let q : (P.obj U ⟶ P.obj W) → (G.obj (V.obj U) ⟶ G.obj (V.obj W)) :=
    fun f => (e.app U).inv ≫ V'.map f ≫ (e.app W).hom
  have hq : Function.Bijective q :=
    (((e.app U).homCongr (e.app W)).bijective).comp
      ((FullyFaithful.ofFullyFaithful V').map_bijective _ _)
  have hpow : ∀ i : ℕ, V'.map (t ^ i : End (P.obj U)) ≫ e.hom.app U =
      e.hom.app U ≫ (t' ^ i : End (G.obj (V.obj U))) := fun i => by
    induction i with
    | zero => simp [End.one_def]
    | succ i hi =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, V'.map_comp, Category.assoc, hi,
        ← Category.assoc, ht, Category.assoc]
  have hfac : q ∘ ⇑(P.polynomialHom t W) = ⇑(G.polynomialHom t' (V.obj W)) ∘ ⇑m :=
    funext fun p => by
      induction p using Finsupp.induction_linear with
      | zero => simp [q]
      | add a b ha hb =>
        simp only [Function.comp_apply, q] at ha hb ⊢
        rw [_root_.map_add, _root_.map_add, _root_.map_add, ← ha, ← hb]
        simp [V'.map_add, Preadditive.add_comp, Preadditive.comp_add]
      | single i f =>
        refine Eq.trans ?_ (congrArg (G.polynomialHom t' (V.obj W)) (Finsupp.mapRange_single
          (hf := (AddEquiv.ofBijective (V.mapAddHom (X := U) (Y := W))
            ((FullyFaithful.ofFullyFaithful V).map_bijective U W)).map_zero))).symm
        rw [G.polynomialHom_single]
        simp only [Function.comp_apply, q, P.polynomialHom_single, V'.map_comp, Category.assoc]
        rw [show V'.map (P.map f) ≫ (e.app W).hom = e.hom.app U ≫ G.map (V.map f) from
          e.hom.naturality f, ← Category.assoc (V'.map _), hpow, Category.assoc]
        simp
        rfl
  exact (hq.of_comp_iff' _).1 (hfac ▸ (h.bijective _).comp m.bijective)

include e in
/-- **Localisation** is reflected along fully faithful functors. -/
theorem LocalizesAt.of_square [V.Additive] [V'.Additive] [V.Full] [V.Faithful] [V'.Full]
    [V'.Faithful] {X : C} {a : End X}
    (h : G.LocalizesAt (V.mapEnd X a)) : P.LocalizesAt a := by
  have hn : ∀ {Y : C} (f : X ⟶ Y),
      V'.map (P.map f) ≫ e.hom.app Y = e.hom.app X ≫ G.map (V.map f) := fun f => e.hom.naturality f
  have hp : ∀ N : ℕ, V.map (a ^ N : End X) = (V.mapEnd X a ^ N : End (V.obj X)) := fun N =>
    map_pow (V.mapEnd X) a N
  refine ⟨?_, fun {Y} g => ?_, fun {Y} f hf => ?_⟩
  · have : IsIso (G.map (V.map a)) := h.isIso
    have : IsIso (V'.map (P.map a)) := by
      rw [show V'.map (P.map a) = e.hom.app X ≫ G.map (V.map a) ≫ e.inv.app X by
        rw [← reassoc_of% (hn a)]; simp]
      infer_instance
    exact isIso_of_fully_faithful V' _
  · obtain ⟨N, f, hf⟩ := h.exists_map_eq (e.inv.app X ≫ V'.map g ≫ e.hom.app Y)
    obtain ⟨f, rfl⟩ := V.map_surjective f
    refine ⟨N, f, V'.map_injective ((cancel_mono (e.hom.app Y)).1 ?_)⟩
    rw [hn, ← hf, ← hp, V'.map_comp, Category.assoc]
    rw [← Category.assoc (e.hom.app X), ← hn, Category.assoc]
    simp
  · obtain ⟨N, hN⟩ := h.exists_pow_comp_eq_zero (V.map f) ((cancel_epi (e.hom.app X)).1 (by
      rw [← hn, hf, V'.map_zero, zero_comp, comp_zero]))
    exact ⟨N, V.map_injective (by rw [V.map_comp, hp, hN, V.map_zero])⟩

end CategoryTheory.Functor
