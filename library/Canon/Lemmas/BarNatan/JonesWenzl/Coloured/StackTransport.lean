/-
Moving functors through products of complexes of tangles, summand by summand.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackMapped

/-!
# Functors around products of complexes

If two ways of applying additive functors to two tangles, stacking them and applying one more
functor agree, naturally in both tangles, then they agree on complexes bounded above.  The two
ways may stack the tangles in either order; the isomorphism then carries the sign `(-1) ^ (p q)`
on the summands of degrees `p` and `q`.

## Main results

* `BarNatan.nonempty_mapped_stack_congr`: the two tangles in the same order.
* `BarNatan.nonempty_mapped_stack_swap`: the two tangles in opposite orders.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k₁ k₂ a b c a' b' c' k : ℕ}
  {Φ : ShiftedDotted R (a + c) ⥤ ShiftedDotted R k}
  {Φ' : ShiftedDotted R (a' + c') ⥤ ShiftedDotted R k}
  {P : ShiftedDotted R k₁ ⥤ ShiftedDotted R (b + c)}
  {Q : ShiftedDotted R k₂ ⥤ ShiftedDotted R (a + b)} [Φ.Additive] [Φ'.Additive] [P.Additive]
  [Q.Additive] {X : HomologicalComplex (Mat_ (ShiftedDotted R k₁)) sh}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R k₂)) sh}

/-- Squares of two morphisms give the square of their combination. -/
theorem map_add_zsmul_square {C D E : Type*} [Category C] [Category D] [Category E]
    [Preadditive C] [Preadditive D] [Preadditive E] (F : C ⥤ E) (G : D ⥤ E) [F.Additive]
    [G.Additive] {A A' : C} {B B' : D} {f g : A ⟶ A'} {f' g' : B ⟶ B'} {u : F.obj A ⟶ G.obj B}
    {u' : F.obj A' ⟶ G.obj B'} (hf : F.map f ≫ u' = u ≫ G.map f')
    (hg : F.map g ≫ u' = u ≫ G.map g') (n : ℤ) :
    F.map (f + n • g) ≫ u' = u ≫ G.map (f' + n • g') := by
  rw [F.map_add, F.map_zsmul, G.map_add, G.map_zsmul, Preadditive.add_comp,
    Preadditive.zsmul_comp, Preadditive.comp_add, Preadditive.comp_zsmul, hf, hg]

/-- The entry of a product of mapped complexes, in the summands of the complexes themselves. -/
theorem stackEntry_mapped
    (x x' : ComplexSummand ((P.mapMat_.mapHomologicalComplex sh).obj X))
    (y y' : ComplexSummand ((Q.mapMat_.mapHomologicalComplex sh).obj Y)) :
    stackEntry x x' y y' =
      stackMap (P.map (X.d x.1 x'.1 x.2 x'.2)) (Q.map (sigmaId Y ⟨y.1.1, y.2⟩ ⟨y'.1.1, y'.2⟩)) +
        ((x.1 : ℤ).negOnePow : ℤ) •
          stackMap (P.map (sigmaId X ⟨x.1.1, x.2⟩ ⟨x'.1.1, x'.2⟩))
            (Q.map (Y.d y.1 y'.1 y.2 y'.2)) := by
  rw [← summandId_mapMat P X x x', ← summandId_mapMat Q Y y y']
  rfl

section Congr

variable {P' : ShiftedDotted R k₁ ⥤ ShiftedDotted R (b' + c')}
  {Q' : ShiftedDotted R k₂ ⥤ ShiftedDotted R (a' + b')} [P'.Additive] [Q'.Additive]

/-- **Functors around a product, the factors in the same order.** -/
theorem nonempty_mapped_stack_congr
    (φ : ∀ x y, Φ.obj (stackObj (P.obj x) (Q.obj y)) ≅ Φ'.obj (stackObj (P'.obj x) (Q'.obj y)))
    (hφ : ∀ {x x' : ShiftedDotted R k₁} {y y' : ShiftedDotted R k₂} (f : x ⟶ x') (g : y ⟶ y'),
      Φ.map (stackMap (P.map f) (Q.map g)) ≫ (φ x' y').hom =
        (φ x y).hom ≫ Φ'.map (stackMap (P'.map f) (Q'.map g)))
    (hc : StepsByOne sh)
    (hX : boundedAbove ((P.mapMat_.mapHomologicalComplex sh).obj X))
    (hY : boundedAbove ((Q.mapMat_.mapHomologicalComplex sh).obj Y))
    (hX' : boundedAbove ((P'.mapMat_.mapHomologicalComplex sh).obj X))
    (hY' : boundedAbove ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)) :
    Nonempty ((Φ.mapMat_.mapHomologicalComplex sh).obj (stackComplex hc
        ((P.mapMat_.mapHomologicalComplex sh).obj X)
        ((Q.mapMat_.mapHomologicalComplex sh).obj Y) hX hY) ≅
      (Φ'.mapMat_.mapHomologicalComplex sh).obj (stackComplex hc
        ((P'.mapMat_.mapHomologicalComplex sh).obj X)
        ((Q'.mapMat_.mapHomologicalComplex sh).obj Y) hX' hY')) := by
  classical
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : (Σ p, (X.X p).ι) × (Σ q, (Y.X q).ι) // t.1.1 + t.2.1 = r})
    (O := fun r t => Φ'.obj (stackObj (P'.obj ((X.X t.1.1.1).X t.1.1.2))
      (Q'.obj ((Y.X t.1.2.1).X t.1.2.2))))
    (fun r z => ⟨(⟨(upperSummand (Subtype.val z)).1.1, (upperSummand (Subtype.val z)).2⟩,
      ⟨(lowerSummand (Subtype.val z)).1.1, (lowerSummand (Subtype.val z)).2⟩),
      upperSummand_add_lowerSummand z⟩)
    (fun r z => ⟨(⟨(upperSummand (Subtype.val z)).1.1, (upperSummand (Subtype.val z)).2⟩,
      ⟨(lowerSummand (Subtype.val z)).1.1, (lowerSummand (Subtype.val z)).2⟩),
      upperSummand_add_lowerSummand z⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r z => Φ.mapIso (stackSummandIso z.1) ≪≫ φ _ _)
    (fun r z => Φ'.mapIso (stackSummandIso z.1))
    (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => Φ'.map
      (stackMap (P'.map (X.d t.1.1.1 t'.1.1.1 t.1.1.2 t'.1.1.2))
          (Q'.map (sigmaId Y t.1.2 t'.1.2)) +
        (t.1.1.1.negOnePow : ℤ) • stackMap (P'.map (sigmaId X t.1.1 t'.1.1))
          (Q'.map (Y.d t.1.2.1 t'.1.2.1 t.1.2.2 t'.1.2.2))))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    refine IsZero.of_iso ?_ (φ _ _).symm
    by_cases hp : IsZero (((P.mapMat_.mapHomologicalComplex sh).obj X).X p)
    · exact Φ.map_isZero ((stackBot c _).map_isZero (Mat_.isZero_summand hp x))
    by_cases hq : IsZero (((Q.mapMat_.mapHomologicalComplex sh).obj Y).X q)
    · exact Φ.map_isZero ((stackTop a _).map_isZero (Mat_.isZero_summand hq y))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    by_cases hp : IsZero (((P'.mapMat_.mapHomologicalComplex sh).obj X).X p)
    · exact Φ'.map_isZero ((stackBot c' _).map_isZero (Mat_.isZero_summand hp x))
    by_cases hq : IsZero (((Q'.mapMat_.mapHomologicalComplex sh).obj Y).X q)
    · exact Φ'.map_isZero ((stackTop a' _).map_isZero (Mat_.isZero_summand hq y))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · let z' : AboveIndex (stackFamily ((P.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q.mapMat_.mapHomologicalComplex sh).obj Y)) r := z
    let w' : AboveIndex (stackFamily ((P.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q.mapMat_.mapHomologicalComplex sh).obj Y)) s := w
    refine comp_trans_hom_eq (map_comp_hom_eq Φ
      (stackComplex_d_apply (hc := hc) (hX := hX) (hY := hY) z' w')) ?_
    exact (congrArg (fun e => Φ.map e ≫ _) (stackEntry_mapped _ _ _ _)).trans
      (map_add_zsmul_square Φ Φ' (hφ _ _) (hφ _ _) _)
  · let z' : AboveIndex (stackFamily ((P'.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)) r := z
    let w' : AboveIndex (stackFamily ((P'.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)) s := w
    refine (map_comp_hom_eq Φ' (stackComplex_d_apply (hc := hc) (hX := hX') (hY := hY') z' w')).trans
      (congrArg ((Φ'.mapIso (stackSummandIso z'.1)).hom ≫ ·) (congrArg Φ'.map ?_))
    exact stackEntry_mapped _ _ _ _

end Congr

section Swap

/-- A signed isomorphism applied after an isomorphism. -/
theorem signedIso_hom {C : Type*} [Category C] [Preadditive C] {A B : C} (n : ℤ) (f : A ≅ B) :
    (signedIso n f).hom = (n.negOnePow : ℤ) • f.hom := rfl

/-- A square, followed by signed isomorphisms that carry its bottom to a given morphism. -/
theorem signed_square {C : Type*} [Category C] [Preadditive C] {A A' B B' D D' : C} {d : A ⟶ A'}
    {e : A ≅ B} {e' : A' ≅ B'} {E : B ⟶ B'} {f : D ≅ B} {f' : D' ≅ B'} {F : D ⟶ D'} {m n : ℤ}
    (hd : d ≫ e'.hom = e.hom ≫ E)
    (key : (n.negOnePow : ℤ) • (E ≫ f'.inv) = (m.negOnePow : ℤ) • (f.inv ≫ F)) :
    d ≫ (signedIso n (e' ≪≫ f'.symm)).hom = (signedIso m (e ≪≫ f.symm)).hom ≫ F := by
  rw [signedIso_hom, signedIso_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, reassoc_of% hd, Category.assoc,
    ← Preadditive.comp_zsmul, key, Preadditive.comp_zsmul]

variable {P' : ShiftedDotted R k₁ ⥤ ShiftedDotted R (a' + b')}
  {Q' : ShiftedDotted R k₂ ⥤ ShiftedDotted R (b' + c')} [P'.Additive] [Q'.Additive]

omit [P'.Additive] [Q'.Additive] in
/-- The signed entries of the two orders correspond. -/
theorem swap_entry {δ : ℤ} (hodd : Odd δ) (p p' q q' : ℤ) (x : (X.X p).ι) (x' : (X.X p').ι)
    (y : (Y.X q).ι) (y' : (Y.X q').ι) (hstep : p' + q' = p + q + δ)
    (φ : ∀ x y, Φ.obj (stackObj (P.obj x) (Q.obj y)) ≅ Φ'.obj (stackObj (Q'.obj y) (P'.obj x)))
    (hφ : ∀ {x x' : ShiftedDotted R k₁} {y y' : ShiftedDotted R k₂} (f : x ⟶ x') (g : y ⟶ y'),
      Φ.map (stackMap (P.map f) (Q.map g)) ≫ (φ x' y').hom =
        (φ x y).hom ≫ Φ'.map (stackMap (Q'.map g) (P'.map f))) :
    ((p' * q').negOnePow : ℤ) •
        (Φ'.map (stackMap (Q'.map (Y.d q q' y y')) (P'.map (sigmaId X ⟨p, x⟩ ⟨p', x'⟩)) +
          (q.negOnePow : ℤ) • stackMap (Q'.map (sigmaId Y ⟨q, y⟩ ⟨q', y'⟩))
            (P'.map (X.d p p' x x'))) ≫ (φ _ _).inv) =
      ((p * q).negOnePow : ℤ) • ((φ _ _).inv ≫
        Φ.map (stackMap (P.map (X.d p p' x x')) (Q.map (sigmaId Y ⟨q, y⟩ ⟨q', y'⟩)) +
          (p.negOnePow : ℤ) • stackMap (P.map (sigmaId X ⟨p, x⟩ ⟨p', x'⟩))
            (Q.map (Y.d q q' y y')))) := by
  obtain ⟨u, hu⟩ := hodd
  have hinv {x x' : ShiftedDotted R k₁} {y y' : ShiftedDotted R k₂} (f : x ⟶ x') (g : y ⟶ y') :
      Φ'.map (stackMap (Q'.map g) (P'.map f)) ≫ (φ x' y').inv =
        (φ x y).inv ≫ Φ.map (stackMap (P.map f) (Q.map g)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hφ, Iso.inv_hom_id_assoc]
  rw [Φ'.map_add, Φ'.map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp, hinv, hinv,
    Φ.map_add, Φ.map_zsmul, Preadditive.comp_add, Preadditive.comp_zsmul, smul_add, smul_add,
    smul_smul, smul_smul]
  refine Eq.trans (add_comm _ _) ?_
  have hsign {A B : ShiftedDotted R k} (m n : ℤ) (f : A ⟶ B) (h : f ≠ 0 → Even (m - n)) :
      (m.negOnePow : ℤ) • f = (n.negOnePow : ℤ) • f := by
    by_cases hf : f = 0
    · rw [hf, smul_zero, smul_zero]
    · rw [(Int.negOnePow_eq_iff m n).2 (h hf)]
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine congrArg₂ (· + ·) (hsign _ _ _ fun hne => ?_) (hsign _ _ _ fun hne => ?_)
  · obtain ⟨rfl, -⟩ : q = q' ∧ True := ⟨by
      by_contra hq
      refine hne ?_
      rw [sigmaId.eq_def Y, dif_neg fun e => hq (Sigma.mk.inj e).1, Q.map_zero,
        stackMap_zero_right, Φ.map_zero, comp_zero], trivial⟩
    obtain rfl : p' = p + δ := by omega
    exact ⟨q * (u + 1), by rw [hu]; ring⟩
  · obtain ⟨rfl, -⟩ : p = p' ∧ True := ⟨by
      by_contra hp
      refine hne ?_
      rw [sigmaId.eq_def X, dif_neg fun e => hp (Sigma.mk.inj e).1, P.map_zero,
        stackMap_zero_left, Φ.map_zero, comp_zero], trivial⟩
    obtain rfl : q' = q + δ := by omega
    exact ⟨p * u, by rw [hu]; ring⟩

/-- **Functors around a product, the factors in opposite orders.** -/
theorem nonempty_mapped_stack_swap
    (φ : ∀ x y, Φ.obj (stackObj (P.obj x) (Q.obj y)) ≅ Φ'.obj (stackObj (Q'.obj y) (P'.obj x)))
    (hφ : ∀ {x x' : ShiftedDotted R k₁} {y y' : ShiftedDotted R k₂} (f : x ⟶ x') (g : y ⟶ y'),
      Φ.map (stackMap (P.map f) (Q.map g)) ≫ (φ x' y').hom =
        (φ x y).hom ≫ Φ'.map (stackMap (Q'.map g) (P'.map f)))
    (hc : StepsByOne sh)
    (hX : boundedAbove ((P.mapMat_.mapHomologicalComplex sh).obj X))
    (hY : boundedAbove ((Q.mapMat_.mapHomologicalComplex sh).obj Y))
    (hY' : boundedAbove ((Q'.mapMat_.mapHomologicalComplex sh).obj Y))
    (hX' : boundedAbove ((P'.mapMat_.mapHomologicalComplex sh).obj X)) :
    Nonempty ((Φ.mapMat_.mapHomologicalComplex sh).obj (stackComplex hc
        ((P.mapMat_.mapHomologicalComplex sh).obj X)
        ((Q.mapMat_.mapHomologicalComplex sh).obj Y) hX hY) ≅
      (Φ'.mapMat_.mapHomologicalComplex sh).obj (stackComplex hc
        ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)
        ((P'.mapMat_.mapHomologicalComplex sh).obj X) hY' hX')) := by
  classical
  obtain ⟨δ, hodd, hrel⟩ := hc.exists_step
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : (Σ p, (X.X p).ι) × (Σ q, (Y.X q).ι) // t.1.1 + t.2.1 = r})
    (O := fun r t => Φ.obj (stackObj (P.obj ((X.X t.1.1.1).X t.1.1.2))
      (Q.obj ((Y.X t.1.2.1).X t.1.2.2))))
    (fun r z => ⟨(⟨(upperSummand (Subtype.val z)).1.1, (upperSummand (Subtype.val z)).2⟩,
      ⟨(lowerSummand (Subtype.val z)).1.1, (lowerSummand (Subtype.val z)).2⟩),
      upperSummand_add_lowerSummand z⟩)
    (fun r z => ⟨(⟨(lowerSummand (Subtype.val z)).1.1, (lowerSummand (Subtype.val z)).2⟩,
      ⟨(upperSummand (Subtype.val z)).1.1, (upperSummand (Subtype.val z)).2⟩),
      (add_comm _ _).trans (upperSummand_add_lowerSummand z)⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r z => Φ.mapIso (stackSummandIso z.1))
    (fun r z => signedIso ((lowerSummand (Subtype.val z)).1.1 * (upperSummand (Subtype.val z)).1.1)
      (Φ'.mapIso (stackSummandIso z.1) ≪≫ (φ _ _).symm))
    (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => Φ.map
      (stackMap (P.map (X.d t.1.1.1 t'.1.1.1 t.1.1.2 t'.1.1.2))
          (Q.map (sigmaId Y t.1.2 t'.1.2)) +
        (t.1.1.1.negOnePow : ℤ) • stackMap (P.map (sigmaId X t.1.1 t'.1.1))
          (Q.map (Y.d t.1.2.1 t'.1.2.1 t.1.2.2 t'.1.2.2))))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₂) q₂) (Sigma.ext (Subtype.ext p₁) q₁))
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    by_cases hp : IsZero (((P.mapMat_.mapHomologicalComplex sh).obj X).X p)
    · exact Φ.map_isZero ((stackBot c _).map_isZero (Mat_.isZero_summand hp x))
    by_cases hq : IsZero (((Q.mapMat_.mapHomologicalComplex sh).obj Y).X q)
    · exact Φ.map_isZero ((stackTop a _).map_isZero (Mat_.isZero_summand hq y))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    refine IsZero.of_iso ?_ (φ _ _)
    by_cases hp : IsZero (((P'.mapMat_.mapHomologicalComplex sh).obj X).X p)
    · exact Φ'.map_isZero ((stackTop a' _).map_isZero (Mat_.isZero_summand hp x))
    by_cases hq : IsZero (((Q'.mapMat_.mapHomologicalComplex sh).obj Y).X q)
    · exact Φ'.map_isZero ((stackBot c' _).map_isZero (Mat_.isZero_summand hq y))
    exact absurd rfl (ht ⟨pairSummand ⟨⟨q, hq⟩, y⟩ ⟨⟨p, hp⟩, x⟩,
      (Fin.sum_univ_two _).trans (add_comm q p)⟩)
  · let z' : AboveIndex (stackFamily ((P.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q.mapMat_.mapHomologicalComplex sh).obj Y)) r := z
    let w' : AboveIndex (stackFamily ((P.mapMat_.mapHomologicalComplex sh).obj X)
      ((Q.mapMat_.mapHomologicalComplex sh).obj Y)) s := w
    refine (map_comp_hom_eq Φ (stackComplex_d_apply (hc := hc) (hX := hX) (hY := hY) z' w')).trans
      (congrArg ((Φ.mapIso (stackSummandIso z'.1)).hom ≫ ·) (congrArg Φ.map ?_))
    exact stackEntry_mapped _ _ _ _
  · let z' : AboveIndex (stackFamily ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)
      ((P'.mapMat_.mapHomologicalComplex sh).obj X)) r := z
    let w' : AboveIndex (stackFamily ((Q'.mapMat_.mapHomologicalComplex sh).obj Y)
      ((P'.mapMat_.mapHomologicalComplex sh).obj X)) s := w
    refine signed_square ((map_comp_hom_eq Φ'
      (stackComplex_d_apply (hc := hc) (hX := hY') (hY := hX') z' w')).trans
      (congrArg ((Φ'.mapIso (stackSummandIso z'.1)).hom ≫ ·)
        (congrArg Φ'.map (stackEntry_mapped _ _ _ _))))
      (swap_entry (Φ := Φ) (Φ' := Φ') (P := P) (Q := Q) (P' := P') (Q' := Q') (X := X) (Y := Y)
        hodd (lowerSummand z'.1).1.1 (lowerSummand w'.1).1.1 (upperSummand z'.1).1.1
        (upperSummand w'.1).1.1 (lowerSummand z'.1).2 (lowerSummand w'.1).2
        (upperSummand z'.1).2 (upperSummand w'.1).2
        ((add_comm _ _).trans ((upperSummand_add_lowerSummand w').trans ((hrel r s hrs).trans
          (congrArg (· + δ) ((upperSummand_add_lowerSummand z').symm.trans (add_comm _ _))))))
        φ hφ)

end Swap

end BarNatan

end
