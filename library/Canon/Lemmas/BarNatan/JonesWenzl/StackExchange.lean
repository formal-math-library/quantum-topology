/-
Exchanging the factors of a product of two tangle complexes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackEntries
import Canon.Lemmas.BarNatan.JonesWenzl.StackSingle
import Canon.Lemmas.BarNatan.JonesWenzl.SummandCorrespondence

/-!
# Exchanging the factors of a product

If every stack of a summand of `X` on a summand of `Y` is isomorphic to the stack of the
corresponding summands of `Y'` on `X'`, compatibly with both differentials, then the products
`X ⊗ Y` and `Y' ⊗ X'` are isomorphic, the isomorphism carrying the sign `(-1) ^ (p q)` on the
summands of degrees `p` and `q`.

## Main results

* `BarNatan.nonempty_stackComplex_exchange`: this isomorphism.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

section Sign

variable {C : Type*} [Category C] [Preadditive C] {A B : C}

/-- An isomorphism with the sign `(-1) ^ k`. -/
def signedIso (k : ℤ) (f : A ≅ B) : A ≅ B where
  hom := (k.negOnePow : ℤ) • f.hom
  inv := (k.negOnePow : ℤ) • f.inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, f.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul, f.inv_hom_id]

end Sign

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b b' c : ℕ}
  {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
  {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh}
  {Y' : HomologicalComplex (Mat_ (ShiftedDotted R (b' + c))) sh}
  {X' : HomologicalComplex (Mat_ (ShiftedDotted R (a + b'))) sh}

section SigmaId

variable {k : ℕ} (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh)

open Classical in
/-- The entry of the identity between two summands, in any degrees. -/
def sigmaId (u v : Σ p, (K.X p).ι) : (K.X u.1).X u.2 ⟶ (K.X v.1).X v.2 :=
  if h : u = v then eqToHom (congrArg (fun w : Σ p, (K.X p).ι => (K.X w.1).X w.2) h) else 0

/-- At one summand the entry is the identity. -/
theorem sigmaId_self (u : Σ p, (K.X p).ι) : sigmaId K u u = 𝟙 _ := dif_pos rfl

/-- The entries of the identity between summands of nonzero chain objects. -/
theorem summandId_eq_sigmaId (u v : ComplexSummand K) :
    summandId K u v = sigmaId K ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩ := by
  classical
  by_cases h : u = v
  · subst h
    exact (dif_pos rfl).trans (sigmaId_self K ⟨u.1.1, u.2⟩).symm
  · rw [sigmaId, dif_neg fun e => h ?_]
    · exact dif_neg h
    obtain ⟨⟨p, hp⟩, x⟩ := u
    obtain ⟨⟨q, hq⟩, y⟩ := v
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
    obtain rfl := eq_of_heq e'
    rfl

end SigmaId

/-- The signed entries of the two products correspond. -/
theorem exchange_entry {δ : ℤ} (hodd : Odd δ)
    (eX : ∀ p, (X'.X p).ι ≃ (X.X p).ι) (eY : ∀ q, (Y'.X q).ι ≃ (Y.X q).ι)
    (e : ∀ p x q y, stackObj ((X.X p).X (eX p x)) ((Y.X q).X (eY q y)) ≅
      stackObj ((Y'.X q).X y) ((X'.X p).X x))
    (hnX : ∀ p p' x x' q y, stackMap (X.d p p' (eX p x) (eX p' x')) (𝟙 _) ≫ (e p' x' q y).hom =
      (e p x q y).hom ≫ stackMap (𝟙 _) (X'.d p p' x x'))
    (hnY : ∀ p x q q' y y', stackMap (𝟙 _) (Y.d q q' (eY q y) (eY q' y')) ≫ (e p x q' y').hom =
      (e p x q y).hom ≫ stackMap (Y'.d q q' y y') (𝟙 _))
    (p : ℤ) (x : (X'.X p).ι) (q : ℤ) (y : (Y'.X q).ι) (p' : ℤ) (x' : (X'.X p').ι) (q' : ℤ)
    (y' : (Y'.X q').ι) (hstep : q' + p' = q + p + δ) :
    ((p' * q').negOnePow : ℤ) • ((stackMap (Y'.d q q' y y') (sigmaId X' ⟨p, x⟩ ⟨p', x'⟩) +
        (q.negOnePow : ℤ) • stackMap (sigmaId Y' ⟨q, y⟩ ⟨q', y'⟩) (X'.d p p' x x')) ≫
          (e p' x' q' y').inv) =
      ((p * q).negOnePow : ℤ) • ((e p x q y).inv ≫
        (stackMap (X.d p p' (eX p x) (eX p' x')) (sigmaId Y ⟨q, eY q y⟩ ⟨q', eY q' y'⟩) +
          (p.negOnePow : ℤ) • stackMap (sigmaId X ⟨p, eX p x⟩ ⟨p', eX p' x'⟩)
            (Y.d q q' (eY q y) (eY q' y')))) := by
  obtain ⟨u, hu⟩ := hodd
  by_cases hx : (⟨p, x⟩ : Σ p, (X'.X p).ι) = ⟨p', x'⟩
  · obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
    obtain rfl := eq_of_heq hx
    have hy : (⟨q, y⟩ : Σ q, (Y'.X q).ι) ≠ ⟨q', y'⟩ := fun h => by
      obtain ⟨rfl, -⟩ := Sigma.mk.inj h
      omega
    have hy2 : (⟨q, eY q y⟩ : Σ q, (Y.X q).ι) ≠ ⟨q', eY q' y'⟩ := fun h =>
      hy ((Equiv.sigmaCongrRight eY).injective h)
    have he : stackMap (Y'.d q q' y y') (𝟙 _) ≫ (e p x q' y').inv =
        (e p x q y).inv ≫ stackMap (𝟙 _) (Y.d q q' (eY q y) (eY q' y')) := by
      rw [Iso.comp_inv_eq, Category.assoc, hnY p x q q' y y', Iso.inv_hom_id_assoc]
    rw [sigmaId_self, sigmaId_self, sigmaId.eq_def Y' ⟨q, y⟩ ⟨q', y'⟩, dif_neg hy,
      sigmaId.eq_def Y, dif_neg hy2, stackMap_zero_left, smul_zero, add_zero,
      stackMap_zero_right, zero_add, he, Preadditive.comp_zsmul, smul_smul]
    refine congrArg (· • _) ?_
    rw [← Units.val_mul, ← Int.negOnePow_add]
    refine congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_)
    obtain rfl : q' = q + δ := by omega
    exact ⟨p * u, by rw [hu]; ring⟩
  · have hx2 : (⟨p, eX p x⟩ : Σ p, (X.X p).ι) ≠ ⟨p', eX p' x'⟩ := fun h =>
      hx ((Equiv.sigmaCongrRight eX).injective h)
    rw [sigmaId.eq_def X' ⟨p, x⟩ ⟨p', x'⟩, dif_neg hx, sigmaId.eq_def X, dif_neg hx2,
      stackMap_zero_left, smul_zero, add_zero, stackMap_zero_right, zero_add]
    by_cases hy : (⟨q, y⟩ : Σ q, (Y'.X q).ι) = ⟨q', y'⟩
    · obtain ⟨rfl, hy⟩ := Sigma.mk.inj hy
      obtain rfl := eq_of_heq hy
      have he : stackMap (𝟙 _) (X'.d p p' x x') ≫ (e p' x' q y).inv =
          (e p x q y).inv ≫ stackMap (X.d p p' (eX p x) (eX p' x')) (𝟙 _) := by
        rw [Iso.comp_inv_eq, Category.assoc, hnX p p' x x' q y, Iso.inv_hom_id_assoc]
      rw [sigmaId_self, sigmaId_self, Preadditive.zsmul_comp, he, smul_smul]
      refine congrArg (· • _) ?_
      rw [← Units.val_mul, ← Int.negOnePow_add]
      refine congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_)
      obtain rfl : p' = p + δ := by omega
      exact ⟨q * (u + 1), by rw [hu]; ring⟩
    · have hy2 : (⟨q, eY q y⟩ : Σ q, (Y.X q).ι) ≠ ⟨q', eY q' y'⟩ := fun h =>
        hy ((Equiv.sigmaCongrRight eY).injective h)
      rw [sigmaId.eq_def Y' ⟨q, y⟩ ⟨q', y'⟩, dif_neg hy, sigmaId.eq_def Y, dif_neg hy2,
        stackMap_zero_left, stackMap_zero_right, smul_zero, zero_comp, comp_zero, smul_zero,
        smul_zero]

/-- **Exchange**: summandwise isomorphisms of the stacks in the two orders that commute with both
differentials give an isomorphism of the products. -/
theorem nonempty_stackComplex_exchange (hc : StepsByOne sh) (hX : boundedAbove X)
    (hY : boundedAbove Y) (hY' : boundedAbove Y') (hX' : boundedAbove X')
    (eX : ∀ p, (X'.X p).ι ≃ (X.X p).ι) (eY : ∀ q, (Y'.X q).ι ≃ (Y.X q).ι)
    (e : ∀ p x q y, stackObj ((X.X p).X (eX p x)) ((Y.X q).X (eY q y)) ≅
      stackObj ((Y'.X q).X y) ((X'.X p).X x))
    (hnX : ∀ p p' x x' q y, stackMap (X.d p p' (eX p x) (eX p' x')) (𝟙 _) ≫ (e p' x' q y).hom =
      (e p x q y).hom ≫ stackMap (𝟙 _) (X'.d p p' x x'))
    (hnY : ∀ p x q q' y y', stackMap (𝟙 _) (Y.d q q' (eY q y) (eY q' y')) ≫ (e p x q' y').hom =
      (e p x q y).hom ≫ stackMap (Y'.d q q' y y') (𝟙 _)) :
    Nonempty (stackComplex hc X Y hX hY ≅ stackComplex hc Y' X' hY' hX') := by
  classical
  obtain ⟨δ, hodd, hrel⟩ := hc.exists_step
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : (Σ p, (X.X p).ι) × (Σ q, (Y.X q).ι) // t.1.1 + t.2.1 = r})
    (O := fun r t => stackObj ((X.X t.1.1.1).X t.1.1.2) ((Y.X t.1.2.1).X t.1.2.2))
    (fun r z => ⟨(⟨(upperSummand z.1).1.1, (upperSummand z.1).2⟩,
      ⟨(lowerSummand z.1).1.1, (lowerSummand z.1).2⟩), upperSummand_add_lowerSummand z⟩)
    (fun r z => ⟨(⟨(lowerSummand z.1).1.1, eX _ (lowerSummand z.1).2⟩,
      ⟨(upperSummand z.1).1.1, eY _ (upperSummand z.1).2⟩),
      (add_comm _ _).trans (upperSummand_add_lowerSummand z)⟩)
    (fun r z w h => ?_) (fun r z w h => ?_) (fun r z => stackSummandIso z.1)
    (fun r z => signedIso ((lowerSummand z.1).1.1 * (upperSummand z.1).1.1)
      (stackSummandIso z.1 ≪≫ (e (lowerSummand z.1).1.1 (lowerSummand z.1).2
        (upperSummand z.1).1.1 (upperSummand z.1).2).symm))
    (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => stackMap (X.d t.1.1.1 t'.1.1.1 t.1.1.2 t'.1.1.2)
        (sigmaId Y t.1.2 t'.1.2) +
      (t.1.1.1.negOnePow : ℤ) • stackMap (sigmaId X t.1.1 t'.1.1)
        (Y.d t.1.2.1 t'.1.2.1 t.1.2.2 t'.1.2.2))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj h₁
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj h₂
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₁) q₁) (Sigma.ext (Subtype.ext p₂) q₂))
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    have inj : ∀ {κ : ℤ → Type} {κ' : ℤ → Type} (g : ∀ p, κ p ≃ κ' p) (u v : Σ p, κ p),
        (⟨u.1, g u.1 u.2⟩ : Σ p, κ' p) = ⟨v.1, g v.1 v.2⟩ → u = v := fun g u v h =>
      (Equiv.sigmaCongrRight g).injective h
    obtain ⟨p₁, q₁⟩ := Sigma.mk.inj (inj eX ⟨_, (lowerSummand z.1).2⟩ ⟨_, (lowerSummand w.1).2⟩ h₁)
    obtain ⟨p₂, q₂⟩ := Sigma.mk.inj (inj eY ⟨_, (upperSummand z.1).2⟩ ⟨_, (upperSummand w.1).2⟩ h₂)
    exact Subtype.ext (summands_ext (Sigma.ext (Subtype.ext p₂) q₂) (Sigma.ext (Subtype.ext p₁) q₁))
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    by_cases hp : IsZero (X.X p)
    · exact (stackBot c ((Y.X q).X y)).map_isZero (Mat_.isZero_summand hp x)
    by_cases hq : IsZero (Y.X q)
    · exact (stackTop a ((X.X p).X x)).map_isZero (Mat_.isZero_summand hq y)
    exact absurd rfl (ht ⟨pairSummand ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩, Fin.sum_univ_two _⟩)
  · obtain ⟨⟨⟨p, x⟩, ⟨q, y⟩⟩, rfl⟩ := t
    obtain ⟨x, rfl⟩ := (eX p).surjective x
    obtain ⟨y, rfl⟩ := (eY q).surjective y
    refine IsZero.of_iso ?_ (e p x q y)
    by_cases hp : IsZero (X'.X p)
    · exact (stackTop a ((Y'.X q).X y)).map_isZero (Mat_.isZero_summand hp x)
    by_cases hq : IsZero (Y'.X q)
    · exact (stackBot c ((X'.X p).X x)).map_isZero (Mat_.isZero_summand hq y)
    exact absurd rfl (ht ⟨pairSummand ⟨⟨q, hq⟩, y⟩ ⟨⟨p, hp⟩, x⟩,
      (Fin.sum_univ_two _).trans (add_comm q p)⟩)
  · refine (stackComplex_d_apply z w).trans (congrArg ((stackSummandIso z.1).hom ≫ ·) ?_)
    rw [stackEntry, summandId_eq_sigmaId, summandId_eq_sigmaId]
    rfl
  · -- the signed entry of the exchanged product
    have hd := stackComplex_d_apply (hc := hc) (hX := hY') (hY := hX') z w
    have hr := upperSummand_add_lowerSummand z
    have hs := upperSummand_add_lowerSummand w
    have hstep := hrel r s hrs
    have key := exchange_entry hodd eX eY e hnX hnY (lowerSummand z.1).1.1 (lowerSummand z.1).2
      (upperSummand z.1).1.1 (upperSummand z.1).2 (lowerSummand w.1).1.1 (lowerSummand w.1).2
      (upperSummand w.1).1.1 (upperSummand w.1).2
      (hs.trans (hstep.trans (congrArg (· + δ) hr.symm)))
    rw [stackEntry, summandId_eq_sigmaId, summandId_eq_sigmaId] at hd
    refine ((Preadditive.comp_zsmul _ _ _).trans (congrArg
      (((lowerSummand w.1).1.1 * (upperSummand w.1).1.1).negOnePow.val • ·)
      ((Category.assoc ((stackComplex hc Y' X' hY' hX').d r s z w) (stackSummandIso w.1).hom
        (e _ _ _ _).inv).symm.trans ((congrArg (· ≫ (e _ _ _ _).inv) hd).trans
          (Category.assoc _ _ _))))).trans ?_
    refine ((Preadditive.comp_zsmul _ _ _).symm.trans
      (congrArg ((stackSummandIso z.1).hom ≫ ·) key)).trans ?_
    exact (Preadditive.comp_zsmul _ _ _).trans ((congrArg
      (((lowerSummand z.1).1.1 * (upperSummand z.1).1.1).negOnePow.val • ·)
      (Category.assoc _ _ _).symm).trans (Preadditive.zsmul_comp _ _ _).symm)

end BarNatan

end
