/-
Complexes shifted in the slots of an operation on complexes bounded above.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveRelist

/-!
# Shifts in the slots of an operation

When the complex in every slot is moved up in degree and carried along by a functor, the result
of an operation is moved up by the sum of the degree shifts and carried along by one functor,
provided the functors intertwine.  No sign is put on the differential of a shifted complex; the
signs are absorbed by the isomorphism.

## Main definitions and results

* `BarNatan.shiftedComplex`: the moved complex.
* `BarNatan.nonempty_boundedAboveOperation_shift`: the operation of moved complexes.
* `BarNatan.nonempty_homology_shiftedComplex`: the homology of a moved complex.
-/

open CategoryTheory Limits

namespace BarNatan

universe v v' u u'

section Shifted

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u} [Category.{v} B] [Preadditive B]
variable {c : ComplexShape ℤ}

/-- The complex `K` moved up by `a` degrees and carried along by the functor `Φ`, with the same
differentials. -/
noncomputable def shiftedComplex (Φ : A ⥤ B) [Φ.Additive] (a : ℤ) (hc : StepsByOne c)
    (K : HomologicalComplex (Mat_ A) c) : HomologicalComplex (Mat_ B) c where
  X p := Φ.mapMat_.obj (K.X (p - a))
  d p q := Φ.mapMat_.map (K.d (p - a) (q - a))
  shape p q h := by
    obtain ⟨e, -, he⟩ := hc.exists_rel_iff
    have := additive_mapMat Φ
    rw [K.shape _ _ fun hr => h ((he p q).2 (by have := (he _ _).1 hr; omega)), Functor.map_zero]
  d_comp_d' p q r _ _ := by
    have := additive_mapMat Φ
    rw [← Functor.map_comp, K.d_comp_d, Functor.map_zero]

/-- A moved complex bounded above is bounded above. -/
theorem boundedAbove_shiftedComplex (Φ : A ⥤ B) [Φ.Additive] (a : ℤ) (hc : StepsByOne c)
    {K : HomologicalComplex (Mat_ A) c} (hK : boundedAbove K) :
    boundedAbove (shiftedComplex Φ a hc K) := by
  obtain ⟨N, hN⟩ := hK
  have := additive_mapMat Φ
  exact ⟨N + a, fun p hp => Functor.map_isZero Φ.mapMat_ (hN (p - a) (by omega))⟩

/-- The summand of the complex that a summand of the moved complex comes from. -/
def unshiftSummand {Φ : A ⥤ B} [Φ.Additive] {a : ℤ} {hc : StepsByOne c}
    {K : HomologicalComplex (Mat_ A) c} (x : ComplexSummand (shiftedComplex Φ a hc K)) :
    ComplexSummand K :=
  ⟨⟨x.1.1 - a, fun h => x.1.2
    (haveI := additive_mapMat Φ; Functor.map_isZero Φ.mapMat_ h)⟩, x.2⟩

/-- Different summands of the moved complex come from different summands. -/
theorem unshiftSummand_injective {Φ : A ⥤ B} [Φ.Additive] {a : ℤ} {hc : StepsByOne c}
    {K : HomologicalComplex (Mat_ A) c} :
    Function.Injective (unshiftSummand (Φ := Φ) (a := a) (hc := hc) (K := K)) := by
  rintro ⟨⟨p, hp⟩, x⟩ ⟨⟨q, hq⟩, y⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  obtain rfl : p = q := sub_left_inj.1 (congrArg Subtype.val h1)
  obtain rfl := eq_of_heq h2
  rfl

/-- The entries of the identity of a moved complex. -/
theorem summandId_shiftedComplex {Φ : A ⥤ B} [Φ.Additive] {a : ℤ} {hc : StepsByOne c}
    {K : HomologicalComplex (Mat_ A) c} (x y : ComplexSummand (shiftedComplex Φ a hc K)) :
    summandId (shiftedComplex Φ a hc K) x y =
      Φ.map (summandId K (unshiftSummand x) (unshiftSummand y)) := by
  classical
  by_cases h : x = y
  · subst h
    rw [summandId, summandId, dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, Φ.map_id]
    rfl
  · rw [summandId, summandId, dif_neg h, dif_neg fun e => h (unshiftSummand_injective e),
      Functor.map_zero]
    rfl

end Shifted

section Operation

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {A : ι → Type u} [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
variable {B : ι → Type u} [∀ i, Category.{v} (B i)] [∀ i, Preadditive (B i)]
variable {E E' : Type u'} [Category.{v'} E] [Preadditive E] [Category.{v'} E'] [Preadditive E']
variable {c : ComplexShape ℤ}

/-- The exponent of the sign of a choice of summands under shifts by `a`. -/
def shiftDegree (a d : ι → ℤ) : ℤ :=
  ∑ i, d i * ∑ l ∈ Finset.univ.filter (· < i), a l

/-- The signs of a slot before and after the shifts. -/
theorem negOnePow_shiftDegree_mul (a d : ι → ℤ) (i : ι) {e : ℤ} (he : Odd e) :
    (operationSign (d + a) i : ℤ) * ((shiftDegree a (d + Pi.single i e)).negOnePow : ℤ) =
      ((shiftDegree a d).negOnePow : ℤ) * operationSign d i := by
  rw [operationSign, operationSign, neg_one_pow_natAbs, neg_one_pow_natAbs, ← Units.val_mul,
    ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ?_)
  have h : shiftDegree a (d + Pi.single i e) =
      shiftDegree a d + e * ∑ l ∈ Finset.univ.filter (· < i), a l := by
    simp only [shiftDegree, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨u, rfl⟩ := he
  simp only [h, Pi.add_apply, Finset.sum_add_distrib]
  exact ⟨(u + 1) * ∑ l ∈ Finset.univ.filter (· < i), a l, by ring⟩

omit [Fintype ι] [LinearOrder ι] in
/-- The composite of a multiple with the image of a multiple. -/
theorem zsmul_comp_map_zsmul (Ψ : E ⥤ E') [Ψ.Additive] {X : E'} {Y Z : E} (m n : ℤ)
    (g : X ⟶ Ψ.obj Y) (h : Y ⟶ Z) :
    (m • g) ≫ Ψ.map (n • h) = (m * n) • (g ≫ Ψ.map h) := by
  rw [Ψ.map_zsmul, zsmul_comp_zsmul]

/-- **The operation of moved complexes** is the moved result of the operation. -/
theorem nonempty_boundedAboveOperation_shift (Φ : ∀ i, A i ⥤ B i) [∀ i, (Φ i).Additive]
    (Ψ : E ⥤ E') [Ψ.Additive] {F : (∀ i, B i) ⥤ E'} {F' : (∀ i, A i) ⥤ E}
    (α : Functor.pi Φ ⋙ F ≅ F' ⋙ Ψ) (hF : IsSlotAdditive F) (hF' : IsSlotAdditive F')
    (hc : StepsByOne c) (a : ι → ℤ) (Ω : ∀ i, HomologicalComplex (Mat_ (A i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) :
    Nonempty (boundedAboveOperation F hF hc (fun i => shiftedComplex (Φ i) (a i) hc (Ω i))
        (fun i => boundedAbove_shiftedComplex (Φ i) (a i) hc (hΩ i)) ≅
      shiftedComplex Ψ (∑ i, a i) hc (boundedAboveOperation F' hF' hc Ω hΩ)) := by
  classical
  obtain ⟨e, ho, he⟩ := hc.exists_rel_iff
  let Ω' := fun i => shiftedComplex (Φ i) (a i) hc (Ω i)
  let ρ : ∀ r, AboveIndex Ω' r → AboveIndex Ω (r - ∑ i, a i) := fun r x =>
    ⟨fun i => unshiftSummand (x.1 i),
      (Finset.sum_sub_distrib (fun i => ((x.1 i).1 : ℤ)) a).trans (by rw [x.2])⟩
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => AboveIndex Ω (r - ∑ i, a i))
    (O := fun r t => Ψ.obj (F'.obj fun i => ((Ω i).X (t.1 i).1).X (t.1 i).2)) ρ (fun r t => t)
    (fun r x y h => Subtype.ext (funext fun i =>
      unshiftSummand_injective (congrFun (congrArg Subtype.val h) i)))
    (fun r => Function.injective_id)
    (fun r x => signedIso (shiftDegree a fun i => ((unshiftSummand (x.1 i)).1 : ℤ))
      (α.app fun i => ((Ω i).X (unshiftSummand (x.1 i)).1).X (unshiftSummand (x.1 i)).2))
    (fun r t => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => Ψ.map (aboveEntry F' Ω t.1 t'.1))
    (fun r s hrs x y => ?_) (fun r s hrs t t' => ?_)⟩
  · by_cases h : ∃ i, IsZero ((Φ i).mapMat_.obj ((Ω i).X (t.1 i).1))
    · obtain ⟨i, hi⟩ := h
      have h0 := Mat_.isZero_summand hi (t.1 i).2
      refine IsZero.of_iso ?_ (α.app fun i => ((Ω i).X (t.1 i).1).X (t.1 i).2).symm
      exact (IsZero.iff_id_eq_zero _).2 ((F.map_id _).symm.trans
        (hF.map_eq_zero _ i ((IsZero.iff_id_eq_zero _).1 h0)))
    · push Not at h
      have lift : ∀ i (p : {p : ℤ // ¬ IsZero ((Ω i).X p)}) (w : ((Ω i).X p).ι),
          ¬ IsZero ((Φ i).mapMat_.obj ((Ω i).X p)) →
            ∃ z : ComplexSummand (Ω' i), unshiftSummand z = ⟨p, w⟩ ∧ (z.1 : ℤ) = p + a i :=
        fun i p w hne => by
          obtain ⟨p, hp⟩ := p
          obtain ⟨q, rfl⟩ : ∃ q, q - a i = p := ⟨p + a i, add_sub_cancel_right _ _⟩
          exact ⟨⟨⟨q, hne⟩, w⟩, rfl, (sub_add_cancel q (a i)).symm⟩
      choose z hz hz' using fun i => lift i (t.1 i).1 (t.1 i).2 (h i)
      refine absurd (Subtype.ext (funext hz)) (ht ⟨z, ?_⟩)
      rw [Finset.sum_congr rfl fun i _ => hz' i, Finset.sum_add_distrib, t.2, sub_add_cancel]
  · exact absurd rfl (ht t)
  · rw [boundedAboveOperation_d_eq hF hc _ x y]
    refine (Preadditive.sum_comp _ _ _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (Ψ.map_sum _ _)).trans (Preadditive.comp_sum _ _ _)).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (zsmul_comp_zsmul _ _ _ _).trans (Eq.trans ?_
      (zsmul_comp_map_zsmul Ψ _ _ _ _).symm)
    let d : ι → ℤ := fun l => ((unshiftSummand (x.1 l)).1 : ℤ)
    let g : ∀ l, ((Ω l).X (unshiftSummand (x.1 l)).1).X (unshiftSummand (x.1 l)).2 ⟶
        ((Ω l).X (unshiftSummand (y.1 l)).1).X (unshiftSummand (y.1 l)).2 := fun l =>
      if l = i then summandD (Ω l) (unshiftSummand (x.1 l)) (unshiftSummand (y.1 l))
      else summandId (Ω l) (unshiftSummand (x.1 l)) (unshiftSummand (y.1 l))
    have hg : ∀ l, (if l = i then summandD (Ω' l) (x.1 l) (y.1 l)
        else summandId (Ω' l) (x.1 l) (y.1 l)) = (Φ l).map (g l) := fun l => by
      by_cases hl : l = i
      · subst hl
        exact (if_pos rfl).trans (congrArg (Φ l).map (if_pos rfl).symm)
      · exact ((if_neg hl).trans (summandId_shiftedComplex _ _)).trans
          (congrArg (Φ l).map (if_neg hl).symm)
    refine (congrArg (_ • ·) ((congrArg (· ≫ _) (congrArg F.map (funext hg))).trans
      (α.hom.naturality g))).trans ?_
    by_cases hdeg : d i + e = (unshiftSummand (y.1 i)).1 ∧
        ∀ l, l ≠ i → unshiftSummand (x.1 l) = unshiftSummand (y.1 l)
    · refine congrArg (· • _) ?_
      have hd : (fun l => ((unshiftSummand (y.1 l)).1 : ℤ)) = d + Pi.single i e := by
        funext l
        by_cases hl : l = i
        · subst hl
          simp only [Pi.add_apply, Pi.single_eq_same]
          exact hdeg.1.symm
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hl, add_zero]
          exact congrArg (fun w : ComplexSummand (Ω l) => (w.1 : ℤ)) (hdeg.2 l hl).symm
      have hx : (fun l => ((x.1 l).1 : ℤ)) = d + a := funext fun l => (sub_add_cancel _ _).symm
      rw [hd]
      exact (congrArg (fun D => operationSign D i * _) hx).trans
        (negOnePow_shiftDegree_mul a d i ho)
    · obtain ⟨l, hl⟩ : ∃ l, g l = 0 := by
        rw [not_and_or, not_forall] at hdeg
        rcases hdeg with h | ⟨l, h⟩
        · refine ⟨i, (if_pos rfl).trans ?_⟩
          rw [summandD, (Ω i).shape _ _ fun hr => h ((he _ _).1 hr).symm]
          rfl
        · rw [Classical.not_imp] at h
          exact ⟨l, (if_neg h.1).trans (dif_neg h.2)⟩
      have h1 : F'.map (g : (fun l => ((Ω l).X (unshiftSummand (x.1 l)).1).X
          (unshiftSummand (x.1 l)).2) ⟶ (fun l => ((Ω l).X (unshiftSummand (y.1 l)).1).X
          (unshiftSummand (y.1 l)).2)) = 0 := hF'.map_eq_zero _ l hl
      have h2 : α.hom.app _ ≫ (F' ⋙ Ψ).map g = 0 := by
        rw [Functor.comp_map, h1, Functor.map_zero, comp_zero]
      exact (congrArg (_ • ·) h2).trans ((smul_zero _).trans ((smul_zero _).symm.trans
        (congrArg (_ • ·) h2).symm))
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg Ψ.map (boundedAboveOperation_d_eq hF' hc hΩ t t')

end Operation

section Homology

variable {A B : Type u} [Category.{v} A] [Preadditive A] [Category.{v} B] [Preadditive B]
variable {W : Type u'} [Category.{v'} W] [Preadditive W] [CategoryWithHomology W]

/-- The homology of a moved complex is that of the complex in the degree moved back. -/
theorem nonempty_homology_shiftedComplex (Φ : A ⥤ B) [Φ.Additive] (a : ℤ) (L : Mat_ B ⥤ W)
    [L.Additive] (L' : Mat_ A ⥤ W) [L'.Additive] (β : Φ.mapMat_ ⋙ L ≅ L')
    (K : CochainComplex (Mat_ A) ℤ) (i : ℤ) :
    Nonempty (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (shiftedComplex Φ a (Or.inl rfl) K)).homology i ≅
      ((L'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology (i - a)) :=
  ⟨HomologicalComplex.homologyIsoSc' _ (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (β.app _) (β.app _) (β.app _)
      (β.hom.naturality (K.d (i - 1 - a) (i - a))).symm
      (β.hom.naturality (K.d (i - a) (i + 1 - a))).symm) ≪≫
    (HomologicalComplex.homologyIsoSc' ((L'.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (i - 1 - a) (i - a) (i + 1 - a) (by simp; omega) (by simp; omega)).symm⟩

end Homology

end BarNatan
