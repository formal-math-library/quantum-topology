/-
Alternating Čech complexes of complexes of diagrams as totalisations.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Inclusion
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.Algebra.Homology.TotalDifferential

/-!
# Alternating Čech complexes of complexes of diagrams as totalisations

The alternating Čech complex of the diagram of a complex is the total complex of the alternating
Čech complexes of its terms, with the sign `(-1) ^ (p * m)` on the Čech degree `m` of the term of
degree `p`.

## Main results

* `CategoryTheory.AlternatingCech.totalisationSingleTotalOnIso`: the natural isomorphism.
-/

universe w v v' u u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  [HasZeroObject E] {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The diagram of an object in degree `0`. -/
abbrev singleSystem (X : E) : Finset ι ⥤ CochainComplex A ℤ :=
  (system Φ).obj ((HomologicalComplex.single E (up ℤ) 0).obj X)

/-- The part in degree `0` of the diagram of an object is the value at it. -/
abbrev singleValueIso (X : E) (s : Finset ι) :
    ((singleSystem Φ X).obj s).X 0 ≅ (Φ.obj X).obj s :=
  (Φ.mapIso (HomologicalComplex.singleObjXSelf (up ℤ) 0 X)).app s

variable (U) in
/-- The component at `(s, q)` of the Čech degree `m` of the term of degree `p`. -/
def termComp (K : CochainComplex E ℤ) (p m : ℤ) (s : Finset ι) (q : ℤ) :
    obj (singleSystem Φ (K.X p)) U m ⟶ (((system Φ).obj K).obj s).X q :=
  if h : p = q then
    ((p * m).negOnePow : ℤ) • (proj (singleSystem Φ (K.X p)) U m s 0 ≫
      (singleValueIso Φ (K.X p) s).hom ≫ (Φ.map (K.XIsoOfEq h).hom).app s)
  else 0

lemma termComp_self (K : CochainComplex E ℤ) (p m : ℤ) (s : Finset ι) :
    termComp Φ U K p m s p = ((p * m).negOnePow : ℤ) •
      (proj (singleSystem Φ (K.X p)) U m s 0 ≫ (singleValueIso Φ (K.X p) s).hom) := by
  refine (dif_pos rfl).trans (congrArg (((p * m).negOnePow : ℤ) • ·) (whisker_eq _ ?_))
  refine (whisker_eq _ ?_).trans (Category.comp_id _)
  exact (congrArg (fun f => (Φ.map f).app s) (HomologicalComplex.XIsoOfEq_rfl K p ▸ rfl :
    (K.XIsoOfEq (rfl : p = p)).hom = 𝟙 _)).trans (NatTrans.congr_app (Φ.map_id _) s)

lemma termComp_ne (K : CochainComplex E ℤ) (m : ℤ) (s : Finset ι) {p q : ℤ} (hq : p ≠ q) :
    termComp Φ U K p m s q = 0 :=
  dif_neg hq

lemma termComp_eq_zero (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) (s : Finset ι)
    (q : ℤ) (hs : ¬(s ∈ U ∧ q + (s.card : ℤ) = n + 1)) : termComp Φ U K p m s q = 0 := by
  by_cases hq : p = q
  · subst hq
    have h0 : proj (singleSystem Φ (K.X p)) U m s 0 = 0 :=
      proj_eq_zero fun h' => hs ⟨h'.1, by omega⟩
    rw [termComp_self, h0]
    exact (congrArg (((p * m).negOnePow : ℤ) • ·) zero_comp).trans
      (smul_zero ((p * m).negOnePow : ℤ))
  · exact termComp_ne Φ K m s hq

variable (U) in
/-- The Čech degree `m` of the term of degree `p` in degree `n`. -/
def termHom (K : CochainComplex E ℤ) (p m n : ℤ) :
    obj (singleSystem Φ (K.X p)) U m ⟶ obj ((system Φ).obj K) U n :=
  liftHom n (termComp Φ U K p m)

lemma termHom_proj (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) (s : Finset ι) (q : ℤ) :
    termHom Φ U K p m n ≫ proj ((system Φ).obj K) U n s q = termComp Φ U K p m s q :=
  liftHom_proj_of _ (termComp_eq_zero Φ K h) s q

lemma termHom_proj_self (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) (s : Finset ι) :
    termHom Φ U K p m n ≫ proj ((system Φ).obj K) U n s p =
      ((p * m).negOnePow : ℤ) • (proj (singleSystem Φ (K.X p)) U m s 0 ≫
        (singleValueIso Φ (K.X p) s).hom) :=
  (termHom_proj Φ K h s p).trans (termComp_self Φ K p m s)

lemma termHom_proj_ne (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) (s : Finset ι) {q : ℤ}
    (hq : p ≠ q) : termHom Φ U K p m n ≫ proj ((system Φ).obj K) U n s q = 0 :=
  (termHom_proj Φ K h s q).trans (termComp_ne Φ K m s hq)

lemma sum_smul_smul {M : Type*} [AddCommGroup M] {κ : Type*} (a b : ℤ) {c : ℤ} (h : a * b = c)
    (t : Finset κ) (g : κ → ℤ) (x : κ → M) :
    ∑ i ∈ t, g i • c • x i = a • b • ∑ i ∈ t, g i • x i := by
  rw [smul_smul, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [LinearOrder ι] [HasFiniteProducts A] [HasZeroObject E] in
lemma comp_total {W X Y Z V T R : A} {r : ℤ} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (d : Z ⟶ V)
    (e : V ⟶ T) (f : T ⟶ R) {g : Z ⟶ T} (h : d ≫ e = g) :
    (r • (a ≫ b ≫ c ≫ d)) ≫ e ≫ f = r • (a ≫ b ≫ c ≫ g ≫ f) := by
  simp [← h]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma zero_of_single_ne {X : E} {s : Finset ι} {r : ℤ} (hr : r ≠ 0) {Z : A}
    (f g : Z ⟶ ((singleSystem Φ X).obj s).X r) : f = g :=
  ((Φ ⋙ (evaluation (Finset ι) A).obj s).map_isZero
    (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 X r hr)).eq_of_tgt f g

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma singleValueIso_natural {X Y : E} (f : X ⟶ Y) (s : Finset ι) :
    (Φ.map (((HomologicalComplex.single E (up ℤ) 0).map f).f 0)).app s ≫
        (singleValueIso Φ Y s).hom =
      (singleValueIso Φ X s).hom ≫ (Φ.map f).app s := by
  change (Φ.map _).app s ≫ (Φ.map _).app s = (Φ.map _).app s ≫ (Φ.map f).app s
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Φ.map_comp, ← Φ.map_comp,
    HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma singleTrans_natural (X : E) {s t : Finset ι} (g : s ⟶ t) :
    ((singleSystem Φ X).map g).f 0 ≫ (singleValueIso Φ X t).hom =
      (singleValueIso Φ X s).hom ≫ (Φ.obj X).map g :=
  (Φ.map (HomologicalComplex.singleObjXSelf (up ℤ) 0 X).hom).naturality g

variable [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The bicomplex of the alternating Čech complexes of the terms. -/
abbrev termBicomplex (K : CochainComplex E ℤ) : HomologicalComplex₂ A (up ℤ) (up ℤ) :=
  ((HomologicalComplex.single E (up ℤ) 0 ⋙ totalOn Φ hU).mapHomologicalComplex (up ℤ)).obj K

/-- The comparison in one degree. -/
def termTotalHom (K : CochainComplex E ℤ) (n : ℤ) :
    ((termBicomplex Φ hU K).total (up ℤ)).X n ⟶ obj ((system Φ).obj K) U n :=
  (termBicomplex Φ hU K).totalDesc fun p m _ => termHom Φ U K p m n

lemma ι_termTotalHom (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) :
    (termBicomplex Φ hU K).ιTotal (up ℤ) p m n h ≫ termTotalHom Φ hU K n = termHom Φ U K p m n :=
  HomologicalComplex₂.ι_totalDesc (termBicomplex Φ hU K) (c₁₂ := up ℤ)
    (fun p m _ => termHom Φ U K p m n) p m h

/-- The inclusion of the Čech degree `m` of the term of degree `p`. -/
abbrev ιTerm (K : CochainComplex E ℤ) (p m n : ℤ) (h : p + m = n) :
    obj (singleSystem Φ (K.X p)) U m ⟶ ((termBicomplex Φ hU K).total (up ℤ)).X n :=
  (termBicomplex Φ hU K).ιTotal (up ℤ) p m n h

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma incl_termHom_proj (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) {s : Finset ι}
    (hs : s ∈ U) (hm : (s.card : ℤ) = m + 1) :
    incl (singleSystem Φ (K.X p)) U m s 0 ≫ termHom Φ U K p m n ≫
        proj ((system Φ).obj K) U n s p =
      ((p * m).negOnePow : ℤ) • (singleValueIso Φ (K.X p) s).hom :=
  (whisker_eq _ (termHom_proj_self Φ K h s)).trans ((Preadditive.comp_zsmul ..).trans
    (congrArg (((p * m).negOnePow : ℤ) • ·) ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (incl_proj hs (by omega)) _).trans (Category.id_comp _)))))

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma incl_termHom_proj_of_ne (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n)
    {s t : Finset ι} (hst : s ≠ t) (q : ℤ) :
    incl (singleSystem Φ (K.X p)) U m s 0 ≫ termHom Φ U K p m n ≫
        proj ((system Φ).obj K) U n t q = 0 := by
  refine (whisker_eq _ (termHom_proj Φ K h t q)).trans ?_
  by_cases hq : p = q
  · subst hq
    refine (whisker_eq _ (termComp_self Φ K p m t)).trans ((Preadditive.comp_zsmul ..).trans
      ((congrArg (((p * m).negOnePow : ℤ) • ·) ?_).trans (smul_zero ((p * m).negOnePow : ℤ))))
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker
      (incl_proj_of_ne m fun h => hst h.1) _).trans zero_comp)
  · exact (whisker_eq _ (termComp_ne Φ K m t hq)).trans comp_zero

/-- The inverse comparison in one degree. -/
def termTotalInv (K : CochainComplex E ℤ) (n : ℤ) :
    obj ((system Φ).obj K) U n ⟶ ((termBicomplex Φ hU K).total (up ℤ)).X n :=
  ∑ s ∈ U, ((((n + 1 - (s.card : ℤ)) * ((s.card : ℤ) - 1)).negOnePow : ℤ) •
    (proj ((system Φ).obj K) U n s (n + 1 - (s.card : ℤ)) ≫
      (singleValueIso Φ (K.X (n + 1 - (s.card : ℤ))) s).inv ≫
        incl (singleSystem Φ (K.X (n + 1 - (s.card : ℤ)))) U ((s.card : ℤ) - 1) s 0 ≫
          ιTerm Φ hU K (n + 1 - (s.card : ℤ)) ((s.card : ℤ) - 1) n (by omega)))

lemma termHom_comp_inv (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) :
    termHom Φ U K p m n ≫ termTotalInv Φ hU K n = ιTerm Φ hU K p m n h := by
  rw [termTotalInv, Preadditive.comp_sum]
  refine Eq.trans ?_ ((eq_whisker (sum_proj_incl (singleSystem Φ (K.X p)) U m) _).trans
    (Category.id_comp _))
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Preadditive.comp_zsmul, ← Category.assoc]
  by_cases hc : (s.card : ℤ) = m + 1
  · obtain rfl : m = (s.card : ℤ) - 1 := by omega
    obtain rfl : p = n + 1 - (s.card : ℤ) := by omega
    refine (congrArg (_ • ·) ((eq_whisker (termHom_proj_self Φ K h s) _).trans
      (Preadditive.zsmul_comp _ _ _))).trans ?_
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
    rw [show (s.card : ℤ) - 1 + 1 - (s.card : ℤ) = 0 by omega]
    exact ((Category.assoc _ _ _).trans (whisker_eq _ (Iso.hom_inv_id_assoc _ _))).trans
      (Category.assoc _ _ _).symm
  · rw [termHom_proj_ne Φ K h s (by omega), zero_comp, smul_zero,
      zero_of_single_ne Φ (show m + 1 - (s.card : ℤ) ≠ 0 by omega)
        (proj (singleSystem Φ (K.X p)) U m s (m + 1 - (s.card : ℤ))) 0, zero_comp, zero_comp]

lemma termTotalHom_inv_id (K : CochainComplex E ℤ) (n : ℤ) :
    termTotalHom Φ hU K n ≫ termTotalInv Φ hU K n = 𝟙 _ :=
  HomologicalComplex₂.total.hom_ext _ fun _ _ h =>
    (Category.assoc _ _ _).symm.trans (((eq_whisker (ι_termTotalHom Φ hU K h) _).trans
      (termHom_comp_inv Φ hU K h)).trans (Category.comp_id _).symm)

lemma termTotalInv_hom_id (K : CochainComplex E ℤ) (n : ℤ) :
    termTotalInv Φ hU K n ≫ termTotalHom Φ hU K n = 𝟙 _ := by
  refine hom_ext fun t ht q hq => ?_
  obtain rfl : q = n + 1 - (t.card : ℤ) := by omega
  rw [termTotalInv, Preadditive.sum_comp, Preadditive.sum_comp, Category.id_comp]
  have key (s : Finset ι) : ((((n + 1 - (s.card : ℤ)) * ((s.card : ℤ) - 1)).negOnePow : ℤ) •
      (proj ((system Φ).obj K) U n s (n + 1 - (s.card : ℤ)) ≫
        (singleValueIso Φ (K.X (n + 1 - (s.card : ℤ))) s).inv ≫
          incl (singleSystem Φ (K.X (n + 1 - (s.card : ℤ)))) U ((s.card : ℤ) - 1) s 0 ≫
            ιTerm Φ hU K (n + 1 - (s.card : ℤ)) ((s.card : ℤ) - 1) n (by omega))) ≫
        termTotalHom Φ hU K n ≫ proj ((system Φ).obj K) U n t (n + 1 - (t.card : ℤ)) =
      (((n + 1 - (s.card : ℤ)) * ((s.card : ℤ) - 1)).negOnePow : ℤ) •
        (proj ((system Φ).obj K) U n s (n + 1 - (s.card : ℤ)) ≫
          (singleValueIso Φ (K.X (n + 1 - (s.card : ℤ))) s).inv ≫
            incl (singleSystem Φ (K.X (n + 1 - (s.card : ℤ)))) U ((s.card : ℤ) - 1) s 0 ≫
              termHom Φ U K (n + 1 - (s.card : ℤ)) ((s.card : ℤ) - 1) n ≫
                proj ((system Φ).obj K) U n t (n + 1 - (t.card : ℤ))) :=
    comp_total _ _ _ _ _ _ (ι_termTotalHom Φ hU K (p := n + 1 - (s.card : ℤ))
      (m := (s.card : ℤ) - 1) (by omega))
  simp only [Category.assoc]
  rw [Finset.sum_eq_single t]
  · refine (key t).trans ((congrArg (_ • ·) ((whisker_eq _ (whisker_eq _
      (incl_termHom_proj Φ K (show n + 1 - (t.card : ℤ) + ((t.card : ℤ) - 1) = n by omega) ht
        (by omega)))).trans ((whisker_eq _ (Preadditive.comp_zsmul ..)).trans
          (Preadditive.comp_zsmul ..)))).trans ?_)
    rw [smul_smul, Int.units_coe_mul_self, one_smul]
    exact (whisker_eq _ (Iso.inv_hom_id _)).trans (Category.comp_id _)
  · intro s _ hst
    refine (key s).trans ((congrArg (_ • ·) ((whisker_eq _ ((whisker_eq _
      (incl_termHom_proj_of_ne Φ K (by omega) hst _)).trans comp_zero)).trans comp_zero)).trans
        (smul_zero _))
  · exact fun h => absurd ht h

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma d_single_proj (hU : IsUpperFamily U) (X : E) (m : ℤ) (s : Finset ι) :
    d (singleSystem Φ X) U m (m + 1) ≫ proj (singleSystem Φ X) U (m + 1) s 0 ≫
        (singleValueIso Φ X s).hom =
      ∑ i ∈ s, FinsetComplex.sign i s • (proj (singleSystem Φ X) U m (s.erase i) 0 ≫
        (singleValueIso Φ X (s.erase i)).hom ≫
          (Φ.obj X).map (homOfLE (Finset.erase_subset i s))) := by
  rw [← Category.assoc, d_proj hU, dComp,
    zero_of_single_ne Φ (show (0 : ℤ) - 1 ≠ 0 by omega)
      (proj (singleSystem Φ X) U m s (0 - 1)) 0,
    zero_comp, smul_zero, add_zero, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, Category.assoc]
  exact congrArg (_ • ·) (whisker_eq _
    (singleTrans_natural Φ X (homOfLE (Finset.erase_subset i s))))

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma mapObj_single_proj {X Y : E} (f : X ⟶ Y) (m : ℤ) (s : Finset ι) :
    mapObj U ((system Φ).map ((HomologicalComplex.single E (up ℤ) 0).map f)) m ≫
        proj (singleSystem Φ Y) U m s 0 ≫ (singleValueIso Φ Y s).hom =
      proj (singleSystem Φ X) U m s 0 ≫ (singleValueIso Φ X s).hom ≫ (Φ.map f).app s := by
  rw [← Category.assoc, mapObj_proj, Category.assoc]
  exact whisker_eq _ (singleValueIso_natural Φ f s)

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
/-- The comparison commutes with the differentials, one summand at a time. -/
lemma termHom_d (hU : IsUpperFamily U) (K : CochainComplex E ℤ) {p m n : ℤ} (h : p + m = n) :
    termHom Φ U K p m n ≫ d ((system Φ).obj K) U n (n + 1) =
      mapObj U ((system Φ).map ((HomologicalComplex.single E (up ℤ) 0).map (K.d p (p + 1)))) m ≫
          termHom Φ U K (p + 1) m (n + 1) +
        (p.negOnePow : ℤ) •
          (d (singleSystem Φ (K.X p)) U m (m + 1) ≫ termHom Φ U K p (m + 1) (n + 1)) := by
  refine hom_ext fun s hs q hq => ?_
  rw [Category.assoc, d_proj hU, dComp, Preadditive.add_comp, Preadditive.zsmul_comp,
    Category.assoc, Category.assoc, termHom_proj Φ K (show p + 1 + m = n + 1 by omega),
    termHom_proj Φ K (show p + (m + 1) = n + 1 by omega), Preadditive.comp_add,
    Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul]
  have hsum : (∑ i ∈ s, FinsetComplex.sign i s • (termHom Φ U K p m n ≫
      proj ((system Φ).obj K) U n (s.erase i) q ≫
        (FinsetComplex.trans ((system Φ).obj K) (Finset.erase_subset i s)).f q)) =
      ∑ i ∈ s, FinsetComplex.sign i s • (termComp Φ U K p m (s.erase i) q ≫
        (FinsetComplex.trans ((system Φ).obj K) (Finset.erase_subset i s)).f q) :=
    Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ((Category.assoc _ _ _).symm.trans
      (eq_whisker (termHom_proj Φ K h (s.erase i) q) _))
  have hd : termHom Φ U K p m n ≫ proj ((system Φ).obj K) U n s (q - 1) ≫
      (((system Φ).obj K).obj s).d (q - 1) q =
      termComp Φ U K p m s (q - 1) ≫ (((system Φ).obj K).obj s).d (q - 1) q :=
    (Category.assoc _ _ _).symm.trans (eq_whisker (termHom_proj Φ K h s (q - 1)) _)
  rw [hsum, hd]
  by_cases hp : p = q
  · subst hp
    rw [termComp_ne Φ K m s (show p ≠ p - 1 by omega), zero_comp, smul_zero, add_zero,
      termComp_ne Φ K m s (show p + 1 ≠ p by omega), comp_zero, zero_add]
    refine Eq.trans ?_ (congrArg ((p.negOnePow : ℤ) • ·) ((whisker_eq _
      (termComp_self Φ K p (m + 1) s)).trans ((Preadditive.comp_zsmul ..).trans
        (congrArg (((p * (m + 1)).negOnePow : ℤ) • ·) (d_single_proj Φ hU (K.X p) m s))))).symm
    refine (Finset.sum_congr rfl fun i _ => congrArg (FinsetComplex.sign i s • ·)
      ((eq_whisker (termComp_self Φ K p m (s.erase i)) _).trans ((Preadditive.zsmul_comp ..).trans
        (congrArg (((p * m).negOnePow : ℤ) • ·) (Category.assoc _ _ _))))).trans ?_
    refine sum_smul_smul _ _ ?_ _ _ _
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨p, by ring⟩)
  · rw [termComp_ne Φ K (m + 1) s hp, comp_zero, smul_zero, add_zero,
      Finset.sum_eq_zero fun i _ => (congrArg (FinsetComplex.sign i s • ·)
        ((eq_whisker (termComp_ne Φ K m (s.erase i) hp) _).trans zero_comp)).trans (smul_zero _),
      zero_add]
    by_cases hp' : p + 1 = q
    · subst hp'
      obtain rfl : m = (s.card : ℤ) - 1 := by omega
      rw [show p + 1 - 1 = p by omega]
      refine (congrArg (levelSign s • ·) ((eq_whisker (termComp_self Φ K p _ s) _).trans
        ((Preadditive.zsmul_comp ..).trans (congrArg (_ • ·) ((Category.assoc _ _ _).trans
          (mapObj_single_proj Φ (K.d p (p + 1)) _ s).symm))))).trans ?_
      refine Eq.trans ?_ ((whisker_eq _ (termComp_self Φ K (p + 1) _ s)).trans
        (Preadditive.comp_zsmul ..)).symm
      refine (smul_smul _ _ _).trans (congrArg₂ (· • ·) ?_ rfl)
      rw [levelSign, ← Units.val_mul, ← Int.negOnePow_add]
      exact congrArg Units.val ((Int.negOnePow_eq_iff _ _).2 ⟨1 - (s.card : ℤ), by ring⟩)
    · rw [termComp_ne Φ K m s hp', comp_zero, termComp_ne Φ K m s (show p ≠ q - 1 by omega),
        zero_comp, smul_zero]

/-- The comparison, a map of complexes. -/
def termTotalAppIso (K : CochainComplex E ℤ) :
    (termBicomplex Φ hU K).total (up ℤ) ≅ (totalOn Φ hU).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ⟨termTotalHom Φ hU K n, termTotalInv Φ hU K n, termTotalHom_inv_id Φ hU K n,
      termTotalInv_hom_id Φ hU K n⟩) <| by
    rintro n _ rfl
    refine HomologicalComplex₂.total.hom_ext _ fun p m h => ?_
    change p + m = n at h
    refine ((Category.assoc _ _ _).symm.trans ((eq_whisker (ι_termTotalHom Φ hU K h) _).trans
      (termHom_d Φ hU K h))).trans (Eq.trans ?_ ((eq_whisker
        (HomologicalComplex₂.ι_total_d (termBicomplex Φ hU K) p (p + 1) m n (n + 1) rfl h rfl)
          _).symm.trans (Category.assoc _ _ _)))
    exact ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·)
      ((Category.assoc _ _ _).trans (whisker_eq _ (ι_termTotalHom Φ hU K _)))
      ((Preadditive.zsmul_comp ..).trans (congrArg (_ • ·)
        ((Category.assoc _ _ _).trans (whisker_eq _ (ι_termTotalHom Φ hU K _))))))).symm

/-- **The alternating Čech complex of a complex of diagrams is the totalisation of the alternating
Čech complexes of its terms.** -/
def totalisationSingleTotalOnIso :
    HomologicalComplex₂.totalisation (HomologicalComplex.single E (up ℤ) 0 ⋙ totalOn Φ hU) ≅
      totalOn Φ hU :=
  NatIso.ofComponents (termTotalAppIso Φ hU) fun {K L} f => by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine HomologicalComplex₂.total.hom_ext _ fun p m h => hom_ext fun s _ q _ => ?_
    change p + m = n at h
    change ((termBicomplex Φ hU K).ιTotal (up ℤ) p m n h ≫ (HomologicalComplex₂.total.map _
        (up ℤ)).f n ≫ termTotalHom Φ hU L n) ≫ proj ((system Φ).obj L) U n s q =
      ((termBicomplex Φ hU K).ιTotal (up ℤ) p m n h ≫ termTotalHom Φ hU K n ≫
        mapObj U ((system Φ).map f) n) ≫ proj ((system Φ).obj L) U n s q
    refine (eq_whisker ((Category.assoc _ _ _).symm.trans ((eq_whisker
      (HomologicalComplex₂.ιTotal_map _ _ _ (up ℤ) p m n h) _).trans ((Category.assoc _ _ _).trans
        (whisker_eq _ (ι_termTotalHom Φ hU L h))))) _).trans
      (Eq.trans ?_ (eq_whisker ((eq_whisker (ι_termTotalHom Φ hU K h) _).symm.trans
        (Category.assoc _ _ _)) _))
    change (mapObj U ((system Φ).map ((HomologicalComplex.single E (up ℤ) 0).map (f.f p))) m ≫
        termHom Φ U L p m n) ≫ proj ((system Φ).obj L) U n s q =
      (termHom Φ U K p m n ≫ mapObj U ((system Φ).map f) n) ≫ proj ((system Φ).obj L) U n s q
    rw [Category.assoc, Category.assoc, termHom_proj Φ L h, mapObj_proj, ← Category.assoc,
      termHom_proj Φ K h]
    by_cases hp : p = q
    · subst hp
      exact ((whisker_eq _ (termComp_self Φ L p m s)).trans ((Preadditive.comp_zsmul ..).trans
        (congrArg (_ • ·) ((mapObj_single_proj Φ (f.f p) m s).trans
          (Category.assoc _ _ _).symm)))).trans
            ((eq_whisker (termComp_self Φ K p m s) _).trans (Preadditive.zsmul_comp ..)).symm
    · rw [termComp_ne Φ L m s hp, termComp_ne Φ K m s hp, comp_zero, zero_comp]

omit [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma incl_mapObj {X Y : E} (f : X ⟶ Y) (n : ℤ) {s : Finset ι} (hs : s ∈ U) {p : ℤ}
    (hp : p + (s.card : ℤ) = n + 1) :
    incl (singleSystem Φ X) U n s p ≫
        mapObj U ((system Φ).map ((HomologicalComplex.single E (up ℤ) 0).map f)) n =
      (((system Φ).map ((HomologicalComplex.single E (up ℤ) 0).map f)).app s).f p ≫
        incl (singleSystem Φ Y) U n s p := by
  refine hom_ext fun t _ q _ => ?_
  rw [Category.assoc, mapObj_proj, Category.assoc, ← Category.assoc]
  by_cases h : s = t ∧ p = q
  · obtain ⟨rfl, rfl⟩ := h
    rw [incl_proj hs hp, incl_proj hs hp, Category.id_comp, Category.comp_id]
  · rw [incl_proj_of_ne n h, incl_proj_of_ne n h, zero_comp, comp_zero]

omit [LinearOrder ι] [HasFiniteProducts A]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)] in
lemma preservesColimitsOfShape_singleValue (J : Type) (s : Finset ι) (q : ℤ)
    [PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)] :
    PreservesColimitsOfShape (Discrete J) (HomologicalComplex.single E (up ℤ) 0 ⋙
      HomologicalComplex.eval E (up ℤ) q ⋙ (Φ ⋙ (evaluation (Finset ι) A).obj s)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact preservesColimitsOfShape_of_natIso
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
        (HomologicalComplex.singleCompEvalIsoSelf E (up ℤ) 0).symm
          (Φ ⋙ (evaluation (Finset ι) A).obj s) ≪≫ Functor.associator _ _ _)
  · exact ⟨fun {_} => ⟨fun {_} _ => ⟨{
      desc := fun _ => 0
      fac := fun _ _ => ((Φ ⋙ (evaluation (Finset ι) A).obj s).map_isZero
        (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ _ hq)).eq_of_src _ _
      uniq := fun _ _ _ => ((Φ ⋙ (evaluation (Finset ι) A).obj s).map_isZero
        (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ _ hq)).eq_of_src _ _ }⟩⟩⟩

/-- The alternating Čech complex of an object preserves coproducts if the values do. -/
instance preservesColimitsOfShape_single_totalOn (J : Type)
    [∀ s, PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)] :
    PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.single E (up ℤ) 0 ⋙ totalOn Φ hU) where
  preservesColimit {F} := ⟨fun {c} hc => ⟨HomologicalComplex.isColimitOfEval _ _ fun n => by
    let V (s : Finset ι) : E ⥤ A := HomologicalComplex.single E (up ℤ) 0 ⋙
      HomologicalComplex.eval E (up ℤ) (n + 1 - (s.card : ℤ)) ⋙
        (Φ ⋙ (evaluation (Finset ι) A).obj s)
    have hV (s : Finset ι) : IsColimit ((V s).mapCocone c) :=
      have := preservesColimitsOfShape_singleValue Φ J s (n + 1 - (s.card : ℤ))
      isColimitOfPreserves (V s) hc
    let W (d : Cocone ((F ⋙ HomologicalComplex.single E (up ℤ) 0 ⋙ totalOn Φ hU) ⋙
        HomologicalComplex.eval A (up ℤ) n)) (s : Finset ι) : Cocone (F ⋙ V s) :=
      ⟨d.pt, Discrete.natTrans fun j =>
        incl (singleSystem Φ (F.obj j)) U n s (n + 1 - (s.card : ℤ)) ≫ d.ι.app j⟩
    exact {
      desc := fun d => ∑ s ∈ U,
        proj (singleSystem Φ c.pt) U n s (n + 1 - (s.card : ℤ)) ≫ (hV s).desc (W d s)
      fac := fun d j => by
        change mapObj U ((system Φ).map
          ((HomologicalComplex.single E (up ℤ) 0).map (c.ι.app j))) n ≫
          ∑ s ∈ U, proj (singleSystem Φ c.pt) U n s (n + 1 - (s.card : ℤ)) ≫ (hV s).desc (W d s) =
            d.ι.app j
        rw [Preadditive.comp_sum]
        refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
          ((Preadditive.sum_comp _ _ _).symm.trans
            ((eq_whisker (sum_proj_incl (singleSystem Φ (F.obj j)) U n) (d.ι.app j)).trans
              (Category.id_comp _)))
        exact ((Category.assoc _ _ _).symm.trans ((eq_whisker (mapObj_proj _ n s _) _).trans
          ((Category.assoc _ _ _).trans (whisker_eq _ ((hV s).fac (W d s) j))))).trans
            (Category.assoc _ _ _).symm
      uniq := fun d m hm => by
        refine Eq.trans ((Category.id_comp m).symm.trans ((eq_whisker
          (sum_proj_incl (singleSystem Φ c.pt) U n).symm m).trans (Preadditive.sum_comp _ _ _)))
            (Finset.sum_congr rfl fun s hs => ?_)
        refine (Category.assoc _ _ _).trans (whisker_eq _ ((hV s).uniq (W d s) _ fun j => ?_))
        exact (Category.assoc _ _ _).symm.trans ((eq_whisker
          (incl_mapObj Φ (c.ι.app j) n hs (sub_add_cancel _ _)).symm _).trans
            ((Category.assoc _ _ _).trans (whisker_eq _ (hm j)))) }⟩⟩

end CategoryTheory.AlternatingCech
