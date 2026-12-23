import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.ComplexShapeSigns
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Products.Basic

/-!
# Complexes that are finite total complexes

A complex whose terms are finite sums of the pairs of terms of two complexes, with the differential
of a total complex, is the total complex; additive functors keep such complexes. With an object in
degree zero the total complex is formed in each degree.
-/

noncomputable section

open CategoryTheory Limits ComplexShape HomologicalComplex

namespace CochainComplex

variable {C₁ C₂ B D : Type*} [Category* C₁] [Category* C₂] [Category* B] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive B] [Preadditive D]

/-- The terms of `E` are finite sums of the pairs of terms of `K` and `L`, and its differential is
that of a total complex. -/
structure TotalSplitting (P : C₁ ⥤ C₂ ⥤ B) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    (E : CochainComplex B ℤ) where
  /-- The inclusion of a summand. -/
  ι {p q n : ℤ} (h : p + q = n) : (P.obj (K.X p)).obj (L.X q) ⟶ E.X n
  /-- The projection to a summand. -/
  π {p q n : ℤ} (h : p + q = n) : E.X n ⟶ (P.obj (K.X p)).obj (L.X q)
  ι_π {p q n : ℤ} (h : p + q = n) : ι h ≫ π h = 𝟙 _
  ι_π_of_ne {p q p' q' n : ℤ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p') : ι h ≫ π h' = 0
  /-- The summands that matter. -/
  support : ℤ → Finset ℤ
  sum_π_ι (n : ℤ) :
    ∑ p ∈ support n, π (add_sub_cancel p n) ≫ ι (add_sub_cancel p n) = 𝟙 (E.X n)
  ι_d {p q n : ℤ} (h : p + q = n) : ι h ≫ E.d n (n + 1) =
    (P.map (K.d p (p + 1))).app (L.X q) ≫ ι (by omega) +
      p.negOnePow • (P.obj (K.X p)).map (L.d q (q + 1)) ≫ ι (by omega)

namespace TotalSplitting

section Total

variable {P : C₁ ⥤ C₂ ⥤ B} {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ}
  {E : CochainComplex B ℤ} (s : TotalSplitting P K L E)

/-- An additive functor keeps such a complex. -/
def map (G : B ⥤ D) [G.Additive] : TotalSplitting (P ⋙ (Functor.whiskeringRight _ _ _).obj G) K L
    ((G.mapHomologicalComplex (up ℤ)).obj E) where
  ι h := G.map (s.ι h)
  π h := G.map (s.π h)
  ι_π h := (G.map_comp _ _).symm.trans ((congrArg G.map (s.ι_π h)).trans (G.map_id _))
  ι_π_of_ne h h' hp :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (s.ι_π_of_ne h h' hp)).trans (G.map_zero _ _))
  support := s.support
  sum_π_ι n := by
    refine Eq.trans ?_ ((congrArg G.map (s.sum_π_ι n)).trans (G.map_id _))
    rw [G.map_sum]
    exact Finset.sum_congr rfl fun p _ => (G.map_comp _ _).symm
  ι_d h := by
    refine (G.map_comp _ _).symm.trans ((congrArg G.map (s.ι_d h)).trans ?_)
    rw [G.map_add, Units.smul_def, G.map_zsmul, G.map_comp, G.map_comp]
    rfl

include s in
/-- A degree in which all pairs of terms are zero is zero. -/
theorem isZero {n : ℤ} (h : ∀ p q : ℤ, p + q = n → IsZero ((P.obj (K.X p)).obj (L.X q))) :
    IsZero (E.X n) := by
  rw [IsZero.iff_id_eq_zero, ← s.sum_π_ι n]
  exact Finset.sum_eq_zero fun p _ => by
    rw [(h p (n - p) (add_sub_cancel p n)).eq_of_tgt (s.π (add_sub_cancel p n)) 0, zero_comp]

variable [∀ M, (P.obj M).Additive] [P.Additive] [HasMapBifunctor K L P (up ℤ)]

/-- The map from the total complex. -/
def hom : mapBifunctor K L P (up ℤ) ⟶ E where
  f n := mapBifunctorDesc fun _ _ h => s.ι h
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    refine mapBifunctor.hom_ext fun p q h => ?_
    rw [ι_mapBifunctorDesc_assoc, s.ι_d h, mapBifunctor.d_eq, Preadditive.add_comp,
      Preadditive.comp_add, ← Category.assoc, mapBifunctor.ι_D₁, ← Category.assoc,
      mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ _ _ (show (up ℤ).Rel p (p + 1) from rfl) _ _
        (show p + 1 + q = n + 1 by change p + q = n at h; omega),
      mapBifunctor.d₂_eq _ _ _ _ _ (show (up ℤ).Rel q (q + 1) from rfl) _
        (show p + (q + 1) = n + 1 by change p + q = n at h; omega), Linear.units_smul_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, ι_mapBifunctorDesc,
      ι_mapBifunctorDesc]
    exact congrArg₂ (· + ·) (one_smul _ _).symm rfl

/-- A finite total complex is the total complex. -/
def iso : mapBifunctor K L P (up ℤ) ≅ E :=
  Hom.isoOfComponents (fun n =>
    { hom := s.hom.f n
      inv := ∑ p ∈ s.support n, s.π (add_sub_cancel p n) ≫
        ιMapBifunctor K L P (up ℤ) p (n - p) n (add_sub_cancel p n)
      hom_inv_id := mapBifunctor.hom_ext fun p q h => by
        change p + q = n at h
        obtain rfl : q = n - p := by omega
        rw [hom, ι_mapBifunctorDesc_assoc, Preadditive.comp_sum, Category.comp_id]
        by_cases hp : p ∈ s.support n
        · rw [Finset.sum_eq_single p (fun p' _ hp' => by
            rw [← Category.assoc, s.ι_π_of_ne _ _ hp'.symm, zero_comp]) fun h => (h hp).elim,
            ← Category.assoc, s.ι_π, Category.id_comp]
        · have hne (p' : ℤ) (hp' : p' ∈ s.support n) :
              s.ι (add_sub_cancel p n) ≫ s.π (add_sub_cancel p' n) = 0 :=
            s.ι_π_of_ne _ _ (by rintro rfl; exact hp hp')
          have hz : s.ι (add_sub_cancel p n) = 0 := by
            rw [← Category.comp_id (s.ι _), ← s.sum_π_ι n, Preadditive.comp_sum]
            exact Finset.sum_eq_zero fun p' hp' => by
              rw [← Category.assoc, hne p' hp', zero_comp]
          rw [Finset.sum_eq_zero fun p' hp' => by rw [← Category.assoc, hne p' hp', zero_comp],
            ← Category.id_comp (ιMapBifunctor K L P (up ℤ) p (n - p) n h),
            ← s.ι_π (add_sub_cancel p n), hz, zero_comp, zero_comp]
      inv_hom_id := by
        rw [Preadditive.sum_comp, ← s.sum_π_ι n]
        exact Finset.sum_congr rfl fun p _ => by
          rw [Category.assoc, hom, ι_mapBifunctorDesc] }) fun _ _ _ => s.hom.comm _ _

end Total

section Functor

variable {A B D D' : Type*} [Category* A] [Category* B] [Category* D] [Category* D']
  [Preadditive A] [Preadditive B] [Preadditive D] [Preadditive D']
  (S : A ⥤ CochainComplex A ℤ)
  (E : CochainComplex A ℤ × CochainComplex A ℤ ⥤ CochainComplex B ℤ)

/-- The terms of the value of a functor of pairs of complexes, as a bifunctor of modules. -/
abbrev degreeZeroFunctor : A ⥤ A ⥤ B :=
  Functor.curry.obj (S.prod S ⋙ E ⋙ HomologicalComplex.eval _ (up ℤ) 0)

variable {S E} {K L : CochainComplex A ℤ}

/-- A splitting, with the differential written in terms of a functor of pairs of complexes. -/
def ofFunctor
    (ι : ∀ {p q n : ℤ}, p + q = n →
      ((E.obj (S.obj (K.X p), S.obj (L.X q))).X 0 ⟶ (E.obj (K, L)).X n))
    (π : ∀ {p q n : ℤ}, p + q = n →
      ((E.obj (K, L)).X n ⟶ (E.obj (S.obj (K.X p), S.obj (L.X q))).X 0))
    (ι_π : ∀ {p q n : ℤ} (h : p + q = n), ι h ≫ π h = 𝟙 _)
    (ι_π_of_ne : ∀ {p q p' q' n : ℤ} (h : p + q = n) (h' : p' + q' = n), p ≠ p' → ι h ≫ π h' = 0)
    (support : ℤ → Finset ℤ)
    (sum_π_ι : ∀ n : ℤ,
      ∑ p ∈ support n, π (add_sub_cancel p n) ≫ ι (add_sub_cancel p n) = 𝟙 ((E.obj (K, L)).X n))
    (ι_d : ∀ {p q n : ℤ} (h : p + q = n), ι h ≫ (E.obj (K, L)).d n (n + 1) =
      (E.map ((S.map (K.d p (p + 1)), S.map (𝟙 (L.X q))) :
        (S.obj (K.X p), S.obj (L.X q)) ⟶ (S.obj (K.X (p + 1)), S.obj (L.X q)))).f 0 ≫
          ι (by omega) +
      p.negOnePow • (E.map ((S.map (𝟙 (K.X p)), S.map (L.d q (q + 1))) :
        (S.obj (K.X p), S.obj (L.X q)) ⟶ (S.obj (K.X p), S.obj (L.X (q + 1))))).f 0 ≫
          ι (by omega)) :
    TotalSplitting (degreeZeroFunctor S E) K L (E.obj (K, L)) where
  ι := ι
  π := π
  ι_π := ι_π
  ι_π_of_ne := ι_π_of_ne
  support := support
  sum_π_ι := sum_π_ι
  ι_d := ι_d

/-- The same after two additive functors. -/
def mapFunctor (s : TotalSplitting (degreeZeroFunctor S E) K L (E.obj (K, L))) (H : B ⥤ D)
    [H.Additive] (H' : D ⥤ D') [H'.Additive] :
    TotalSplitting (Functor.curry.obj (S.prod S ⋙ (E ⋙ H.mapHomologicalComplex (up ℤ)) ⋙
        HomologicalComplex.eval _ (up ℤ) 0 ⋙ H')) K L
      ((H'.mapHomologicalComplex (up ℤ)).obj ((E ⋙ H.mapHomologicalComplex (up ℤ)).obj (K, L))) :=
  s.map (H ⋙ H')

end Functor

section Exchange

variable {C₁' C₂' B' : Type*} [Category* C₁'] [Category* C₂'] [Category* B'] [Preadditive C₁']
  [Preadditive C₂'] [Preadditive B'] {K : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ}
  {E : CochainComplex B ℤ}

/-- The same for two complexes with isomorphic pairs of terms. -/
def congr {P : C₁ ⥤ C₂ ⥤ B} {P' : C₁' ⥤ C₂' ⥤ B} {K' : CochainComplex C₁' ℤ}
    {L' : CochainComplex C₂' ℤ} (s : TotalSplitting P K L E)
    (θ : ∀ p q : ℤ, (P.obj (K.X p)).obj (L.X q) ≅ (P'.obj (K'.X p)).obj (L'.X q))
    (h₁ : ∀ p q, (P.map (K.d p (p + 1))).app (L.X q) ≫ (θ (p + 1) q).hom =
      (θ p q).hom ≫ (P'.map (K'.d p (p + 1))).app (L'.X q))
    (h₂ : ∀ p q, (P.obj (K.X p)).map (L.d q (q + 1)) ≫ (θ p (q + 1)).hom =
      (θ p q).hom ≫ (P'.obj (K'.X p)).map (L'.d q (q + 1))) : TotalSplitting P' K' L' E where
  ι h := (θ _ _).inv ≫ s.ι h
  π h := s.π h ≫ (θ _ _).hom
  ι_π h := by rw [Category.assoc, reassoc_of% s.ι_π h, Iso.inv_hom_id]
  ι_π_of_ne h h' hp := by
    rw [Category.assoc, ← Category.assoc (s.ι h), s.ι_π_of_ne h h' hp, zero_comp, comp_zero]
  support := s.support
  sum_π_ι n := by
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (s.sum_π_ι n)
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  ι_d {p q n} h := by
    have e₁ : (θ p q).inv ≫ (P.map (K.d p (p + 1))).app (L.X q) =
        (P'.map (K'.d p (p + 1))).app (L'.X q) ≫ (θ (p + 1) q).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have e₂ : (θ p q).inv ≫ (P.obj (K.X p)).map (L.d q (q + 1)) =
        (P'.obj (K'.X p)).map (L'.d q (q + 1)) ≫ (θ p (q + 1)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, s.ι_d h, Preadditive.comp_add, reassoc_of% e₁, Linear.comp_units_smul,
      reassoc_of% e₂]

/-- Additive functors that commute with functors of pairs keep such a complex. -/
def exchange {T : C₁ × C₂ ⥤ B} {T' : C₁' × C₂' ⥤ B'}
    (s : TotalSplitting (Functor.curry.obj T) K L E) {F : C₁ ⥤ C₁'} {F' : C₂ ⥤ C₂'} {G : B ⥤ B'}
    [F.Additive] [F'.Additive] [G.Additive] (κ : T ⋙ G ≅ F.prod F' ⋙ T') :
    TotalSplitting (Functor.curry.obj T') ((F.mapHomologicalComplex (up ℤ)).obj K)
      ((F'.mapHomologicalComplex (up ℤ)).obj L) ((G.mapHomologicalComplex (up ℤ)).obj E) :=
  (s.map G).congr (fun p q => κ.app (K.X p, L.X q))
    (fun p q => (κ.hom.naturality
      ((K.d p (p + 1), 𝟙 (L.X q)) : (K.X p, L.X q) ⟶ (K.X (p + 1), L.X q))).trans
        (congrArg (fun f => κ.hom.app (K.X p, L.X q) ≫ T'.map ((F.map (K.d p (p + 1)), f) :
          (F.obj (K.X p), F'.obj (L.X q)) ⟶ (F.obj (K.X (p + 1)), F'.obj (L.X q)))) (F'.map_id _)))
    fun p q => (κ.hom.naturality
      ((𝟙 (K.X p), L.d q (q + 1)) : (K.X p, L.X q) ⟶ (K.X p, L.X (q + 1)))).trans
        (congrArg (fun f => κ.hom.app (K.X p, L.X q) ≫ T'.map ((f, F'.map (L.d q (q + 1))) :
          (F.obj (K.X p), F'.obj (L.X q)) ⟶ (F.obj (K.X p), F'.obj (L.X (q + 1))))) (F.map_id _))

end Exchange

section Single

variable [HasZeroObject C₂] (P : C₁ ⥤ C₂ ⥤ B) (K : CochainComplex C₁ ℤ) (N : C₂)
  [(P.flip.obj N).Additive]

/-- A term paired with an object in degree zero. -/
def pairSingleIso {p q n : ℤ} (h : p + q = n) (hq : q = 0) :
    (P.obj (K.X p)).obj (((single C₂ (up ℤ) 0).obj N).X q) ≅
      (((P.flip.obj N).mapHomologicalComplex (up ℤ)).obj K).X n :=
  (P.obj (K.X p)).mapIso (singleObjXIsoOfEq (up ℤ) 0 N q hq) ≪≫
    (P.flip.obj N).mapIso (K.XIsoOfEq (by omega))

theorem pairSingleIso_hom_d (n : ℤ) :
    (pairSingleIso P K N (add_zero n) rfl).hom ≫
        (((P.flip.obj N).mapHomologicalComplex (up ℤ)).obj K).d n (n + 1) =
      (P.map (K.d n (n + 1))).app _ ≫ (pairSingleIso P K N (add_zero (n + 1)) rfl).hom := by
  have e (m : ℤ) : (pairSingleIso P K N (add_zero m) rfl).hom =
      (P.obj (K.X m)).map (singleObjXIsoOfEq (up ℤ) 0 N 0 rfl).hom :=
    (congrArg (_ ≫ ·) ((P.flip.obj N).map_id (K.X m))).trans (Category.comp_id _)
  rw [e, e]
  exact (P.map (K.d n (n + 1))).naturality (singleObjXIsoOfEq (up ℤ) 0 N 0 rfl).hom

variable [∀ M, (P.obj M).Additive]

/-- The pairs of a complex with an object in degree zero are a total complex. -/
def pairSingle : TotalSplitting P K ((single C₂ (up ℤ) 0).obj N)
    (((P.flip.obj N).mapHomologicalComplex (up ℤ)).obj K) where
  ι {p q n} h := if hq : q = 0 then (pairSingleIso P K N h hq).hom else 0
  π {p q n} h := if hq : q = 0 then (pairSingleIso P K N h hq).inv else 0
  ι_π {p q n} h := by
    by_cases hq : q = 0
    · rw [dif_pos hq, dif_pos hq]
      exact Iso.hom_inv_id _
    · exact ((P.obj (K.X p)).map_isZero (isZero_single_obj_X (up ℤ) 0 N q hq)).eq_of_src _ _
  ι_π_of_ne {p q p' q' n} h h' hp := by
    by_cases hq : q = 0
    · rw [dif_neg (show q' ≠ 0 by omega), comp_zero]
    · rw [dif_neg hq, zero_comp]
  support n := {n}
  sum_π_ι n := by
    rw [Finset.sum_singleton, dif_pos (sub_self n), dif_pos (sub_self n)]
    exact Iso.inv_hom_id _
  ι_d {p q n} h := by
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n := by omega
      rw [dif_pos rfl, dif_pos rfl, dif_neg (show ¬ (0 : ℤ) + 1 = 0 by omega), comp_zero, smul_zero,
        add_zero]
      exact pairSingleIso_hom_d P K N p
    · exact ((P.obj (K.X p)).map_isZero (isZero_single_obj_X (up ℤ) 0 N q hq)).eq_of_src _ _

variable {P K N} in
/-- A total complex with an object in degree zero is formed in each degree. -/
def isoOfSingle [P.Additive] {E : CochainComplex B ℤ}
    (s : TotalSplitting P K ((single C₂ (up ℤ) 0).obj N) E)
    [HasMapBifunctor K ((single C₂ (up ℤ) 0).obj N) P (up ℤ)] :
    E ≅ ((P.flip.obj N).mapHomologicalComplex (up ℤ)).obj K :=
  s.iso.symm ≪≫ (pairSingle P K N).iso

end Single

end TotalSplitting

end CochainComplex
