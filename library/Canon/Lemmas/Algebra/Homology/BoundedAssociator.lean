import Canon.Lemmas.Algebra.Homology.TotalSplitting
import Mathlib.Algebra.Homology.BifunctorAssociator
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Data.Int.Interval

/-!
# Associativity of bifunctors on complexes bounded above

An additive functor preserves a coproduct of objects almost all of which are zero. So an associator
of additive bifunctors gives one of total complexes bounded above. A functor of pairs of objects of
a derived category that is given by such total complexes is associative as well.

## Main results

* `CategoryTheory.Functor.preservesColimit_discrete_of_finite`
* `CochainComplex.mapBifunctorAssociatorOfBoundedAbove`
* `DerivedCategory.nonempty_assoc_of_totalSplitting`
-/

noncomputable section

universe w

open CategoryTheory Limits ComplexShape

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] (F : C ⥤ D)
  [F.Additive] {ι : Type*} {f : ι → C}

/-- **An additive functor preserves a coproduct of objects almost all of which are zero.** -/
theorem preservesColimit_discrete_of_finite (h : {i | ¬ IsZero (f i)}.Finite) :
    PreservesColimit (Discrete.functor f) F := by
  classical
  have h' (i : ι) (hi : i ∉ h.toFinset) : IsZero (f i) := by simpa using hi
  refine ⟨fun {c} hc => ?_⟩
  let inj (i : ι) : f i ⟶ c.pt := c.ι.app ⟨i⟩
  let proj (i : ι) : c.pt ⟶ f i :=
    hc.desc (Cofan.mk (f i) fun j => if e : j = i then eqToHom (congrArg f e) else 0)
  have hproj (i j : ι) : inj j ≫ proj i = if e : j = i then eqToHom (congrArg f e) else 0 :=
    hc.fac _ ⟨j⟩
  have hid : ∑ i ∈ h.toFinset, proj i ≫ inj i = 𝟙 c.pt := hc.hom_ext fun ⟨j⟩ => by
    change inj j ≫ _ = inj j ≫ 𝟙 _
    by_cases hj : j ∈ h.toFinset
    · rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun i _ hi => by
        rw [← Category.assoc, hproj, dif_neg hi.symm, zero_comp]) fun h => (h hj).elim,
        ← Category.assoc, hproj, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact (h' j hj).eq_of_src _ _
  refine ⟨⟨fun t => ∑ i ∈ h.toFinset, F.map (proj i) ≫ t.ι.app ⟨i⟩, fun t ⟨j⟩ => ?_,
    fun t m hm => ?_⟩⟩
  · change F.map (inj j) ≫ _ = t.ι.app ⟨j⟩
    by_cases hj : j ∈ h.toFinset
    · rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun i _ hi => by
        rw [← Category.assoc, ← F.map_comp, hproj, dif_neg hi.symm, F.map_zero, zero_comp])
        fun h => (h hj).elim, ← Category.assoc, ← F.map_comp, hproj, dif_pos rfl, eqToHom_refl,
        F.map_id, Category.id_comp]
    · exact (F.map_isZero (h' j hj)).eq_of_src _ _
  · have e : F.map (∑ i ∈ h.toFinset, proj i ≫ inj i) ≫ m = m := by
      rw [hid, F.map_id]
      exact Category.id_comp m
    rw [← e, F.map_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [F.map_comp, Category.assoc]
      exact congrArg (F.map (proj i) ≫ ·) (hm ⟨i⟩)

end CategoryTheory.Functor

namespace CochainComplex

open HomologicalComplex

variable {C₁ C₂ C₃ C₁₂ C₂₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₁₂] [Category* C₂₃] [Category* C₄] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]

section Pairs

variable (F : C₁ ⥤ C₂ ⥤ C₁₂) [F.Additive] [∀ M, (F.obj M).Additive] (K : CochainComplex C₁ ℤ)
  (L : CochainComplex C₂ ℤ) {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
  (hL : ∀ q, b' < q → IsZero (L.X q))

include hK hL in
/-- A pair of terms is zero if one of them is. -/
theorem isZero_pair {p q : ℤ} (h : b < p ∨ b' < q) : IsZero ((F.obj (K.X p)).obj (L.X q)) := by
  rcases h with h | h
  · rw [IsZero.iff_id_eq_zero, ← NatTrans.id_app, ← F.map_id,
      (hK p h).eq_of_src (𝟙 (K.X p)) 0, F.map_zero]
    rfl
  · exact (F.obj (K.X p)).map_isZero (hL q h)

include hK hL in
/-- Two complexes bounded above have finitely many pairs of terms in each degree. -/
theorem finite_not_isZero_pair (n : ℤ) : {i : {i : ℤ × ℤ | i.1 + i.2 = n} |
    ¬ IsZero ((F.obj (K.X i.1.1)).obj (L.X i.1.2))}.Finite := by
  refine Set.Finite.of_injOn (f := fun i => i.1.1) (t := Set.Icc (n - b') b)
    (fun ⟨⟨p, q⟩, h⟩ hi => ?_) (fun ⟨⟨p, q⟩, h⟩ _ ⟨⟨p', q'⟩, h'⟩ _ e => ?_) (Set.finite_Icc _ _)
  · change p + q = n at h
    change p ∈ _
    by_contra hp
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
    have hpq : b < p ∨ b' < q := by omega
    exact hi (isZero_pair F K L hK hL hpq)
  · change p + q = n at h
    change p' + q' = n at h'
    obtain rfl : p = p' := e
    obtain rfl : q = q' := by omega
    rfl

variable [HasMapBifunctor K L F (up ℤ)]

include hK hL in
/-- The total complex is bounded above. -/
theorem isZero_mapBifunctor_X (n : ℤ) (hn : b + b' < n) :
    IsZero ((mapBifunctor K L F (up ℤ)).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (mapBifunctor.hom_ext fun p q h => ?_)
  change p + q = n at h
  exact (isZero_pair F K L hK hL (by omega)).eq_of_src _ _

end Pairs

section Associator

variable {F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂} {G : C₁₂ ⥤ C₃ ⥤ C₄} {F : C₁ ⥤ C₂₃ ⥤ C₄} {G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃}
  [F₁₂.Additive] [∀ M, (F₁₂.obj M).Additive] [G.Additive] [∀ M, (G.obj M).Additive]
  [∀ M, (G.flip.obj M).Additive] [G₂₃.Additive] [∀ M, (G₂₃.obj M).Additive] [F.Additive]
  [∀ M, (F.obj M).Additive] (associator : bifunctorComp₁₂ F₁₂ G ≅ bifunctorComp₂₃ F G₂₃)
  (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ)
  [HasMapBifunctor K₁ K₂ F₁₂ (up ℤ)] [HasMapBifunctor K₂ K₃ G₂₃ (up ℤ)]
  [HasMapBifunctor (mapBifunctor K₁ K₂ F₁₂ (up ℤ)) K₃ G (up ℤ)]
  [HasMapBifunctor K₁ (mapBifunctor K₂ K₃ G₂₃ (up ℤ)) F (up ℤ)]

/-- **Bifunctors of complexes bounded above are associative.** -/
def mapBifunctorAssociatorOfBoundedAbove {b₁ b₂ b₃ : ℤ} (h₁ : ∀ p, b₁ < p → IsZero (K₁.X p))
    (h₂ : ∀ p, b₂ < p → IsZero (K₂.X p)) (h₃ : ∀ p, b₃ < p → IsZero (K₃.X p)) :
    mapBifunctor (mapBifunctor K₁ K₂ F₁₂ (up ℤ)) K₃ G (up ℤ) ≅
      mapBifunctor K₁ (mapBifunctor K₂ K₃ G₂₃ (up ℤ)) F (up ℤ) :=
  have : HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ (up ℤ) (up ℤ) := fun n i =>
    (G.flip.obj (K₃.X i)).preservesColimit_discrete_of_finite
      (finite_not_isZero_pair F₁₂ K₁ K₂ h₁ h₂ n)
  have : HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ) := fun i n =>
    (F.obj (K₁.X i)).preservesColimit_discrete_of_finite
      (finite_not_isZero_pair G₂₃ K₂ K₃ h₂ h₃ n)
  mapBifunctorAssociator associator K₁ K₂ K₃ (up ℤ) (up ℤ) (up ℤ)

end Associator

end CochainComplex

namespace DerivedCategory

/-- A functor of pairs is associative at objects isomorphic to ones at which it is. -/
theorem nonempty_assoc_of_iso {D : Type*} [Category* D] (T : D × D ⥤ D)
    {M N P K L J KL LJ A B : D} (eK : M ≅ K) (eL : N ≅ L) (eJ : P ≅ J) (e₁ : T.obj (K, L) ≅ KL)
    (e₂ : T.obj (L, J) ≅ LJ) (e₃ : T.obj (KL, J) ≅ A) (e₄ : T.obj (K, LJ) ≅ B) (e : A ≅ B) :
    Nonempty (T.obj (T.obj (M, N), P) ≅ T.obj (M, T.obj (N, P))) :=
  ⟨T.mapIso (Iso.prod (T.mapIso (Iso.prod eK eL) ≪≫ e₁) eJ) ≪≫ e₃ ≪≫ e ≪≫ e₄.symm ≪≫
    (T.mapIso (Iso.prod eK (T.mapIso (Iso.prod eL eJ) ≪≫ e₂))).symm⟩

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{w} A] (F : A ⥤ A ⥤ A)
  [F.Additive] [∀ M, (F.obj M).Additive] [∀ M, (F.flip.obj M).Additive]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- **A functor of pairs given by total complexes of an associative functor is associative** on
objects bounded above, if every such object comes from a complex of a class `Φ` and the total
complexes with one complex in `Φ` compute the functor. -/
theorem nonempty_assoc_of_totalSplitting (α : bifunctorComp₁₂ F F ≅ bifunctorComp₂₃ F F)
    (T : DerivedCategory A × DerivedCategory A ⥤ DerivedCategory A)
    (Φ : CochainComplex A ℤ → Prop)
    (hΦ : ∀ (M : DerivedCategory A) (b : ℤ) [M.IsLE b], ∃ K : CochainComplex A ℤ,
      (∀ p, b < p → IsZero (K.X p)) ∧ Φ K ∧ Nonempty (M ≅ Q.obj K))
    (hT : ∀ (K L : CochainComplex A ℤ) {b b' : ℤ}, (∀ p, b < p → IsZero (K.X p)) →
      (∀ p, b' < p → IsZero (L.X p)) → Φ K ∨ Φ L → ∃ E : CochainComplex A ℤ,
        Nonempty (CochainComplex.TotalSplitting F K L E) ∧
          Nonempty (T.obj (Q.obj K, Q.obj L) ≅ Q.obj E))
    (M N P : DerivedCategory A) (a b c : ℤ) [M.IsLE a] [N.IsLE b] [P.IsLE c] :
    Nonempty (T.obj (T.obj (M, N), P) ≅ T.obj (M, T.obj (N, P))) := by
  have hT' (K L : CochainComplex A ℤ) {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
      (hL : ∀ p, b' < p → IsZero (L.X p)) (h : Φ K ∨ Φ L) :
      Nonempty (T.obj (Q.obj K, Q.obj L) ≅
        Q.obj (HomologicalComplex.mapBifunctor K L F (up ℤ))) := by
    obtain ⟨E, ⟨s⟩, ⟨e⟩⟩ := hT K L hK hL h
    exact ⟨e ≪≫ Q.mapIso s.iso.symm⟩
  obtain ⟨K, hK, fK, ⟨eK⟩⟩ := hΦ M a
  obtain ⟨L, hL, fL, ⟨eL⟩⟩ := hΦ N b
  obtain ⟨J, hJ, fJ, ⟨eJ⟩⟩ := hΦ P c
  obtain ⟨e₁⟩ := hT' K L hK hL (Or.inl fK)
  obtain ⟨e₂⟩ := hT' L J hL hJ (Or.inl fL)
  obtain ⟨e₃⟩ := hT' _ J (CochainComplex.isZero_mapBifunctor_X F K L hK hL) hJ (Or.inr fJ)
  obtain ⟨e₄⟩ := hT' K _ hK (CochainComplex.isZero_mapBifunctor_X F L J hL hJ) (Or.inl fK)
  exact nonempty_assoc_of_iso T eK eL eJ e₁ e₂ e₃ e₄
    (Q.mapIso (CochainComplex.mapBifunctorAssociatorOfBoundedAbove α K L J hK hL hJ))

end DerivedCategory
