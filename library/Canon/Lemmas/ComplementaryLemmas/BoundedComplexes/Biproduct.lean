/-
The terms of the composite of two bounded complexes are biproducts.
-/
import Canon.Lemmas.ComplementaryLemmas.BoundedComplexes.Summands

/-!
# The terms of the composite of two complexes are biproducts

The composite of two bounded complexes `K` and `L` of 1-morphisms is in degree `n` the biproduct of
the composites of `K^i` and `L^j` with `i + j = n`.  The entries of its differential are those of
the differentials of `K` and of `L`, the latter with the sign `(-1)^i`, and a pair of chain maps
acts diagonally.
-/

open CategoryTheory Limits HomologicalComplex Bicategory FoamCat

noncomputable section

universe w v u

namespace ComplementaryLemmas.BoundedComplexes

/-- A bicone is a biproduct if the identity of its point is the sum of finitely many of the
projections followed by the inclusions. -/
def isBilimitOfSum {C J : Type*} [Category C] [Preadditive C] {F : J → C} (b : Bicone F)
    (T : Finset J) (total : ∑ j ∈ T, b.π j ≫ b.ι j = 𝟙 b.pt) : b.IsBilimit :=
  have h : ∀ j ∉ T, IsZero (F j) := fun j hj => by
    rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self b, ← Category.comp_id (b.ι j), ← total,
      Preadditive.comp_sum, Finset.sum_eq_zero fun i hi => ?_, zero_comp]
    rw [bicone_ι_π_ne_assoc b (by rintro rfl; exact hj hi), zero_comp]
  { isLimit :=
      { lift := fun s => ∑ j ∈ T, s.π.app ⟨j⟩ ≫ b.ι j
        fac := fun s ⟨j⟩ => by
          by_cases hj : j ∈ T
          · change (∑ i ∈ T, s.π.app ⟨i⟩ ≫ b.ι i) ≫ b.π j = s.π.app ⟨j⟩
            rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj fun i _ hi => ?_]
            · rw [Category.assoc, bicone_ι_π_self b]
              exact Category.comp_id _
            · rw [Category.assoc, bicone_ι_π_ne b hi, comp_zero]
          · exact (h j hj).eq_of_tgt _ _
        uniq := fun s m hm => by
          refine (Category.comp_id m).symm.trans ((congrArg (m ≫ ·) total.symm).trans
            ((Preadditive.comp_sum T m _).trans ?_))
          exact Finset.sum_congr rfl fun j _ =>
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.ι j) (hm ⟨j⟩)) }
    isColimit :=
      { desc := fun s => ∑ j ∈ T, b.π j ≫ s.ι.app ⟨j⟩
        fac := fun s ⟨j⟩ => by
          by_cases hj : j ∈ T
          · change b.ι j ≫ (∑ i ∈ T, b.π i ≫ s.ι.app ⟨i⟩) = s.ι.app ⟨j⟩
            rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem j hj fun i _ hi => ?_]
            · rw [← Category.assoc, bicone_ι_π_self b, Category.id_comp]
            · rw [← Category.assoc, bicone_ι_π_ne b hi.symm, zero_comp]
          · exact (h j hj).eq_of_src _ _
        uniq := fun s m hm => by
          refine (Category.id_comp m).symm.trans ((congrArg (· ≫ m) total.symm).trans
            ((Preadditive.sum_comp T _ m).trans ?_))
          exact Finset.sum_congr rfl fun j _ =>
            (Category.assoc _ _ _).trans (congrArg (b.π j ≫ ·) (hm ⟨j⟩)) } }

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
  (K : BoundedHomComplex a b) (L : BoundedHomComplex b c)

/-- The inclusions and projections of the summands of a term of the composite. -/
def bicone (n : ℤ) : Bicone fun i : {i : ℤ × ℤ // i.1 + i.2 = n} => K.1.X i.1.1 ≫ L.1.X i.1.2 where
  pt := (hcompComplex K L).1.X n
  ι i := hcompComplexι K L i.1.1 i.1.2 n i.2
  π i := proj K L i.1.1 i.1.2 n i.2
  ι_π i i' := by
    by_cases h : i = i'
    · subst h
      rw [dif_pos rfl]
      exact ι_proj _ _ _ _
    · rw [dif_neg h]
      exact ι_proj_of_ne i.2 i'.2 fun h₁ => h (Subtype.ext (Prod.ext h₁ (by omega)))

/-- A term of the composite is the biproduct of its summands. -/
def isBilimit (n : ℤ) : (bicone K L n).IsBilimit :=
  isBilimitOfSum _ (K.2.toFinset.map ⟨fun i => ⟨(i, n - i), by omega⟩, fun i i' h =>
    congrArg (fun p => p.1.1) h⟩) ((Finset.sum_map _ _ _).trans (sum_proj_ι n))

variable {K L}

/-- The entries of the differential of the composite in which the degree of `K` changes. -/
theorem ι_d_proj_left (i j i' n n' : ℤ) (h : i + j = n) (hi : i + 1 = i') (hn : n + 1 = n') :
    hcompComplexι K L i j n h ≫ (hcompComplex K L).1.d n n' ≫ proj K L i' j n' (by omega) =
      K.1.d i i' ▷ L.1.X j := by
  rw [← Category.assoc, hcompComplexι_d i j n i' (j + 1) n' h hi rfl hn, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc, ι_proj,
    ι_proj_of_ne _ _ (by omega), Category.comp_id, comp_zero, smul_zero, add_zero]

/-- The entries of the differential of the composite in which the degree of `L` changes. -/
theorem ι_d_proj_right (i j j' n n' : ℤ) (h : i + j = n) (hj : j + 1 = j') (hn : n + 1 = n') :
    hcompComplexι K L i j n h ≫ (hcompComplex K L).1.d n n' ≫ proj K L i j' n' (by omega) =
      i.negOnePow • K.1.X i ◁ L.1.d j j' := by
  rw [← Category.assoc, hcompComplexι_d i j n (i + 1) j' n' h rfl hj hn, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc, ι_proj,
    ι_proj_of_ne _ _ (by omega), Category.comp_id, comp_zero, zero_add]

/-- The other entries of the differential of the composite are zero. -/
theorem ι_d_proj_of_ne (i j s t n n' : ℤ) (h : i + j = n) (hn : n + 1 = n') (hst : s + t = n')
    (hs : s ≠ i + 1) (hs' : s ≠ i) :
    hcompComplexι K L i j n h ≫ (hcompComplex K L).1.d n n' ≫ proj K L s t n' hst = 0 := by
  rw [← Category.assoc, hcompComplexι_d i j n (i + 1) (j + 1) n' h rfl rfl hn, Preadditive.add_comp,
    Linear.units_smul_comp, Category.assoc, Category.assoc, ι_proj_of_ne _ _ hs.symm,
    ι_proj_of_ne _ _ hs'.symm, comp_zero, comp_zero, smul_zero, add_zero]

section Maps

variable {K' : BoundedHomComplex a b} {L' : BoundedHomComplex b c}

/-- A chain map of the first complex acts on each summand by its component. -/
theorem ι_map_id_proj (f : K.1 ⟶ K'.1) (i j n : ℤ) (h : i + j = n) :
    hcompComplexι K L i j n h ≫ (hcompComplexMap f (𝟙 L.1)).f n ≫ proj K' L i j n h =
      f.f i ▷ L.1.X j := by
  rw [ι_map_assoc, ι_proj, id_f, Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- A chain map of the second complex acts on each summand by its component. -/
theorem ι_id_map_proj (g : L.1 ⟶ L'.1) (i j n : ℤ) (h : i + j = n) :
    hcompComplexι K L i j n h ≫ (hcompComplexMap (𝟙 K.1) g).f n ≫ proj K L' i j n h =
      K.1.X i ◁ g.f j := by
  rw [ι_map_assoc, ι_proj, id_f, Bicategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- A pair of chain maps does not mix the summands. -/
theorem ι_map_proj_of_ne (f : K.1 ⟶ K'.1) (g : L.1 ⟶ L'.1) {i j s t n : ℤ} (h : i + j = n)
    (hst : s + t = n) (hs : i ≠ s) :
    hcompComplexι K L i j n h ≫ (hcompComplexMap f g).f n ≫ proj K' L' s t n hst = 0 := by
  rw [ι_map_assoc, ι_proj_of_ne _ _ hs, comp_zero, comp_zero]

end Maps

end ComplementaryLemmas.BoundedComplexes
