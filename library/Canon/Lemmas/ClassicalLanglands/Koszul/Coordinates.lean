import Canon.Lemmas.ClassicalLanglands.Koszul.Snoc
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.Fintype.Powerset

/-!
# The Koszul complex in coordinates

The iterated cone of commuting endomorphisms `fᵢ` of an object `N`, placed in degree zero, is in
degree `m` the sum of copies of `N` indexed by the subsets `s` of `Fin n` with `m + n` elements.
Its differential has components `±fᵢ` from `s` to `insert i s`, the sign counting the elements of
`s` below `i`. For the covariant derivatives along a commuting frame this is the de Rham complex
on increasing tuples, with the top forms in degree zero.

## Main results

* `CochainComplex.koszulProj`, `CochainComplex.koszulIncl`: the coordinates.
* `CochainComplex.koszul_d_proj`: the differential in coordinates.
* `CochainComplex.sum_koszulProj_incl`, `CochainComplex.koszulIncl_proj`: they form a biproduct.
-/

noncomputable section

open CategoryTheory Limits

universe v u

namespace Finset

variable {n : ℕ}

/-- The subset of `Fin n` below the last element of a subset of `Fin (n + 1)`. -/
def initFin (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => i.castSucc ∈ s

@[simp]
theorem mem_initFin {s : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ s.initFin ↔ i.castSucc ∈ s := by
  simp [initFin]

/-- A subset of `Fin (n + 1)` is a subset of `Fin n` and possibly the last element. -/
def finSuccEquiv : Finset (Fin (n + 1)) ≃ Bool × Finset (Fin n) where
  toFun s := (decide (Fin.last n ∈ s), s.initFin)
  invFun x := if x.1 then insert (Fin.last n) (x.2.map Fin.castSuccEmb) else x.2.map Fin.castSuccEmb
  left_inv s := by
    ext j
    induction j using Fin.lastCases <;> by_cases h : Fin.last n ∈ s <;> simp [h]
  right_inv x := by
    obtain ⟨_ | _, t⟩ := x <;> simp [initFin]

end Finset

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  {N N' : C}

/-- An object placed in degree zero. -/
abbrev inDegreeZero (N : C) : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj N

/-- An endomorphism placed in degree zero. -/
abbrev endInDegreeZero {n : ℕ} (f : Fin n → (N ⟶ N)) (i : Fin n) :
    inDegreeZero N ⟶ inDegreeZero N :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map (f i)

/-- The Koszul complex of commuting endomorphisms of an object. -/
abbrev koszulComplex (n : ℕ) (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) :
    CochainComplex C ℤ :=
  iteratedCone n (inDegreeZero N) (endInDegreeZero f) fun i j => by
    simp only [endInDegreeZero, ← Functor.map_comp, h i j]

/-- An equivariant map induces a map of Koszul complexes. -/
abbrev koszulMap {n : ℕ} {f : Fin n → (N ⟶ N)} {f' : Fin n → (N' ⟶ N')}
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : N ⟶ N')
    (ha : ∀ i, f i ≫ a = a ≫ f' i) : koszulComplex n f h ⟶ koszulComplex n f' h' :=
  iteratedConeMap n _ _ _ _ ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map a) fun i => by
    simp only [endInDegreeZero, ← Functor.map_comp, ha i]

variable {n : ℕ} (f : Fin (n + 1) → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)

/-- The endomorphism of the Koszul complex of the first `n` induced by the last. -/
abbrev lastKoszulMap : koszulComplex n (fun i => f i.castSucc) (fun _ _ => h _ _) ⟶
    koszulComplex n (fun i => f i.castSucc) fun _ _ => h _ _ :=
  koszulMap _ _ (f (Fin.last n)) fun _ => h _ _

/-- The recursion of Koszul complexes. -/
def koszulSnocIso : koszulComplex (n + 1) f h ≅ mappingCone (lastKoszulMap f h) :=
  iteratedConeSnocIso n (endInDegreeZero f) _

variable {f h}

/-- The object, from a degree of its complex. -/
def degreeZeroProj (N : C) (m : ℤ) : (inDegreeZero N).X m ⟶ N :=
  if hm : m = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N m hm).hom else 0

/-- The object, into a degree of its complex. -/
def degreeZeroIncl (N : C) (m : ℤ) : N ⟶ (inDegreeZero N).X m :=
  if hm : m = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N m hm).inv else 0

omit [HasBinaryBiproducts C] in
/-- The projection to the object is natural. -/
theorem degreeZeroProj_map (a : N ⟶ N') (m : ℤ) :
    ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map a).f m ≫ degreeZeroProj N' m =
      degreeZeroProj N m ≫ a := by
  by_cases hm : m = 0
  · subst hm
    simp [degreeZeroProj, HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf]
  · simp [degreeZeroProj, hm]

omit [HasBinaryBiproducts C] in
/-- A complex in degree zero is its object. -/
theorem degreeZeroProj_incl (N : C) (m : ℤ) :
    degreeZeroProj N m ≫ degreeZeroIncl N m = 𝟙 _ := by
  by_cases hm : m = 0
  · simp [degreeZeroProj, degreeZeroIncl, hm]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N m hm).eq_of_src _ _

omit [HasBinaryBiproducts C] in
/-- The object is the degree zero of its complex. -/
theorem degreeZeroIncl_proj (N : C) : degreeZeroIncl N 0 ≫ degreeZeroProj N 0 = 𝟙 N := by
  simp [degreeZeroProj, degreeZeroIncl]

omit [HasBinaryBiproducts C] in
/-- The differential of a complex in degree zero vanishes. -/
theorem d_degreeZeroProj (N : C) (m : ℤ) :
    (inDegreeZero N).d m (m + 1) ≫ degreeZeroProj N (m + 1) = 0 := by
  simp

/-- The coordinate of index `s`. -/
def koszulProj : ∀ (n : ℕ) (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) (m : ℤ),
    Finset (Fin n) → ((koszulComplex n f h).X m ⟶ N)
  | 0, _, _, m, _ => degreeZeroProj N m
  | n + 1, f, h, m, s => (koszulSnocIso f h).hom.f m ≫
      if Fin.last n ∈ s then (mappingCone.snd (lastKoszulMap f h)).v m m (add_zero m) ≫
          koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) m s.initFin
      else ((-1 : ℤ) ^ s.card) • ((mappingCone.fst (lastKoszulMap f h)).1.v m (m + 1) rfl ≫
          koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) (m + 1) s.initFin)

/-- The inclusion of index `s`. -/
def koszulIncl : ∀ (n : ℕ) (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i) (m : ℤ),
    Finset (Fin n) → (N ⟶ (koszulComplex n f h).X m)
  | 0, _, _, m, _ => degreeZeroIncl N m
  | n + 1, f, h, m, s =>
      (if Fin.last n ∈ s then koszulIncl n (fun i => f i.castSucc) (fun _ _ => h _ _) m s.initFin ≫
          (mappingCone.inr _).f m
      else ((-1 : ℤ) ^ s.card) • (koszulIncl n (fun i => f i.castSucc) (fun _ _ => h _ _)
          (m + 1) s.initFin ≫ (mappingCone.inl _).v (m + 1) m (by omega))) ≫
        (koszulSnocIso f h).inv.f m

/-- Maps of Koszul complexes act coordinatewise. -/
theorem koszulMap_proj : ∀ (n : ℕ) (f : Fin n → (N ⟶ N)) (f' : Fin n → (N' ⟶ N'))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (a : N ⟶ N')
    (ha : ∀ i, f i ≫ a = a ≫ f' i) (m : ℤ) (s : Finset (Fin n)),
    (koszulMap h h' a ha).f m ≫ koszulProj n f' h' m s = koszulProj n f h m s ≫ a
  | 0, _, _, _, _, a, _, m, _ => degreeZeroProj_map a m
  | n + 1, f, f', h, h', a, ha, m, s => by
    have hsnoc : (koszulMap h h' a ha).f m ≫ (koszulSnocIso f' h').hom.f m =
        (koszulSnocIso f h).hom.f m ≫ (mappingCone.map (lastKoszulMap f h) (lastKoszulMap f' h')
          (koszulMap _ _ a fun _ => ha _) (koszulMap _ _ a fun _ => ha _)
          (by simp only [lastKoszulMap, koszulMap, ← iteratedConeMap_comp, ← Functor.map_comp,
            ha (Fin.last n)])).f m :=
      HomologicalComplex.congr_hom (iteratedConeMap_snocIso n _ _ _ _ _ _) m
    simp only [koszulProj, reassoc_of% hsnoc, Category.assoc]
    congr 1
    by_cases hs : Fin.last n ∈ s
    · simp only [hs, if_true, Category.assoc]
      rw [← koszulMap_proj n _ _ (fun _ _ => h _ _) (fun _ _ => h' _ _) a (fun _ => ha _)]
      simp [mappingCone.map, mappingCone.ext_from_iff _ (m + 1) m rfl]
    · simp only [hs, if_false, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
      rw [← koszulMap_proj n _ _ (fun _ _ => h _ _) (fun _ _ => h' _ _) a (fun _ => ha _)]
      congr 1
      simp [mappingCone.map, mappingCone.ext_from_iff _ (m + 1) m rfl]

/-- The sign of inserting `i` into a subset, read on the bigger subset. -/
def koszulSign {n : ℕ} (t : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1) ^ (t.filter (· < i)).card

/-- The differential of the Koszul complex in coordinates. -/
theorem koszul_d_proj : ∀ (n : ℕ) (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (m : ℤ) (t : Finset (Fin n)),
    (koszulComplex n f h).d m (m + 1) ≫ koszulProj n f h (m + 1) t =
      ∑ i ∈ t, koszulSign t i • (koszulProj n f h m (t.erase i) ≫ f i)
  | 0, _, _, m, t => by
    rw [Subsingleton.elim t ∅, Finset.sum_empty]
    exact d_degreeZeroProj N m
  | n + 1, f, h, m, t => by
    have hpush := koszulMap_proj n (fun i => f i.castSucc) (fun i => f i.castSucc)
      (fun _ _ => h _ _) (fun _ _ => h _ _) (f (Fin.last n)) (fun _ => h _ _)
    have hd := fun p => koszul_d_proj n (fun i => f i.castSucc) (fun _ _ => h _ _) p
    suffices key : (mappingCone (lastKoszulMap f h)).d m (m + 1) ≫
        (if Fin.last n ∈ t then
            (mappingCone.snd (lastKoszulMap f h)).v (m + 1) (m + 1) (add_zero _) ≫
              koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) (m + 1) t.initFin
          else ((-1 : ℤ) ^ t.card) •
            ((mappingCone.fst (lastKoszulMap f h)).1.v (m + 1) (m + 1 + 1) rfl ≫
              koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) (m + 1 + 1) t.initFin)) =
        ∑ i ∈ t, koszulSign t i •
          ((if Fin.last n ∈ t.erase i then
              (mappingCone.snd (lastKoszulMap f h)).v m m (add_zero _) ≫
                koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) m (t.erase i).initFin
            else ((-1 : ℤ) ^ (t.erase i).card) •
              ((mappingCone.fst (lastKoszulMap f h)).1.v m (m + 1) rfl ≫
                koszulProj n (fun i => f i.castSucc) (fun _ _ => h _ _) (m + 1)
                  (t.erase i).initFin)) ≫ f i) by
      simp only [koszulProj]
      rw [← HomologicalComplex.Hom.comm_assoc, key, Preadditive.comp_sum]
      simp only [Preadditive.comp_zsmul, Category.assoc]
    have hinit : ∀ i : Fin n, (t.erase i.castSucc).initFin = t.initFin.erase i := fun i => by
      ext j; simp
    have hsign : ∀ i : Fin n, koszulSign t i.castSucc = koszulSign t.initFin i := fun i => by
      refine congrArg ((-1 : ℤ) ^ ·) ?_
      rw [← Finset.card_map Fin.castSuccEmb (s := t.initFin.filter _)]
      refine congrArg Finset.card ?_
      ext j
      induction j using Fin.lastCases with
      | last => simp [not_lt.2 (Fin.le_last _)]
      | cast j => simp
    have hnl : ∀ i : Fin n, (Fin.last n = i.castSucc) = False := fun i =>
      eq_false (Fin.castSucc_lt_last i).ne'
    by_cases hl : Fin.last n ∈ t
    · have ht : t = insert (Fin.last n) (t.initFin.map Fin.castSuccEmb) := by
        ext j; induction j using Fin.lastCases <;> simp [hl]
      have hne : Fin.last n ∉ t.initFin.map Fin.castSuccEmb := by simp
      have hsum : ∀ g : Fin (n + 1) → ((mappingCone (lastKoszulMap f h)).X m ⟶ N),
          ∑ i ∈ t, g i = g (Fin.last n) + ∑ i ∈ t.initFin, g i.castSucc := fun g => by
        conv_lhs => rw [ht]
        rw [Finset.sum_insert hne, Finset.sum_map]
        rfl
      have hcard : koszulSign t (Fin.last n) = (-1) ^ t.initFin.card := by
        refine congrArg ((-1 : ℤ) ^ ·) ?_
        rw [← Finset.card_map Fin.castSuccEmb (s := t.initFin)]
        refine congrArg Finset.card ?_
        ext j
        induction j using Fin.lastCases <;> simp [Fin.castSucc_lt_last]
      have hlast : (t.erase (Fin.last n)).initFin = t.initFin := by ext j; simp
      have hclast : (t.erase (Fin.last n)).card = t.initFin.card := by
        conv_lhs => rw [ht, Finset.erase_insert hne, Finset.card_map]
      rw [hsum]
      simp only [hl, if_true, mappingCone.d_snd_v_assoc _ m (m + 1) rfl, Preadditive.add_comp,
        Category.assoc, hpush, hd]
      simp [Preadditive.comp_sum, hinit, hsign, hl, hlast, hclast, hcard, hnl, smul_smul,
        ← mul_pow]
    · have ht : t = t.initFin.map Fin.castSuccEmb := by
        ext j; induction j using Fin.lastCases <;> simp [hl]
      have hsum : ∀ g : Fin (n + 1) → ((mappingCone (lastKoszulMap f h)).X m ⟶ N),
          ∑ i ∈ t, g i = ∑ i ∈ t.initFin, g i.castSucc := fun g => by
        conv_lhs => rw [ht]
        rw [Finset.sum_map]
        rfl
      rw [hsum]
      simp only [hl, if_false, Preadditive.comp_zsmul,
        mappingCone.d_fst_v_assoc _ m (m + 1) (m + 1 + 1) rfl rfl, Preadditive.neg_comp,
        Category.assoc, hd, Preadditive.comp_sum, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i.castSucc ∈ t := Finset.mem_initFin.1 hi
      have hc : t.card = (t.erase i.castSucc).card + 1 := (Finset.card_erase_add_one hi').symm
      have hne : Fin.last n ∉ t.erase i.castSucc := fun h' => hl (Finset.mem_of_mem_erase h')
      simp [hinit, hsign, hne, hc, smul_smul, pow_succ, mul_comm]

/-- The coordinates of a Koszul complex add up to the identity. -/
theorem sum_koszulProj_incl : ∀ (n : ℕ) (f : Fin n → (N ⟶ N))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (m : ℤ),
    ∑ s, koszulProj n f h m s ≫ koszulIncl n f h m s = 𝟙 _
  | 0, _, _, m => by
    rw [Fintype.sum_unique]
    exact degreeZeroProj_incl N m
  | n + 1, f, h, m => by
    have hd := sum_koszulProj_incl n (fun i => f i.castSucc) fun _ _ => h _ _
    rw [← Equiv.sum_comp Finset.finSuccEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have ht : ∀ (b : Bool) (t : Finset (Fin n)),
        (Finset.finSuccEquiv.symm (b, t)).initFin = t ∧
          (Fin.last n ∈ Finset.finSuccEquiv.symm (b, t) ↔ b = true) := fun b t => by
      have e := Finset.finSuccEquiv.apply_symm_apply (b, t)
      refine ⟨congrArg Prod.snd e, ?_⟩
      rw [← decide_eq_true_iff (p := Fin.last n ∈ _)]
      exact iff_of_eq (congrArg (fun x : Bool × Finset (Fin n) => x.1 = true) e)
    simp only [koszulProj, koszulIncl, ht, if_true, Bool.false_eq_true, if_false, Category.assoc,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]
    simp only [← Preadditive.comp_sum]
    rw [← Preadditive.comp_add]
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← Preadditive.add_comp]
    simp only [Category.assoc]
    simp [hd,
      add_comm ((mappingCone.snd _).v m m _ ≫ _), mappingCone.id_X _ m (m + 1) rfl,
      ← HomologicalComplex.comp_f, Iso.hom_inv_id]

/-- The coordinates of the inclusions. -/
theorem koszulIncl_proj : ∀ (n : ℕ) (f : Fin n → (N ⟶ N)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (m : ℤ) (s s' : Finset (Fin n)), (s.card : ℤ) = m + n →
    koszulIncl n f h m s ≫ koszulProj n f h m s' = if s = s' then 𝟙 N else 0
  | 0, _, _, m, s, s', hs => by
    have hm : m = 0 := by simpa [Subsingleton.elim s ∅] using hs.symm
    subst hm
    rw [if_pos (Subsingleton.elim s s')]
    exact degreeZeroIncl_proj N
  | n + 1, f, h, m, s, s', hs => by
    have hd := koszulIncl_proj n (fun i => f i.castSucc) fun _ _ => h _ _
    have hc : s.card = s.initFin.card + if Fin.last n ∈ s then 1 else 0 := by
      obtain ⟨⟨b, t⟩, rfl⟩ := Finset.finSuccEquiv.symm.surjective s
      cases b <;> simp [Finset.finSuccEquiv, Finset.initFin]
    have he : s = s' ↔ (Fin.last n ∈ s ↔ Fin.last n ∈ s') ∧ s.initFin = s'.initFin := by
      rw [← Finset.finSuccEquiv.injective.eq_iff]
      simp [Finset.finSuccEquiv, decide_eq_decide]
    simp only [koszulProj, koszulIncl, Category.assoc,
      ← HomologicalComplex.comp_f_assoc, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
    by_cases hl : Fin.last n ∈ s <;> by_cases hl' : Fin.last n ∈ s' <;>
      simp only [hl, hl', if_true, if_false, Category.assoc, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, mappingCone.inl_v_fst_v_assoc, mappingCone.inl_v_snd_v_assoc,
        mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero,
        smul_zero]
    · rw [hd m _ _ (by rw [hc, if_pos hl] at hs; push_cast at hs ⊢; omega)]
      simp [he, hl, hl']
    · simp [he, hl, hl']
    · simp [he, hl, hl']
    · rw [hd (m + 1) _ _ (by rw [hc, if_neg hl] at hs; push_cast at hs ⊢; omega)]
      by_cases e : s.initFin = s'.initFin
      · have : s = s' := he.2 ⟨by simp [hl, hl'], e⟩
        subst this
        simp [smul_smul, ← mul_pow]
      · simp [he, e]

end CochainComplex

end
