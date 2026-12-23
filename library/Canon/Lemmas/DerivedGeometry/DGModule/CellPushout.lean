import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping

/-!
# Pushouts along inclusions of cells

Let a map of generators `h` make `L` a cellular submodule of the semifree module `K`.  The
pushout of a map `f : L ⟶ M` along it is semifree: its generators are those of `M` and the
generators of `K` outside the image, with the differential of the latter pushed along `f`.  At
every level a map out of it is a pair of maps out of `M` and `K` that agree on `L`.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.cellPushout`, with `cellPushoutInl` and `cellPushoutInr`;
* `DerivedGeometry.DGModule.existsUnique_levelHom_cellPushout`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L K M : SemifreeModule A}
  (h : L.basis → K.basis) (hinj : Function.Injective h)
  (hdeg : ∀ i, K.degree (h i) = L.degree i)
  (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
  (f : L.toDGModule ⟶ M.toDGModule)

/-- The generators of the pushout. -/
abbrev CellPushoutBasis (_ : L.toDGModule ⟶ M.toDGModule) : Type u :=
  M.basis ⊕ {q : K.basis // q ∉ Set.range h}

open Classical in
/-- The image of a generator of `K` in the pushout. -/
noncomputable def cellPushoutValue (q : K.basis) : CellPushoutBasis h f →₀ A.carrier :=
  if hq : q ∈ Set.range h then
    Finsupp.mapDomain Sum.inl (show M.basis →₀ A.carrier from
      f.toLinearMap (L.gen hq.choose).val)
  else Finsupp.single (.inr ⟨q, hq⟩) 1

include hinj in
theorem cellPushoutValue_map (i : L.basis) :
    cellPushoutValue h f (h i) = Finsupp.mapDomain Sum.inl
      (show M.basis →₀ A.carrier from f.toLinearMap (L.gen i).val) := by
  have hq : h i ∈ Set.range h := ⟨i, rfl⟩
  rw [cellPushoutValue, dif_pos hq, hinj hq.choose_spec]

theorem cellPushoutValue_of_notMem (q : {q : K.basis // q ∉ Set.range h}) :
    cellPushoutValue h f q.1 = Finsupp.single (.inr q) 1 := by
  rw [cellPushoutValue, dif_neg q.2]

/-- The differential of a generator of the pushout. -/
noncomputable def cellPushoutDifferential :
    CellPushoutBasis h f → (CellPushoutBasis h f →₀ A.carrier) :=
  Sum.elim (fun j => Finsupp.mapDomain Sum.inl (M.differential j))
    fun q => Finsupp.linearCombination A.carrier (cellPushoutValue h f) (K.differential q.1)

/-- The degree of a generator of the pushout. -/
def cellPushoutDegree : CellPushoutBasis h f → ℤ :=
  Sum.elim M.degree fun q => K.degree q.1

include hinj hdeg in
theorem cellPushoutValue_mem (q : K.basis) (p : CellPushoutBasis h f) :
    cellPushoutValue h f q p ∈ A.deg (K.degree q - cellPushoutDegree h f p) := by
  classical
  by_cases hq : q ∈ Set.range h
  · obtain ⟨i, rfl⟩ := hq
    rw [cellPushoutValue_map h hinj]
    rcases p with j | p
    · rw [Finsupp.mapDomain_apply Sum.inl_injective, hdeg]
      exact f.map_mem (L.gen_mem i) j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact zero_mem _
  · rw [cellPushoutValue_of_notMem h f ⟨q, hq⟩, Finsupp.single_apply]
    split_ifs with e
    · subst e
      simpa [cellPushoutDegree] using SetLike.one_mem_graded A.deg
    · exact zero_mem _

include hinj in
theorem cellPushoutValue_inr_eq_zero (q : K.basis) (p : {q : K.basis // q ∉ Set.range h})
    (hne : cellPushoutValue h f q (.inr p) ≠ 0) : q = p.1 := by
  classical
  by_cases hq : q ∈ Set.range h
  · obtain ⟨i, rfl⟩ := hq
    rw [cellPushoutValue_map h hinj, Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at hne
    exact absurd rfl hne
  · rw [cellPushoutValue_of_notMem h f ⟨q, hq⟩, Finsupp.single_apply] at hne
    split_ifs at hne with e
    · exact congrArg Subtype.val (Sum.inr_injective e)
    · exact absurd rfl hne

include hinj in
theorem cellPushoutDifferential_wf :
    WellFounded fun p p' => cellPushoutDifferential h f p' p ≠ 0 := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun p : CellPushoutBasis h f =>
      (Sum.elim (fun j => ((0 : ℕ), M.rank j)) (fun q => (1, K.rank q.1)) p)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rintro (j | q) (j' | q') hne
  · rw [cellPushoutDifferential, Sum.elim_inl, Finsupp.mapDomain_apply Sum.inl_injective] at hne
    exact Prod.Lex.right _ (M.rank_lt j' j hne)
  · exact Prod.Lex.left _ _ Nat.one_pos
  · rw [cellPushoutDifferential, Sum.elim_inl, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      at hne
    exact absurd rfl hne
  · rw [cellPushoutDifferential, Sum.elim_inr, Finsupp.linearCombination_apply, Finsupp.sum,
      Finsupp.finsetSum_apply] at hne
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.smul_apply, smul_eq_mul] at hpne
    obtain rfl := cellPushoutValue_inr_eq_zero h hinj f p q (right_ne_zero_of_mul hpne)
    exact Prod.Lex.right _ (K.rank_lt _ _ (Finsupp.mem_support_iff.1 hp))

include hinj hδ in
/-- The values are compatible with the differentials. -/
theorem extendD_linearCombination_cellPushoutValue (x : K.basis →₀ A.carrier) :
    extendD A (cellPushoutDifferential h f)
        (Finsupp.linearCombination A.carrier (cellPushoutValue h f) x) =
      Finsupp.linearCombination A.carrier (cellPushoutValue h f)
        (extendD A K.differential x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q a =>
    rw [Finsupp.linearCombination_single, extendD_smul, extendD_single, map_add, map_smul,
      Finsupp.linearCombination_single]
    congr 2
    by_cases hq : q ∈ Set.range h
    · obtain ⟨i, rfl⟩ := hq
      rw [cellPushoutValue_map h hinj, extendD_mapDomain (A := A) Sum.inl M.differential
        (cellPushoutDifferential h f) (fun _ => rfl), hδ, Finsupp.linearCombination_mapDomain]
      have e : extendD A M.differential (f.toLinearMap (L.gen i).val) =
          f.toLinearMap (L.differential i) :=
        ((f.map_d _).symm.trans (congrArg f.toLinearMap (L.d_gen i)) :)
      refine (congrArg (Finsupp.mapDomain Sum.inl) (e.trans (L.apply_eq_extend f _))).trans ?_
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum]
      refine (Finsupp.mapDomain_finsetSum).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [Function.comp_apply, cellPushoutValue_map h hinj]
      exact Finsupp.mapDomain_smul _ _
    · have h1 : A.d 1 = 0 := by
        simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
      rw [cellPushoutValue_of_notMem h f ⟨q, hq⟩, extendD_single, h1, Finsupp.single_zero, zero_add,
        Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one,
        one_smul, one_smul]
      rfl

/-- The pushout of `f` along the inclusion of cells `h`. -/
noncomputable def cellPushout : SemifreeModule A :=
  ofWellFounded (CellPushoutBasis h f) (cellPushoutDegree h f) (cellPushoutDifferential h f)
    (by
      rintro (j | q) p
      · rcases p with j' | q'
        · rw [cellPushoutDifferential, Sum.elim_inl, Finsupp.mapDomain_apply Sum.inl_injective]
          exact M.differential_mem j j'
        · rw [cellPushoutDifferential, Sum.elim_inl,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          exact zero_mem _
      · rw [cellPushoutDifferential, Sum.elim_inr, Finsupp.linearCombination_apply, Finsupp.sum,
          Finsupp.finsetSum_apply]
        refine sum_mem fun i _ => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        convert SetLike.GradedMul.mul_mem (K.differential_mem q.1 i)
          (cellPushoutValue_mem h hinj hdeg f i p) using 2
        simp only [cellPushoutDegree, Sum.elim_inr]
        ring)
    (cellPushoutDifferential_wf h hinj f)
    (by
      have hM := extendD_mapDomain (A := A) (Sum.inl : M.basis → CellPushoutBasis h f)
        M.differential (cellPushoutDifferential h f) fun _ => rfl
      rintro (j | q)
      · rw [cellPushoutDifferential, Sum.elim_inl]
        exact (hM _).trans (by rw [M.differential_sq, Finsupp.mapDomain_zero])
      · rw [cellPushoutDifferential, Sum.elim_inr]
        exact (extendD_linearCombination_cellPushoutValue h hinj hδ f _).trans
          (by rw [K.differential_sq, map_zero]))

/-- The map from `M` to the pushout. -/
noncomputable def cellPushoutInl : M.toDGModule ⟶ (cellPushout h hinj hdeg hδ f).toDGModule :=
  mapBasis (M := M) (M' := cellPushout h hinj hdeg hδ f) Sum.inl (fun _ => rfl) (fun _ => rfl)

/-- The map from `K` to the pushout. -/
noncomputable def cellPushoutInr : K.toDGModule ⟶ (cellPushout h hinj hdeg hδ f).toDGModule :=
  K.lift (N := (cellPushout h hinj hdeg hδ f).toDGModule) (cellPushoutValue h f)
    (fun q => cellPushoutValue_mem h hinj hdeg f q)
    (fun q => by
      have := extendD_linearCombination_cellPushoutValue h hinj hδ f (Finsupp.single q 1)
      rw [Finsupp.linearCombination_single, one_smul] at this
      exact this.trans (congrArg (Finsupp.linearCombination A.carrier _) (K.d_gen q)))

theorem cellPushoutInl_gen (j : M.basis) :
    (cellPushoutInl h hinj hdeg hδ f).toLinearMap (M.gen j).val =
      ((cellPushout h hinj hdeg hδ f).gen (Sum.inl j : CellPushoutBasis h f)).val :=
  mapBasis_gen (M := M) (M' := cellPushout h hinj hdeg hδ f) _ _ _ j

theorem cellPushoutInr_gen (q : {q : K.basis // q ∉ Set.range h}) :
    (cellPushoutInr h hinj hdeg hδ f).toLinearMap (K.gen q.1).val =
      ((cellPushout h hinj hdeg hδ f).gen (Sum.inr q : CellPushoutBasis h f)).val :=
  (K.lift_gen _ _ _ q.1).trans (cellPushoutValue_of_notMem h f q)

/-- The square commutes. -/
theorem cellPushout_w :
    f ≫ cellPushoutInl h hinj hdeg hδ f =
      mapBasis h hdeg hδ ≫ cellPushoutInr h hinj hdeg hδ f := by
  refine L.hom_ext fun i => ?_
  rw [DGModule.comp_apply, DGModule.comp_apply, mapBasis_gen]
  refine Eq.trans ?_ (K.lift_gen _ _ _ (h i)).symm
  rw [cellPushoutValue_map h hinj]
  exact mapBasis_apply (M := M) (M' := cellPushout h hinj hdeg hδ f) _ _ _ _

end DerivedGeometry.SemifreeModule

namespace DerivedGeometry.DGModule

open SemifreeModule Opposite Simplicial

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
  {L K M T : SemifreeModule R.obj} {d : SimplexCategoryᵒᵖ}
  (h : L.basis → K.basis) (hinj : Function.Injective h)
  (hdeg : ∀ i, K.degree (h i) = L.degree i)
  (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
  (f : L.toDGModule ⟶ M.toDGModule)

/-- A constant simplex of maps keeps generators that the map keeps. -/
theorem levelHom_gen_of_gen {P Q : SemifreeModule R.obj} (g : P.toDGModule ⟶ Q.toDGModule)
    {i : P.basis} {j : Q.basis} (hg : g.toLinearMap (P.gen i).val = (Q.gen j).val) :
    (levelHom g d).toLinearMap ((levelMod P d).gen i).val = ((levelMod Q d).gen j).val := by
  refine (levelHom_gen g i).trans ?_
  rw [hg]
  refine (Finsupp.mapRange.addMonoidHom_apply _ _).trans ((Finsupp.mapRange_single
    (hf := map_zero ((constIncl R).app d).hom.toAlgHom.toRingHom.toAddMonoidHom)).trans ?_)
  exact congrArg _ (map_one ((constIncl R).app d).hom.toAlgHom)

omit hinj in
/-- A square of strict maps `f ≫ m = l ≫ c` in which the generators of `Q` are those of `M` and
those of `K` outside the image of `L` is, at every level, a pushout. -/
theorem existsUnique_levelHom_of_gens {Q : SemifreeModule R.obj}
    (l : L.toDGModule ⟶ K.toDGModule) (m : M.toDGModule ⟶ Q.toDGModule)
    (c : K.toDGModule ⟶ Q.toDGModule) (w : f ≫ m = l ≫ c) (jm : M.basis → Q.basis)
    (jc : {q : K.basis // q ∉ Set.range h} → Q.basis)
    (hb : Function.Bijective (Sum.elim jm jc))
    (hl : ∀ i, l.toLinearMap (L.gen i).val = (K.gen (h i)).val)
    (hm : ∀ j, m.toLinearMap (M.gen j).val = (Q.gen (jm j)).val)
    (hc : ∀ q, c.toLinearMap (K.gen q.1).val = (Q.gen (jc q)).val)
    (hmd : ∀ j, Q.degree (jm j) = M.degree j)
    (hcd : ∀ q, Q.degree (jc q) = K.degree q.1)
    (a : LevelHom M T d) (b : LevelHom K T d) (hab : levelHom f d ≫ a = levelHom l d ≫ b) :
    ∃! p : LevelHom Q T d, levelHom m d ≫ p = a ∧ levelHom c d ≫ p = b := by
  let P := levelMod Q d
  let e : (M.basis ⊕ {q : K.basis // q ∉ Set.range h}) ≃ Q.basis := Equiv.ofBijective _ hb
  let lm := levelHom m d
  let lc := levelHom c d
  have hm' : ∀ j, lm.toLinearMap ((levelMod M d).gen j).val = (P.gen (jm j)).val := fun j =>
    levelHom_gen_of_gen _ (hm j)
  have hc' : ∀ q : {q : K.basis // q ∉ Set.range h},
      lc.toLinearMap ((levelMod K d).gen q.1).val = (P.gen (jc q)).val := fun q =>
    levelHom_gen_of_gen _ (hc q)
  have uniq : ∀ p p' : LevelHom Q T d,
      lm ≫ p = lm ≫ p' → lc ≫ p = lc ≫ p' → p = p' := fun p p' em ec => by
    refine P.hom_ext fun x => ?_
    obtain ⟨j | q, rfl⟩ := e.surjective x
    · have := congrArg (fun t : LevelHom M T d => t.toLinearMap ((levelMod M d).gen j).val) em
      simp only [comp_apply] at this
      exact (congrArg p.toLinearMap (hm' j)).symm.trans
        (this.trans (congrArg p'.toLinearMap (hm' j)))
    · have := congrArg (fun t : LevelHom K T d => t.toLinearMap ((levelMod K d).gen q.1).val) ec
      simp only [comp_apply] at this
      exact (congrArg p.toLinearMap (hc' q)).symm.trans
        (this.trans (congrArg p'.toLinearMap (hc' q)))
  let v₀ : M.basis ⊕ {q : K.basis // q ∉ Set.range h} → (levelMod T d).toDGModule.carrier :=
    Sum.elim (fun j => a.toLinearMap ((levelMod M d).gen j).val)
      fun q => b.toLinearMap ((levelMod K d).gen q.1).val
  let v : Q.basis → (levelMod T d).toDGModule.carrier := fun x => v₀ (e.symm x)
  have hv : ∀ y, v (e y) = v₀ y := fun y => congrArg v₀ (e.symm_apply_apply y)
  let E : (P.basis →₀ (levelAlg R d).carrier) →ₗ[(levelAlg R d).carrier]
      (levelMod T d).toDGModule.carrier := Finsupp.linearCombination _ v
  have hE : ∀ y, E (P.gen (e y)).val = v₀ y := fun y =>
    ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).trans (hv y)
  have hEm : ∀ x, E (lm.toLinearMap x) = a.toLinearMap x := fun x => by
    refine LinearMap.congr_fun (f := E.comp lm.toLinearMap)
      (Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_) x
    show E (lm.toLinearMap ((levelMod M d).gen j).val) = a.toLinearMap _
    rw [hm']
    exact hE (.inl j)
  have hEc : ∀ x, E (lc.toLinearMap x) = b.toLinearMap x := fun x => by
    refine LinearMap.congr_fun (f := E.comp lc.toLinearMap)
      (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_) x
    show E (lc.toLinearMap ((levelMod K d).gen q).val) = b.toLinearMap _
    by_cases hq : q ∈ Set.range h
    · obtain ⟨i, rfl⟩ := hq
      have hi : (levelHom l d).toLinearMap ((levelMod L d).gen i).val =
          ((levelMod K d).gen (h i)).val :=
        levelHom_gen_of_gen _ (hl i)
      have hw : levelHom f d ≫ lm = levelHom l d ≫ lc := by
        rw [← levelHom_comp, w, levelHom_comp]
      have e₁ := congrArg (fun t => t.toLinearMap ((levelMod L d).gen i).val) hab
      have e₂ := congrArg (fun t => t.toLinearMap ((levelMod L d).gen i).val) hw
      simp only [comp_apply, hi] at e₁ e₂
      rw [← e₂, hEm]
      exact e₁
    · exact (congrArg E (hc' ⟨q, hq⟩)).trans (hE (.inr ⟨q, hq⟩))
  let p : LevelHom Q T d := P.lift (N := (levelMod T d).toDGModule) v
    (by
      intro x
      obtain ⟨j | q, rfl⟩ := e.surjective x
      · rw [hv]
        exact (hmd j).symm ▸ a.map_mem ((levelMod M d).gen_mem j)
      · rw [hv]
        exact (hcd q).symm ▸ b.map_mem ((levelMod K d).gen_mem q.1))
    (by
      intro x
      obtain ⟨j | q, rfl⟩ := e.surjective x
      · rw [hv]
        refine (a.map_d _).symm.trans ((hEm _).symm.trans (congrArg E ?_))
        exact (lm.map_d _).trans ((congrArg P.toDGModule.d (hm' j)).trans (P.d_gen _))
      · rw [hv]
        refine (b.map_d _).symm.trans ((hEc _).symm.trans (congrArg E ?_))
        exact (lc.map_d _).trans ((congrArg P.toDGModule.d (hc' q)).trans (P.d_gen _)))
  refine ⟨p, ⟨?_, ?_⟩, fun p' hp' => uniq _ _ ?_ ?_⟩
  · exact DGModule.hom_ext fun x => hEm x
  · exact DGModule.hom_ext fun x => hEc x
  · exact hp'.1.trans (DGModule.hom_ext fun x => (hEm x).symm)
  · exact hp'.2.trans (DGModule.hom_ext fun x => (hEc x).symm)

/-- At every level, a map out of the pushout is a pair of maps that agree on `L`. -/
theorem existsUnique_levelHom_cellPushout (a : LevelHom M T d) (b : LevelHom K T d)
    (hab : levelHom f d ≫ a = levelHom (mapBasis h hdeg hδ) d ≫ b) :
    ∃! p : LevelHom (cellPushout h hinj hdeg hδ f) T d,
      levelHom (cellPushoutInl h hinj hdeg hδ f) d ≫ p = a ∧
        levelHom (cellPushoutInr h hinj hdeg hδ f) d ≫ p = b :=
  existsUnique_levelHom_of_gens h f _ _ _ (cellPushout_w h hinj hdeg hδ f)
    (fun j => (Sum.inl j : CellPushoutBasis h f)) (fun q => (Sum.inr q : CellPushoutBasis h f))
    ((congrArg Function.Bijective Sum.elim_inl_inr).mpr Function.bijective_id)
    (mapBasis_gen h hdeg hδ)
    (cellPushoutInl_gen h hinj hdeg hδ f) (cellPushoutInr_gen h hinj hdeg hδ f)
    (fun _ => rfl) (fun _ => rfl) a b hab

end DerivedGeometry.DGModule
