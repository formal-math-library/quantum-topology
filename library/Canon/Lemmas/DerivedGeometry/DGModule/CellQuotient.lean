import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration

/-!
# Quotients by cells

Let a map of generators `h` make `L` a cellular submodule of the semifree module `K`, and let
`q : K ⟶ P` kill the generators of `L` and send the other generators bijectively to those of `P`.
Maps out of `P` are maps out of `K` that vanish on `L`, maps into `L` are maps into `K` that `q`
kills, at every level, and composition with `q` is a Kan fibration of mapping spaces.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.IsCellQuotient`, stable under base change;
* `DerivedGeometry.SemifreeModule.IsCellQuotient.existsUnique_desc`, `existsUnique_lift`;
* `DerivedGeometry.DGModule.fibration_postcompMap_cellQuotient`.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialObject HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- `q` is the quotient of `K` by the cells of `L`: the generators of `K` are those of `L`,
embedded by `h` and `i` and killed by `q`, and those of `P`, embedded by `e` and kept by `q`. -/
structure IsCellQuotient {L K P : SemifreeModule A} (i : L.toDGModule ⟶ K.toDGModule)
    (q : K.toDGModule ⟶ P.toDGModule) (h : L.basis → K.basis) (e : P.basis → K.basis) :
    Prop where
  injective : Function.Injective h
  injective_section : Function.Injective e
  range_section : Set.range e = (Set.range h)ᶜ
  degree : ∀ l, K.degree (h l) = L.degree l
  degree_section : ∀ p, K.degree (e p) = P.degree p
  map_gen : ∀ l, i.toLinearMap (L.gen l).val = (K.gen (h l)).val
  proj_incl : ∀ l, q.toLinearMap (K.gen (h l)).val = 0
  proj_gen : ∀ p, q.toLinearMap (K.gen (e p)).val = (P.gen p).val

namespace IsCellQuotient

variable {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
  {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis}
  (hq : IsCellQuotient i q h e)

include hq

/-- Every generator is one of `L` or one of `P`. -/
theorem eq_incl_or_eq_section (b : K.basis) : (∃ l, h l = b) ∨ ∃ p, e p = b := by
  by_cases hb : b ∈ Set.range h
  · exact Or.inl hb
  · refine Or.inr ?_
    rw [← Set.mem_range, hq.range_section]
    exact hb

theorem section_ne (p : P.basis) (l : L.basis) : h l ≠ e p := fun he => by
  have hp : e p ∈ Set.range e := ⟨p, rfl⟩
  rw [hq.range_section] at hp
  exact hp ⟨l, he⟩

/-- The inclusion renames the generators. -/
theorem incl_apply (x : L.basis →₀ A.carrier) : i.toLinearMap x = Finsupp.mapDomain h x := by
  refine (L.apply_eq_extend i x).trans (Eq.trans ?_ (extend_gen_comp (M := L) (M' := K) h x))
  exact congrArg (fun v => L.extend K.toDGModule v x) (funext hq.map_gen)

/-- The projection renames the generators of `P`. -/
theorem proj_section (y : P.basis →₀ A.carrier) :
    q.toLinearMap (Finsupp.mapDomain e y) = y := by
  refine (K.apply_eq_extend q _).trans ((Finsupp.linearCombination_mapDomain _
    (v' := fun b => q.toLinearMap (K.gen b).val) e y).trans ?_)
  refine Eq.trans ?_ ((extend_gen_comp (M := P) (M' := P) id y).trans Finsupp.mapDomain_id)
  exact congrArg (fun v => P.extend P.toDGModule v y) (funext hq.proj_gen)

/-- The projection kills `L`. -/
theorem proj_incl_apply (x : L.basis →₀ A.carrier) :
    q.toLinearMap (Finsupp.mapDomain h x) = 0 := by
  refine (K.apply_eq_extend q _).trans ((Finsupp.linearCombination_mapDomain _
    (v' := fun b => q.toLinearMap (K.gen b).val) h x).trans ?_)
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Function.comp_apply, hq.proj_incl, smul_zero]

/-- A combination is the sum of one of `L` and one of `P`. -/
theorem exists_decomp (x : K.basis →₀ A.carrier) :
    ∃ (a : L.basis →₀ A.carrier) (b : P.basis →₀ A.carrier),
      x = Finsupp.mapDomain h a + Finsupp.mapDomain e b := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add]; abel⟩
  | single c r =>
    obtain ⟨l, rfl⟩ | ⟨p, rfl⟩ := hq.eq_incl_or_eq_section c
    · exact ⟨Finsupp.single l r, 0, by simp⟩
    · exact ⟨0, Finsupp.single p r, by simp⟩

/-- The projection reads off the part in `P`. -/
theorem proj_decomp (a : L.basis →₀ A.carrier) (b : P.basis →₀ A.carrier) :
    q.toLinearMap (Finsupp.mapDomain h a + Finsupp.mapDomain e b) = b :=
  (map_add q.toLinearMap _ _).trans
    ((congrArg₂ (· + ·) (hq.proj_incl_apply a) (hq.proj_section b)).trans
      (zero_add (M := P.toDGModule.carrier) b))

/-- What the projection kills is spanned by the generators of `L`. -/
theorem exists_eq_incl {n : ℤ} {x : K.basis →₀ A.carrier} (hx : q.toLinearMap x = 0)
    (hn : x ∈ K.degSubgroup n) :
    ∃ a ∈ L.degSubgroup n, Finsupp.mapDomain h a = x := by
  obtain ⟨a, b, rfl⟩ := hq.exists_decomp x
  obtain rfl : b = 0 := (hq.proj_decomp a b).symm.trans hx
  refine ⟨a, fun l => ?_, by rw [Finsupp.mapDomain_zero, add_zero]⟩
  have hl := hn (h l)
  rwa [Finsupp.mapDomain_zero, add_zero, Finsupp.mapDomain_apply hq.injective, hq.degree] at hl

/-- The copy of a combination of generators of `P` keeps the degree. -/
theorem section_mem {n : ℤ} {y : P.basis →₀ A.carrier} (hy : y ∈ P.degSubgroup n) :
    Finsupp.mapDomain e y ∈ K.degSubgroup n := fun b => by
  obtain ⟨l, rfl⟩ | ⟨p, rfl⟩ := hq.eq_incl_or_eq_section b
  · rw [Finsupp.mapDomain_of_notMem_range _ _ fun hl => hq.section_ne hl.choose l
      hl.choose_spec.symm]
    exact zero_mem _
  · rw [Finsupp.mapDomain_apply hq.injective_section, hq.degree_section]
    exact hy p

theorem incl_injective : Function.Injective fun x : L.basis →₀ A.carrier => i.toLinearMap x :=
  fun x y he => Finsupp.mapDomain_injective hq.injective
    ((hq.incl_apply x).symm.trans (he.trans (hq.incl_apply y)))

theorem incl_comp_proj : i ≫ q = 0 := L.hom_ext fun l => by
  rw [DGModule.comp_apply, hq.map_gen, hq.proj_incl, DGModule.zero_apply]

/-- A map out of `K` that vanishes on `L` factors uniquely through the quotient. -/
theorem existsUnique_desc {N : DGModule A} (a : K.toDGModule ⟶ N) (ha : i ≫ a = 0) :
    ∃! p : P.toDGModule ⟶ N, q ≫ p = a := by
  let v : P.basis → N.carrier := fun p => a.toLinearMap (K.gen (e p)).val
  have hE : ∀ x : K.basis →₀ A.carrier, P.extend N v (q.toLinearMap x) = a.toLinearMap x :=
    fun x => by
      obtain ⟨c, b, rfl⟩ := hq.exists_decomp x
      have ha' : a.toLinearMap (Finsupp.mapDomain h c) = 0 := by
        rw [← hq.incl_apply]
        exact congrArg (fun t : L.toDGModule ⟶ N => t.toLinearMap c) ha
      have e₂ : a.toLinearMap (Finsupp.mapDomain h c + Finsupp.mapDomain e b) =
          a.toLinearMap (Finsupp.mapDomain e b) :=
        (map_add a.toLinearMap _ _).trans ((congrArg (· + _) ha').trans (zero_add _))
      refine (congrArg (P.extend N v) (hq.proj_decomp c b)).trans (Eq.trans ?_ e₂.symm)
      exact ((K.apply_eq_extend a _).trans (Finsupp.linearCombination_mapDomain _
        (v' := fun c => a.toLinearMap (K.gen c).val) e b)).symm
  refine ⟨P.lift v (fun p => hq.degree_section p ▸ a.map_mem (K.gen_mem (e p))) fun p => ?_, ?_,
    fun p' hp' => ?_⟩
  · refine (a.map_d _).symm.trans ((hE _).symm.trans (congrArg (P.extend N v) ?_))
    exact (q.map_d _).trans ((congrArg P.toDGModule.d (hq.proj_gen p)).trans (P.d_gen p))
  · exact DGModule.hom_ext hE
  · refine P.hom_ext fun p => ?_
    rw [SemifreeModule.lift_gen, ← hq.proj_gen p]
    exact congrArg (fun t : K.toDGModule ⟶ N => t.toLinearMap (K.gen (e p)).val) hp'

/-- A map into `K` that the projection kills factors uniquely through `L`. -/
theorem existsUnique_lift {T : SemifreeModule A} (b : T.toDGModule ⟶ K.toDGModule)
    (hb : b ≫ q = 0) : ∃! c : T.toDGModule ⟶ L.toDGModule, c ≫ i = b := by
  have hv : ∀ t, ∃ a ∈ L.degSubgroup (T.degree t),
      Finsupp.mapDomain h a = b.toLinearMap (T.gen t).val := fun t =>
    hq.exists_eq_incl (congrArg (fun f : T.toDGModule ⟶ P.toDGModule => f.toLinearMap
      (T.gen t).val) hb) (b.map_mem (T.gen_mem t))
  choose v hvm hvb using hv
  have hvi : ∀ t, i.toLinearMap (v t) = b.toLinearMap (T.gen t).val := fun t =>
    (hq.incl_apply _).trans (hvb t)
  have hE : ∀ x, i.toLinearMap (T.extend L.toDGModule v x) = b.toLinearMap x := fun x => by
    refine Eq.trans ?_ (T.apply_eq_extend b x).symm
    refine LinearMap.congr_fun (f := i.toLinearMap.comp (T.extend L.toDGModule v))
      (Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_) x
    refine (congrArg i.toLinearMap ((Finsupp.linearCombination_single _ _ _).trans
      (one_smul A.carrier (show L.toDGModule.carrier from v t)))).trans ((hvi t).trans ?_)
    exact ((Finsupp.linearCombination_single A.carrier (v := fun t => b.toLinearMap (T.gen t).val)
      1 t).trans (one_smul A.carrier _)).symm
  refine ⟨T.lift v hvm fun t => hq.incl_injective ?_, DGModule.hom_ext hE, fun c hc => ?_⟩
  · exact (i.map_d _).trans ((congrArg K.toDGModule.d (hvi t)).trans
      ((b.map_d _).symm.trans ((congrArg b.toLinearMap (T.d_gen t)).trans (hE _).symm)))
  · refine T.hom_ext fun t => hq.incl_injective ?_
    refine Eq.trans ?_ (congrArg i.toLinearMap (T.lift_gen _ _ _ t)).symm
    exact (congrArg (fun f : T.toDGModule ⟶ K.toDGModule => f.toLinearMap (T.gen t).val) hc).trans
      (hvi t).symm

end IsCellQuotient

end SemifreeModule

namespace DGModule

open SemifreeModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {L K P T : SemifreeModule R.obj}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis}

/-- Quotients by cells are kept at every level. -/
theorem isCellQuotient_levelHom (hq : IsCellQuotient i q h e) (d : SimplexCategoryᵒᵖ) :
    IsCellQuotient (L := levelMod L d) (K := levelMod K d) (P := levelMod P d)
      (levelHom i d) (levelHom q d) h e where
  injective := hq.injective
  injective_section := hq.injective_section
  range_section := hq.range_section
  degree := hq.degree
  degree_section := hq.degree_section
  map_gen l := (levelHom_gen i l).trans
    ((congrArg _ (hq.map_gen l)).trans (toBaseChange_gen _ _))
  proj_incl l := (levelHom_gen q (h l)).trans ((congrArg _ (hq.proj_incl l)).trans (map_zero _))
  proj_gen p := (levelHom_gen q (e p)).trans
    ((congrArg _ (hq.proj_gen p)).trans (toBaseChange_gen _ _))

/-- What a map kills coefficient by coefficient it kills after renaming the generators. -/
theorem map_mapDomain_eq_zero {α β X Y : Type*} [AddCommMonoid X] [AddCommMonoid Y] {f : α → β}
    (hf : Function.Injective f) (φ : X → Y) (hφ : φ 0 = 0) (x : α →₀ X) (hx : ∀ a, φ (x a) = 0)
    (b : β) : φ (Finsupp.mapDomain f x b) = 0 := by
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hb
    rw [Finsupp.mapDomain_apply hf]
    exact hx a
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hb]
    exact hφ

/-- The next value of a lift along the projection. -/
theorem exists_lift_value [Algebra ℚ k] (hq : IsCellQuotient i q h e) {n : ℕ} (v : Fin (n + 2))
    {m : ℤ} (z : (levelMod P (op ⦋n + 1⦌)).basis →₀ (levelAlg R (op ⦋n + 1⦌)).carrier)
    (E : (levelMod K (op ⦋n + 1⦌)).basis →₀ (levelAlg R (op ⦋n + 1⦌)).carrier)
    (hzm : z ∈ (levelMod P (op ⦋n + 1⦌)).degSubgroup m)
    (hz : ∀ j, j ≠ v → restrictLevel (SimplexCategory.δ j).op P z = 0)
    (hEm : E ∈ (levelMod K (op ⦋n + 1⦌)).degSubgroup (m - 1))
    (hE : ∀ j, j ≠ v → restrictLevel (SimplexCategory.δ j).op K E = 0)
    (hEd : (levelMod K (op ⦋n + 1⦌)).toDGModule.d E = 0)
    (hEq : (levelHom q _).toLinearMap E = (levelMod P (op ⦋n + 1⦌)).toDGModule.d z) :
    ∃ y ∈ (levelMod K (op ⦋n + 1⦌)).degSubgroup m,
      (levelMod K (op ⦋n + 1⦌)).toDGModule.d y = E ∧
        (∀ j, j ≠ v → restrictLevel (SimplexCategory.δ j).op K y = 0) ∧
        (levelHom q _).toLinearMap y = z := by
  classical
  let D : SimplexCategoryᵒᵖ := op ⦋n + 1⦌
  let face (j : Fin (n + 2)) : D ⟶ op ⦋n⦌ := (SimplexCategory.δ j).op
  have hD := isCellQuotient_levelHom hq D
  let y₀ : (levelMod K D).basis →₀ (levelAlg R D).carrier := Finsupp.mapDomain e z
  have hy₀ : ∀ j, j ≠ v → restrictLevel (face j) K y₀ = 0 := fun j hj => Finsupp.ext fun b =>
    map_mapDomain_eq_zero hq.injective_section (levelAlgMap R (face j)).toAlgHom (map_zero _) z
      (fun p => congrArg (fun c : P.basis →₀ (levelAlg R (op ⦋n⦌)).carrier => c p) (hz j hj)) b
  let dy₀ : (levelMod K D).basis →₀ (levelAlg R D).carrier := (levelMod K D).toDGModule.d y₀
  let r : (levelMod K D).basis →₀ (levelAlg R D).carrier := E - dy₀
  have hy₀m : y₀ ∈ (levelMod K D).degSubgroup m := hD.section_mem hzm
  have hy₀q : (levelHom q D).toLinearMap y₀ = z := hD.proj_section z
  have hdy₀q : (levelHom q D).toLinearMap dy₀ = (levelMod P D).toDGModule.d z :=
    ((levelHom q D).map_d y₀).trans (congrArg _ hy₀q)
  obtain ⟨r', hr'm, hr'⟩ := hD.exists_eq_incl (x := r)
    ((map_sub (levelHom q D).toLinearMap E dy₀).trans (sub_eq_zero.2 (hEq.trans hdy₀q.symm)))
    (sub_mem hEm ((levelMod K D).toDGModule.d_mem hy₀m))
  have hr₀ : ∀ j, j ≠ v → restrictLevel (face j) K r = 0 := fun j hj =>
    (map_sub (restrictLevel (face j) K) E dy₀).trans (sub_eq_zero.2 ((hE j hj).trans
      ((K.baseChangeMap_d _ (constIncl_levelAlgMap (face j)) y₀).trans
        ((congrArg _ (hy₀ j hj)).trans (map_zero _))).symm))
  obtain ⟨y', hy'm, hy'₀, hdy'⟩ := (levelMod L D).exists_kernel_primitive
    (fun j : {j // j ≠ v} => levelAlgMap R (face j.1))
    (fun m a ha ha₀ hda => by
      obtain ⟨c, hc, hc₀, hdc⟩ :=
        exists_horn_primitive R v ha (fun j hj => ha₀ ⟨j, hj⟩) hda
      exact ⟨c, hc, fun j => hc₀ j.1 j.2, hdc⟩)
    hr'm
    (fun l j => by
      rw [show r' l = r (h l) from
        ((DFunLike.congr_fun hr'.symm (h l)).trans (Finsupp.mapDomain_apply hq.injective _ l)).symm]
      exact congrArg (fun c : K.basis →₀ (levelAlg R (op ⦋n⦌)).carrier => c (h l)) (hr₀ j.1 j.2))
    (hD.incl_injective (((levelHom i D).map_d r').trans
      ((congrArg _ ((hD.incl_apply r').trans hr')).trans
        ((map_sub (levelMod K D).toDGModule.d E dy₀).trans
          ((sub_eq_zero.2 (hEd.trans ((levelMod K D).toDGModule.d_d y₀).symm)).trans
            (map_zero (levelHom i D).toLinearMap).symm)))))
  let iy : (levelMod K D).basis →₀ (levelAlg R D).carrier := (levelHom i D).toLinearMap y'
  have hiy : iy = Finsupp.mapDomain h y' := hD.incl_apply y'
  refine ⟨y₀ + iy, add_mem hy₀m ((levelHom i D).map_mem hy'm), ?_, fun j hj => ?_, ?_⟩
  · refine (map_add (levelMod K D).toDGModule.d y₀ iy).trans ?_
    refine (congrArg (_ + ·) (((levelHom i D).map_d y').symm.trans
      ((congrArg _ hdy').trans ((hD.incl_apply r').trans hr')))).trans ?_
    exact add_sub_cancel dy₀ E
  · refine (map_add (restrictLevel (face j) K) y₀ iy).trans ?_
    refine (congrArg₂ (· + ·) (hy₀ j hj) ?_).trans (add_zero _)
    rw [hiy]
    exact Finsupp.ext fun b => map_mapDomain_eq_zero hq.injective
      (levelAlgMap R (face j)).toAlgHom (map_zero _) y' (fun l => hy'₀ l ⟨j, hj⟩) b
  · refine (map_add (levelHom q D).toLinearMap y₀ iy).trans ?_
    refine (congrArg₂ (· + ·) hy₀q ((congrArg _ hiy).trans (hD.proj_incl_apply y'))).trans ?_
    exact add_zero _

/-- A simplex of maps into `P` with trivial faces on a horn is the composite with the projection
of one into `K` with trivial faces there. -/
theorem exists_lift_horn_zero [Algebra ℚ k] (hq : IsCellQuotient i q h e) {n : ℕ}
    (v : Fin (n + 2)) (z : LevelHom T P (op ⦋n + 1⦌))
    (hz : ∀ j, j ≠ v → pullbackMap (SimplexCategory.δ j).op z = 0) :
    ∃ Z : LevelHom T K (op ⦋n + 1⦌),
      (∀ j, j ≠ v → pullbackMap (SimplexCategory.δ j).op Z = 0) ∧ Z ≫ levelHom q _ = z := by
  classical
  let D : SimplexCategoryᵒᵖ := op ⦋n + 1⦌
  let face (j : Fin (n + 2)) : D ⟶ op ⦋n⦌ := (SimplexCategory.δ j).op
  let lq := levelHom q D
  obtain ⟨Z, hZ⟩ := (levelMod T D).exists_hom_of_step (P := (levelMod K D).toDGModule)
    (fun t w => (∀ j, j ≠ v → restrictLevel (face j) K w = 0) ∧
      lq.toLinearMap w = z.toLinearMap ((levelMod T D).gen t).val)
    (fun t w hw => by
      refine exists_lift_value hq v _ _ (z.map_mem ((levelMod T D).gen_mem t))
        (fun j hj => (pullbackMap_gen (face j) z t).symm.trans
          (congrArg (fun g : LevelHom T P (op ⦋n⦌) =>
            g.toLinearMap ((levelMod T (op ⦋n⦌)).gen t).val) (hz j hj)))
        ((levelMod T D).extend_differential_mem w t fun l hl => (hw l hl).1)
        (fun j hj => restrictLevel_extend_eq_zero (face j) w _ fun l hl =>
          (hw l ((levelMod T D).rank_lt t l (Finsupp.mem_support_iff.1 hl))).2.2.1 j hj)
        ((levelMod T D).d_extend_differential w t fun l hl => (hw l hl).2.1)
        (Eq.trans ?_ ((levelMod T D).d_apply_gen z t).symm)
      show lq.toLinearMap (Finsupp.linearCombination _ w _) = _
      rw [Finsupp.linearCombination_apply]
      refine ((map_finsuppSum lq.toLinearMap _ _).trans
        (Finsupp.sum_congr fun l hl => ?_)).trans (Finsupp.linearCombination_apply _ _).symm
      exact (map_smul lq.toLinearMap _ _).trans (congrArg (_ • ·)
        (hw l ((levelMod T D).rank_lt t l (Finsupp.mem_support_iff.1 hl))).2.2.2))
  refine ⟨Z, fun j hj => ?_, ?_⟩
  · refine (levelMod T (op ⦋n⦌)).hom_ext fun t => ?_
    exact (pullbackMap_gen (face j) Z t).trans ((hZ t).1 j hj)
  · refine (levelMod T D).hom_ext fun t => ?_
    exact (hZ t).2

/-- Composition with a quotient by cells is a Kan fibration of mapping spaces. -/
theorem fibration_postcompMap_cellQuotient [Algebra ℚ k] (hq : IsCellQuotient i q h e) :
    Fibration (Functor.whiskerRight (postcompMap T q) (forget AddCommGrpCat.{u}) :
      (mapSpace T K ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
        mapSpace T P ⋙ forget AddCommGrpCat.{u}) :=
  fibration_addCommGrp _ fun _ v z hz => exists_lift_horn_zero hq v z hz

end DGModule

end DerivedGeometry
