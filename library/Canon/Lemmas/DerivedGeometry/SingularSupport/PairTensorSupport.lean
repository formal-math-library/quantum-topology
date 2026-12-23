import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells.Induction
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellExtensionSupport

/-!
# Tensor products with finite semifree modules preserve coherence and singular support

The tensor product of a module `M` with a free module on one generator is a shift of `M`.  A cell
on top of a semifree module gives, after tensoring with `M`, an extension by cells of such a shift.
So the tensor product of `M` with a semifree module on finitely many generators is coherent with
singular support in `N` when `M` is.

## Main results

* `DerivedGeometry.exists_freeTensorCycles`: tensoring with one free generator is a shift.
* `DerivedGeometry.exists_isCellQuotient_pairTensor`: a cell on top, tensored with a module.
* `DerivedGeometry.isCoherent_and_mapSupport_pairTensor_subset`: the conclusion.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A multilinear map vanishes on a tuple with a member zero at one of its inputs. -/
theorem MultilinearMap.toFun_eq_zero {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
    {M : Fin p → DGModule A} {S : Finset (Fin p)} {Q : DGModule B}
    (f : MultilinearMap φ M S Q) {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).Homog)
    (h : (x a).val = 0) : f.toFun x = 0 := by
  have e : x = DGModule.slot x a ⟨(x a).degree, 0, zero_mem _⟩ := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp [DGModule.slot, DGModule.Homog.ext_iff, h]
    · simp [hb]
  rw [e]
  exact (f.inSlot ha x _).map_zero

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section Pairs

variable {M N : SemifreeModule R.1.obj}

/-- A pair of generators, as a generator of the tensor product. -/
def pairGen (a : M.basis) (b : N.basis) : Gens (pairTuple M N).obj Finset.univ := fun l =>
  Fin.cases (motive := fun l => ((pairTuple M N).obj l).basis) a
    (fun i => Fin.cases (motive := fun l => ((pairTuple M N).obj l.succ).basis) b
      (fun i => i.elim0) i) l.1

/-- Every generator of the tensor product is a pair of generators. -/
theorem pairGen_eta (t : Gens (pairTuple M N).obj Finset.univ) :
    pairGen (t ⟨0, Finset.mem_univ _⟩) (t ⟨1, Finset.mem_univ _⟩) = t :=
  pairGens_ext rfl rfl

/-- The degree of a pair of generators. -/
theorem degree_pairTensor (t : (pairTensor M N).basis) :
    (pairTensor M N).degree t =
      M.degree (t ⟨0, Finset.mem_univ _⟩) + N.degree (t ⟨1, Finset.mem_univ _⟩) := by
  refine (sum_degree_genTuple (M := (pairTuple M N).obj) t).symm.trans
    ((Fin.sum_univ_two _).trans ?_)
  exact congrArg₂ (· + ·)
    (congrArg DGModule.Homog.degree (genTuple_of_mem (M := (pairTuple M N).obj) t _))
    (congrArg DGModule.Homog.degree (genTuple_of_mem (M := (pairTuple M N).obj) t _))

end Pairs

open DGModule SemifreeModule in
/-- **The tensor product with one free generator of degree `n` is the shift by `n`.** -/
theorem exists_freeTensorCycles (n : ℤ) (M : SemifreeModule R.1.obj) :
    ∃ (i : homCycles (pairTensor (free R.1.obj fun _ : PUnit.{u + 1} => n) M).toDGModule
        M.toDGModule (-n))
      (r : homCycles M.toDGModule
        (pairTensor (free R.1.obj fun _ : PUnit.{u + 1} => n) M).toDGModule n),
      ∀ x, r.1 (i.1 x) = x := by
  let F := free R.1.obj fun _ : PUnit.{u + 1} => n
  let T := pairTensor F M
  let mk : M.basis → T.basis := fun b => pairGen (M := F) PUnit.unit b
  have hmk : ∀ t : T.basis, mk (t ⟨1, Finset.mem_univ _⟩) = t := fun t => pairGens_ext rfl rfl
  have hdeg : ∀ b, T.degree (mk b) = n + M.degree b := fun b => degree_pairTensor (mk b)
  let μ := semifreeTensorMap (𝟙 R.1.obj) (pairTuple F M).obj Finset.univ
  let x₀ := fun b : M.basis => genTuple (M := (pairTuple F M).obj) (S := Finset.univ) (mk b)
  have hμ : ∀ b, μ.toFun (x₀ b) = (T.gen (mk b)).val := fun b =>
    semifreeTensorMap_genTuple _ _ _ _
  have hx₀ : ∀ b, x₀ b (0 : Fin 2) = F.gen PUnit.unit := fun b =>
    genTuple_of_mem (M := (pairTuple F M).obj) (mk b) (Finset.mem_univ _)
  have hx₁ : ∀ b, x₀ b (1 : Fin 2) = M.gen b := fun b =>
    genTuple_of_mem (M := (pairTuple F M).obj) (mk b) (Finset.mem_univ _)
  have hbefore : ∀ b, before Finset.univ (1 : Fin 2) (fun l => (x₀ b l).degree) = n := fun b => by
    rw [before, Fin.sum_univ_two, if_pos (by decide), if_neg (by decide), add_zero, hx₀]
    rfl
  let r₀ := M.extendDeg n fun b => (T.gen (mk b)).val
  let i₀ := T.extendDeg (-n) fun t => (M.gen (t ⟨1, Finset.mem_univ _⟩)).val
  have hslot : ∀ (b : M.basis) (z : M.toDGModule.Homog),
      μ.toFun (slot (x₀ b) (1 : Fin 2) z) = r₀ z.val := by
    rintro b ⟨m, y, hy⟩
    let Φ := μ.inSlot (Finset.mem_univ (1 : Fin 2)) (x₀ b) m
    let Ψ : M.toDGModule.deg m →+ T.toDGModule.carrier :=
      r₀.comp (M.toDGModule.deg m).subtype
    show Φ ⟨y, hy⟩ = Ψ ⟨y, hy⟩
    let y' : M.basis →₀ R.1.obj.carrier := y
    have hy' : ∀ j, y' j ∈ R.1.obj.deg (m - M.degree j) := hy
    have hdec : (⟨y, hy⟩ : M.toDGModule.deg m) = ∑ j ∈ y'.support,
        ⟨Finsupp.single j (y' j), M.single_mem (hy' j) (sub_add_cancel _ _)⟩ := by
      refine Subtype.ext ?_
      rw [AddSubgroup.val_finsetSum]
      exact y'.sum_single.symm
    refine (congrArg Φ hdec).trans ((map_sum Φ _ _).trans (Eq.trans ?_
      ((congrArg Ψ hdec).trans (map_sum Ψ _ _)).symm))
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : slot (x₀ j) (1 : Fin 2) ((x₀ j (1 : Fin 2)).smul (y' j) (hy' j)) =
        slot (x₀ b) (1 : Fin 2) ⟨m, Finsupp.single j (y' j),
          M.single_mem (hy' j) (sub_add_cancel _ _)⟩ := by
      funext l
      rcases eq_or_ne l (1 : Fin 2) with rfl | hl
      · simp only [DGModule.slot, Function.update_self, hx₁]
        refine DGModule.Homog.ext (sub_add_cancel _ _) ?_
        show y' j • Finsupp.single j (1 : R.1.obj.carrier) = Finsupp.single j (y' j)
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      · obtain rfl : l = (0 : Fin 2) := by
          revert hl
          exact Fin.cases (fun _ => rfl) (fun i => Fin.cases (fun h => absurd rfl h)
            (fun i => i.elim0) i) l
        simp only [DGModule.slot, Function.update_of_ne hl, hx₀]
        rfl
    refine ((congrArg μ.toFun e).symm.trans (μ.map_smul' (Finset.mem_univ (1 : Fin 2)) (x₀ j)
      (y' j) (hy' j))).trans ?_
    rw [hbefore, hμ]
    refine Eq.trans ?_ (extendDeg_single n _ j (y' j)).symm
    rw [Twist.twistPow_apply n (hy' j), smul_assoc, mul_comm]
    rfl
  have htw : ∀ c : R.1.obj.carrier, Twist.twistPow R.1.obj (-n) (Twist.twistPow R.1.obj n c) = c :=
    fun c => by simpa [Twist.twistPow, even_neg] using Twist.twistPow_twistPow_self n c
  have hrgen : ∀ b, r₀ (M.gen b).val = (T.gen (mk b)).val := extendDeg_gen n _
  have higen : ∀ t, i₀ (T.gen t).val = (M.gen (t ⟨1, Finset.mem_univ _⟩)).val :=
    extendDeg_gen (-n) _
  have hri : ∀ y : M.basis →₀ R.1.obj.carrier, i₀ (r₀ y) = y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => exact (congrArg i₀ (map_zero r₀)).trans (map_zero i₀)
    | add a b ha hb =>
      exact ((congrArg i₀ (map_add r₀ a b)).trans (map_add i₀ _ _)).trans
        (congrArg₂ (· + ·) ha hb)
    | single b c =>
      refine (congrArg i₀ (extendDeg_single n _ b c)).trans ((extendDeg_smul (-n) _ _ _).trans ?_)
      refine (congrArg₂ (· • ·) (htw c) (higen (mk b))).trans ?_
      exact smul_single_one _ b
  have hir : ∀ x : T.basis →₀ R.1.obj.carrier, r₀ (i₀ x) = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => exact (congrArg r₀ (map_zero i₀)).trans (map_zero r₀)
    | add a b ha hb =>
      exact ((congrArg r₀ (map_add i₀ a b)).trans (map_add r₀ _ _)).trans
        (congrArg₂ (· + ·) ha hb)
    | single t c =>
      refine (congrArg r₀ (extendDeg_single (-n) _ t c)).trans ((extendDeg_smul n _ _ _).trans ?_)
      refine (congrArg₂ (· • ·) ?_ ((hrgen _).trans (congrArg (fun s => (T.gen s).val)
        (hmk t)))).trans (smul_single_one _ t)
      simpa [Twist.twistPow, even_neg] using Twist.twistPow_twistPow_self n c
  have hd : ∀ b, T.toDGModule.d (T.gen (mk b)).val =
      (n.negOnePow : ℤ) • r₀ (M.toDGModule.d (M.gen b).val) := fun b => by
    rw [← hμ, μ.d_apply', Fin.sum_univ_two, hbefore]
    refine (congrArg₂ (· + ·) ?_ (congrArg (_ • ·) (hslot b (x₀ b (1 : Fin 2)).boundary))).trans
      ((zero_add _).trans ?_)
    · refine (congrArg (_ • ·) (μ.toFun_eq_zero (Finset.mem_univ (0 : Fin 2)) _ ?_)).trans
        (smul_zero _)
      simp only [DGModule.slot, Function.update_self, hx₀]
      exact F.d_gen PUnit.unit
    · show (n.negOnePow : ℤ) • r₀ ((x₀ b (1 : Fin 2)).boundary).val = _
      rw [hx₁]
      rfl
  have hr : r₀ ∈ gradedHom M.toDGModule T.toDGModule n := extendDeg_mem n fun b => by
    have h₁ := T.gen_mem (mk b)
    rwa [hdeg, add_comm] at h₁
  have hi : i₀ ∈ gradedHom T.toDGModule M.toDGModule (-n) := extendDeg_mem (-n) fun t => by
    obtain ⟨b, rfl⟩ : ∃ b, mk b = t := ⟨_, hmk t⟩
    show (M.gen b).val ∈ M.toDGModule.deg (T.degree (mk b) + -n)
    rw [hdeg, add_neg_cancel_comm]
    exact M.gen_mem _
  refine ⟨⟨i₀, hi, AddMonoidHom.ext fun x => ?_⟩, ⟨r₀, hr, AddMonoidHom.ext fun x => ?_⟩, hir⟩
  · refine apply_congr (homD_mem _ _ hi) (zero_mem _) x fun t _ => ?_
    obtain ⟨b, rfl⟩ : ∃ b, mk b = t := ⟨_, hmk t⟩
    rw [homD_apply, higen, hd, map_zsmul, AddMonoidHom.zero_apply, smul_smul, Int.negOnePow_neg,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    exact sub_eq_zero.2 (hri _).symm
  · refine apply_congr (homD_mem _ _ hr) (zero_mem _) x fun b _ => ?_
    rw [homD_apply, hrgen, hd, AddMonoidHom.zero_apply, sub_self]

open SemifreeModule in
/-- **A cell on top, tensored with a module, is an extension by cells.** -/
theorem exists_isCellQuotient_pairTensor {M' F : SemifreeModule R.1.obj} (S : TopCell M' F)
    (N : SemifreeModule R.1.obj) :
    ∃ (i : (pairTensor M' N).toDGModule ⟶ (pairTensor F N).toDGModule)
      (q : (pairTensor F N).toDGModule ⟶
        (pairTensor (free R.1.obj fun _ : PUnit.{u + 1} => F.degree S.cell) N).toDGModule)
      (h : (pairTensor M' N).basis → (pairTensor F N).basis)
      (e : (pairTensor (free R.1.obj fun _ : PUnit.{u + 1} => F.degree S.cell) N).basis →
        (pairTensor F N).basis),
      IsCellQuotient i q h e := by
  classical
  let C := free R.1.obj fun _ : PUnit.{u + 1} => F.degree S.cell
  let v : F.basis → C.toDGModule.carrier := fun b =>
    if b = S.cell then (C.gen PUnit.unit).val else 0
  have hv : ∀ b, v b ∈ C.toDGModule.deg (F.degree b) := fun b => by
    by_cases hb : b = S.cell
    · subst hb
      simp only [v, if_pos]
      exact C.gen_mem PUnit.unit
    · simp only [v, if_neg hb]
      exact zero_mem _
  let p₀ : F.toDGModule ⟶ C.toDGModule := F.lift v hv fun b => by
    refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
    · by_cases hb : b = S.cell
      · simp only [v, if_pos hb]
        exact C.d_gen PUnit.unit
      · simp only [v, if_neg hb, map_zero]
    · rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j ≠ S.cell := fun h =>
        Finsupp.mem_support_iff.1 hj (h ▸ S.differential_apply_cell b)
      simp only [v, if_neg hj', smul_zero]
  have hp₀ : ∀ b, p₀.toLinearMap (F.gen b).val = v b := fun b => F.lift_gen v hv _ b
  let g : ∀ l : Fin 2, ((pairTuple F N).obj l).toDGModule ⟶ ((pairTuple C N).obj l).toDGModule :=
    Fin.cases p₀ fun i => Fin.cases (𝟙 N.toDGModule) (fun i => i.elim0) i
  let μ := semifreeTensorMap (𝟙 R.1.obj) (pairTuple C N).obj Finset.univ
  obtain ⟨f, hf⟩ := exists_multilinearMap_homTuple (M := (pairTuple F N).obj)
    (N := (pairTuple C N).obj) g μ
  obtain ⟨q, hq⟩ := exists_semifreeTensor_lift f
  obtain ⟨i, ι, -, hiι, hι⟩ := exists_tensor_map N S.inclHom S.incl
    (fun l => mapBasis_gen _ _ _ l) S.degree_incl
  let e : (pairTensor C N).basis → (pairTensor F N).basis := fun t =>
    pairGen S.cell (t ⟨1, Finset.mem_univ _⟩)
  have hqgen : ∀ t, q.toLinearMap ((pairTensor F N).gen t).val =
      μ.toFun (homTuple g (genTuple (M := (pairTuple F N).obj) (S := Finset.univ) t)) := fun t =>
    (congrArg q.toLinearMap (semifreeTensorMap_genTuple _ _ _ t).symm).trans
      ((hq _).trans (hf _))
  refine ⟨i, q, ι, e,
    { injective := fun b b' h => ?_
      injective_section := fun t t' h => ?_
      range_section := ?_
      degree := fun l => ?_
      degree_section := fun t => ?_
      map_gen := hiι
      proj_incl := fun l => ?_
      proj_gen := fun t => ?_ }⟩
  · exact pairGens_ext
      (S.incl_injective ((hι b).1.symm.trans
        ((congrFun h ⟨0, Finset.mem_univ _⟩).trans (hι b').1)))
      ((hι b).2.symm.trans ((congrFun h ⟨1, Finset.mem_univ _⟩).trans (hι b').2))
  · exact pairGens_ext rfl (congrFun h ⟨1, Finset.mem_univ _⟩ :)
  · ext t
    constructor
    · rintro ⟨s, rfl⟩ ⟨l, hl⟩
      exact S.cell_notMem_range
        ⟨_, (hι l).1.symm.trans (congrFun hl ⟨0, Finset.mem_univ _⟩)⟩
    · intro ht
      have hcell : t ⟨0, Finset.mem_univ _⟩ = S.cell := by
        by_contra hne
        obtain ⟨a, ha⟩ := (S.range_incl _).2 hne
        refine ht ⟨pairGen a (t ⟨1, Finset.mem_univ _⟩), pairGens_ext ((hι _).1.trans ha) ?_⟩
        exact (hι _).2
      exact ⟨pairGen (M := C) PUnit.unit (t ⟨1, Finset.mem_univ _⟩), pairGens_ext hcell.symm rfl⟩
  · exact (degree_pairTensor _).trans ((congrArg₂ (· + ·)
      ((congrArg F.degree (hι l).1).trans (S.degree_incl _))
      (congrArg N.degree (hι l).2)).trans (degree_pairTensor l).symm)
  · exact (degree_pairTensor _).trans (degree_pairTensor t).symm
  · rw [hqgen]
    refine μ.toFun_eq_zero (Finset.mem_univ (0 : Fin 2)) _ ?_
    show p₀.toLinearMap
      (genTuple (M := (pairTuple F N).obj) (S := Finset.univ) (ι l) (0 : Fin 2)).val = 0
    refine (congrArg (fun z : F.toDGModule.Homog => p₀.toLinearMap z.val) (genTuple_of_mem
      (M := (pairTuple F N).obj) (ι l) (Finset.mem_univ (0 : Fin 2)))).trans ?_
    refine (hp₀ _).trans (if_neg ?_)
    rw [(hι l).1]
    exact (S.range_incl _).1 ⟨_, rfl⟩
  · refine ((hqgen _).trans ?_).trans (semifreeTensorMap_genTuple _ _ _ t)
    refine congrArg μ.toFun (funext fun l => ?_)
    refine Eq.trans ?_ (genTuple_of_mem (M := (pairTuple C N).obj) t (Finset.mem_univ l)).symm
    refine (congrArg (fun z : ((pairTuple F N).obj l).toDGModule.Homog =>
      (⟨z.degree, (g l).toLinearMap z.val, (g l).map_mem z.mem⟩ :
        ((pairTuple C N).obj l).toDGModule.Homog))
      (genTuple_of_mem (M := (pairTuple F N).obj) (e t) (Finset.mem_univ l))).trans ?_
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) l
    · exact DGModule.Homog.ext rfl ((hp₀ _).trans (if_pos rfl))
    · rfl

/-- The algebra under a semifree algebra is semifree. -/
private theorem fact_isSemifree_val : Fact (IsSemifree R.1) := ⟨R.2⟩

attribute [local instance] fact_isSemifree_val

/-- **The tensor product with a semifree module on finitely many generators of a coherent module
with singular support in `N` is one.** -/
theorem isCoherent_and_mapSupport_pairTensor_subset
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} (M : SemifreeModule R.1.obj)
    (hM : M.toDGModule.IsCoherent) (hN : DG.mapSupport M ⊆ N)
    (F : SemifreeModule R.1.obj) [Finite F.basis] :
    (pairTensor F M).toDGModule.IsCoherent ∧ DG.mapSupport (pairTensor F M) ⊆ N := by
  suffices ∀ (n : ℕ) (F : SemifreeModule R.1.obj), Finite F.basis → Nat.card F.basis = n →
      (pairTensor F M).toDGModule.IsCoherent ∧ DG.mapSupport (pairTensor F M) ⊆ N
    from this _ F inferInstance rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ hn
    cases isEmpty_or_nonempty F.basis with
    | inl h =>
      have : IsEmpty (pairTensor F M).basis := ⟨fun t => h.false (t ⟨0, Finset.mem_univ _⟩)⟩
      have : Subsingleton (pairTensor F M).toDGModule.carrier :=
        inferInstanceAs (Subsingleton ((pairTensor F M).basis →₀ R.1.obj.carrier))
      have e : DGModule.homComp (add_zero 0)
          (DGModule.homClass (0 : DGModule.homCycles M.toDGModule (pairTensor F M).toDGModule 0))
          (DGModule.homClass (0 : DGModule.homCycles (pairTensor F M).toDGModule M.toDGModule 0)) =
            DGModule.homId (pairTensor F M).toDGModule :=
        (DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass (Subtype.ext
          (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)))
      have hT : (pairTensor F M).toDGModule.IsCoherent := hM.of_retract (add_zero 0) _ _ e
      exact ⟨hT, (DG.mapSupport_subset_of_retract (add_zero 0) _ _ e).trans hN⟩
    | inr h =>
      obtain ⟨M', S, hfin, hlt⟩ := SemifreeModule.exists_topCell F
      obtain ⟨hc, hs⟩ := ih _ (hn ▸ hlt) M' hfin rfl
      obtain ⟨i, r, hri⟩ := exists_freeTensorCycles (F.degree S.cell) M
      obtain ⟨a, q, ι, e, hq⟩ := exists_isCellQuotient_pairTensor S M
      have he : DGModule.homComp (neg_add_cancel (F.degree S.cell)) (DGModule.homClass r)
          (DGModule.homClass i) = DGModule.homId _ :=
        (DGModule.homComp_homClass _ _ _).trans
          (congrArg DGModule.homClass (Subtype.ext (AddMonoidHom.ext hri)))
      have hT := hM.of_retract _ i r he
      exact ⟨hq.isCoherent_middle hc hT,
        hq.mapSupport_middle_subset.trans
          (Set.union_subset hs ((DG.mapSupport_subset_of_retract _ _ _ he).trans hN))⟩

end DerivedGeometry
