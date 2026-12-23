import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.Cone
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectCriterion

/-!
# Small semifree modules are retracts of finite ones

A semifree module `Q` is small if every map out of it into a sum of semifree modules is
homotopic to one into the sum of finitely many of them. Such a module is a retract up to
homotopy of a finite semifree module. First the map to the sum of the quotients by the
generators of rank less than `n` shows that the identity is homotopic to a map into the
generators of bounded rank, and then, by induction on the bound, to one into finitely many.

## Main results

* `DerivedGeometry.SemifreeModule.exists_lift_of_quotient`: homotopies lift from quotients.
* `DerivedGeometry.SemifreeModule.exists_factor`: maps supported on closed sets factor.
* `DerivedGeometry.SemifreeModule.IsSmall.isRetractOfFinite`: small modules are retracts of
  finite ones.
-/

universe u v

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

namespace DGModule

variable {M N P : DGModule A}

/-- Two maps of modules differ by a boundary in the complex of maps. -/
def IsHomotopicTo (f g : M ⟶ N) : Prop :=
  (toHomCycle f).1 - (toHomCycle g).1 ∈ homBoundaries M N 0

theorem IsHomotopicTo.refl (f : M ⟶ N) : IsHomotopicTo f f := by
  show (toHomCycle f).1 - (toHomCycle f).1 ∈ homBoundaries M N 0
  rw [sub_self]
  exact zero_mem _

theorem IsHomotopicTo.symm {f g : M ⟶ N} (h : IsHomotopicTo f g) : IsHomotopicTo g f := by
  have := neg_mem h
  rwa [neg_sub] at this

theorem IsHomotopicTo.trans {f g h : M ⟶ N} (h₁ : IsHomotopicTo f g) (h₂ : IsHomotopicTo g h) :
    IsHomotopicTo f h := by
  have := add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at this

theorem IsHomotopicTo.comp {f g : M ⟶ N} (h : IsHomotopicTo f g) (p : N ⟶ P) :
    IsHomotopicTo (f ≫ p) (g ≫ p) := by
  have := comp_boundary_right (l := 0) (zero_add 0) (toHomCycle p).2 h
  rwa [AddMonoidHom.comp_sub] at this

end DGModule

namespace SemifreeModule

variable {Q F : SemifreeModule A} {S : Set F.basis}

/-- The projection to the quotient by a closed set of generators, as a map of modules. -/
noncomputable def quotientMap (hS : F.IsCellClosed S) :
    F.toDGModule ⟶ (cellQuotient F S hS).toDGModule where
  toLinearMap :=
    { toFun := fun x : F.basis →₀ A.carrier => x.subtypeDomain (· ∉ S)
      map_add' := fun _ _ : F.basis →₀ A.carrier => Finsupp.subtypeDomain_add
      map_smul' := fun _ (_ : F.basis →₀ A.carrier) => Finsupp.ext fun _ => rfl }
  map_mem hx j := hx j.1
  map_d x := subtypeDomain_extendD hS x

theorem quotientMap_apply (hS : F.IsCellClosed S) (x : F.basis →₀ A.carrier)
    (i : {i : F.basis // i ∉ S}) : combMap (quotientMap hS) x i = x i.1 :=
  rfl

theorem quotientMap_gen_of_mem (hS : F.IsCellClosed S) {i : F.basis} (hi : i ∈ S) :
    (quotientMap hS).toLinearMap (F.gen i).val = 0 :=
  Finsupp.ext fun j => Finsupp.single_eq_of_ne fun e : (j : F.basis) = i => j.2 (e ▸ hi)

/-- A map into a quotient that is homotopic to a projected one is the projection of a homotopic
map. -/
theorem exists_lift_of_quotient (hS : F.IsCellClosed S) (f : Q.toDGModule ⟶ F.toDGModule)
    (g : Q.toDGModule ⟶ (cellQuotient F S hS).toDGModule)
    (h : IsHomotopicTo (f ≫ quotientMap hS) g) :
    ∃ f' : Q.toDGModule ⟶ F.toDGModule, IsHomotopicTo f f' ∧ f' ≫ quotientMap hS = g := by
  obtain ⟨h, hh, hhD⟩ := h
  rw [zero_add] at hh hhD
  let hv : Q.basis → {i : F.basis // i ∉ S} →₀ A.carrier := fun i => h (Q.gen i).val
  let v : Q.basis → F.toDGModule.carrier := fun i => Finsupp.mapDomain Subtype.val (hv i)
  have hv_mem : ∀ i, v i ∈ F.toDGModule.deg (Q.degree i + 1) := fun i j => by
    by_cases hj : j ∉ S
    · change Finsupp.mapDomain Subtype.val (hv i) j ∈ _
      rw [show j = ((⟨j, hj⟩ : {i : F.basis // i ∉ S}) : F.basis) from rfl,
        Finsupp.mapDomain_apply Subtype.val_injective]
      exact hh.1 (Q.gen i).mem ⟨j, hj⟩
    · change Finsupp.mapDomain Subtype.val (hv i) j ∈ _
      rw [Finsupp.mapDomain_of_notMem_range]
      · exact zero_mem _
      · rintro ⟨a, rfl⟩
        exact hj a.2
  let H := Q.extendDeg 1 v
  have hH : H ∈ gradedHom Q.toDGModule F.toDGModule 1 := extendDeg_mem _ hv_mem
  have hπH : (toHomCycle (quotientMap hS)).1.comp H = h := AddMonoidHom.ext fun x =>
    apply_congr (by simpa using comp_mem_gradedHom (toHomCycle (quotientMap hS)).2.1 hH) hh x
      fun i _ => by
        change combMap (quotientMap hS) (H (Q.gen i).val) = _
        rw [show H (Q.gen i).val = v i from extendDeg_gen 1 v i]
        exact Finsupp.ext fun j => Finsupp.mapDomain_apply Subtype.val_injective (hv i) j
  have hHc : homD Q.toDGModule F.toDGModule 1 H ∈ homCycles Q.toDGModule F.toDGModule 0 :=
    homBoundaries_le_homCycles 0 ⟨H, by simpa using hH, by rw [zero_add]⟩
  have hc := sub_mem (toHomCycle f).2 hHc
  obtain ⟨f', hf'⟩ := exists_toHomCycle hc.1 hc.2
  refine ⟨f', ⟨H, by simpa using hH, AddMonoidHom.ext fun x => ?_⟩, DGModule.hom_ext fun x => ?_⟩
  · rw [zero_add, AddMonoidHom.sub_apply]
    change _ = f.toLinearMap x - f'.toLinearMap x
    rw [hf' x, AddMonoidHom.sub_apply]
    exact (sub_sub_cancel _ _).symm
  · have e : (toHomCycle (quotientMap hS)).1.comp (homD Q.toDGModule F.toDGModule 1 H) =
        (toHomCycle (f ≫ quotientMap hS)).1 - (toHomCycle g).1 := by
      have h₁ := homD_comp (M := Q.toDGModule) (P := (cellQuotient F S hS).toDGModule) 0 1
        (toHomCycle (quotientMap hS)).1 H
      rw [show homD F.toDGModule (cellQuotient F S hS).toDGModule 0
          (toHomCycle (quotientMap hS)).1 = 0 from (toHomCycle (quotientMap hS)).2.2,
        AddMonoidHom.zero_comp, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, hπH,
        show (1 : ℤ) + 0 = 1 from rfl, hhD] at h₁
      exact h₁.symm
    change (quotientMap hS).toLinearMap (f'.toLinearMap x) = g.toLinearMap x
    rw [hf' x, AddMonoidHom.sub_apply, map_sub]
    refine (congrArg ((quotientMap hS).toLinearMap (f.toLinearMap x) - ·)
      (DFunLike.congr_fun e x)).trans ?_
    exact sub_sub_cancel _ _

/-- A map supported on a closed set of generators factors through their submodule. -/
theorem exists_factor (hS : F.IsCellClosed S) (f : Q.toDGModule ⟶ F.toDGModule)
    (hf : ∀ x, ∀ i ∉ S, combMap f x i = 0) :
    ∃ u : Q.toDGModule ⟶ (F.cellSub S hS).toDGModule, u ≫ cellIncl hS = f := by
  let v : Q.basis → S →₀ A.carrier := fun i => (genValue f i).subtypeDomain (· ∈ S)
  have hv : ∀ i, (cellIncl hS).toLinearMap (v i) = f.toLinearMap (Q.gen i).val := fun i => by
    refine (cellIncl_apply hS _).trans (Finsupp.ext fun j => ?_)
    by_cases hj : j ∈ S
    · exact Finsupp.mapDomain_apply Subtype.val_injective (v i) (⟨j, hj⟩ : S)
    · refine (Finsupp.mapDomain_of_notMem_range _ _ ?_).trans (hf _ j hj).symm
      rintro ⟨a, rfl⟩
      exact hj a.2
  refine ⟨Q.lift v (fun i j => f.map_mem (Q.gen_mem i) j.1) fun i => cellIncl_injective hS ?_,
    Q.hom_ext fun i => ?_⟩
  · refine ((cellIncl hS).map_d _).trans ((congrArg F.toDGModule.d (hv i)).trans
      ((Q.d_apply_gen f i).trans (Eq.trans ?_
        (Finsupp.apply_linearCombination A.carrier (cellIncl hS).toLinearMap v _).symm)))
    exact congrArg (fun w => Q.extend F.toDGModule w (Q.differential i)) (funext hv).symm
  · exact (congrArg (cellIncl hS).toLinearMap (Q.lift_gen _ _ _ i)).trans (hv i)

/-- A semifree module is small if every map out of it into a semifree module whose generators
fall into parts closed under the differential is homotopic to a map into finitely many parts. -/
def IsSmall (Q : SemifreeModule A) : Prop :=
  ∀ (P : SemifreeModule A) (J : Type u) (c : P.basis → J),
    (∀ i j, P.differential i j ≠ 0 → c j = c i) → ∀ f : Q.toDGModule ⟶ P.toDGModule,
      ∃ (s : Finset J) (f' : Q.toDGModule ⟶ P.toDGModule),
        IsHomotopicTo f f' ∧ ∀ x i, c i ∉ s → combMap f' x i = 0

/-- The generators of rank less than `n` are closed. -/
theorem isCellClosed_rankLT (F : SemifreeModule A) (n : ℕ) :
    F.IsCellClosed {i | F.rank i < n} :=
  fun i j (hi : F.rank i < n) h => show F.rank j < n from (F.rank_lt i j h).trans hi

/-- Into a module with generators of bounded rank, a map out of a small module is homotopic to
one supported on finitely many generators. -/
theorem IsSmall.exists_finite_support (hQ : IsSmall Q) :
    ∀ (n : ℕ) (P : SemifreeModule A), (∀ i, P.rank i < n) →
      ∀ f : Q.toDGModule ⟶ P.toDGModule, ∃ (T : Set P.basis)
        (f' : Q.toDGModule ⟶ P.toDGModule),
          T.Finite ∧ IsHomotopicTo f f' ∧ ∀ x, ∀ i ∉ T, combMap f' x i = 0 := by
  intro n
  induction n with
  | zero =>
    exact fun P hP f =>
      ⟨∅, f, Set.finite_empty, .refl f, fun x i _ => absurd (hP i) (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro P hP f
    classical
    have hL := isCellClosed_rankLT P n
    let P₁ := cellQuotient P _ hL
    obtain ⟨s, g, hg, hgs⟩ := hQ P₁ P₁.basis id (fun i j hij => absurd (P.rank_lt i.1 j.1 hij)
      (by
        have h₁ : ¬ P.rank j.1 < n := j.2
        have h₂ := hP i.1
        omega)) (f ≫ quotientMap hL)
    obtain ⟨f₁, hf₁, hf₁g⟩ := exists_lift_of_quotient hL f g hg
    obtain ⟨t, hst, ht⟩ := P.exists_finset_isCellClosed
      (s.image fun i : P₁.basis => (i.1 : P.basis))
    have hU : P.IsCellClosed ({i | P.rank i < n} ∪ t) := hL.union ht
    obtain ⟨f₂, hf₂⟩ := exists_factor hU f₁ fun x i hi => by
      have hr : ¬ P.rank i < n := fun h => hi (Or.inl h)
      have := hgs x ⟨i, hr⟩ fun h => hi (Or.inr (hst (Finset.mem_image_of_mem _ h)))
      rw [← hf₁g] at this
      exact this
    let PU := P.cellSub _ hU
    let T₀ : Set PU.basis := {i | i.1 ∈ (t : Set P.basis)}
    have hT₀ : PU.IsCellClosed T₀ := fun i j (hi : i.1 ∈ (t : Set P.basis)) h => ht hi h
    obtain ⟨T, g', hT, hg', hg's⟩ := ih (cellQuotient PU T₀ hT₀)
      (fun i => i.1.2.resolve_right i.2) (f₂ ≫ quotientMap hT₀)
    obtain ⟨f₃, hf₃, hf₃g⟩ := exists_lift_of_quotient hT₀ f₂ g' hg'
    refine ⟨(t : Set P.basis) ∪ (fun i : (cellQuotient PU T₀ hT₀).basis => i.1.1) '' T,
      f₃ ≫ cellIncl hU, t.finite_toSet.union (hT.image _), ?_, fun x i hi => ?_⟩
    · exact hf₁.trans (hf₂ ▸ hf₃.comp (cellIncl hU))
    · refine (congrArg (fun z : P.basis →₀ A.carrier => z i)
        (cellIncl_apply hU (combMap f₃ x))).trans ?_
      by_cases hiU : i ∈ {i | P.rank i < n} ∪ (t : Set P.basis)
      · refine (Finsupp.mapDomain_apply Subtype.val_injective (combMap f₃ x) (⟨i, hiU⟩ :
          PU.basis)).trans ?_
        have hiT₀ : (⟨i, hiU⟩ : PU.basis) ∉ T₀ := fun h => hi (Or.inl h)
        have := hg's x ⟨⟨i, hiU⟩, hiT₀⟩ fun h => hi (Or.inr ⟨_, h, rfl⟩)
        rw [← hf₃g] at this
        exact this
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨a, rfl⟩
        exact hiU a.2

/-- A small semifree module is a retract up to homotopy of a finite one. -/
theorem IsSmall.isRetractOfFinite (hQ : IsSmall Q) : Q.IsRetractOfFinite := by
  classical
  let X : ULift.{u} ℕ → SemifreeModule A := fun n =>
    cellQuotient Q _ (isCellClosed_rankLT Q n.down)
  let π : ∀ n, Q.toDGModule ⟶ (X n).toDGModule := fun n =>
    quotientMap (isCellClosed_rankLT Q n.down)
  let ψ : ℕ → (Q.toDGModule ⟶ (sigma X).toDGModule) := fun N =>
    ∑ n ∈ Finset.range (N + 1), π ⟨n⟩ ≫ sigmaIncl X ⟨n⟩
  have hψ : ∀ i N, Q.rank i ≤ N →
      (ψ N).toLinearMap (Q.gen i).val = (ψ (Q.rank i)).toLinearMap (Q.gen i).val := by
    intro i N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      change (∑ n ∈ Finset.range (N + 1 + 1), π ⟨n⟩ ≫ sigmaIncl X ⟨n⟩).toLinearMap _ = _
      rw [Finset.sum_range_succ, DGModule.add_apply, DGModule.comp_apply,
        show (π ⟨N + 1⟩).toLinearMap (Q.gen i).val = 0 from quotientMap_gen_of_mem
          (isCellClosed_rankLT Q (N + 1)) (show Q.rank i < N + 1 by omega),
        map_zero, add_zero]
      exact ih
  let φ : Q.toDGModule ⟶ (sigma X).toDGModule :=
    Q.lift (fun i => (ψ (Q.rank i)).toLinearMap (Q.gen i).val)
      (fun i => (ψ _).map_mem (Q.gen_mem i)) fun i => (d_apply_gen Q (ψ (Q.rank i)) i).trans (by
        rw [extend, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
        exact Finsupp.sum_congr fun j hj => congrArg ((Q.differential i j) • ·)
          (hψ j _ (Q.rank_lt i j (Finsupp.mem_support_iff.1 hj)).le))
  obtain ⟨s, φ', hφ, hφ's⟩ := hQ (sigma X) (ULift.{u} ℕ) Sigma.fst (by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    by_contra hne
    refine h (Finsupp.mapDomain_of_notMem_range _ _ ?_)
    rintro ⟨a, ha⟩
    exact hne (congrArg Sigma.fst ha).symm) φ
  let N : ULift.{u} ℕ := ⟨(s.sup ULift.down) + 1⟩
  have hN : N ∉ s := fun h =>
    absurd (Finset.le_sup (f := ULift.down) h) (Nat.not_succ_le_self _)
  let p : (sigma X).toDGModule ⟶ (X N).toDGModule :=
    sigmaDesc X fun j => if h : j = N then eqToHom (by rw [h]) else 0
  have hφp : φ ≫ p = π N := by
    refine Q.hom_ext fun i => ?_
    have hp : ∀ n, sigmaIncl X n ≫ p = if h : n = N then eqToHom (by rw [h]) else 0 :=
      sigmaIncl_desc X _
    rw [DGModule.comp_apply, lift_gen, ← DGModule.comp_apply, Preadditive.sum_comp]
    simp only [Category.assoc, hp]
    by_cases hle : N.down ≤ Q.rank i
    · rw [Finset.sum_eq_single N.down (fun n _ hn => by
          rw [dif_neg fun h => hn (congrArg ULift.down h), Limits.comp_zero])
        (fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) h), dif_pos rfl,
        eqToHom_refl, Category.comp_id]
    · rw [Finset.sum_eq_zero fun n hn => by
        rw [dif_neg fun h : (⟨n⟩ : ULift.{u} ℕ) = N => hle (by
          rw [← h]
          exact Nat.le_of_lt_succ (Finset.mem_range.1 hn)), Limits.comp_zero]]
      exact (quotientMap_gen_of_mem (isCellClosed_rankLT Q N.down)
        (show Q.rank i < N.down by omega)).symm
  have hφ'p : φ' ≫ p = 0 := DGModule.hom_ext fun x => by
    refine ((sigma X).apply_eq_extend p _).trans
      ((Finsupp.linearCombination_apply _ _).trans (Finset.sum_eq_zero fun q _ => ?_))
    by_cases hq : q.1 ∈ s
    · have hne : q.1 ≠ N := fun h => hN (h ▸ hq)
      have h₀ : p.toLinearMap ((sigma X).gen q).val = 0 := by
        refine ((sigma X).lift_gen _ _ _ _).trans ?_
        simp only [dif_neg hne]
        rfl
      exact (congrArg (_ • ·) h₀).trans (smul_zero _)
    · exact (congrArg (· • _) (hφ's x q hq)).trans (zero_smul _ _)
  have hnull : IsHomotopicTo (𝟙 Q.toDGModule ≫ π N) 0 := by
    rw [Category.id_comp, ← hφp, ← hφ'p]
    exact hφ.comp p
  obtain ⟨f₁, hf₁, hf₁0⟩ := exists_lift_of_quotient (isCellClosed_rankLT Q N.down) _ _ hnull
  obtain ⟨f₂, hf₂⟩ := exists_factor (isCellClosed_rankLT Q N.down) f₁ fun x i hi => by
    change combMap (f₁ ≫ quotientMap (isCellClosed_rankLT Q N.down)) x ⟨i, hi⟩ = 0
    rw [hf₁0]
    rfl
  obtain ⟨T, f₃, hT, hf₃, hf₃T⟩ := hQ.exists_finite_support N.down
    (Q.cellSub _ (isCellClosed_rankLT Q N.down)) (fun i => i.2) f₂
  obtain ⟨t, hst, ht⟩ := Q.exists_finset_isCellClosed (hT.toFinset.image Subtype.val)
  obtain ⟨r, hr⟩ := exists_factor ht (f₃ ≫ cellIncl (isCellClosed_rankLT Q N.down))
    fun x i hi => by
      refine (congrArg (fun z : Q.basis →₀ A.carrier => z i)
        (cellIncl_apply (isCellClosed_rankLT Q N.down) (combMap f₃ x))).trans ?_
      by_cases hiN : i ∈ {i | Q.rank i < N.down}
      · refine (Finsupp.mapDomain_apply Subtype.val_injective (combMap f₃ x)
          (⟨i, hiN⟩ : {i | Q.rank i < N.down})).trans (hf₃T x _ fun h => hi ?_)
        exact hst (Finset.mem_image.2 ⟨_, hT.mem_toFinset.2 h, rfl⟩)
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨a, rfl⟩
        exact hiN a.2
  have hid : IsHomotopicTo (𝟙 Q.toDGModule) (r ≫ cellIncl ht) := by
    rw [hr]
    exact hf₁.trans (hf₂ ▸ hf₃.comp (cellIncl (isCellClosed_rankLT Q N.down)))
  refine ⟨Q.cellSub t ht, t.finite_toSet.to_subtype, _, (toHomCycle r).2, _,
    (toHomCycle (cellIncl ht)).2, ?_⟩
  exact hid

end SemifreeModule

end DerivedGeometry
