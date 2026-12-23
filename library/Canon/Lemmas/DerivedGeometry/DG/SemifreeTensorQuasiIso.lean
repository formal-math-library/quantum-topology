import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy

/-!
# Tensor products of quasi-isomorphisms of semifree modules

Quasi-isomorphisms of semifree modules over a commutative dg algebra are homotopy equivalences,
and a homotopy in one factor gives one on the tensor product; so the tensor product of
quasi-isomorphisms is a quasi-isomorphism.

## Main results

* `DerivedGeometry.exists_semifreeTensor_lift`: maps out of the tensor product.
* `DerivedGeometry.quasiIsomorphisms_semifreeTensor`: the tensor product of quasi-isomorphisms.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {p : ℕ}
  {M N : Fin p → SemifreeModule R.obj} {S : Finset (Fin p)} {Q : DGModule R.obj}

/-- Maps of dg modules applied to a tuple of homogeneous elements. -/
noncomputable abbrev homTuple (g : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule)
    (x : ∀ a, ((M a).toDGModule).Homog) : ∀ a, ((N a).toDGModule).Homog :=
  mapTuple (M := fun a => (N a).toDGModule) (M' := fun a => (M a).toDGModule)
    (fun a => (g a).toLinearMap.toAddMonoidHom) (fun a _ _ h => (g a).map_mem h) x

/-- A multilinear map preceded by maps of dg modules in each input. -/
theorem exists_multilinearMap_homTuple (g : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule)
    (f : MultilinearMap (𝟙 R.obj) (fun a => (N a).toDGModule) S Q) :
    ∃ f' : MultilinearMap (𝟙 R.obj) (fun a => (M a).toDGModule) S Q,
      ∀ x, f'.toFun x = f.toFun (homTuple g x) := by
  have h := f.isGradedMultilinear.precomp (χ := 𝟙 R.obj) (M' := fun a => (M a).toDGModule)
    (fun a => (g a).toLinearMap.toAddMonoidHom) (fun a _ _ h => (g a).map_mem h)
    fun a r u => (g a).toLinearMap.map_smul r u
  rw [Category.id_comp] at h
  refine ⟨h.toMultilinearMap fun x => ?_, fun _ => rfl⟩
  refine (f.d_apply' (homTuple g x)).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg (fun z => _ • f.toFun z) ?_
  refine Eq.trans ?_ (mapTuple_slot (M := fun a => (N a).toDGModule)
    (M' := fun a => (M a).toDGModule) _ _ x a (x a).boundary).symm
  exact congrArg (DGModule.slot (homTuple g x) a)
    (DGModule.Homog.ext rfl ((g a).map_d (x a).val).symm)

/-- A linear map of degree zero agrees with a multilinear map along the universal one once it
does on tuples of generators. -/
theorem comp_semifreeTensorMap_eq
    (L : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier →ₗ[R.obj.carrier] Q.carrier)
    (hL : ∀ {n : ℤ} {x}, x ∈ (semifreeTensor (𝟙 R.obj) M S).toDGModule.deg n → L x ∈ Q.deg n)
    {f : (∀ a, ((M a).toDGModule).Homog) → Q.carrier}
    (hf : IsGradedMultilinear (𝟙 R.obj) (fun a => (M a).toDGModule) S Q 0 0 f)
    (h : ∀ i : Gens M S, L ((semifreeTensor (𝟙 R.obj) M S).gen i).val = f (genTuple i))
    (x : ∀ a, ((M a).toDGModule).Homog) :
    L ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) = f x := by
  have h' := (semifreeTensorMap (𝟙 R.obj) M S).isGradedMultilinear.postcomp (χ := 𝟙 R.obj)
    L.toAddMonoidHom hL fun r v => L.map_smul r v
  rw [Category.comp_id] at h'
  refine sub_eq_zero.1 ((h'.sub hf).eq_zero (fun i => sub_eq_zero.2 ?_) x)
  exact (congrArg L (semifreeTensorMap_genTuple _ _ _ i)).trans (h i)

/-- A multilinear map factors through the tensor product. -/
theorem exists_semifreeTensor_lift
    (f : MultilinearMap (𝟙 R.obj) (fun a => (M a).toDGModule) S Q) :
    ∃ L : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ Q,
      ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) = f.toFun x := by
  let T := semifreeTensor (𝟙 R.obj) M S
  let v : T.basis → Q.carrier := fun i => f.toFun (genTuple i)
  have hv : ∀ i, v i ∈ Q.deg (T.degree i) := fun i =>
    (congrArg (fun n => v i ∈ Q.deg n) (sum_degree_genTuple i)).mp (f.mem' _)
  let L₀ : T.toDGModule.carrier →ₗ[R.obj.carrier] Q.carrier := T.extend Q v
  have hL₀ : ∀ x, L₀ ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) = f.toFun x :=
    comp_semifreeTensorMap_eq L₀ (T.extend_mem hv) f.isGradedMultilinear fun i =>
      (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  refine ⟨T.lift v hv fun i => ?_, hL₀⟩
  have h : L₀ (T.toDGModule.d (T.gen i).val) = Q.d (v i) := by
    rw [← semifreeTensorMap_genTuple (𝟙 R.obj) M S i, MultilinearMap.d_apply', map_sum]
    refine Eq.trans ?_ (f.d_apply' (genTuple i)).symm
    exact Finset.sum_congr rfl fun a _ => (map_zsmul L₀ _ _).trans (by rw [hL₀])
  exact h.symm.trans (congrArg L₀ (T.d_gen i))

/-- Maps out of the tensor product that agree on the values of the universal map are equal. -/
theorem semifreeTensor_hom_ext {L L' : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ Q}
    (h : ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) =
      L'.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x)) : L = L' :=
  SemifreeModule.hom_ext _ fun i => by
    have e := semifreeTensorMap_genTuple (𝟙 R.obj) M S i
    rw [← e]
    exact h (genTuple i)

section Homotopy

open DGModule (slot)

variable {e e' : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule}
  (f : MultilinearMap (𝟙 R.obj) (fun a => (N a).toDGModule) S Q) {c : Fin p} (hc : c ∈ S)
  {h : (M c).toDGModule.carrier →+ (N c).toDGModule.carrier}
  (hh : h ∈ DGModule.gradedHom (M c).toDGModule (N c).toDGModule 1)

variable (e) in
/-- The tuple of values with the homotopy in one input. -/
noncomputable abbrev homotopyTuple (x : ∀ a, ((M a).toDGModule).Homog) : ∀ a, ((N a).toDGModule).Homog :=
  slot (homTuple e x) c ⟨(x c).degree + 1, h (x c).val, hh.1 (x c).mem⟩

variable (e) in
/-- The values with the homotopy in one input, with the sign of moving it there. -/
noncomputable def homotopyValue (x : ∀ a, ((M a).toDGModule).Homog) : Q.carrier :=
  ((before S c fun b => (x b).degree).negOnePow : ℤ) • f.toFun (homotopyTuple e hh x)

include hc in
/-- The values with the homotopy in one input are graded multilinear of degree and parity one. -/
theorem isGradedMultilinear_homotopyValue :
    IsGradedMultilinear (𝟙 R.obj) (fun a => (M a).toDGModule) S Q 1 1
      (homotopyValue e f hh) := by
  classical
  have hdeg : ∀ x, (fun b => (homotopyTuple e hh x b).degree) =
      Function.update (fun b => (x b).degree) c ((x c).degree + 1) := fun x =>
    DGModule.degree_slot (homTuple e x) c _
  have hne : ∀ (x : ∀ a, ((M a).toDGModule).Homog) {a : Fin p} (z : (M a).toDGModule.Homog),
      a ≠ c → homotopyTuple e hh (slot x a z) = slot (homotopyTuple e hh x) a
        ⟨z.degree, (e a).toLinearMap z.val, (e a).map_mem z.mem⟩ := by
    intro x a z hac
    funext b
    rcases eq_or_ne b a with rfl | hba
    · simp [homotopyTuple, homTuple, mapTuple, slot, hac]
    · rcases eq_or_ne b c with rfl | hbc
      · simp only [homotopyTuple, slot, Function.update_self, Function.update_of_ne hba]
      · simp [homotopyTuple, homTuple, mapTuple, slot, hba, hbc]
  have hat : ∀ (x : ∀ a, ((M a).toDGModule).Homog) (z : (M c).toDGModule.Homog),
      homotopyTuple e hh (slot x c z) =
        slot (homTuple e x) c ⟨z.degree + 1, h z.val, hh.1 z.mem⟩ := by
    intro x z
    funext b
    rcases eq_or_ne b c with rfl | hbc
    · simp only [homotopyTuple, slot, Function.update_self]
    · simp [homotopyTuple, homTuple, mapTuple, slot, hbc]
  refine ⟨fun x => zsmul_mem ?_ _, fun {x y} hxy => ?_, fun {a} ha x n u v hu hv => ?_,
    fun {a} ha x m r hr => ?_⟩
  · have h₁ := f.mem' (homotopyTuple e hh x)
    rw [hdeg, Koszul.sum_update _ hc] at h₁
    convert h₁ using 2
    ring
  · refine congrArg₂ (fun (z : ℤ) (w : Q.carrier) => z • w) ?_ (f.congr' fun b hb => ?_)
    · exact congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (Finset.sum_congr rfl fun b hb => by
        simp only [hxy b hb])
    · rcases eq_or_ne b c with rfl | hbc
      · simp [homotopyTuple, slot, hxy b hb]
      · simp [homotopyTuple, homTuple, mapTuple, slot, hbc, hxy b hb]
  · have hb : ∀ z : (M a).toDGModule.Homog, z.degree = n →
        (fun b => (slot x a z b).degree) = Function.update (fun b => (x b).degree) a n :=
      fun z hz => by rw [DGModule.degree_slot, hz]
    simp only [homotopyValue, hb ⟨n, _, add_mem hu hv⟩ rfl, hb ⟨n, u, hu⟩ rfl,
      hb ⟨n, v, hv⟩ rfl, ← smul_add]
    congr 1
    rcases eq_or_ne a c with rfl | hac
    · rw [hat, hat, hat]
      refine Eq.trans ?_ (f.map_add' ha (homTuple e x) _ _ (hh.1 hu) (hh.1 hv))
      exact congrArg (fun z => f.toFun (slot (homTuple e x) a z))
        (DGModule.Homog.ext rfl (map_add h u v))
    · rw [hne _ _ hac, hne _ _ hac, hne _ _ hac]
      refine Eq.trans ?_
        (f.map_add' ha (homotopyTuple e hh x) _ _ ((e a).map_mem hu) ((e a).map_mem hv))
      exact congrArg (fun z => f.toFun (slot (homotopyTuple e hh x) a z))
        (DGModule.Homog.ext rfl (map_add (e a).toLinearMap u v))
  · rw [homotopyValue, homotopyValue, DGModule.degree_slot, DGModule.Homog.smul_degree,
      Koszul.before_update c _ ha, add_sub_cancel_right,
      smul_comm ((𝟙 R.obj : R.obj ⟶ R.obj).toAlgHom r)]
    rcases eq_or_ne a c with rfl | hac
    · rw [hat]
      have hs : f.toFun (slot (homTuple e x) a
            ⟨((x a).smul r hr).degree + 1, h ((x a).smul r hr).val, hh.1 ((x a).smul r hr).mem⟩) =
          (((1 * m : ℤ)).negOnePow : ℤ) •
            f.toFun (slot (homotopyTuple e hh x) a ((homotopyTuple e hh x a).smul r hr)) := by
        have hv : h ((x a).smul r hr).val = (((1 * m : ℤ)).negOnePow : ℤ) • (r • h (x a).val) :=
          hh.2 hr _
        refine Eq.trans ?_ (f.map_zsmul ha (homotopyTuple e hh x) _ _
          ((homotopyTuple e hh x a).smul r hr).mem)
        refine congrArg f.toFun ?_
        simp only [homotopyTuple, slot, Function.update_idem, Function.update_self]
        exact congrArg _ (DGModule.Homog.ext
          (by simp only [DGModule.Homog.smul_degree]; ring) hv)
      rw [hs, f.map_smul' ha, hdeg, Koszul.before_update a _ ha, if_neg (lt_irrefl a),
        add_zero, sign_smul_smul, sign_smul_smul, sign_smul_smul]
      exact congrArg₂ (fun (z : ℤ) (w : Q.carrier) => z • w)
        (negOnePow_congr_of_eq 0 (by rw [if_neg (lt_irrefl a)]; ring)) rfl
    · rw [hne _ _ hac]
      have hs : slot (homotopyTuple e hh x) a ⟨((x a).smul r hr).degree,
            (e a).toLinearMap ((x a).smul r hr).val, (e a).map_mem ((x a).smul r hr).mem⟩ =
          slot (homotopyTuple e hh x) a ((homotopyTuple e hh x a).smul r hr) := by
        refine congrArg (slot _ a) (DGModule.Homog.ext ?_ ?_)
        · simp [homotopyTuple, homTuple, mapTuple, slot, hac]
        · refine ((e a).toLinearMap.map_smul r (x a).val).trans ?_
          simp [homotopyTuple, homTuple, mapTuple, slot, hac]
      rw [hs, f.map_smul' ha, hdeg, Koszul.before_update a _ hc, sign_smul_smul, sign_smul_smul]
      refine congrArg₂ (fun (z : ℤ) (w : Q.carrier) => z • w) ?_ rfl
      rcases lt_or_gt_of_ne hac with h' | h'
      · rw [if_pos h', if_neg h'.asymm]
        exact negOnePow_congr_of_eq 0 (by ring)
      · rw [if_neg h'.asymm, if_pos h']
        exact negOnePow_congr_of_eq 0 (by ring)

include hc in
/-- The boundary of the values with the homotopy in one input and the values with it after the
differential give the difference of the values. -/
theorem d_homotopyValue_add (hne : ∀ a ∈ S, a ≠ c → e' a = e a)
    (hd : ∀ u, (e' c).toLinearMap u - (e c).toLinearMap u =
      (N c).toDGModule.d (h u) + h ((M c).toDGModule.d u))
    (x : ∀ a, ((M a).toDGModule).Homog) :
    Q.d (homotopyValue e f hh x) + ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) •
        homotopyValue e f hh (slot x a (x a).boundary) =
      f.toFun (homTuple e' x) - f.toFun (homTuple e x) := by
  classical
  let β (a : Fin p) : ℤ := before S a fun b => (x b).degree
  let y := homotopyTuple e hh x
  have hy : ∀ a, before S a (fun b => (y b).degree) = β a + if c < a then 1 else 0 := fun a => by
    rw [show (fun b => (y b).degree) = _ from DGModule.degree_slot (homTuple e x) c _,
      Koszul.before_update a _ hc]
    simp [β, homTuple, mapTuple]
  have hbd : ∀ a, before S c (fun b => (slot x a (x a).boundary b).degree) =
      if a ∈ S then β c + (if a < c then -1 else 0) else
        before S c (fun b => (slot x a (x a).boundary b).degree) := fun a => by
    split_ifs with ha h₁
    all_goals try rfl
    all_goals
      rw [DGModule.degree_slot, Koszul.before_update c _ ha, DGModule.Homog.boundary_degree]
      simp [β, h₁]
  rw [show Q.d (homotopyValue e f hh x) = _ from map_zsmul Q.d _ _, f.d_apply', Finset.smul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single c]
  · have e₁ : slot y c (y c).boundary = slot (homTuple e x) c
        ⟨(x c).degree, (N c).toDGModule.d (h (x c).val),
          (add_sub_cancel_right (x c).degree 1) ▸ (N c).toDGModule.d_mem (hh.1 (x c).mem)⟩ := by
      simp only [y, homotopyTuple, slot, Function.update_idem, Function.update_self]
      exact congrArg _ (DGModule.Homog.ext (by simp) rfl)
    have hm : h ((M c).toDGModule.d (x c).val) ∈ (N c).toDGModule.deg (x c).degree :=
      (sub_add_cancel (x c).degree 1) ▸ hh.1 ((M c).toDGModule.d_mem (x c).mem)
    have e₂ : homotopyTuple e hh (slot x c (x c).boundary) =
        slot (homTuple e x) c ⟨(x c).degree, h ((M c).toDGModule.d (x c).val), hm⟩ := by
      funext b
      rcases eq_or_ne b c with rfl | hb
      · simp only [homotopyTuple, slot, Function.update_self]
        exact DGModule.Homog.ext (by simp) rfl
      · simp [homotopyTuple, homTuple, mapTuple, slot, hb]
    rw [homotopyValue, e₁, e₂, hy, hbd, if_pos hc, if_neg (lt_irrefl c), if_neg (lt_irrefl c),
      add_zero, sign_smul_smul, sign_smul_smul,
      negOnePow_congr_of_eq (m := β c + β c) (n := 0) (β c) (by ring), Int.negOnePow_zero,
      Units.val_one, one_smul, one_smul, ← f.map_add' hc, eq_sub_iff_add_eq]
    have e₃ : slot (homTuple e x) c (homTuple e x c) = homTuple e x := Function.update_eq_self _ _
    have e₄ : homTuple e' x = fun b => if b ∈ S then slot (homTuple e x) c (homTuple e' x c) b
        else homTuple e' x b := by
      funext b
      split_ifs with hb
      · rcases eq_or_ne b c with rfl | hbc
        · simp [slot]
        · simp [homTuple, mapTuple, slot, hbc, hne b hb hbc]
      · rfl
    nth_rewrite 2 [← e₃]
    refine (f.map_add' hc (homTuple e x) _ _ _ (homTuple e x c).mem).symm.trans ?_
    refine f.congr' fun b hb => ?_
    rw [congrFun e₄ b, if_pos hb]
    have hval : (N c).toDGModule.d (h (x c).val) + h ((M c).toDGModule.d (x c).val) +
        (homTuple e x c).val = (homTuple e' x c).val :=
      (congrArg (· + (e c).toLinearMap (x c).val) (hd (x c).val).symm).trans (sub_add_cancel _ _)
    refine congrFun (congrArg (slot (homTuple e x) c) ?_) b
    exact DGModule.Homog.ext rfl hval
  · intro a ha hac
    have e₁ : homotopyTuple e hh (slot x a (x a).boundary) = slot y a (y a).boundary := by
      funext b
      rcases eq_or_ne b a with rfl | hba
      · simp only [y, homotopyTuple, homTuple, mapTuple, slot, Function.update_self,
          Function.update_of_ne hac]
        exact DGModule.Homog.ext rfl ((e b).map_d _)
      · rcases eq_or_ne b c with rfl | hbc
        · simp only [y, homotopyTuple, slot, Function.update_self, Function.update_of_ne hba]
        · simp [y, homotopyTuple, homTuple, mapTuple, slot, hba, hbc]
    rw [homotopyValue, e₁, hbd, if_pos ha, hy, sign_smul_smul, sign_smul_smul, ← add_smul]
    refine smul_eq_zero_of_left ?_ _
    rcases lt_or_gt_of_ne hac with hlt | hlt
    · rw [if_pos hlt, if_neg hlt.asymm, negOnePow_congr_of_eq
        (m := β a + (β c + -1)) (n := β c + (β a + 0) + 1) (-1) (by ring),
        Int.negOnePow_succ, Units.val_neg, add_neg_cancel]
    · rw [if_neg hlt.asymm, if_pos hlt, negOnePow_congr_of_eq
        (m := β c + (β a + 1)) (n := β a + (β c + 0) + 1) 0 (by ring),
        Int.negOnePow_succ, Units.val_neg, neg_add_cancel]
  · exact fun hn => absurd hc hn

include hc hh in
/-- A homotopy in one input gives the same map on homology out of the tensor product. -/
theorem sub_mem_boundaries_of_homotopy (hne : ∀ a ∈ S, a ≠ c → e' a = e a)
    (hd : ∀ u, (e' c).toLinearMap u - (e c).toLinearMap u =
      (N c).toDGModule.d (h u) + h ((M c).toDGModule.d u))
    (L L' : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ Q)
    (hL : ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) =
      f.toFun (homTuple e x))
    (hL' : ∀ x, L'.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) =
      f.toFun (homTuple e' x))
    {n : ℤ} {v : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier}
    (hv : v ∈ (semifreeTensor (𝟙 R.obj) M S).toDGModule.cycles n) :
    L'.toLinearMap v - L.toLinearMap v ∈ Q.boundaries n := by
  let T := semifreeTensor (𝟙 R.obj) M S
  let G := homotopyValue e f hh
  have hG := isGradedMultilinear_homotopyValue (e := e) f hc hh
  let H₀ : (T.basis →₀ R.obj.carrier) →+ Q.carrier :=
    (T.extend Q fun i => G (genTuple i)).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Twist.twist R.obj))
  let H : T.toDGModule.carrier →+ Q.carrier := H₀
  have hGm : ∀ i : T.basis, G (genTuple i) ∈ Q.deg (T.degree i + 1) := fun i =>
    (congrArg (fun z => G (genTuple i) ∈ Q.deg (z + 1)) (sum_degree_genTuple i)).mp (hG.mem _)
  have hH_single : ∀ i r, H₀ (Finsupp.single i r) = Twist.twist R.obj r • G (genTuple i) := fun i r => by
    show T.extend Q _ (Finsupp.mapRange.addMonoidHom (Twist.twist R.obj) (Finsupp.single i r)) = _
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      Finsupp.linearCombination_single]
  have hHmem : ∀ {m : ℤ} {w : T.toDGModule.carrier}, w ∈ T.toDGModule.deg m →
      H w ∈ Q.deg (m + 1) := by
    intro m w hw
    let w' : T.basis →₀ R.obj.carrier := w
    have hw' : ∀ i, w' i ∈ R.obj.deg (m - T.degree i) := hw
    show H₀ w' ∈ _
    rw [← w'.sum_single, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [hH_single]
    have h₁ := Q.smul_mem (Twist.twist_mem (hw' i)) (hGm i)
    rwa [show m - T.degree i + (T.degree i + 1) = m + 1 by ring] at h₁
  have hHsmul : ∀ {m : ℤ} {r : R.obj.carrier}, r ∈ R.obj.deg m → ∀ w : T.toDGModule.carrier,
      H (r • w) = (m.negOnePow : ℤ) • (r • H w) := by
    intro m r hr w
    let w' : T.basis →₀ R.obj.carrier := w
    show H₀ (r • w') = (m.negOnePow : ℤ) • (r • H₀ w')
    induction w' using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | single i s =>
      rw [Finsupp.smul_single, smul_eq_mul, hH_single, hH_single, Twist.twist_mul,
        Twist.twist_apply hr, smul_mul_assoc, smul_assoc, mul_smul]
  have hHuniv : ∀ x, H ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) = G x := by
    refine fun x => sub_eq_zero.1 (IsGradedMultilinear.eq_zero (c := (1 : ℤ)) (s := (1 : ℤ))
      (f := fun y => H ((semifreeTensorMap (𝟙 R.obj) M S).toFun y) - G y)
      (IsGradedMultilinear.sub ?_ hG) (fun i => sub_eq_zero.2 ?_) x)
    · have hu := (semifreeTensorMap (𝟙 R.obj) M S).isGradedMultilinear
      refine ⟨fun x => ?_, fun hxy => congrArg H (hu.congr hxy), fun ha x _ u w hu' hw => ?_,
        fun {a} ha x m r hr => ?_⟩
      · exact hHmem (by simpa using hu.mem x)
      · rw [hu.map_add ha x u w hu' hw, map_add]
      · rw [hu.map_smul ha x r hr, map_zsmul,
          hHsmul (r := (𝟙 R.obj : R.obj ⟶ R.obj).toAlgHom r) hr, sign_smul_smul]
        exact congrArg₂ (fun (z : ℤ) (w : Q.carrier) => z • w)
          (congrArg (fun z : ℤ => (z.negOnePow : ℤ)) (by ring)) rfl
    · refine (congrArg H (semifreeTensorMap_genTuple _ _ _ i)).trans ((hH_single i 1).trans ?_)
      rw [Twist.twist_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero, Units.val_one,
        one_smul, one_smul]
  let Φ : T.toDGModule.carrier →+ Q.carrier :=
    Q.d.comp H + H.comp T.toDGModule.d - (L' - L).toLinearMap.toAddMonoidHom
  have hΦgen : ∀ i, Φ (T.gen i).val = 0 := fun i => by
    have he := semifreeTensorMap_genTuple (𝟙 R.obj) M S i
    simp only [Φ, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, DGModule.sub_apply]
    rw [← he, hHuniv, MultilinearMap.d_apply', map_sum, hL, hL']
    simp only [map_zsmul, hHuniv]
    exact sub_eq_zero.2 (d_homotopyValue_add (e := e) (e' := e') f hc hh hne hd _)
  have hΦ : ∀ w, Φ w = 0 := by
    have hsmul : ∀ {m : ℤ} {r : R.obj.carrier}, r ∈ R.obj.deg m → ∀ w,
        Φ (r • w) = r • Φ w := by
      intro m r hr w
      simp only [Φ, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe, map_smul]
      rw [hHsmul hr, map_zsmul, Q.d_smul _ hr, T.toDGModule.d_smul _ hr, map_add, map_zsmul,
        hHsmul hr, hHsmul (R.obj.d_mem hr)]
      simp only [smul_add, smul_sub, sign_smul_smul]
      rw [negOnePow_congr_of_eq (m := m + m) (n := 0) m (by ring),
        negOnePow_congr_of_eq (m := m - 1) (n := m + 1) (-1) (by ring), Int.negOnePow_succ,
        Units.val_neg, Int.negOnePow_zero, Units.val_one, one_smul, one_smul, neg_smul]
      abel
    let Φ' : (T.basis →₀ R.obj.carrier) →+ Q.carrier := Φ
    suffices hz : Φ' = 0 from fun w => DFunLike.congr_fun hz w
    refine Finsupp.addHom_ext fun i s => ?_
    induction s using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => rw [Finsupp.single_zero, map_zero, map_zero]
    | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
    | @homogeneous m a =>
      have h₁ := (hsmul a.2 (T.gen i).val).trans (by rw [hΦgen, smul_zero])
      refine Eq.trans (congrArg Φ' ?_) h₁
      change _ = (a : R.obj.carrier) • Finsupp.single i (1 : R.obj.carrier)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨H v, hHmem hv.1, ?_⟩
  have h₂ := sub_eq_zero.1 (hΦ v)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, LinearMap.toAddMonoidHom_coe,
    DGModule.sub_apply, show T.toDGModule.d v = 0 from hv.2, map_zero, add_zero] at h₂
  exact h₂

end Homotopy

/-- Endomorphisms homotopic to the identity in every input give, on the tensor product, a map
that is the identity on homology. -/
theorem sub_self_mem_boundaries {e : ∀ a, (M a).toDGModule ⟶ (M a).toDGModule}
    (he : ∀ a ∈ S, ∃ h ∈ DGModule.gradedHom (M a).toDGModule (M a).toDGModule 1, ∀ u,
      (e a).toLinearMap u - u = (M a).toDGModule.d (h u) + h ((M a).toDGModule.d u))
    (L : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ (semifreeTensor (𝟙 R.obj) M S).toDGModule)
    (hL : ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) =
      (semifreeTensorMap (𝟙 R.obj) M S).toFun (homTuple e x))
    {n : ℤ} {v : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier}
    (hv : v ∈ (semifreeTensor (𝟙 R.obj) M S).toDGModule.cycles n) :
    L.toLinearMap v - v ∈ (semifreeTensor (𝟙 R.obj) M S).toDGModule.boundaries n := by
  classical
  let f := semifreeTensorMap (𝟙 R.obj) M S
  let eU (U : Finset (Fin p)) (a : Fin p) : (M a).toDGModule ⟶ (M a).toDGModule :=
    if a ∈ U then e a else 𝟙 _
  have hlift : ∀ U, ∃ K : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶
      (semifreeTensor (𝟙 R.obj) M S).toDGModule,
      ∀ x, K.toLinearMap (f.toFun x) = f.toFun (homTuple (eU U) x) := fun U => by
    obtain ⟨f', hf'⟩ := exists_multilinearMap_homTuple (eU U) f
    obtain ⟨K, hK⟩ := exists_semifreeTensor_lift f'
    exact ⟨K, fun x => (hK x).trans (hf' x)⟩
  choose K hK using hlift
  have key : ∀ U, U ⊆ S → (K U).toLinearMap v - v ∈
      (semifreeTensor (𝟙 R.obj) M S).toDGModule.boundaries n := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have h₀ : K ∅ = 𝟙 _ := semifreeTensor_hom_ext fun x => (hK ∅ x).trans
        (f.congr' fun a _ => DGModule.Homog.ext rfl (by simp [eU, homTuple, mapTuple]))
      rw [h₀, DGModule.id_apply, sub_self]
      exact zero_mem _
    | insert c U hcU ih =>
      intro hU
      rw [Finset.insert_subset_iff] at hU
      obtain ⟨h, hh, hd⟩ := he c hU.1
      have h₁ := sub_mem_boundaries_of_homotopy (e := eU U) (e' := eU (insert c U)) f hU.1 hh
        (fun a _ hac => by simp [eU, hac])
        (fun u => by simpa [eU, hcU] using hd u) (K U) (K (insert c U)) (hK U) (hK _) hv
      have h₂ := add_mem h₁ (ih hU.2)
      rwa [sub_add_sub_cancel] at h₂
  have hS : L = K S := semifreeTensor_hom_ext fun x => by
    have hcongr : f.toFun (homTuple (eU S) x) = f.toFun (homTuple e x) :=
      f.congr' fun a ha => DGModule.Homog.ext rfl (by simp [eU, homTuple, mapTuple, ha])
    exact (hL x).trans ((hK S x).trans hcongr).symm
  rw [hS]
  exact key S subset_rfl

/-- The tensor product of quasi-isomorphisms of semifree modules is a quasi-isomorphism. -/
theorem quasiIsomorphisms_semifreeTensor (g : ∀ a, (M a).toDGModule ⟶ (N a).toDGModule)
    (hg : ∀ a ∈ S, DGModule.quasiIsomorphisms R.obj (g a))
    (L : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ (semifreeTensor (𝟙 R.obj) N S).toDGModule)
    (hL : ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) =
      (semifreeTensorMap (𝟙 R.obj) N S).toFun (homTuple g x)) :
    DGModule.quasiIsomorphisms R.obj L := by
  classical
  have h : ∀ a, ∃ g' : (N a).toDGModule ⟶ (M a).toDGModule, a ∈ S →
      (∃ h ∈ DGModule.gradedHom (M a).toDGModule (M a).toDGModule 1, ∀ u,
        (g a ≫ g').toLinearMap u - u = (M a).toDGModule.d (h u) + h ((M a).toDGModule.d u)) ∧
      ∃ h ∈ DGModule.gradedHom (N a).toDGModule (N a).toDGModule 1, ∀ u,
        (g' ≫ g a).toLinearMap u - u = (N a).toDGModule.d (h u) + h ((N a).toDGModule.d u) :=
    fun a => by
      by_cases ha : a ∈ S
      · obtain ⟨g', h'⟩ := DGModule.exists_homotopy_inverse (hg a ha)
        exact ⟨g', fun _ => h'⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose g' hg' using h
  obtain ⟨f', hf'⟩ := exists_multilinearMap_homTuple g' (semifreeTensorMap (𝟙 R.obj) M S)
  obtain ⟨L', hL'⟩ := exists_semifreeTensor_lift f'
  replace hL' := fun x => (hL' x).trans (hf' x)
  have h₁ : ∀ n, ∀ v ∈ (semifreeTensor (𝟙 R.obj) M S).toDGModule.cycles n,
      L'.toLinearMap (L.toLinearMap v) - v ∈
        (semifreeTensor (𝟙 R.obj) M S).toDGModule.boundaries n := fun n v hv =>
    sub_self_mem_boundaries (e := fun a => g a ≫ g' a) (fun a ha => (hg' a ha).1) (L ≫ L')
      (fun x => (congrArg L'.toLinearMap (hL x)).trans (hL' _)) hv
  have h₂ : ∀ n, ∀ v ∈ (semifreeTensor (𝟙 R.obj) N S).toDGModule.cycles n,
      L.toLinearMap (L'.toLinearMap v) - v ∈
        (semifreeTensor (𝟙 R.obj) N S).toDGModule.boundaries n := fun n v hv =>
    sub_self_mem_boundaries (e := fun a => g' a ≫ g a) (fun a ha => (hg' a ha).2) (L' ≫ L)
      (fun x => (congrArg L.toLinearMap (hL' x)).trans (hL _)) hv
  intro n
  refine ⟨fun y hy => ⟨_, DGModule.map_mem_cycles L' hy, h₂ n y hy⟩, fun x hx hb => ?_⟩
  have h₃ := sub_mem (DGModule.map_mem_boundaries L' hb) (h₁ n x hx)
  rwa [sub_sub_cancel] at h₃

end DerivedGeometry
