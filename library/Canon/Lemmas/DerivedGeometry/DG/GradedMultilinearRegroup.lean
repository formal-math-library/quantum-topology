import Canon.Lemmas.DerivedGeometry.DG.SemifreeMultilinear

/-!
# Regrouping the inputs of a graded multilinear map

A family of multilinear maps of dg modules along a pointed map followed by a graded multilinear
map out of their targets is graded multilinear, and the alternating sums of the values with the
differential applied to one input agree up to the sign of regrouping.

## Main definitions and results

* `DerivedGeometry.regroupValue f g S`: the regrouped map.
* `DerivedGeometry.IsGradedMultilinear.regroup`: it is graded multilinear.
* `DerivedGeometry.IsGradedMultilinear.sum_regroup_boundary`: the sums with the differential.
* `DerivedGeometry.existsUnique_comp_eq`: multilinear maps out of semifree modules whose
  generators are the values of a family on tuples of generators.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B C : CommDGAlgCat.{u} k} {φ : A.obj ⟶ B.obj}
  {ψ : B.obj ⟶ C.obj} {p q : ℕ} {M : Fin p → DGModule A.obj} {N : Fin q → DGModule B.obj}
  {K : DGModule C.obj} {α : Fin p → Option (Fin q)}

/-- A family of multilinear maps followed by a function of their values, with the sign of
regrouping. -/
def regroupValue (f : ∀ j, MultilinearMap φ M (fibre α j) (N j))
    (g : (∀ j, (N j).Homog) → K.carrier) (S : Finset (Fin p)) (x : ∀ a, (M a).Homog) : K.carrier :=
  ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • g (MultilinearMap.values f x)

variable (f : ∀ j, MultilinearMap φ M (fibre α j) (N j)) {T : Finset (Fin q)}
  {S : Finset (Fin p)} (hS : IsPreimage α T S) {g : (∀ j, (N j).Homog) → K.carrier}

/-- The degree of a value after one input is changed. -/
lemma value_slot_mem {a : Fin p} {j : Fin q} (ha : α a = some j) (x : ∀ b, (M b).Homog) {n : ℤ}
    (w : (M a).carrier) (hw : w ∈ (M a).deg n) :
    (f j).toFun (DGModule.slot x a ⟨n, w, hw⟩) ∈
      (N j).deg (n - (x a).degree + ∑ b ∈ fibre α j, (x b).degree) := by
  have h := (f j).mem' (DGModule.slot x a ⟨n, w, hw⟩)
  rwa [MultilinearMap.sum_slot_degree ha] at h

/-- The values of the family after one input is changed. -/
lemma values_slot_eq {a : Fin p} {j : Fin q} (ha : α a = some j) (x : ∀ b, (M b).Homog) {n : ℤ}
    (w : (M a).carrier) (hw : w ∈ (M a).deg n) :
    MultilinearMap.values f (DGModule.slot x a ⟨n, w, hw⟩) =
      DGModule.slot (MultilinearMap.values f x) j ⟨_, _, value_slot_mem f ha x w hw⟩ := by
  rw [MultilinearMap.values_slot f ha]
  refine congrArg (DGModule.slot (MultilinearMap.values f x) j) (DGModule.Homog.ext ?_ rfl)
  exact MultilinearMap.sum_slot_degree ha x _

include hS in
/-- Regrouping keeps graded multilinearity. -/
theorem IsGradedMultilinear.regroup (hg : IsGradedMultilinear ψ N T K 0 0 g) :
    IsGradedMultilinear (φ ≫ ψ) M S K 0 0 (regroupValue f g S) := by
  refine ⟨fun x => ?_, fun {x y} h => ?_, fun {a} haS x n u v hu hv => ?_,
    fun {a} haS x e r hr => ?_⟩
  · refine zsmul_mem ?_ _
    have h := hg.mem (MultilinearMap.values f x)
    have e : ∑ j ∈ T, (MultilinearMap.values f x j).degree = ∑ a ∈ S, (x a).degree :=
      hS.sum fun a => (x a).degree
    rwa [e] at h
  · have hc : crossing α S (fun a => (x a).degree) = crossing α S fun a => (y a).degree :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
        simp only [h a ha, h b hb]
    have hv : g (MultilinearMap.values f x) = g (MultilinearMap.values f y) :=
      hg.congr fun j hj => by
        have hj' : ∀ a ∈ fibre α j, x a = y a := fun a ha => h a (hS.mem hj (mem_fibre.1 ha))
        exact DGModule.Homog.ext (Finset.sum_congr rfl fun a ha => congrArg _ (hj' a ha))
          ((f j).congr' hj')
    rw [regroupValue, regroupValue, hc, hv]
  · obtain ⟨j, hj, ha⟩ := (hS a).1 haS
    have h1 := (f j).map_add' (mem_fibre.2 ha) x u v hu hv
    simp only [regroupValue, values_slot_eq f ha, DGModule.degree_slot]
    rw [← smul_add, ← hg.map_add hj _ _ _ (value_slot_mem f ha x u hu) (value_slot_mem f ha x v hv)]
    congr 2
    exact congrArg (DGModule.slot _ j) (DGModule.Homog.ext rfl h1)
  · obtain ⟨j, hj, ha⟩ := (hS a).1 haS
    let c : ℤ := ((e * before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ)
    have hr' : c • φ.toAlgHom r ∈ B.obj.deg e := zsmul_mem (φ.map_mem hr) c
    have hval : MultilinearMap.values f (DGModule.slot x a ((x a).smul r hr)) =
        DGModule.slot (MultilinearMap.values f x) j
          ((MultilinearMap.values f x j).smul (c • φ.toAlgHom r) hr') := by
      rw [MultilinearMap.values_slot f ha]
      refine congrArg (DGModule.slot (MultilinearMap.values f x) j) (DGModule.Homog.ext ?_ ?_)
      · change ∑ b ∈ fibre α j, _ = e + ∑ b ∈ fibre α j, (x b).degree
        rw [MultilinearMap.sum_slot_degree ha]
        simp
      · exact ((f j).map_smul' (mem_fibre.2 ha) x r hr).trans (smul_assoc c _ _).symm
    simp only [regroupValue]
    rw [hval, hg.map_smul hj, DGModule.degree_slot, DGModule.Homog.smul_degree, add_zero,
      add_zero, _root_.map_zsmul, smul_assoc]
    simp only [MultilinearMap.degree_values, c, sign_smul_smul]
    rw [show (φ ≫ ψ).toAlgHom r = ψ.toAlgHom (φ.toAlgHom r) from rfl,
      smul_comm (ψ.toAlgHom (φ.toAlgHom r))
        ((crossing α S fun b => (x b).degree).negOnePow : ℤ), sign_smul_smul]
    refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) (sign_congr ?_) rfl
    have h := crossing_add_before hS hj ha (fun b => (x b).degree) e
    push_cast at h ⊢
    linear_combination (norm := ring_nf) h

include hS in
/-- The alternating sums with the differential applied to one input, before and after
regrouping. -/
theorem IsGradedMultilinear.sum_regroup_boundary (hg : IsGradedMultilinear ψ N T K 0 0 g)
    (x : ∀ a, (M a).Homog) :
    ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) •
        regroupValue f g S (DGModule.slot x a (x a).boundary) =
      ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • ∑ j ∈ T,
        ((before T j fun i => (MultilinearMap.values f x i).degree).negOnePow : ℤ) •
          g (DGModule.slot (MultilinearMap.values f x) j
            (MultilinearMap.values f x j).boundary) := by
  classical
  rw [Finset.smul_sum, ← hS.sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  let n : ℤ := (∑ b ∈ fibre α j, (x b).degree) - 1
  let u : Fin p → (N j).carrier := fun a => if a ∈ fibre α j then
    ((before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ) •
      (f j).toFun (DGModule.slot x a (x a).boundary) else 0
  have hdeg : ∀ a : Fin p,
      (x a).boundary.degree - (x a).degree + ∑ b ∈ fibre α j, (x b).degree = n := fun a => by
    change (x a).degree - 1 - (x a).degree + ∑ b ∈ fibre α j, (x b).degree = _
    ring
  have hfm : ∀ a ∈ fibre α j, (f j).toFun (DGModule.slot x a (x a).boundary) ∈ (N j).deg n := by
    intro a ha
    rw [← hdeg a]
    exact value_slot_mem f (mem_fibre.1 ha) x _ (x a).boundary.mem
  have hu : ∀ a, u a ∈ (N j).deg n := fun a => by
    by_cases ha : a ∈ fibre α j
    · simp only [u, if_pos ha]
      exact zsmul_mem (hfm a ha) _
    · simp only [u, if_neg ha]
      exact zero_mem _
  let G : (N j).deg n →+ K.carrier :=
    AddMonoidHom.mk' (fun w => g (DGModule.slot (MultilinearMap.values f x) j ⟨n, w.1, w.2⟩))
      fun w w' => hg.map_add hj _ w.1 w'.1 w.2 w'.2
  have hb : G (∑ a ∈ fibre α j, ⟨u a, hu a⟩) =
      g (DGModule.slot (MultilinearMap.values f x) j (MultilinearMap.values f x j).boundary) := by
    refine congrArg g (congrArg (DGModule.slot _ j) (DGModule.Homog.ext rfl ?_))
    refine (AddSubgroup.val_finsetSum _ _ _).trans (Eq.symm ?_)
    refine ((f j).d_apply' x).trans (Finset.sum_congr rfl fun a ha => ?_)
    simp only [u, if_pos ha]
  rw [← hb, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := mem_fibre.1 ha
  have hG : G ⟨u a, hu a⟩ = ((before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ) •
      g (MultilinearMap.values f (DGModule.slot x a (x a).boundary)) := by
    rw [show (⟨u a, hu a⟩ : (N j).deg n) =
      ((before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ) •
        ⟨_, hfm a ha⟩ from Subtype.ext (by simp only [u, if_pos ha]; rfl), map_zsmul]
    congr 1
    rw [MultilinearMap.values_slot f ha']
    refine congrArg g (congrArg (DGModule.slot _ j) (DGModule.Homog.ext ?_ rfl))
    exact ((MultilinearMap.sum_slot_degree ha' x _).trans (hdeg a)).symm
  rw [hG, regroupValue, DGModule.degree_slot, sign_smul_smul, sign_smul_smul, sign_smul_smul,
    MultilinearMap.degree_values]
  refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) (sign_congr ?_) rfl
  have h := crossing_add_before hS hj ha' (fun b => (x b).degree) (-1)
  have e1 : (x a).boundary.degree = -1 + (x a).degree := by
    rw [DGModule.Homog.boundary_degree]; ring
  rw [e1]
  push_cast at h ⊢
  linear_combination (norm := ring_nf) h

section Universal

variable {M₀ : Fin p → SemifreeModule A.obj} {Y : Fin q → SemifreeModule B.obj}

/-- Let the generators of the semifree modules `Y j` be the values of a family of multilinear
maps on the tuples of generators.  A multilinear map out of the sources factors in exactly one
way through the family. -/
theorem existsUnique_comp_eq
    (f₀ : ∀ j, MultilinearMap φ (fun a => (M₀ a).toDGModule) (fibre α j) (Y j).toDGModule)
    (e : ∀ j, (Y j).basis ≃ Gens M₀ (fibre α j))
    (hval : ∀ j b, (f₀ j).value (genTuple (e j b)) = (Y j).gen b) (hS : IsPreimage α T S)
    (F : MultilinearMap (φ ≫ ψ) (fun a => (M₀ a).toDGModule) S K) :
    ∃! G : MultilinearMap ψ (fun j => (Y j).toDGModule) T K,
      MultilinearMap.comp f₀ G hS = F := by
  classical
  let join (b : Gens Y T) : Gens M₀ S := fun a =>
    e _ (b ⟨((hS a.1).1 a.2).choose, ((hS a.1).1 a.2).choose_spec.1⟩)
      ⟨a.1, mem_fibre.2 ((hS a.1).1 a.2).choose_spec.2⟩
  let part (i : Gens M₀ S) : Gens Y T := fun j =>
    (e j.1).symm fun a => i ⟨a.1, hS.mem j.2 (mem_fibre.1 a.2)⟩
  have hpart : ∀ (i : Gens M₀ S), ∀ j ∈ T,
      MultilinearMap.values f₀ (genTuple i) j = genTuple (part i) j := by
    intro i j hj
    rw [genTuple_of_mem (part i) hj, ← hval]
    simp only [part, Equiv.apply_symm_apply]
    have h : ∀ a ∈ fibre α j, genTuple i a =
        genTuple (M := M₀) (S := fibre α j) (fun a => i ⟨a.1, hS.mem hj (mem_fibre.1 a.2)⟩) a :=
      fun a ha => by rw [genTuple_of_mem _ (hS.mem hj (mem_fibre.1 ha)), genTuple_of_mem _ ha]
    exact DGModule.Homog.ext (Finset.sum_congr rfl fun a ha => congrArg _ (h a ha))
      ((f₀ j).congr' h)
  have hjoin : ∀ (b : Gens Y T), ∀ j ∈ T,
      MultilinearMap.values f₀ (genTuple (join b)) j = genTuple b j := by
    intro b j hj
    rw [hpart (join b) j hj, genTuple_of_mem _ hj, genTuple_of_mem _ hj]
    refine congrArg (Y j).gen ((Equiv.symm_apply_eq _).2 (funext fun a => ?_))
    have key : ∀ (j' : Fin q) (hj' : j' ∈ T) (ha : α a.1 = some j'),
        e j' (b ⟨j', hj'⟩) ⟨a.1, mem_fibre.2 ha⟩ = e j (b ⟨j, hj⟩) a := by
      intro j' hj' ha
      obtain rfl : j' = j := Option.some_injective _ (ha.symm.trans (mem_fibre.1 a.2))
      rfl
    exact key _ _ ((hS a.1).1 (hS.mem hj (mem_fibre.1 a.2))).choose_spec.2
  -- a graded map with the values of `F` regroups to `F`
  let w (b : Gens Y T) : K.carrier :=
    ((crossing α S fun a => (genTuple (join b) a).degree).negOnePow : ℤ) •
      F.toFun (genTuple (join b))
  have hsum : ∀ b : Gens Y T,
      ∑ a ∈ S, (genTuple (join b) a).degree = ∑ j : T, (Y j.1).degree (b j) := fun b => by
    rw [← sum_degree_genTuple b, ← hS.sum]
    exact Finset.sum_congr rfl fun j hj => congrArg DGModule.Homog.degree (hjoin b j hj)
  have agree : ∀ g : (∀ j, ((Y j).toDGModule).Homog) → K.carrier,
      IsGradedMultilinear ψ (fun j => (Y j).toDGModule) T K 0 0 g →
      (∀ b, g (genTuple b) = w b) → ∀ x, regroupValue f₀ g S x = F.toFun x := by
    intro g hg hgw x
    refine sub_eq_zero.1 (((hg.regroup f₀ hS).sub F.isGradedMultilinear).eq_zero
      (fun i => sub_eq_zero.2 ?_) x)
    rw [regroupValue, hg.congr (hpart i), hgw]
    have hji : join (part i) = i := funext fun a => by
      simp only [join, part, Equiv.apply_symm_apply]
    simp only [w, hji, sign_smul_smul]
    rw [negOnePow_congr_of_eq (n := 0) (crossing α S fun a => (genTuple i a).degree) (by ring),
      Int.negOnePow_zero, Units.val_one, one_smul]
  obtain ⟨G, hG⟩ := exists_multilinearMap (M := Y) ψ T K w
    (fun b => zsmul_mem (hsum b ▸ F.mem' _) _) fun g hg hgw b => by
      refine (map_zsmul K.d _ _).trans ?_
      rw [F.d_apply', Finset.sum_congr rfl fun a _ => by rw [← agree g hg hgw],
        hg.sum_regroup_boundary f₀ hS, sign_smul_smul,
        negOnePow_congr_of_eq (n := 0) (crossing α S fun a => (genTuple (join b) a).degree)
          (by ring), Int.negOnePow_zero, Units.val_one, one_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      refine congrArg₂ (fun (z : ℤ) (v : K.carrier) => z • v) ?_ (hg.congr fun l hl => ?_)
      · exact congrArg (fun z : ℤ => (z.negOnePow : ℤ))
          (Finset.sum_congr rfl fun l hl => by simp only [hjoin b l hl])
      · rw [hjoin b j hj]
        rcases eq_or_ne l j with rfl | hlj
        · simp
        · simp [hlj, hjoin b l hl]
  refine ⟨G, MultilinearMap.ext (agree G.toFun G.isGradedMultilinear hG),
    fun G' hG' => multilinearMap_ext_gen fun b => ?_⟩
  rw [hG b]
  simp only [w]
  rw [← hG', MultilinearMap.comp_toFun, sign_smul_smul,
    negOnePow_congr_of_eq (n := 0) (crossing α S fun a => (genTuple (join b) a).degree)
      (by ring), Int.negOnePow_zero, Units.val_one, one_smul]
  exact G'.congr' fun j hj => (hjoin b j hj).symm

end Universal

end DerivedGeometry
