import Canon.Lemmas.DerivedGeometry.SimplicialModules.DegreeSign
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Unary

/-!
# Multilinear maps with two inputs

A multilinear map of dg modules with two inputs gives a biadditive map, bilinear over scalars of
degree zero and satisfying the Leibniz rule with the sign of the degree of the first input.  It
composes with maps with single inputs on either side.

## Main definitions and results

* `DerivedGeometry.MultilinearMap.extend₂ f ha hb`: the biadditive map.
* `DerivedGeometry.ModuleTuple.extend₂_comp_left`, `extend₂_comp_right`: composition.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace MultilinearMap

variable {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
  {S : Finset (Fin p)} {N : DGModule B}

/-- The additive map at the second input, the first being a given homogeneous element. -/
noncomputable def extendSecond (f : MultilinearMap φ M S N) {a b : Fin p} (hb : b ∈ S) (n : ℤ)
    (u : (M a).carrier) (hu : u ∈ (M a).deg n) : (M b).carrier →+ N.carrier :=
  let _ := (M b).isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun m =>
    f.inSlot hb (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) m).comp
      (decomposeAddEquiv (M b).deg).toAddMonoidHom

theorem extendSecond_apply_mem (f : MultilinearMap φ M S N) {a b : Fin p} (hb : b ∈ S) {n : ℤ}
    (u : (M a).carrier) (hu : u ∈ (M a).deg n) {m : ℤ} (v : (M b).carrier)
    (hv : v ∈ (M b).deg m) :
    f.extendSecond hb n u hu v = f.toFun
      (DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b ⟨m, v, hv⟩) := by
  let _ := (M b).isInternal.chooseDecomposition
  show DirectSum.toAddMonoid (fun m =>
    f.inSlot hb (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) m)
      (decompose (M b).deg v) = _
  rw [decompose_of_mem _ hv, DirectSum.toAddMonoid_of]
  rfl

theorem extendSecond_add (f : MultilinearMap φ M S N) {a b : Fin p} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) {n : ℤ} (u u' : (M a).carrier) (hu : u ∈ (M a).deg n) (hu' : u' ∈ (M a).deg n) :
    f.extendSecond hb n (u + u') (add_mem hu hu') =
      f.extendSecond hb n u hu + f.extendSecond hb n u' hu' := by
  refine AddMonoidHom.ext fun v => ?_
  induction v using DGModule.induction_on with
  | h₀ => simp
  | hadd v w hv hw => rw [map_add, map_add, hv, hw]
  | hmem m v hv =>
    rw [AddMonoidHom.add_apply, extendSecond_apply_mem f hb _ _ v hv,
      extendSecond_apply_mem f hb _ _ v hv, extendSecond_apply_mem f hb _ _ v hv]
    simp only [DGModule.slot, Function.update_comm hab]
    exact f.map_add' ha _ u u' hu hu'

/-- The biadditive map of a multilinear map at two inputs, the others being zero. -/
noncomputable def extend₂ (f : MultilinearMap φ M S N) {a b : Fin p} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) : (M a).carrier →+ (M b).carrier →+ N.carrier :=
  let _ := (M a).isInternal.chooseDecomposition
  (DirectSum.toAddMonoid fun n => AddMonoidHom.mk' (fun u : (M a).deg n =>
      f.extendSecond hb n u.1 u.2) fun u u' => f.extendSecond_add ha hb hab u.1 u'.1 u.2 u'.2).comp
    (decomposeAddEquiv (M a).deg).toAddMonoidHom

variable {f : MultilinearMap φ M S N} {a b : Fin p} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)

/-- On homogeneous elements the biadditive map is the value on the two elements. -/
theorem extend₂_apply_mem {n m : ℤ} {u : (M a).carrier} (hu : u ∈ (M a).deg n)
    {v : (M b).carrier} (hv : v ∈ (M b).deg m) :
    f.extend₂ ha hb hab u v = f.toFun
      (DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b ⟨m, v, hv⟩) := by
  let _ := (M a).isInternal.chooseDecomposition
  rw [← f.extendSecond_apply_mem hb u hu v hv]
  refine congrArg (fun g : (M b).carrier →+ N.carrier => g v) ?_
  show DirectSum.toAddMonoid (fun n => AddMonoidHom.mk' (fun u : (M a).deg n =>
      f.extendSecond hb n u.1 u.2) fun u u' => f.extendSecond_add ha hb hab u.1 u'.1 u.2 u'.2)
    (decompose (M a).deg u) = _
  rw [decompose_of_mem _ hu, DirectSum.toAddMonoid_of]
  rfl

variable (hS : S = {a, b})
include hS

/-- A map with two inputs only depends on them. -/
theorem toFun_eq_extend₂ (x : ∀ c, (M c).Homog) :
    f.toFun x = f.extend₂ ha hb hab (x a).val (x b).val := by
  rw [extend₂_apply_mem ha hb hab (x a).mem (x b).mem]
  refine f.congr' fun c hc => ?_
  rw [hS, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp [hab]
  · simp

/-- The biadditive map adds degrees. -/
theorem extend₂_mem {n m : ℤ} {u : (M a).carrier} (hu : u ∈ (M a).deg n) {v : (M b).carrier}
    (hv : v ∈ (M b).deg m) : f.extend₂ ha hb hab u v ∈ N.deg (n + m) := by
  subst hS
  rw [extend₂_apply_mem ha hb hab hu hv]
  have h := f.mem' (DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b
    ⟨m, v, hv⟩)
  rw [Finset.sum_pair hab] at h
  simpa [hab] using h

/-- Scalars of degree zero leave the first input. -/
theorem extend₂_smul_left {r : A.carrier} (hr : r ∈ A.deg 0) (u : (M a).carrier)
    (v : (M b).carrier) :
    f.extend₂ ha hb hab (r • u) v = φ.toAlgHom r • f.extend₂ ha hb hab u v := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw => rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, hu, hw,
      AddMonoidHom.add_apply, smul_add]
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw => rw [map_add, hv, hw, map_add, smul_add]
    | hmem m v hv =>
      let x : ∀ c, (M c).Homog :=
        DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b ⟨m, v, hv⟩
      have h := f.map_smul' ha x r hr
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, toFun_eq_extend₂ ha hb hab hS,
        toFun_eq_extend₂ ha hb hab hS] at h
      simpa [x, hab, hab.symm] using h

/-- Scalars of degree zero leave the second input. -/
theorem extend₂_smul_right {r : A.carrier} (hr : r ∈ A.deg 0) (u : (M a).carrier)
    (v : (M b).carrier) :
    f.extend₂ ha hb hab u (r • v) = φ.toAlgHom r • f.extend₂ ha hb hab u v := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw => rw [map_add, AddMonoidHom.add_apply, hu, hw, AddMonoidHom.add_apply,
      smul_add]
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
    | hmem m v hv =>
      let x : ∀ c, (M c).Homog :=
        DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b ⟨m, v, hv⟩
      have h := f.map_smul' hb x r hr
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, toFun_eq_extend₂ ha hb hab hS,
        toFun_eq_extend₂ ha hb hab hS] at h
      simpa [x, hab, hab.symm] using h

/-- The Leibniz rule. -/
theorem extend₂_d (hlt : a < b) (u : (M a).carrier) (v : (M b).carrier) :
    N.d (f.extend₂ ha hb hab u v) =
      f.extend₂ ha hb hab ((M a).d u) v + f.extend₂ ha hb hab ((M a).signMap u) ((M b).d v) := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw =>
    simp only [map_add, AddMonoidHom.add_apply, hu, hw]
    abel
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw =>
      simp only [map_add, hv, hw]
      abel
    | hmem m v hv =>
      let x : ∀ c, (M c).Homog :=
        DGModule.slot (DGModule.slot (fun c => (M c).zeroHomog) a ⟨n, u, hu⟩) b ⟨m, v, hv⟩
      have h := f.d_apply' x
      have hval : ∀ y : ∀ c, (M c).Homog, f.toFun y = f.extend₂ ha hb hab (y a).val (y b).val :=
        toFun_eq_extend₂ ha hb hab hS
      have hbeq : before S a (fun c => (x c).degree) = 0 :=
        Finset.sum_eq_zero fun c hc => if_neg (by
          rw [hS, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact lt_irrefl _
          · exact hlt.asymm)
      have hbeq' : before S b (fun c => (x c).degree) = n := by
        subst hS
        rw [before, Finset.sum_pair hab, if_pos hlt, if_neg (lt_irrefl b), add_zero]
        simp [x, hab]
      have hsum : (∑ c ∈ S, ((before S c fun c => (x c).degree).negOnePow : ℤ) •
          f.toFun (DGModule.slot x c (x c).boundary)) =
        ((before S a fun c => (x c).degree).negOnePow : ℤ) •
          f.toFun (DGModule.slot x a (x a).boundary) +
        ((before S b fun c => (x c).degree).negOnePow : ℤ) •
          f.toFun (DGModule.slot x b (x b).boundary) := by
        subst hS
        exact Finset.sum_pair hab
      rw [hval, hsum, hbeq, hbeq', hval, hval, Int.negOnePow_zero, Units.val_one, one_smul] at h
      rw [(M a).signMap_of_mem hu, _root_.map_zsmul, AddMonoidHom.smul_apply]
      simpa [x, hab, hab.symm] using h

/-- The signs of the degrees multiply. -/
theorem extend₂_signMap (u : (M a).carrier) (v : (M b).carrier) :
    N.signMap (f.extend₂ ha hb hab u v) =
      f.extend₂ ha hb hab ((M a).signMap u) ((M b).signMap v) := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw => simp [hu, hw]
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw => simp [hv, hw]
    | hmem m v hv =>
      rw [N.signMap_of_mem (extend₂_mem ha hb hab hS hu hv), (M a).signMap_of_mem hu,
        (M b).signMap_of_mem hv]
      simp only [_root_.map_zsmul, AddMonoidHom.smul_apply, smul_smul, Int.negOnePow_add,
        Units.val_mul, mul_comm]

end MultilinearMap

namespace ModuleTuple

variable {X Y Z : ModuleTuple.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z) {a₁ a₂ : Fin X.index.card}

/-- Two maps with single inputs, in order, followed by a map with two inputs. -/
theorem extend₂_comp_left {i₁ i₂ : Fin Y.index.card} {l : Fin Z.index.card}
    (hf₁ : fibre f.indexHom i₁ = {a₁}) (hf₂ : fibre f.indexHom i₂ = {a₂}) (ha : a₁ < a₂)
    (hi : i₁ < i₂) (hg : fibre g.indexHom l = {i₁, i₂})
    (hfg : fibre (f ≫ g).indexHom l = {a₁, a₂})
    (u : (X.obj a₁).carrier) (v : (X.obj a₂).carrier) :
    ((f ≫ g).maps l).extend₂ (hfg.symm ▸ Finset.mem_insert_self _ _)
        (hfg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha.ne u v =
      (g.maps l).extend₂ (hg.symm ▸ Finset.mem_insert_self _ _)
        (hg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hi.ne
          ((f.maps i₁).extend (hf₁.symm ▸ Finset.mem_singleton_self _) u)
          ((f.maps i₂).extend (hf₂.symm ▸ Finset.mem_singleton_self _) v) := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw => simp only [map_add, AddMonoidHom.add_apply, hu, hw]
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw => simp only [map_add, hv, hw]
    | hmem m v hv =>
      let x : ∀ c, (X.obj c).Homog :=
        DGModule.slot (DGModule.slot (fun c => (X.obj c).zeroHomog) a₁ ⟨n, u, hu⟩) a₂ ⟨m, v, hv⟩
      have h₁ : f.indexHom a₁ = some i₁ := mem_fibre.1 (hf₁.symm ▸ Finset.mem_singleton_self _)
      have h₂ : f.indexHom a₂ = some i₂ := mem_fibre.1 (hf₂.symm ▸ Finset.mem_singleton_self _)
      have h₀ : crossing f.indexHom (fibre (f ≫ g).indexHom l) (fun c => (x c).degree) = 0 := by
        refine crossing_eq_zero _ fun c hc d hd ⟨hcd, i, i', hi', hi'', hlt⟩ => ?_
        rw [hfg, Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact lt_irrefl _ hcd
        · obtain rfl := Option.some_injective _ (h₁.symm.trans hi')
          obtain rfl := Option.some_injective _ (h₂.symm.trans hi'')
          exact lt_asymm hi hlt
        · exact lt_asymm ha hcd
        · exact lt_irrefl _ hcd
      have h : ((f ≫ g).maps l).toFun x =
          ((crossing f.indexHom (fibre (f ≫ g).indexHom l) fun c => (x c).degree).negOnePow : ℤ) •
            (g.maps l).toFun (MultilinearMap.values f.maps x) := rfl
      rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul,
        MultilinearMap.toFun_eq_extend₂ _ _ ha.ne hfg,
        MultilinearMap.toFun_eq_extend₂ _ _ hi.ne hg] at h
      change ((f ≫ g).maps l).extend₂ _ _ _ (x a₁).val (x a₂).val =
        (g.maps l).extend₂ _ _ _ ((f.maps i₁).toFun x) ((f.maps i₂).toFun x) at h
      rw [MultilinearMap.toFun_eq_extend _ hf₁, MultilinearMap.toFun_eq_extend _ hf₂] at h
      simpa [x, ha.ne, ha.ne.symm] using h

/-- A map with two inputs followed by a map with one input. -/
theorem extend₂_comp_right {i : Fin Y.index.card} {l : Fin Z.index.card}
    (hf : fibre f.indexHom i = {a₁, a₂}) (ha : a₁ < a₂) (hg : fibre g.indexHom l = {i})
    (hfg : fibre (f ≫ g).indexHom l = {a₁, a₂})
    (u : (X.obj a₁).carrier) (v : (X.obj a₂).carrier) :
    ((f ≫ g).maps l).extend₂ (hfg.symm ▸ Finset.mem_insert_self _ _)
        (hfg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha.ne u v =
      (g.maps l).extend (hg.symm ▸ Finset.mem_singleton_self _)
        ((f.maps i).extend₂ (hf.symm ▸ Finset.mem_insert_self _ _)
          (hf.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha.ne u v) := by
  induction u using DGModule.induction_on with
  | h₀ => simp
  | hadd u w hu hw => simp only [map_add, AddMonoidHom.add_apply, hu, hw]
  | hmem n u hu =>
    induction v using DGModule.induction_on with
    | h₀ => simp
    | hadd v w hv hw => simp only [map_add, hv, hw]
    | hmem m v hv =>
      let x : ∀ c, (X.obj c).Homog :=
        DGModule.slot (DGModule.slot (fun c => (X.obj c).zeroHomog) a₁ ⟨n, u, hu⟩) a₂ ⟨m, v, hv⟩
      have h₀ : crossing f.indexHom (fibre (f ≫ g).indexHom l) (fun c => (x c).degree) = 0 := by
        refine crossing_eq_zero _ fun c hc d hd ⟨hcd, j, j', hj, hj', hlt⟩ => ?_
        have key : ∀ c, c ∈ fibre (f ≫ g).indexHom l → f.indexHom c = some i := fun c hc =>
          mem_fibre.1 (hf ▸ hfg ▸ hc)
        obtain rfl := Option.some_injective _ (hj.symm.trans (key c hc))
        obtain rfl := Option.some_injective _ (hj'.symm.trans (key d hd))
        exact lt_irrefl _ hlt
      have h : ((f ≫ g).maps l).toFun x =
          ((crossing f.indexHom (fibre (f ≫ g).indexHom l) fun c => (x c).degree).negOnePow : ℤ) •
            (g.maps l).toFun (MultilinearMap.values f.maps x) := rfl
      rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul,
        MultilinearMap.toFun_eq_extend₂ _ _ ha.ne hfg, MultilinearMap.toFun_eq_extend _ hg] at h
      change ((f ≫ g).maps l).extend₂ _ _ _ (x a₁).val (x a₂).val =
        (g.maps l).extend _ ((f.maps i).toFun x) at h
      rw [MultilinearMap.toFun_eq_extend₂ _ _ ha.ne hf] at h
      simpa [x, ha.ne, ha.ne.symm] using h

end ModuleTuple

end DerivedGeometry
