import Canon.DerivedGeometry.DG.Module
import Canon.DerivedGeometry.DG.KoszulSign

/-!
# Multilinear maps of dg modules

Multilinear maps of degree zero between dg modules, semilinear over a map of dg algebras and
compatible with the differentials, with the signs of the Koszul rule, and their composition along
pointed maps of finite sets.

A map is given on tuples of homogeneous elements.  The tuples have a member at every position
`a : Fin p`; a map with inputs at the positions of a finite set `S` only depends on those members.

## Main definitions

* `DerivedGeometry.MultilinearMap φ M S N`: the maps with inputs at the positions of `S`;
* `DerivedGeometry.MultilinearMap.comp`: composition along a pointed map;
* `DerivedGeometry.MultilinearMap.proj`: the identity of the module at one position.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type v} [CommRing k] {A B C D : DGAlgCat.{u} k}

/-- A *multilinear map of dg modules* over a map `φ : A → B` of dg algebras, with inputs in the
`A`-modules `M a`, `a ∈ S`, taken in the order of the positions `a`, and values in the
`B`-module `N`.  It has degree zero, is additive in each input, moves a homogeneous scalar `r`
out of the input at `a` as `φ r` with the sign `(-1)^{|r| (|x_b|, b < a)}`, and the differential
of a value is the sum of the values with the differential applied to one input, with the signs
`(-1)^{(|x_b|, b < a)}`.  With no inputs it is a cycle of degree zero.

See more: standard textbooks
Convention: a map is given on tuples of homogeneous elements indexed by all positions and depends only on the members at `S`; signs follow the Koszul rule. -/
structure MultilinearMap (φ : A ⟶ B) {p : ℕ} (M : Fin p → DGModule A) (S : Finset (Fin p))
    (N : DGModule B) where
  /-- The value on a tuple. -/
  toFun : (∀ a, (M a).Homog) → N.carrier
  /-- The map has degree zero. -/
  mem' : ∀ x, toFun x ∈ N.deg (∑ a ∈ S, (x a).degree)
  /-- The value depends only on the members at `S`. -/
  congr' : ∀ {x y : ∀ a, (M a).Homog}, (∀ a ∈ S, x a = y a) → toFun x = toFun y
  /-- Additivity in each input. -/
  map_add' : ∀ {a : Fin p}, a ∈ S → ∀ (x : ∀ b, (M b).Homog) {n : ℤ} (u v : (M a).carrier)
    (hu : u ∈ (M a).deg n) (hv : v ∈ (M a).deg n),
      toFun (DGModule.slot x a ⟨n, u + v, add_mem hu hv⟩) =
        toFun (DGModule.slot x a ⟨n, u, hu⟩) + toFun (DGModule.slot x a ⟨n, v, hv⟩)
  /-- Semilinearity with the Koszul sign. -/
  map_smul' : ∀ {a : Fin p}, a ∈ S → ∀ (x : ∀ b, (M b).Homog) {e : ℤ} (r : A.carrier)
    (hr : r ∈ A.deg e),
      toFun (DGModule.slot x a ((x a).smul r hr)) =
        ((e * before S a fun b => (x b).degree).negOnePow : ℤ) • (φ.toAlgHom r • toFun x)
  /-- Compatibility with the differentials. -/
  d_apply' : ∀ x, N.d (toFun x) = ∑ a ∈ S,
    ((before S a fun b => (x b).degree).negOnePow : ℤ) •
      toFun (DGModule.slot x a (x a).boundary)

namespace MultilinearMap

variable {p q r : ℕ} {φ : A ⟶ B} {ψ : B ⟶ C} {M : Fin p → DGModule A}
  {N : Fin q → DGModule B} {K : DGModule C} {S : Finset (Fin p)} {N₀ : DGModule B}

@[ext] lemma ext {f g : MultilinearMap φ M S N₀} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- The value on a tuple, as a homogeneous element. -/
def value (f : MultilinearMap φ M S N₀) (x : ∀ a, (M a).Homog) : N₀.Homog :=
  ⟨∑ a ∈ S, (x a).degree, f.toFun x, f.mem' x⟩

/-- An input, as an additive map on one piece of a module. -/
def inSlot (f : MultilinearMap φ M S N₀) {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).Homog) (n : ℤ) :
    (M a).deg n →+ N₀.carrier :=
  AddMonoidHom.mk' (fun u => f.toFun (DGModule.slot x a ⟨n, u.1, u.2⟩))
    fun u v => f.map_add' ha x u.1 v.1 u.2 v.2

lemma inSlot_apply (f : MultilinearMap φ M S N₀) {a : Fin p} (ha : a ∈ S)
    (x : ∀ b, (M b).Homog) {n : ℤ} (u : (M a).carrier) (hu : u ∈ (M a).deg n) :
    f.inSlot ha x n ⟨u, hu⟩ = f.toFun (DGModule.slot x a ⟨n, u, hu⟩) := rfl

lemma map_zsmul (f : MultilinearMap φ M S N₀) {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).Homog)
    (z : ℤ) {n : ℤ} (u : (M a).carrier) (hu : u ∈ (M a).deg n) :
    f.toFun (DGModule.slot x a ⟨n, z • u, zsmul_mem hu z⟩) =
      z • f.toFun (DGModule.slot x a ⟨n, u, hu⟩) :=
  _root_.map_zsmul (f.inSlot ha x n) z ⟨u, hu⟩

lemma map_sum (f : MultilinearMap φ M S N₀) {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).Homog)
    {ι : Type*} (s : Finset ι) {n : ℤ} (u : ι → (M a).carrier) (hu : ∀ i, u i ∈ (M a).deg n) :
    f.toFun (DGModule.slot x a ⟨n, ∑ i ∈ s, u i, sum_mem fun i _ => hu i⟩) =
      ∑ i ∈ s, f.toFun (DGModule.slot x a ⟨n, u i, hu i⟩) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (f.inSlot ha x n).map_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (f.map_add' ha x _ _ (hu i) (sum_mem fun i _ => hu i)).trans (congrArg _ ih)

/-- Signs on the inputs come out as the sum of their exponents. -/
lemma map_signs (f : MultilinearMap φ M S N₀) (e : Fin p → ℤ) (x y : ∀ a, (M a).Homog)
    (h : ∀ a ∈ S, (y a).degree = (x a).degree ∧
      (y a).val = ((e a).negOnePow : ℤ) • (x a).val) :
    f.toFun y = ((∑ a ∈ S, e a).negOnePow : ℤ) • f.toFun x := by
  classical
  suffices H : ∀ U : Finset (Fin p), U ⊆ S →
      f.toFun (fun a => if a ∈ U then y a else x a) =
        ((∑ a ∈ U, e a).negOnePow : ℤ) • f.toFun x by
    rw [← H S subset_rfl]
    exact f.congr' fun a ha => (if_pos ha).symm
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert a U ha ih =>
    intro hU
    rw [Finset.insert_subset_iff] at hU
    have hy := h a hU.1
    let z : ∀ b, (M b).Homog := fun b => if b ∈ U then y b else x b
    have hza : z a = x a := if_neg ha
    have e1 : (fun b => if b ∈ insert a U then y b else x b) =
        DGModule.slot z a ⟨(x a).degree, ((e a).negOnePow : ℤ) • (x a).val,
          zsmul_mem (x a).mem _⟩ := by
      funext b
      rcases eq_or_ne b a with rfl | hb
      · rw [if_pos (Finset.mem_insert_self _ _)]
        simp [DGModule.Homog.ext_iff, hy.1, hy.2]
      · simp [hb, z]
    rw [e1, f.map_zsmul hU.1, Finset.sum_insert ha, ← sign_smul_smul]
    congr 1
    refine Eq.trans (congrArg f.toFun ?_) (ih hU.2)
    change DGModule.slot z a (x a) = z
    rw [← hza]
    exact Function.update_eq_self a z

/-- The values of a family of maps, one for each position of the target of a pointed map. -/
def values {α : Fin p → Option (Fin q)} (f : ∀ j, MultilinearMap φ M (fibre α j) (N j))
    (x : ∀ a, (M a).Homog) : ∀ j, (N j).Homog :=
  fun j => (f j).value x

section Composition

variable {α : Fin p → Option (Fin q)} (f : ∀ j, MultilinearMap φ M (fibre α j) (N j))
  {T : Finset (Fin q)} (g : MultilinearMap ψ N T K) (hS : IsPreimage α T S)

lemma values_slot_of_ne {a : Fin p} {j i : Fin q} (ha : α a = some j) (hi : i ≠ j)
    (x : ∀ b, (M b).Homog) (z : (M a).Homog) :
    values f (DGModule.slot x a z) i = values f x i := by
  have hne : ∀ b ∈ fibre α i, DGModule.slot x a z b = x b := fun b hb => by
    refine Function.update_of_ne (fun h => hi ?_) _ _
    subst h
    exact Option.some_injective _ ((mem_fibre.1 hb).symm.trans ha)
  ext
  · exact Finset.sum_congr rfl fun b hb => congrArg _ (hne b hb)
  · exact (f i).congr' hne

lemma values_slot {a : Fin p} {j : Fin q} (ha : α a = some j) (x : ∀ b, (M b).Homog)
    (z : (M a).Homog) :
    values f (DGModule.slot x a z) =
      DGModule.slot (values f x) j ((f j).value (DGModule.slot x a z)) := by
  funext i
  rcases eq_or_ne i j with rfl | hi
  · simp [values]
  · simp [hi, values_slot_of_ne f ha hi]

lemma degree_values (x : ∀ a, (M a).Homog) :
    (fun j => (values f x j).degree) = fun j => ∑ a ∈ fibre α j, (x a).degree := rfl

lemma sum_slot_degree {a : Fin p} {j : Fin q} (ha : α a = some j) (x : ∀ b, (M b).Homog)
    (z : (M a).Homog) :
    ∑ b ∈ fibre α j, (DGModule.slot x a z b).degree =
      z.degree - (x a).degree + ∑ b ∈ fibre α j, (x b).degree := by
  have hm : a ∈ fibre α j := mem_fibre.2 ha
  have hne : ∀ b ∈ (fibre α j).erase a, (DGModule.slot x a z b).degree = (x b).degree :=
    fun b hb => by simp [Finset.ne_of_mem_erase hb]
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, Finset.sum_congr rfl hne]
  simp
  ring

include hS in
/-- The composite commutes with the differentials. -/
lemma d_comp_apply (x : ∀ a, (M a).Homog) :
    K.d (((crossing α S fun b => (x b).degree).negOnePow : ℤ) • g.toFun (values f x)) =
      ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) •
        (((crossing α S fun b => (DGModule.slot x a (x a).boundary b).degree).negOnePow : ℤ) •
          g.toFun (values f (DGModule.slot x a (x a).boundary))) := by
  have key : ∀ j ∈ T, ∀ a ∈ fibre α j,
      ((crossing α S fun b => (x b).degree).negOnePow : ℤ) •
        (((before T j fun i => (values f x i).degree).negOnePow : ℤ) •
          (((before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ) •
            g.toFun (values f (DGModule.slot x a (x a).boundary)))) =
      ((before S a fun b => (x b).degree).negOnePow : ℤ) •
        (((crossing α S fun b => (DGModule.slot x a (x a).boundary b).degree).negOnePow : ℤ) •
          g.toFun (values f (DGModule.slot x a (x a).boundary))) := by
    intro j hj a ha
    rw [mem_fibre] at ha
    rw [DGModule.degree_slot, sign_smul_smul, sign_smul_smul, sign_smul_smul, degree_values]
    refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) (sign_congr ?_) rfl
    have h := crossing_add_before hS hj ha (fun b => (x b).degree) (-1)
    have e1 : (x a).boundary.degree = -1 + (x a).degree := by simp; ring
    rw [e1]
    push_cast at h ⊢
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h
  rw [_root_.map_zsmul, g.d_apply', Finset.smul_sum, ← hS.sum (G := K.carrier)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hd : ∀ a ∈ fibre α j, ∑ b ∈ fibre α j, (DGModule.slot x a (x a).boundary b).degree =
      (∑ b ∈ fibre α j, (x b).degree) - 1 := fun a ha => by
    rw [sum_slot_degree (mem_fibre.1 ha)]
    simp
    ring
  classical
  let u : Fin p → (N j).carrier := fun a => if a ∈ fibre α j then
    ((before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ) •
      (f j).toFun (DGModule.slot x a (x a).boundary) else 0
  have hu : ∀ a, u a ∈ (N j).deg ((∑ b ∈ fibre α j, (x b).degree) - 1) := fun a => by
    by_cases ha : a ∈ fibre α j
    · simp only [u, if_pos ha]
      exact zsmul_mem (hd a ha ▸ (f j).mem' _) _
    · simp only [u, if_neg ha]
      exact zero_mem _
  have hb : (values f x j).boundary = ⟨_, ∑ a ∈ fibre α j, u a, sum_mem fun a _ => hu a⟩ := by
    ext
    · rfl
    · refine ((f j).d_apply' x).trans (Finset.sum_congr rfl fun a ha => ?_)
      simp only [u, if_pos ha]
  rw [hb, g.map_sum hj (values f x) _ u hu, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => Eq.trans ?_ (key j hj a ha)
  congr 2
  have hv : (f j).value (DGModule.slot x a (x a).boundary) =
      ⟨(∑ b ∈ fibre α j, (x b).degree) - 1, (f j).toFun (DGModule.slot x a (x a).boundary),
        hd a ha ▸ (f j).mem' _⟩ := by
    ext
    · exact hd a ha
    · rfl
  rw [values_slot f (mem_fibre.1 ha), hv, ← g.map_zsmul hj]
  congr 2
  ext
  · rfl
  · simp only [u, if_pos ha]

/-- The composite of a family of maps along a pointed map with a map out of their targets: the
inputs are regrouped along the pointed map, with the Koszul sign, and the maps are applied.

See more: standard textbooks -/
def comp : MultilinearMap (φ ≫ ψ) M S K where
  toFun x := ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • g.toFun (values f x)
  mem' x := by
    refine zsmul_mem ?_ _
    have h := g.mem' (values f x)
    have e : ∑ j ∈ T, (values f x j).degree = ∑ a ∈ S, (x a).degree :=
      hS.sum fun a => (x a).degree
    rwa [e] at h
  congr' {x y} h := by
    refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) ?_ ?_
    · refine congrArg Units.val (congrArg Int.negOnePow ?_)
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
        simp only [h a ha, h b hb]
    · refine g.congr' fun j hj => ?_
      have hj' : ∀ a ∈ fibre α j, x a = y a := fun a ha => h a (hS.mem hj (mem_fibre.1 ha))
      ext
      · exact Finset.sum_congr rfl fun a ha => congrArg _ (hj' a ha)
      · exact (f j).congr' hj'
  map_add' {a} haS x n u v hu hv := by
    obtain ⟨j, hj, ha⟩ := (hS a).1 haS
    have hd : ∀ z : (M a).Homog, z.degree = n →
        (fun b => (DGModule.slot x a z b).degree) = Function.update (fun b => (x b).degree) a n :=
      fun z hz => by rw [DGModule.degree_slot, hz]
    rw [hd ⟨n, u + v, add_mem hu hv⟩ rfl, hd ⟨n, u, hu⟩ rfl, hd ⟨n, v, hv⟩ rfl, ← smul_add]
    congr 1
    rw [values_slot f ha, values_slot f ha, values_slot f ha]
    have hw : ∀ (w : (M a).carrier) (hw : w ∈ (M a).deg n),
        (f j).toFun (DGModule.slot x a ⟨n, w, hw⟩) ∈
          (N j).deg (n - (x a).degree + ∑ b ∈ fibre α j, (x b).degree) := fun w hw => by
      have h := (f j).mem' (DGModule.slot x a ⟨n, w, hw⟩)
      rwa [sum_slot_degree ha] at h
    have hv' : ∀ (w : (M a).carrier) (hw' : w ∈ (M a).deg n),
        (f j).value (DGModule.slot x a ⟨n, w, hw'⟩) = ⟨_, _, hw w hw'⟩ := fun w hw' => by
      ext
      · exact sum_slot_degree ha x _
      · rfl
    rw [hv' _ hu, hv' _ hv, hv' _ (add_mem hu hv), ← g.map_add' hj _ _ _ (hw u hu) (hw v hv)]
    congr 2
    ext
    · rfl
    · exact (f j).map_add' (mem_fibre.2 ha) x u v hu hv
  map_smul' {a} haS x e r hr := by
    obtain ⟨j, hj, ha⟩ := (hS a).1 haS
    let c : ℤ := ((e * before (fibre α j) a fun b => (x b).degree).negOnePow : ℤ)
    have hr' : c • φ.toAlgHom r ∈ B.deg e := zsmul_mem (φ.map_mem hr) c
    have hval : (f j).value (DGModule.slot x a ((x a).smul r hr)) =
        (values f x j).smul (c • φ.toAlgHom r) hr' := by
      ext
      · change ∑ b ∈ fibre α j, _ = e + ∑ b ∈ fibre α j, (x b).degree
        rw [sum_slot_degree ha]
        simp
      · exact ((f j).map_smul' (mem_fibre.2 ha) x r hr).trans (smul_assoc c _ _).symm
    rw [values_slot f ha, hval, g.map_smul' hj, DGModule.degree_slot]
    simp only [DGModule.Homog.smul_degree, _root_.map_zsmul, smul_assoc, degree_values]
    rw [show (φ ≫ ψ).toAlgHom r = ψ.toAlgHom (φ.toAlgHom r) from rfl,
      smul_comm (ψ.toAlgHom (φ.toAlgHom r)) ((crossing α S fun b => (x b).degree).negOnePow : ℤ)]
    simp only [c, sign_smul_smul]
    refine congrArg₂ (fun (s : ℤ) (w : K.carrier) => s • w) (sign_congr ?_) rfl
    refine Eq.trans ?_ ((crossing_add_before hS hj ha (fun b => (x b).degree) e).trans ?_) <;>
      push_cast <;> ring
  d_apply' := d_comp_apply f g hS

@[simp] lemma comp_toFun (x : ∀ a, (M a).Homog) :
    (comp f g hS).toFun x =
      ((crossing α S fun a => (x a).degree).negOnePow : ℤ) • g.toFun (values f x) := rfl

end Composition

/-- A semilinear map of dg modules, as a map with one input. -/
def ofSemilinear (φ : A ⟶ B) (M : Fin p → DGModule A) (a : Fin p) {S : Finset (Fin p)}
    (hS : S = {a}) (N : DGModule B) (f : (M a).carrier →+ N.carrier)
    (hmem : ∀ {n : ℤ} {u : (M a).carrier}, u ∈ (M a).deg n → f u ∈ N.deg n)
    (hsmul : ∀ (r : A.carrier) (u : (M a).carrier), f (r • u) = φ.toAlgHom r • f u)
    (hd : ∀ u, f ((M a).d u) = N.d (f u)) : MultilinearMap φ M S N where
  toFun x := f (x a).val
  mem' x := by subst hS; simpa using hmem (x a).mem
  congr' h := by subst hS; rw [h a (Finset.mem_singleton_self a)]
  map_add' {b} hb x n u v hu hv := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp
  map_smul' {b} hb x e r hr := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp [before, hsmul]
  d_apply' x := by
    subst hS
    simp [before, hd]

/-- The identity of the module at one position, as a map with that one input. -/
def proj (M : Fin p → DGModule A) (a : Fin p) (S : Finset (Fin p)) (hS : S = {a}) :
    MultilinearMap (𝟙 A) M S (M a) where
  toFun x := (x a).val
  mem' x := by subst hS; simpa using (x a).mem
  congr' h := by subst hS; rw [h a (Finset.mem_singleton_self a)]
  map_add' {b} hb x n u v hu hv := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp
  map_smul' {b} hb x e r hr := by
    subst hS
    obtain rfl := Finset.mem_singleton.1 hb
    simp [before]
    rfl
  d_apply' x := by
    subst hS
    simp [before]

end MultilinearMap

end DerivedGeometry
