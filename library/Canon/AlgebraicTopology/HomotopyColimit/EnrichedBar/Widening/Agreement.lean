import Canon.AlgebraicTopology.HomotopyColimit.EnrichedBar

universe u

open CategoryTheory Opposite Simplicial

namespace TopCat.EnrichedBarAgreement

section Combinatorics

variable {G : Type u} [Group G]

/-- A tuple `g : Fin k → G` read on `ℕ`, with `1` past its end. -/
def extOne {k : ℕ} (g : Fin k → G) (a : ℕ) : G := if h : a < k then g ⟨a, h⟩ else 1

/-- The suffix product `g_a ⋯ g_{k-1}` (`1` for `a ≥ k`). -/
def suffix {k : ℕ} (g : Fin k → G) (a : ℕ) : G :=
  (((List.finRange k).drop a).map g).prod

theorem extOne_of_le {k : ℕ} (g : Fin k → G) {a : ℕ} (h : k ≤ a) : extOne g a = 1 :=
  dif_neg (by omega)

theorem extOne_of_lt {k : ℕ} (g : Fin k → G) {a : ℕ} (h : a < k) : extOne g a = g ⟨a, h⟩ :=
  dif_pos h

theorem suffix_of_le {k : ℕ} (g : Fin k → G) {a : ℕ} (h : k ≤ a) : suffix g a = 1 := by
  unfold suffix
  rw [List.drop_eq_nil_of_le (by rw [List.length_finRange]; exact h), List.map_nil,
    List.prod_nil]

theorem suffix_eq {k : ℕ} (g : Fin k → G) (a : ℕ) :
    suffix g a = extOne g a * suffix g (a + 1) := by
  by_cases h : a < k
  · unfold suffix
    rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact h), List.map_cons,
      List.prod_cons, List.getElem_finRange, extOne_of_lt g h]
    rfl
  · rw [extOne_of_le g (by omega), suffix_of_le g (by omega), suffix_of_le g (by omega),
      one_mul]

/-- A function on `ℕ` obeying the suffix recursion of `g` and `1` past the end is the suffix
product of `g`. -/
theorem eq_suffix {k : ℕ} (g : Fin k → G) (T : ℕ → G) (hT : ∀ a, T a = extOne g a * T (a + 1))
    (h1 : ∀ a, k ≤ a → T a = 1) (a : ℕ) : T a = suffix g a := by
  suffices ∀ d a, k - a = d → T a = suffix g a from this _ a rfl
  intro d
  induction d with
  | zero =>
    intro a ha
    rw [h1 a (by omega), suffix_of_le g (by omega)]
  | succ d ih =>
    intro a ha
    rw [hT, suffix_eq, ih (a + 1) (by omega)]

/-- Bar coordinates to homogeneous coordinates, `h_i = g_i g_{i+1} ⋯ g_{k-1}`. -/
def shear {k : ℕ} (g : Fin k → G) : Fin k → G := fun i ↦ suffix g i

/-- Homogeneous coordinates to bar coordinates, `g_i = h_i h_{i+1}⁻¹`,
`g_{k-1} = h_{k-1}`. -/
def unshear {k : ℕ} (h : Fin k → G) : Fin k → G := fun i ↦ h i * (extOne h (i + 1))⁻¹

theorem extOne_shear {k : ℕ} (g : Fin k → G) (a : ℕ) : extOne (shear g) a = suffix g a := by
  by_cases h : a < k
  · rw [extOne_of_lt _ h]
    rfl
  · rw [extOne_of_le _ (by omega), suffix_of_le g (by omega)]

theorem extOne_unshear {k : ℕ} (h : Fin k → G) (a : ℕ) :
    extOne (unshear h) a = extOne h a * (extOne h (a + 1))⁻¹ := by
  by_cases ha : a < k
  · rw [extOne_of_lt _ ha, extOne_of_lt _ ha]
    rfl
  · rw [extOne_of_le _ (by omega), extOne_of_le _ (by omega), extOne_of_le h (by omega),
      inv_one, mul_one]

theorem unshear_shear {k : ℕ} (g : Fin k → G) : unshear (shear g) = g := by
  funext i
  change suffix g i * (extOne (shear g) (i + 1))⁻¹ = g i
  rw [extOne_shear, suffix_eq, extOne_of_lt g i.isLt, mul_inv_cancel_right]

theorem suffix_unshear {k : ℕ} (h : Fin k → G) (a : ℕ) : suffix (unshear h) a = extOne h a :=
  (eq_suffix (unshear h) (extOne h)
    (fun a ↦ by rw [extOne_unshear, inv_mul_cancel_right])
    (fun a ha ↦ extOne_of_le h ha) a).symm

theorem shear_unshear {k : ℕ} (h : Fin k → G) : shear (unshear h) = h := by
  funext i
  change suffix (unshear h) i = h i
  rw [suffix_unshear, extOne_of_lt h i.isLt]

theorem suffix_eq_prod_drop {k : ℕ} (g : Fin k → G) (a : ℕ) :
    suffix g a = ((List.ofFn g).drop a).prod := by
  unfold suffix
  rw [List.ofFn_eq_map, List.map_drop]

theorem extOne_tail {n : ℕ} (g : Fin (n + 2) → G) (a : ℕ) :
    extOne (Fin.tail g) a = extOne g (a + 1) := by
  by_cases h : a < n + 1
  · rw [extOne_of_lt _ h, extOne_of_lt _ (by omega)]
    rfl
  · rw [extOne_of_le _ (by omega), extOne_of_le _ (by omega)]

theorem suffix_tail {n : ℕ} (g : Fin (n + 2) → G) (a : ℕ) :
    suffix (Fin.tail g) a = suffix g (a + 1) :=
  (eq_suffix _ (fun a ↦ suffix g (a + 1)) (fun a ↦ by rw [suffix_eq g (a + 1), extOne_tail])
    (fun a ha ↦ suffix_of_le g (by omega)) a).symm

theorem extOne_contractNth {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) (a : ℕ) :
    extOne (Fin.contractNth j (· * ·) g) a =
      if a < j then extOne g a else if a = j ∧ a < n then extOne g a * extOne g (a + 1)
      else extOne g (a + 1) := by
  by_cases ha : a < n
  · rw [extOne_of_lt _ ha]
    rcases lt_trichotomy a j with h | h | h
    · rw [if_pos h, Fin.contractNth_apply_of_lt _ _ _ _ h, extOne_of_lt _ (by omega)]
      rfl
    · rw [if_neg (by omega), if_pos ⟨h, ha⟩, Fin.contractNth_apply_of_eq _ _ _ _ h,
        extOne_of_lt _ (by omega), extOne_of_lt _ (by omega)]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), Fin.contractNth_apply_of_gt _ _ _ _ h,
        extOne_of_lt _ (by omega)]
      rfl
  · rw [extOne_of_le _ (by omega), if_neg (by omega), if_neg (by omega),
      extOne_of_le _ (by omega)]

theorem suffix_contractNth {n : ℕ} (j : Fin (n + 1)) (hj : (j : ℕ) < n) (g : Fin (n + 1) → G)
    (a : ℕ) : suffix (Fin.contractNth j (· * ·) g) a =
      if a ≤ j then suffix g a else suffix g (a + 1) := by
  refine (eq_suffix _ (fun a ↦ if a ≤ j then suffix g a else suffix g (a + 1)) (fun a ↦ ?_)
    (fun a ha ↦ ?_) a).symm
  · rw [extOne_contractNth]
    rcases lt_trichotomy a j with h | h | h
    · rw [if_pos h.le, if_pos (by omega : a + 1 ≤ j), if_pos h, suffix_eq g a]
    · rw [if_pos h.le, if_neg (by omega : ¬ a + 1 ≤ j), if_neg (by omega), if_pos ⟨h, by omega⟩,
        suffix_eq g a, suffix_eq g (a + 1), mul_assoc]
    · rw [if_neg (by omega : ¬ a ≤ j), if_neg (by omega : ¬ a + 1 ≤ j), if_neg (by omega),
        if_neg (by omega), suffix_eq g (a + 1)]
  · rw [if_neg (by omega), suffix_of_le g (by omega)]

theorem extOne_insertNth {n : ℕ} (p : Fin (n + 2)) (g : Fin (n + 1) → G) (a : ℕ) :
    extOne (Fin.insertNth p (1 : G) g) a =
      if a < p then extOne g a else if a = p then 1 else extOne g (a - 1) := by
  by_cases ha : a < n + 2
  · rw [extOne_of_lt _ ha]
    rcases Fin.eq_self_or_eq_succAbove p ⟨a, ha⟩ with h | ⟨k, h⟩
    · have hv : a = p := congrArg Fin.val h
      rw [h, Fin.insertNth_apply_same, if_neg (by omega), if_pos hv]
    · have hv : a = (p.succAbove k : ℕ) := congrArg Fin.val h
      rw [h, Fin.insertNth_apply_succAbove]
      by_cases hk : (k : ℕ) < p
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk] at hv
        change a = (k : ℕ) at hv
        rw [if_pos (by omega), extOne_of_lt g (by omega)]
        exact congrArg g (Fin.ext hv.symm)
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by change (p : ℕ) ≤ k; omega))] at hv
        change a = (k : ℕ) + 1 at hv
        rw [if_neg (by omega), if_neg (by omega), extOne_of_lt g (by omega)]
        exact congrArg g (Fin.ext (by change (k : ℕ) = a - 1; omega))
  · have hp := p.isLt
    rw [extOne_of_le _ (by omega), if_neg (by omega), if_neg (by omega),
      extOne_of_le _ (by omega)]

theorem suffix_insertNth {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 1) → G) (a : ℕ) :
    suffix (Fin.insertNth i.castSucc (1 : G) g) a =
      if a ≤ i then suffix g a else suffix g (a - 1) := by
  refine (eq_suffix _ (fun a ↦ if a ≤ i then suffix g a else suffix g (a - 1)) (fun a ↦ ?_)
    (fun a ha ↦ ?_) a).symm
  · rw [extOne_insertNth]
    change _ = (if a < (i : ℕ) then _ else if a = (i : ℕ) then _ else _) * _
    rcases lt_trichotomy a i with h | h | h
    · rw [if_pos h.le, if_pos (by omega : a + 1 ≤ i), if_pos h, suffix_eq g a]
    · rw [if_pos h.le, if_neg (by omega : ¬ a + 1 ≤ i), if_neg (by omega), if_pos h, one_mul,
        show a + 1 - 1 = a by omega]
    · rw [if_neg (by omega : ¬ a ≤ i), if_neg (by omega : ¬ a + 1 ≤ i), if_neg (by omega),
        if_neg (by omega), suffix_eq g (a - 1), show a - 1 + 1 = a by omega,
        show a + 1 - 1 = a by omega]
  · have hi := i.isLt
    rw [if_neg (by omega), suffix_of_le g (by omega)]

/-- May's `d₀` against the face `δ₀` of the homogeneous model. -/
theorem shear_tail {n : ℕ} (g : Fin (n + 2) → G) :
    shear (Fin.tail g) = fun m ↦ shear g ((0 : Fin (n + 2)).succAbove m) := by
  funext m
  change suffix _ m = suffix g _
  rw [suffix_tail, Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _)]
  rfl

/-- May's inner faces against the faces `δ_{j+1}` of the homogeneous model. -/
theorem shear_contractNth {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 2) → G) :
    shear (Fin.contractNth j.castSucc (· * ·) g) = fun m ↦ shear g (j.succ.succAbove m) := by
  funext m
  change suffix _ m = suffix g _
  rw [suffix_contractNth j.castSucc j.isLt g]
  by_cases hm : (m : ℕ) ≤ (j.castSucc : ℕ)
  · rw [if_pos hm, Fin.succAbove_of_castSucc_lt _ _
      (Fin.lt_def.2 (by change (m : ℕ) < (j : ℕ) + 1; change (m : ℕ) ≤ j at hm; omega))]
    rfl
  · rw [if_neg hm, Fin.succAbove_of_le_castSucc _ _
      (Fin.le_def.2 (by change (j : ℕ) + 1 ≤ m; change ¬ (m : ℕ) ≤ j at hm; omega))]
    rfl

/-- May's degeneracies against the degeneracies `σ_i` of the homogeneous model. -/
theorem shear_insertNth {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 1) → G) :
    shear (Fin.insertNth i.castSucc (1 : G) g) = fun m ↦ shear g (i.predAbove m) := by
  funext m
  change suffix _ m = suffix g _
  rw [suffix_insertNth]
  by_cases hm : (m : ℕ) ≤ i
  · rw [if_pos hm, Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 hm), Fin.coe_castPred]
  · rw [if_neg hm, Fin.predAbove_of_castSucc_lt _ _ (Fin.lt_def.2 (by change (i : ℕ) < m; omega)),
      Fin.val_pred]

theorem unshear_mul_right {k : ℕ} (h : Fin (k + 1) → G) (c : G) :
    unshear (fun i ↦ h i * c) =
      Function.update (unshear h) (Fin.last k) (unshear h (Fin.last k) * c) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Function.update_self]
    change h (Fin.last k) * c * (extOne _ (k + 1))⁻¹ = h (Fin.last k) * (extOne h (k + 1))⁻¹ * c
    rw [extOne_of_le _ le_rfl, extOne_of_le h le_rfl, inv_one, mul_one, mul_one]
  | cast j =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    change h j.castSucc * c * (extOne (fun i ↦ h i * c) (j + 1))⁻¹ =
      h j.castSucc * (extOne h (j + 1))⁻¹
    rw [extOne_of_lt _ (by omega), extOne_of_lt h (by omega), mul_inv_rev, mul_assoc,
      mul_inv_cancel_left]

theorem init_contractNth {α : Type*} {n : ℕ} (j : Fin (n + 1)) (op : α → α → α)
    (x : Fin (n + 2) → α) :
    Fin.init (Fin.contractNth j.castSucc op x) = Fin.contractNth j op (Fin.init x) := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · exact (Fin.contractNth_apply_of_lt j.castSucc op x k.castSucc h).trans
      (Fin.contractNth_apply_of_lt j op (Fin.init x) k h).symm
  · exact (Fin.contractNth_apply_of_eq j.castSucc op x k.castSucc h).trans
      (Fin.contractNth_apply_of_eq j op (Fin.init x) k h).symm
  · exact (Fin.contractNth_apply_of_gt j.castSucc op x k.castSucc h).trans
      (Fin.contractNth_apply_of_gt j op (Fin.init x) k h).symm

theorem contractNth_last {α : Type*} {n : ℕ} (op : α → α → α) (x : Fin (n + 1) → α) :
    Fin.contractNth (Fin.last n) op x = Fin.init x := by
  funext k
  exact Fin.contractNth_apply_of_lt _ _ _ k k.isLt

theorem init_insertNth {α : Type*} {n : ℕ} (i : Fin (n + 1)) (y : α) (x : Fin (n + 1) → α) :
    Fin.init (α := fun _ ↦ α) (Fin.insertNth (α := fun _ ↦ α) i.castSucc y x) =
      Fin.insertNth (α := fun _ ↦ α) i y (Fin.init (α := fun _ ↦ α) x) := by
  have key : Fin.insertNth (α := fun _ ↦ α) i y (Fin.init (α := fun _ ↦ α) x) =
      Fin.init (α := fun _ ↦ α) (Fin.insertNth (α := fun _ ↦ α) i.castSucc y x) := by
    rw [Fin.insertNth_eq_iff]
    refine ⟨(Fin.insertNth_apply_same (α := fun _ ↦ α) i.castSucc y x).symm, ?_⟩
    funext j
    change x j.castSucc = Fin.insertNth (α := fun _ ↦ α) i.castSucc y x (i.succAbove j).castSucc
    rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove]
  exact key.symm

theorem orbit_mul_right {k : ℕ} (h : Fin k → G) (c : G) :
    (MulOpposite.op c • h : Fin k → G) = fun i ↦ h i * c :=
  rfl

theorem snoc_init_unshear {k : ℕ} (h : Fin (k + 1) → G) :
    Fin.snoc (Fin.init (unshear h)) (1 : G) = unshear (fun i ↦ h i * (h (Fin.last k))⁻¹) := by
  rw [unshear_mul_right]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Function.update_self]
    change (1 : G) = h (Fin.last k) * (extOne h (k + 1))⁻¹ * (h (Fin.last k))⁻¹
    rw [extOne_of_le h le_rfl, inv_one, mul_one, mul_inv_cancel]
  | cast j =>
    rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_lt_last j).ne]
    rfl

end Combinatorics

section Transport

variable {C : Type*} [Category C]

/-- A simplicial object carried along levelwise isomorphisms `e n : X_n ≅ Y n`. -/
def transport (X : SimplicialObject C) (Y : SimplexCategory → C)
    (e : ∀ n : SimplexCategory, X.obj (op n) ≅ Y n) : SimplicialObject C where
  obj n := Y n.unop
  map {n m} θ := (e n.unop).inv ≫ X.map θ ≫ (e m.unop).hom
  map_id n := by
    change (e n.unop).inv ≫ X.map (𝟙 n) ≫ (e n.unop).hom = 𝟙 _
    rw [X.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp {n m k} f g := by
    change (e n.unop).inv ≫ X.map (f ≫ g) ≫ (e k.unop).hom =
      ((e n.unop).inv ≫ X.map f ≫ (e m.unop).hom) ≫ ((e m.unop).inv ≫ X.map g ≫ (e k.unop).hom)
    rw [X.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism from the carried simplicial object back to `X`. -/
def transportIso (X : SimplicialObject C) (Y : SimplexCategory → C)
    (e : ∀ n : SimplexCategory, X.obj (op n) ≅ Y n) : transport X Y e ≅ X :=
  NatIso.ofComponents (fun n ↦ (e n.unop).symm) fun {n m} f ↦ by
    change ((e n.unop).inv ≫ X.map f ≫ (e m.unop).hom) ≫ (e m.unop).inv = (e n.unop).inv ≫ X.map f
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Transport

section Topology

variable (G : Type u) [Group G] [TopologicalSpace G]

theorem continuous_suffix [IsTopologicalGroup G] (k a : ℕ) :
    Continuous fun g : Fin k → G ↦ suffix g a :=
  continuous_list_prod _ fun i _ ↦ continuous_apply i

theorem continuous_extOne (k a : ℕ) : Continuous fun g : Fin k → G ↦ extOne g a := by
  by_cases ha : a < k
  · simp only [extOne, dif_pos ha]
    exact continuous_apply _
  · simp only [extOne, dif_neg ha]
    exact continuous_const

/-- The shear `g ↦ (g_i ⋯ g_{k-1})_i` as a homeomorphism (bar to homogeneous). -/
def shearHomeo [IsTopologicalGroup G] (k : ℕ) : (Fin k → G) ≃ₜ (Fin k → G) where
  toFun := shear
  invFun := unshear
  left_inv := unshear_shear
  right_inv := shear_unshear
  continuous_toFun := continuous_pi fun i ↦ continuous_suffix G k i
  continuous_invFun := continuous_pi fun i ↦
    (continuous_apply i).mul (continuous_extOne G k (i + 1)).inv

/-- `[h_0, …, h_k] ↦ (h_0 h_1⁻¹, …, h_{k-1} h_k⁻¹)` on the orbit space. -/
def quotToBar (k : ℕ) : MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (k + 1) → G) → (Fin k → G) :=
  Quotient.lift (fun h ↦ Fin.init (unshear h)) fun a b hab ↦ by
    obtain ⟨m, rfl⟩ := hab
    change Fin.init (unshear (MulOpposite.op m.unop • b)) = _
    rw [orbit_mul_right, unshear_mul_right, Fin.init_update_last]

/-- `g ↦ [g_0 ⋯ g_{k-1}, …, g_{k-1}, 1]`. -/
def barToQuot (k : ℕ) (g : Fin k → G) : MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (k + 1) → G) :=
  Quotient.mk'' (shear (Fin.snoc g 1))

theorem continuous_snoc_one (k : ℕ) :
    Continuous fun g : Fin k → G ↦ (Fin.snoc g 1 : Fin (k + 1) → G) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_const
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact continuous_apply j

/-- The orbit space `G^{k+1}/G` (diagonal right action) is homeomorphic to `G^k`. -/
def quotHomeo [IsTopologicalGroup G] (k : ℕ) :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (k + 1) → G) ≃ₜ (Fin k → G) where
  toFun := quotToBar G k
  invFun := barToQuot G k
  left_inv x := Quotient.inductionOn' x fun h ↦ by
    change Quotient.mk'' (shear (Fin.snoc (Fin.init (unshear h)) 1)) = Quotient.mk'' h
    rw [snoc_init_unshear, shear_unshear]
    exact Quotient.sound ⟨MulOpposite.op (h (Fin.last k))⁻¹, rfl⟩
  right_inv g := by
    change Fin.init (unshear (shear (Fin.snoc g 1))) = g
    rw [unshear_shear, Fin.init_snoc]
  continuous_toFun := by
    unfold quotToBar
    exact Continuous.quotient_lift (f := fun h : Fin (k + 1) → G ↦ Fin.init (unshear h))
      (continuous_pi fun i : Fin k ↦ (continuous_apply i.castSucc).comp
        (shearHomeo G (k + 1)).symm.continuous) _
  continuous_invFun := continuous_quotient_mk'.comp
    ((shearHomeo G (k + 1)).continuous.comp (continuous_snoc_one G k))

/-- May's `E_•(G)` in bar coordinates, levels `G^{n+1}`. -/
noncomputable def barE [IsTopologicalGroup G] : SimplicialObject TopCat.{u} :=
  transport (TopCat.groupE G) (fun n ↦ TopCat.of (Fin (n.len + 1) → G))
    fun n ↦ TopCat.isoOfHomeo (shearHomeo G (n.len + 1)).symm

/-- May's `B_•(G)` in bar coordinates, levels `G^n`. -/
noncomputable def barB [IsTopologicalGroup G] : SimplicialObject TopCat.{u} :=
  transport (TopCat.groupB G) (fun n ↦ TopCat.of (Fin n.len → G))
    fun n ↦ TopCat.isoOfHomeo (quotHomeo G n.len)

end Topology

section Printed

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The faces and degeneracies of the bar construction `E_•(G)` in its usual coordinates, read
through homeomorphisms `e n : X_n ≃ₜ G^{n+1}`: the face `d₀` drops the first coordinate, the
face `dᵢ` for `1 ≤ i ≤ n` multiplies the `i`-th coordinate with the next one, and the degeneracy
`sᵢ` for `0 ≤ i ≤ n` inserts the unit after the first `i` coordinates. -/
def PrintedBarE (X : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G)) :
    Prop :=
  (∀ (n : ℕ) (g : Fin (n + 2) → G), e n (X.δ 0 ((e (n + 1)).symm g)) = Fin.tail g) ∧
  (∀ (n : ℕ) (j : Fin (n + 1)) (g : Fin (n + 2) → G),
    e n (X.δ j.succ ((e (n + 1)).symm g)) = Fin.contractNth j.castSucc (· * ·) g) ∧
  (∀ (n : ℕ) (i : Fin (n + 1)) (g : Fin (n + 1) → G),
    e (n + 1) (X.σ i ((e n).symm g)) = Fin.insertNth i.castSucc 1 g)

/-- The faces and degeneracies of the bar construction `B_•(G)` in its usual coordinates, read
through homeomorphisms `e n : Y_n ≃ₜ G^n`: the face `d₀` drops the first coordinate, the face
`dᵢ` for `1 ≤ i < n` multiplies the `i`-th coordinate with the next one, the last face `d_n`
drops the last coordinate, and the degeneracy `sᵢ` inserts the unit after the first `i`
coordinates. These are the formulas of `E_•(G)` with the last coordinate left out. -/
def PrintedBarB (Y : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G)) : Prop :=
  (∀ (n : ℕ) (g : Fin (n + 1) → G), e n (Y.δ 0 ((e (n + 1)).symm g)) = Fin.tail g) ∧
  (∀ (n : ℕ) (j : Fin n) (g : Fin (n + 1) → G),
    e n (Y.δ j.castSucc.succ ((e (n + 1)).symm g)) = Fin.contractNth j.castSucc (· * ·) g) ∧
  (∀ (n : ℕ) (g : Fin (n + 1) → G),
    e n (Y.δ (Fin.last (n + 1)) ((e (n + 1)).symm g)) = Fin.init g) ∧
  (∀ (n : ℕ) (i : Fin (n + 1)) (g : Fin n → G),
    e (n + 1) (Y.σ i ((e n).symm g)) = Fin.insertNth i 1 g)

variable [IsTopologicalGroup G]

theorem printedBarE_barE : PrintedBarE G (barE G) fun _ ↦ Homeomorph.refl _ := by
  refine ⟨fun n g ↦ ?_, fun n j g ↦ ?_, fun n i g ↦ ?_⟩
  · change unshear (fun m ↦ shear g ((0 : Fin (n + 2)).succAbove m)) = Fin.tail g
    rw [← shear_tail, unshear_shear]
  · change unshear (fun m ↦ shear g (j.succ.succAbove m)) = _
    rw [← shear_contractNth, unshear_shear]
  · change unshear (fun m ↦ shear g (i.predAbove m)) = _
    rw [← shear_insertNth, unshear_shear]

theorem printedBarB_barB : PrintedBarB G (barB G) fun _ ↦ Homeomorph.refl _ := by
  refine ⟨fun n g ↦ ?_, fun n j g ↦ ?_, fun n g ↦ ?_, fun n i g ↦ ?_⟩
  · change Fin.init (unshear (fun m ↦ shear (Fin.snoc g 1) ((0 : Fin (n + 2)).succAbove m))) =
      Fin.tail g
    rw [← shear_tail, unshear_shear, ← Fin.tail_init_eq_init_tail, Fin.init_snoc]
  · change Fin.init (unshear (fun m ↦ shear (Fin.snoc g 1) (j.castSucc.succ.succAbove m))) = _
    rw [← shear_contractNth, unshear_shear, init_contractNth, Fin.init_snoc]
  · change Fin.init (unshear (fun m ↦ shear (Fin.snoc g 1) ((Fin.last (n + 1)).succAbove m))) = _
    rw [← Fin.succ_last, ← shear_contractNth, unshear_shear, init_contractNth, Fin.init_snoc,
      contractNth_last]
  · change Fin.init (unshear (fun m ↦ shear (Fin.snoc g 1) (i.predAbove m))) = _
    rw [← shear_insertNth, unshear_shear, init_insertNth, Fin.init_snoc]

/-- The shear as an isomorphism of simplicial spaces `barE G ≅ groupE G`. -/
noncomputable def barEIso : barE G ≅ TopCat.groupE G := transportIso _ _ _

/-- The isomorphism of simplicial spaces `barB G ≅ groupB G`. -/
noncomputable def barBIso : barB G ≅ TopCat.groupB G := transportIso _ _ _

/-- Projection on the first `n` coordinates, `barE G ⟶ barB G`. -/
noncomputable def barProj : barE G ⟶ barB G :=
  (barEIso G).hom ≫ TopCat.groupEProj G ≫ (barBIso G).inv

theorem barEIso_hom_apply (n : ℕ) (g : Fin (n + 1) → G) (i : Fin (n + 1)) :
    (barEIso G).hom.app (op ⦋n⦌) g i = ((List.ofFn g).drop i).prod :=
  suffix_eq_prod_drop g i

theorem barEIso_inv_apply (n : ℕ) (h : Fin (n + 1) → G) :
    ((barEIso G).inv.app (op ⦋n⦌) h : Fin (n + 1) → G) (Fin.last n) = h (Fin.last n) ∧
      ∀ i : Fin n, ((barEIso G).inv.app (op ⦋n⦌) h : Fin (n + 1) → G) i.castSucc =
        h i.castSucc * (h i.succ)⁻¹ := by
  refine ⟨?_, fun i ↦ ?_⟩
  · change h (Fin.last n) * (extOne h ((Fin.last n : ℕ) + 1))⁻¹ = h (Fin.last n)
    rw [extOne_of_le h (by have := Fin.val_last n; omega), inv_one, mul_one]
  · change h i.castSucc * (extOne h ((i.castSucc : ℕ) + 1))⁻¹ = h i.castSucc * (h i.succ)⁻¹
    rw [extOne_of_lt h (by change (i : ℕ) + 1 < n + 1; omega)]
    rfl

theorem barEIso_hom_mul_right (n : ℕ) (g : Fin (n + 1) → G) (a : G) :
    (barEIso G).hom.app (op ⦋n⦌) (Function.update g (Fin.last n) (g (Fin.last n) * a)) =
      fun i ↦ ((barEIso G).hom.app (op ⦋n⦌) g : Fin (n + 1) → G) i * a := by
  change shear (Function.update g (Fin.last n) (g (Fin.last n) * a)) = fun i ↦ shear g i * a
  have key := unshear_mul_right (shear g) a
  rw [unshear_shear] at key
  rw [← key, shear_unshear]

theorem barBIso_inv_apply (n : ℕ) (h : Fin (n + 1) → G) :
    ((barBIso G).inv.app (op ⦋n⦌) (Quotient.mk'' h) : Fin n → G) =
      fun i ↦ h i.castSucc * (h i.succ)⁻¹ := by
  funext i
  change h i.castSucc * (extOne h ((i.castSucc : ℕ) + 1))⁻¹ = h i.castSucc * (h i.succ)⁻¹
  have hi : (i : ℕ) < n := i.isLt
  rw [extOne_of_lt h (by change (i : ℕ) + 1 < n + 1; omega)]
  rfl

theorem barBIso_hom_apply (n : ℕ) (g : Fin n → G) :
    (barBIso G).hom.app (op ⦋n⦌) g =
      (Quotient.mk'' (fun i ↦ ((List.ofFn (Fin.snoc g 1 : Fin (n + 1) → G)).drop i).prod) :
        MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (n + 1) → G)) :=
  congrArg Quotient.mk'' (funext fun i ↦ suffix_eq_prod_drop _ i)

theorem barProj_apply (n : ℕ) (x : Fin (n + 1) → G) :
    ((barProj G).app (op ⦋n⦌) x : Fin n → G) = Fin.init x := by
  change Fin.init (unshear (shear x)) = Fin.init x
  rw [unshear_shear]

theorem barProj_comp : barProj G ≫ (barBIso G).hom = (barEIso G).hom ≫ TopCat.groupEProj G := by
  simp only [barProj, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- `TopCat.groupE` against May's printed `E_•(G)`: for a topological group `G`, the simplicial
space with levels `G^{n+1}` and May's printed faces and degeneracies (`PrintedBarE`) is
isomorphic to `groupE G` by `(g₁, …, g_{n+1}) ↦ (h₀, …, h_n)`, `h_i = g_{i+1} ⋯ g_{n+1}`, with
inverse `g_{i+1} = h_i h_{i+1}⁻¹`, `g_{n+1} = h_n`; May's right action on the last coordinate
goes to the diagonal right action of `groupE G`. The levels carry the product topology of
`TopCat`.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem groupE_iso_printed :
    ∃ (X : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G))
      (φ : X ≅ TopCat.groupE G),
      PrintedBarE G X e ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (i : Fin (n + 1)),
        φ.hom.app (op ⦋n⦌) ((e n).symm g) i = ((List.ofFn g).drop i).prod) ∧
      (∀ (n : ℕ) (h : Fin (n + 1) → G),
        e n (φ.inv.app (op ⦋n⦌) h) (Fin.last n) = h (Fin.last n) ∧
        ∀ i : Fin n, e n (φ.inv.app (op ⦋n⦌) h) i.castSucc = h i.castSucc * (h i.succ)⁻¹) ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (a : G),
        φ.hom.app (op ⦋n⦌) ((e n).symm (Function.update g (Fin.last n) (g (Fin.last n) * a))) =
          fun i ↦ φ.hom.app (op ⦋n⦌) ((e n).symm g) i * a) :=
  ⟨barE G, fun _ ↦ Homeomorph.refl _, barEIso G, printedBarE_barE G, barEIso_hom_apply G,
    barEIso_inv_apply G, barEIso_hom_mul_right G⟩

/-- `TopCat.groupB` against May's printed `B_•(G)`: for a topological group `G`, the simplicial
space with levels `G^n` and May's printed faces and degeneracies (`PrintedBarB`) is isomorphic
to `groupB G`; the inverse is `[h₀, …, h_n] ↦ (h₀h₁⁻¹, …, h_{n-1}h_n⁻¹)` and the isomorphism is
`g ↦ [g₁ ⋯ g_n, …, g_n, e]`. The levels carry the product topology of `TopCat`.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem groupB_iso_printed :
    ∃ (Y : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G))
      (ψ : Y ≅ TopCat.groupB G),
      PrintedBarB G Y e ∧
      (∀ (n : ℕ) (h : Fin (n + 1) → G),
        e n (ψ.inv.app (op ⦋n⦌) (Quotient.mk'' h)) = fun i ↦ h i.castSucc * (h i.succ)⁻¹) ∧
      (∀ (n : ℕ) (g : Fin n → G),
        ψ.hom.app (op ⦋n⦌) ((e n).symm g) =
          (Quotient.mk'' (fun i ↦ ((List.ofFn (Fin.snoc g 1 : Fin (n + 1) → G)).drop i).prod) :
            MulAction.orbitRel.Quotient Gᵐᵒᵖ (Fin (n + 1) → G))) :=
  ⟨barB G, fun _ ↦ Homeomorph.refl _, barBIso G, printedBarB_barB G, barBIso_inv_apply G,
    barBIso_hom_apply G⟩

/-- `TopCat.groupEProj` against May's printed `p_• : E_•(G) ⟶ B_•(G)`, the projection on the
first `n` coordinates: for a topological group `G`, under the isomorphisms `φ` of
`groupE_iso_printed` (equivariant from the last coordinate to the diagonal action) and `ψ` of
`groupB_iso_printed`, `groupEProj G ∘ φ = ψ ∘ p_•`.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem groupEProj_iso_printed :
    ∃ (X : SimplicialObject TopCat.{u}) (eX : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G))
      (φ : X ≅ TopCat.groupE G) (Y : SimplicialObject TopCat.{u})
      (eY : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G)) (ψ : Y ≅ TopCat.groupB G) (p : X ⟶ Y),
      PrintedBarE G X eX ∧ PrintedBarB G Y eY ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (i : Fin (n + 1)),
        φ.hom.app (op ⦋n⦌) ((eX n).symm g) i = ((List.ofFn g).drop i).prod) ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (a : G),
        φ.hom.app (op ⦋n⦌) ((eX n).symm (Function.update g (Fin.last n) (g (Fin.last n) * a))) =
          fun i ↦ φ.hom.app (op ⦋n⦌) ((eX n).symm g) i * a) ∧
      (∀ (n : ℕ) (h : Fin (n + 1) → G),
        eY n (ψ.inv.app (op ⦋n⦌) (Quotient.mk'' h)) = fun i ↦ h i.castSucc * (h i.succ)⁻¹) ∧
      (∀ (n : ℕ) (x : X _⦋n⦌), eY n (p.app (op ⦋n⦌) x) = Fin.init (eX n x)) ∧
      p ≫ ψ.hom = φ.hom ≫ TopCat.groupEProj G :=
  ⟨barE G, fun _ ↦ Homeomorph.refl _, barEIso G, barB G, fun _ ↦ Homeomorph.refl _, barBIso G,
    barProj G, printedBarE_barE G, printedBarB_barB G, barEIso_hom_apply G,
    barEIso_hom_mul_right G, barBIso_inv_apply G, barProj_apply G, barProj_comp G⟩

/-- `TopCat.universalSpace` against May's printed `E(G) = |E_•(G)|`: for a topological group
`G`, the realization of the simplicial space with May's printed faces and degeneracies
(`PrintedBarE`) is homeomorphic to `universalSpace G` (existence only; proved by realizing the
equivariant isomorphism of `groupE_iso_printed`). The levels carry the product topology of
`TopCat`. Only the existence of this isomorphism is stated; that it is the realization of the
isomorphisms above lies in the proof, not in the statement.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem universalSpace_iso_printed :
    ∃ (X : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G))
      (φ : X ≅ TopCat.groupE G),
      PrintedBarE G X e ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (i : Fin (n + 1)),
        φ.hom.app (op ⦋n⦌) ((e n).symm g) i = ((List.ofFn g).drop i).prod) ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (a : G),
        φ.hom.app (op ⦋n⦌) ((e n).symm (Function.update g (Fin.last n) (g (Fin.last n) * a))) =
          fun i ↦ φ.hom.app (op ⦋n⦌) ((e n).symm g) i * a) ∧
      Nonempty (SimplicialObject.geometricRealization.obj X ≅ TopCat.universalSpace G) :=
  ⟨barE G, fun _ ↦ Homeomorph.refl _, barEIso G, printedBarE_barE G, barEIso_hom_apply G,
    barEIso_hom_mul_right G, ⟨SimplicialObject.geometricRealization.mapIso (barEIso G)⟩⟩

/-- `TopCat.classifyingSpace` against May's printed `B(G) = |B_•(G)|`: for a topological group
`G`, the realization of the simplicial space with May's printed faces and degeneracies
(`PrintedBarB`) is homeomorphic to `classifyingSpace G` (existence only; proved by realizing the
isomorphism of `groupB_iso_printed`), whose inverse is
`[h₀, …, h_n] ↦ (h₀h₁⁻¹, …, h_{n-1}h_n⁻¹)`.
Only the existence of this isomorphism is stated; that it is the realization of the isomorphisms
above lies in the proof, not in the statement.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem classifyingSpace_iso_printed :
    ∃ (Y : SimplicialObject TopCat.{u}) (e : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G))
      (ψ : Y ≅ TopCat.groupB G),
      PrintedBarB G Y e ∧
      (∀ (n : ℕ) (h : Fin (n + 1) → G),
        e n (ψ.inv.app (op ⦋n⦌) (Quotient.mk'' h)) = fun i ↦ h i.castSucc * (h i.succ)⁻¹) ∧
      Nonempty (SimplicialObject.geometricRealization.obj Y ≅ TopCat.classifyingSpace G) :=
  ⟨barB G, fun _ ↦ Homeomorph.refl _, barBIso G, printedBarB_barB G, barBIso_inv_apply G,
    ⟨SimplicialObject.geometricRealization.mapIso (barBIso G)⟩⟩

/-- `TopCat.universalSpaceProj` against May's printed `p = |p_•| : E(G) ⟶ B(G)`: for a
topological group `G`, the realization of the projection on the first `n` coordinates between
the simplicial spaces with May's printed faces and degeneracies is isomorphic, as an arrow, to
`universalSpaceProj G` (existence only; proved by realizing the isomorphisms of
`groupEProj_iso_printed`). Only the existence of this isomorphism is stated; that it is the
realization of the isomorphisms above lies in the proof, not in the statement.
See more: May, A concise course in algebraic topology, §16.5, p. 136. -/
theorem universalSpaceProj_iso_printed :
    ∃ (X : SimplicialObject TopCat.{u}) (eX : ∀ n : ℕ, X _⦋n⦌ ≃ₜ (Fin (n + 1) → G))
      (φ : X ≅ TopCat.groupE G) (Y : SimplicialObject TopCat.{u})
      (eY : ∀ n : ℕ, Y _⦋n⦌ ≃ₜ (Fin n → G)) (ψ : Y ≅ TopCat.groupB G) (p : X ⟶ Y),
      PrintedBarE G X eX ∧ PrintedBarB G Y eY ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (i : Fin (n + 1)),
        φ.hom.app (op ⦋n⦌) ((eX n).symm g) i = ((List.ofFn g).drop i).prod) ∧
      (∀ (n : ℕ) (g : Fin (n + 1) → G) (a : G),
        φ.hom.app (op ⦋n⦌) ((eX n).symm (Function.update g (Fin.last n) (g (Fin.last n) * a))) =
          fun i ↦ φ.hom.app (op ⦋n⦌) ((eX n).symm g) i * a) ∧
      (∀ (n : ℕ) (h : Fin (n + 1) → G),
        eY n (ψ.inv.app (op ⦋n⦌) (Quotient.mk'' h)) = fun i ↦ h i.castSucc * (h i.succ)⁻¹) ∧
      (∀ (n : ℕ) (x : X _⦋n⦌), eY n (p.app (op ⦋n⦌) x) = Fin.init (eX n x)) ∧
      p ≫ ψ.hom = φ.hom ≫ TopCat.groupEProj G ∧
      Nonempty (Arrow.mk (SimplicialObject.geometricRealization.map p) ≅
        Arrow.mk (TopCat.universalSpaceProj G)) := by
  refine ⟨barE G, fun _ ↦ Homeomorph.refl _, barEIso G, barB G, fun _ ↦ Homeomorph.refl _,
    barBIso G, barProj G, printedBarE_barE G, printedBarB_barB G, barEIso_hom_apply G,
    barEIso_hom_mul_right G, barBIso_inv_apply G, barProj_apply G, barProj_comp G, ⟨?_⟩⟩
  refine Arrow.isoMk (SimplicialObject.geometricRealization.mapIso (barEIso G))
    (SimplicialObject.geometricRealization.mapIso (barBIso G)) ?_
  change SimplicialObject.geometricRealization.map (barEIso G).hom ≫
      SimplicialObject.geometricRealization.map (TopCat.groupEProj G) =
    SimplicialObject.geometricRealization.map (barProj G) ≫
      SimplicialObject.geometricRealization.map (barBIso G).hom
  rw [← Functor.map_comp, ← Functor.map_comp, barProj_comp]

end Printed

end TopCat.EnrichedBarAgreement
