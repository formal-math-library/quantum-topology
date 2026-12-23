import Canon.Lemmas.Algebra.SimplicialModules.TotalHomology
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

/-!
# Tensor products with free modules on sums of standard simplices

A sum of standard simplices contracts onto its first vertices by putting the first values of a
simplex to zero.  So a simplicial differential module that is totally exact stays so after
tensoring with the free module on such a sum.

## Main results

* `SimplicialDifferential.exact_totalMap_tensor_free`: total exactness passes from `C` to the tensor
  product of `C` with the free module on a sum of standard simplices.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum PresheafOfModules

namespace SimplicialDifferential

variable {ι : Type u} (m : ι → ℕ)

/-- The sum of standard simplices of the dimensions `m`, as a presheaf of sets. -/
def simplices : SimplexCategoryᵒᵖ ⥤ Type u where
  obj n := Σ e : ι, (n.unop ⟶ ⦋m e⦌)
  map θ := ↾fun x => ⟨x.1, θ.unop ≫ x.2⟩

variable {m}

/-- A simplex with its values at the first `k` vertices put to zero. -/
def zeroBelow {n : SimplexCategoryᵒᵖ} (k : ℕ) (x : (simplices m).obj n) :
    (simplices m).obj n :=
  ⟨x.1, SimplexCategory.Hom.mk
    ⟨fun j => if (j : ℕ) < k then 0 else x.2.toOrderHom j, fun i j hij => by
      dsimp only
      split_ifs with hi hj hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (lt_of_le_of_lt (Fin.val_fin_le.2 hij) hj) hi
      · exact x.2.toOrderHom.monotone hij⟩⟩

/-- An operator moves the vanishing of the first values to those that it sends among them. -/
theorem simplices_map_zeroBelow {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) {k k' : ℕ}
    (h : ∀ j, (θ.unop.toOrderHom j : ℕ) < k ↔ (j : ℕ) < k') (x : (simplices m).obj a) :
    (simplices m).map θ (zeroBelow k x) = zeroBelow k' ((simplices m).map θ x) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext j : 3
  change (if (θ.unop.toOrderHom j : ℕ) < k then 0 else x.2.toOrderHom (θ.unop.toOrderHom j)) =
    if (j : ℕ) < k' then 0 else x.2.toOrderHom (θ.unop.toOrderHom j)
  simp only [h j]

/-- Putting no value to zero does nothing. -/
theorem zeroBelow_zero {n : SimplexCategoryᵒᵖ} (x : (simplices m).obj n) : zeroBelow 0 x = x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext j : 3
  change (if (j : ℕ) < 0 then 0 else x.2.toOrderHom j) = x.2.toOrderHom j
  simp

variable (ι) in
/-- The index set, as a constant presheaf of sets. -/
abbrev points : SimplexCategoryᵒᵖ ⥤ Type u :=
  (Functor.const _).obj ι

variable (m) in
/-- The component of a simplex. -/
def component : simplices m ⟶ points ι where
  app _ := ↾fun x => x.1

variable (m) in
/-- The first vertex of each component. -/
def vertex : points ι ⟶ simplices m where
  app _ := ↾fun e => ⟨e, SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩
  naturality _ _ _ := by
    ext e
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext j : 3
    rfl

/-- Putting all values to zero gives the first vertex of the component. -/
theorem zeroBelow_of_le {n : SimplexCategoryᵒᵖ} {k : ℕ} (hk : n.unop.len + 1 ≤ k)
    (x : (simplices m).obj n) :
    zeroBelow k x = (component m ≫ vertex m).app n x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext j : 3
  change (if (j : ℕ) < k then 0 else x.2.toOrderHom j) = 0
  rw [if_pos (j.isLt.trans_le hk)]

variable {A : SimplicialObject CommRingCat.{u}}
  (C : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- The free module on a presheaf of sets over the simplicial ring. -/
noncomputable abbrev freeOn (S : SimplexCategoryᵒᵖ ⥤ Type u) :
    PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat) :=
  (PresheafOfModules.free _).obj S

/-- The endomorphism of a level that a map of the simplices of this level induces. -/
noncomputable def levelMap {S : SimplexCategoryᵒᵖ ⥤ Type u} (n : SimplexCategoryᵒᵖ)
    (z : S.obj n → S.obj n) : (C ⊗ freeOn S).obj n →+ (C ⊗ freeOn S).obj n :=
  (MonoidalCategory.whiskerLeft (C := ModuleCat (A.obj n)) (C.obj n)
    ((ModuleCat.free (A.obj n)).map (↾z))).hom.toAddMonoidHom

/-- The endomorphism of a level on a pure tensor with a generator. -/
theorem levelMap_tmul {S : SimplexCategoryᵒᵖ ⥤ Type u} (n : SimplexCategoryᵒᵖ)
    (z : S.obj n → S.obj n) (c : C.obj n) (s : S.obj n) :
    levelMap C n z (c ⊗ₜ[A.obj n] ModuleCat.freeMk s) =
      c ⊗ₜ[A.obj n] ModuleCat.freeMk (z s) :=
  congrArg (c ⊗ₜ[A.obj n] ·) (ModuleCat.free_map_apply (↾z) s)

/-- Additive maps out of a level of `C ⊗ free S` agree when they do on tensors with multiples
of generators. -/
theorem tensorFree_ext {S : SimplexCategoryᵒᵖ ⥤ Type u} {n : SimplexCategoryᵒᵖ} {G : Type u}
    [AddCommGroup G] {f g : (C ⊗ freeOn S).obj n →+ G}
    (h : ∀ (c : C.obj n) (s : S.obj n),
      f (c ⊗ₜ[A.obj n] ModuleCat.freeMk s) = g (c ⊗ₜ[A.obj n] ModuleCat.freeMk s)) : f = g := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add x y hx hy => exact ((map_add f x y).trans (congrArg₂ _ hx hy)).trans (map_add g x y).symm
  | tmul c v =>
    refine DFunLike.congr_fun (Finsupp.addHom_ext
      (f := f.comp (TensorProduct.mk (A.obj n) (C.obj n) ((freeOn S).obj n) c).toAddMonoidHom)
      (g := g.comp (TensorProduct.mk (A.obj n) (C.obj n) ((freeOn S).obj n) c).toAddMonoidHom)
      fun s r => ?_) v
    let F : ModuleCat (A.obj n) := (freeOn S).obj n
    let r' : A.obj n := r
    let v₀ : F := ModuleCat.freeMk s
    let w : F := Finsupp.single s r
    have h₁ : w = r' • v₀ := (Finsupp.smul_single_one s r).symm
    have hr : c ⊗ₜ[A.obj n] w = (r' • c) ⊗ₜ[A.obj n] v₀ :=
      (congrArg (fun w : F => c ⊗ₜ[A.obj n] w) h₁).trans
        ((TensorProduct.tmul_smul r' c v₀).trans (TensorProduct.smul_tmul' r' c v₀))
    exact ((congrArg f hr).trans (h _ s)).trans (congrArg g hr).symm

/-- An operator on `C ⊗ free S` sends a tensor with a generator to one. -/
theorem map_tmul_freeMk {S : SimplexCategoryᵒᵖ ⥤ Type u} {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b)
    (c : C.obj a) (s : S.obj a) :
    (C ⊗ freeOn S).presheaf.map θ (c ⊗ₜ[A.obj a] ModuleCat.freeMk s) =
      C.map θ c ⊗ₜ[A.obj b] ModuleCat.freeMk (S.map θ s) :=
  (Monoidal.tensorObj_map_tmul θ c _).trans (congrArg (C.map θ c ⊗ₜ[A.obj b] ·)
    (ModuleCat.freeDesc_apply _ _))

/-- An operator moves the collapse of the first values. -/
theorem map_levelMap_zeroBelow {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) {k k' : ℕ}
    (h : ∀ j, (θ.unop.toOrderHom j : ℕ) < k ↔ (j : ℕ) < k')
    (x : (C ⊗ freeOn (simplices m)).obj a) :
    (C ⊗ freeOn (simplices m)).presheaf.map θ (levelMap C a (zeroBelow k) x) =
      levelMap C b (zeroBelow k') ((C ⊗ freeOn (simplices m)).presheaf.map θ x) := by
  refine DFunLike.congr_fun (tensorFree_ext C
    (f := ((C ⊗ freeOn (simplices m)).presheaf.map θ).hom.comp (levelMap C a (zeroBelow k)))
    (g := (levelMap C b (zeroBelow k')).comp ((C ⊗ freeOn (simplices m)).presheaf.map θ).hom)
    fun c s => ?_) x
  exact (congrArg _ (levelMap_tmul C a _ c s)).trans ((map_tmul_freeMk C θ c _).trans
    ((congrArg (C.map θ c ⊗ₜ[A.obj b] ·)
      (congrArg ModuleCat.freeMk (simplices_map_zeroBelow θ h s))).trans
        ((levelMap_tmul C b _ _ _).symm.trans (congrArg _ (map_tmul_freeMk C θ c s).symm))))

/-- The map of `C ⊗ free S` into `C ⊗ free S'` of a map of presheaves of sets. -/
noncomputable abbrev tensorFreeMap {S S' : SimplexCategoryᵒᵖ ⥤ Type u} (f : S ⟶ S') :
    C ⊗ freeOn S ⟶ C ⊗ freeOn S' :=
  C ◁ (PresheafOfModules.free _).map f

/-- The collapse of all values is the map through the first vertices. -/
theorem levelMap_zeroBelow_of_le {n : SimplexCategoryᵒᵖ} {k : ℕ} (hk : n.unop.len + 1 ≤ k)
    (x : (C ⊗ freeOn (simplices m)).obj n) :
    levelMap C n (zeroBelow k) x = (tensorFreeMap C (component m ≫ vertex m)).app n x := by
  refine DFunLike.congr_fun (tensorFree_ext C
    (g := ((tensorFreeMap C (component m ≫ vertex m)).app n).hom.toAddMonoidHom)
    fun c s => ?_) x
  rw [levelMap_tmul, zeroBelow_of_le hk]
  exact (congrArg (c ⊗ₜ[A.obj n] ·) (ModuleCat.free_map_apply _ s)).symm

/-- The collapse of no value is the identity. -/
theorem levelMap_zeroBelow_zero {n : SimplexCategoryᵒᵖ}
    (x : (C ⊗ freeOn (simplices m)).obj n) : levelMap C n (zeroBelow 0) x = x := by
  refine DFunLike.congr_fun (tensorFree_ext C (g := AddMonoidHom.id _) fun c s => ?_) x
  rw [levelMap_tmul, zeroBelow_zero]
  rfl

/-- The values of a coface. -/
theorem δ_val {n : ℕ} (a : Fin (n + 2)) (j : Fin (n + 1)) :
    ((SimplexCategory.δ a).toOrderHom j : ℕ) = if (j : ℕ) < a then (j : ℕ) else (j : ℕ) + 1 := by
  change ((a.succAbove j : Fin (n + 2)) : ℕ) = _
  rw [Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The values of a codegeneracy. -/
theorem σ_val {n : ℕ} (a : Fin (n + 1)) (j : Fin (n + 2)) :
    ((SimplexCategory.σ a).toOrderHom j : ℕ) = if (a : ℕ) < j then (j : ℕ) - 1 else (j : ℕ) := by
  change ((a.predAbove j : Fin (n + 1)) : ℕ) = _
  rw [Fin.predAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

variable (m) in
/-- The contraction of `C ⊗ free` of a sum of simplices onto the first vertices. -/
noncomputable def contraction :
    SimplicialObject.Homotopy ((toPresheaf _).map (tensorFreeMap C (component m ≫ vertex m)))
      ((toPresheaf _).map (𝟙 (C ⊗ freeOn (simplices m)))) where
  h {n} i := AddCommGrpCat.ofHom ((levelMap C (op ⦋n + 1⦌) (zeroBelow ((i : ℕ) + 1))).comp
    (SimplicialObject.σ ((C ⊗ freeOn (simplices m)).presheaf) i).hom)
  h_zero_comp_δ_zero n := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := 0) (fun j => ?_) _).trans
      ((levelMap_zeroBelow_zero C _).trans ?_)
    · refine (iff_of_eq (congrArg (· < _) (δ_val 0 j))).trans ?_
      simp
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_self ((C ⊗ freeOn (simplices m)).presheaf) (i := 0)) x
  h_last_comp_δ_last n := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := n + 1) (fun j => ?_) _).trans
      ((levelMap_zeroBelow_of_le C le_rfl _).trans (congrArg _ ?_))
    · refine (iff_of_eq (congrArg (· < _) (δ_val (Fin.last (n + 1)) j))).trans ?_
      simp [j.isLt]
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_succ ((C ⊗ freeOn (simplices m)).presheaf)
          (i := Fin.last n)) x
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 1) (fun t => ?_) _).trans (congrArg _ ?_)
    · simp only [Fin.le_def, Fin.val_castSucc] at hij
      refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le ((C ⊗ freeOn (simplices m)).presheaf) hij) x
  h_succ_comp_δ_castSucc_succ {n} j := by
    ext x
    refine ((map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 1) (fun t => ?_) _).trans
      (congrArg _ ?_)).trans (map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 1) (fun t => ?_) _).symm
    · refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact (ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_self ((C ⊗ freeOn (simplices m)).presheaf)
          (i := j.succ)) x).trans
          (ConcreteCategory.congr_hom
            (SimplicialObject.δ_comp_σ_succ ((C ⊗ freeOn (simplices m)).presheaf)
              (i := j.castSucc)) x).symm
    · refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 1) (fun t => ?_) _).trans (congrArg _ ?_)
    · simp only [Fin.lt_def, Fin.val_castSucc] at hji
      refine (iff_of_eq (congrArg (· < _) (δ_val _ t))).trans ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_gt ((C ⊗ freeOn (simplices m)).presheaf) hji) x
  h_comp_σ_castSucc_of_le {n} i j hij := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 2) (fun t => ?_) _).trans (congrArg _ ?_)
    · simp only [Fin.le_def] at hij
      refine (iff_of_eq (congrArg (· < _) (σ_val _ t))).trans ?_
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.σ_comp_σ ((C ⊗ freeOn (simplices m)).presheaf) hij) x
  h_comp_σ_succ_of_lt {n} i j hji := by
    ext x
    refine (map_levelMap_zeroBelow C _ (k' := (j : ℕ) + 1) (fun t => ?_) _).trans (congrArg _ ?_)
    · simp only [Fin.le_def] at hji
      refine (iff_of_eq (congrArg (· < _) (σ_val _ t))).trans ?_
      simp only [Fin.val_succ]
      split_ifs <;> omega
    · exact (ConcreteCategory.congr_hom
        (SimplicialObject.σ_comp_σ ((C ⊗ freeOn (simplices m)).presheaf) hji) x).symm

/-- Tensoring a map of square zero with a module gives one of square zero. -/
theorem whiskerRight_comp_self {X : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    {d : X ⟶ X} (hd : d ≫ d = 0) (Y : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :
    d ▷ Y ≫ d ▷ Y = (0 : X ⊗ Y ⟶ X ⊗ Y) := by
  rw [← comp_whiskerRight, hd]
  ext1 n
  exact MonoidalPreadditive.zero_whiskerRight (C := ModuleCat (A.obj n)) (X := Y.obj n)

/-- The constant generator of a point, as a map out of the unit. -/
noncomputable def single (e : ι) :
    𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) ⟶ freeOn (points ι) :=
  (PresheafOfModules.unitHomEquiv _).symm
    ⟨fun _ => ModuleCat.freeMk e, fun _ => ModuleCat.freeDesc_apply _ _⟩

open Classical in
/-- The coefficient of a point, as a map into the unit. -/
noncomputable def select (e : ι) :
    freeOn (points ι) ⟶ 𝟙_ (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
  PresheafOfModules.freeObjDesc
    { app := fun n => ↾fun e' => if e' = e then (1 : A.obj n) else (0 : A.obj n)
      naturality := fun a b θ => by
        ext e'
        change (if e' = e then (1 : A.obj b) else 0) =
          A.map θ (if e' = e then (1 : A.obj a) else 0)
        split_ifs <;> simp }

/-- The coordinate of `C ⊗ free ι` at a point. -/
noncomputable def coordinate (e : ι) : C ⊗ freeOn (points ι) ⟶ C :=
  C ◁ select e ≫ (ρ_ C).hom

/-- The summand of `C ⊗ free ι` at a point. -/
noncomputable def insertion (e : ι) : C ⟶ C ⊗ freeOn (points ι) :=
  (ρ_ C).inv ≫ C ◁ single e

/-- The summand at a point on one element. -/
theorem insertion_app (e : ι) (n : SimplexCategoryᵒᵖ) (c : C.obj n) :
    (insertion C e).app n c = c ⊗ₜ[A.obj n] ModuleCat.freeMk e := by
  refine (congrArg (fun v => c ⊗ₜ[A.obj n] v) ?_)
  exact one_smul (A.obj n) (ModuleCat.freeMk e : (freeOn (points ι)).obj n)

open Classical in
/-- The coordinate of a tensor with a generator. -/
theorem coordinate_app_tmul (e e' : ι) (n : SimplexCategoryᵒᵖ) (c : C.obj n) :
    (coordinate C e).app n (c ⊗ₜ[A.obj n] ModuleCat.freeMk e') = if e' = e then c else 0 := by
  refine (congrArg (fun r : A.obj n => r • c) (ModuleCat.freeDesc_apply _ e')).trans ?_
  change (if e' = e then (1 : A.obj n) else (0 : A.obj n)) • c = _
  split_ifs
  · exact one_smul _ c
  · exact zero_smul (A.obj n) c

/-- An element of `C ⊗ free ι` is the sum of its coordinates in large finite sets. -/
theorem exists_sum_coordinate (n : SimplexCategoryᵒᵖ) (x : (C ⊗ freeOn (points ι)).obj n) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      ∑ e ∈ t, (insertion C e).app n ((coordinate C e).app n x) = x := by
  classical
  let S : AddSubgroup ((C ⊗ freeOn (points ι)).obj n) :=
    { carrier := {x | ∃ s : Finset ι, ∀ t, s ⊆ t →
        ∑ e ∈ t, (insertion C e).app n ((coordinate C e).app n x) = x}
      zero_mem' := ⟨∅, fun t _ => Finset.sum_eq_zero fun e _ =>
        (congrArg _ (map_zero _)).trans (map_zero _)⟩
      add_mem' := fun {a b} ⟨s, hs⟩ ⟨s', hs'⟩ => ⟨s ∪ s', fun t ht => by
        simp only [map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_left ht),
          hs' t (Finset.union_subset_right ht)]⟩
      neg_mem' := fun {a} ⟨s, hs⟩ => ⟨s, fun t ht => by
        simp only [map_neg, Finset.sum_neg_distrib, hs t ht]⟩ }
  suffices QuotientAddGroup.mk' S = 0 from
    (QuotientAddGroup.eq_zero_iff x).1 (DFunLike.congr_fun this x)
  refine tensorFree_ext C fun c e => (QuotientAddGroup.eq_zero_iff _).2 ⟨{e}, fun t ht => ?_⟩
  refine (Finset.sum_eq_single e (fun e' _ he => ?_) fun he => absurd (ht (by simp)) he).trans ?_
  · exact (congrArg _ ((coordinate_app_tmul C e' e n c).trans (if_neg (Ne.symm he)))).trans
      (map_zero _)
  · exact (congrArg _ ((coordinate_app_tmul C e e n c).trans (if_pos rfl))).trans
      (insertion_app C e n c)

/-- The same on the sum of the levels. -/
theorem exists_sum_coordinate_tot
    (x : ⨁ p : ℕ, (C ⊗ freeOn (points ι)).obj (op ⦋p⦌)) :
    ∃ s : Finset ι, ∀ t, s ⊆ t → ∑ e ∈ t, totalHom _ (insertion C e)
      (totalHom _ (coordinate C e) x) = x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact ⟨∅, fun t _ => Finset.sum_eq_zero fun e _ => by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hy
    exact ⟨s ∪ s', fun t ht => by
      simp only [map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_left ht),
        hs' t (Finset.union_subset_right ht)]⟩
  | of p x =>
    obtain ⟨s, hs⟩ := exists_sum_coordinate C (op ⦋p⦌) x
    refine ⟨s, fun t ht => ?_⟩
    simp only [totalHom, DirectSum.map_of, ← map_sum]
    exact congrArg _ (hs t ht)

/-- Total exactness passes from `C` to `C ⊗ free ι`. -/
theorem exact_totalMap_tensor_points (d : C ⟶ C) (hd : d ≫ d = 0)
    (hC : Function.Exact (totalMap C d) (totalMap C d)) :
    Function.Exact (totalMap (C ⊗ freeOn (points ι)) (d ▷ freeOn (points ι)))
      (totalMap (C ⊗ freeOn (points ι)) (d ▷ freeOn (points ι))) := by
  refine exact_of_forall_cycle _ (totalMap_totalMap _ _ (whiskerRight_comp_self hd _))
    fun x hx => ?_
  obtain ⟨s, hs⟩ := exists_sum_coordinate_tot C x
  have hy : ∀ e, ∃ y, totalMap C d y = totalHom _ (coordinate C e) x := fun e => (hC _).1 <| by
    rw [← totalHom_totalMap _ (coordinate C e) (d ▷ freeOn (points ι)) d (by
      simp [coordinate, ← whisker_exchange_assoc]), hx, map_zero]
  choose y hy using hy
  refine ⟨∑ e ∈ s, totalHom _ (insertion C e) (y e), ?_⟩
  refine (map_sum _ _ _).trans ((Finset.sum_congr rfl fun e _ => ?_).trans (hs s subset_rfl))
  rw [← hy e]
  exact (totalHom_totalMap _ (insertion C e) d _ (by simp [insertion, whisker_exchange]) _).symm

/-- A map of simplices of one level commutes with the differential. -/
theorem levelMap_whiskerRight {S : SimplexCategoryᵒᵖ ⥤ Type u} (d : C ⟶ C)
    (n : SimplexCategoryᵒᵖ) (z : S.obj n → S.obj n) (x : (C ⊗ freeOn S).obj n) :
    levelMap C n z ((d ▷ freeOn S).app n x) = (d ▷ freeOn S).app n (levelMap C n z x) := by
  refine DFunLike.congr_fun (tensorFree_ext C
    (f := (levelMap C n z).comp ((d ▷ freeOn S).app n).hom.toAddMonoidHom)
    (g := ((d ▷ freeOn S).app n).hom.toAddMonoidHom.comp (levelMap C n z)) fun c s => ?_) x
  exact (levelMap_tmul C n z (d.app n c) s).trans
    (congrArg ((d ▷ freeOn S).app n) (levelMap_tmul C n z c s)).symm

/-- **Total exactness passes from `C` to its tensor product with the free module on a sum of
standard simplices.** -/
theorem exact_totalMap_tensor_free (d : C ⟶ C) (hd : d ≫ d = 0)
    (hC : Function.Exact (totalMap C d) (totalMap C d)) :
    Function.Exact (totalMap (C ⊗ freeOn (simplices m)) (d ▷ freeOn (simplices m)))
      (totalMap (C ⊗ freeOn (simplices m)) (d ▷ freeOn (simplices m))) := by
  refine exact_of_forall_cycle _ (totalMap_totalMap _ _ (whiskerRight_comp_self hd _))
    fun x hx => ?_
  obtain ⟨y, hy⟩ := exists_totalMap_eq_totalHom_sub (g := 𝟙 (C ⊗ freeOn (simplices m)))
    (d ▷ freeOn (simplices m)) (d ▷ freeOn (simplices m)) (contraction m C)
    (fun n i z => (congrArg _ (PresheafOfModules.naturality_apply (d ▷ freeOn (simplices m))
      (SimplexCategory.σ i).op z).symm).trans (levelMap_whiskerRight C d _ _ _)) x hx
  obtain ⟨w, hw⟩ := (exact_totalMap_tensor_points C d hd hC
    (totalHom _ (tensorFreeMap C (component m)) x)).1 (by
      rw [← totalHom_totalMap _ (tensorFreeMap C (component m)) _ _
        (whisker_exchange _ _).symm, hx, map_zero])
  refine ⟨totalHom _ (tensorFreeMap C (vertex m)) w - y, ?_⟩
  rw [map_sub, hy, ← totalHom_totalMap _ (tensorFreeMap C (vertex m)) _ _
    (whisker_exchange _ _).symm, hw]
  have h₁ : totalHom _ (tensorFreeMap C (vertex m)) (totalHom _ (tensorFreeMap C (component m)) x) =
      totalHom _ (tensorFreeMap C (component m ≫ vertex m)) x := DFinsupp.ext fun p => by
    simp only [totalHom_apply, tensorFreeMap, Functor.map_comp,
      MonoidalCategory.whiskerLeft_comp]
    rfl
  have h₂ : totalHom _ (𝟙 (C ⊗ freeOn (simplices m))) x = x := DFinsupp.ext fun p =>
    totalHom_apply _ _ x p
  rw [h₁, h₂, sub_sub_cancel]

end SimplicialDifferential
