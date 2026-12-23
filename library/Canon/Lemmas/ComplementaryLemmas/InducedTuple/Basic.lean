import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Cones
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Edges

/-!
# Maps to an induced tuple

Let `v` be a functor from the classifying space of a group `G` whose value is a relative product of
copies of an object `z`, indexed by `G`, and let `G` act by permuting the copies.  Then a map to `v`
is given by its component at one copy.

## Main definitions

* `ComplementaryLemmas.InducedTuple.IsProductOf`: the values of `v` are relative products.
* `ComplementaryLemmas.InducedTuple.IsInduced`: a map to `v` has a given component.

## Main results

* `ComplementaryLemmas.InducedTuple.exists_induced`: a map with a given component exists.
* `ComplementaryLemmas.InducedTuple.exists_homotopy`: two maps with the same component are homotopic.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.InducedTuple

variable {G : Type u} [Group G] {O S : SSet.{u}} {q : O ⟶ S} {z : O _⦋0⦌}
  {c : cover G ⟶ slice (q.app _ z)} {K : SSet.{u}}

theorem base_app {F : nerve (SingleObj G) ⊗ K ⟶ families q z c} (hF : F ≫ base q z c = fst _ _)
    {Δ : SimplexCategoryᵒᵖ} (x : (nerve (SingleObj G) ⊗ K).obj Δ) : (F.app Δ x).1.1 = x.1 := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ) x
  exact h

theorem liftAt_proj {Δ : SimplexCategoryᵒᵖ} (x : (cover G).obj Δ) :
    liftAt ((proj G).app Δ x) (x (Fin.last _)) = x :=
  funext fun j => by
    change (x (Fin.last _) * (x j)⁻¹)⁻¹ * x (Fin.last _) = x j
    group

/-- The cones of a family of simplices. -/
def toCones (F : nerve (SingleObj G) ⊗ K ⟶ families q z c) (hF : F ≫ base q z c = fst _ _) :
    cover G ⊗ K ⟶ slice z where
  app Δ := ↾fun x => (F.app Δ ((proj G).app Δ x.1, x.2)).1.2.2 (x.1 (Fin.last _))
  naturality Δ Δ' θ := ConcreteCategory.hom_ext _ _ fun x => by
    let y : (nerve (SingleObj G) ⊗ K).obj Δ := ((proj G).app Δ x.1, x.2)
    refine (congrArg (fun w : (families q z c).obj Δ' => w.1.2.2 _)
      (NatTrans.naturality_apply F θ y)).trans ?_
    refine congrArg (fun g => (slice z).map θ ((F.app Δ y).1.2.2 g)) ?_
    rw [base_app hF]
    exact inv_mul_cancel_right _ _

theorem toCones_body (F : nerve (SingleObj G) ⊗ K ⟶ families q z c)
    (hF : F ≫ base q z c = fst _ _) :
    toCones F hF ≫ body z = proj G ▷ K ≫ F ≫ total q z c := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact ((F.app Δ _).2 _).1

theorem toCones_sliceMap (F : nerve (SingleObj G) ⊗ K ⟶ families q z c)
    (hF : F ≫ base q z c = fst _ _) : toCones F hF ≫ sliceMap q z = fst _ _ ≫ c := by
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  let y : (nerve (SingleObj G) ⊗ K).obj Δ := ((proj G).app Δ x.1, x.2)
  exact ((F.app Δ y).2 _).2.trans (congrArg (c.app Δ)
    ((congrArg (fun b => liftAt b _) (base_app hF y)).trans (liftAt_proj x.1)))

variable {v : nerve (SingleObj G) ⟶ O} {κ : cover G ⟶ slice z}

theorem comp_body (hκ : κ ≫ body z = proj G ≫ v) :
    (κ ≫ sliceMap q z) ≫ body _ = proj G ≫ v ≫ q := by
  rw [Category.assoc, sliceMap_body, ← Category.assoc, hκ, Category.assoc]

/-- Cones for one lift of the base point give cones for all lifts. -/
theorem exists_cones_point [InnerFibration q] (hκ : κ ≫ body z = proj G ≫ v)
    {v₀ : nerve (SingleObj G) ⟶ O} (hv₀ : v₀ ≫ q = v ≫ q) {e : (slice z) _⦋0⦌}
    (he : (body z).app _ e = v₀.app _ ((proj G).app _ (one G)))
    (he' : (sliceMap q z).app _ e = (κ ≫ sliceMap q z).app _ (one G)) :
    ∃ κ₀ : cover G ⟶ slice z, κ₀ ≫ body z = proj G ≫ v₀ ∧
      κ₀ ≫ sliceMap q z = κ ≫ sliceMap q z ∧ κ₀.app _ (one G) = e := by
  obtain ⟨κ₀, h₁, h₂, -, h₄⟩ := exists_cones (K := Δ[0]) (comp_body (q := q) hκ) ⊥
    (f := fst _ _ ≫ v₀) (by rw [Category.assoc, hv₀])
    (κ₀ := {
      app := fun Δ => ↾fun x => x.2.2.elim
      naturality := fun Δ Δ' θ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim })
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim))
    (κ₁ := SSet.const e)
    (by rw [const_comp, he, whiskerRight_fst_assoc, lift_fst_assoc, const_comp]; rfl)
    (by rw [const_comp, he', const_comp])
    (NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim))
  refine ⟨lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ κ₀, ?_, ?_, ?_⟩
  · rw [Category.assoc, h₁]
    rfl
  · rw [Category.assoc, h₂]
    rfl
  · let s : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    refine Eq.trans ?_ (InfinityCat.const_app_zero e s)
    rw [← h₄]
    rfl

/-- The section of the families given by cones. -/
def toSection (κ₀ : cover G ⟶ slice z) {v₀ : nerve (SingleObj G) ⟶ O}
    (h : κ₀ ≫ body z = proj G ≫ v₀) (h' : κ₀ ≫ sliceMap q z = c) :
    nerve (SingleObj G) ⟶ families q z c :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
    toFamilies (K := Δ[0]) (fst _ _ ≫ v₀) (fst _ _ ≫ κ₀) (by
      rw [Category.assoc, h, whiskerRight_fst_assoc]) (by rw [Category.assoc, h'])

variable (q v κ) in
/-- The map `u` to `v` is given by `e` on one factor over the base point. -/
structure IsInduced (e : (slice z) _⦋0⦌) (u : nerve (SingleObj G) ⊗ Δ[1] ⟶ O) : Prop where
  comp_eq : u ≫ q = fst _ _ ≫ v ≫ q
  target : ι₁ ≫ u = v
  exists_triangle : ∃ φ : Δ[1] ⟶ slice z,
    φ ≫ body z = lift (SSet.const ((proj G).app _ (one G))) (𝟙 _) ≫ u ∧
    φ ≫ sliceMap q z = SSet.const ((κ ≫ sliceMap q z).app _ (one G)) ∧
    φ.app _ (stdSimplex.obj₀Equiv.symm 0) = e ∧
    φ.app _ (stdSimplex.obj₀Equiv.symm 1) = κ.app _ (one G)

variable (q v κ) in
/-- The cones `κ` make the values of `v` relative products. -/
def IsProductOf {n : ℕ} (ε : Fin n ≃ G) : Prop :=
  ∀ b, IsDiscreteRelativeLimit q (v.app _ b) fun j => (κ.app (op ⦋0⦌) fun _ => ε j).1

theorem isProduct_toSection (hκ : κ ≫ body z = proj G ≫ v) {n : ℕ} {ε : Fin n ≃ G}
    (hlim : IsProductOf q v κ ε) (b : (nerve (SingleObj G)) _⦋0⦌) :
    IsProduct ε ((toSection (q := q) κ hκ rfl).app _ b) := by
  have h : ∀ g, liftAt b g = fun _ => g := fun g => funext fun i => by
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact liftAt_last b g
  have h' := hlim b
  simp only [← h] at h'
  exact h'

theorem ι₀_toFamilies (f : nerve (SingleObj G) ⊗ Δ[1] ⟶ O) (κ' : cover G ⊗ Δ[1] ⟶ slice z)
    (h : κ' ≫ body z = proj G ▷ Δ[1] ≫ f) (h' : κ' ≫ sliceMap q z = fst _ _ ≫ c)
    {κ₀ : cover G ⟶ slice z} {v₀ : nerve (SingleObj G) ⟶ O} (h₀ : κ₀ ≫ body z = proj G ≫ v₀)
    (h₀' : κ₀ ≫ sliceMap q z = c) (hf : ι₀ ≫ f = v₀) (hκ₀ : ι₀ ≫ κ' = κ₀) :
    ι₀ ≫ toFamilies f κ' h h' = toSection κ₀ h₀ h₀' := by
  subst hf hκ₀
  rfl

theorem ι₁_toFamilies (f : nerve (SingleObj G) ⊗ Δ[1] ⟶ O) (κ' : cover G ⊗ Δ[1] ⟶ slice z)
    (h : κ' ≫ body z = proj G ▷ Δ[1] ≫ f) (h' : κ' ≫ sliceMap q z = fst _ _ ≫ c)
    {κ₁ : cover G ⟶ slice z} {v₁ : nerve (SingleObj G) ⟶ O} (h₁ : κ₁ ≫ body z = proj G ≫ v₁)
    (h₁' : κ₁ ≫ sliceMap q z = c) (hf : ι₁ ≫ f = v₁) (hκ₁ : ι₁ ≫ κ' = κ₁) :
    ι₁ ≫ toFamilies f κ' h h' = toSection κ₁ h₁ h₁' := by
  subst hf hκ₁
  rfl

/-- Let the cones `κ` make the values of `v` relative products. Then a map to `v` can be prescribed
on one factor over the base point. -/
theorem exists_induced [InnerFibration q] (hκ : κ ≫ body z = proj G ≫ v) {n : ℕ} {ε : Fin n ≃ G}
    (hlim : IsProductOf q v κ ε) {v₀ : nerve (SingleObj G) ⟶ O} (hv₀ : v₀ ≫ q = v ≫ q)
    {e : (slice z) _⦋0⦌} (he : (body z).app _ e = v₀.app _ ((proj G).app _ (one G)))
    (he' : (sliceMap q z).app _ e = (κ ≫ sliceMap q z).app _ (one G)) :
    ∃ u : nerve (SingleObj G) ⊗ Δ[1] ⟶ O, IsInduced q v κ e u ∧ ι₀ ≫ u = v₀ := by
  obtain ⟨κ₀, h₁, h₂, h₃⟩ := exists_cones_point hκ hv₀ he he'
  obtain ⟨F, hF, hF₀, hF₁⟩ := exists_edge (comp_body (q := q) hκ) ε (e₀ := toSection κ₀ h₁ h₂)
    (e₁ := toSection κ hκ rfl) rfl rfl (isProduct_toSection hκ hlim)
  refine ⟨F ≫ total _ _ _, ⟨?_, ?_, lift (SSet.const (one G)) (𝟙 _) ≫ toCones F hF, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [Category.assoc, total_comp (comp_body (q := q) hκ), ← Category.assoc, hF]
  · rw [← Category.assoc, hF₁]
    rfl
  · rw [Category.assoc, toCones_body, ← Category.assoc, lift_whiskerRight, const_comp]
  · rw [Category.assoc, toCones_sliceMap, lift_fst_assoc, const_comp]
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hF₀ (op ⦋0⦌)) ((proj G).app _ (one G))
    refine (congrArg (fun w : (families q z _) _⦋0⦌ => w.1.2.2 1) h).trans ?_
    exact (congrArg (κ₀.app (op ⦋0⦌)) (liftAt_proj (one G))).trans h₃
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ (op ⦋0⦌)) ((proj G).app _ (one G))
    refine (congrArg (fun w : (families q z _) _⦋0⦌ => w.1.2.2 1) h).trans ?_
    exact congrArg (κ.app (op ⦋0⦌)) (liftAt_proj (one G))
  · rw [← Category.assoc, hF₀]
    rfl

/-- Cones over the ends and for one lift of the base point give cones for all lifts. -/
theorem exists_cones_edge [InnerFibration q] (hκ : κ ≫ body z = proj G ≫ v)
    {u : nerve (SingleObj G) ⊗ Δ[1] ⟶ O} (hu : u ≫ q = fst _ _ ≫ v ≫ q) (hu₁ : ι₁ ≫ u = v)
    {φ : Δ[1] ⟶ slice z}
    (hφ : φ ≫ body z = lift (SSet.const ((proj G).app _ (one G))) (𝟙 _) ≫ u)
    (hφ' : φ ≫ sliceMap q z = SSet.const ((κ ≫ sliceMap q z).app _ (one G)))
    (hφ₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = κ.app _ (one G)) {κ₀ : cover G ⟶ slice z}
    (h₀ : κ₀ ≫ body z = proj G ≫ ι₀ ≫ u) (h₀' : κ₀ ≫ sliceMap q z = κ ≫ sliceMap q z)
    (hφ₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = κ₀.app _ (one G)) :
    ∃ κ' : cover G ⊗ Δ[1] ⟶ slice z, κ' ≫ body z = proj G ▷ Δ[1] ≫ u ∧
      κ' ≫ sliceMap q z = fst _ _ ≫ κ ≫ sliceMap q z ∧ ι₀ ≫ κ' = κ₀ ∧ ι₁ ≫ κ' = κ := by
  obtain ⟨a, ha₀, ha₁⟩ := exists_ends κ₀ κ
  have hc : cover G ◁ boundary.ι 1 ≫ a ≫ sliceMap q z = fst _ _ ≫ κ ≫ sliceMap q z := by
    rw [← Category.assoc, ha₀, Category.assoc, h₀']
  obtain ⟨κ', h₁, h₂, h₃, h₄⟩ := exists_cones (comp_body (q := q) hκ) ∂Δ[1] hu (κ₀ := a)
    (hom_ext_boundary fun j => by
      fin_cases j
      · refine Eq.trans ?_ (boundary_zero_comp (proj G ▷ Δ[1] ≫ u)).symm
        rw [ι₁_comp_assoc, hu₁, ← hκ]
        exact congrArg (· ≫ body z) ha₁
      · refine Eq.trans ?_ (boundary_one_comp (proj G ▷ Δ[1] ≫ u)).symm
        rw [ι₀_comp_assoc, ← h₀]
        exact congrArg (· ≫ body z) ha₀)
    (hom_ext_boundary fun j => by
      rw [whiskerLeft_fst_assoc]
      fin_cases j
      · exact congrArg (· ≫ sliceMap q z) ha₁
      · exact hc) (κ₁ := φ) (by rw [hφ, ← Category.assoc, lift_whiskerRight, const_comp])
    (by rw [hφ', const_comp]) (boundary.hom_ext fun j => by
      have h : boundary.ι j ≫ lift (SSet.const (one G)) (𝟙 _) ≫ a =
          lift (SSet.const (one G)) (𝟙 _) ≫ cover G ◁ boundary.ι j ≫ a := by
        rw [← Category.assoc, ← Category.assoc, comp_lift, comp_const, lift_whiskerLeft,
          Category.comp_id, Category.id_comp]
      rw [h, boundary.ι_ι_assoc]
      fin_cases j
      · refine (congrArg (lift _ _ ≫ ·) ha₁).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ φ) stdSimplex.δ_zero_eq_const).symm
        rw [lift_fst_assoc, const_comp, const_comp, hφ₁]
      · refine (congrArg (lift _ _ ≫ ·) ha₀).trans ?_
        refine Eq.trans ?_ (congrArg (· ≫ φ) stdSimplex.δ_one_eq_const).symm
        rw [lift_fst_assoc, const_comp, const_comp, hφ₀])
  refine ⟨κ', h₁, h₂, eq_of_fst_comp ?_, eq_of_fst_comp ?_⟩
  · rw [← boundary_one_comp, h₃, ha₀]
  · rw [← boundary_zero_comp, h₃, ha₁]

/-- Two maps to `v` given by the same map on one factor over the base point are homotopic. -/
theorem exists_homotopy [InnerFibration q] (hκ : κ ≫ body z = proj G ≫ v) {n : ℕ} {ε : Fin n ≃ G}
    (hlim : IsProductOf q v κ ε) {e : (slice z) _⦋0⦌}
    {u u' : nerve (SingleObj G) ⊗ Δ[1] ⟶ O} (hu : IsInduced q v κ e u) (hu' : IsInduced q v κ e u')
    (h : ι₀ ≫ u = ι₀ ≫ u') :
    ∃ H : nerve (SingleObj G) ⊗ Δ[2] ⟶ O, H ≫ q = fst _ _ ≫ v ≫ q ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ H = u ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ H = fst _ _ ≫ v ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 1 ≫ H = u' := by
  obtain ⟨hq, h₁, φ, hφ, hφ', hφ₀, hφ₁⟩ := hu
  obtain ⟨hq', h₁', φ', hφb, hφb', hφb₀, hφb₁⟩ := hu'
  obtain ⟨κ₀, hκ₀, hκ₀', hκ₀e⟩ := exists_cones_point hκ (v₀ := ι₀ ≫ u) (e := e)
    (by rw [Category.assoc, hq, ι₀_fst_assoc]) (by
      rw [← hφ₀]
      let s : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) s).trans ?_
      have h := InfinityCat.const_app_zero ((proj G).app _ (one G)) s
      exact congrArg (fun b => u.app (op ⦋0⦌) (b, s)) h) (by
      rw [← hφ₀]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hφ' _) _).trans
        (InfinityCat.const_app_zero _ _))
  obtain ⟨κ₁, a₁, a₂, a₃, a₄⟩ := exists_cones_edge hκ hq h₁ hφ hφ' hφ₁ hκ₀ hκ₀' (by rw [hφ₀, hκ₀e])
  obtain ⟨κ₂, b₁, b₂, b₃, b₄⟩ := exists_cones_edge hκ hq' h₁' hφb hφb' hφb₁ (h ▸ hκ₀) hκ₀'
    (by rw [hφb₀, hκ₀e])
  obtain ⟨H, hH, hH₂, hH₀, hH₁⟩ := exists_triangle (comp_body (q := q) hκ) ε
    (F := toFamilies u κ₁ a₁ a₂) (F' := toFamilies u' κ₂ b₁ b₂) rfl rfl
    ((ι₀_toFamilies u κ₁ a₁ a₂ hκ₀ hκ₀' rfl a₃).trans
      (ι₀_toFamilies u' κ₂ b₁ b₂ hκ₀ hκ₀' h.symm b₃).symm)
    ((ι₁_toFamilies u κ₁ a₁ a₂ hκ rfl h₁ a₄).trans
      (ι₁_toFamilies u' κ₂ b₁ b₂ hκ rfl h₁' b₄).symm) fun b => by
      rw [ι₁_toFamilies u κ₁ a₁ a₂ hκ rfl h₁ a₄]
      exact isProduct_toSection hκ hlim b
  refine ⟨H ≫ total _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, total_comp (comp_body (q := q) hκ), ← Category.assoc, hH]
  · rw [← Category.assoc, hH₂]
    rfl
  · rw [← Category.assoc, hH₀, ι₁_toFamilies u κ₁ a₁ a₂ hκ rfl h₁ a₄]
    rfl
  · rw [← Category.assoc, hH₁]
    rfl

end ComplementaryLemmas.InducedTuple
