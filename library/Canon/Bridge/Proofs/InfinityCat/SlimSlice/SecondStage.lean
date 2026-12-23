import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Basic

/-!
# The second filling of the cylinders over the joins

Once the cylinders over the joins are filled with the cylinder at the top and the cone point at
the lower levels, they fill again with boundary values at the top, with the first filling lowered
at the lower levels, and with boundary values on the chains whose lower part misses a value.
The existence of joins alone forgets the last clause, which homotopies relative to the boundary
need.

## Main results

* `InfinityCat.exists_secondStage`: the filling with all three clauses.
* `InfinityCat.joinsOf`: the joins read off a filling.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

open Canon.RelativeJoin

variable {K Y : SSet.{u}} {n : ℕ}

/-- On low chains which are also in another given part the lowered first filling is the boundary
value. -/
theorem firstStage_lowerChain (d : Datum K Y n ⊥) {g₁ : K ⟶ mapsFrom (cylinders n) Y}
    (h₁ : d.IsFirstStage g₁) {a : SimplexCategory} (κ : K.obj (op a)) {k : SimplexCategoryᵒᵖ}
    (x : Chain a.len n k) (hlow : x ∈ (lowChains a.len n).obj k) (hy : MissesRight (foldBothHom x))
    (h : x ∈ (topChains a.len n).obj k ∨ x ∈ (missLowChains a.len n).obj k) :
    (g₁.app (op a) κ).app k ⟨lowerChain x⟩ = d.boundary.val κ (foldBothHom x) hy := by
  obtain h | h := h
  · have ht : lowerChain x ∈ (topChains a.len n).obj k := fun t ↦ by
      show ¬ Pos.IsBottom (Pos.lowerLevel (vert x t))
      have := h t
      revert this
      cases vert x t <;> exact id
    have e : levelHom (lowerChain x) = SimplexCategory.const _ _ 0 :=
      Canon.RelativeJoin.hom_ext fun t ↦ by
        show (Pos.lowerLevel (vert x t)).level = 0
        have := h t
        revert this
        cases vert x t
        exacts [fun _ ↦ rfl, fun h ↦ absurd trivial h]
    refine (h₁.top κ _ ht).trans ?_
    rw [e, d.cyl_zero, d.boundary.val_map]
    refine d.boundary.val_congr κ (Canon.RelativeJoin.hom_ext fun t ↦ ?_) _ _
    show joinFun _ (left t) = Pos.foldBoth (vert x t)
    rw [joinFun_left]
    show left (Pos.lowerLevel (vert x t)).coord = _
    have := h t
    revert this
    cases vert x t
    exacts [fun _ ↦ rfl, fun h ↦ absurd trivial h]
  · have hm : lowerChain x ∈ (missChains a.len n).obj k := h.imp fun i hne t ↦ by
      show (Pos.lowerLevel (vert x t)).value ≠ i
      have := hne t (hlow t)
      revert this
      cases vert x t <;> exact id
    exact (h₁.miss κ _ hm).trans (d.boundary.val_congr κ
      (show foldFirstHom (lowerChain x) = foldBothHom x from
        Canon.RelativeJoin.hom_ext fun t ↦ Pos.foldFirst_lowerLevel (vert x t)) _ _)

/-- The second filling, with its values on the three given parts. -/
theorem exists_secondStage [Quasicategory Y] (d : Datum K Y n ⊥)
    {g₁ : K ⟶ mapsFrom (cylinders n) Y} (h₁ : d.IsFirstStage g₁) :
    ∃ g₂ : K ⟶ mapsFrom (cylinders n) Y,
      (∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
        (hx : x ∈ (topChains a.len n).obj k), (g₂.app (op a) κ).app k ⟨x⟩ =
          d.boundary.val κ (foldBothHom x) (missesRight_foldBoth_top hx)) ∧
      (∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
        (_ : x ∈ (lowChains a.len n).obj k),
          (g₂.app (op a) κ).app k ⟨x⟩ = (g₁.app (op a) κ).app k ⟨lowerChain x⟩) ∧
      ∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
        (hx : x ∈ (missLowChains a.len n).obj k), (g₂.app (op a) κ).app k ⟨x⟩ =
          d.boundary.val κ (foldBothHom x) (missesRight_foldBoth hx) := by
  let w : ∀ {a : SimplexCategory} (_ : K.obj (op a)) (i : Fin 3) (k : SimplexCategoryᵒᵖ)
      (x : Chain a.len n k), x ∈ (secondParts a.len n i).obj k → Y.obj k := fun {a} κ i k x hx ↦
    match i, hx with
    | 0, hx => d.boundary.val κ (foldBothHom x) (missesRight_foldBoth_top hx)
    | 1, _ => (g₁.app (op a) κ).app k ⟨lowerChain x⟩
    | 2, hx => d.boundary.val κ (foldBothHom x) (missesRight_foldBoth hx)
  obtain ⟨g₂, hg, -⟩ := d.exists_stage secondParts_le (rlp_restrictMaps_secondParts Y) w
    (fun {a} κ i {k k'} g x hx ↦ by
      match i with
      | 0 => exact d.boundary.val_comp κ (foldBothHom x) (missesRight_foldBoth_top hx) g.unop
      | 1 => exact NatTrans.naturality_apply (g₁.app (op a) κ) g ⟨lowerChain x⟩
      | 2 => exact d.boundary.val_comp κ (foldBothHom x) (missesRight_foldBoth hx) g.unop)
    (fun {a} κ i j k x hi hj ↦ by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 0, 2 | 2, 0 => rfl
      | 0, 1 => exact (firstStage_lowerChain d h₁ κ x hj _ (Or.inl hi)).symm
      | 1, 0 => exact firstStage_lowerChain d h₁ κ x hi _ (Or.inl hj)
      | 1, 2 => exact firstStage_lowerChain d h₁ κ x hi _ (Or.inr hj)
      | 2, 1 => exact (firstStage_lowerChain d h₁ κ x hj _ (Or.inr hi)).symm)
    (fun {a b} f κ i k x hx ↦ by
      match i with
      | 0 | 2 =>
        show d.boundary.val _ _ _ = d.boundary.val _ _ _
        rw [d.boundary.val_map]
        exact d.boundary.val_congr κ (foldBothHom_move f x).symm _ _
      | 1 =>
        show (g₁.app (op a) (K.map f.op κ)).app k ⟨lowerChain x⟩ =
          (g₁.app (op b) κ).app k ⟨lowerChain (moveChain f x)⟩
        rw [NatTrans.naturality_apply g₁ f.op κ, ← moveChain_lowerChain]
        rfl)
    Pos.foldBoth Pos.foldBoth_mono foldBoth_mapPos
    (fun κ _ _ _ _ ↦ (Set.notMem_empty _ κ.2).elim)
  exact ⟨g₂, fun κ _ x hx ↦ hg κ 0 _ x hx, fun κ _ x hx ↦ hg κ 1 _ x hx,
    fun κ _ x hx ↦ hg κ 2 _ x hx⟩

/-- The joins read off a filling of the cylinders over them. -/
def joinsOf (g : K ⟶ mapsFrom (cylinders n) Y) : K ⟶ joinShift n Y where
  app a := ↾fun κ ↦ (g.app a κ).app (op (joinObj n a.unop)) ⟨joinChain a.unop⟩
  naturality a b f := ConcreteCategory.hom_ext _ _ fun κ ↦ by
    show (g.app b (K.map f κ)).app _ ⟨joinChain b.unop⟩ =
      Y.map (joinMap n f.unop).op ((g.app a κ).app _ ⟨joinChain a.unop⟩)
    rw [NatTrans.naturality_apply g f κ]
    refine Eq.trans ?_ (NatTrans.naturality_apply (g.app a κ) (joinMap n f.unop).op _)
    exact congrArg (fun x ↦ (g.app a κ).app _ ⟨x⟩) (moveChain_joinChain f.unop)

/-- The joins of a second filling have the given boundary. -/
theorem map_joinsOf (d : Datum K Y n ⊥) {g₂ : K ⟶ mapsFrom (cylinders n) Y}
    (hmiss : ∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
      (hx : x ∈ (missLowChains a.len n).obj k), (g₂.app (op a) κ).app k ⟨x⟩ =
        d.boundary.val κ (foldBothHom x) (missesRight_foldBoth hx))
    {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a) (hy : MissesRight y) :
    Y.map y.op ((joinsOf g₂).app (op a) κ) = d.boundary.val κ y hy := by
  have hm : (nerve _).map y.op (joinChain a) ∈ (missLowChains a.len n).obj (op b) :=
    hy.imp fun i hne t hz ↦ by
      show (Pos.ofJoin (y.toOrderHom t)).value ≠ i
      obtain ⟨j, hj⟩ | ⟨j, hj⟩ := exists_left_or_right (m := a.len) (n := n) (y.toOrderHom t)
      · refine absurd ?_ hz
        show Pos.IsLevelZero (Pos.ofJoin (y.toOrderHom t))
        rw [hj, Pos.ofJoin_left]
        rfl
      · rw [hj, Pos.ofJoin_right]
        exact fun e ↦ hne t (hj.trans (congrArg right e))
  refine (NatTrans.naturality_apply (g₂.app (op a) κ) y.op _).symm.trans
    ((hmiss κ _ hm).trans ?_)
  exact d.boundary.val_congr κ
    (show chainHom Pos.foldBoth Pos.foldBoth_mono ((nerve _).map y.op (joinChain a)) = y from
      Canon.RelativeJoin.hom_ext fun t ↦ Pos.foldBoth_ofJoin (y.toOrderHom t)) _ hy

/-- The joins of a second filling end at the cone point. -/
theorem map_rightIncl_joinsOf (d : Datum K Y n ⊥) {g₁ g₂ : K ⟶ mapsFrom (cylinders n) Y}
    (h₁ : d.IsFirstStage g₁)
    (hlow : ∀ {a : SimplexCategory} (κ : K.obj (op a)) {k} (x : Chain a.len n k)
      (_ : x ∈ (lowChains a.len n).obj k),
        (g₂.app (op a) κ).app k ⟨x⟩ = (g₁.app (op a) κ).app k ⟨lowerChain x⟩)
    {a : SimplexCategory} (κ : K.obj (op a)) :
    Y.map (rightIncl n a).op ((joinsOf g₂).app (op a) κ) = d.point (𝟙 ⦋n⦌) := by
  have hl : (nerve _).map (rightIncl n a).op (joinChain a) ∈
      (lowChains a.len n).obj (op ⦋n⦌) := fun t hz ↦ by
    change Pos.IsLevelZero (Pos.ofJoin (right t)) at hz
    rwa [Pos.ofJoin_right] at hz
  have hl' : lowerChain ((nerve _).map (rightIncl n a).op (joinChain a)) ∈
      (lowChains a.len n).obj (op ⦋n⦌) := fun t hz ↦ by
    change Pos.IsLevelZero (Pos.lowerLevel (Pos.ofJoin (right t))) at hz
    rwa [Pos.ofJoin_right] at hz
  refine (NatTrans.naturality_apply (g₂.app (op a) κ) (rightIncl n a).op _).symm.trans
    ((hlow κ _ hl).trans ((h₁.low κ _ hl').trans (congrArg d.point
      (Canon.RelativeJoin.hom_ext fun t ↦ ?_))))
  show (Pos.lowerLevel (Pos.ofJoin (right t))).value = t
  rw [Pos.ofJoin_right]
  rfl

end InfinityCat
