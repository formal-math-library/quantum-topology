import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Cells
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.ModulePairs
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.OperationTransfer
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.PointsOver

/-!
# The tensor product of diagrams

A functor `S` of two variables that is the tensor product of a monoidal infinity-category, or the
action on an infinity-category tensored over it, comes with an object that stands for the pair of
the variables.  So it gives operations on the diagrams of every shape, which are compatible with
restriction and with homotopies.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.Setting`: the two cases.
* `ComplementaryLemmas.CoherentModules.TensorData`: the functor with the object that stands for the pair.
* `ComplementaryLemmas.CoherentModules.TensorData.op`: the tensor product of two diagrams.
* `ComplementaryLemmas.CoherentModules.TensorData.isImage_op`: it is compatible with restriction.
* `ComplementaryLemmas.CoherentModules.TensorData.isMap_op`: the tensor product of homotopies.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M : SSet.{u}}

/-- The setting of a tensor product with a first variable in `A` and a second one over `[j]`. -/
structure Setting (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (π : M ⟶ NDelta.{u} 1) (j : ℕ) where
  /-- The map to `A` lies over the base. -/
  over : r ≫ p = π
  /-- The functors to the homotopy category of the families of diagrams in `A`. -/
  functor : ∀ K : SSet.{u}, ((truncation 2).obj (power K π)).HomotopyCategory ⥤
    ((truncation 2).obj (power K p)).HomotopyCategory
  functor_eq : ∀ K, functor K = toBaseHo (powerMap K r over)
  hasPairs : ∀ K, HasPairs (baseFunctor (powerProj K p)) (functor K) j
  isCoCartesianFibration : IsCoCartesianFibration π
  isCoCartesianFibration_base : IsCoCartesianFibration p

/-- A monoidal infinity-category. -/
noncomputable def selfSetting {p : A ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p) :
    Setting p (𝟙 A) p 1 where
  over := Category.id_comp p
  functor _ := 𝟭 _
  functor_eq _ := HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  hasPairs K := hasPairs_self (isDeltaMonoidal_powerProj K hp)
  isCoCartesianFibration := hp.isCoCartesianFibration
  isCoCartesianFibration_base := hp.isCoCartesianFibration

/-- An infinity-category tensored over a monoidal one. -/
noncomputable def moduleSetting {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} (h : IsLeftTensored p r) :
    Setting p r (r ≫ p) 0 where
  over := rfl
  functor K := toBaseHo (powerMap K r rfl)
  functor_eq _ := rfl
  hasPairs K := hasPairs_of_isTensored (isLeftTensored_powerMap K h).isTensored_homotopy
  isCoCartesianFibration := h.isCoCartesianFibration
  isCoCartesianFibration_base := h.isDeltaMonoidal.isCoCartesianFibration

variable {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {π : M ⟶ NDelta.{u} 1} {j : ℕ}

/-- A functor of two variables that is the tensor product of a setting, with the object that stands
for the pair of the variables. -/
structure TensorData (h : r ≫ p = π)
    (S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶
      (fibre π (pt j) : SSet.{u})) where
  /-- The pair. -/
  top : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶
    (fibre π (pt (j + 1)) : SSet.{u})
  /-- The first variable. -/
  left : ob (top ≫ fibreMap r h _) ⟶
    ob (fst (fibre p (pt 1) : SSet.{u}) (fibre π (pt j) : SSet.{u}))
  /-- The second variable. -/
  right : ob top ⟶ ob (snd (fibre p (pt 1) : SSet.{u}) (fibre π (pt j) : SSet.{u}))
  /-- The value. -/
  value : ob top ⟶ ob S
  isCoOver_left : IsCoOver (baseFunctor (powerProj _ p)) (inl 1 j) left
  isCoOver_right : IsCoOver (baseFunctor (powerProj _ π)) (inr 1 j) right
  isCoOver_value : IsCoOver (baseFunctor (powerProj _ π))
    (Fin.cons 0 fun i => i.succ.succ : Fin (j + 1) → Fin (j + 1 + 1)) value

/-- The families of diagrams of a setting form an infinity-category. -/
theorem Setting.quasicategory (𝒮 : Setting p r π j) (K : SSet.{u}) : Quasicategory (power K π) :=
  (isCoCartesianFibration_powerProj K π 𝒮.isCoCartesianFibration).quasicategory_nDelta

/-- The families of diagrams in the base of a setting form an infinity-category. -/
theorem Setting.quasicategory_base (𝒮 : Setting p r π j) (K : SSet.{u}) :
    Quasicategory (power K p) :=
  (isCoCartesianFibration_powerProj K p 𝒮.isCoCartesianFibration_base).quasicategory_nDelta

namespace TensorData

variable (𝒮 : Setting p r π j)
    {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶ (fibre π (pt j) : SSet.{u})}
    (D : TensorData 𝒮.over S) {K L : SSet.{u}}

/-- The value of the functor of a setting at an object given by a diagram. -/
theorem functor_obj {n : ℕ} (u : K ⟶ (fibre π (pt n) : SSet.{u})) :
    (𝒮.functor K).obj (ob u) = ob (u ≫ fibreMap r 𝒮.over _) := by
  rw [𝒮.functor_eq]
  rfl

/-- The functor of a setting lies over the base. -/
theorem functor_comp (K : SSet.{u}) :
    𝒮.functor K ⋙ baseFunctor (powerProj K p) = baseFunctor (powerProj K π) := by
  rw [𝒮.functor_eq, toBaseHo_comp_baseFunctor, powerMap_proj]

/-- The functor of a setting on arrows between diagrams. -/
theorem functor_map {n m : ℕ} {u : K ⟶ (fibre π (pt n) : SSet.{u})}
    {v : K ⟶ (fibre π (pt m) : SSet.{u})} (φ : ob u ⟶ ob v) :
    (𝒮.functor K).map φ ≫ eqToHom (functor_obj 𝒮 v) =
      eqToHom (functor_obj 𝒮 u) ≫ post r 𝒮.over rfl rfl φ := by
  have key : ∀ (F : ((truncation 2).obj (power K π)).HomotopyCategory ⥤
      ((truncation 2).obj (power K p)).HomotopyCategory)
      (_ : F = toBaseHo (powerMap K r 𝒮.over))
      (h₁ : F.obj (ob u) = ob (u ≫ fibreMap r 𝒮.over _))
      (h₂ : F.obj (ob v) = ob (v ≫ fibreMap r 𝒮.over _)),
      F.map φ ≫ eqToHom h₂ = eqToHom h₁ ≫ post r 𝒮.over rfl rfl φ := by
    rintro _ rfl h₁ h₂
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key _ (𝒮.functor_eq K) _ _

/-- The tensor product of two diagrams. -/
noncomputable def op (a : K ⟶ (fibre p (pt 1) : SSet.{u})) (m : K ⟶ (fibre π (pt j) : SSet.{u}))
    {y : K ⟶ (fibre π (pt j) : SSet.{u})} (hy : lift a m ≫ S = y) :
    Operation (𝒮.functor K) (ob a) (ob m) (ob y) where
  top := ob (lift a m ≫ D.top)
  left := eqToHom (functor_obj 𝒮 (lift a m ≫ D.top)) ≫
    res (lift a m) (Category.assoc _ _ _).symm (lift_fst a m) D.left
  right := res (lift a m) rfl (lift_snd a m) D.right
  value := res (lift a m) rfl hy D.value

section

variable {a : K ⟶ (fibre p (pt 1) : SSet.{u})} {m : K ⟶ (fibre π (pt j) : SSet.{u})}
  {y : K ⟶ (fibre π (pt j) : SSet.{u})} (hy : lift a m ≫ S = y)

/-- It is a tensor product. -/
theorem isTensor_op : (D.op 𝒮 a m hy).IsTensor (baseFunctor (powerProj K p)) j where
  left := by
    have key : ∀ {x x' z : ((truncation 2).obj (power K p)).HomotopyCategory} (h : x = x')
        (φ : x' ⟶ z), IsCoOver (baseFunctor (powerProj K p)) (inl 1 j) φ →
          IsCoOver (baseFunctor (powerProj K p)) (inl 1 j) (eqToHom h ≫ φ) := by
      rintro _ _ _ rfl φ h
      rwa [eqToHom_refl, Category.id_comp]
    exact key _ _ (isCoOver_res 𝒮.isCoCartesianFibration_base _ _ _ D.isCoOver_left)
  right := by
    rw [functor_comp]
    exact isCoOver_res 𝒮.isCoCartesianFibration (lift a m) rfl (lift_snd a m) D.isCoOver_right
  value := by
    rw [functor_comp]
    exact isCoOver_res 𝒮.isCoCartesianFibration (lift a m) rfl hy D.isCoOver_value

/-- The values of the tensor product of two diagrams. -/
theorem value_op {n : ℕ} {v : K ⟶ (fibre π (pt n) : SSet.{u})} (k : ob v ⟶ ob (lift a m ≫ D.top))
    {f : (𝒮.functor K).obj (ob v) ⟶ ob a} {g : ob v ⟶ ob m} {h : ob v ⟶ ob y}
    (hf : f = eqToHom (functor_obj 𝒮 v) ≫ post r 𝒮.over rfl rfl k ≫
      res (lift a m) (Category.assoc _ _ _).symm (lift_fst a m) D.left)
    (hg : k ≫ res (lift a m) rfl (lift_snd a m) D.right = g)
    (hh : k ≫ res (lift a m) rfl hy D.value = h) : (D.op 𝒮 a m hy).Value f g h := by
  exact ⟨k, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ res (lift a m)
    (Category.assoc _ _ _).symm (lift_fst a m) D.left) (functor_map 𝒮 k)).trans
      ((Category.assoc _ _ _).trans hf.symm)), hg, hh⟩

end

/-- Restriction commutes with the functors of a setting. -/
theorem functor_restrict (i : L ⟶ K) : toBaseHo (powerPre π i) ⋙ 𝒮.functor L =
    𝒮.functor K ⋙ toBaseHo (powerPre p i) := by
  rw [𝒮.functor_eq, 𝒮.functor_eq, ← toBaseHo_comp, ← toBaseHo_comp]
  rfl

/-- Restriction along a map of the shapes. -/
noncomputable def restrict (i : L ⟶ K) : Transfer (baseFunctor (powerProj K p))
    (baseFunctor (powerProj L p)) (𝒮.functor K) (𝒮.functor L) where
  base := toBaseHo (powerPre p i)
  top := toBaseHo (powerPre π i)
  comm := eqToHom (functor_restrict 𝒮 i)
  isCoOver_comm {n V} h := by
    rw [eqToHom_app]
    refine isCoOver_eqToHom _ ?_
    rw [← Functor.comp_obj, Functor.assoc, toBaseHo_comp_baseFunctor, powerPre_proj]
    exact h
  isCoOver_base h := by
    have := 𝒮.quasicategory_base L
    exact isCoOver_toBaseHo (isCoCartesianFibration_powerProj K p 𝒮.isCoCartesianFibration_base)
      (powerPre p i) (powerPre_proj i)
      (isCoCartesianEdge_powerPre 𝒮.isCoCartesianFibration_base i) h
  isCoOver_top h := by
    have := 𝒮.quasicategory L
    rw [functor_comp] at h ⊢
    exact isCoOver_toBaseHo (isCoCartesianFibration_powerProj K π 𝒮.isCoCartesianFibration)
      (powerPre π i) (powerPre_proj i)
      (isCoCartesianEdge_powerPre 𝒮.isCoCartesianFibration i) h
  isOver_base h := isOver_toBaseHo (powerPre p i) (powerPre_proj i) h
  isOver_top h := by
    rw [functor_comp] at h ⊢
    exact isOver_toBaseHo (powerPre π i) (powerPre_proj i) h

/-- The restriction of an arrow to the base. -/
theorem push_restrict (i : L ⟶ K) {V : ((truncation 2).obj (power K π)).HomotopyCategory}
    {x : ((truncation 2).obj (power K p)).HomotopyCategory} (f : (𝒮.functor K).obj V ⟶ x) :
    (restrict 𝒮 i).push f = eqToHom (Functor.congr_obj (functor_restrict 𝒮 i) V) ≫
      (toBaseHo (powerPre p i)).map f :=
  congrArg (· ≫ (toBaseHo (powerPre p i)).map f) (eqToHom_app (functor_restrict 𝒮 i) V)

/-- The restriction of the tensor product of two diagrams is that of the restrictions. -/
theorem isImage_op (i : L ⟶ K) {a : K ⟶ (fibre p (pt 1) : SSet.{u})}
    {m : K ⟶ (fibre π (pt j) : SSet.{u})} {y : K ⟶ (fibre π (pt j) : SSet.{u})}
    (hy : lift a m ≫ S = y) : (restrict 𝒮 i).IsImage (D.op 𝒮 a m hy)
      (D.op 𝒮 (i ≫ a) (i ≫ m) (y := i ≫ y) (by rw [← hy]; rfl)) := by
  have := 𝒮.quasicategory_base K
  have := 𝒮.quasicategory K
  have := 𝒮.quasicategory_base ((fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}))
  have := 𝒮.quasicategory ((fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}))
  have e : i ≫ lift a m = lift (i ≫ a) (i ≫ m) := rfl
  have e' : i ≫ lift a m ≫ D.top = lift (i ≫ a) (i ≫ m) ≫ D.top := by rw [← e, Category.assoc]
  have key : ∀ {X : SSet.{u}} {q : X ⟶ NDelta.{u} 1} [Quasicategory (power K q)]
      [Quasicategory (power ((fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u})) q)]
      {n l : ℕ} {t : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶
        (fibre q (pt l) : SSet.{u})} {t' : K ⟶ (fibre q (pt l) : SSet.{u})}
      {t₁ t₂ : L ⟶ (fibre q (pt l) : SSet.{u})}
      {z : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre π (pt j) : SSet.{u}) ⟶
      (fibre q (pt n) : SSet.{u})} {z' : K ⟶ (fibre q (pt n) : SSet.{u})}
      {z'' : L ⟶ (fibre q (pt n) : SSet.{u})} (φ : ob t ⟶ ob z) (h₀ : lift a m ≫ t = t')
      (h₁ : lift a m ≫ z = z') (h₂ : i ≫ z' = z'') (h₃ : lift (i ≫ a) (i ≫ m) ≫ z = z'')
      (h₄ : i ≫ t' = t₁) (h₅ : i ≫ t' = t₂) (h₆ : lift (i ≫ a) (i ≫ m) ≫ t = t₂),
      res i h₄ h₅ (𝟙 (ob t')) ≫ res (lift (i ≫ a) (i ≫ m)) h₆ h₃ φ =
        res i h₄ h₂ (res (lift a m) h₀ h₁ φ) := fun φ h₀ h₁ h₂ h₃ h₄ h₅ h₆ => by
    rw [← res_res i (lift a m) h₀ h₁ h₅ h₂ e, res_comp, Category.id_comp]
  refine value_op 𝒮 D _ (res i rfl e' (𝟙 (ob (lift a m ≫ D.top)))) ?_
    (key D.right rfl (lift_snd a m) rfl (lift_snd _ _) rfl e' rfl)
    (key D.value rfl hy rfl _ rfl e' rfl)
  have e₁ : post r 𝒮.over rfl rfl (𝟙 (ob (lift a m ≫ D.top))) =
      𝟙 (ob ((lift a m ≫ D.top) ≫ fibreMap r 𝒮.over _)) := (toBaseHo (powerMap K r 𝒮.over)).map_id _
  rw [post_res, e₁]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (key D.left
    (t' := (lift a m ≫ D.top) ≫ fibreMap r 𝒮.over _) (Category.assoc _ _ _).symm (lift_fst a m) rfl
      (lift_fst _ _) rfl (by rw [← e']; rfl) (by rw [← e]; rfl)).symm)
  have e₂ : ∀ {x : ((truncation 2).obj (power L p)).HomotopyCategory}
      {x₀ x₁ z : ((truncation 2).obj (power K p)).HomotopyCategory}
      (h : x = (toBaseHo (powerPre p i)).obj x₀) (h' : x₀ = x₁)
      (h'' : x = (toBaseHo (powerPre p i)).obj x₁) (φ : x₁ ⟶ z),
      eqToHom h ≫ (toBaseHo (powerPre p i)).map (eqToHom h' ≫ φ) =
        eqToHom h'' ≫ (toBaseHo (powerPre p i)).map φ := by
    rintro x x₀ _ z rfl rfl _ φ
    simp
  exact (push_restrict 𝒮 i _).trans (e₂ _ _ _ _)

/-- The tensor product of homotopies. -/
theorem isMap_op {a a' : K ⟶ (fibre p (pt 1) : SSet.{u})} {m m' : K ⟶ (fibre π (pt j) : SSet.{u})}
    {y y' : K ⟶ (fibre π (pt j) : SSet.{u})} (hy : lift a m ≫ S = y) (hy' : lift a' m' ≫ S = y')
    {G : K ⊗ Δ[1] ⟶ (fibre p (pt 1) : SSet.{u})} {H : K ⊗ Δ[1] ⟶ (fibre π (pt j) : SSet.{u})}
    (g₀ : ι₀ ≫ G = a) (g₁ : ι₁ ≫ G = a') (h₀ : ι₀ ≫ H = m) (h₁ : ι₁ ≫ H = m') :
    Operation.IsMap (baseFunctor (powerProj K p)) j (D.op 𝒮 a m hy) (D.op 𝒮 a' m' hy')
      (vert G g₀ g₁) (vert H h₀ h₁) (vert (lift G H ≫ S)
        (by rw [← hy, ← g₀, ← h₀]; rfl) (by rw [← hy', ← g₁, ← h₁]; rfl)) where
  isOver := by
    rw [functor_comp]
    exact isOver_vert _ _ _
  value := by
    have := 𝒮.quasicategory_base K
    have := 𝒮.quasicategory K
    have e₀ : ι₀ ≫ lift G H = lift a m := by rw [← g₀, ← h₀]; rfl
    have e₁ : ι₁ ≫ lift G H = lift a' m' := by rw [← g₁, ← h₁]; rfl
    refine value_op 𝒮 D hy' (vert (lift G H ≫ D.top) (by rw [← e₀]; rfl) (by rw [← e₁]; rfl)) ?_
      (res_comp_vert (lift G H) e₀ e₁ rfl rfl (lift_snd a m) (lift_snd a' m') D.right).symm
      (res_comp_vert (lift G H) e₀ e₁ rfl rfl hy hy' D.value).symm
    rw [post_vert]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact res_comp_vert (lift G H) e₀ e₁ _ _ (lift_fst a m) (lift_fst a' m') D.left

/-- The restriction of the tensor product of two diagrams is that of the restrictions. -/
theorem isBaseImage_op (hp : IsDeltaMonoidal 1 p)
    {T : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre p (pt 1) : SSet.{u}) ⟶ (fibre p (pt 1) : SSet.{u})}
    (C : TensorData (selfSetting hp).over T) (i : L ⟶ K) {a b c : K ⟶ (fibre p (pt 1) : SSet.{u})}
    (hc : lift a b ≫ T = c) :
    (restrict 𝒮 i).IsBaseImage (C.op (selfSetting hp) a b hc)
      (C.op (selfSetting hp) (i ≫ a) (i ≫ b) (y := i ≫ c) (by rw [← hc]; rfl)) := by
  obtain ⟨k, h₁, h₂, h₃⟩ := isImage_op (selfSetting hp) C i hc
  have e : (restrict (selfSetting hp) i).push (C.op (selfSetting hp) a b hc).left =
      (restrict 𝒮 i).base.map (C.op (selfSetting hp) a b hc).left :=
    (push_restrict (selfSetting hp) i _).trans (Category.id_comp _)
  exact ⟨k, h₁.trans e, h₂, h₃⟩

end TensorData

end CoherentModules

end ComplementaryLemmas
