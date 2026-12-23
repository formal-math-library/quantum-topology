import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Unit

/-!
# The comparison of a linear functor

A linear functor `F` between infinity-categories tensored over a monoidal one comes with an
invertible homotopy from `F (a m)` to `a (F m)`, for diagrams `a` and `m`, natural in the shape of
the diagrams.

## Main definitions and results

* `ComplementaryLemmas.CoherentModules.IsLinear`: the comparison.
* `ComplementaryLemmas.CoherentModules.exists_linear`: it exists.
* `ComplementaryLemmas.CoherentModules.isLinear_res`: it is natural.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A}

/-- A setting is determined by its maps. -/
instance {π : M ⟶ NDelta.{u} 1} {j : ℕ} : Subsingleton (Setting p r π j) where
  allEq := by
    rintro ⟨_, f, hf, _, _, _⟩ ⟨_, f', hf', _, _, _⟩
    obtain rfl : f = f' := funext fun K => (hf K).trans (hf' K).symm
    rfl

variable {F : M ⟶ M'} (hF : IsLinearFunctor p r r' F) (h : IsLeftTensored p r)
  (h' : IsLeftTensored p r')

include hF in
/-- A linear functor lies over the base. -/
theorem comp_eq_of_isLinearFunctor : F ≫ r' ≫ p = r ≫ p := by
  rw [← Category.assoc, hF.1]

/-- The functor of the homotopy categories of families of diagrams of a linear functor. -/
noncomputable abbrev linearHo (K : SSet.{u}) :
    ((truncation 2).obj (power K (r ≫ p))).HomotopyCategory ⥤
      ((truncation 2).obj (power K (r' ≫ p))).HomotopyCategory :=
  toBaseHo (powerMap K F (comp_eq_of_isLinearFunctor hF))

/-- The functor to the families of diagrams in `A`, through a linear functor. -/
theorem linearHo_comp (K : SSet.{u}) :
    linearHo hF K ⋙ toBaseHo (powerMap K r' rfl) = toBaseHo (powerMap K r rfl) := by
  obtain ⟨rfl, -⟩ := hF
  rw [← toBaseHo_comp]
  rfl

/-- The source of a linear functor, with the functor to `A` through its target. -/
noncomputable def linearSetting : Setting p r (r ≫ p) 0 where
  over := rfl
  functor K := linearHo hF K ⋙ toBaseHo (powerMap K r' rfl)
  functor_eq := linearHo_comp hF
  hasPairs K := by
    rw [linearHo_comp]
    exact (moduleSetting h).hasPairs K
  isCoCartesianFibration := h.isCoCartesianFibration
  isCoCartesianFibration_base := h.isDeltaMonoidal.isCoCartesianFibration

include h h' in
/-- The functor of families of diagrams of a linear functor preserves cocartesian arrows. -/
theorem isCoOver_linearHo (K : SSet.{u})
    {V W : ((truncation 2).obj (power K (r ≫ p))).HomotopyCategory} {n l : ℕ}
    {θ : Fin (l + 1) → Fin (n + 1)} {φ : V ⟶ W}
    (hφ : IsCoOver ((linearHo hF K ⋙ toBaseHo (powerMap K r' rfl)) ⋙ baseFunctor (powerProj K p))
      θ φ) :
    IsCoOver (toBaseHo (powerMap K r' rfl) ⋙ baseFunctor (powerProj K p)) θ
      ((linearHo hF K).map φ) := by
  have := (isCoCartesianFibration_powerProj K _ h'.isCoCartesianFibration).quasicategory_nDelta
  rw [linearHo_comp, toBaseHo_comp_baseFunctor, powerMap_proj] at hφ
  rw [toBaseHo_comp_baseFunctor, powerMap_proj]
  exact isCoOver_toBaseHo (isCoCartesianFibration_powerProj K _ h.isCoCartesianFibration) _
    (powerMap_proj F _) (isCoCartesianEdge_powerMap K h.isCoCartesianFibration
      h'.isCoCartesianFibration F _ hF.2) hφ

variable {S : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r ≫ p) (pt 0) : SSet.{u})}
  {S' : (fibre p (pt 1) : SSet.{u}) ⊗ (fibre (r' ≫ p) (pt 0) : SSet.{u}) ⟶
    (fibre (r' ≫ p) (pt 0) : SSet.{u})}
  (D : TensorData (moduleSetting h).over S) (D' : TensorData (moduleSetting h').over S')
  {K L : SSet.{u}}

/-- The comparison from the image of `a m` to the product of `a` and the image of `m`. -/
def IsLinear (a : K ⟶ (fibre p (pt 1) : SSet.{u})) (m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u}))
    (η : ob ((lift a m ≫ S) ≫ hF.underlying) ⟶ ob (lift a (m ≫ hF.underlying) ≫ S')) : Prop :=
  Operation.IsLinear (baseFunctor (powerProj K p)) 0 (linearHo hF K)
    (D.op (linearSetting hF h) a m rfl) (D'.op (moduleSetting h') a (m ≫ hF.underlying) rfl) η

/-- The comparison exists. -/
theorem exists_linear (a : K ⟶ (fibre p (pt 1) : SSet.{u}))
    (m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})) :
    ∃ (H : K ⊗ Δ[1] ⟶ (fibre (r' ≫ p) (pt 0) : SSet.{u}))
      (h₀ : ι₀ ≫ H = (lift a m ≫ S) ≫ hF.underlying)
      (h₁ : ι₁ ≫ H = lift a (m ≫ hF.underlying) ≫ S'), IsInvertibleTransformation H ∧
        IsLinear hF h h' D D' a m (vert H h₀ h₁) := by
  have := (moduleSetting h').quasicategory K
  obtain ⟨η, hη, e⟩ := Operation.exists_isLinear (isCoOver_linearHo hF h h' K)
    ((moduleSetting h').hasPairs K)
    (TensorData.isTensor_op (linearSetting hF h) D (rfl : lift a m ≫ S = _))
    (TensorData.isTensor_op (moduleSetting h') D' (rfl : lift a (m ≫ hF.underlying) ≫ S' = _))
  have h₂ := e.isOver
  rw [toBaseHo_comp_baseFunctor, powerMap_proj] at h₂
  obtain ⟨H, h₀, h₁, rfl⟩ := exists_vert (u := (lift a m ≫ S) ≫ hF.underlying) (φ := η) h₂
  exact ⟨H, h₀, h₁, isInvertibleTransformation_of_isIso h'.isCoCartesianFibration hη, e⟩

/-- Restriction commutes with linear functors. -/
theorem linearHo_restrict (i : L ⟶ K) {n l : ℕ} {v : K ⟶ (fibre (r ≫ p) (pt n) : SSet.{u})}
    {w : K ⟶ (fibre (r ≫ p) (pt l) : SSet.{u})} (φ : ob v ⟶ ob w) :
    (linearHo hF L).map ((TensorData.restrict (linearSetting hF h) i).top.map φ) =
      (TensorData.restrict (moduleSetting h') i).top.map ((linearHo hF K).map φ) := by
  have := (moduleSetting h).quasicategory K
  exact post_res F (comp_eq_of_isLinearFunctor hF) i rfl rfl φ

/-- The restriction of an arrow to the base is the same for the source and for the target of a
linear functor. -/
theorem push_linear (i : L ⟶ K) {n : ℕ} {v : K ⟶ (fibre (r ≫ p) (pt n) : SSet.{u})}
    {x : ((truncation 2).obj (power K p)).HomotopyCategory}
    (f : ((linearSetting hF h).functor K).obj (ob v) ⟶ x) :
    (TensorData.restrict (linearSetting hF h) i).push f =
      (TensorData.restrict (moduleSetting h') i).push (V := (linearHo hF K).obj (ob v)) f :=
  (TensorData.push_restrict (linearSetting hF h) i f).trans
    (TensorData.push_restrict (moduleSetting h') i (V := (linearHo hF K).obj (ob v)) f).symm

/-- The comparison is natural in the shape. -/
theorem isLinear_res {a : K ⟶ (fibre p (pt 1) : SSet.{u})}
    {m : K ⟶ (fibre (r ≫ p) (pt 0) : SSet.{u})}
    {η : ob ((lift a m ≫ S) ≫ hF.underlying) ⟶ ob (lift a (m ≫ hF.underlying) ≫ S')}
    (hη : IsLinear hF h h' D D' a m η) (i : L ⟶ K) :
    IsLinear hF h h' D D' (i ≫ a) (i ≫ m) (res i rfl rfl η) := by
  have hE := TensorData.isTensor_op (linearSetting hF h) D (rfl : lift a m ≫ S = _)
  have hE' := TensorData.isTensor_op (moduleSetting h') D'
    (rfl : lift a (m ≫ hF.underlying) ≫ S' = _)
  have hl : IsCoOver (baseFunctor (powerProj K p)) ![0, inr 1 0 0]
      (D.op (linearSetting hF h) a m rfl).left := hE.left.congr (by intro i; fin_cases i <;> rfl)
  obtain ⟨w, hw⟩ := hE'.exists_value ((moduleSetting h').hasPairs K) hl.isOver
    (isCoOver_linearHo hF h h' K hE.right).isOver
  have e := hη.comp_eq hl.isOver hE.right.isOver (Operation.value_self _) hw
  have v := TensorData.isImage_op (linearSetting hF h) D i (rfl : lift a m ≫ S = _)
  have v' := (TensorData.isImage_op (moduleSetting h') D' i
    (rfl : lift a (m ≫ hF.underlying) ≫ S' = _)).value hw
  have c : IsCoOver ((linearHo hF L ⋙ toBaseHo (powerMap L r' rfl)) ⋙ baseFunctor (powerProj L p))
      (inr 1 0) ((TensorData.restrict (linearSetting hF h) i).top.map
        (D.op (linearSetting hF h) a m rfl).right) :=
    (TensorData.restrict (linearSetting hF h) i).isCoOver_top hE.right
  refine Operation.isLinear_of_comp_eq (isCoOver_linearHo hF h h' L)
    ((linearSetting hF h).hasPairs L) ((moduleSetting h').hasPairs L)
    (TensorData.isTensor_op (linearSetting hF h) D _)
    (TensorData.isTensor_op (moduleSetting h') D' _)
    (h' := (TensorData.restrict (moduleSetting h') i).top.map w)
    ((TensorData.restrict (linearSetting hF h) i).isCoOver_push hl) c v ?_ ?_ ?_
  · have e₁ := push_linear hF h h' i (D.op (linearSetting hF h) a m rfl).left
    have e₂ := linearHo_restrict hF h h' i (D.op (linearSetting hF h) a m rfl).right
    obtain ⟨k, k₁, k₂, k₃⟩ := v'
    exact ⟨k, k₁.trans e₁.symm, k₂.trans e₂.symm, k₃⟩
  · exact (TensorData.restrict (moduleSetting h') i).isOver_top hη.isOver
  · have e₂ := linearHo_restrict hF h h' i (D.op (linearSetting hF h) a m rfl).value
    have e₃ := (TensorData.restrict (moduleSetting h') i).top.map_comp
      ((linearHo hF K).map (D.op (linearSetting hF h) a m rfl).value) η
    rw [e] at e₃
    exact (congrArg (· ≫ (TensorData.restrict (moduleSetting h') i).top.map η) e₂).trans e₃.symm

end CoherentModules

end ComplementaryLemmas
