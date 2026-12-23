import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface.Sanity
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra.Sanity
import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.CoendAlgebra.CrossedNested
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Lemmas.BraidLine
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

open CategoryTheory MonoidalCategory unitInterval Real

namespace GluingPatternSanity

/-- The one-vertex ciliated graph of the punctured torus. -/
def torusGraph : GluingPattern.OneVertexCiliatedGraph 4 :=
  GluingPattern.puncturedTorus.toCiliatedGraph

/-- The gluing pattern `(1, 3, 2, 4)` of rank 2 (two linked handles), whose surface is the
punctured torus `T² ∖ D²`.
See more: bzbj-integrating-quantum-groups, §6.5, unnumbered, pdf p. 46. -/
def puncturedTorusPattern : GluingPattern 2 where
  toEquiv := { toFun := Sum.elim ![0, 1] ![2, 3], invFun := ![.inl 0, .inl 1, .inr 0, .inr 1]
               left_inv := by intro x; revert x; decide
               right_inv := by intro x; revert x; decide }
  lt' := by decide

/-- `Ann_3`. -/
def annulusThree : CoiledGluingPattern 1 := CoiledGluingPattern.annulus 3

/-- A gluing pattern of rank 1 has `P(1) = 1`, `P(1') = 2`: the condition `P(i) < P(i')` is
imposed. -/
theorem rank_one_foot (P : GluingPattern 1) :
    (P.foot (.inl 0) : ℕ) = 0 ∧ (P.foot (.inr 0) : ℕ) = 1 := by
  have h := Fin.lt_def.mp (P.lt 0)
  have := (P.foot (.inr 0)).isLt
  omega

/-- `Σ(D²)` is the disc: for the null pattern the surface is spread injectively over the plane,
with the strip `0 < y < 1` as image. -/
theorem surface_null :
    Function.Injective (GluingPattern.proj.{0} GluingPattern.null) ∧
      Set.range (GluingPattern.proj.{0} GluingPattern.null) = {q | 0 < q.val 1 ∧ q.val 1 < 1} :=
  ⟨GluingPatternSurfaceSanity.injective_proj_of_rank_zero _,
    GluingPatternSurfaceSanity.range_proj_of_rank_zero _⟩

/-- The handle of the annulus `(1, 2)` leaves the disc through the interval `1` and returns
through the interval `2`: its band crosses the lower edge of the disc over `1/4 < x < 3/4` and
over `5/4 < x < 7/4`. -/
theorem surface_annulus (x : ℝ) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        GluingPattern.markedInterval.band GluingPattern.annulus 0 ↔
      x ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∪ Set.Ioo (5 / 4 : ℝ) (7 / 4) := by
  rw [GluingPatternSurfaceSanity.mem_band_zero_iff]
  have h0 : ((GluingPattern.annulus.toEquiv (.inl 0) : ℕ) : ℝ) = 0 := by
    exact_mod_cast (rank_one_foot GluingPattern.annulus).1
  have h1 : ((GluingPattern.annulus.toEquiv (.inr 0) : ℕ) : ℝ) = 1 := by
    exact_mod_cast (rank_one_foot GluingPattern.annulus).2
  rw [h0, h1]
  norm_num

/-- In `Ann ⊔ (T² ∖ D²)` the torus positions are shifted by `2`: `P(2') = 5`. -/
theorem annulus_sum_torus_foot :
    ((GluingPattern.annulus.sum GluingPattern.puncturedTorus).foot (.inr ⟨1, by decide⟩) : ℕ) =
      4 := by
  decide

/-- In `Ann ⊔ Ann` the two handles are unlinked (Proposition 5.13's step). -/
theorem annulus_sum_unlinked :
    (GluingPattern.annulus.sum GluingPattern.annulus).handlePosition 0 1 = .unlinked := by
  decide

/-- The handles of `(1, 3, 2, 4)` are linked (Figure 2). -/
theorem puncturedTorus_linked : GluingPattern.puncturedTorus.handlePosition 0 1 = .linked := by
  decide

theorem puncturedTorusPattern_spec :
    (puncturedTorusPattern.foot (.inl 0) : ℕ) = 0 ∧ (puncturedTorusPattern.foot (.inr 0) : ℕ) = 2 ∧
      (puncturedTorusPattern.foot (.inl 1) : ℕ) = 1 ∧
      (puncturedTorusPattern.foot (.inr 1) : ℕ) = 3 ∧
      puncturedTorusPattern.handlePosition 0 1 = .linked ∧
      puncturedTorusPattern.foot = GluingPattern.puncturedTorus.foot := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, Equiv.ext fun x => ?_⟩
  revert x; decide

/-- The torus graph pairs half-edges `1 ↔ 3`. -/
theorem torusGraph_pair : (torusGraph.pair ⟨0, by decide⟩ : ℕ) = 2 := by decide

/-- The graph of `Ann ⊔ (T² ∖ D²) = (1, 2, 3, 5, 4, 6)` pairs half-edges `3 ↔ 5`. -/
theorem annulus_sum_torus_pair :
    ((GluingPattern.annulus.sum GluingPattern.puncturedTorus).toCiliatedGraph.pair
      ⟨2, by decide⟩ : ℕ) = 4 := by
  decide

/-- There is no one-vertex ciliated graph on an odd number of half-edges: a fixed-point-free
involution pairs them off. -/
theorem oneVertexCiliatedGraph_odd_isEmpty (k : ℕ) :
    IsEmpty (GluingPattern.OneVertexCiliatedGraph (2 * k + 1)) := by
  refine ⟨fun G => ?_⟩
  classical
  have h2 : G.pair ^ 2 = 1 := Equiv.ext fun x => G.involutive x
  have hsupp : G.pair.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.mpr (G.ne_self x)
  have hdvd := Equiv.Perm.two_dvd_card_support h2
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at hdvd
  omega

/-- `Σ_{0,1}` is the disc: the pattern of genus `0` with no extra puncture has no handle, and
the image of its surface in the plane is the strip `0 < y < 1`. -/
theorem ofGenus_zero_zero :
    Set.range (GluingPattern.proj.{0} (GluingPattern.ofGenus 0 0)) =
      {q | 0 < q.val 1 ∧ q.val 1 < 1} :=
  GluingPatternSurfaceSanity.range_proj_of_rank_zero _

/-- `Σ_{0,2}` is the annulus: the pattern of genus `0` with one extra puncture is `Ann = (1, 2)`. -/
theorem ofGenus_zero_one : (GluingPattern.ofGenus 0 1).foot = GluingPattern.annulus.foot :=
  Equiv.ext fun x => by revert x; decide

/-- The pattern of `Σ_{1,1}` is `(1, 3, 2, 4)`. -/
theorem ofGenus_one_zero :
    ((GluingPattern.ofGenus 1 0).foot (.inr ⟨0, by decide⟩) : ℕ) = 2 ∧
      ((GluingPattern.ofGenus 1 0).foot (.inl ⟨1, by decide⟩) : ℕ) = 1 := by
  decide

/-- The pattern of `Σ_{1,2}` is `(1, 3, 2, 4, 5, 6)`: the two linked handles of the torus come
first and the handle of the annulus last. -/
theorem ofGenus_one_one :
    (fun i => ((GluingPattern.ofGenus 1 1).foot (.inl i) : ℕ)) = ![0, 1, 4] ∧
      (fun i => ((GluingPattern.ofGenus 1 1).foot (.inr i) : ℕ)) = ![2, 3, 5] := by
  decide

/-- The annulus pattern has one handle. -/
theorem annulus_rank : (⟨_, GluingPattern.annulus⟩ : Σ n, GluingPattern n).1 = 1 := rfl

section Algebra

open GluingPattern

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {F : C}

/-- `F^{⊗(n+k)} ≅ F^{⊗n} ⊗ F^{⊗k}`. -/
def tensorPowAdd (F : C) (n : ℕ) : (k : ℕ) → tensorPow F (n + k) ≅ tensorPow F n ⊗ tensorPow F k
  | 0 => (ρ_ _).symm
  | k + 1 => whiskerRightIso (tensorPowAdd F n k) F ≪≫ α_ _ _ _

omit [BraidedCategory C] in
/-- `passAcross` only reads the crossings it uses. -/
theorem passAcross_congr (c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j j' : ℕ) :
    ∀ k, (∀ i < k, c i j = c' i j') → passAcross c j k = passAcross c' j' k
  | 0, _ => rfl
  | k + 1, h => by
    show (α_ F _ F).inv ≫ (passAcross c j k ▷ F) ≫ _ ≫ (tensorPow F k ◁ c k j) ≫ _ =
      (α_ F _ F).inv ≫ (passAcross c' j' k ▷ F) ≫ _ ≫ (tensorPow F k ◁ c' k j') ≫ _
    rw [passAcross_congr c c' j j' k (fun i hi => h i (by omega)), h k (by omega)]

omit [BraidedCategory C] in
/-- `tensorPowMul` only reads the products and crossings it uses. -/
theorem tensorPowMul_congr (m m' : ℕ → (F ⊗ F ⟶ F)) (c c' : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i < k, m i = m' i) → (∀ i j, i < j → j < k → c i j = c' i j) →
      tensorPowMul m c k = tensorPowMul m' c' k
  | 0, _, _ => rfl
  | k + 1, hm, hc => by
    show _ ≫ (tensorPow F k ◁ (_ ≫ (passAcross c k k ▷ F) ≫ _)) ≫ _ ≫
        (tensorPowMul m c k ⊗ₘ m k) = _ ≫ (tensorPow F k ◁ (_ ≫ (passAcross c' k k ▷ F) ≫ _)) ≫ _ ≫
        (tensorPowMul m' c' k ⊗ₘ m' k)
    rw [passAcross_congr c c' k k k (fun i hi => hc i k hi (by omega)),
      tensorPowMul_congr m m' c c' k (fun i hi => hm i (by omega))
        (fun i j hij hj => hc i j hij (by omega)), hm k (by omega)]

/-- Crossing every factor by the braiding is the braiding. -/
theorem passAcross_braiding (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j : ℕ) :
    ∀ k, (∀ i < k, c i j = (β_ F F).hom) → passAcross c j k = (β_ F (tensorPow F k)).hom
  | 0, _ => (braiding_tensorUnit_right F).symm
  | k + 1, h => by
    show (α_ F _ F).inv ≫ (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫ (tensorPow F k ◁ c k j) ≫
      (α_ _ F F).inv = (β_ F (tensorPow F k ⊗ F)).hom
    rw [passAcross_braiding c j k (fun i hi => h i (by omega)), h k (by omega),
      BraidedCategory.braiding_tensor_right_hom]

/-- `x_j` crossing `F^{⊗(n+k)}`, whose first `n` factors it crosses by the braiding. -/
theorem passAcross_add (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j n : ℕ)
    (hβ : ∀ i < n, c i j = (β_ F F).hom) : ∀ k,
    passAcross c j (n + k) ≫ ((tensorPowAdd F n k).hom ▷ F) =
      (F ◁ (tensorPowAdd F n k).hom) ≫ (α_ F _ _).inv ≫ ((β_ F (tensorPow F n)).hom ▷ _) ≫
        (α_ _ F _).hom ≫ (tensorPow F n ◁ passAcross (fun i => c (n + i)) j k) ≫ (α_ _ _ F).inv
  | 0 => by
    show passAcross c j n ≫ _ = _
    rw [passAcross_braiding c j n hβ]
    show _ = _ ≫ _ ≫ _ ≫ _ ≫ (tensorPow F n ◁ ((ρ_ F).hom ≫ (λ_ F).inv)) ≫ _
    simp only [tensorPowAdd, Iso.symm_hom]
    monoidal
  | k + 1 => by
    have ih := passAcross_add c j n hβ k
    show ((α_ F _ F).inv ≫ (passAcross c j (n + k) ▷ F) ≫ (α_ _ F F).hom ≫
      (tensorPow F (n + k) ◁ c (n + k) j) ≫ (α_ _ F F).inv) ≫
        (((tensorPowAdd F n k).hom ▷ F ≫ (α_ _ _ _).hom) ▷ F) = (F ◁ ((tensorPowAdd F n k).hom ▷ F ≫
          (α_ _ _ _).hom)) ≫ _ ≫ _ ≫ _ ≫ (tensorPow F n ◁ ((α_ F _ F).inv ≫
            (passAcross (fun i => c (n + i)) j k ▷ F) ≫ (α_ _ F F).hom ≫
              (tensorPow F k ◁ c (n + k) j) ≫ (α_ _ F F).inv)) ≫ _
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ih]
    monoidal

omit [BraidedCategory C] in
/-- `μ[p]` is natural in the factor `F^{⊗k}` it crosses. -/
theorem passMul_natural {T T' : C} (e : T ⟶ T') (p : F ⊗ T ⟶ T ⊗ F) (Z : F ⊗ T' ⟶ T' ⊗ F)
    (h : p ≫ (e ▷ F) = (F ◁ e) ≫ Z) :
    ((α_ T F (T ⊗ F)).hom ≫ (T ◁ ((α_ F T F).inv ≫ (p ▷ F) ≫ (α_ T F F).hom)) ≫
      (α_ T T (F ⊗ F)).inv) ≫ ((e ⊗ₘ e) ▷ (F ⊗ F)) =
    ((e ▷ F) ⊗ₘ (e ▷ F)) ≫ (α_ T' F (T' ⊗ F)).hom ≫
      (T' ◁ ((α_ F T' F).inv ≫ (Z ▷ F) ≫ (α_ T' F F).hom)) ≫ (α_ T' T' (F ⊗ F)).inv := by
  calc _ = (α_ T F (T ⊗ F)).hom ≫ (T ◁ ((α_ F T F).inv ≫ (p ▷ F) ≫ (α_ T F F).hom) ≫
        e ▷ (T ⊗ (F ⊗ F))) ≫ (T' ◁ (e ▷ (F ⊗ F)) ≫ (α_ T' T' (F ⊗ F)).inv) := by
          simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = (α_ T F (T ⊗ F)).hom ≫ (e ▷ (F ⊗ (T ⊗ F)) ≫
        T' ◁ ((α_ F T F).inv ≫ (p ▷ F) ≫ (α_ T F F).hom)) ≫
          (T' ◁ (e ▷ (F ⊗ F)) ≫ (α_ T' T' (F ⊗ F)).inv) := by rw [whisker_exchange]
    _ = (α_ T F (T ⊗ F)).hom ≫ e ▷ (F ⊗ (T ⊗ F)) ≫
        T' ◁ ((α_ F T F).inv ≫ ((p ≫ e ▷ F) ▷ F) ≫ (α_ T' F F).hom) ≫
          (α_ T' T' (F ⊗ F)).inv := by monoidal
    _ = _ := by rw [h]; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- The block step of Proposition 5.13, the factors `F^{⊗n}`, `F^{⊗k}`, `F` regrouped. -/
theorem block_step {a b : C} (q : F ⊗ b ⟶ b ⊗ F) (MP : a ⊗ a ⟶ a) (MQ : b ⊗ b ⟶ b)
    (μ : F ⊗ F ⟶ F) :
    ((α_ (a ⊗ b) F ((a ⊗ b) ⊗ F)).hom ≫ ((a ⊗ b) ◁ ((α_ F (a ⊗ b) F).inv ≫
      (((α_ F a b).inv ≫ ((β_ F a).hom ▷ b) ≫ (α_ a F b).hom ≫ (a ◁ q) ≫ (α_ a b F).inv) ▷ F) ≫
        (α_ (a ⊗ b) F F).hom)) ≫ (α_ (a ⊗ b) (a ⊗ b) (F ⊗ F)).inv) ≫
      ((tensorμ a b a b ≫ (MP ⊗ₘ MQ)) ⊗ₘ μ) ≫ (α_ a b F).hom =
    ((α_ a b F).hom ⊗ₘ (α_ a b F).hom) ≫ tensorμ a (b ⊗ F) a (b ⊗ F) ≫
      (MP ⊗ₘ ((α_ b F (b ⊗ F)).hom ≫ (b ◁ ((α_ F b F).inv ≫ (q ▷ F) ≫ (α_ b F F).hom)) ≫
        (α_ b b (F ⊗ F)).inv ≫ (MQ ⊗ₘ μ))) := by
  let f : a ⊗ (b ⊗ a) ⟶ a ⊗ b := a ◁ (β_ b a).hom ≫ (α_ a a b).inv ≫ MP ▷ b
  let P : ((a ⊗ b) ⊗ F) ⊗ ((a ⊗ b) ⊗ F) ⟶ (a ⊗ (b ⊗ a)) ⊗ ((F ⊗ b) ⊗ F) :=
    𝟙 _ ⊗≫ ((a ⊗ b) ◁ ((β_ F a).hom ▷ (b ⊗ F))) ⊗≫ 𝟙 _
  let R : (a ⊗ b) ⊗ ((b ⊗ F) ⊗ F) ⟶ a ⊗ (b ⊗ F) := 𝟙 _ ⊗≫ (a ◁ (MQ ⊗ₘ μ))
  calc _ = P ≫ ((a ⊗ (b ⊗ a)) ◁ (q ▷ F) ≫ f ▷ ((b ⊗ F) ⊗ F)) ≫ R := by
          simp only [P, R, f, MonoidalCategory.tensorHom_def, tensorμ]; monoidal
    _ = P ≫ (f ▷ ((F ⊗ b) ⊗ F) ≫ (a ⊗ b) ◁ (q ▷ F)) ≫ R := by rw [whisker_exchange]
    _ = _ := by
          simp only [P, R, f, MonoidalCategory.tensorHom_def, tensorμ,
            BraidedCategory.braiding_tensor_left_hom]
          monoidal

/-- Proposition 5.13 for the product recipe, `F^{⊗(n+k)} = F^{⊗n} ⊗ F^{⊗k}`. -/
theorem tensorPowMul_add (m : ℕ → (F ⊗ F ⟶ F)) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (n : ℕ) :
    ∀ k, (∀ i j, i < n → n ≤ j → j < n + k → c i j = (β_ F F).hom) →
    tensorPowMul m c (n + k) ≫ (tensorPowAdd F n k).hom =
      ((tensorPowAdd F n k).hom ⊗ₘ (tensorPowAdd F n k).hom) ≫ tensorμ _ _ _ _ ≫
        (tensorPowMul m c n ⊗ₘ tensorPowMul (fun i => m (n + i)) (fun i j => c (n + i) (n + j)) k)
  | 0, _ => by
    show tensorPowMul m c n ≫ (ρ_ _).inv = ((ρ_ _).inv ⊗ₘ (ρ_ _).inv) ≫ tensorμ _ _ _ _ ≫
      (tensorPowMul m c n ⊗ₘ (λ_ _).hom)
    simp only [MonoidalCategory.tensorHom_def, tensorμ, braiding_tensorUnit_left]
    monoidal
  | k + 1, hβ => by
    have ih := tensorPowMul_add m c n k (fun i j hi hj hjk => hβ i j hi hj (by omega))
    have hp := passAcross_add c (n + k) n (fun i hi => hβ i (n + k) hi (by omega) (by omega)) k
    have hq : passAcross (fun i j => c (n + i) (n + j)) k k =
        passAcross (fun i => c (n + i)) (n + k) k :=
      passAcross_congr _ _ _ _ k (fun i _ => rfl)
    have hA : (tensorPowMul m c (n + k) ⊗ₘ m (n + k)) ≫ ((tensorPowAdd F n k).hom ▷ F) =
        ((tensorPowMul m c (n + k) ≫ (tensorPowAdd F n k).hom) ⊗ₘ m (n + k)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hB : ∀ {X Y Z W V : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ V),
        (f ≫ g) ⊗ₘ h = f ▷ W ≫ (g ⊗ₘ h) := by
      intros; rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    show ((α_ _ F _).hom ≫ (tensorPow F (n + k) ◁ ((α_ F _ F).inv ≫
      (passAcross c (n + k) (n + k) ▷ F) ≫ (α_ _ F F).hom)) ≫ (α_ _ _ _).inv ≫
        (tensorPowMul m c (n + k) ⊗ₘ m (n + k))) ≫ ((tensorPowAdd F n k).hom ▷ F ≫
          (α_ _ _ _).hom) = (((tensorPowAdd F n k).hom ▷ F ≫ (α_ _ _ _).hom) ⊗ₘ
            ((tensorPowAdd F n k).hom ▷ F ≫ (α_ _ _ _).hom)) ≫ tensorμ _ _ _ _ ≫
              (tensorPowMul m c n ⊗ₘ ((α_ _ F _).hom ≫ (tensorPow F k ◁ ((α_ F _ F).inv ≫
                (passAcross (fun i j => c (n + i) (n + j)) k k ▷ F) ≫ (α_ _ F F).hom)) ≫
                  (α_ _ _ _).inv ≫ (tensorPowMul (fun i => m (n + i))
                    (fun i j => c (n + i) (n + j)) k ⊗ₘ m (n + k))))
    rw [hq, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hA, ih, hB]
    simp only [Category.assoc]
    rw [reassoc_of% (passMul_natural _ _ _ hp)]
    congr 1
    simpa only [Category.assoc] using block_step _ _ _ _

/-- The feet of `P ⊔ Q` at the handles of `P`. -/
theorem sum_foot_castAdd {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m)
    (x : Fin n ⊕ Fin n) :
    ((P.sum Q).foot (x.map (Fin.castAdd m) (Fin.castAdd m)) : ℕ) = P.foot x := by
  cases x <;> simp only [GluingPattern.sum, GluingPattern.foot, Sum.map_inl, Sum.map_inr, Equiv.trans_apply,
    Equiv.sumCongr_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumSumSumComm_apply, Equiv.sumComm_apply,
    Function.comp_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_apply_inl_inl, id_eq,
    finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
    Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_apply_inr, Sum.swap_inr]

/-- The feet of `P ⊔ Q` at the handles of `Q`, shifted by `2n`. -/
theorem sum_foot_natAdd {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m)
    (x : Fin m ⊕ Fin m) :
    ((P.sum Q).foot (x.map (Fin.natAdd n) (Fin.natAdd n)) : ℕ) = 2 * n + Q.foot x := by
  cases x <;> simp only [GluingPattern.sum, GluingPattern.foot, Sum.map_inl, Sum.map_inr, Equiv.trans_apply,
    Equiv.sumCongr_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumSumSumComm_apply, Equiv.sumComm_apply,
    Function.comp_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_apply_inl_inr, Sum.swap_inl,
    Equiv.sumAssoc_symm_apply_inr_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
    Fin.val_natAdd, id_eq, Equiv.sumAssoc_apply_inr]

/-- The crossing of two handles depends only on the order of their four feet. -/
theorem crossing_map {n n' : ℕ} (P : GluingPattern n) (P' : GluingPattern n')
    (g : Fin n' → Fin n) (d : ℕ) (h : ∀ x, (P.foot (x.map g g) : ℕ) = d + P'.foot x)
    (L N : F ⊗ F ≅ F ⊗ F) (i j : Fin n') :
    P.crossing L N (g i) (g j) = P'.crossing L N i j := by
  have h1 := h (.inl i); have h2 := h (.inl j); have h3 := h (.inr i); have h4 := h (.inr j)
  simp only [Sum.map_inl, Sum.map_inr] at h1 h2 h3 h4
  unfold GluingPattern.crossing
  rw [dif_pos ⟨(g i).isLt, (g j).isLt⟩, dif_pos ⟨i.isLt, j.isLt⟩]
  simp only [Fin.lt_def, Fin.eta, h1, h2, h3, h4, Nat.add_lt_add_iff_left]

/-- In `P ⊔ Q` a handle of `P` and a later handle of `Q` cross by `U = β` (Proposition 5.13). -/
theorem crossing_sum_cross {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m)
    (L N : F ⊗ F ≅ F ⊗ F) (i j : ℕ) (hi : i < n) (hj : n ≤ j) (hjm : j < n + m) :
    (P.sum Q).crossing L N i j = (β_ F F).hom := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := sum_foot_castAdd P Q (.inl ⟨i, hi⟩)
  have h3 := sum_foot_castAdd P Q (.inr ⟨i, hi⟩)
  have h2 := sum_foot_natAdd P Q (.inl ⟨j, by omega⟩)
  have h4 := sum_foot_natAdd P Q (.inr ⟨j, by omega⟩)
  simp only [Sum.map_inl, Sum.map_inr] at h1 h2 h3 h4
  have b1 := (P.foot (.inl ⟨i, hi⟩)).isLt
  have b3 := (P.foot (.inr ⟨i, hi⟩)).isLt
  have l1 : (P.foot (.inl ⟨i, hi⟩) : ℕ) < P.foot (.inr ⟨i, hi⟩) := P.lt _
  have l2 : (Q.foot (.inl ⟨j, by omega⟩) : ℕ) < Q.foot (.inr ⟨j, by omega⟩) := Q.lt _
  unfold GluingPattern.crossing
  rw [dif_pos ⟨by omega, hjm⟩]
  have e1 : (⟨i, by omega⟩ : Fin (n + m)) = Fin.castAdd m ⟨i, hi⟩ := rfl
  have e2 : (⟨n + j, hjm⟩ : Fin (n + m)) = Fin.natAdd n ⟨j, by omega⟩ := rfl
  simp only [e1, e2, Fin.lt_def, h1, h2, h3, h4]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **Proposition 5.13.** `a_{P ⊔ Q}` is the braided tensor product of `a_P` and `a_Q`: under
`F^{⊗(n+m)} ≅ F^{⊗n} ⊗ F^{⊗m}` its product is `(m_P ⊗ m_Q) ∘ (id ⊗ c_{a_Q, a_P} ⊗ id)`, Mathlib's
`MonObj (A ⊗ B)` convention (the factors of `a_Q` cross those of `a_P` by `U = β`). -/
theorem algebraMul_sum {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m)
    (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    (P.sum Q).algebraMul A =
      ((tensorPowAdd A.X n m).hom ⊗ₘ (tensorPowAdd A.X n m).hom) ≫ tensorμ _ _ _ _ ≫
        (P.algebraMul A ⊗ₘ Q.algebraMul A) ≫ (tensorPowAdd A.X n m).inv := by
  have key := tensorPowMul_add (fun _ => A.mul) ((P.sum Q).crossing A.linkedCrossing A.nestedCrossing) n m
    (fun i j hi hj hjm => crossing_sum_cross P Q A.linkedCrossing A.nestedCrossing i j hi hj hjm)
  rw [tensorPowMul_congr _ (fun _ => A.mul) _ (P.crossing A.linkedCrossing A.nestedCrossing) n (fun _ _ => rfl)
      (fun i j hij hj => crossing_map (P.sum Q) P (Fin.castAdd m) 0
        (fun x => by rw [sum_foot_castAdd, Nat.zero_add]) A.linkedCrossing A.nestedCrossing ⟨i, by omega⟩ ⟨j, hj⟩),
    tensorPowMul_congr _ (fun _ => A.mul) _ (Q.crossing A.linkedCrossing A.nestedCrossing) m (fun _ _ => rfl)
      (fun i j hij hj => crossing_map (P.sum Q) Q (Fin.natAdd n) (2 * n)
        (sum_foot_natAdd P Q) A.linkedCrossing A.nestedCrossing ⟨i, by omega⟩ ⟨j, hj⟩)] at key
  unfold GluingPattern.algebraMul
  simp only [← Category.assoc]
  rw [Iso.eq_comp_inv]
  simpa only [Category.assoc] using key

/-- `a_{Ann} = F_A`: the rank-one product is the product of `F_A`. -/
theorem annulus_mul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    GluingPattern.annulus.algebraMul A =
      ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ A.mul ≫ (λ_ A.X).inv := by
  show (α_ _ _ _).hom ≫ (𝟙_ C ◁ ((α_ _ _ _).inv ≫ (((ρ_ _).hom ≫ (λ_ _).inv) ▷ _) ≫
    (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ ((λ_ _).hom ⊗ₘ A.mul) = _
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- `a_{T² ∖ D²}` crosses `x₂` past `y₁` by the linked crossing `L` (Definition 5.11): its product
is `(x₁ x₂)(y₁ y₂) = (m ⊗ m)(x₁ ⊗ L(x₂ ⊗ y₁) ⊗ y₂)`. -/
theorem puncturedTorus_mul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    GluingPattern.puncturedTorus.algebraMul A ≫ ((λ_ A.X).hom ▷ A.X) =
      (((λ_ A.X).hom ▷ A.X) ⊗ₘ ((λ_ A.X).hom ▷ A.X)) ≫ (α_ _ _ _).hom ≫
        (A.X ◁ ((α_ _ _ _).inv ≫ (A.linkedCrossing.hom ▷ A.X) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
          (A.mul ⊗ₘ A.mul) := by
  have hc : GluingPattern.puncturedTorus.crossing A.linkedCrossing A.nestedCrossing 0 1 = A.linkedCrossing.hom := rfl
  show ((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫ (((α_ _ _ _).inv ≫
    ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ GluingPattern.puncturedTorus.crossing A.linkedCrossing A.nestedCrossing 0 1) ≫ (α_ _ _ _).inv) ▷ _) ≫
        (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫
          ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
            ((λ_ _).hom ⊗ₘ A.mul)) ⊗ₘ A.mul)) ≫ _ = _
  rw [hc]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- In `Ann ⊔ Ann` the two handles are unlinked and cross by `U = β` (Proposition 5.13's step). -/
theorem annulus_sum_mul (L N : F ⊗ F ≅ F ⊗ F) :
    (GluingPattern.annulus.sum GluingPattern.annulus).crossing L N 0 1 = (β_ F F).hom :=
  crossing_sum_cross _ _ L N 0 1 (by omega) le_rfl (by omega)

/-- `a_{D²} = 𝟙`: the null gluing pattern (allowed by convention, Definition 5.4) has the unit
object as algebra, with product the left unitor `λ`. -/
theorem null_algebraMul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    GluingPattern.null.algebraMul A = (λ_ _).hom := rfl

/-- The unit of `a_{D²} = 𝟙` is the identity. -/
theorem null_algebraUnit (A : BraidedCategory.CoendAlgebra C) :
    GluingPattern.null.algebraUnit A = 𝟙 _ := rfl

/-- `a_{Ann_3} = F_A^{(3)}`: the rank-one product is the `3`-twisted one. -/
theorem annulusThree_mul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (tw : (k : ℤ) → {μ : A.X ⊗ A.X ⟶ A.X // A.IsTwistedMul k μ}) :
    annulusThree.algebraMul A tw =
      ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ (tw 3).1 ≫ (λ_ A.X).inv := by
  show (α_ _ _ _).hom ≫ (𝟙_ C ◁ ((α_ _ _ _).inv ≫ (((ρ_ _).hom ≫ (λ_ _).inv) ▷ _) ≫
    (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ ((λ_ _).hom ⊗ₘ (tw 3).1) = _
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- Proposition 5.13 for coiled patterns: in a disjoint union each handle keeps its integer, and
the product is that of the braided tensor product of the two algebras. -/
theorem coiled_algebraMul_sum {n m : ℕ} (P : CoiledGluingPattern n) (Q : CoiledGluingPattern m)
    (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (tw : (k : ℤ) → {μ : A.X ⊗ A.X ⟶ A.X // A.IsTwistedMul k μ}) :
    CoiledGluingPattern.algebraMul ⟨P.pattern.sum Q.pattern, Fin.append P.coiling Q.coiling⟩ A tw =
      ((tensorPowAdd A.X n m).hom ⊗ₘ (tensorPowAdd A.X n m).hom) ≫ tensorμ _ _ _ _ ≫
        (P.algebraMul A tw ⊗ₘ Q.algebraMul A tw) ≫ (tensorPowAdd A.X n m).inv := by
  have key := tensorPowMul_add (fun i => if h : i < n + m then
      (tw (Fin.append P.coiling Q.coiling ⟨i, h⟩)).1 else A.mul)
    ((P.pattern.sum Q.pattern).crossing A.linkedCrossing A.nestedCrossing) n m
    (fun i j hi hj hjm => crossing_sum_cross P.pattern Q.pattern A.linkedCrossing A.nestedCrossing
      i j hi hj hjm)
  rw [tensorPowMul_congr _ (fun i => if h : i < n then (tw (P.coiling ⟨i, h⟩)).1 else A.mul) _
      (P.pattern.crossing A.linkedCrossing A.nestedCrossing) n (fun i hi => ?_)
      (fun i j hij hj => crossing_map (P.pattern.sum Q.pattern) P.pattern (Fin.castAdd m) 0
        (fun x => by rw [sum_foot_castAdd, Nat.zero_add]) A.linkedCrossing A.nestedCrossing
        ⟨i, by omega⟩ ⟨j, hj⟩),
    tensorPowMul_congr _ (fun i => if h : i < m then (tw (Q.coiling ⟨i, h⟩)).1 else A.mul) _
      (Q.pattern.crossing A.linkedCrossing A.nestedCrossing) m (fun i hi => ?_)
      (fun i j hij hj => crossing_map (P.pattern.sum Q.pattern) Q.pattern (Fin.natAdd n) (2 * n)
        (sum_foot_natAdd P.pattern Q.pattern) A.linkedCrossing A.nestedCrossing ⟨i, by omega⟩
        ⟨j, hj⟩)] at key
  · unfold CoiledGluingPattern.algebraMul
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv]
    simpa only [Category.assoc] using key
  · have e := Fin.append_right P.coiling Q.coiling ⟨i, hi⟩
    simp only [dif_pos hi, dif_pos (show n + i < n + m by omega)]
    exact congrArg (fun k => (tw k).1) e
  · have e := Fin.append_left P.coiling Q.coiling ⟨i, hi⟩
    simp only [dif_pos hi, dif_pos (show i < n + m by omega)]
    exact congrArg (fun k => (tw k).1) e

/-- `F_A^{(0)} = F_A`: the product of `F_A` is a `0`-twisted product (the double braiding to the
power `0` is the identity). -/
theorem isTwistedMul_zero (A : BraidedCategory.CoendAlgebra C) : A.IsTwistedMul 0 A.mul := by
  intro V W _ _
  have h1 : (BraidedCategory.monodromyAut C V W ^ (0 : ℤ)).hom = 𝟙 _ := by rw [zpow_zero]; rfl
  rw [A.mul_ι, h1, MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]
  exact BraidedCategory.coendBraid_comp _

/-- `F_A^{(1)}` differs from `F_A^{(0)} = F_A` on the legs by the monodromy: a `1`-twisted product
agrees with the product of `F_A` on `ι_V ⊗ ι_W` iff `ι_{V⊗W}` absorbs the double braiding
`σ_{W,V} σ_{V,W}` of `V ⊗ W`. -/
theorem isTwistedMul_one_leg_iff (A : BraidedCategory.CoendAlgebra C) {μ : A.X ⊗ A.X ⟶ A.X}
    (h : A.IsTwistedMul 1 μ) (V W : C) [HasRightDual V] [HasRightDual W] :
    (A.ι V ⊗ₘ A.ι W) ≫ μ = (A.ι V ⊗ₘ A.ι W) ≫ A.mul ↔
      (Wᘁ ⊗ Vᘁ) ◁ ((β_ V W).hom ≫ (β_ W V).hom) ≫
        @BraidedCategory.CoendAlgebra.ι C _ _ _ A (V ⊗ W) hasRightDualTensor =
      @BraidedCategory.CoendAlgebra.ι C _ _ _ A (V ⊗ W) hasRightDualTensor := by
  have h1 : (BraidedCategory.monodromyAut C V W ^ (1 : ℤ)).hom = (β_ V W).hom ≫ (β_ W V).hom := by
    rw [zpow_one]; rfl
  rw [h V W, A.mul_ι]
  erw [BraidedCategory.coendBraid_comp]
  rw [h1]
  simp only [cancel_epi]
  exact ⟨fun e => (cancel_epi (α_ Wᘁ Vᘁ (V ⊗ W)).inv).1 e,
    fun e => congrArg ((α_ Wᘁ Vᘁ (V ⊗ W)).inv ≫ ·) e⟩

end Algebra

section InclCross

open GluingPattern

variable {C : Type*} [Category C] [MonoidalCategory C] {F : C}

/-- The `i`-th copy `F → F^{⊗n}`, the unit `η` in every other factor. -/
def tensorPowIncl (η : 𝟙_ C ⟶ F) : (n : ℕ) → Fin n → (F ⟶ tensorPow F n)
  | 0, i => i.elim0
  | n + 1, i => Fin.lastCases ((λ_ F).inv ≫ (tensorPowUnit η n ▷ F))
      (fun i => (ρ_ F).inv ≫ (tensorPowIncl η n i ⊗ₘ η)) i

/-- The unit passes every factor it is crossed with, so it passes `F^{⊗k}`. -/
theorem unit_passAcross (η : 𝟙_ C ⟶ F) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j : ℕ) :
    ∀ k, (∀ l < k, (η ▷ F) ≫ c l j = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η)) →
      (η ▷ tensorPow F k) ≫ passAcross c j k =
        (λ_ (tensorPow F k)).hom ≫ (ρ_ (tensorPow F k)).inv ≫ (tensorPow F k ◁ η)
  | 0, _ => by
    show (η ▷ 𝟙_ C) ≫ (ρ_ F).hom ≫ (λ_ F).inv = _
    rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
    monoidal
  | k + 1, h => by
    have ih := unit_passAcross η c j k (fun l hl => h l (by omega))
    show (η ▷ (tensorPow F k ⊗ F)) ≫ (α_ F _ F).inv ≫ (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫
      (tensorPow F k ◁ c k j) ≫ (α_ _ F F).inv = _
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ih]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc (tensorPow F k) (η ▷ F),
      h k (by omega)]
    monoidal

/-- A factor passes the units it is crossed with, so it passes `η^{⊗k}`. -/
theorem passAcross_unit (η : 𝟙_ C ⟶ F) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j : ℕ) :
    ∀ k, (∀ l < k, (F ◁ η) ≫ c l j = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) →
      (F ◁ tensorPowUnit η k) ≫ passAcross c j k =
        (ρ_ F).hom ≫ (λ_ F).inv ≫ (tensorPowUnit η k ▷ F)
  | 0, _ => by
    show (F ◁ 𝟙 _) ≫ (ρ_ F).hom ≫ (λ_ F).inv = _ ≫ _ ≫ (𝟙 _ ▷ F)
    simp
  | k + 1, h => by
    have ih := passAcross_unit η c j k (fun l hl => h l (by omega))
    show (F ◁ ((λ_ _).inv ≫ (tensorPowUnit η k ⊗ₘ η))) ≫ (α_ F _ F).inv ≫
      (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫ (tensorPow F k ◁ c k j) ≫ (α_ _ F F).inv =
        (ρ_ F).hom ≫ (λ_ F).inv ≫ (((λ_ _).inv ≫ (tensorPowUnit η k ⊗ₘ η)) ▷ F)
    simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ η),
      h k (by omega)]
    rw [associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (F ◁ tensorPowUnit η k) (passAcross c j k), ih]
    monoidal

/-- `η^{⊗k}` is a left unit of the product of `F^{⊗k}` when `η` is a left unit of each
`m i` and passes each crossing. -/
theorem unit_tensorPowMul (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F)) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i < k, (η ▷ F) ≫ m i = (λ_ F).hom) →
      (∀ l i, l < i → i < k → (η ▷ F) ≫ c l i = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η)) →
      (tensorPowUnit η k ▷ tensorPow F k) ≫ tensorPowMul m c k = (λ_ (tensorPow F k)).hom
  | 0, _, _ => by
    show (𝟙 _ ▷ 𝟙_ C) ≫ (λ_ _).hom = (λ_ (𝟙_ C)).hom
    simp
  | k + 1, hm, hc => by
    have ih := unit_tensorPowMul η m c k (fun i hi => hm i (by omega))
      (fun l i hl hi => hc l i hl (by omega))
    have hp := unit_passAcross η c k k (fun l hl => hc l k hl (by omega))
    show ((λ_ _).inv ≫ (tensorPowUnit η k ⊗ₘ η)) ▷ (tensorPow F k ⊗ F) ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k) = (λ_ _).hom
    simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight, whiskerLeft_comp,
      Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← whisker_exchange_assoc,
      ← comp_whiskerRight, ih]
    rw [associator_naturality_middle_assoc]
    simp only [← whiskerLeft_comp_assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc,
      ← whiskerLeft_comp_assoc (𝟙_ C ⊗ tensorPow F k) (η ▷ F), hm k (by omega)]
    monoidal

/-- `η^{⊗k}` is a right unit of the product of `F^{⊗k}` when `η` is a right unit of each
`m i` and each crossing passes it. -/
theorem tensorPowMul_unit (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F)) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i < k, (F ◁ η) ≫ m i = (ρ_ F).hom) →
      (∀ l i, l < i → i < k → (F ◁ η) ≫ c l i = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) →
      (tensorPow F k ◁ tensorPowUnit η k) ≫ tensorPowMul m c k = (ρ_ (tensorPow F k)).hom
  | 0, _, _ => by
    show (𝟙_ C ◁ 𝟙 _) ≫ (λ_ _).hom = (ρ_ (𝟙_ C)).hom
    simp [unitors_equal]
  | k + 1, hm, hc => by
    have ih := tensorPowMul_unit η m c k (fun i hi => hm i (by omega))
      (fun l i hl hi => hc l i hl (by omega))
    have hp := passAcross_unit η c k k (fun l hl => hc l k hl (by omega))
    show (tensorPow F k ⊗ F) ◁ ((λ_ _).inv ≫ (tensorPowUnit η k ⊗ₘ η)) ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k) = (ρ_ _).hom
    simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
      associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ tensorPow F k ◁ η),
      associator_inv_naturality_right, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc (tensorPow F k) ((F ⊗ tensorPow F k) ◁ η) (passAcross c k k ▷ F),
      whisker_exchange, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ tensorPowUnit η k ▷ 𝟙_ C),
      associator_inv_naturality_middle, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc (tensorPow F k) ((F ◁ tensorPowUnit η k) ▷ 𝟙_ C),
      ← comp_whiskerRight, hp,
      ← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPow F k ⊗ F) ◁ η),
      associator_naturality_right, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      ← whiskerLeft_comp (tensorPow F k) (F ◁ η), hm k (by omega)]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPowUnit η k ▷ F) ▷ 𝟙_ C),
      associator_naturality_left, whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ih]
    monoidal

/-- A factor passing a word of units with one letter at `i` is crossed with that letter
alone. -/
theorem passAcross_incl (η : 𝟙_ C ⟶ F) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (j : ℕ) :
    ∀ k (i : Fin k), (∀ l < k, l ≠ i → (F ◁ η) ≫ c l j = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) →
      (F ◁ tensorPowIncl η k i) ≫ passAcross c j k = c i j ≫ (tensorPowIncl η k i ▷ F)
  | 0, i, _ => i.elim0
  | k + 1, i, h => by
    induction i using Fin.lastCases with
    | last =>
      have hp := passAcross_unit η c j k (fun l hl => h l (by omega) (by simp; omega))
      simp only [tensorPowIncl, Fin.lastCases_last, Fin.val_last]
      show (F ◁ ((λ_ F).inv ≫ (tensorPowUnit η k ▷ F))) ≫ (α_ F _ F).inv ≫
        (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫ (tensorPow F k ◁ c k j) ≫ (α_ _ F F).inv =
          c k j ≫ (((λ_ F).inv ≫ (tensorPowUnit η k ▷ F)) ▷ F)
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc (F ◁ tensorPowUnit η k) (passAcross c j k), hp]
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
      monoidal
    | cast i =>
      have ih := passAcross_incl η c j k i (fun l hl hli => h l (by omega) (by simpa using hli))
      have hk := h k (by omega) (by simp; omega)
      simp only [tensorPowIncl, Fin.lastCases_castSucc, Fin.val_castSucc]
      show (F ◁ ((ρ_ F).inv ≫ (tensorPowIncl η k i ⊗ₘ η))) ≫ (α_ F _ F).inv ≫
        (passAcross c j k ▷ F) ≫ (α_ _ F F).hom ≫ (tensorPow F k ◁ c k j) ≫ (α_ _ F F).inv =
          c i j ≫ (((ρ_ F).inv ≫ (tensorPowIncl η k i ⊗ₘ η)) ▷ F)
      simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight,
        Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ η), hk]
      rw [associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc (F ◁ tensorPowIncl η k i) (passAcross c j k), ih]
      monoidal

/-- Two factors carrying a unit in the last place multiply there unit by unit. -/
theorem tensorPowMul_succ_unit (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F))
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k : ℕ) (hm : (η ▷ F) ≫ m k = (λ_ F).hom)
    (hc : ∀ l < k, (η ▷ F) ≫ c l k = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η))
    (f g : F ⟶ tensorPow F k) :
    (((ρ_ F).inv ≫ (f ⊗ₘ η)) ⊗ₘ ((ρ_ F).inv ≫ (g ⊗ₘ η))) ≫ tensorPowMul m c (k + 1) =
      (f ⊗ₘ g) ≫ tensorPowMul m c k ≫ (ρ_ _).inv ≫ (tensorPow F k ◁ η) := by
  have hp := unit_passAcross η c k k hc
  show _ ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k) = _
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc (tensorPow F k ◁ η) (ρ_ F).inv,
    ← whisker_exchange_assoc (tensorPow F k ◁ η) (g ▷ 𝟙_ C),
    ← whisker_exchange_assoc (tensorPow F k ◁ η) (tensorPow F k ◁ η),
    associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (η ▷ (tensorPow F k ⊗ F)),
    associator_inv_naturality_left, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((η ▷ tensorPow F k) ▷ F),
    ← comp_whiskerRight, hp]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPow F k ◁ η) ▷ F),
    associator_naturality_middle, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc,
    whisker_exchange_assoc (tensorPowMul m c k) (η ▷ F),
    ← whiskerLeft_comp (tensorPow F k) (η ▷ F), hm]
  conv_rhs => rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  monoidal

/-- The last copy on the left, the `i`-th on the right: the last factor crosses the
`i`-th by `c i k`. -/
theorem tensorPowMul_last_incl (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F))
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k : ℕ) (i : Fin k)
    (hml : ∀ i < k, (η ▷ F) ≫ m i = (λ_ F).hom) (hmr : (F ◁ η) ≫ m k = (ρ_ F).hom)
    (hcl : ∀ l i, l < i → i < k → (η ▷ F) ≫ c l i = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η))
    (hcr : ∀ l < k, l ≠ i → (F ◁ η) ≫ c l k = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) :
    (((λ_ F).inv ≫ (tensorPowUnit η k ▷ F)) ⊗ₘ ((ρ_ F).inv ≫ (tensorPowIncl η k i ⊗ₘ η))) ≫
      tensorPowMul m c (k + 1) = c i k ≫ (tensorPowIncl η k i ▷ F) := by
  have hp := passAcross_incl η c k k i hcr
  have hu := unit_tensorPowMul η m c k hml hcl
  show _ ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k) = _
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
    associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ tensorPow F k ◁ η),
    associator_inv_naturality_right, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((F ⊗ tensorPow F k) ◁ η) (passAcross c k k ▷ F),
    whisker_exchange, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (F ◁ tensorPowIncl η k i ▷ 𝟙_ C),
    associator_inv_naturality_middle, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((F ◁ tensorPowIncl η k i) ▷ 𝟙_ C),
    ← comp_whiskerRight, hp,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPow F k ⊗ F) ◁ η),
    associator_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp (tensorPow F k) (F ◁ η), hmr]
  rw [associator_naturality_left_assoc]
  simp only [← whiskerLeft_comp_assoc]
  rw [← whisker_exchange_assoc (tensorPowUnit η k), associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hu]
  monoidal

/-- The `i`-th copy on the left, the last on the right: no crossing. -/
theorem tensorPowMul_incl_last (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F))
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k : ℕ) (i : Fin k)
    (hml : (η ▷ F) ≫ m k = (λ_ F).hom) (hmr : ∀ i < k, (F ◁ η) ≫ m i = (ρ_ F).hom)
    (hcl : ∀ l < k, (η ▷ F) ≫ c l k = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η))
    (hcr : ∀ l i, l < i → i < k → (F ◁ η) ≫ c l i = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) :
    (((ρ_ F).inv ≫ (tensorPowIncl η k i ⊗ₘ η)) ⊗ₘ ((λ_ F).inv ≫ (tensorPowUnit η k ▷ F))) ≫
      tensorPowMul m c (k + 1) = tensorPowIncl η k i ▷ F := by
  have hp := unit_passAcross η c k k hcl
  have hu := tensorPowMul_unit η m c k hmr hcr
  show _ ≫ (α_ _ F _).hom ≫
      (tensorPow F k ◁ ((α_ F _ F).inv ≫ (passAcross c k k ▷ F) ≫ (α_ _ F F).hom)) ≫
        (α_ _ _ _).inv ≫ (tensorPowMul m c k ⊗ₘ m k) = _
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc (tensorPow F k ◁ η) (λ_ F).inv,
    ← whisker_exchange_assoc (tensorPow F k ◁ η) (tensorPowUnit η k ▷ F),
    associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (η ▷ (tensorPow F k ⊗ F)),
    associator_inv_naturality_left, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((η ▷ tensorPow F k) ▷ F),
    ← comp_whiskerRight, hp]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPow F k ◁ η) ▷ F),
    associator_naturality_middle, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc,
    whisker_exchange_assoc (tensorPowMul m c k) (η ▷ F),
    ← whiskerLeft_comp (tensorPow F k) (η ▷ F), hml]
  rw [associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (𝟙_ C ◁ tensorPowUnit η k ▷ F),
    associator_inv_naturality_middle, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((𝟙_ C ◁ tensorPowUnit η k) ▷ F),
    ← comp_whiskerRight (𝟙_ C ◁ tensorPowUnit η k), leftUnitor_naturality (tensorPowUnit η k),
    comp_whiskerRight, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) (tensorPowUnit η k ▷ F),
    ← comp_whiskerRight (tensorPowUnit η k), rightUnitor_inv_naturality (tensorPowUnit η k),
    comp_whiskerRight, whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc (tensorPow F k) ((tensorPowUnit η k ▷ 𝟙_ C) ▷ F),
    associator_naturality_left, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc (tensorPow F k ◁ tensorPowUnit η k), hu]
  monoidal

/-- The restriction of the product of `F^{⊗n}` to the copies `j` (left) and `i < j`
(right) is the crossing `c i j` followed by the product of the copies `i` (left) and `j` (right),
when `η` is a two-sided unit of every `m` and passes every crossing on both sides. -/
theorem tensorPowMul_incl_cross (η : 𝟙_ C ⟶ F) (m : ℕ → (F ⊗ F ⟶ F))
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ n, (∀ i < n, (η ▷ F) ≫ m i = (λ_ F).hom) → (∀ i < n, (F ◁ η) ≫ m i = (ρ_ F).hom) →
      (∀ l i, l < i → i < n → (η ▷ F) ≫ c l i = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η)) →
      (∀ l i, l < i → i < n → (F ◁ η) ≫ c l i = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) →
      ∀ i j : Fin n, i < j →
        (tensorPowIncl η n j ⊗ₘ tensorPowIncl η n i) ≫ tensorPowMul m c n =
          c i j ≫ (tensorPowIncl η n i ⊗ₘ tensorPowIncl η n j) ≫ tensorPowMul m c n
  | 0, _, _, _, _, i, _, _ => i.elim0
  | k + 1, hml, hmr, hcl, hcr, i, j, hij => by
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        simp only [tensorPowIncl, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
          Fin.val_castSucc]
        refine (tensorPowMul_last_incl η m c k i (fun i hi => hml i (by omega))
          (hmr k (by omega)) (fun l i hl hi => hcl l i hl (by omega))
          (fun l hl _ => hcr l k hl (by omega))).trans ?_
        exact congrArg (c i k ≫ ·) (tensorPowMul_incl_last η m c k i (hml k (by omega))
          (fun i hi => hmr i (by omega)) (fun l hl => hcl l k hl (by omega))
          (fun l i hl hi => hcr l i hl (by omega))).symm
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast i =>
        have ih := tensorPowMul_incl_cross η m c k (fun i hi => hml i (by omega))
          (fun i hi => hmr i (by omega)) (fun l i hl hi => hcl l i hl (by omega))
          (fun l i hl hi => hcr l i hl (by omega)) i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        simp only [tensorPowIncl, Fin.lastCases_castSucc, Fin.val_castSucc]
        refine (tensorPowMul_succ_unit η m c k (hml k (by omega))
          (fun l hl => hcl l k hl (by omega)) _ _).trans ?_
        rw [reassoc_of% ih]
        exact congrArg (c i j ≫ ·) (tensorPowMul_succ_unit η m c k (hml k (by omega))
          (fun l hl => hcl l k hl (by omega)) _ _).symm

end InclCross

section AlgebraInclCross

open GluingPattern

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {F : C}

/-- Two different handles of a gluing pattern are in exactly one of the six positions, so
their crossing is never the identity of the last branch. -/
theorem crossing_cases {n : ℕ} (P : GluingPattern n) (L N : F ⊗ F ≅ F ⊗ F) (l i : ℕ) (hl : l < n)
    (hi : i < n) (hli : l ≠ i) :
    P.crossing L N l i = L.hom ∨ P.crossing L N l i = L.inv ∨ P.crossing L N l i = N.hom ∨
      P.crossing L N l i = N.inv ∨ P.crossing L N l i = (β_ F F).hom ∨
        P.crossing L N l i = (β_ F F).inv := by
  have inj : ∀ x y : Fin n ⊕ Fin n, x ≠ y → (P.foot x : ℕ) ≠ P.foot y := fun x y h e =>
    h (P.foot.injective (Fin.ext e))
  have ne : (⟨l, hl⟩ : Fin n) ≠ ⟨i, hi⟩ := fun e => hli (Fin.mk.inj e)
  have ha : (P.foot (.inl ⟨l, hl⟩) : ℕ) < P.foot (.inr ⟨l, hl⟩) := P.lt _
  have hb : (P.foot (.inl ⟨i, hi⟩) : ℕ) < P.foot (.inr ⟨i, hi⟩) := P.lt _
  have h1 := inj (.inl ⟨l, hl⟩) (.inl ⟨i, hi⟩) (by simpa using ne)
  have h2 := inj (.inl ⟨l, hl⟩) (.inr ⟨i, hi⟩) (by simp)
  have h3 := inj (.inr ⟨l, hl⟩) (.inl ⟨i, hi⟩) (by simp)
  have h4 := inj (.inr ⟨l, hl⟩) (.inr ⟨i, hi⟩) (by simpa using ne)
  unfold GluingPattern.crossing
  rw [dif_pos ⟨hl, hi⟩]
  simp only [Fin.lt_def]
  split_ifs <;> first | (exfalso; omega) | simp only [true_or, or_true]

/-- The crossing of two handles by their position (Definitions 5.7 and 5.11), with `a < a'` the
feet of `H_i` and `b < b'` those of `H_j`: `L` for `a < b < a' < b'`, `L⁻¹` for
`b < a < b' < a'`, `N` for `a < b` and `b' < a'`, `N⁻¹` for `b < a` and `a' < b'`, the braiding
`U` for `a' < b` and `U⁻¹` for `b' < a`. -/
theorem crossing_table {n : ℕ} (P : GluingPattern n) (L N : F ⊗ F ≅ F ⊗ F) (i j : Fin n) :
    (P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr i) ∧
        P.foot (.inr i) < P.foot (.inr j) → P.crossing L N i j = L.hom) ∧
      (P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr j) ∧
        P.foot (.inr j) < P.foot (.inr i) → P.crossing L N i j = L.inv) ∧
      (P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inr j) < P.foot (.inr i) →
        P.crossing L N i j = N.hom) ∧
      (P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inr i) < P.foot (.inr j) →
        P.crossing L N i j = N.inv) ∧
      (P.foot (.inr i) < P.foot (.inl j) → P.crossing L N i j = (β_ F F).hom) ∧
      (P.foot (.inr j) < P.foot (.inl i) → P.crossing L N i j = (β_ F F).inv) := by
  have ha : (P.foot (.inl i) : ℕ) < P.foot (.inr i) := P.lt _
  have hb : (P.foot (.inl j) : ℕ) < P.foot (.inr j) := P.lt _
  unfold GluingPattern.crossing
  rw [dif_pos ⟨i.isLt, j.isLt⟩]
  simp only [Fin.lt_def, Fin.eta]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The crossings of two different handles of `P` let the unit pass on both sides when `L`
and `N` do (`U = β` always does). -/
theorem crossing_unit {n : ℕ} (P : GluingPattern n) (η : 𝟙_ C ⟶ F) (L N : F ⊗ F ≅ F ⊗ F)
    (hL1 : (η ▷ F) ≫ L.hom = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η))
    (hL2 : (F ◁ η) ≫ L.hom = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F))
    (hN1 : (η ▷ F) ≫ N.hom = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η))
    (hN2 : (F ◁ η) ≫ N.hom = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F)) (l i : ℕ) (hl : l < i)
    (hi : i < n) :
    (η ▷ F) ≫ P.crossing L N l i = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η) ∧
      (F ◁ η) ≫ P.crossing L N l i = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F) := by
  have inv : ∀ X : F ⊗ F ≅ F ⊗ F, (η ▷ F) ≫ X.hom = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η) →
      (F ◁ η) ≫ X.hom = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F) →
      (η ▷ F) ≫ X.inv = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η) ∧
        (F ◁ η) ≫ X.inv = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F) := fun X h1 h2 =>
    ⟨by rw [Iso.comp_inv_eq]; simp [h2], by rw [Iso.comp_inv_eq]; simp [h1]⟩
  have hβ1 : (η ▷ F) ≫ (β_ F F).hom = (λ_ F).hom ≫ (ρ_ F).inv ≫ (F ◁ η) := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  have hβ2 : (F ◁ η) ≫ (β_ F F).hom = (ρ_ F).hom ≫ (λ_ F).inv ≫ (η ▷ F) := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  rcases crossing_cases P L N l i (by omega) hi (by omega) with h | h | h | h | h | h <;> rw [h]
  exacts [⟨hL1, hL2⟩, inv L hL1 hL2, ⟨hN1, hN2⟩, inv N hN1 hN2, ⟨hβ1, hβ2⟩,
    inv (β_ F F) hβ1 hβ2]

/-- The restriction of the product of `a_P` to `F_A^{(j)} ⊗ F_A^{(i)}`, `i < j` (Definition 5.11):
`x` in the `j`-th copy times `y` in the `i`-th is the crossing `C` of `H_i, H_j` applied to
`x ⊗ y`, then the product of the `i`-th copy by the `j`-th. The copies `F_A → F_A^{⊗n}` put the unit
of `F_A` in every other factor; the unit passes `L`, `N` and `U = β`. -/
theorem algebraMul_incl_cross {n : ℕ} (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (i j : Fin n) (hij : i < j) :
    (tensorPowIncl A.one n j ⊗ₘ tensorPowIncl A.one n i) ≫ P.algebraMul A =
      P.crossing A.linkedCrossing A.nestedCrossing i j ≫ (tensorPowIncl A.one n i ⊗ₘ tensorPowIncl A.one n j) ≫
        P.algebraMul A := by
  obtain ⟨hL1, hL2⟩ := A.linkedCrossing_unit
  obtain ⟨hN1, hN2⟩ := A.nestedCrossing_unit
  exact tensorPowMul_incl_cross A.one (fun _ => A.mul) (P.crossing A.linkedCrossing A.nestedCrossing) n
    (fun _ _ => A.one_mul) (fun _ _ => A.mul_one)
    (fun l i hl hi => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
      l i hl hi).1)
    (fun l i hl hi => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
      l i hl hi).2)
    i j hij

/-- In `a_{T² ∖ D²}` a factor of the second copy times one of the first crosses by the linked
crossing `L` (the two handles of `(1, 3, 2, 4)` are linked, `P(1) < P(2)`). -/
theorem puncturedTorus_incl_cross (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    (tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ puncturedTorus.algebraMul A =
      A.linkedCrossing.hom ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        puncturedTorus.algebraMul A :=
  algebraMul_incl_cross puncturedTorus A 0 1 (by decide)

end AlgebraInclCross

section AlgebraAssoc

open GluingPattern MonObj

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit of `a_P` is a left and a right unit of its product, for every gluing pattern. -/
theorem algebraUnit_mul {n : ℕ} (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    P.algebraUnit A ▷ tensorPow A.X n ≫ P.algebraMul A = (λ_ _).hom ∧
      tensorPow A.X n ◁ P.algebraUnit A ≫ P.algebraMul A = (ρ_ _).hom := by
  obtain ⟨hL1, hL2⟩ := A.linkedCrossing_unit
  obtain ⟨hN1, hN2⟩ := A.nestedCrossing_unit
  exact ⟨unit_tensorPowMul A.one (fun _ => A.mul) _ n (fun _ _ => A.one_mul)
      (fun l i hl hi => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
        l i hl hi).1),
    tensorPowMul_unit A.one (fun _ => A.mul) _ n (fun _ _ => A.mul_one)
      (fun l i hl hi => (crossing_unit P A.one A.linkedCrossing A.nestedCrossing hL1 hL2 hN1 hN2
        l i hl hi).2)⟩

omit [BraidedCategory C] in
/-- A product carried to that of a monoid object by an isomorphism is associative. -/
theorem assoc_of_iso {X : C} (M : Mon C) (e : M.X ≅ X) (mul : X ⊗ X ⟶ X)
    (h : μ[M.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ mul) :
    mul ▷ X ≫ mul = (α_ _ _ _).hom ≫ X ◁ mul ≫ mul := by
  have hm : mul = (e.inv ⊗ₘ e.inv) ≫ μ[M.X] ≫ e.hom := by
    rw [h, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
      Category.id_comp]
  have := (MonObj.ofIso e).mul_assoc
  rwa [MonObj.ofIso_mul, ← hm] at this

/-- The product of `a_{D²} = 𝟙` is associative. -/
theorem null_algebraMul_assoc (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    null.algebraMul A ▷ tensorPow A.X 0 ≫ null.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X 0 ◁ null.algebraMul A ≫ null.algebraMul A :=
  assoc_of_iso (Mon.trivial C) (Iso.refl _) _ (by
    show (λ_ (𝟙_ C)).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp])

/-- The coend algebra `F_A` as a monoid object. -/
def coendMon (A : BraidedCategory.CoendAlgebra C) : Mon C where
  X := A.X
  mon :=
    { one := A.one
      mul := A.mul
      one_mul := A.one_mul
      mul_one := A.mul_one
      mul_assoc := A.mul_assoc }

/-- The product of `a_{Ann} = F_A` is associative. -/
theorem annulus_algebraMul_assoc (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    annulus.algebraMul A ▷ tensorPow A.X 1 ≫ annulus.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X 1 ◁ annulus.algebraMul A ≫ annulus.algebraMul A := by
  refine assoc_of_iso (coendMon A) (λ_ A.X).symm _ ?_
  have h := annulus_mul A
  show A.mul ≫ (λ_ A.X).inv = ((λ_ A.X).inv ⊗ₘ (λ_ A.X).inv) ≫ annulus.algebraMul A
  rw [h]
  show A.mul ≫ (λ_ A.X).inv =
    ((λ_ A.X).inv ⊗ₘ (λ_ A.X).inv) ≫ ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ A.mul ≫ (λ_ A.X).inv
  rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp]

/-- Associativity passes to disjoint unions: if the products of `a_P` and `a_Q` are associative,
so is that of `a_{P ⊔ Q}`, the braided tensor product of the two (Proposition 5.13). -/
theorem sum_algebraMul_assoc {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m)
    (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (hP : P.algebraMul A ▷ tensorPow A.X n ≫ P.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X n ◁ P.algebraMul A ≫ P.algebraMul A)
    (hQ : Q.algebraMul A ▷ tensorPow A.X m ≫ Q.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X m ◁ Q.algebraMul A ≫ Q.algebraMul A) :
    (P.sum Q).algebraMul A ▷ tensorPow A.X (n + m) ≫ (P.sum Q).algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X (n + m) ◁ (P.sum Q).algebraMul A ≫
        (P.sum Q).algebraMul A := by
  let MP : Mon C :=
    { X := tensorPow A.X n
      mon :=
        { one := P.algebraUnit A
          mul := P.algebraMul A
          one_mul := (algebraUnit_mul P A).1
          mul_one := (algebraUnit_mul P A).2
          mul_assoc := hP } }
  let MQ : Mon C :=
    { X := tensorPow A.X m
      mon :=
        { one := Q.algebraUnit A
          mul := Q.algebraMul A
          one_mul := (algebraUnit_mul Q A).1
          mul_one := (algebraUnit_mul Q A).2
          mul_assoc := hQ } }
  refine assoc_of_iso (MP ⊗ MQ) (tensorPowAdd A.X n m).symm _ ?_
  show (tensorμ _ _ _ _ ≫ (P.algebraMul A ⊗ₘ Q.algebraMul A)) ≫ (tensorPowAdd A.X n m).inv =
    ((tensorPowAdd A.X n m).inv ⊗ₘ (tensorPowAdd A.X n m).inv) ≫ (P.sum Q).algebraMul A
  rw [algebraMul_sum, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, tensorHom_id,
    id_whiskerRight, Category.id_comp, Category.assoc]

/-- Associativity of the product of `a_P` passes to the disjoint union of copies of
`P`. -/
theorem rep_algebraMul_assoc {n : ℕ} (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (hP : P.algebraMul A ▷ tensorPow A.X n ≫ P.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X n ◁ P.algebraMul A ≫ P.algebraMul A) :
    ∀ k, (P.rep k).algebraMul A ▷ tensorPow A.X (n * k) ≫ (P.rep k).algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X (n * k) ◁ (P.rep k).algebraMul A ≫ (P.rep k).algebraMul A
  | 0 => null_algebraMul_assoc A
  | k + 1 => sum_algebraMul_assoc (P.rep k) P A (rep_algebraMul_assoc P A hP k) hP

/-- The product of the algebra of the sphere with `r + 1` boundary circles, `r` annuli glued
side by side, is associative, for every `r`: the algebra is the `r`-fold braided tensor power of
`F_A`. -/
theorem annulus_rep_algebraMul_assoc (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (r : ℕ) :
    (annulus.rep r).algebraMul A ▷ tensorPow A.X (1 * r) ≫ (annulus.rep r).algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X (1 * r) ◁ (annulus.rep r).algebraMul A ≫
        (annulus.rep r).algebraMul A :=
  rep_algebraMul_assoc annulus A (annulus_algebraMul_assoc A) r

end AlgebraAssoc

section BraidLineValues

open CategoryTheory.EnrichedSanity BraidLine GluingPattern

/-- The object `1` of the braided line. -/
def lineOne : BraidLine := ⟨1⟩

/-- The automorphism of `1 ⊗ 1` in the braided line labelled `k`. -/
def lineAut (k : ℤ) : lineOne ⊗ lineOne ≅ lineOne ⊗ lineOne where
  hom := auto rfl k
  inv := auto rfl (-k)
  hom_inv_id := hom_ext (by
    rw [lab_comp, if_pos rfl]
    show k + -k = 0
    omega)
  inv_hom_id := hom_ext (by
    rw [lab_comp, if_pos rfl]
    show -k + k = 0
    omega)

/-- The pattern `P` of rank two with its two handles exchanged. -/
def exchange (P : GluingPattern 2) : GluingPattern 2 where
  toEquiv := (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)).trans P.foot
  lt' i := by
    have h := P.lt (Equiv.swap 0 1 i)
    simpa using h

/-- The pattern with two handles whose feet are `a < b < b' < a'`. -/
def posNested : GluingPattern 2 where
  toEquiv := puncturedTorus.foot.trans (Equiv.swap 2 3)
  lt' := by decide

/-- The pattern with two handles whose feet are `a < a' < b < b'`. -/
def posUnlinked : GluingPattern 2 where
  toEquiv := puncturedTorus.foot.trans (Equiv.swap 1 2)
  lt' := by decide

/-- The feet `(a, a', b, b')` of the six patterns with two handles. -/
theorem twoHandle_feet :
    (![puncturedTorus.foot (.inl 0), puncturedTorus.foot (.inr 0), puncturedTorus.foot (.inl 1),
        puncturedTorus.foot (.inr 1)] = ![0, 2, 1, 3]) ∧
      (![(exchange puncturedTorus).foot (.inl 0), (exchange puncturedTorus).foot (.inr 0),
        (exchange puncturedTorus).foot (.inl 1), (exchange puncturedTorus).foot (.inr 1)] =
          ![1, 3, 0, 2]) ∧
      (![posNested.foot (.inl 0), posNested.foot (.inr 0), posNested.foot (.inl 1),
        posNested.foot (.inr 1)] = ![0, 3, 1, 2]) ∧
      (![(exchange posNested).foot (.inl 0), (exchange posNested).foot (.inr 0),
        (exchange posNested).foot (.inl 1), (exchange posNested).foot (.inr 1)] =
          ![1, 2, 0, 3]) ∧
      (![posUnlinked.foot (.inl 0), posUnlinked.foot (.inr 0), posUnlinked.foot (.inl 1),
        posUnlinked.foot (.inr 1)] = ![0, 1, 2, 3]) ∧
      (![(exchange posUnlinked).foot (.inl 0), (exchange posUnlinked).foot (.inr 0),
        (exchange posUnlinked).foot (.inl 1), (exchange posUnlinked).foot (.inr 1)] =
          ![2, 3, 0, 1]) := by
  decide

/-- The six crossings of Definition 5.11, computed in the braided line with `L` labelled `5`, `N`
labelled `7` and the braiding of `1 ⊗ 1` labelled `1`: `L` for `a < b < a' < b'`, `L⁻¹` for
`b < a < b' < a'`, `N` for `a < b < b' < a'`, `N⁻¹` for `b < a < a' < b'`, `U` for
`a < a' < b < b'` and `U⁻¹` for `b < b' < a < a'`. -/
theorem crossing_values :
    lab (puncturedTorus.crossing (lineAut 5) (lineAut 7) 0 1) = 5 ∧
      lab ((exchange puncturedTorus).crossing (lineAut 5) (lineAut 7) 0 1) = -5 ∧
      lab (posNested.crossing (lineAut 5) (lineAut 7) 0 1) = 7 ∧
      lab ((exchange posNested).crossing (lineAut 5) (lineAut 7) 0 1) = -7 ∧
      lab (posUnlinked.crossing (lineAut 5) (lineAut 7) 0 1) = 1 ∧
      lab ((exchange posUnlinked).crossing (lineAut 5) (lineAut 7) 0 1) = -1 := by
  decide

/-- Read the other way round, a positively linked, nested or unlinked pair is negatively so; a
handle does not cross itself, and out of range the crossing is the identity. -/
theorem crossing_values_swap :
    lab (puncturedTorus.crossing (lineAut 5) (lineAut 7) 1 0) = -5 ∧
      lab (posNested.crossing (lineAut 5) (lineAut 7) 1 0) = -7 ∧
      lab (posUnlinked.crossing (lineAut 5) (lineAut 7) 1 0) = -1 ∧
      lab (puncturedTorus.crossing (lineAut 5) (lineAut 7) 0 0) = 0 ∧
      lab (puncturedTorus.crossing (lineAut 5) (lineAut 7) 0 2) = 0 := by
  decide

/-- In the genus-two pattern `(T² ∖ D²) ⊔ (T² ∖ D²)` the handles of each torus cross by `L` and
handles of different tori by `U`. -/
theorem crossing_values_ofGenus :
    lab ((ofGenus 2 0).crossing (lineAut 5) (lineAut 7) 0 1) = 5 ∧
      lab ((ofGenus 2 0).crossing (lineAut 5) (lineAut 7) 2 3) = 5 ∧
      lab ((ofGenus 2 0).crossing (lineAut 5) (lineAut 7) 0 2) = 1 ∧
      lab ((ofGenus 2 0).crossing (lineAut 5) (lineAut 7) 1 3) = 1 := by
  decide

/-- The object `0` of the braided line, its unit object. -/
def lineZero : BraidLine := ⟨0⟩

/-- The endomorphism of `0 ⊗ 0` in the braided line labelled `k`. -/
def zeroAut (k : ℤ) : lineZero ⊗ lineZero ⟶ lineZero ⊗ lineZero := auto rfl k

/-- The morphism `0 ⊗ 0 ⟶ 0` of the braided line labelled `k`. -/
def zeroMul (k : ℤ) : lineZero ⊗ lineZero ⟶ lineZero := auto rfl k

/-- The morphism `𝟙 ⟶ 0` of the braided line labelled `k`. -/
def zeroUnit (k : ℤ) : 𝟙_ BraidLine ⟶ lineZero := auto rfl k

/-- A factor of the copy `4` passes three copies by the crossings `c 0 4`, `c 1 4` and `c 2 4`:
with `c i j` labelled `10 ^ i * (j + 1)` the label is `5 + 50 + 500`. -/
theorem passAcross_label :
    lab (passAcross (fun i j => zeroAut (10 ^ i * (j + 1))) 4 3) = 555 := by
  decide

/-- The product of `F^{⊗3}` uses each product `m 0, m 1, m 2` once and each crossing `c i j`,
`i < j < 3`, once: with `m i` labelled `100 * (i + 1)` and `c i j` labelled `10 ^ i * (j + 1)`
the label is `600 + 2 + 3 + 30`. -/
theorem tensorPowMul_label :
    lab (tensorPowMul (fun i => zeroMul (100 * (i + 1)))
      (fun i j => zeroAut (10 ^ i * (j + 1))) 3) = 635 := by
  decide

/-- The unit of `F^{⊗3}` uses the unit of `F` three times. -/
theorem tensorPowUnit_label : lab (tensorPowUnit (zeroUnit 1) 3) = 3 := by
  decide

end BraidLineValues

section TwoHandles

open GluingPattern MonObj

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The six patterns with two handles, in the product of `a_P`: a factor of the second copy of
`F_A` times one of the first crosses by `L⁻¹` when the handles are negatively linked, by `N` and
`N⁻¹` when they are positively and negatively nested, and by the braiding `U` and its inverse
when they are positively and negatively unlinked (for the punctured torus, positively linked, by
`L`: `puncturedTorus_incl_cross`). -/
theorem twoHandle_incl_cross (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    ((tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫
        (exchange puncturedTorus).algebraMul A =
      A.linkedCrossing.inv ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        (exchange puncturedTorus).algebraMul A) ∧
    ((tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ posNested.algebraMul A =
      A.nestedCrossing.hom ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        posNested.algebraMul A) ∧
    ((tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ (exchange posNested).algebraMul A =
      A.nestedCrossing.inv ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        (exchange posNested).algebraMul A) ∧
    ((tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫ posUnlinked.algebraMul A =
      (β_ A.X A.X).hom ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        posUnlinked.algebraMul A) ∧
    ((tensorPowIncl A.one 2 1 ⊗ₘ tensorPowIncl A.one 2 0) ≫
        (exchange posUnlinked).algebraMul A =
      (β_ A.X A.X).inv ≫ (tensorPowIncl A.one 2 0 ⊗ₘ tensorPowIncl A.one 2 1) ≫
        (exchange posUnlinked).algebraMul A) :=
  ⟨algebraMul_incl_cross (exchange puncturedTorus) A 0 1 (by decide),
    algebraMul_incl_cross posNested A 0 1 (by decide),
    algebraMul_incl_cross (exchange posNested) A 0 1 (by decide),
    algebraMul_incl_cross posUnlinked A 0 1 (by decide),
    algebraMul_incl_cross (exchange posUnlinked) A 0 1 (by decide)⟩

/-- The algebra `a_P` as a monoid object: where the product of the pattern `P` is associative,
the object `F_A^{⊗n}` has a monoid structure whose product is `P.algebraMul A` and whose unit is
the unit of `F_A` in every factor (the unit laws hold for every pattern). -/
theorem exists_monObj_of_assoc {n : ℕ} (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (h : P.algebraMul A ▷ tensorPow A.X n ≫ P.algebraMul A =
      (α_ _ _ _).hom ≫ tensorPow A.X n ◁ P.algebraMul A ≫ P.algebraMul A) :
    ∃ a : MonObj (tensorPow A.X n), a.mul = P.algebraMul A ∧ a.one = tensorPowUnit A.one n :=
  ⟨{ one := P.algebraUnit A
     mul := P.algebraMul A
     one_mul := (algebraUnit_mul P A).1
     mul_one := (algebraUnit_mul P A).2
     mul_assoc := h }, rfl, rfl⟩

omit [BraidedCategory C] in
/-- A monoid structure on an object is determined by its product: there is at most one algebra
`a_P` on `F_A^{⊗n}` with the product of the pattern. -/
theorem monObj_eq_of_mul_eq {X : C} (a b : MonObj X) (hm : a.mul = b.mul) : a = b :=
  MonObj.ext a b hm

/-- The algebras of the disc, of the annulus and of the spheres with `r + 1` boundary circles are
monoid objects with the product of their patterns. -/
theorem exists_monObj_genus_zero (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] (r : ℕ) :
    (∃ a : MonObj (tensorPow A.X 0), a.mul = null.algebraMul A ∧ a.one = tensorPowUnit A.one 0) ∧
      (∃ a : MonObj (tensorPow A.X 1),
        a.mul = annulus.algebraMul A ∧ a.one = tensorPowUnit A.one 1) ∧
      ∃ a : MonObj (tensorPow A.X (1 * r)),
        a.mul = (annulus.rep r).algebraMul A ∧ a.one = tensorPowUnit A.one (1 * r) :=
  ⟨exists_monObj_of_assoc null A (null_algebraMul_assoc A),
    exists_monObj_of_assoc annulus A (annulus_algebraMul_assoc A),
    exists_monObj_of_assoc (annulus.rep r) A (annulus_rep_algebraMul_assoc A r)⟩

omit [BraidedCategory C] in
/-- A product carried to an associative product by an isomorphism is associative. -/
theorem assoc_of_conj {X Y : C} (e : Y ≅ X) (mul : X ⊗ X ⟶ X) (mul' : Y ⊗ Y ⟶ Y)
    (h : mul' ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ mul)
    (hm : mul ▷ X ≫ mul = (α_ X X X).hom ≫ X ◁ mul ≫ mul) :
    mul' ▷ Y ≫ mul' = (α_ Y Y Y).hom ≫ Y ◁ mul' ≫ mul' := by
  rw [← cancel_mono e.hom]
  have h1 : (mul' ▷ Y ≫ mul') ≫ e.hom = ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ mul ▷ X ≫ mul := by
    rw [Category.assoc, h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, h,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h2 : ((α_ Y Y Y).hom ≫ Y ◁ mul' ≫ mul') ≫ e.hom =
      ((e.hom ⊗ₘ e.hom) ⊗ₘ e.hom) ≫ (α_ X X X).hom ≫ X ◁ mul ≫ mul := by
    rw [Category.assoc, Category.assoc, h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, h, associator_naturality_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [h1, h2, hm]

/-- The product of the pair of pants `Ann ⊔ Ann` crosses `x₂` past `y₁` by the braiding:
`(x₁ x₂)(y₁ y₂) = (m ⊗ m)(x₁ ⊗ β(x₂ ⊗ y₁) ⊗ y₂)`. -/
theorem annulus_sum_algebraMul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    (annulus.sum annulus).algebraMul A ≫ ((λ_ A.X).hom ▷ A.X) =
      (((λ_ A.X).hom ▷ A.X) ⊗ₘ ((λ_ A.X).hom ▷ A.X)) ≫ (α_ _ _ _).hom ≫
        (A.X ◁ ((α_ _ _ _).inv ≫ ((β_ A.X A.X).hom ▷ A.X) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
          (A.mul ⊗ₘ A.mul) := by
  have hc : (annulus.sum annulus).crossing A.linkedCrossing A.nestedCrossing 0 1 =
      (β_ A.X A.X).hom := annulus_sum_mul _ _
  show ((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫ (((α_ _ _ _).inv ≫
    ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (annulus.sum annulus).crossing A.linkedCrossing A.nestedCrossing 0 1) ≫
        (α_ _ _ _).inv) ▷ _) ≫
        (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫
          ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
            ((λ_ _).hom ⊗ₘ A.mul)) ⊗ₘ A.mul)) ≫ _ = _
  rw [hc]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- For two nested handles, with feet `a < b < b' < a'`, the product of the pattern crosses
`x₂` past `y₁` by the nested crossing `N`:
`(x₁ x₂)(y₁ y₂) = (m ⊗ m)(x₁ ⊗ N(x₂ ⊗ y₁) ⊗ y₂)`. -/
theorem posNested_algebraMul (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    posNested.algebraMul A ≫ ((λ_ A.X).hom ▷ A.X) =
      (((λ_ A.X).hom ▷ A.X) ⊗ₘ ((λ_ A.X).hom ▷ A.X)) ≫ (α_ _ _ _).hom ≫
        (A.X ◁ ((α_ _ _ _).inv ≫ (A.nestedCrossing.hom ▷ A.X) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
          (A.mul ⊗ₘ A.mul) := by
  have hc : posNested.crossing A.linkedCrossing A.nestedCrossing 0 1 = A.nestedCrossing.hom := rfl
  show ((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫ (((α_ _ _ _).inv ≫
    ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ posNested.crossing A.linkedCrossing A.nestedCrossing 0 1) ≫
        (α_ _ _ _).inv) ▷ _) ≫
        (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫ (((α_ _ _ _).hom ≫ (_ ◁ ((α_ _ _ _).inv ≫
          ((((ρ_ _).hom ≫ (λ_ _).inv)) ▷ _) ≫ (α_ _ _ _).hom)) ≫ (α_ _ _ _).inv ≫
            ((λ_ _).hom ⊗ₘ A.mul)) ⊗ₘ A.mul)) ≫ _ = _
  rw [hc]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

end TwoHandles

section CrossedSets

open GluingPattern MonObj CategoryTheory.CrossedRel CoendAlgebraSanity

variable (G : Type) [Group G]

/-- The punctured torus, whose two handles are linked, in a braided category that is not
symmetric: for the crossed sets of a group `G`, with the coend algebra of pairs `(s, c)` of
elements of `G`, the product of `a_{T² ∖ D²}`, with the linked crossing, is associative. -/
theorem crossed_puncturedTorus_assoc :
    puncturedTorus.algebraMul (coendAlgebraCrossed G) ▷ tensorPow (coendAlgebraCrossed G).X 2 ≫
        puncturedTorus.algebraMul (coendAlgebraCrossed G) =
      (α_ _ _ _).hom ≫ tensorPow (coendAlgebraCrossed G).X 2 ◁
        puncturedTorus.algebraMul (coendAlgebraCrossed G) ≫
          puncturedTorus.algebraMul (coendAlgebraCrossed G) :=
  assoc_of_conj (whiskerRightIso (λ_ (coend G)) (coend G))
    (pairMul (coendAlgebraCrossed G).linkedCrossing.hom) _
    (puncturedTorus_mul (coendAlgebraCrossed G))
    (pairMul_assoc
      (rel_of_isLinkedCrossing (coendAlgebraCrossed G).ι_linkedCrossing_hom))

/-- Two nested handles, with feet `a < b < b' < a'`, in a braided category that is not
symmetric: for the crossed sets of a group `G`, with the coend algebra of pairs `(s, c)` of
elements of `G`, the product of the pattern, with the nested crossing, is associative. -/
theorem crossed_posNested_assoc :
    posNested.algebraMul (coendAlgebraCrossed G) ▷ tensorPow (coendAlgebraCrossed G).X 2 ≫
        posNested.algebraMul (coendAlgebraCrossed G) =
      (α_ _ _ _).hom ≫ tensorPow (coendAlgebraCrossed G).X 2 ◁
        posNested.algebraMul (coendAlgebraCrossed G) ≫
          posNested.algebraMul (coendAlgebraCrossed G) :=
  assoc_of_conj (whiskerRightIso (λ_ (coend G)) (coend G))
    (pairMul (coendAlgebraCrossed G).nestedCrossing.hom) _
    (posNested_algebraMul (coendAlgebraCrossed G))
    (pairMul_assoc_of_isPointCrossing isPointCrossing_nestedPt
      (rel_of_isNestedCrossing (coendAlgebraCrossed G).ι_nestedCrossing_hom))

/-- For the crossed sets of a group, the algebras of the punctured torus and of two nested
handles are monoid objects on `F ⊗ F` with the products of their patterns. -/
theorem crossed_exists_monObj :
    (∃ a : MonObj (tensorPow (coendAlgebraCrossed G).X 2),
        a.mul = puncturedTorus.algebraMul (coendAlgebraCrossed G) ∧
          a.one = tensorPowUnit (coendAlgebraCrossed G).one 2) ∧
      ∃ a : MonObj (tensorPow (coendAlgebraCrossed G).X 2),
        a.mul = posNested.algebraMul (coendAlgebraCrossed G) ∧
          a.one = tensorPowUnit (coendAlgebraCrossed G).one 2 :=
  ⟨exists_monObj_of_assoc _ _ (crossed_puncturedTorus_assoc G),
    exists_monObj_of_assoc _ _ (crossed_posNested_assoc G)⟩

/-- The pattern matters: for the crossed sets of the symmetric group `S₃` the product of the
pattern of the punctured torus, whose handles are linked, is not that of the pair of pants
`Ann ⊔ Ann`, whose handles are unlinked: the linked crossing is not the braiding. -/
theorem crossed_puncturedTorus_algebraMul_ne :
    puncturedTorus.algebraMul (coendAlgebraCrossed (Equiv.Perm (Fin 3))) ≠
      (annulus.sum annulus).algebraMul (coendAlgebraCrossed (Equiv.Perm (Fin 3))) := fun h => by
  have h₁ := puncturedTorus_mul (coendAlgebraCrossed (Equiv.Perm (Fin 3)))
  have h₂ := annulus_sum_algebraMul (coendAlgebraCrossed (Equiv.Perm (Fin 3)))
  rw [h] at h₁
  have h₃ : pairMul (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom =
      pairMul (β_ (coend (Equiv.Perm (Fin 3))) (coend (Equiv.Perm (Fin 3)))).hom :=
    (cancel_epi (((λ_ (coend (Equiv.Perm (Fin 3)))).hom ▷ coend (Equiv.Perm (Fin 3))) ⊗ₘ
      ((λ_ (coend (Equiv.Perm (Fin 3)))).hom ▷ coend (Equiv.Perm (Fin 3))))).1
      (h₁.symm.trans h₂)
  have h₄ : CrossedRel.Hom.rel
      (pairMul (coendAlgebraCrossed (Equiv.Perm (Fin 3))).linkedCrossing.hom)
      (((⟨1, 1⟩, ⟨1, 1⟩), (⟨Equiv.swap 1 2, 1⟩, ⟨1, Equiv.swap 1 2⟩)) :
        (CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) ×
          (CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))))
      (torusPt (⟨1, 1⟩, ⟨1, 1⟩) (⟨Equiv.swap 1 2, 1⟩, ⟨1, Equiv.swap 1 2⟩)) :=
    (rel_pairMul_linked (rel_of_isLinkedCrossing
      (coendAlgebraCrossed (Equiv.Perm (Fin 3))).ι_linkedCrossing_hom) _ _ _).2
      ⟨by decide +kernel, rfl⟩
  rw [h₃] at h₄
  exact absurd ((rel_pairMul (fun p₁ p₂ q => rel_braiding_coend p₁ p₂ q) _ _ _).1 h₄).1
    (by decide +kernel)

end CrossedSets

section TensorPow

open GluingPattern CategoryTheory.EnrichedSanity

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The first tensor powers: `F^{⊗0} = 𝟙`, `F^{⊗1} = 𝟙 ⊗ F`, `F^{⊗2} = (𝟙 ⊗ F) ⊗ F` and
`F^{⊗3} = ((𝟙 ⊗ F) ⊗ F) ⊗ F`. -/
theorem tensorPow_values (F : C) :
    tensorPow F 0 = 𝟙_ C ∧ tensorPow F 1 = 𝟙_ C ⊗ F ∧ tensorPow F 2 = (𝟙_ C ⊗ F) ⊗ F ∧
      tensorPow F 3 = ((𝟙_ C ⊗ F) ⊗ F) ⊗ F :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the braided line, where the tensor product adds integers, the `k`-th tensor power of the
object `a` is `k a`. -/
theorem tensorPow_line (a : ℤ) : ∀ k : ℕ, (tensorPow (⟨a⟩ : BraidLine) k).val = k * a
  | 0 => by
    show (0 : ℤ) = ((0 : ℕ) : ℤ) * a
    rw [Nat.cast_zero, zero_mul]
  | k + 1 => by
    show (tensorPow (⟨a⟩ : BraidLine) k).val + a = ((k + 1 : ℕ) : ℤ) * a
    rw [tensorPow_line a k]
    push_cast
    ring

/-- The first power is the object itself, up to the unitor, and the powers of the unit object
are the unit object. -/
theorem nonempty_tensorPow_iso (F : C) (k : ℕ) :
    Nonempty (tensorPow F 1 ≅ F) ∧ Nonempty (tensorPow (𝟙_ C) k ≅ 𝟙_ C) := by
  refine ⟨⟨λ_ F⟩, ?_⟩
  induction k with
  | zero => exact ⟨Iso.refl _⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerRightIso e (𝟙_ C) ≪≫ λ_ _⟩

/-- The powers add up: `F^{⊗(n+k)} ≅ F^{⊗n} ⊗ F^{⊗k}`. -/
theorem nonempty_tensorPow_add_iso (F : C) (n k : ℕ) :
    Nonempty (tensorPow F (n + k) ≅ tensorPow F n ⊗ tensorPow F k) :=
  ⟨tensorPowAdd F n k⟩

/-- The bracketing is to the left: in the free monoidal category on one object `x`, where
objects are bracketed words, the square of `x` is `(𝟙 ⊗ x) ⊗ x` and not `x ⊗ (x ⊗ 𝟙)`. -/
theorem tensorPow_free :
    tensorPow (FreeMonoidalCategory.of ()) 2 =
        (FreeMonoidalCategory.unit.tensor (.of ())).tensor (.of ()) ∧
      tensorPow (FreeMonoidalCategory.of ()) 2 ≠
        (FreeMonoidalCategory.of ()).tensor ((FreeMonoidalCategory.of ()).tensor .unit) :=
  ⟨rfl, fun h => by
    have h' : (FreeMonoidalCategory.unit.tensor (.of ())).tensor (.of ()) =
        (FreeMonoidalCategory.of ()).tensor ((FreeMonoidalCategory.of ()).tensor .unit) := h
    injection h' with h₁ h₂
    injection h₁⟩

end TensorPow

/-- Every integer, negative ones included, is a coil. -/
theorem coiling_surjective (k : ℤ) : ∃ Q : CoiledGluingPattern 1, Q.coiling 0 = k :=
  ⟨CoiledGluingPattern.annulus k, rfl⟩

/-- `handlePosition` is symmetric in the two handles. -/
theorem handlePosition_comm {n : ℕ} (P : GluingPattern n) (i j : Fin n) :
    P.handlePosition i j = P.handlePosition j i := by
  unfold GluingPattern.handlePosition
  rcases lt_trichotomy (P.foot (.inl i)) (P.foot (.inl j)) with h | h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte]
  · obtain rfl : i = j := Sum.inl_injective (P.foot.injective h)
    rfl
  · simp only [h, not_lt_of_gt h, ↓reduceIte]

/-- At `i = j`, outside Definition 5.7, `handlePosition` takes the junk value `linked`. -/
theorem handlePosition_self {n : ℕ} (P : GluingPattern n) (i : Fin n) :
    P.handlePosition i i = .linked := by
  unfold GluingPattern.handlePosition
  simp only [lt_irrefl, not_lt_of_gt (P.lt i), ↓reduceIte]

/-- At `i = j` the crossing is the identity: a handle is in none of the six positions with
itself. -/
theorem crossing_self {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {F : C}
    {n : ℕ} (P : GluingPattern n) (L N : F ⊗ F ≅ F ⊗ F) (i : ℕ) :
    P.crossing L N i i = 𝟙 _ := by
  unfold GluingPattern.crossing
  split_ifs with h
  · have h' := not_lt_of_gt (P.lt ⟨i, h.1⟩)
    simp only [lt_irrefl, h', false_and, and_false, ↓reduceIte]
  · rfl

/-- Off `i, j < n` the crossing takes the junk value `𝟙`. -/
theorem crossing_out {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] {F : C}
    {n : ℕ} (P : GluingPattern n) (L N : F ⊗ F ≅ F ⊗ F) (i j : ℕ) (hj : n ≤ j) :
    P.crossing L N i j = 𝟙 _ := by
  unfold GluingPattern.crossing
  rw [dif_neg (fun h => absurd h.2 (not_lt.mpr hj))]

section FieldGoal

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [LeftRigidCategory C]

/-- `τ_m` followed by `β_{m,F}` is the monodromy of the leg `ᘁX` around `m` alone: the two legs
cross `m` oppositely. -/
theorem fieldGoal_comp_braiding (c : Limits.Cowedge (leftDualBifunctor C)) (m : C)
    (τ : c.pt ⊗ m ⟶ m ⊗ c.pt)
    (h : DualCowedge.IsFieldGoalTransform c m τ) (X : C) :
    (c.π X ▷ m) ≫ τ ≫ (β_ m c.pt).hom = (α_ X (ᘁX) m).hom ≫
      (X ◁ ((β_ (ᘁX) m).hom ≫ (β_ m (ᘁX)).hom)) ≫ (α_ X (ᘁX) m).inv ≫ (c.π X ▷ m) := by
  rw [reassoc_of% (h X)]
  suffices H : ∀ l : X ⊗ (ᘁX) ⟶ c.pt, ((α_ X (ᘁX) m).hom ≫ X ◁ (β_ (ᘁX) m).hom ≫
      (α_ X m (ᘁX)).inv ≫ (β_ m X).inv ▷ (ᘁX) ≫ (α_ m X (ᘁX)).hom ≫ m ◁ l) ≫
        (β_ m c.pt).hom = (α_ X (ᘁX) m).hom ≫ (X ◁ ((β_ (ᘁX) m).hom ≫ (β_ m (ᘁX)).hom)) ≫
          (α_ X (ᘁX) m).inv ≫ l ▷ m from H (c.π X)
  intro l
  simp only [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom,
    Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp]

/-- For the trivial module `𝟙`, the field goal transform is `ρ ≫ λ⁻¹`. -/
theorem fieldGoal_unit (c : Limits.Cowedge (leftDualBifunctor C)) :
    DualCowedge.IsFieldGoalTransform c (𝟙_ C) ((ρ_ c.pt).hom ≫ (λ_ c.pt).inv) := by
  intro X
  simp only [braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  monoidal

/-- A field goal transform is unique when the whiskered legs `c.π X ▷ m` are jointly
epimorphic (as for a coend preserved by `- ⊗ m`). -/
theorem fieldGoal_unique (c : Limits.Cowedge (leftDualBifunctor C)) (m : C)
    {τ τ' : c.pt ⊗ m ⟶ m ⊗ c.pt}
    (h : DualCowedge.IsFieldGoalTransform c m τ) (h' : DualCowedge.IsFieldGoalTransform c m τ')
    (hepi : ∀ f g : c.pt ⊗ m ⟶ m ⊗ c.pt, (∀ X : C, (c.π X ▷ m) ≫ f = (c.π X ▷ m) ≫ g) →
      f = g) :
    τ = τ' :=
  hepi τ τ' fun X => (h X).trans (h' X).symm

end FieldGoal

/-- In a symmetric category the two crossings agree, and the symmetry `β_{F,m}` is a field goal
transform. -/
theorem fieldGoal_symmetric {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    [LeftRigidCategory C] (c : Limits.Cowedge (leftDualBifunctor C)) (m : C) :
    DualCowedge.IsFieldGoalTransform c m (β_ c.pt m).hom := by
  intro X
  erw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  repeat erw [Category.assoc]
  rfl

/-- Each position of two handles occurs: the handles of the punctured torus `(1, 3, 2, 4)` are
linked, those of `(1, 4, 2, 3)` nested and those of `(1, 2, 3, 4)` unlinked. -/
theorem handlePosition_surjective (x : GluingPattern.HandlePosition) :
    ∃ P : GluingPattern 2, P.handlePosition 0 1 = x := by
  cases x
  · exact ⟨GluingPattern.puncturedTorus, by decide⟩
  · exact ⟨posNested, by decide⟩
  · exact ⟨posUnlinked, by decide⟩

end GluingPatternSanity
