/-
Data of a modular object with every relation of an anomaly-free modular object but the second
hexagon.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.HexagonWitness.Cells
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.HexagonWitness.Graded
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.BordismPresentation.DeligneUnit.Structure

/-!
# The second hexagon does not follow from the other relations

On the graded vector spaces of `HexagonWitness.category` the simple objects have dimension `1`
and the positive Gauss sum is `8`, so a bubble with scalars `a`, `b` on its sides acts on the
simple object of degree `l` by a multiple of `∑ a g * b (g⁻¹ * l)`.  The signs `u g` of
`HexagonWitness.evenTwist` sum to `8`, and those of `u g / u (g⁻¹ * l)` to `0` for `l ≠ 1`, so
Modularity and Anomaly-freeness hold for that twist.

* `HexagonWitness.bubbleSum_out`: the bubble sums as sums over the degrees.
* `HexagonWitness.exists_laws_and_not_hexagonLaw'`: in a symmetric monoidal bicategory there are
  data of a modular object with all the relations of an anomaly-free modular object except the
  second hexagon, which they fail.
-/

open CategoryTheory MonoidalCategory Module

namespace BordismPresentation

namespace HexagonWitness

open TensorCat groupCohomology RibbonWeights FinSemisimpleLinCat DeligneSymMonBicat
  ModularObjectOfCategory

/-- The sign `(-1)^t` as an integer. -/
def intSign (t : ZMod 2) : ℤ := if t = 0 then 1 else -1

/-- The sign of a residue read in the complex numbers. -/
theorem coe_zsign (t : ZMod 2) : ((VecG.zsign ℂ t : ℂˣ) : ℂ) = (intSign t : ℂ) := by
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) t with rfl | rfl <;>
    simp [VecG.zsign_zero, VecG.zsign_one, intSign]

/-- The sum of the signs of the form. -/
theorem sum_intSign_form : ∑ x : Degree, intSign (form x x) = 8 := by decide +kernel

/-- The sum of the signs of the form and the cubic. -/
theorem sum_intSign_even : ∑ x : Degree, intSign (form x x + cubic x) = 8 := by decide +kernel

/-- The signs of the twist are orthogonal to their translates. -/
theorem sum_intSign_even_translate : ∀ l : Degree, l ≠ 0 → ∑ x : Degree,
    intSign (form x x + cubic x) * intSign (form (x + l) (x + l) + cubic (x + l)) = 0 := by
  decide +kernel

/-- The sum of the signs of the twist. -/
theorem sum_evenSign : ∑ g : Multiplicative Degree, (evenSign g : ℂ) = 8 := by
  rw [Fintype.sum_equiv Multiplicative.toAdd (fun g => (evenSign g : ℂ))
    (fun x => (intSign (form x x + cubic x) : ℂ)) fun g => coe_zsign _, ← Int.cast_sum,
    sum_intSign_even]
  norm_num

/-- The correlation of the signs of the twist is concentrated at the degree zero. -/
theorem sum_evenSign_mul_inv (l : Multiplicative Degree) :
    ∑ g : Multiplicative Degree, (evenSign g : ℂ) * (evenSign (g⁻¹ * l) : ℂ)⁻¹ =
      if l = 1 then 64 else 0 := by
  have hneg : ∀ x : Degree, -x = x := fun x => eq_of_add_eq_zero (add_neg_cancel x)
  have hinv : ∀ t : ZMod 2, (intSign t : ℂ)⁻¹ = intSign t := fun t => by
    unfold intSign; split_ifs <;> norm_num
  rw [Fintype.sum_equiv Multiplicative.toAdd
    (fun g => (evenSign g : ℂ) * (evenSign (g⁻¹ * l) : ℂ)⁻¹)
    (fun x => ((intSign (form x x + cubic x) *
      intSign (form (x + l.toAdd) (x + l.toAdd) + cubic (x + l.toAdd)) : ℤ) : ℂ)) fun g => by
        rw [evenSign, evenSign, coe_zsign, coe_zsign, hinv, toAdd_mul, toAdd_inv, hneg,
          Int.cast_mul],
    ← Int.cast_sum]
  split_ifs with hl
  · subst hl
    rw [show ∑ x : Degree, intSign (form x x + cubic x) *
      intSign (form (x + Multiplicative.toAdd 1) (x + Multiplicative.toAdd 1) +
        cubic (x + Multiplicative.toAdd 1)) = 64 by decide +kernel]
    norm_num
  · rw [sum_intSign_even_translate _ fun h => hl (Multiplicative.toAdd.injective h),
      Int.cast_zero]

/-- The class of the simple object of a degree. -/
noncomputable abbrev classOf : Multiplicative Degree ≃ TensorCat.SimpleClass Graded :=
  VecG.simpleClassEquiv ℂ _

/-- The representative of a class is the line of its degree. -/
theorem nonempty_out_iso (g : Multiplicative Degree) :
    Nonempty ((classOf g).out ≅ (VecG.single ℂ _ g : Graded)) :=
  VecG.nonempty_out_simpleClassEquiv_iso ℂ _ g

/-- The twist acts on the simple object of a degree by its sign. -/
theorem twistScalar_evenTwist (g : Multiplicative Degree) :
    twistScalar ℂ evenTwist (classOf g).out = evenSign g := by
  obtain ⟨e⟩ := nonempty_out_iso g
  rw [twistScalar_eq_of_iso ℂ evenTwist e, twistScalar]
  have h : evenTwist.hom.app (VecG.single ℂ _ g : Graded) =
      (evenSign g : ℂ) • 𝟙 (VecG.single ℂ _ g : Graded) := by
    rw [evenTwist_app]
    refine VecG.hom_ext fun i j => ?_
    cases i; cases j
    rw [VecG.mat_mono_apply, VecG.mat_smul_id_single, if_pos rfl]
  rw [h, endScalar_smul_id ℂ (VecG.id_single_ne_zero g)]

/-- The multiplicity of a degree in the product of two others. -/
theorem finrank_tensor_out (g h l : Multiplicative Degree) :
    finrank ℂ ((classOf g).out ⊗ (classOf h).out ⟶ (classOf l).out) =
      if g * h = l then 1 else 0 := by
  obtain ⟨a⟩ := nonempty_out_iso g
  obtain ⟨b⟩ := nonempty_out_iso h
  obtain ⟨c⟩ := nonempty_out_iso l
  obtain ⟨m⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle cocycle) g h
  rw [(Linear.homCongr ℂ (tensorIso a b ≪≫ m) c).finrank_eq, VecG.finrank_single_hom_single]

/-- The morphisms from a simple object to the unit object. -/
theorem finrank_out_unit (g : Multiplicative Degree) :
    finrank ℂ ((classOf g).out ⟶ 𝟙_ Graded) = if g = 1 then 1 else 0 := by
  obtain ⟨a⟩ := nonempty_out_iso g
  obtain ⟨b⟩ := VecG.nonempty_unit_iso_single (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle cocycle)
  rw [(Linear.homCongr ℂ a b).finrank_eq, VecG.finrank_single_hom_single]

section Factor

variable [Fintype (UnitFactor Graded)] (ν : UnitFactor Graded → ℂ) (hν : ∀ s, ν s = 8)

omit [Fintype (UnitFactor Graded)] in
/-- The positive Gauss sum of the factor is `8`. -/
theorem gaussSum_factor (s : UnitFactor Graded) :
    s.gaussSum ℂ (VecG.twist cocycle) 1 = 8 := by
  rw [s.gaussSum_eq_gaussSum ℂ (VecG.isPremodular_twist cocycle), VecG.gaussSum_twist,
    Fintype.sum_equiv Multiplicative.toAdd
      (fun g => ((cocycle.1.2 g g : ℂˣ) : ℂ) ^ ((1 : ℤˣ) : ℤ))
      (fun x => (intSign (form x x) : ℂ)) fun g => by
        rw [Units.val_one, zpow_one, cocycle, VecG.signCocycle_braid, coe_zsign],
    ← Int.cast_sum, sum_intSign_form]
  norm_num

include hν in
/-- Every simple object has weight `1/8`. -/
theorem weight_classOf (g : Multiplicative Degree) :
    weight ℂ (VecG.twist cocycle) ν (classOf g).out = 8⁻¹ := by
  have := (VecG.isPremodular_twist cocycle).1
  have := IsFusion.simple_unit ℂ Graded
  let _ := UnitFactor.uniqueOfSimpleUnit (C := Graded)
  change ∑ s : UnitFactor Graded, (ν s)⁻¹ *
    s.scalar ℂ (ribbonDim (VecG.twist cocycle) (classOf g).out) = _
  rw [Fintype.sum_unique, hν, UnitFactor.scalar_eq_endScalar]
  change (8 : ℂ)⁻¹ * ribbonScalarDim ℂ (VecG.twist cocycle) (classOf g).out = _
  rw [VecG.ribbonScalarDim_twist_out, mul_one]

variable [Fintype (TensorCat.SimpleClass Graded)]

include hν in
/-- A bubble sum is a convolution over the degrees. -/
theorem bubbleSum_out (a b : TensorCat.SimpleClass Graded → ℂ) (l : Multiplicative Degree) :
    bubbleSum ℂ (VecG.twist cocycle) ν a b (classOf l) =
      64⁻¹ * ∑ g : Multiplicative Degree, a (classOf g) * b (classOf (g⁻¹ * l)) := by
  rw [bubbleSum, Finset.mul_sum, ← classOf.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← classOf.sum_comp, Finset.sum_eq_single (g⁻¹ * l)]
  · rw [weight_classOf ν hν, weight_classOf ν hν, finrank_tensor_out,
      if_pos (mul_inv_cancel_left g l)]
    push_cast
    ring
  · intro h _ hh
    rw [finrank_tensor_out, if_neg fun e => hh (by rw [← e, inv_mul_cancel_left]),
      Nat.cast_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Factor

/-- There are data of a modular object which satisfy each relation of an anomaly-free modular
object other than the second hexagon, and not that one. -/
theorem exists_laws_and_not_hexagonLaw' :
    ∃ (N : Bicategory.SymMonBicat.{1, 1, 2}) (D : Bicategory.ModularObjectData N),
      Bicategory.Pseudomonoid.PentagonLaw N.monoidal.pentagonator D.mul D.assoc ∧
      Bicategory.Pseudomonoid.TriangleLaw N.monoidal.twoUnitors D.mul D.unit D.assoc D.leftUnit
        D.rightUnit ∧
      Bicategory.BalancedPseudomonoid.HexagonLaw N.symmetric.hexagonators D.mul D.assoc D.braid ∧
      Bicategory.BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist ∧
      Bicategory.whiskerLeft D.unit D.twist.hom = 𝟙 _ ∧ D.RigidityLaw ∧ D.RibbonLaw ∧
      D.BiadjointLaw ∧ D.PivotalityLaw ∧ D.ModularityLaw ∧ D.anomaly = 𝟙 _ ∧
      ¬ Bicategory.BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc
        D.braid := by
  obtain ⟨V⟩ := DeligneUnit.nonempty_structure (k := ℂ)
  let A := ofModularCat category
  let _ : MonoidalCategory A.carrier := category.monoidalCategory
  let _ : BraidedCategory A.carrier := category.braidedCategory
  let _ : RightRigidCategory A.carrier := category.rightRigidCategory
  have := category.isMultifusion
  have : IsMultifusion ℂ A.carrier := category.isMultifusion
  have : MonoidalPreadditive A.carrier :=
    IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := category.carrier)
  have : MonoidalLinear ℂ A.carrier :=
    IsMultitensor.monoidalLinear (k := ℂ) (C := category.carrier)
  have : IsLocallyFinite ℂ A.carrier := inferInstanceAs (IsLocallyFinite ℂ Graded)
  have := IsLocallyFinite.hasKernels ℂ A.carrier
  let θ : 𝟭 A.carrier ≅ 𝟭 A.carrier := VecG.twist cocycle
  obtain ⟨-, hθ, hsimples⟩ := (show TensorCat.IsMultimodular ℂ θ from category.isMultimodular)
  have := SimpleClass.finite_of_isFiniteAbelian ℂ A.carrier
  let fC := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have := UnitFactor.finite (C := A.carrier) (exists_bicone_simple ℂ _)
  let fU := Fintype.ofFinite (UnitFactor A.carrier)
  let _ : Fintype (UnitFactor Graded) := fU
  let _ : Fintype (TensorCat.SimpleClass Graded) := fC
  let ν : UnitFactor A.carrier → ℂ := fun s => s.gaussSum ℂ θ 1
  have hν8 : ∀ s, ν s = 8 := fun s => gaussSum_factor s
  have hs : ∀ s : UnitFactor A.carrier, ∃ _ : Finite s.simples,
      (s.sMatrix ℂ θ).Nondegenerate := fun s => (hsimples s).2
  have hν : ∀ s : UnitFactor A.carrier, ν s ^ 2 = FactorScalars.globalDim ℂ θ s := fun s => by
    rw [← FactorScalars.gauss_mul_gauss ℂ θ s hθ (hs s), sq]
    exact congrArg (ν s * ·) (isAnomalyFree_category.2 s)
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, ⟨adjm⟩⟩ := exists_rightAdjoint K.m
  obtain ⟨cap, ⟨adje⟩⟩ := exists_rightAdjoint K.e
  obtain ⟨tA, htA⟩ := RibbonWeights.exists_trace (k := ℂ) (C := A.carrier) θ ν hθ hs hν
  obtain ⟨t₂, ht₂⟩ := LinearTrace.exists_product V.box tA tA
  obtain ⟨t₁, ht₁⟩ := LinearTrace.exists_unit V
  obtain ⟨c, hc⟩ := ExchangeCell.exists_cell K exchange exchange_naturality
  have hR : (data K θ adjm adje tA t₂ t₁).IsRibbon :=
    isRibbon_of_laws K.pentagonLaw K.triangleLaw K.hexagonLaw K.hexagonLaw'
      (K.balanceLaw (twistCell θ) fun x y => hθ.1 x y)
      (K.twistUnitLaw (twistCell θ) fun x y => hθ.1 x y)
      (rigidityLaw K θ adjm adje tA t₂ t₁ hθ.1 (normalisedScalar ℂ ν) htA ht₂)
      (ribbonLaw K θ adjm adje tA t₂ t₁ hθ)
      (biadjointLaw K θ adjm adje tA t₂ t₁)
      (pivotalityLaw K adjm adje tA t₂ t₁ hθ hs ν hν htA ht₂ ht₁)
  let cl : Multiplicative Degree ≃ TensorCat.SimpleClass A.carrier := classOf
  let u : TensorCat.SimpleClass A.carrier → ℂ := fun i => twistScalar ℂ evenTwist i.out
  have hu : ∀ g, u (cl g) = evenSign g := twistScalar_evenTwist
  have hsum : ∀ (a b : TensorCat.SimpleClass A.carrier → ℂ) (g : Multiplicative Degree),
      bubbleSum ℂ θ ν a b (cl g) = 64⁻¹ * ∑ h, a (cl h) * b (cl (h⁻¹ * g)) :=
    fun a b g => bubbleSum_out ν hν8 a b g
  have hw : weight ℂ θ ν (cl 1).out = 8⁻¹ := weight_classOf ν hν8 1
  have hfin : ∀ g, finrank ℂ ((cl g).out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) =
      if g = 1 then 1 else 0 := finrank_out_unit
  have hbubble := tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂
  obtain ⟨e₁, e₂⟩ := cellScalar_twistCell (k := ℂ) (A := A) evenTwist
  have key : ∀ l : TensorCat.SimpleClass A.carrier,
      bubbleSum ℂ θ ν u (fun i => (u i)⁻¹) l =
        (finrank ℂ (l.out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) : ℂ) := by
    intro l
    obtain ⟨g, rfl⟩ := cl.surjective l
    rw [hsum, hfin]
    simp only [hu]
    rw [sum_evenSign_mul_inv]
    split_ifs <;> norm_num
  refine ⟨V.toSymMonBicat, { data K evenTwist adjm adje tA t₂ t₁ with braid := c },
    (pentagonLaw_of_isRibbon hR :), (triangleLaw_of_isRibbon hR :),
    ExchangeCell.hexagonLaw K exchange exchange_naturality hc exchange_hexagon,
    ExchangeCell.balanceLaw K exchange exchange_naturality hc evenTwist evenTwist_tensor,
    ExchangeCell.twistUnitLaw K evenTwist evenTwist_unit, (rigidityLaw_of_isRibbon hR :),
    ribbonLaw_of_comp_whiskerRight K evenTwist adjm adje tA t₂ t₁
      fun q => comp_evenTwist_whiskerRight q,
    (biadjointLaw_of_isRibbon hR :), (pivotalityLaw_of_isRibbon hR :), ⟨?_, ?_⟩, ?_,
    fun h => ?_⟩
  · change bubbleCell K adjm tA t₂ (twistCell (A := A) evenTwist).hom
      (twistCell (A := A) evenTwist).inv = unitLoop K adje tA t₁
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [hbubble, e₁, e₂, tr_unitLoop K adje tA t₁ ht₁]
    exact key l
  · change bubbleCell K adjm tA t₂ (twistCell (A := A) evenTwist).inv
      (twistCell (A := A) evenTwist).hom = unitLoop K adje tA t₁
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [hbubble, bubbleSum_comm, e₁, e₂, tr_unitLoop K adje tA t₁ ht₁]
    exact key l
  · refine anomaly_eq_id_of_app_unit K (θ := evenTwist) adjm adje tA t₂ t₁ ?_
    let w := bubbleCell K adjm tA t₂ (twistCell (A := A) evenTwist).hom (𝟙 (𝟙 A))
    have hone : cellScalar (A := A) (𝟙 (𝟙 A)) =
        fun _ : TensorCat.SimpleClass A.carrier => (1 : ℂ) :=
      funext fun i => endScalar_id ℂ (SimpleClass.id_out_ne_zero i)
    have h1 : cellScalar w (cl 1) = 1 := by
      have h := (tr_app_out tA ν htA w (cl 1)).symm.trans (hbubble _ _ (cl 1))
      rw [e₁, hone, hsum, hw] at h
      simp only [mul_one] at h
      replace h : cellScalar w (cl 1) * 8⁻¹ = 64⁻¹ * ∑ g, u (cl g) := h
      simp only [hu, sum_evenSign] at h
      linear_combination (8 : ℂ) * h
    let e : (cl 1).out ≅ MonoidalCategoryStruct.tensorUnit A.carrier :=
      (nonempty_out_iso 1).some ≪≫ (VecG.nonempty_unit_iso_single.some).symm
    have hn : e.hom ≫ (NatTrans.app w (MonoidalCategoryStruct.tensorUnit A.carrier) :
        MonoidalCategoryStruct.tensorUnit A.carrier ⟶
          MonoidalCategoryStruct.tensorUnit A.carrier) =
        (NatTrans.app w (cl 1).out : (cl 1).out ⟶ (cl 1).out) ≫ e.hom :=
      NatTrans.naturality w e.hom
    rw [app_out w, h1, one_smul] at hn
    exact (cancel_epi e.hom).1
      (hn.trans ((Category.id_comp e.hom).trans (Category.comp_id e.hom).symm))
  · obtain ⟨X, Y, Z, hne⟩ := exists_not_exchange_hexagon'
    exact hne (ExchangeCell.hexagon_of_hexagonLaw' K exchange exchange_naturality hc h X Y Z)

end HexagonWitness

end BordismPresentation
