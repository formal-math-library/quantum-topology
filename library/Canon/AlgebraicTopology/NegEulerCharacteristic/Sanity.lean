/-
Tests for the negative Euler characteristic.
-/
import Canon.AlgebraicTopology.NegEulerCharacteristic
import Canon.Lemmas.SingularHomology.EulerParts
import Canon.Lemmas.Surface.AxisTrack
import Canon.Lemmas.Surface.DiscWithHolesType
import Canon.Lemmas.Surface.TypeEuler
import Canon.Surface.ThurstonComplexity

/-!
# Tests for `AlgebraicTopology.negEulerCharacteristic`

The sum is over the pieces of any decomposition into finitely many open connected pieces; it is
`0` for the empty space, a point and two points, `1` for the plane less two points, also with an
isolated point added, and `2` for two copies of it.  A compact surface of genus `g` with `n`
boundary circles has the value `2 g + n - 2`, so the sum agrees with `Surface.chiMinus`, and if no
component has positive Euler characteristic the value is `-χ` of the whole space.
-/

namespace AlgebraicTopology.NegEulerCharacteristicSanity

open Set Topology

universe u

/-- Homeomorphic spaces have the same Euler characteristic. -/
private theorem eulerCharacteristic_congr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : eulerCharacteristic X = eulerCharacteristic Y := by
  unfold eulerCharacteristic
  refine finsum_congr fun n => ?_
  congr 2
  exact LinearEquiv.finrank_eq (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    (CategoryTheory.Iso.toLinearEquiv
      (((singularHomologyFunctor _ n).obj _).mapIso (TopCat.isoOfHomeo e))))

/-- A point has Euler characteristic `1`. -/
private theorem eulerCharacteristic_unit : eulerCharacteristic Unit = 1 := by
  unfold eulerCharacteristic
  refine (finsum_eq_single _ 0 fun n hn => ?_).trans ?_
  · refine mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 ?_)
    apply +allowSynthFailures Module.finrank_zero_of_subsingleton
    refine subsingleton_of_forall_eq 0 fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul q x =>
      have h0 : x = 0 := by
        apply +allowSynthFailures Subsingleton.elim
        refine ModuleCat.subsingleton_of_isZero ?_
        apply isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        exact hn
      rw [h0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · rw [pow_zero, one_mul, Nat.cast_eq_one]
    refine (LinearEquiv.finrank_eq (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
      (CategoryTheory.Iso.toLinearEquiv
        ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of Unit)).trans
          (CategoryTheory.Limits.coproductUniqueIso _))))).trans ?_
    exact (LinearEquiv.finrank_eq ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)).trans
        (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ))).trans (Module.finrank_self ℚ)

/-- For finitely many open connected pieces, `χ₋` is the sum of `max 0 (-χ)` over the pieces. -/
theorem negEulerCharacteristic_eq_sum {Y : Type u} [TopologicalSpace Y] {ι : Type} [Fintype ι]
    [TopologicalSpace ι] [DiscreteTopology ι] (f : Y → ι) (hf : Continuous f)
    (hconn : ∀ i, IsConnected (f ⁻¹' {i})) :
    negEulerCharacteristic Y = ∑ i, (-eulerCharacteristic ↥(f ⁻¹' {i})).toNat := by
  let g : ConnectedComponents Y → ι := hf.connectedComponentsLift
  have hg : ∀ y, g (ConnectedComponents.mk y) = f y := hf.connectedComponentsLift_apply_coe
  have hfib : ∀ x y, f x = f y → ConnectedComponents.mk y = ConnectedComponents.mk x :=
    fun x y h => ConnectedComponents.coe_eq_coe'.2
      ((hconn (f x)).isPreconnected.subset_connectedComponent rfl h.symm)
  have hbij : Function.Bijective g := by
    constructor
    · intro p q hpq
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
      exact (hfib x y (by rw [← hg x, ← hg y]; exact hpq)).symm
    · intro i
      obtain ⟨y, hy⟩ := (hconn i).nonempty
      exact ⟨ConnectedComponents.mk y, (hg y).trans hy⟩
  unfold negEulerCharacteristic
  rw [← finsum_eq_sum_of_fintype]
  refine (finsum_congr fun c => ?_).trans
    (finsum_comp_equiv (Equiv.ofBijective g hbij)
      (f := fun i => (-eulerCharacteristic ↥(f ⁻¹' {i})).toNat))
  have : ConnectedComponents.mk ⁻¹' {c} = f ⁻¹' {g c} := by
    ext y
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp only [mem_preimage, mem_singleton_iff, hg]
    exact ⟨fun h => by rw [← hg y, ← hg x, h], fun h => hfib x y h.symm⟩
  rw [this]
  rfl

/-- For a connected space `χ₋` is `max 0 (-χ)`. -/
theorem negEulerCharacteristic_of_connectedSpace (Y : Type u) [TopologicalSpace Y]
    [ConnectedSpace Y] : negEulerCharacteristic Y = (-eulerCharacteristic Y).toNat := by
  rw [negEulerCharacteristic_eq_sum (fun _ : Y => ()) continuous_const
    fun _ => by simpa using isConnected_univ]
  rw [Fintype.sum_unique]
  rw [show (fun _ : Y => ()) ⁻¹' {(default : Unit)} = univ by ext; simp,
    eulerCharacteristic_congr (Homeomorph.Set.univ Y)]

/-- `χ₋` of two pieces is the sum of those of the pieces. -/
theorem negEulerCharacteristic_sum (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace A] [ConnectedSpace B] :
    negEulerCharacteristic (A ⊕ B) =
      (-eulerCharacteristic A).toNat + (-eulerCharacteristic B).toNat := by
  have hA : Sum.isLeft ⁻¹' {true} = range (Sum.inl : A → A ⊕ B) := by ext (x | x) <;> simp
  have hB : Sum.isLeft ⁻¹' {false} = range (Sum.inr : B → A ⊕ B) := by ext (x | x) <;> simp
  rw [negEulerCharacteristic_eq_sum (Sum.isLeft : A ⊕ B → Bool)
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩) (by
      intro b
      cases b
      · rw [hB]; exact isConnected_range continuous_inr
      · rw [hA]; exact isConnected_range continuous_inl), Fintype.sum_bool, hA, hB,
    eulerCharacteristic_congr
      (IsEmbedding.inl : IsEmbedding (Sum.inl : A → A ⊕ B)).toHomeomorph.symm,
    eulerCharacteristic_congr
      (IsEmbedding.inr : IsEmbedding (Sum.inr : B → A ⊕ B)).toHomeomorph.symm]

/-- The empty space has `χ₋ = 0`. -/
theorem negEulerCharacteristic_empty : negEulerCharacteristic Empty = 0 := by
  rw [negEulerCharacteristic_eq_sum (Empty.elim : Empty → Empty) (by fun_prop) isEmptyElim]
  rfl

/-- A point has `χ₋ = 0`, its Euler characteristic being positive. -/
theorem negEulerCharacteristic_point : negEulerCharacteristic Unit = 0 := by
  rw [negEulerCharacteristic_of_connectedSpace, eulerCharacteristic_unit]
  rfl

/-- Two points have `χ₋ = 0`. -/
theorem negEulerCharacteristic_twoPoints : negEulerCharacteristic (Unit ⊕ Unit) = 0 := by
  rw [negEulerCharacteristic_sum, eulerCharacteristic_unit]
  rfl

/-- The plane less the points `(0, 0)` and `(1, 0)`. -/
def twicePunctured : Set AxisTrack.Plane := {q | q 1 ≠ 0 ∨ (q 0 ≠ 0 ∧ q 0 ≠ 1)}

/-- The plane less two points is connected. -/
theorem isConnected_twicePunctured : IsConnected twicePunctured := by
  let p : ℝ → ℝ → AxisTrack.Plane := fun x y => !₂[x, y]
  have hl : ∀ i : Fin 2, IsLinearMap ℝ fun q : AxisTrack.Plane => q i :=
    fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e : twicePunctured =
      (({q | 0 < q 1} ∪ {q | q 0 < 0}) ∪ {q | 1 < q 0}) ∪
        (({q | 0 < q 0} ∩ {q | q 0 < 1}) ∪ {q | q 1 < 0}) := by
    ext q
    simp only [twicePunctured, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro (h | ⟨h0, h1⟩)
      · rcases lt_or_gt_of_ne h with h | h <;> tauto
      · rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1 <;> tauto
    · rintro (((h | h) | h) | (⟨h, h'⟩ | h))
      · exact Or.inl h.ne'
      · exact Or.inr ⟨h.ne, (h.trans one_pos).ne⟩
      · exact Or.inr ⟨(one_pos.trans h).ne', h.ne'⟩
      · exact Or.inr ⟨h.ne', h'.ne⟩
      · exact Or.inl h.ne
  have up := (convex_halfSpace_gt (hl 1) (0 : ℝ)).isPreconnected
  have left := (convex_halfSpace_lt (hl 0) (0 : ℝ)).isPreconnected
  have right := (convex_halfSpace_gt (hl 0) (1 : ℝ)).isPreconnected
  have mid := ((convex_halfSpace_gt (hl 0) (0 : ℝ)).inter
    (convex_halfSpace_lt (hl 0) (1 : ℝ))).isPreconnected
  have down := (convex_halfSpace_lt (hl 1) (0 : ℝ)).isPreconnected
  rw [e]
  refine ⟨⟨p 0 1, Or.inl (Or.inl (Or.inl (by simp [p])))⟩, ?_⟩
  refine IsPreconnected.union (p (1 / 2) 1) (Or.inl (Or.inl (by simp [p])))
    (Or.inl (by simp [p]; norm_num)) ?_ ?_
  · exact (up.union (p (-1) 1) (by simp [p]) (by simp [p]) left).union (p 2 1)
      (Or.inl (by simp [p])) (by simp [p]) right
  · exact mid.union (p (1 / 2) (-1)) (by simp [p]; norm_num) (by simp [p]) down

instance : ConnectedSpace twicePunctured := Subtype.connectedSpace isConnected_twicePunctured

/-- The plane less two points has `χ = -1`. -/
theorem eulerCharacteristic_twicePunctured : eulerCharacteristic twicePunctured = -1 :=
  AxisTrack.eulerCharacteristic_twicePunctured (a := 0) (b := 1) one_pos fun _ => Iff.rfl

/-- The plane less two points has `χ₋ = 1`. -/
theorem negEulerCharacteristic_twicePunctured : negEulerCharacteristic twicePunctured = 1 := by
  rw [negEulerCharacteristic_of_connectedSpace, eulerCharacteristic_twicePunctured]
  rfl

/-- Two copies of the plane less two points have `χ₋ = 2`. -/
theorem negEulerCharacteristic_two_copies :
    negEulerCharacteristic (twicePunctured ⊕ twicePunctured) = 2 := by
  rw [negEulerCharacteristic_sum, eulerCharacteristic_twicePunctured]
  rfl

/-- A point added to the plane less two points does not lower `χ₋`: the maximum is taken on each
component. -/
theorem negEulerCharacteristic_add_point :
    negEulerCharacteristic (twicePunctured ⊕ Unit) = 1 := by
  rw [negEulerCharacteristic_sum, eulerCharacteristic_twicePunctured,
    eulerCharacteristic_unit]
  rfl

/-- A compact surface of genus `g` with `n` boundary circles has `χ₋ = 2 g + n - 2`, read as `0`
for the sphere and the disc. -/
theorem negEulerCharacteristic_of_isOfType {S : Type} [TopologicalSpace S] {g n : ℕ}
    (h : Surface.IsOfType S g n 0) : negEulerCharacteristic S = 2 * g + n - 2 := by
  have := h.connectedSpace
  rw [negEulerCharacteristic_of_connectedSpace, h.eulerCharacteristic_eq_of_compact.2]
  omega

/-- The closed disc with two holes has `χ₋ = 1`. -/
theorem negEulerCharacteristic_pants :
    negEulerCharacteristic (Manifold3.discWithHoles 2) = 1 :=
  negEulerCharacteristic_of_isOfType (Checks.Handlebody.isOfType_discWithHoles 2)

/-- For a compact orientable surface cut into components of known type, `χ₋` is the number given by
`Surface.HasChiMinus`, the sum over the genera and the numbers of boundary circles. -/
theorem negEulerCharacteristic_eq_of_hasChiMinus {S : Type} [TopologicalSpace S] {c : ℕ}
    (h : Surface.HasChiMinus S c) : negEulerCharacteristic S = c := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  choose f hf using fun x => mem_iUnion.1 (hcover ▸ mem_univ x : x ∈ ⋃ j, C j)
  have hpre j : f ⁻¹' {j} = C j := by
    ext x
    refine ⟨fun hx => hx ▸ hf x, fun hx => by_contra fun hne => ?_⟩
    exact disjoint_left.1 (hdisj hne) (hf x) hx
  rw [negEulerCharacteristic_eq_sum f (continuous_discrete_rng.2 fun j => hpre j ▸ hopen j)
    fun j => hpre j ▸ isConnected_iff_connectedSpace.2 (htype j).connectedSpace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpre, (htype j).eulerCharacteristic_eq_of_compact.2, Surface.chiMinusOfType]
  omega

/-- On a compact orientable surface `χ₋` is the Thurston complexity `Surface.chiMinus`. -/
theorem negEulerCharacteristic_eq_chiMinus {S : Type} [TopologicalSpace S] {c : ℕ}
    (h : Surface.HasChiMinus S c) : negEulerCharacteristic S = Surface.chiMinus S :=
  negEulerCharacteristic_eq_of_hasChiMinus
    (Nat.sInf_mem (s := {c | Surface.HasChiMinus S c}) ⟨c, h⟩)

/-- If no component of a compact space has positive Euler characteristic, `χ₋` is minus the Euler
characteristic of the whole space. -/
theorem negEulerCharacteristic_eq_neg_eulerCharacteristic {Y : Type} [TopologicalSpace Y]
    [LocallyConnectedSpace Y] [CompactSpace Y] {N : ℕ}
    (hN : ∀ c : ConnectedComponents Y,
      IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N ∧
        eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) ≤ 0) :
    (negEulerCharacteristic Y : ℤ) = -eulerCharacteristic Y :=
  negEulerCharacteristic_eq_neg hN

end AlgebraicTopology.NegEulerCharacteristicSanity
