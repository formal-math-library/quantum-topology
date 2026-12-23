/-
Tests for the protocols on a line of identical anyons.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocolUniform
import Canon.Anyon.MeasurementOnly.Points.Sanity
import Canon.Lemmas.Anyon.AdaptiveResetWitness
import Canon.Lemmas.Anyon.CodeSpace
import Canon.Lemmas.Anyon.FusionTree
import Canon.Lemmas.Anyon.FusionTreeBasis
import Canon.Lemmas.Anyon.FusionTreeWitness
import Canon.Lemmas.Anyon.MeasurementPosition
import Canon.Lemmas.Anyon.PointedModel
import Canon.Lemmas.Anyon.QutritGate
import Canon.Lemmas.FusionMat.HomCount
import Canon.Lemmas.FusionMat.PositiveDagger
import Canon.Lemmas.FusionMat.Fibonacci

/-!
# Tests for line protocols

* Effects: an exchange is the braiding of the neighbours, the outcomes of a measurement share out
  the probability and the state, removing what was added restores the state, and an effect sees
  only its own number of anyons.
* Implementability: phases and exchanges are implementable; twice the identity is not, nor is a
  map between different total charges, nor a map that does nothing or exchanges depending on
  the state it is given: a protocol does not see that state. In `SU(2)₄` resetting the plane of
  four anyons `ε` of total charge `1` is implementable by a measurement with two outcomes and a
  correction that depends on the outcome, and an exchange is a gate on the qutrit that is no
  phase.
* Fusion-tree states: the empty block and every unit pair of simple charge are such states; zero
  is none, and neither is a block with an anyon in a superposition of two charges. In `SU(2)₄` a
  superposition in both trees of three anyons `ε` is none, a state of the tree that pairs the
  last two is one, and so are the three basis states of the qutrit of four anyons in charge `y`.
  Such states form orthonormal bases of the states of a block. They are the adjoints of labelled
  trees from the anyons to their total charge.
* Code spaces: for one block they are copies of the fusion space, and their states come through
  the given state of the charges of the blocks; the code space of two qutrits of `SU(2)₄` has
  dimension nine and that of one qutrit dimension three; they lie in the given total charge.
* Blocks are added in fusion-tree states and removed from any known unit state, so an operation
  never changes the norm of a state of no anyons that it does not annihilate; a pair in a unit
  state that is no fusion-tree state can be removed.
-/

namespace Anyon.LineProtocolSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The exchanges and measurements act on neighbours among their anyons, what is added is a
fusion-tree state and what is removed is a unit state. -/
theorem operation_domain (x : C) : ∀ op : LineOperation x,
    match op with
    | .exchange N i _ => i.val + 1 < N
    | .measure N i => i.val + 1 < N
    | .create _ _ v _ => IsFusionTreeState x v
    | .remove _ _ v _ => IsUnitState v
  | .exchange N i _ => show i.val + 1 < N by omega
  | .measure N i => show i.val + 1 < N by omega
  | .create _ _ _ hv => hv
  | .remove _ _ _ hv => hv

/-- The empty block in its only state is a fusion-tree state, and zero is none. -/
theorem fusionTreeState_empty (x : C) :
    IsFusionTreeState (k := 0) x (𝟙 (𝟙_ C)) ∧
      ∀ k, ¬ IsFusionTreeState x (0 : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) := by
  have := IsFusion.simple_unit ℂ C
  refine ⟨⟨stateNormSq_eq_of_comp_dagger (by
      rw [Complex.ofReal_one, one_smul]
      exact (Category.id_comp _).trans (dagger_id _)), Or.inl rfl⟩, fun k h => ?_⟩
  have h0 : stateNormSq (0 : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) = 0 :=
    (stateNormSq_eq_zero_iff _).2 rfl
  exact zero_ne_one (h0.symm.trans h.1)

/-- A tree on three anyons pairs the first two or the last two. -/
theorem fusionTree_three {x : C} {t : C} {v : t ⟶ chargeTensor (List.replicate 3 x)}
    (h : HasFusionTree x v 0 3) :
    HasDefiniteCharge x v 0 2 ∨ HasDefiniteCharge x v 1 2 := by
  obtain ⟨j, l, hjl, hl, hr⟩ := HasFusionTree.split h (by omega)
  have h1 := HasFusionTree.spec hl
  have h2 := HasFusionTree.spec hr
  obtain rfl | rfl : j = 2 ∨ j = 1 := by omega
  · exact Or.inl h1.1
  · obtain rfl : l = 2 := by omega
    exact Or.inr h2.1

/-- A unit state of one block of at most two anyons of a simple charge is a fusion-tree state. -/
theorem fusionTreeState_pair (x : C) [Simple x] {k : ℕ} (hk : k ≤ 2)
    (v : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) (hv : IsUnitState v) :
    IsFusionTreeState x v := by
  have := IsFusion.simple_unit ℂ C
  refine ⟨hv, ?_⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact Or.inl rfl
  · exact Or.inr (.leaf (hasDefiniteCharge_one x v one_pos))
  · exact Or.inr (.node (j := 1) (l := 1) (.leaf (hasDefiniteCharge_one x v two_pos))
      (.leaf (hasDefiniteCharge_one x v (Nat.lt_succ_self 1))) (hasDefiniteCharge_all x v))

/-- An anyon in two charges at once: a pair of them need not be a fusion-tree state. -/
theorem not_fusionTreeState_superposition (x t : C) [Simple t] (ht : IsEmpty (𝟙_ C ≅ t))
    (i : 𝟙_ C ⟶ x) (p : x ⟶ 𝟙_ C) (k : t ⟶ x) (q : x ⟶ t) (hip : i ≫ p = 𝟙 _)
    (hkq : k ≫ q = 𝟙 _) (hiq : i ≫ q = 0) (hkp : k ≫ p = 0) (w : 𝟙_ C ⟶ t ⊗ t) (hw : w ≠ 0) :
    ∃ v : 𝟙_ C ⟶ chargeTensor (List.replicate 2 x), IsUnitState v ∧ ¬ IsFusionTreeState x v := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨u, hu0, hu⟩ := exists_pair_not_definite ht i p k q hip hkq hiq hkp w hw
  obtain ⟨z, hz, hiso⟩ := exists_smul_isometry_of_ne_zero hu0
  refine ⟨z • u, stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul])),
    fun h => ?_⟩
  have hd : HasDefiniteCharge x (k := 2) (z • u) 0 1 := by
    obtain ⟨j, l, hjl, hl, hr⟩ := HasFusionTree.split (h.2.resolve_left (by norm_num)) one_lt_two
    have h1 := HasFusionTree.spec hl
    have h2 := HasFusionTree.spec hr
    obtain rfl : j = 1 := by omega
    exact h1.1
  obtain ⟨l, hl, c, hc⟩ := hd
  obtain rfl : l = 1 := by omega
  have hb : intervalProj x c 0 1 1 = chargeProj c x ▷ (x ⊗ 𝟙_ C) := by
    rw [intervalProj_zero_left]
    change (𝟙 _) ≫ ((𝟙 _ ≫ ((x ◁ (λ_ (x ⊗ 𝟙_ C)).inv) ≫ (α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).inv)) ≫
      chargeProj c (x ⊗ 𝟙_ C) ▷ (x ⊗ 𝟙_ C) ≫
        ((((α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫ x ◁ (λ_ (x ⊗ 𝟙_ C)).hom) ≫ 𝟙 _))) ≫ 𝟙 _ = _
    rw [← conj_chargeProj c (ρ_ x)]
    simp only [comp_whiskerRight]
    monoidal
  rw [hb] at hc
  refine hu c (smul_right_injective _ hz ?_)
  exact (Linear.smul_comp _ _ _ _ _ _).symm.trans
    (((congrArg ((z • u) ≫ ·) (Category.id_comp _)).symm.trans hc).trans (Category.comp_id _))

/-- A state in which two pairs of anyons have charges `a` and `b` and fuse to `t` is a
fusion-tree state, of the tree that pairs the anyons. -/
theorem fusionTreeState_two_pairs (x a b t : C) [Simple x] [Simple a] [Simple b] [Simple t]
    (f : a ⟶ chargeTensor (List.replicate 2 x)) (g : b ⟶ chargeTensor (List.replicate 2 x))
    (w : t ⟶ a ⊗ b) (hv : IsUnitState (w ≫ (f ⊗ₘ g) ≫ (lineSplit x 2 2).inv)) :
    IsFusionTreeState x (k := 4) (w ≫ (f ⊗ₘ g) ≫ (lineSplit x 2 2).inv) := by
  have hL : HasDefiniteCharge x (k := 4) (w ≫ (f ⊗ₘ g) ≫ (lineSplit x 2 2).inv) 0 2 := by
    refine ⟨2, rfl, SimpleClass.mk a, ?_⟩
    rw [intervalProj_zero_left]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_chargeProj_mk, Category.comp_id]
  have hR : HasDefiniteCharge x (k := 4) (w ≫ (f ⊗ₘ g) ≫ (lineSplit x 2 2).inv) 2 2 := by
    refine ⟨0, rfl, SimpleClass.mk b, ?_⟩
    rw [intervalProj_zero_right]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_chargeProj_mk, Category.comp_id]
  exact ⟨hv, Or.inr (.node (j := 2) (l := 2)
    (.node (j := 1) (l := 1) (.leaf (hasDefiniteCharge_one x _ (by omega)))
      (.leaf (hasDefiniteCharge_one x _ (by omega))) hL)
    (.node (j := 1) (l := 1) (.leaf (hasDefiniteCharge_one x _ (by omega)))
      (.leaf (hasDefiniteCharge_one x _ (by omega))) hR)
    (hasDefiniteCharge_all x _))⟩

/-- The source's tree that fuses two pairs of anyons to `a` and `b`, and these to `t`, is a vector
of `Hom(x^⊗4, t)`. Its adjoint is a fusion-tree state. -/
theorem fusionTreeState_adjoint (x a b t : C) [Simple x] [Simple a] [Simple b] [Simple t]
    (f : chargeTensor (List.replicate 2 x) ⟶ a) (g : chargeTensor (List.replicate 2 x) ⟶ b)
    (w : a ⊗ b ⟶ t) (hv : IsUnitState (dagger ((lineSplit x 2 2).hom ≫ (f ⊗ₘ g) ≫ w))) :
    IsFusionTreeState x (k := 4) (dagger ((lineSplit x 2 2).hom ≫ (f ⊗ₘ g) ≫ w)) := by
  have h : dagger ((lineSplit x 2 2).hom ≫ (f ⊗ₘ g) ≫ w) =
      dagger w ≫ (dagger f ⊗ₘ dagger g) ≫ (lineSplit x 2 2).inv := by
    rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_lineSplit,
      Category.assoc]
  rw [h] at hv ⊢
  exact fusionTreeState_two_pairs x a b t _ _ _ hv

/-- The projection of the first two of three anyons. -/
theorem intervalProj_front (x : C) (c : SimpleClass C) :
    intervalProj x c 0 2 1 = (x ◁ x ◁ (ρ_ x).hom ≫ (α_ x x x).inv) ≫
      chargeProj c (x ⊗ x) ▷ x ≫ ((α_ x x x).hom ≫ x ◁ x ◁ (ρ_ x).inv) := by
  have hP : chargeProj c (x ⊗ (x ⊗ 𝟙_ C)) =
      x ◁ (ρ_ x).hom ≫ chargeProj c (x ⊗ x) ≫ x ◁ (ρ_ x).inv :=
    (conj_chargeProj c (whiskerLeftIso x (ρ_ x))).symm
  rw [intervalProj_zero_left]
  change (𝟙 _) ≫ ((𝟙 _ ≫ ((x ◁ (x ◁ (λ_ (x ⊗ 𝟙_ C)).inv ≫ (α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).inv)) ≫ (α_ x
      (x ⊗ 𝟙_ C) (x ⊗ 𝟙_ C)).inv)) ≫
    chargeProj c (x ⊗ (x ⊗ 𝟙_ C)) ▷ (x ⊗ 𝟙_ C) ≫ ((((α_ x (x ⊗ 𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫ (x ◁ ((α_
        x (𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫ x ◁ (λ_ (x ⊗ 𝟙_ C)).hom))) ≫ 𝟙 _))) ≫ 𝟙 _ = _
  rw [hP]
  simp only [comp_whiskerRight]
  monoidal

/-- The projection of the last two of three anyons. -/
theorem intervalProj_back (x : C) (c : SimpleClass C) :
    intervalProj x c 1 2 0 =
      x ◁ x ◁ (ρ_ x).hom ≫ x ◁ chargeProj c (x ⊗ x) ≫ x ◁ x ◁ (ρ_ x).inv := by
  have hP : chargeProj c (x ⊗ (x ⊗ 𝟙_ C)) =
      x ◁ (ρ_ x).hom ≫ chargeProj c (x ⊗ x) ≫ x ◁ (ρ_ x).inv :=
    (conj_chargeProj c (whiskerLeftIso x (ρ_ x))).symm
  rw [intervalProj_zero_right]
  change (𝟙 _ ≫ (x ◁ (λ_ (x ⊗ (x ⊗ 𝟙_ C))).inv ≫ (α_ x (𝟙_ C) (x ⊗ (x ⊗ 𝟙_ C))).inv)) ≫
    (x ⊗ 𝟙_ C) ◁ chargeProj c (x ⊗ (x ⊗ 𝟙_ C)) ≫
      (((α_ x (𝟙_ C) (x ⊗ (x ⊗ 𝟙_ C))).hom ≫ x ◁ (λ_ (x ⊗ (x ⊗ 𝟙_ C))).hom) ≫ 𝟙 _) = _
  rw [hP]
  monoidal

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- A block of two anyons put into an empty line is its state. -/
theorem insertBlock_two (x : C) (w : 𝟙_ C ⟶ chargeTensor (List.replicate 2 x)) :
    insertBlock x 0 0 w = w := by
  change (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv) ≫ (𝟙_ C) ◁ ((λ_ (𝟙_ C)).inv ≫ w ▷ 𝟙_ C ≫
    ((((α_ x (x ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ x ◁ ((α_ x (𝟙_ C) (𝟙_ C)).hom ≫
      x ◁ (λ_ (𝟙_ C)).hom))) ≫ 𝟙 (x ⊗ (x ⊗ 𝟙_ C)))) ≫
      ((λ_ (x ⊗ (x ⊗ 𝟙_ C))).hom ≫ 𝟙 (x ⊗ (x ⊗ 𝟙_ C))) = w
  monoidal

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- A block of one anyon put behind an anyon and before it. -/
theorem insertBlock_one (x : C) (w : 𝟙_ C ⟶ chargeTensor (List.replicate 1 x)) :
    insertBlock x 1 0 w = x ◁ w ∧
      insertBlock x 0 1 w = (λ_ (x ⊗ 𝟙_ C)).inv ≫ w ▷ (x ⊗ 𝟙_ C) ≫ (α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫
        x ◁ (λ_ (x ⊗ 𝟙_ C)).hom := by
  constructor
  · change (𝟙 (x ⊗ 𝟙_ C) ≫ (x ◁ (λ_ (𝟙_ C)).inv ≫ (α_ x (𝟙_ C) (𝟙_ C)).inv)) ≫ (x ⊗ 𝟙_ C) ◁
      ((λ_ (𝟙_ C)).inv ≫ w ▷ 𝟙_ C ≫ ((α_ x (𝟙_ C) (𝟙_ C)).hom ≫ x ◁ (λ_ (𝟙_ C)).hom) ≫
        𝟙 (x ⊗ 𝟙_ C)) ≫ ((α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫ x ◁ (λ_ (x ⊗ 𝟙_ C)).hom) ≫
          𝟙 (x ⊗ (x ⊗ 𝟙_ C)) = x ◁ w
    monoidal
  · change (𝟙 (x ⊗ 𝟙_ C) ≫ (λ_ (x ⊗ 𝟙_ C)).inv) ≫ (𝟙_ C) ◁ ((λ_ (x ⊗ 𝟙_ C)).inv ≫ w ▷ (x ⊗ 𝟙_ C) ≫
      ((α_ x (𝟙_ C) (x ⊗ 𝟙_ C)).hom ≫ x ◁ (λ_ (x ⊗ 𝟙_ C)).hom) ≫ 𝟙 (x ⊗ (x ⊗ 𝟙_ C))) ≫
        ((λ_ (x ⊗ (x ⊗ 𝟙_ C))).hom ≫ 𝟙 (x ⊗ (x ⊗ 𝟙_ C))) = _
    monoidal

variable [BraidedCategory C]

/-- A block in any known unit state can be taken away: from a pair in a unit state that is no
fusion-tree state an operation leaves the empty line with probability one. -/
theorem remove_known_state (x : C) (v : 𝟙_ C ⟶ chargeTensor (List.replicate 2 x))
    (hv : IsUnitState v) (hn : ¬ IsFusionTreeState x v) :
    ∃ (Φ : TotalState (chargeTensor (List.replicate 2 x))) (op : LineOperation x),
      (∀ c, c ≠ SimpleClass.unit ℂ C → Φ c = 0) ∧ totalNormSq Φ = 1 ∧
      totalNormSq (op.effect (SimpleClass.unit ℂ C) (Pi.single 2 Φ) 0) = 1 ∧
      ∀ (f : (SimpleClass.unit ℂ C).out ⟶ 𝟙_ C) (w : 𝟙_ C ⟶ chargeTensor (List.replicate 2 x)),
        Φ (SimpleClass.unit ℂ C) = f ≫ w → ¬ IsFusionTreeState x w := by
  classical
  have := IsFusion.simple_unit ℂ C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  obtain ⟨a, ha, hiso⟩ := exists_smul_isometry_of_ne_zero (f := e.hom) fun h0 =>
    id_nonzero (𝟙_ C) (by rw [← e.inv_hom_id, h0, Limits.comp_zero])
  have hu : stateNormSq (a • e.hom) = 1 :=
    stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul]))
  have hvi := comp_dagger_of_isUnitState hv
  refine ⟨Pi.single (SimpleClass.unit ℂ C) ((a • e.hom) ≫ v), .remove 0 0 v hv,
    fun c hc => Pi.single_eq_of_ne hc _,
    (PointsSanity.totalNormSq_single _ _).trans ((stateNormSq_comp_isometry _ hvi).trans hu),
    ?_, fun f w hfw hw => hn ⟨hv, ?_⟩⟩
  · simp only [LineOperation.effect, if_pos]
    erw [Pi.single_eq_same, Pi.single_eq_same, insertBlock_two]
    refine (finsum_eq_single _ (SimpleClass.unit ℂ C) fun d hd => ?_).trans ?_
    · rw [applyTotal, Pi.single_eq_of_ne hd, Limits.zero_comp]
      exact (stateNormSq_eq_zero_iff _).2 rfl
    · rw [applyTotal, Pi.single_eq_same]
      exact (congrArg stateNormSq ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hvi).trans (Category.comp_id _)))).trans hu
  · rw [Pi.single_eq_same] at hfw
    have hz := congrArg (fun g => (a⁻¹ • e.inv) ≫ g) hfw
    obtain ⟨z, hzf⟩ : ∃ z : ℂ, (a⁻¹ • e.inv) ≫ f = z • 𝟙 (𝟙_ C) := by
      have h := comp_dagger_eq_daggerInner_smul ((a⁻¹ • e.inv) ≫ f) (𝟙 (𝟙_ C))
      rw [dagger_id] at h
      exact ⟨_, (Category.comp_id _).symm.trans h⟩
    have hvw : v = z • w := by
      have h1 : (a⁻¹ • e.inv) ≫ (a • e.hom) = 𝟙 (𝟙_ C) := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
          e.inv_hom_id]
      exact ((Category.id_comp v).symm.trans ((congrArg (· ≫ v) h1.symm).trans
        (Category.assoc _ _ _))).trans (hz.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ w) hzf).trans ((Linear.smul_comp _ _ _ _ _ _).trans
            (congrArg (z • ·) (Category.id_comp w))))))
    exact Or.inr (hvw ▸ HasFusionTree.smul z (hw.2.resolve_left (by norm_num)))

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The counterclockwise exchange of a line of two anyons is their braiding. -/
theorem lineExchange_two (x : C) :
    lineExchange x (N := 2) 0 true =
      ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom :
        chargeTensor (List.replicate 2 x) ⟶ chargeTensor (List.replicate 2 x)) := by
  simp only [lineExchange, if_pos]
  have h : ∀ (y : Fin 2 → C) (hy : ∀ i, y (Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.σ 0) i) =
        (fun _ => x) i) (hy' : y = ![x, x]),
      braidMor (Braid.BraidGroup.σ 0) (fun _ => x) y hy ≍
        ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom) := by
    intro y hy hy'
    subst hy'
    have e : (fun _ : Fin 2 => x) = ![x, x] := by
      funext i
      fin_cases i <;> rfl
    revert hy
    rw [e]
    intro hy
    exact heq_of_eq (PointsSanity.braidMor_σ_two x x hy)
  have h' := h (fun _ => x) (fun _ => rfl) (by funext i; fin_cases i <;> rfl)
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans h')

/-- An exchange with the unit outcome sends the state of its anyons through the exchange. -/
theorem effect_exchange_two (x : C) (Φ : TotalState (chargeTensor (List.replicate 2 x))) :
    (LineOperation.exchange (x := x) 2 0 true).effect (SimpleClass.unit ℂ C)
        (Pi.single 2 Φ) 2 =
      applyTotal ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom :
        chargeTensor (List.replicate 2 x) ⟶ chargeTensor (List.replicate 2 x)) Φ ∧
    (LineOperation.exchange (x := x) 2 0 false).effect (SimpleClass.unit ℂ C)
        ((LineOperation.exchange (x := x) 2 0 true).effect (SimpleClass.unit ℂ C)
          (Pi.single 2 Φ)) = Pi.single 2 Φ ∧
    ∀ c, c ≠ SimpleClass.unit ℂ C →
      (LineOperation.exchange (x := x) 2 0 true).effect c (Pi.single 2 Φ) = 0 := by
  classical
  refine ⟨?_, ?_, fun c hc => if_neg hc⟩
  · simp only [LineOperation.effect, if_pos, Pi.single_eq_same]
    exact congrArg (applyTotal · Φ) (lineExchange_two x)
  · simp only [LineOperation.effect, if_pos, Pi.single_eq_same]
    refine congrArg _ (funext fun c => ?_)
    simp only [applyTotal, lineExchange, Bool.false_eq_true, if_false, if_true, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (braidMor _ _ _ _), ← braidMor_mul _ _ (fun _ => x) (fun _ => x)
      (fun _ => x) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      braidMor_congr (inv_mul_cancel _), braidMor_one, Category.id_comp, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

/-- The probabilities of the outcomes of a measurement add up to the squared norm. -/
theorem sum_effect_measure [Fintype (SimpleClass C)] (x : C) (N : ℕ) (i : Fin (N - 1))
    (Φ : TotalState (chargeTensor (List.replicate N x))) :
    ∑ c, lineNormSq ((LineOperation.measure (x := x) N i).effect c (Pi.single N Φ)) =
      totalNormSq Φ := by
  have hi : i.val + 1 < (List.replicate N x).length := by
    rw [List.length_replicate]
    omega
  simp only [LineOperation.effect, Pi.single_eq_same, lineNormSq_single, totalNormSq_eq_sum,
    applyTotal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hP : ∀ c, dagger (adjacentProj c i.val (List.replicate N x)) =
      adjacentProj c i.val (List.replicate N x) ∧
      adjacentProj c i.val (List.replicate N x) ≫ adjacentProj c i.val (List.replicate N x) =
        adjacentProj c i.val (List.replicate N x) :=
    fun c => ⟨dagger_adjacentProj c _ _, adjacentProj_comp_self c _ _ hi⟩
  simp only [← re_stateInner_comp_projection _ (hP _), stateInner]
  rw [← Complex.re_sum, ← daggerInner_sum_left, ← Preadditive.comp_sum,
    PointsSanity.sum_adjacentProj _ _ hi, Category.comp_id]
  rfl

/-- The effects of the outcomes of a measurement add up to the state, so the outcomes other
than the trivial charge together give what is left outside the trivial charge: the measurement
of all charges refines the test of a pair for the trivial charge. -/
theorem sum_effect_measure_ne_unit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (x : C) (N : ℕ) (i : Fin (N - 1)) (Φ : TotalState (chargeTensor (List.replicate N x))) :
    ∑ c ∈ Finset.univ.erase (SimpleClass.unit ℂ C),
        (LineOperation.measure (x := x) N i).effect c (Pi.single N Φ) =
      Pi.single N Φ -
        (LineOperation.measure (x := x) N i).effect (SimpleClass.unit ℂ C) (Pi.single N Φ) := by
  classical
  have hi : i.val + 1 < (List.replicate N x).length := by
    rw [List.length_replicate]
    omega
  rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  simp only [LineOperation.effect, Pi.single_eq_same]
  funext M
  rw [Finset.sum_apply]
  by_cases hM : M = N
  · subst hM
    simp only [Pi.single_eq_same]
    funext d
    rw [Finset.sum_apply]
    simp only [applyTotal]
    rw [← Preadditive.comp_sum, PointsSanity.sum_adjacentProj _ _ hi, Category.comp_id]
  · simp [Pi.single_eq_of_ne hM]

/-- A pair of neighbours in a state of charge `c` gives the outcome `c` and no other. -/
theorem effect_measure_pair (x : C) (c : SimpleClass C) (f : c.out ⟶ x ⊗ x) :
    let Φ : TotalState (chargeTensor (List.replicate 2 x)) :=
      letI := Classical.decEq (SimpleClass C)
      Pi.single c ((ρ_ c.out).inv ≫ f ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom)
    (LineOperation.measure (x := x) 2 0).effect c (Pi.single 2 Φ) = Pi.single 2 Φ ∧
      ∀ e, c ≠ e → (LineOperation.measure (x := x) 2 0).effect e (Pi.single 2 Φ) = 0 := by
  classical
  intro Φ
  have hΦ : ∀ d, d ≠ c → Φ d = 0 := fun d hd => by
    simp [Φ, Pi.single_eq_of_ne hd]
  have hΦc : Φ c = (ρ_ c.out).inv ≫ f ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom := Pi.single_eq_same _ _
  obtain ⟨h₁, h₂⟩ := PointsSanity.pairState_comp_adjacentProj c x x f
  refine ⟨?_, fun e he => ?_⟩
  · simp only [LineOperation.effect, Pi.single_eq_same]
    refine congrArg _ (funext fun d => ?_)
    by_cases hd : d = c
    · subst hd
      rw [applyTotal, hΦc]
      exact (Category.assoc _ _ _).trans (congrArg ((ρ_ _).inv ≫ ·) h₁)
    · rw [applyTotal, hΦ d hd, Limits.zero_comp]
  · simp only [LineOperation.effect, Pi.single_eq_same]
    refine (congrArg (Pi.single 2) (funext fun d => ?_)).trans (Pi.single_zero 2)
    by_cases hd : d = c
    · subst hd
      rw [applyTotal, hΦc]
      exact (Category.assoc _ _ _).trans
        ((congrArg ((ρ_ _).inv ≫ ·) (h₂ e he)).trans Limits.comp_zero)
    · rw [applyTotal, hΦ d hd, Limits.zero_comp]
      rfl

/-- Removing a block that was added restores the state, and an effect sends the states of
another number of anyons to zero. -/
theorem effect_remove_create (x : C) (p q : ℕ) {k : ℕ}
    (v : 𝟙_ C ⟶ chargeTensor (List.replicate k x)) (hv : IsFusionTreeState x v)
    (Φ : TotalState (chargeTensor (List.replicate (p + q) x))) :
    (LineOperation.remove p q v hv.1).effect (SimpleClass.unit ℂ C)
        ((LineOperation.create p q v hv).effect (SimpleClass.unit ℂ C)
          (Pi.single (p + q) Φ)) = Pi.single (p + q) Φ ∧
      (∀ M, M ≠ p + q → ∀ Ψ : TotalState (chargeTensor (List.replicate M x)),
        (LineOperation.create p q v hv).effect (SimpleClass.unit ℂ C) (Pi.single M Ψ) = 0) ∧
      ∀ c, c ≠ SimpleClass.unit ℂ C → ∀ Ψ : LineState x,
        (LineOperation.create p q v hv).effect c Ψ = 0 ∧
          (LineOperation.remove p q v hv.1).effect c Ψ = 0 := by
  classical
  refine ⟨?_, fun M hM Ψ => ?_, fun c hc Ψ => ⟨if_neg hc, if_neg hc⟩⟩
  · simp only [LineOperation.effect, if_pos, Pi.single_eq_same]
    refine congrArg _ (funext fun c => ?_)
    simp only [applyTotal, Category.assoc, insertBlock_comp_dagger x p q hv.1, Category.comp_id]
  · simp only [LineOperation.effect, if_pos, Pi.single_eq_of_ne hM.symm]
    rw [show applyTotal (insertBlock x p q v) (0 : TotalState _) = 0 from
      funext fun c => Limits.zero_comp, Pi.single_zero]

/-- An operation on one number of anyons sends the states of every other number to zero. -/
theorem effect_other_number (x : C) (c : SimpleClass C) {M : ℕ}
    (Φ : TotalState (chargeTensor (List.replicate M x))) :
    ∀ op : LineOperation x,
    match op with
    | .exchange N _ _ => M ≠ N → op.effect c (Pi.single M Φ) = 0
    | .measure N _ => M ≠ N → op.effect c (Pi.single M Φ) = 0
    | .create p q _ _ => M ≠ p + q → op.effect c (Pi.single M Φ) = 0
    | .remove p q (k := k) _ _ => M ≠ p + (k + q) → op.effect c (Pi.single M Φ) = 0 := by
  have happ : ∀ {X Y : C} (f : X ⟶ Y), applyTotal f (0 : TotalState X) = 0 :=
    fun f => funext fun c => Limits.zero_comp
  rintro (⟨N, i, ε⟩ | ⟨N, i⟩ | ⟨p, q, v, hv⟩ | ⟨p, q, v, hv⟩) <;> intro h <;>
    simp [LineOperation.effect, Pi.single_eq_of_ne h.symm, happ]

/-- A phase is implementable on every subspace, with no operation at all. -/
theorem implementable_phase (x : C) (N : ℕ)
    (K : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) {u : ℂ} (hu : ‖u‖ = 1) :
    IsLineImplementable x N K (fun ψ => u • ψ) := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  refine ⟨⟨fun _ => none⟩, fun ψ hψ => ⟨?_, ?_, fun h _ => ?_⟩⟩
  · simp [totalNormSq_eq_sum, stateNormSq_smul, hu]
    rwa [← totalNormSq_eq_sum]
  · convert hasSum_single
      (f := fun h : {h : List (SimpleClass C) //
          (⟨fun _ => none⟩ : AdaptiveProtocol (LineOperation x) (SimpleClass C)).next h = none} =>
        lineNormSq (AdaptiveProtocol.applyHistory LineOperation.effect ⟨fun _ => none⟩ h.1
          (Pi.single N (ψ : TotalState (chargeTensor (List.replicate N x)))))) ⟨[], rfl⟩ ?_ using 1
    · simp [AdaptiveProtocol.applyHistory, lineNormSq_single, hψ]
    · rintro ⟨_ | ⟨o, h⟩, -⟩
      · exact fun hh => absurd rfl hh
      · exact fun _ => lineNormSq_zero x
  · match h with
    | [] => exact ⟨u⁻¹, by
        have : u ≠ 0 := fun h => by simp [h] at hu
        simp [AdaptiveProtocol.applyHistory, ← Pi.single_smul, smul_smul, this]⟩
    | o :: h => exact ⟨0, by simp [AdaptiveProtocol.applyHistory]⟩

/-- An exchange of two neighbours is implementable on all states. -/
theorem implementable_exchange [IsUnitaryBraidedFusion C] (x : C) (N : ℕ) (i : Fin (N - 1))
    (ε : Bool) :
    IsLineImplementable x N ⊤
      (fun ψ => ⟨applyTotal (lineExchange x i ε) ψ.1, Submodule.mem_top⟩) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  let P : AdaptiveProtocol (LineOperation x) (SimpleClass C) :=
    ⟨fun h => if h = [] then some (.exchange N i ε) else none⟩
  have hrun : ∀ (Φ : TotalState (chargeTensor (List.replicate N x))) (h : List (SimpleClass C)),
      P.next h = none → P.applyHistory LineOperation.effect h (Pi.single N Φ) =
        if h = [SimpleClass.unit ℂ C] then
          (Pi.single N (applyTotal (lineExchange x i ε) Φ) : LineState x)
        else 0 := by
    intro Φ h hh
    match h with
    | [] => simp [P] at hh
    | [o] =>
      by_cases ho : o = SimpleClass.unit ℂ C <;>
        simp [P, AdaptiveProtocol.applyHistory, LineOperation.effect, ho]
    | o :: o' :: h =>
      simp [P, AdaptiveProtocol.applyHistory, AdaptiveProtocol.afterFirst]
  have hiso : ∀ Φ : TotalState (chargeTensor (List.replicate N x)),
      totalNormSq (applyTotal (lineExchange x i ε) Φ) = totalNormSq Φ := fun Φ => by
    simp only [totalNormSq_eq_sum, applyTotal]
    exact Finset.sum_congr rfl fun c _ =>
      stateNormSq_comp_isometry _ (lineExchange_comp_dagger x i ε)
  refine ⟨P, fun ψ hψ => ⟨(hiso ψ.1).trans hψ, ?_, fun h hh => ?_⟩⟩
  · convert hasSum_single (f := fun h : {h : List (SimpleClass C) // P.next h = none} =>
        lineNormSq (AdaptiveProtocol.applyHistory LineOperation.effect P h.1
          (Pi.single N (ψ.1 : TotalState (chargeTensor (List.replicate N x))))))
      ⟨[SimpleClass.unit ℂ C], by simp [P]⟩ ?_ using 1
    · rw [hrun _ _ (by simp [P]), if_pos rfl, lineNormSq_single, hiso, hψ]
    · intro h hh
      rw [hrun _ _ h.2, if_neg fun e => hh (Subtype.ext e), lineNormSq_zero]
  · rw [hrun _ _ hh]
    split_ifs
    · exact ⟨1, (one_smul _ _).symm⟩
    · exact ⟨0, (zero_smul _ _).symm⟩

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The exchange carries the first anyon's component into the second place: for an anyon `x`
with components `i₀` in the unit charge and `i₁` in the charge `t`, the exchange sends the state
"unit charge first" to a state whose part "unit charge second" is an isomorphism. -/
theorem exchange_component (x t : C) (i₀ : 𝟙_ C ⟶ x) (p₀ : x ⟶ 𝟙_ C) (i₁ : t ⟶ x) (p₁ : x ⟶ t)
    (h₀ : i₀ ≫ p₀ = 𝟙 _) (h₁ : i₁ ≫ p₁ = 𝟙 _) :
    IsIso (((λ_ t).inv ≫ 𝟙_ C ◁ (ρ_ t).inv ≫ (i₀ ⊗ₘ (i₁ ⊗ₘ 𝟙 (𝟙_ C)))) ≫
      (show (x ⊗ (x ⊗ 𝟙_ C)) ⟶ (x ⊗ (x ⊗ 𝟙_ C)) from lineExchange x (N := 2) 0 true) ≫
      ((p₁ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ C))) ≫ t ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ t).hom)) := by
  have key : ((i₀ ⊗ₘ (i₁ ⊗ₘ 𝟙 (𝟙_ C))) ≫ ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫
      (α_ x x (𝟙_ C)).hom)) ≫ (p₁ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ C))) =
      (α_ _ _ _).inv ≫ (β_ (𝟙_ C) t).hom ▷ 𝟙_ C ≫ (α_ _ _ _).hom := by
    simp only [Category.assoc, ← tensorHom_id]
    rw [associator_inv_naturality_assoc, ← associator_naturality,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp [BraidedCategory.braiding_naturality, h₀, h₁]
  rw [show (show (x ⊗ (x ⊗ 𝟙_ C)) ⟶ (x ⊗ (x ⊗ 𝟙_ C)) from lineExchange x (N := 2) 0 true) =
    ((α_ x x (𝟙_ C)).inv ≫ (β_ x x).hom ▷ 𝟙_ C ≫ (α_ x x (𝟙_ C)).hom) from lineExchange_two x]
  simp only [Category.assoc] at key ⊢
  rw [reassoc_of% key]
  infer_instance

/-- Twice the identity is not implementable on a subspace with a unit state. -/
theorem not_implementable_two (x : C) (N : ℕ)
    (K : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) (ψ : K)
    (hψ : totalNormSq (ψ : TotalState (chargeTensor (List.replicate N x))) = 1) :
    ¬ IsLineImplementable x N K (fun ψ => (2 : ℂ) • ψ) := by
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  rintro ⟨P, hP⟩
  have h := (hP ψ hψ).1
  simp only [Submodule.coe_smul, totalNormSq_eq_sum, Pi.smul_apply, stateNormSq_smul,
    ← Finset.mul_sum] at h hψ
  rw [hψ] at h
  norm_num at h

/-- **Charge is conserved**: no implementable map sends a state to one of another total
charge. -/
theorem not_implementable_change_charge (x : C) (N : ℕ)
    (K : Submodule ℂ (TotalState (chargeTensor (List.replicate N x)))) (W : K → K) (ψ : K)
    (c : SimpleClass C) (hψ : totalNormSq (ψ : TotalState (chargeTensor (List.replicate N x))) = 1)
    (hc : (ψ : TotalState (chargeTensor (List.replicate N x))) c = 0)
    (hW : (W ψ : TotalState (chargeTensor (List.replicate N x))) c ≠ 0) :
    ¬ IsLineImplementable x N K W := by
  classical
  rintro ⟨P, hP⟩
  obtain ⟨-, hsum, hend⟩ := hP ψ hψ
  have hzero : ∀ h : {h : List (SimpleClass C) // P.next h = none},
      lineNormSq (P.applyHistory LineOperation.effect h.1
        (Pi.single N (ψ : TotalState (chargeTensor (List.replicate N x))))) = 0 := by
    intro h
    obtain ⟨a, ha⟩ := hend h.1 h.2
    have h0 := applyHistory_sector_eq_zero c h.1 P
      (Pi.single N (ψ : TotalState (chargeTensor (List.replicate N x)))) (fun M => ?_) N
    · rw [ha, Pi.smul_apply, Pi.single_eq_same, Pi.smul_apply] at h0
      rw [ha, (smul_eq_zero.1 h0).resolve_right hW, zero_smul, lineNormSq_zero]
    · by_cases hM : M = N
      · subst hM
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hM]
        rfl
  exact one_ne_zero (hsum.unique (by simp only [hzero]; exact hasSum_zero))

omit [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The states of a code space have its total charge. -/
theorem codeSpace_sector (x y : C) (m n : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate n y))
    (Φ : TotalState (chargeTensor (List.replicate (n * m) x))) (hΦ : Φ ∈ codeSpace x y m n c t)
    (d : SimpleClass C) (hd : d ≠ c) : Φ d = 0 := by
  classical
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨f, rfl⟩ := h
    simp [Pi.single_eq_of_ne hd]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]

omit [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The states of a code space come through the given state of the charges of the blocks. -/
theorem codeSpace_factors (x y : C) (m n : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate n y))
    (Φ : TotalState (chargeTensor (List.replicate (n * m) x))) (hΦ : Φ ∈ codeSpace x y m n c t) :
    ∃ g, Φ c = t ≫ g := by
  classical
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨f, rfl⟩ := h
    exact ⟨blockProduct x y m n f, by simp⟩
  | zero => exact ⟨0, by rw [Limits.comp_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨g', hg'⟩ := hb
    exact ⟨g + g', by rw [Preadditive.comp_add, ← hg, ← hg']; rfl⟩
  | smul a b _ hb =>
    obtain ⟨g, hg⟩ := hb
    exact ⟨a • g, by rw [Linear.comp_smul, ← hg]; rfl⟩

omit [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The code space of one block, with an identification of the total charge with that of the
block, holds every state of the block with this total charge. -/
theorem codeSpace_one_block [DecidableEq (SimpleClass C)] (x : C) (m : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate 1 c.out))
    (ht : t = (ρ_ c.out).inv) (g : c.out ⟶ chargeTensor (List.replicate (1 * m) x)) :
    (Pi.single c g : TotalState (chargeTensor (List.replicate (1 * m) x))) ∈
      codeSpace x c.out m 1 c t := by
  subst ht
  refine Submodule.subset_span ⟨fun _ => g ≫ eqToHom (congrArg
    (fun N => chargeTensor (List.replicate N x)) (one_mul m)), ?_⟩
  rw [Subsingleton.elim (Classical.decEq (SimpleClass C)) ‹_›]
  refine congrArg (Pi.single c) ?_
  rw [blockProduct_one]
  refine ((ρ_ c.out).inv_hom_id_assoc _).trans ?_
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

omit [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] in
/-- The code space of blocks of one anyon each holds the state through which it is embedded: the
product of the identifications of the blocks is the identity. -/
theorem codeSpace_single_anyons [DecidableEq (SimpleClass C)] (x : C) (n : ℕ) (c : SimpleClass C)
    (t : c.out ⟶ chargeTensor (List.replicate n x)) :
    (Pi.single c (t ≫ eqToHom (congrArg (fun N => chargeTensor (List.replicate N x))
        (mul_one n).symm)) : TotalState (chargeTensor (List.replicate (n * 1) x))) ∈
      codeSpace x x 1 n c t := by
  refine Submodule.subset_span ⟨fun _ => (ρ_ x).inv, ?_⟩
  rw [Subsingleton.elim (Classical.decEq (SimpleClass C)) ‹_›]
  refine congrArg (Pi.single c) (congrArg (t ≫ ·) ?_)
  clear t
  induction n with
  | zero => rfl
  | succ n ih =>
    have key : ∀ (A B M : ℕ) (h : A = B) (e : 1 + A = M)
        (E : x ⊗ chargeTensor (List.replicate B x) = chargeTensor (List.replicate M x)),
        ((ρ_ x).inv ⊗ₘ (eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) h.symm))) ≫
          (lineSplit x 1 A).inv ≫
            eqToHom (congrArg (fun N => chargeTensor (List.replicate N x)) e) =
          eqToHom E := by
      rintro A _ _ rfl rfl E
      change ((ρ_ x).inv ⊗ₘ 𝟙 (chargeTensor (List.replicate A x))) ≫
        ((((α_ x (𝟙_ C) _).hom ≫ x ◁ (λ_ (chargeTensor (List.replicate A x))).hom) ≫
          eqToHom (congrArg chargeTensor (List.replicate_add 1 A x).symm)) ≫ 𝟙 _) = _
      rw [tensorHom_id]
      refine (congrArg (fun g => (ρ_ x).inv ▷ chargeTensor (List.replicate A x) ≫ g)
        (Category.comp_id _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      have h1 : (ρ_ x).inv ▷ chargeTensor (List.replicate A x) ≫ (α_ x (𝟙_ C) _).hom ≫
          x ◁ (λ_ (chargeTensor (List.replicate A x))).hom = 𝟙 _ := by monoidal
      exact (congrArg (fun g => g ≫ eqToHom (congrArg chargeTensor (List.replicate_add 1 A x).symm))
        h1).trans (Category.id_comp _)
    change ((ρ_ x).inv ⊗ₘ _) ≫ (lineSplit x 1 (n * 1)).inv ≫ eqToHom _ = _
    rw [ih]
    exact key (n * 1) n _ (mul_one n) (by omega) _

end Anyon.LineProtocolSanity

namespace Anyon.LineProtocolSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory PointedModel

attribute [local instance] uniqueLine uniqueUnit uniqueTensor

noncomputable section

/-- The charge `2` of the pointed model. -/
def g₂ : Z4 := g₁ * g₁

/-- An anyon of the pointed model which is in either of the charges `0` and `2`. -/
def twoCharges : A4 :=
  VecG.sigmaObj ![𝟙_ A4, δ g₂]

/-- The unit and the charge `2` are not isomorphic. -/
theorem unit_not_iso_g₂ : IsEmpty ((𝟙_ A4) ≅ δ g₂) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e (default : (δ g₂).ι)
  exact absurd (show (1 : Z4) = g₂ from hi) (by decide)

/-- A block of two anyons of the pointed model with an indefinite first charge is no fusion-tree
state. -/
theorem pointedModel_not_fusionTreeState :
    ∃ v : 𝟙_ A4 ⟶ chargeTensor (List.replicate 2 twoCharges),
      IsUnitState v ∧ ¬ IsFusionTreeState twoCharges v :=
  not_fusionTreeState_superposition twoCharges (δ g₂) unit_not_iso_g₂
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 0) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 0)
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 1) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 1)
    (VecG.sigmaι_sigmaπ_self _ 0) (VecG.sigmaι_sigmaπ_self _ 1)
    (VecG.sigmaι_sigmaπ_of_ne _ (by decide)) (VecG.sigmaι_sigmaπ_of_ne _ (by decide))
    (create g₂ g₂ (by decide)) fun h => by
      have h1 := val_create g₂ g₂ (by decide)
      rw [h] at h1
      exact zero_ne_one h1

/-- In the pointed model a pair of anyons in either of two charges, in a known unit state that is
no fusion-tree state, can be taken away for certain. -/
theorem pointedModel_remove_known_state :
    ∃ (Φ : TotalState (chargeTensor (List.replicate 2 twoCharges)))
      (op : LineOperation twoCharges),
      (∀ c, c ≠ SimpleClass.unit ℂ A4 → Φ c = 0) ∧ totalNormSq Φ = 1 ∧
      totalNormSq (op.effect (SimpleClass.unit ℂ A4) (Pi.single 2 Φ) 0) = 1 ∧
      ∀ (f : (SimpleClass.unit ℂ A4).out ⟶ 𝟙_ A4)
        (w : 𝟙_ A4 ⟶ chargeTensor (List.replicate 2 twoCharges)),
        Φ (SimpleClass.unit ℂ A4) = f ≫ w → ¬ IsFusionTreeState twoCharges w := by
  obtain ⟨v, hv, hn⟩ := pointedModel_not_fusionTreeState
  exact remove_known_state twoCharges v hv hn

/-- In the pointed model an anyon in charge `0` cannot be turned into one in charge `2`. -/
theorem pointedModel_not_implementable :
    ∃ (W : (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate 1 twoCharges)))) →
        (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate 1 twoCharges))))),
      (∀ ψ, totalNormSq (W ψ).1 = 1) ∧ ¬ IsLineImplementable twoCharges 1 ⊤ W := by
  classical
  have unit_state : ∀ (t : A4) [Simple t] (f : t ⟶ twoCharges) (g : twoCharges ⟶ t),
      f ≫ g = 𝟙 t → ∃ Φ : TotalState (chargeTensor (List.replicate 1 twoCharges)),
        totalNormSq Φ = 1 ∧ (∀ d, d ≠ SimpleClass.mk t → Φ d = 0) ∧
          Φ (SimpleClass.mk t) ≠ 0 := by
    intro t _ f g hfg
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
    have hne : e.hom ≫ f ≫ (ρ_ twoCharges).inv ≠ 0 := fun h => id_nonzero t <| by
      have h1 := congrArg (fun a => e.inv ≫ a ≫ (ρ_ twoCharges).hom ≫ g) h
      simpa [hfg] using h1
    obtain ⟨c, hc, hiso⟩ := exists_smul_isometry_of_ne_zero hne
    refine ⟨Pi.single (SimpleClass.mk t) (c • (e.hom ≫ f ≫ (ρ_ twoCharges).inv)), ?_,
      fun d hd => Pi.single_eq_of_ne hd _, ?_⟩
    · exact (PointsSanity.totalNormSq_single _ _).trans
        (stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul])))
    · erw [Pi.single_eq_same]
      exact smul_ne_zero hc hne
  have := IsFusion.simple_unit ℂ A4
  obtain ⟨ψ, hψ, hψ0, -⟩ := unit_state (𝟙_ A4) (VecG.sigmaι ![𝟙_ A4, δ g₂] 0)
    (VecG.sigmaπ ![𝟙_ A4, δ g₂] 0) (VecG.sigmaι_sigmaπ_self _ 0)
  obtain ⟨φ, hφ, -, hφ1⟩ := unit_state (δ g₂) (VecG.sigmaι ![𝟙_ A4, δ g₂] 1)
    (VecG.sigmaπ ![𝟙_ A4, δ g₂] 1) (VecG.sigmaι_sigmaπ_self _ 1)
  have hne : SimpleClass.mk (δ g₂) ≠ SimpleClass.mk (𝟙_ A4) := fun h => by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (δ g₂)
    obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ A4)
    exact unit_not_iso_g₂.false (e'.symm ≪≫ eqToIso (congrArg SimpleClass.out h.symm) ≪≫ e)
  exact ⟨fun _ => ⟨φ, Submodule.mem_top⟩, fun _ => hφ,
    not_implementable_change_charge twoCharges 1 ⊤ _ ⟨ψ, Submodule.mem_top⟩
      (SimpleClass.mk (δ g₂)) hψ (hψ0 _ hne) hφ1⟩

/-- A protocol does not see the state it is given: in the pointed model some map of two anyons
which does nothing or exchanges them, choosing between the two by the input, is not
implementable, although each of the two choices is. -/
theorem pointedModel_not_implementable_by_input :
    ∃ W : (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate 2 twoCharges)))) →
        (⊤ : Submodule ℂ (TotalState (chargeTensor (List.replicate 2 twoCharges)))),
      (∀ ψ, W ψ = ψ ∨ (W ψ).1 = applyTotal (lineExchange twoCharges (N := 2) 0 true) ψ.1) ∧
        ¬ IsLineImplementable twoCharges 2 ⊤ W := by
  let t : A4 := δ g₂
  let i₀ : 𝟙_ A4 ⟶ twoCharges := VecG.sigmaι ![𝟙_ A4, δ g₂] 0
  let p₀ : twoCharges ⟶ 𝟙_ A4 := VecG.sigmaπ ![𝟙_ A4, δ g₂] 0
  let i₁ : t ⟶ twoCharges := VecG.sigmaι ![𝟙_ A4, δ g₂] 1
  let p₁ : twoCharges ⟶ t := VecG.sigmaπ ![𝟙_ A4, δ g₂] 1
  have h₀ : i₀ ≫ p₀ = 𝟙 _ := VecG.sigmaι_sigmaπ_self _ 0
  have h₁ : i₁ ≫ p₁ = 𝟙 _ := VecG.sigmaι_sigmaπ_self _ 1
  have h₀₁ : i₀ ≫ p₁ = 0 := VecG.sigmaι_sigmaπ_of_ne _ (by decide)
  let f := (λ_ t).inv ≫ 𝟙_ A4 ◁ (ρ_ t).inv ≫ (i₀ ⊗ₘ (i₁ ⊗ₘ 𝟙 (𝟙_ A4)))
  let p := (p₁ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ A4))) ≫ t ◁ (λ_ (𝟙_ A4)).hom ≫ (ρ_ t).hom
  let g := (ρ_ t).inv ≫ t ◁ (λ_ (𝟙_ A4)).inv ≫ (i₁ ⊗ₘ (i₀ ⊗ₘ 𝟙 (𝟙_ A4)))
  have hpair : ∀ {a b a' b' : A4} (q : a ⟶ twoCharges) (r : b ⟶ twoCharges) (q' : twoCharges ⟶ a')
      (r' : twoCharges ⟶ b'), (q ⊗ₘ (r ⊗ₘ 𝟙 (𝟙_ A4))) ≫ (q' ⊗ₘ (r' ⊗ₘ 𝟙 (𝟙_ A4))) =
        (q ≫ q') ⊗ₘ ((r ≫ r') ⊗ₘ 𝟙 (𝟙_ A4)) := fun q r q' r' => by
    simp only [tensorHom_comp_tensorHom, Category.comp_id]
  have hfp : f ≫ p = 0 := by
    simp only [f, p, Category.assoc, reassoc_of% (hpair i₀ i₁ p₁ p₀), h₀₁]
    simp
  have hgp : g ≫ p = 𝟙 t := by
    simp only [g, p, Category.assoc, reassoc_of% (hpair i₁ i₀ p₁ p₀), h₀, h₁]
    simp
  refine exists_not_isLineImplementable_update (x := twoCharges) (N := 2)
    (lineExchange twoCharges (N := 2) 0 true) f g p (fun h => ?_) hfp
    (fun h => id_nonzero t (hgp.symm.trans h)) (fun h => ?_)
  · have := congrArg
      (· ≫ (p₀ ⊗ₘ (p₁ ⊗ₘ 𝟙 (𝟙_ A4))) ≫ 𝟙_ A4 ◁ (ρ_ t).hom ≫ (λ_ t).hom)
      (show f = (0 : t ⟶ twoCharges ⊗ (twoCharges ⊗ 𝟙_ A4)) from h)
    simp only [f, Category.assoc, reassoc_of% (hpair i₀ i₁ p₀ p₁), h₀, h₁, Limits.zero_comp] at this
    exact id_nonzero t (by simpa using this)
  · have hi := exchange_component twoCharges t i₀ p₀ i₁ p₁ h₀ h₁
    refine id_nonzero t ?_
    have h' : ((λ_ t).inv ≫ 𝟙_ A4 ◁ (ρ_ t).inv ≫ (i₀ ⊗ₘ (i₁ ⊗ₘ 𝟙 (𝟙_ A4)))) ≫
        (show (twoCharges ⊗ (twoCharges ⊗ 𝟙_ A4)) ⟶ (twoCharges ⊗ (twoCharges ⊗ 𝟙_ A4)) from
          lineExchange twoCharges (N := 2) 0 true) ≫
        ((p₁ ⊗ₘ (p₀ ⊗ₘ 𝟙 (𝟙_ A4))) ≫ t ◁ (λ_ (𝟙_ A4)).hom ≫ (ρ_ t).hom) = 0 := h
    rw [h'] at hi
    rw [← IsIso.hom_inv_id (0 : t ⟶ t), Limits.zero_comp]

/-- In the pointed model multiplication by the phase of the exchange is implementable on two
anyons. -/
theorem pointedModel_implementable_phase :
    IsLineImplementable (δ g₁) 2 ⊤ (fun ψ => Complex.I • ψ) :=
  implementable_phase _ _ _ Complex.norm_I

/-- In the pointed model the counterclockwise exchange of two charges `1` is the factor `i`. -/
theorem pointedModel_effect_exchange :
    ∀ Φ : TotalState (chargeTensor (List.replicate 2 (δ g₁))),
      (LineOperation.exchange (x := δ g₁) 2 0 true).effect (SimpleClass.unit ℂ A4)
        (Pi.single 2 Φ) 2 = Complex.I • Φ := by
  intro Φ
  rw [(effect_exchange_two (δ g₁) Φ).1]
  have h : ((α_ (δ g₁) (δ g₁) (𝟙_ A4)).inv ≫ (β_ (δ g₁) (δ g₁)).hom ▷ 𝟙_ A4 ≫
      (α_ (δ g₁) (δ g₁) (𝟙_ A4)).hom) = Complex.I • 𝟙 _ := val_ext (by
    simp only [val_comp, val_whiskerRight, val_associator, val_braiding, val_smul, val_id]
    rw [show ((δ g₁).deg default) = g₁ from rfl, exch_g₁]
    ring)
  funext c
  exact (congrArg (Φ c ≫ ·) h).trans ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg _
      (Category.comp_id _)))

/-- The place of a measurement matters: some state of three anyons, each in charge `0` or `2`, has
its last two in joint charge `0` for certain and its first two never. -/
theorem pointedModel_effect_measure_position :
    ∃ Φ : TotalState (chargeTensor (List.replicate 3 twoCharges)), Φ ≠ 0 ∧
      (LineOperation.measure (x := twoCharges) 3 1).effect (SimpleClass.unit ℂ A4)
        (Pi.single 3 Φ) 3 = Φ ∧
      (LineOperation.measure (x := twoCharges) 3 0).effect (SimpleClass.unit ℂ A4)
        (Pi.single 3 Φ) 3 = 0 := by
  classical
  obtain ⟨Φ, h, h1, h0⟩ := exists_adjacentProj_position twoCharges (δ g₂) unit_not_iso_g₂
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 0) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 0)
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 1) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 1)
    (VecG.sigmaι_sigmaπ_self _ 0) (VecG.sigmaι_sigmaπ_self _ 1)
  refine ⟨Φ, h, ?_, ?_⟩ <;> simp only [LineOperation.effect, Pi.single_eq_same]
  exacts [h1, h0]

/-- The place of an exchange matters: some state of three such anyons is kept by the exchange of
the last two and moved by that of the first two. -/
theorem pointedModel_effect_exchange_position :
    ∃ Φ : TotalState (chargeTensor (List.replicate 3 twoCharges)), Φ ≠ 0 ∧
      (LineOperation.exchange (x := twoCharges) 3 1 true).effect (SimpleClass.unit ℂ A4)
        (Pi.single 3 Φ) 3 = Φ ∧
      (LineOperation.exchange (x := twoCharges) 3 0 true).effect (SimpleClass.unit ℂ A4)
        (Pi.single 3 Φ) 3 ≠ Φ := by
  classical
  obtain ⟨Φ, h, h1, h0⟩ := exists_lineExchange_position twoCharges (δ g₂)
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 0) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 0)
    (VecG.sigmaι ![𝟙_ A4, δ g₂] 1) (VecG.sigmaπ ![𝟙_ A4, δ g₂] 1)
    (VecG.sigmaι_sigmaπ_self _ 0) (VecG.sigmaι_sigmaπ_self _ 1)
    (VecG.sigmaι_sigmaπ_of_ne _ (by decide))
  refine ⟨Φ, h, ?_, ?_⟩ <;> simp only [LineOperation.effect, if_true, Pi.single_eq_same]
  exacts [h1, h0]

/-- The place where a block is added matters: an anyon in charge `0` added behind an anyon in
charge `2` gives another state than the same anyon added before it. -/
theorem pointedModel_effect_create_position :
    ∃ (v : 𝟙_ A4 ⟶ chargeTensor (List.replicate 1 twoCharges))
      (hv : IsFusionTreeState twoCharges v)
      (Φ : TotalState (chargeTensor (List.replicate 1 twoCharges))),
      (LineOperation.create 1 0 v hv).effect (SimpleClass.unit ℂ A4) (Pi.single 1 Φ) 2 ≠
        (LineOperation.create 0 1 v hv).effect (SimpleClass.unit ℂ A4) (Pi.single 1 Φ) 2 := by
  classical
  have := IsFusion.simple_unit ℂ A4
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := A4)
  let t : A4 := δ g₂
  let i₀ : 𝟙_ A4 ⟶ twoCharges := VecG.sigmaι ![𝟙_ A4, δ g₂] 0
  let p₀ : twoCharges ⟶ 𝟙_ A4 := VecG.sigmaπ ![𝟙_ A4, δ g₂] 0
  let i₁ : t ⟶ twoCharges := VecG.sigmaι ![𝟙_ A4, δ g₂] 1
  let p₁ : twoCharges ⟶ t := VecG.sigmaπ ![𝟙_ A4, δ g₂] 1
  have h₀ : i₀ ≫ p₀ = 𝟙 _ := VecG.sigmaι_sigmaπ_self _ 0
  have h₁ : i₁ ≫ p₁ = 𝟙 _ := VecG.sigmaι_sigmaπ_self _ 1
  have h₀₁ : i₀ ≫ p₁ = 0 := VecG.sigmaι_sigmaπ_of_ne _ (by decide)
  let v : 𝟙_ A4 ⟶ chargeTensor (List.replicate 1 twoCharges) := i₀ ≫ (ρ_ twoCharges).inv
  have hv0 : v ≠ 0 := fun h => id_nonzero (𝟙_ A4) <| by
    have h' := congrArg (· ≫ (ρ_ twoCharges).hom ≫ p₀)
      (show i₀ ≫ (ρ_ twoCharges).inv = (0 : 𝟙_ A4 ⟶ twoCharges ⊗ 𝟙_ A4) from h)
    simpa [h₀] using h'
  obtain ⟨c, hc, hiso⟩ := exists_smul_isometry_of_ne_zero hv0
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso t
  have hv : IsFusionTreeState twoCharges (c • v) :=
    ⟨stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul])),
      .inr (.leaf (hasDefiniteCharge_all _ _))⟩
  let Φ : TotalState (chargeTensor (List.replicate 1 twoCharges)) :=
    Pi.single (SimpleClass.mk t) (e.hom ≫ i₁ ≫ (ρ_ twoCharges).inv)
  have hbehind : (LineOperation.create 1 0 (c • v) hv).effect (SimpleClass.unit ℂ A4)
      (Pi.single 1 Φ) 2 = applyTotal (insertBlock twoCharges 1 0 (c • v)) Φ := by
    simp only [LineOperation.effect, if_true]
    exact (Pi.single_eq_same (1 + (1 + 0)) _).trans (congrArg _ (Pi.single_eq_same (1 + 0) _))
  have hbefore : (LineOperation.create 0 1 (c • v) hv).effect (SimpleClass.unit ℂ A4)
      (Pi.single 1 Φ) 2 = applyTotal (insertBlock twoCharges 0 1 (c • v)) Φ := by
    simp only [LineOperation.effect, if_true]
    exact (Pi.single_eq_same (0 + (1 + 1)) _).trans (congrArg _ (Pi.single_eq_same (0 + 1) _))
  refine ⟨c • v, hv, Φ, fun h => ?_⟩
  have h1 := congrFun (hbehind.symm.trans (h.trans hbefore)) (SimpleClass.mk t)
  simp only [applyTotal, Φ, Pi.single_eq_same, (insertBlock_one _ _).1, (insertBlock_one _ _).2]
    at h1
  have h2 : (e.hom ≫ i₁ ≫ (ρ_ twoCharges).inv) ≫ twoCharges ◁ (c • i₀ ≫ (ρ_ twoCharges).inv) =
      (e.hom ≫ i₁ ≫ (ρ_ twoCharges).inv) ≫ (λ_ (twoCharges ⊗ 𝟙_ A4)).inv ≫
        (c • i₀ ≫ (ρ_ twoCharges).inv) ▷ (twoCharges ⊗ 𝟙_ A4) ≫
          (α_ twoCharges (𝟙_ A4) (twoCharges ⊗ 𝟙_ A4)).hom ≫
            twoCharges ◁ (λ_ (twoCharges ⊗ 𝟙_ A4)).hom := h1
  have h3 : (i₀ ≫ (ρ_ twoCharges).inv) ≫ p₁ ▷ 𝟙_ A4 = 0 := by
    rw [Category.assoc, ← rightUnitor_inv_naturality, reassoc_of% h₀₁, Limits.zero_comp]
  have h4 : ((e.hom ≫ i₁ ≫ (ρ_ twoCharges).inv) ≫
      twoCharges ◁ (c • i₀ ≫ (ρ_ twoCharges).inv)) ≫ p₁ ▷ (twoCharges ⊗ 𝟙_ A4) = 0 := by
    rw [h2]
    simp only [Category.assoc]
    rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      Linear.smul_comp, h3]
    simp
  have h5 : ((e.hom ≫ i₁ ≫ (ρ_ twoCharges).inv) ≫
      twoCharges ◁ (c • i₀ ≫ (ρ_ twoCharges).inv)) ≫ p₁ ▷ (twoCharges ⊗ 𝟙_ A4) =
        c • (e.hom ≫ (ρ_ t).inv ≫ t ◁ (i₀ ≫ (ρ_ twoCharges).inv)) := by
    simp only [Category.assoc]
    rw [whisker_exchange, ← rightUnitor_inv_naturality_assoc, reassoc_of% h₁]
    simp
  have h6 := congrArg (fun f => e.inv ≫ f ≫ t ◁ ((ρ_ twoCharges).hom ≫ p₀) ≫ (ρ_ t).hom)
    (h5.symm.trans h4)
  exact id_nonzero t (by simpa [h₀, hc, ← whiskerLeft_comp_assoc] using h6)

/-- In the pointed model exchanging or measuring two anyons sends the states of no anyons to
zero. -/
theorem pointedModel_effect_other_number :
    ∀ (c : SimpleClass A4) (Φ : TotalState (chargeTensor (List.replicate 0 (δ g₁)))),
      (LineOperation.exchange (x := δ g₁) 2 0 true).effect c (Pi.single 0 Φ) = 0 ∧
        (LineOperation.measure (x := δ g₁) 2 0).effect c (Pi.single 0 Φ) = 0 :=
  fun c Φ => ⟨effect_other_number _ c Φ (.exchange 2 0 true) two_ne_zero.symm,
    effect_other_number _ c Φ (.measure 2 0) two_ne_zero.symm⟩

/-- In the pointed model twice the identity is not implementable. -/
theorem pointedModel_not_implementable_two :
    ¬ IsLineImplementable (δ g₁) 0 ⊤ (fun ψ => (2 : ℂ) • ψ) := by
  classical
  have := IsFusion.simple_unit ℂ A4
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ A4)
  have hne : e.hom ≠ 0 := fun h => id_nonzero (𝟙_ A4) (by rw [← e.inv_hom_id, h, Limits.comp_zero])
  obtain ⟨c, -, hiso⟩ := exists_smul_isometry_of_ne_zero hne
  refine not_implementable_two _ 0 ⊤
    ⟨Pi.single (SimpleClass.mk (𝟙_ A4)) (c • e.hom), Submodule.mem_top⟩ ?_
  exact (PointsSanity.totalNormSq_single _ _).trans
    (stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul])))

/-- In the pointed model the empty block in its only state is a fusion-tree state, and zero is
none. -/
theorem pointedModel_fusionTreeState_empty :
    ∀ x : A4, IsFusionTreeState (k := 0) x (𝟙 (𝟙_ A4)) ∧
      ∀ k, ¬ IsFusionTreeState x (0 : 𝟙_ A4 ⟶ chargeTensor (List.replicate k x)) :=
  fun x => fusionTreeState_empty x

/-- In the pointed model the states of code spaces come through the given state of the charges. -/
theorem pointedModel_codeSpace_factors :
    ∀ (x y : A4) (m n : ℕ) (c : SimpleClass A4)
      (t : c.out ⟶ chargeTensor (List.replicate n y))
      (Φ : TotalState (chargeTensor (List.replicate (n * m) x))),
      Φ ∈ codeSpace x y m n c t → ∃ g, Φ c = t ≫ g :=
  fun x y m n c t Φ hΦ => codeSpace_factors x y m n c t Φ hΦ

/-- In the pointed model the states of code spaces vanish outside the given total charge. -/
theorem pointedModel_codeSpace_sector :
    ∀ (x y : A4) (m n : ℕ) (c : SimpleClass A4)
      (t : c.out ⟶ chargeTensor (List.replicate n y))
      (Φ : TotalState (chargeTensor (List.replicate (n * m) x))),
      Φ ∈ codeSpace x y m n c t → ∀ d, d ≠ c → Φ d = 0 :=
  fun x y m n c t Φ hΦ => codeSpace_sector x y m n c t Φ hΦ

/-- In the pointed model a primitive operation with the unit outcome either annihilates a unit
state of no anyons or keeps its norm: blocks are added and removed in unit states. -/
theorem pointedModel_effect_no_anyons :
    ∀ (op : LineOperation (δ g₁))
      (ψ : TotalState (chargeTensor (List.replicate 0 (δ g₁)))), totalNormSq ψ = 1 →
      op.effect (SimpleClass.unit ℂ A4) (Pi.single 0 ψ) = 0 ∨
        lineNormSq (op.effect (SimpleClass.unit ℂ A4) (Pi.single 0 ψ)) = 1 := by
  classical
  have := IsFusion.simple_unit ℂ A4
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := A4)
  have := Fintype.ofFinite (SimpleClass A4)
  intro op ψ hψ
  have happ : ∀ {X Y : A4} (f : X ⟶ Y), applyTotal f (0 : TotalState X) = 0 :=
    fun f => funext fun c => Limits.zero_comp
  have hnorm : ∀ {X : A4} (f : chargeTensor (List.replicate 0 (δ g₁)) ⟶ X),
      f ≫ dagger f = 𝟙 _ → totalNormSq (applyTotal f ψ) = 1 := fun f hf => by
    simp only [totalNormSq_eq_sum, applyTotal, stateNormSq_comp_isometry _ hf]
    rwa [← totalNormSq_eq_sum]
  rcases op with ⟨N, i, ε⟩ | ⟨N, i⟩ | ⟨p, q, v, hv⟩ | ⟨p, q, v, hv⟩
  · left
    have hN : N ≠ 0 := fun h => by subst h; exact i.elim0
    simp [LineOperation.effect, Pi.single_eq_of_ne hN, happ]
  · left
    have hN : N ≠ 0 := fun h => by subst h; exact i.elim0
    simp [LineOperation.effect, Pi.single_eq_of_ne hN, happ]
  · by_cases h : p + q = 0
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      right
      simp only [LineOperation.effect, if_pos, lineNormSq_single]
      erw [Pi.single_eq_same]
      exact hnorm _ (insertBlock_comp_dagger _ 0 0 hv.1)
    · left
      simp [LineOperation.effect, Pi.single_eq_of_ne h, happ]
  · rename_i k
    by_cases h : p + (k + q) = 0
    · obtain ⟨rfl, rfl, rfl⟩ : p = 0 ∧ k = 0 ∧ q = 0 := by omega
      right
      simp only [LineOperation.effect, if_pos, lineNormSq_single]
      erw [Pi.single_eq_same]
      refine hnorm _ ?_
      have hi := insertBlock_comp_dagger (δ g₁) 0 0 (v := v) hv
      let _ : Unique (chargeTensor (List.replicate (0 + 0) (δ g₁))).ι := uniqueUnit
      let _ : Unique (chargeTensor (List.replicate (0 + (0 + 0)) (δ g₁))).ι := uniqueUnit
      have h' : dagger (insertBlock (δ g₁) 0 0 v) ≫ insertBlock (δ g₁) 0 0 v = 𝟙 _ := by
        refine val_ext ?_
        rw [val_comp, mul_comm, ← val_comp, hi, val_id]
      exact (congrArg (dagger _ ≫ ·) (dagger_dagger _)).trans h'
    · left
      simp [LineOperation.effect, Pi.single_eq_of_ne h, happ]

end

end Anyon.LineProtocolSanity

namespace Anyon.LineProtocolSanity

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open FSymbol.SU2Four

attribute [local instance] Model.isCStarFusion Model.simple_realization_X

noncomputable section

/-- A definite charge of an interval of three anyons is one of every multiple. -/
theorem comp_intervalProj_of_smul {t : Model} {X : Model}
    {v : t ⟶ X} {z : ℂ} (hz : z ≠ 0) (P : X ⟶ X) (h : (z • v) ≫ P = z • v) : v ≫ P = v := by
  refine smul_right_injective _ hz ?_
  simpa [Linear.smul_comp] using h

/-- A state fixed by a conjugated map is carried to one fixed by the map. -/
theorem comp_of_conj {t X Y : Model} (e : X ≅ Y) (P : Y ⟶ Y) {v : t ⟶ X}
    (h : v ≫ e.hom ≫ P ≫ e.inv = v) : (v ≫ e.hom) ≫ P = v ≫ e.hom := by
  conv_rhs => rw [← h]
  simp

/-- In `SU(2)₄` some state of three anyons `ε` of total charge `ε` is no fusion-tree state: it
is a superposition in both trees. -/
theorem su2Four_not_fusionTreeState :
    ∃ v : Model.realization.X 1 ⟶ chargeTensor (List.replicate 3 (Model.realization.X 1)),
      IsUnitState v ∧ ¬ IsFusionTreeState (Model.realization.X 1) v := by
  obtain ⟨u, hu0, hu⟩ := Model.exists_no_definite_pair
  obtain ⟨z, hz, hiso⟩ := exists_smul_isometry_of_ne_zero hu0
  refine ⟨z • u, stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul])),
    fun h => ?_⟩
  rcases fusionTree_three (h.2.resolve_left (by norm_num)) with ⟨l, hl, c, hc⟩ | ⟨l, hl, c, hc⟩
  · obtain rfl : l = 1 := by omega
    have hc' := comp_intervalProj_of_smul hz (intervalProj _ c 0 2 1)
      (((congrArg ((z • u) ≫ ·) (Category.id_comp _)).symm.trans hc).trans (Category.comp_id _))
    exact (hu c).1 (comp_of_conj Model.threeLeft _
      ((congrArg (u ≫ ·) (intervalProj_front _ c)).symm.trans hc'))
  · obtain rfl : l = 0 := by omega
    have hc' := comp_intervalProj_of_smul hz (intervalProj _ c 1 2 0)
      (((congrArg ((z • u) ≫ ·) (Category.id_comp _)).symm.trans hc).trans (Category.comp_id _))
    exact (hu c).2 (comp_of_conj Model.threeRight _
      ((congrArg (u ≫ ·) (intervalProj_back _ c)).symm.trans hc'))

/-- In `SU(2)₄` some fusion-tree state of three anyons `ε` of total charge `ε` pairs the last two
and leaves the first two without a definite charge. -/
theorem su2Four_fusionTreeState_right :
    ∃ v : Model.realization.X 1 ⟶ chargeTensor (List.replicate 3 (Model.realization.X 1)),
      IsFusionTreeState (Model.realization.X 1) v ∧
        ¬ HasDefiniteCharge (Model.realization.X 1) v 0 2 := by
  obtain ⟨u, hu0, hu, c₀, hc₀⟩ := Model.exists_right_definite_pair
  obtain ⟨z, hz, hiso⟩ := exists_smul_isometry_of_ne_zero hu0
  have hb : HasDefiniteCharge (Model.realization.X 1) (k := 3) (z • u) 1 2 := by
    refine ⟨0, rfl, c₀, ?_⟩
    refine (congrArg ((z • u) ≫ ·) (Category.id_comp _)).trans
      (((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (z • ·) ?_)).trans (Category.comp_id _).symm)
    refine (congrArg (u ≫ ·) (intervalProj_back _ c₀)).trans ?_
    change u ≫ Model.threeRight.hom ≫ _ ≫ Model.threeRight.inv = u
    rw [← Category.assoc, ← Category.assoc, hc₀, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  refine ⟨z • u, ⟨stateNormSq_eq_of_comp_dagger
    (hiso.trans (by rw [Complex.ofReal_one, one_smul])), Or.inr (.node (j := 1) (l := 2)
      (.leaf (hasDefiniteCharge_one _ _ (by omega)))
      (.node (j := 1) (l := 1) (.leaf (hasDefiniteCharge_one _ _ (by omega)))
        (.leaf (hasDefiniteCharge_one _ _ (by omega))) hb)
      (hasDefiniteCharge_all _ _))⟩, ?_⟩
  rintro ⟨l, hl, c, hc⟩
  obtain rfl : l = 1 := by omega
  have hc' := comp_intervalProj_of_smul hz (intervalProj _ c 0 2 1)
    (((congrArg ((z • u) ≫ ·) (Category.id_comp _)).symm.trans hc).trans (Category.comp_id _))
  exact hu c (comp_of_conj Model.threeLeft _
    ((congrArg (u ≫ ·) (intervalProj_front _ c)).symm.trans hc'))

/-- The source's qutrit: `Hom(y, ε^⊗4)` has dimension three. -/
theorem su2Four_qutrit_finrank :
    Module.finrank ℂ (Model.realization.X 2 ⟶
      chargeTensor (List.replicate 4 (Model.realization.X 1))) = 3 := by
  refine (FusionMat.finrank_unitObj_hom (k := ℂ) (2 : Fin 5) _).trans ?_
  decide +kernel

/-- The source's basis of the qutrit: for `(a, b)` each of `(y, y)`, `(1, y)` and `(y, 1)` some
fusion-tree state of four anyons `ε` of total charge `y` has the pairs in the charges `a`, `b`. -/
theorem su2Four_qutrit_basis (a b : Fin 5) (hab : (a, b) = (2, 2) ∨ (a, b) = (0, 2) ∨ (a, b) =
    (2, 0)) :
    ∃ v : Model.realization.X 2 ⟶ chargeTensor (List.replicate 4 (Model.realization.X 1)),
      IsFusionTreeState (Model.realization.X 1) v ∧
        v ≫ intervalProj _ (SimpleClass.mk (Model.realization.X a)) 0 2 2 = v ∧
        v ≫ intervalProj _ (SimpleClass.mk (Model.realization.X b)) 2 2 0 = v := by
  have hN : fusion 1 1 a ∧ fusion 1 1 b ∧ fusion a b 2 := by
    rcases hab with h | h | h <;> cases h <;> decide
  let f : Model.realization.X a ⟶ chargeTensor (List.replicate 2 (Model.realization.X 1)) :=
      Model.realization.v 1 1 a ≫ Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).inv
  let g : Model.realization.X b ⟶ chargeTensor (List.replicate 2 (Model.realization.X 1)) :=
      Model.realization.v 1 1 b ≫ Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).inv
  have hf : f ≫ Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).hom ≫ Model.realization.w 1
      1 a = 𝟙 _ := by
    simp only [f]
    exact ((Category.assoc _ _ _).trans (congrArg (Model.realization.v 1 1 a ≫ ·)
      (whiskerLeft_inv_hom_assoc _ _ _))).trans (Model.realization.v_w _ _ _ hN.1)
  have hg : g ≫ Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).hom ≫ Model.realization.w 1
      1 b = 𝟙 _ := by
    simp only [g]
    exact ((Category.assoc _ _ _).trans (congrArg (Model.realization.v 1 1 b ≫ ·)
      (whiskerLeft_inv_hom_assoc _ _ _))).trans (Model.realization.v_w _ _ _ hN.2.1)
  have hne : Model.realization.v a b 2 ≫ (f ⊗ₘ g) ≫ (lineSplit (Model.realization.X 1) 2 2).inv ≠
      0 := by
    intro h0
    have h := congrArg (fun e => e ≫ (lineSplit (Model.realization.X 1) 2 2).hom ≫
      ((Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).hom ≫ Model.realization.w 1 1 a) ⊗ₘ
          (Model.realization.X 1 ◁ (ρ_ (Model.realization.X 1)).hom ≫ Model.realization.w 1 1 b)) ≫
        Model.realization.w a b 2) h0
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.zero_comp] at h
    rw [tensorHom_comp_tensorHom_assoc, hf, hg, id_tensorHom_id, Category.id_comp,
      Model.realization.v_w _ _ _ hN.2.2] at h
    exact id_nonzero (Model.realization.X 2) h
  obtain ⟨z, -, hiso⟩ := exists_smul_isometry_of_ne_zero hne
  let w := z • Model.realization.v a b 2
  have hw : z • (Model.realization.v a b 2 ≫ (f ⊗ₘ g) ≫ (lineSplit (Model.realization.X 1) 2
      2).inv) =
      w ≫ (f ⊗ₘ g) ≫ (lineSplit (Model.realization.X 1) 2 2).inv := (Linear.smul_comp _ _ _ _ _
          _).symm
  rw [hw] at hiso
  refine ⟨w ≫ (f ⊗ₘ g) ≫ (lineSplit (Model.realization.X 1) 2 2).inv, fusionTreeState_two_pairs _
      _ _ _ f g w
    (stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul]))), ?_, ?_⟩
  · rw [intervalProj_zero_left]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, comp_chargeProj_mk, Category.comp_id]
  · rw [intervalProj_zero_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_chargeProj_mk, Category.comp_id]

/-- The source's space of four anyons `ε` of total charge `1` has dimension two. -/
theorem su2Four_qubit_finrank :
    Module.finrank ℂ (Model.realization.X 0 ⟶
      chargeTensor (List.replicate 4 (Model.realization.X 1))) = 2 := by
  refine (FusionMat.finrank_unitObj_hom (k := ℂ) (0 : Fin 5) _).trans ?_
  decide +kernel

/-- The code space of one of the source's qutrits, through a unit state of its charge, has
dimension three, and that of four anyons of total charge `1` has dimension two. -/
theorem su2Four_codeSpace_one_block :
    (∀ (c : SimpleClass Model) (t : c.out ⟶ chargeTensor (List.replicate 1 (Model.realization.X 2))),
      IsUnitState t → Module.finrank ℂ
          (codeSpace (Model.realization.X 1) (Model.realization.X 2) 4 1 c t) = 3) ∧
    ∀ (c : SimpleClass Model) (t : c.out ⟶ chargeTensor (List.replicate 1 (Model.realization.X 0))),
      IsUnitState t → Module.finrank ℂ
          (codeSpace (Model.realization.X 1) (Model.realization.X 0) 4 1 c t) = 2 :=
  ⟨fun c t ht => by rw [finrank_codeSpace _ _ 4 1 c t ht, su2Four_qutrit_finrank, pow_one],
    fun c t ht => by rw [finrank_codeSpace _ _ 4 1 c t ht, su2Four_qubit_finrank, pow_one]⟩

/-- The code space of two of the source's qutrits, through a unit state of their charges, has
dimension nine. -/
theorem su2Four_codeSpace_two_qutrits :
    (∀ (c : SimpleClass Model)
      (t : c.out ⟶ chargeTensor (List.replicate 2 (Model.realization.X 2))), IsUnitState t →
        Module.finrank ℂ
          (codeSpace (Model.realization.X 1) (Model.realization.X 2) 4 2 c t) = 9) ∧
      ∃ (c : SimpleClass Model)
        (t : c.out ⟶ chargeTensor (List.replicate 2 (Model.realization.X 2))), IsUnitState t := by
  refine ⟨fun c t ht => finrank_codeSpace_two_of_three _ _ 4 su2Four_qutrit_finrank c t ht, ?_⟩
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (Model.realization.X 0)
  have hne : e.hom ≫ Model.realization.v 2 2 0 ≫
      Model.realization.X 2 ◁ (ρ_ (Model.realization.X 2)).inv ≠ 0 := fun h0 => by
    have hN : fusion 2 2 0 := by decide
    exact Model.realization.v_ne_zero hN ((cancel_mono (whiskerLeftIso _ (ρ_ _).symm).hom).1
      (((cancel_epi e.hom).1 (h0.trans Limits.comp_zero.symm)).trans Limits.zero_comp.symm))
  obtain ⟨z, -, hiso⟩ := exists_smul_isometry_of_ne_zero hne
  exact ⟨_, z • (e.hom ≫ Model.realization.v 2 2 0 ≫
      Model.realization.X 2 ◁ (ρ_ (Model.realization.X 2)).inv),
    stateNormSq_eq_of_comp_dagger (hiso.trans (by rw [Complex.ofReal_one, one_smul]))⟩

/-- In `SU(2)₄` the states of any number of anyons `ε` of any simple total charge have an
orthonormal basis of fusion-tree states. -/
theorem su2Four_fusionTreeState_basis (k : ℕ) (t : Model) [Simple t] :
    ∃ b : Module.Basis
        (Fin (Module.finrank ℂ (t ⟶ chargeTensor (List.replicate k (Model.realization.X 1))))) ℂ
        (t ⟶ chargeTensor (List.replicate k (Model.realization.X 1))),
      (∀ i, IsFusionTreeState (Model.realization.X 1) (b i)) ∧
        ∀ i j, b i ≫ dagger (b j) = if i = j then 𝟙 t else 0 :=
  exists_orthonormal_fusionTreeState (Model.realization.X 1) t k

/-- In `SU(2)₄` the constant map of a plane of four anyons `ε` is implementable, although a
protocol for it has to tell two orthogonal states apart by a measurement and correct by the
outcome. -/
theorem su2Four_implementable_reset :
    ∃ (K : Submodule ℂ (TotalState (chargeTensor (List.replicate 4 (Model.realization.X 1)))))
      (φ ψ χ : K), LinearIndependent ℂ ![ψ, χ] ∧
        IsLineImplementable (Model.realization.X 1) 4 K (fun _ => φ) := by
  obtain ⟨S, v, K, φ, hS, -, -, ⟨E, -, hmem, hli⟩, hW⟩ := Model.exists_reset
  classical
  obtain ⟨c, d, hcd, hSeq⟩ := Finset.card_eq_two.1 hS
  let c' : S := ⟨c, by simp [hSeq]⟩
  let d' : S := ⟨d, by simp [hSeq]⟩
  refine ⟨K, φ, ⟨_, hmem c'⟩, ⟨_, hmem d'⟩, ?_, hW⟩
  refine LinearIndependent.of_comp K.subtype ?_
  have h := hli.comp ![c', d'] fun i j hij => by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd (congrArg Subtype.val hij) hcd |
        exact absurd (congrArg Subtype.val hij.symm) hcd
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- In `SU(2)₄` the exchange of the first two anyons of a qutrit has two different eigenvalues
there, so the implementable gate it gives is no phase. -/
theorem su2Four_exchange_gate :
    ∃ (v w : Model.realization.X 2 ⟶ chargeTensor (List.replicate 4 (Model.realization.X 1)))
      (r s : ℂ), v ≠ 0 ∧ w ≠ 0 ∧ r ≠ s ∧
        v ≫ lineExchange (Model.realization.X 1) ⟨0, by decide⟩ true = r • v ∧
        w ≫ lineExchange (Model.realization.X 1) ⟨0, by decide⟩ true = s • w :=
  Model.exists_qutrit_exchange

end

end Anyon.LineProtocolSanity
