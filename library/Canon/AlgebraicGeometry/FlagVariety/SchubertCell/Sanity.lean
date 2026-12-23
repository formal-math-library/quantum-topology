import Canon.AlgebraicGeometry.FlagVariety.SchubertCell
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Group

open MulAction

variable {G : Type*} [Group G]

namespace FlagVariety

variable (B T : Subgroup G)

/-- The relative position of `gB, hB` is the double coset `B g⁻¹h B`. -/
theorem relativePosition_coe (g h : G) :
    relativePosition (g : FlagVariety B) (h : FlagVariety B) = DoubleCoset.mk B B (g⁻¹ * h) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul B g
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul B h
  rw [relativePosition, ha, hb, DoubleCoset.eq]
  exact ⟨(a : G), a.2, (b : G)⁻¹, inv_mem b.2, by group⟩

/-- For `T ≤ B` the Schubert cell of the identity is the single point `{B}`. -/
theorem schubertCell_one (hT : T ≤ B) : schubertCell B T 1 = {((1 : G) : FlagVariety B)} := by
  ext x
  simp only [schubertCell, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, b, rfl⟩
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hn
    change (b : G) • ((n : G) : FlagVariety B) = _
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_one]
    exact inv_mem (mul_mem b.2 (hT hn))
  · rintro rfl
    exact ⟨1, QuotientGroup.mk_one _, by simp⟩

/-- `gB ∈ X_w` iff `gB` is in relative position `w` (some representative `ṅ`) from the base
point `B`: the cell is `B ṅ B / B`, not `B ṅ⁻¹ B / B`. -/
theorem coe_mem_schubertCell_iff (w : T.weylGroup) (g : G) :
    (g : FlagVariety B) ∈ schubertCell B T w ↔ ∃ n : Subgroup.normalizer (T : Set G),
      QuotientGroup.mk n = w ∧
        relativePosition ((1 : G) : FlagVariety B) g = DoubleCoset.mk B B (n : G) := by
  simp only [schubertCell, Set.mem_ofPred_eq, relativePosition_coe, inv_one, one_mul]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨b, hb⟩
    change (b : G) • ((n : G) : FlagVariety B) = (g : FlagVariety B) at hb
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hb
    exact ⟨(b : G)⁻¹, inv_mem b.2, (((b : G) * n)⁻¹ * g)⁻¹, inv_mem hb, by group⟩
  · rintro ⟨h, hh, k, hk, e⟩
    refine ⟨⟨h⁻¹, inv_mem hh⟩, ?_⟩
    change (h⁻¹ : G) • ((n : G) : FlagVariety B) = (g : FlagVariety B)
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, e]
    convert inv_mem hk using 1
    group

/-- For `T ≤ B` and points closed, the Schubert variety of the identity is `{B}`. -/
theorem schubertVariety_one [TopologicalSpace (FlagVariety B)] [T1Space (FlagVariety B)]
    (hT : T ≤ B) : schubertVariety B T 1 = {((1 : G) : FlagVariety B)} := by
  rw [schubertVariety, schubertCell_one B T hT, closure_singleton]

/-- The Schubert variety is closed. -/
theorem isClosed_schubertVariety [TopologicalSpace (FlagVariety B)] (w : T.weylGroup) :
    IsClosed (schubertVariety B T w) :=
  isClosed_closure

/-- The Schubert cell lies in its Schubert variety. -/
theorem schubertCell_subset_schubertVariety [TopologicalSpace (FlagVariety B)]
    (w : T.weylGroup) : schubertCell B T w ⊆ schubertVariety B T w :=
  subset_closure

/-- `G` itself has an open orbit on `G/B`: the whole flag variety. -/
theorem openOrbit_flagVariety [TopologicalSpace (FlagVariety B)] :
    openOrbit G (FlagVariety B) = Set.univ := by
  ext x
  simp [openOrbit, orbit_eq_univ]

end FlagVariety

section OpenOrbit

/-- The `ℝˣ`-orbit of `x ≠ 0` in `ℝ` is `ℝ ∖ {0}`. -/
theorem orbit_units_real (x : ℝ) (hx : x ≠ 0) : orbit ℝˣ x = {0}ᶜ := by
  ext y
  simp only [mem_orbit_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Units.smul_def,
    smul_eq_mul]
  constructor
  · rintro ⟨u, rfl⟩
    exact mul_ne_zero u.ne_zero hx
  · intro hy
    exact ⟨Units.mk0 (y / x) (div_ne_zero hy hx), by simp [div_mul_cancel₀ _ hx]⟩

/-- The `ℝˣ`-orbit of `0` is `{0}`. -/
theorem orbit_units_real_zero : orbit ℝˣ (0 : ℝ) = {0} := by
  ext y
  simp [mem_orbit_iff, eq_comm]

/-- The open orbit of `ℝˣ` on `ℝ` (usual topology) is `ℝ ∖ {0}`; the closed orbit `{0}` is not. -/
theorem openOrbit_units_real : openOrbit ℝˣ ℝ = {0}ᶜ := by
  ext x
  simp only [openOrbit, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases hx : x = 0
  · subst hx
    rw [orbit_units_real_zero]
    simpa using not_isOpen_singleton (0 : ℝ)
  · rw [orbit_units_real x hx]
    simp [hx]

/-- Non-instance: for the indiscrete topology on `ℝ` every `ℝˣ`-orbit is dense but none is open,
so there is no open orbit. -/
theorem openOrbit_units_real_indiscrete : @openOrbit ℝˣ ℝ _ _ ⊤ = ∅ := by
  ext x
  simp only [openOrbit, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    TopologicalSpace.isOpen_top_iff]
  rintro (h | h)
  · have hx : x ∈ orbit ℝˣ x := mem_orbit_self x
    rw [h] at hx
    exact hx
  · by_cases hx : x = 0
    · subst hx
      rw [orbit_units_real_zero] at h
      exact one_ne_zero (Set.mem_singleton_iff.1 (Set.eq_univ_iff_forall.1 h 1))
    · rw [orbit_units_real x hx] at h
      exact Set.eq_univ_iff_forall.1 h 0 (Set.mem_singleton 0)

end OpenOrbit

namespace CoxeterSystem

variable {ι W : Type*} [Group W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)

/-- `W(0) = {e}`. -/
theorem elementsOfLength_zero : cs.elementsOfLength 0 = {1} := by
  ext w
  simp [elementsOfLength, cs.length_eq_zero_iff]

/-- Each simple reflection lies in `W(1)`. -/
theorem simple_mem_elementsOfLength_one (i : ι) : cs.simple i ∈ cs.elementsOfLength 1 :=
  cs.length_simple i

/-- For finite `W`, `Σ_j |W(j)| = |W|`. -/
theorem sum_ncard_elementsOfLength [Fintype W] :
    ∑ j ∈ Finset.univ.image cs.length, (cs.elementsOfLength j).ncard = Fintype.card W := by
  classical
  have h : ∀ j, cs.elementsOfLength j = ↑(Finset.univ.filter fun w => cs.length w = j) := by
    intro j
    ext w
    simp [elementsOfLength]
  simp_rw [h, Set.ncard_coe_finset]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_image cs.length (Finset.univ : Finset W)]

/-- The Bruhat order raises length. -/
theorem length_le_of_bruhatLE {v w : W} (h : cs.BruhatLE v w) : cs.length v ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨t, -, -, hlt⟩ := hbc
    exact ih.trans hlt.le

/-- The identity is the least element of the Bruhat order. -/
theorem bruhatLE_one (w : W) : cs.BruhatLE 1 w := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length w = n := ⟨_, rfl⟩
  induction n generalizing w with
  | zero =>
    rw [cs.length_eq_zero_iff] at hn
    subst hn
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hw : w ≠ 1 := by
      rintro rfl
      simp at hn
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
    have hi' := cs.isRightDescent_iff.1 hi
    exact (ih (w * cs.simple i) (by omega)).tail
      ⟨cs.simple i, cs.isReflection_simple i, by simp [mul_assoc], hi⟩

/-- For `Θ = Π` there is a single coset `W_Θ\W`, and a compatible linear order exists. -/
theorem bruhatCompatibleOrder_univ :
    Subsingleton (Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Set.univ))) ∧
      Nonempty (cs.BruhatCompatibleOrder Set.univ) := by
  have htop : cs.parabolicSubgroup Set.univ = ⊤ := by
    rw [parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]
  have hs : Subsingleton (Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Set.univ))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun v w =>
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by rw [htop]; exact Subgroup.mem_top _))⟩
  refine ⟨hs, ⟨⟨LinearOrder.lift' (fun _ => (0 : ℕ)) (fun a b _ => Subsingleton.elim a b),
    fun v w _ => ?_⟩⟩⟩
  rw [Subsingleton.elim (Quotient.mk _ w) (Quotient.mk _ v)]
  exact le_refl (0 : ℕ)

/-- In every compatible order the coset `W_Θ` of the identity is the least element. -/
theorem BruhatCompatibleOrder.one_le {Θ : Set ι} (o : cs.BruhatCompatibleOrder Θ) (w : W) :
    o.order.le (Quotient.mk _ 1) (Quotient.mk _ w) :=
  o.le_of_bruhatLE _ _ (cs.bruhatLE_one w)

/-- For `Θ = ∅` every compatible order puts `e` strictly below `s_i`. -/
theorem BruhatCompatibleOrder.one_lt_simple (o : cs.BruhatCompatibleOrder ∅) (i : ι) :
    o.order.lt (Quotient.mk _ 1) (Quotient.mk _ (cs.simple i)) := by
  refine @lt_of_le_of_ne _ o.order.toPartialOrder _ _ (o.one_le cs _) ?_
  intro h
  have h' : cs.simple i * 1⁻¹ ∈ cs.parabolicSubgroup ∅ :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  simp only [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot,
    inv_one, mul_one] at h'
  simpa [h'] using cs.length_simple i

/-- A Bruhat relation `v ≤ w` is an equality or strictly raises the length. -/
theorem eq_or_length_lt_of_bruhatLE {v w : W} (h : cs.BruhatLE v w) :
    v = w ∨ cs.length v < cs.length w := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    obtain ⟨t, -, -, hlt⟩ := hbc
    rcases ih with rfl | h
    · exact Or.inr hlt
    · exact Or.inr (h.trans hlt)

/-- For `Θ = ∅` the chosen representative of the coset of `v` is `v` itself. -/
theorem out_mk_parabolicSubgroup_empty (v : W) :
    (Quotient.mk (QuotientGroup.rightRel (cs.parabolicSubgroup ∅)) v).out = v := by
  have h := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out (s := QuotientGroup.rightRel (cs.parabolicSubgroup ∅)) v)
  simp only [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
    Subgroup.mem_bot, mul_inv_eq_one] at h
  exact h.symm

/-- The key of a coset `W_∅ w = {w}`: `(ℓ(w), w)` in `ℕ ×ₗ Cardinal`, `w` embedded by some
injection into the cardinals (a tie-break between elements of equal length). -/
noncomputable def lengthKey (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup ∅))) :
    ℕ ×ₗ Cardinal :=
  toLex (cs.length C.out, embeddingToCardinal C.out)

/-- The key `(ℓ(w), w)` determines the coset. -/
theorem lengthKey_injective : Function.Injective cs.lengthKey := by
  intro C D h
  have h2 := congrArg (fun p => (ofLex p).2) h
  simp only [lengthKey, ofLex_toLex] at h2
  rw [← Quotient.out_eq C, ← Quotient.out_eq D, embeddingToCardinal.injective h2]

/-- For any Coxeter system and `Θ = ∅`, ordering `W_∅\W = W` by length, ties broken by the
key, is Bruhat-compatible. -/
noncomputable def BruhatCompatibleOrder.lengthOrder : cs.BruhatCompatibleOrder ∅ where
  order := LinearOrder.lift' cs.lengthKey cs.lengthKey_injective
  le_of_bruhatLE v w h := by
    show cs.lengthKey _ ≤ cs.lengthKey _
    simp only [lengthKey, out_mk_parabolicSubgroup_empty]
    rcases cs.eq_or_length_lt_of_bruhatLE h with rfl | hlt
    · exact le_rfl
    · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)).le

end CoxeterSystem

/-- The Bruhat-compatible linear order on the cosets `W_∅\W = W` of the Weyl group `W = S₃` of
`SL₃` (Coxeter type `A₂`: two simple reflections, `m = 3`); `Θ = ∅` is the Borel case
`P_∅ = B`, whose orbits are the Schubert cells of the full flag variety of `SL₃`, ordered by
length (the cell dimension), ties broken arbitrarily. -/
noncomputable def CoxeterSystem.bruhatCompatibleOrderA₂ :
    (CoxeterMatrix.A 2).toCoxeterSystem.BruhatCompatibleOrder ∅ :=
  CoxeterSystem.BruhatCompatibleOrder.lengthOrder _

namespace Subgroup

variable {ι : Type*} (B Bm U Um : Subgroup G) (s : ι → G) (J : Set ι)

/-- `P_∅ = B`. -/
theorem standardParabolic_empty : B.standardParabolic s ∅ = B := by
  simp [standardParabolic]

/-- `B ≤ P_J`. -/
theorem le_standardParabolic : B ≤ B.standardParabolic s J :=
  le_sup_left

/-- `ṡ_j ∈ P_J` for `j ∈ J`. -/
theorem mem_standardParabolic {j : ι} (hj : j ∈ J) : s j ∈ B.standardParabolic s J :=
  mem_sup_right (subset_closure (Set.mem_image_of_mem s hj))

/-- `L_∅ = B ∩ B⁻` (the torus). -/
theorem standardLevi_empty : B.standardLevi Bm s ∅ = B ⊓ Bm := by
  simp [standardLevi, standardParabolic_empty]

/-- `ṡ_j ∈ L_J` for `j ∈ J`. -/
theorem mem_standardLevi {j : ι} (hj : j ∈ J) : s j ∈ B.standardLevi Bm s J :=
  mem_inf.2 ⟨mem_standardParabolic B s J hj, mem_standardParabolic Bm s J hj⟩

/-- `U^J` is normal in `P_J`. -/
theorem standardParabolicRadical_normal :
    ((B.standardParabolicRadical U s J).subgroupOf (B.standardParabolic s J)).Normal := by
  have h : ∀ (P : Subgroup G) (N : Subgroup P), (N.map P.subtype).subgroupOf P = N :=
    fun P N => comap_map_eq_self_of_injective P.subtype_injective N
  rw [standardParabolicRadical, h]
  infer_instance

/-- `U^J ≤ U`. -/
theorem standardParabolicRadical_le : B.standardParabolicRadical U s J ≤ U :=
  map_le_iff_le_comap.2 (normalCore_le _)

/-- `U^∅ = U` when `U ⊴ B`. -/
theorem standardParabolicRadical_empty (hU : U ≤ B) [(U.subgroupOf B).Normal] :
    B.standardParabolicRadical U s ∅ = U := by
  rw [standardParabolicRadical, standardParabolic_empty, normalCore_eq_self,
    subgroupOf_map_subtype, inf_eq_left.2 hU]

/-- `U_J^- ≤ L_J`. -/
theorem leviOppositeRadical_le : B.leviOppositeRadical Bm Um s J ≤ B.standardLevi Bm s J :=
  inf_le_left

/-- `U_∅^- = 1` when `B ∩ U⁻ = 1`. -/
theorem leviOppositeRadical_empty (h : B ⊓ Um = ⊥) : B.leviOppositeRadical Bm Um s ∅ = ⊥ := by
  rw [leviOppositeRadical, standardLevi_empty, eq_bot_iff, ← h]
  exact inf_le_inf_right _ inf_le_left

end Subgroup

namespace FlagVariety

variable {ι : Type*} (B Bm U Um T : Subgroup G) (s : ι → G) (J : Set ι)

/-- `ṅB ∈ X_w^{Wh,J}` for `ṅ` representing `w`. -/
theorem coe_mem_whittakerOrbit (n : Subgroup.normalizer (T : Set G)) :
    ((n : G) : FlagVariety B) ∈ whittakerOrbit B Bm U Um T s J (QuotientGroup.mk n) :=
  ⟨n, rfl, mem_orbit_self _⟩

/-- `X_w^{Wh,J}` is stable under `U^J`. -/
theorem smul_mem_whittakerOrbit_of_radical {u : G} (hu : u ∈ B.standardParabolicRadical U s J)
    {w : T.weylGroup} {x : FlagVariety B} (hx : x ∈ whittakerOrbit B Bm U Um T s J w) :
    u • x ∈ whittakerOrbit B Bm U Um T s J w := by
  obtain ⟨n, hn, g, rfl⟩ := hx
  refine ⟨n, hn, ⟨⟨u, Subgroup.mem_sup_left hu⟩ * g, ?_⟩⟩
  show _ • _ = _
  rw [mul_smul]
  rfl

/-- `X_w^{Wh,J}` is stable under `U_J^-`. -/
theorem smul_mem_whittakerOrbit_of_leviOppositeRadical {u : G}
    (hu : u ∈ B.leviOppositeRadical Bm Um s J) {w : T.weylGroup} {x : FlagVariety B}
    (hx : x ∈ whittakerOrbit B Bm U Um T s J w) : u • x ∈ whittakerOrbit B Bm U Um T s J w := by
  obtain ⟨n, hn, g, rfl⟩ := hx
  refine ⟨n, hn, ⟨⟨u, Subgroup.mem_sup_right hu⟩ * g, ?_⟩⟩
  show _ • _ = _
  rw [mul_smul]
  rfl

end FlagVariety

section Horocycle

/-- For `T = 1`, `Y = G/N × G/N`: it has `|G/N|²` points. -/
theorem card_horocycleSpace_bot (N : Subgroup G) :
    Nat.card (HorocycleSpace N ⊥) = Nat.card (G ⧸ N) ^ 2 := by
  have h : (N.prod N ⊔ (⊥ : Subgroup G).map ((MonoidHom.id G).prod (MonoidHom.id G)) :
      Subgroup (G × G)) = N.prod N := by
    simp [Subgroup.map_bot]
  show (N.prod N ⊔ (⊥ : Subgroup G).map ((MonoidHom.id G).prod (MonoidHom.id G)) :
    Subgroup (G × G)).index = _
  rw [h, Subgroup.index_prod, sq]
  rfl

/-- For `N = 1`, `T = G` (a torus over a point), `Y = (G × G)/ΔG` is a torsor: `|Y| = |G|`. -/
theorem card_horocycleSpace_bot_top [Finite G] :
    Nat.card (HorocycleSpace (⊥ : Subgroup G) ⊤) = Nat.card G := by
  show ((⊥ : Subgroup G).prod ⊥ ⊔ (⊤ : Subgroup G).map ((MonoidHom.id G).prod (MonoidHom.id G)) :
    Subgroup (G × G)).index = _
  rw [Subgroup.bot_prod_bot, bot_sup_eq]
  have hinj : Function.Injective ((MonoidHom.id G).prod (MonoidHom.id G)) := fun a b h => by
    simpa using congrArg Prod.fst h
  have key := Subgroup.index_mul_card ((⊤ : Subgroup G).map ((MonoidHom.id G).prod
    (MonoidHom.id G)))
  rw [Subgroup.card_map_of_injective hinj, Subgroup.card_top, Nat.card_prod] at key
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos key

end Horocycle

namespace CategoryTheory.Triangulated.FourFunctorFormalism

open Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D) [HasTerminal C]

/-- `Hom(i_!(1_Y), K) ≃ Hom(𝟙, p_*i^!K)`: `T_w` is the extension by zero (left adjoint to `i^!`)
of the pullback (left adjoint to `p_*`) of the constant sheaf. -/
theorem extensionByZeroConstant_homEquiv {Y X : C} (i : Y ⟶ X) (one : D (⊤_ C)) (K : D X) :
    Nonempty ((F.extensionByZeroConstant i one ⟶ K) ≃
      (one ⟶ (F.pushforward (terminal.from Y)).obj ((F.pullbackShriek i).obj K))) :=
  ⟨((F.adjShriek i).homEquiv _ _).trans ((F.adjPullback (terminal.from Y)).homEquiv _ _)⟩

/-- For the identity `i = 𝟙_X`, `T = 1_X`, the constant sheaf on `X`. -/
theorem extensionByZeroConstant_id (X : C) (one : D (⊤_ C)) :
    Nonempty (F.extensionByZeroConstant (𝟙 X) one ≅ (F.pullback (terminal.from X)).obj one) :=
  ⟨(F.pushforwardProperId X).app _⟩

end CategoryTheory.Triangulated.FourFunctorFormalism
