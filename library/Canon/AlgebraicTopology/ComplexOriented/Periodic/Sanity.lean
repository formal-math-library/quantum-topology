import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Canon.CategoryTheory.Monoidal.Picard

noncomputable section

universe u v

open CategoryTheory Opposite TopPair TensorProduct

namespace MultiplicativeCohomologyTheory

/-- The zero theory. -/
def zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

instance (n : ℤ) (X : TopCat.{u}) : Subsingleton ((incl.op ⋙ zeroTheory.{u}.A n).obj (op X)) :=
  inferInstanceAs (Subsingleton PUnit)

instance (n : ℤ) : Subsingleton (zeroTheory.{u}.self.coeff n) :=
  inferInstanceAs (Subsingleton PUnit)

/-- `T` is projective as a module over itself (`π₀T ⊗ π₀T → π₀T` and
`π₋ₙT ⊗_{π₀T} π₀T → π₋ₙT` are the identity). -/
theorem self_isProjective (T : MultiplicativeCohomologyTheory.{u}) : T.self.IsProjective := by
  let e0 : T.coeff 0 ≃ₗ[T.coeff 0] T.self.coeff 0 :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine ⟨Module.Projective.of_equiv' e0, fun n =>
    ⟨(TensorProduct.congr (LinearEquiv.refl _ _) e0.symm).trans (TensorProduct.rid _ _),
      fun a x => ?_⟩⟩
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.rid_tmul]
  change T.mul _ (zero_add n) x a = T.mul _ (add_zero n) a x
  refine (T.mul_comm _ (zero_add n) (add_zero n) x a).trans ?_
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Characterisation: if `M` is projective and `π₀M = 0`, then every `πₙM` vanishes. -/
theorem ModuleTheory.IsProjective.subsingleton {T : MultiplicativeCohomologyTheory.{u}}
    {M : T.ModuleTheory} (hM : M.IsProjective) [Subsingleton (M.coeff 0)] (n : ℤ) :
    Subsingleton (M.coeff n) := by
  obtain ⟨e, -⟩ := hM.2 n
  exact e.symm.injective.subsingleton

/-- Degenerate witness: the zero theory as a module over itself. Over the zero theory `1 = 0`
acts as the identity, so this is the only module. -/
def zeroTheorySelfModule : zeroTheory.{0}.ModuleTheory :=
  zeroTheory.self

/-- Degenerate case: the zero theory (zero coefficient ring) is weakly 2-periodic. -/
theorem zeroTheory_isWeaklyTwoPeriodic : zeroTheory.{u}.IsWeaklyTwoPeriodic :=
  ⟨.left (LinearEquiv.ofSubsingleton (zeroTheory.{u}.self.coeff (-2) ⊗[zeroTheory.{u}.coeff 0]
      zeroTheory.{u}.self.coeff (-2)) (zeroTheory.{u}.coeff 0)),
    fun _ => ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- Non-instance: a weakly 2-periodic theory with `π₀T ≠ 0` has `π₂T ≠ 0` (rank `1`, not `0`). -/
theorem IsWeaklyTwoPeriodic.nontrivial {T : MultiplicativeCohomologyTheory.{u}}
    (h : T.IsWeaklyTwoPeriodic) [Nontrivial (T.coeff 0)] : Nontrivial (T.self.coeff (-2)) := by
  have := h.1
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (α := T.self.coeff (-2))
    fun _ => Subsingleton.elim _ _ : (1 : T.coeff 0) = 0)

/-- A sign `(-1)ᵐ` with `m` even acts trivially. -/
theorem negOnePow_smul_of_even (T : MultiplicativeCohomologyTheory.{u}) {j : ℤ} {m : ℤ}
    (hm : Even m) (x : (incl.op ⋙ T.A j).obj (op (TopCat.of PUnit))) :
    ((m.negOnePow : ℤˣ) : ℤ) • x = x := by
  rw [Int.negOnePow_even m hm, Units.val_one, one_smul]

/-- The product `A⁻²(∗) ⊗_{A⁰(∗)} Aⁿ(∗) → Aᵏ(∗)`, `a ⊗ b ↦ ab`, for `-2 + n = k`. -/
def mulTensor (T : MultiplicativeCohomologyTheory.{u}) {n k : ℤ} (h : -2 + n = k) :
    T.self.coeff (-2) ⊗[T.coeff 0] T.self.coeff n →ₗ[T.coeff 0] T.self.coeff k :=
  TensorProduct.lift (LinearMap.mk₂ (T.coeff 0) (fun a b => T.mul _ h a b)
    (fun a a' b => congrArg (fun f => f b) (map_add (T.mul _ h) a a'))
    (fun c a b => T.mul_assoc _ (zero_add (-2)) h h (zero_add k) c a b)
    (fun a b b' => map_add _ b b')
    (fun c a b => ((T.mul_assoc _ (add_zero (-2)) h (zero_add n) h a c b).symm.trans
      (congrArg (fun x => T.mul _ h x b) ((T.mul_comm _ (add_zero (-2)) (zero_add (-2)) a c).trans
        (T.negOnePow_smul_of_even ⟨0, by norm_num⟩ _)))).trans
      (T.mul_assoc _ (zero_add (-2)) h h (zero_add k) c a b)))

/-- If `1 = Σ uᵢvᵢ` with `uᵢ ∈ A²(∗)` and `vᵢ ∈ A⁻²(∗)`, the product
`A⁻²(∗) ⊗_{A⁰(∗)} Aⁿ(∗) → A⁻²⁺ⁿ(∗)` is bijective, with inverse `z ↦ Σ vᵢ ⊗ uᵢz`. -/
theorem mulTensor_bijective {T : MultiplicativeCohomologyTheory.{u}}
    (hT : T.one (TopCat.of PUnit) ∈ AddSubgroup.closure
      {x | ∃ u v, T.mul (TopCat.of PUnit) (by norm_num : (2 : ℤ) + -2 = 0) u v = x})
    {n k : ℤ} (h : -2 + n = k) : Function.Bijective (T.mulTensor h) := by
  have h20 : (2 : ℤ) + -2 = 0 := by norm_num
  have h' : 2 + k = n := by omega
  have key : ∀ w ∈ AddSubgroup.closure
      {x | ∃ u v, T.mul (TopCat.of PUnit) (by norm_num : (2 : ℤ) + -2 = 0) u v = x},
      ∃ ψ : T.self.coeff k →+ T.self.coeff (-2) ⊗[T.coeff 0] T.self.coeff n,
        (∀ z, T.mulTensor h (ψ z) = (w : T.coeff 0) • z) ∧
          ∀ t, ψ (T.mulTensor h t) = (w : T.coeff 0) • t := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      rcases hw with ⟨(u : T.self.coeff 2), (v : T.self.coeff (-2)), rfl⟩
      have h₁ : (-2 : ℤ) + 2 = 0 := by norm_num
      have h44 : (-2 : ℤ) + -2 = -4 := by norm_num
      have h24 : (2 : ℤ) + -4 = -2 := by norm_num
      refine ⟨(TensorProduct.mk (T.coeff 0) (T.self.coeff (-2)) (T.self.coeff n) v
        ).toAddMonoidHom.comp (T.mul _ h' u), fun z => ?_, fun t => ?_⟩
      · change T.mul _ h v (T.mul _ h' u z) = T.mul _ (zero_add k) (T.mul _ h20 u v) z
        exact (T.mul_assoc _ h₁ (zero_add k) h' h v u z).symm.trans
          (congrArg (fun x => T.mul _ (zero_add k) x z)
            ((T.mul_comm _ h₁ h20 v u).trans (T.negOnePow_smul_of_even ⟨-2, by norm_num⟩ _)))
      · induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, smul_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
        | tmul a b =>
          have e1 : T.mul _ h' u (T.mul _ h a b) = T.mul _ (zero_add n) (T.mul _ h20 u a) b :=
            (T.mul_assoc _ h20 (zero_add n) h h' u a b).symm
          have e2 : T.mul _ (zero_add (-2)) (T.mul _ h20 u a) v =
              T.mul _ (zero_add (-2)) (T.mul _ h20 u v) a :=
            (T.mul_assoc _ h20 (zero_add (-2)) h44 h24 u a v).trans
              ((congrArg (T.mul _ h24 u) ((T.mul_comm _ h44 h44 a v).trans
                (T.negOnePow_smul_of_even ⟨2, by norm_num⟩ _))).trans
                (T.mul_assoc _ h20 (zero_add (-2)) h44 h24 u v a).symm)
          calc _ = TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) v (T.mul _ h' u (T.mul _ h a b)) := rfl
            _ = TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) v ((T.mul _ h20 u a : T.coeff 0) • b) :=
              congrArg (TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) v) e1
            _ = TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) ((T.mul _ h20 u a : T.coeff 0) • v) b :=
              (TensorProduct.smul_tmul _ _ _).symm
            _ = TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) ((T.mul _ h20 u v : T.coeff 0) • a) b :=
              congrArg (fun x => TensorProduct.tmul (T.coeff 0) (M := T.self.coeff (-2))
                (N := T.self.coeff n) x b) e2
            _ = _ := (TensorProduct.smul_tmul' _ _ _).symm
    | zero =>
      refine ⟨0, fun z => ?_, fun t => ?_⟩
      · rw [AddMonoidHom.zero_apply, map_zero]; exact (zero_smul (T.coeff 0) z).symm
      · exact (zero_smul (T.coeff 0) t).symm
    | add w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨ψ₁, h₁, h₁'⟩ := ih₁
      obtain ⟨ψ₂, h₂, h₂'⟩ := ih₂
      refine ⟨ψ₁ + ψ₂, fun z => ?_, fun t => ?_⟩
      · rw [AddMonoidHom.add_apply, map_add, h₁, h₂]; exact (add_smul w₁ w₂ z).symm
      · rw [AddMonoidHom.add_apply, h₁', h₂']; exact (add_smul w₁ w₂ t).symm
    | neg w _ ih =>
      obtain ⟨ψ, h₁, h₁'⟩ := ih
      refine ⟨-ψ, fun z => ?_, fun t => ?_⟩
      · rw [AddMonoidHom.neg_apply, map_neg, h₁]; exact (neg_smul w z).symm
      · rw [AddMonoidHom.neg_apply, h₁']; exact (neg_smul w t).symm
  obtain ⟨ψ, h₁, h₂⟩ := key _ hT
  exact ⟨Function.LeftInverse.injective fun t => (h₂ t).trans (one_smul (T.coeff 0) t),
    fun z => ⟨ψ z, (h₁ z).trans (one_smul (T.coeff 0) z)⟩⟩

/-- `A` is weakly 2-periodic if and only if `1 ∈ A⁰(∗)` is a sum of products `uv` with `u ∈ A²(∗)`
and `v ∈ A⁻²(∗)`. -/
theorem isWeaklyTwoPeriodic_iff (T : MultiplicativeCohomologyTheory.{u}) :
    T.IsWeaklyTwoPeriodic ↔ T.one (TopCat.of PUnit) ∈ AddSubgroup.closure
      {x | ∃ u v, T.mul (TopCat.of PUnit) (by norm_num : (2 : ℤ) + -2 = 0) u v = x} := by
  refine ⟨fun h => ?_, fun h => ⟨?_, fun n =>
    ⟨.ofBijective _ (mulTensor_bijective h rfl), fun _ _ => rfl⟩⟩⟩
  · obtain ⟨e, he⟩ := h.2 2
    have key : ∀ t, (e t : (incl.op ⋙ T.A 0).obj (op (TopCat.of PUnit))) ∈ AddSubgroup.closure
        {x | ∃ u v, T.mul (TopCat.of PUnit) (by norm_num : (2 : ℤ) + -2 = 0) u v = x} := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a b =>
        rw [he a b, T.mul_comm _ _ (by norm_num : (2 : ℤ) + -2 = -2 + 2) a b,
          Int.negOnePow_even _ ⟨-2, by norm_num⟩, Units.val_one, one_smul]
        exact AddSubgroup.subset_closure ⟨b, a, rfl⟩
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    exact e.apply_symm_apply (T.one (TopCat.of PUnit)) ▸ key (e.symm (T.one (TopCat.of PUnit)))
  · let e0 : T.self.coeff 0 ≃ₗ[T.coeff 0] T.coeff 0 :=
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact .left ((LinearEquiv.ofBijective _
      (mulTensor_bijective h (by norm_num : (-2 : ℤ) + 2 = 0))).trans e0)

/-- Characterisation: a periodic theory (`IsPeriodic`, an invertible `β ∈ A⁻²(∗)`) is weakly
2-periodic. -/
theorem isWeaklyTwoPeriodic_of_isPeriodic {T : MultiplicativeCohomologyTheory.{u}}
    (h : T.IsPeriodic) : T.IsWeaklyTwoPeriodic := by
  obtain ⟨β, β', -, h₂⟩ := h
  refine (isWeaklyTwoPeriodic_iff T).2 ?_
  rw [← h₂]
  exact AddSubgroup.subset_closure ⟨β', β, rfl⟩

/-- Degenerate case: the zero theory is complex orientable (with `x = 0` in degree `2`). -/
theorem zeroTheory_isComplexOrientable : zeroTheory.{u}.IsComplexOrientable :=
  ⟨2, ⟨{ cls := 0
         reduced := Subsingleton.elim _ _
         injective := fun _ _ _ _ => Subsingleton.elim _ _
         surjective := fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩ }⟩⟩

/-- Degenerate witness: `x = 0` is a complex orientation of degree `2` of the zero theory. -/
def zeroTheoryOrientation : zeroTheory.{0}.ComplexOrientation 2 where
  cls := 0
  reduced := Subsingleton.elim _ _
  injective _ _ _ _ := Subsingleton.elim _ _
  surjective _ _ _ := ⟨0, Subsingleton.elim _ _⟩

/-- Characterisation: if `E⁰(∗) ≠ 0`, the restriction `x|ℂP¹` of an orientation is nonzero. -/
theorem ComplexOrientation.restrict_ne_zero {E : MultiplicativeCohomologyTheory.{u}} {n : ℤ}
    (x : E.ComplexOrientation n) [Nontrivial (E.coeff 0)] :
    ((incl.op ⋙ E.A n).map TopCat.complexProjectiveLineIncl.op).hom x.cls ≠ 0 := by
  intro h
  refine one_ne_zero (α := E.coeff 0) (x.injective 0 ?_)
  simp only [h, map_zero]

/-- Degenerate case: the zero theory is complex periodic. -/
theorem zeroTheory_isComplexPeriodic : zeroTheory.{u}.IsComplexPeriodic :=
  ⟨zeroTheory_isWeaklyTwoPeriodic, zeroTheory_isComplexOrientable⟩

/-- Characterisation: a complex periodic theory with `π₀T ≠ 0` has `π₂T ≠ 0` and an orientation
with nonzero restriction to `ℂP¹`. -/
theorem IsComplexPeriodic.nontrivial {T : MultiplicativeCohomologyTheory.{u}}
    (h : T.IsComplexPeriodic) [Nontrivial (T.coeff 0)] : Nontrivial (T.self.coeff (-2)) ∧
      ∃ n, ∃ x : T.ComplexOrientation n,
        ((incl.op ⋙ T.A n).map TopCat.complexProjectiveLineIncl.op).hom x.cls ≠ 0 :=
  ⟨h.1.nontrivial, let ⟨n, ⟨x⟩⟩ := h.2; ⟨n, x, x.restrict_ne_zero⟩⟩

end MultiplicativeCohomologyTheory

namespace CategoryTheory

/-- Agreement: `Pic(Mod_R)` is Mathlib's Picard group `CommRing.Pic R`, as groups. -/
theorem pic_moduleCat_mulEquiv (R : Type u) [CommRing R] :
    Nonempty (Pic (ModuleCat.{u} R) ≃* CommRing.Pic R) :=
  ⟨(Units.mapEquiv (Skeleton.mulEquiv ModuleCat.equivalenceSemimoduleCat)).trans
    { toEquiv := equivShrink _
      map_mul' := fun a b => by
        apply (equivShrink (Skeleton (SemimoduleCat.{u} R))ˣ).symm.injective
        show (equivShrink _).symm (equivShrink _ (a * b)) = (equivShrink _).symm
          ((equivShrink _).symm.symm ((equivShrink _).symm (equivShrink _ a) *
            (equivShrink _).symm (equivShrink _ b)))
        simp only [equivShrink_mul, equivShrink_symm_mul, Equiv.symm_apply_apply,
          Equiv.symm_symm] }⟩

/-- `Pic(Vect_k)` is trivial for a field `k`. -/
theorem pic_moduleCat_field_subsingleton (k : Type u) [Field k] :
    Subsingleton (Pic (ModuleCat.{u} k)) :=
  let ⟨e⟩ := pic_moduleCat_mulEquiv k
  e.injective.subsingleton

/-- Agreement: on a symmetric monoidal category, `Pic C` is the library's other Picard group
`MonoidalCategory.Pic C` (`Canon.CategoryTheory.Monoidal.Picard`, node `ht-def-picard-group`), of
which it is the monoidal generalisation; both are `(Skeleton C)ˣ`. -/
theorem monoidalCategoryPic_eq_pic (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : MonoidalCategory.Pic C = Pic C :=
  rfl

end CategoryTheory
