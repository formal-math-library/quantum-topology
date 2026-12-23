import Canon.ClassicalLanglands.ConnectionModuli
import Canon.Lemmas.ClassicalLanglands.Connection.RigidifiedFamily
import Canon.Lemmas.ClassicalLanglands.Connection.UnitFamily

/-!
# The group law on a fine moduli scheme of line bundles with connection

If a family over `S` is universal, then the tensor product of families makes `S` a commutative
group scheme: the product of two points classifies the tensor product of their families, the unit
the structure sheaf with `d`, and the inverse the dual family.

## Main results

* `ClassicalLanglands.ConnectionLineBundle.exists_grpObj_isTensorLaw`: the group law.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace ClassicalLanglands.ConnectionLineBundle

variable {k : Type u} [Field k] {A S : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {P : ConnectionLineBundle A S}

/-- For a universal family there is a multiplication on `S` that takes the points of two families
to the point of their tensor product. -/
theorem exists_tensorMul (F : InvariantFrame A) [IsCommMonObj A] (hP : P.IsUniversal) :
    ∃ m : S ⊗ S ⟶ S, ∀ {T : Over (Spec (CommRingCat.of k))} {a b : T ⟶ S}
      {L₁ L₂ L : ConnectionLineBundle A T}, Nonempty (Hom a P L₁) → Nonempty (Hom b P L₂) →
        IsTensor L₁ L₂ L → Nonempty (Hom (lift a b ≫ m) P L) := by
  obtain ⟨Q₁, ⟨p₁⟩⟩ := exists_hom F (fst S S) P
  obtain ⟨Q₂, ⟨p₂⟩⟩ := exists_hom F (snd S S) P
  obtain ⟨Q, -, hQ⟩ := exists_isTensor Q₁ Q₂
  obtain ⟨m, ⟨p⟩, -⟩ := hP _ Q
  refine ⟨m, fun {T a b L₁ L₂ L} ⟨f₁⟩ ⟨f₂⟩ hL => ?_⟩
  have move : ∀ {c : T ⟶ S} {r : S ⊗ S ⟶ S} {R : ConnectionLineBundle A (S ⊗ S)}
      {M : ConnectionLineBundle A T}, lift a b ≫ r = c → Hom r P R → Hom c P M →
      Nonempty (Hom (lift a b) R M) := fun {c r R M} hc q f => by
    obtain ⟨M', ⟨f'⟩⟩ := exists_hom F (lift a b) R
    obtain ⟨f''⟩ := Hom.nonempty_hom_id F (hc ▸ (nonempty_hom_comp q f').some) f
    simpa using nonempty_hom_comp f' f''
  obtain ⟨g₁⟩ := move (lift_fst a b) p₁ f₁
  obtain ⟨g₂⟩ := move (lift_snd a b) p₂ f₂
  obtain ⟨g⟩ := hQ.nonempty_hom hL g₁ g₂
  exact nonempty_hom_comp p g

/-- A universal family makes its base a commutative group whose law is the tensor product. -/
theorem exists_grpObj_isTensorLaw (F : InvariantFrame A) [IsCommMonObj A]
    (hP : P.IsUniversal) :
    ∃ _ : GrpObj S, P.IsTensorLaw ∧ IsCommMonObj S := by
  obtain ⟨m, hm⟩ := exists_tensorMul F hP
  have eq_of : ∀ {T : Over (Spec (CommRingCat.of k))} {a b : T ⟶ S}
      {L : ConnectionLineBundle A T}, Nonempty (Hom a P L) → Nonempty (Hom b P L) → a = b :=
    fun ha hb => (hP _ _).unique ha hb
  have hcomm : ∀ {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ S),
      lift a b ≫ m = lift b a ≫ m := fun a b => by
    obtain ⟨La, ha⟩ := exists_hom F a P
    obtain ⟨Lb, hb⟩ := exists_hom F b P
    obtain ⟨L, -, hL⟩ := exists_isTensor La Lb
    exact eq_of (hm ha hb hL) (hm hb ha hL.comm)
  have hassoc : ∀ {T : Over (Spec (CommRingCat.of k))} (a b c : T ⟶ S),
      lift (lift a b ≫ m) c ≫ m = lift a (lift b c ≫ m) ≫ m := fun a b c => by
    obtain ⟨La, ha⟩ := exists_hom F a P
    obtain ⟨Lb, hb⟩ := exists_hom F b P
    obtain ⟨Lc, hc⟩ := exists_hom F c P
    obtain ⟨Lab, -, hab⟩ := exists_isTensor La Lb
    obtain ⟨L, -, hL⟩ := exists_isTensor Lab Lc
    obtain ⟨Lbc, -, hbc⟩ := exists_isTensor Lb Lc
    exact eq_of (hm (hm ha hb hab) hc hL) (hm ha (hm hb hc hbc) (hab.assoc hL hbc))
  have hneutral : ∀ {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ S}
      {M : ConnectionLineBundle A T}, Nonempty (Hom x P M) → (∀ N, IsTensor M N N) →
      ∀ a, lift x a ≫ m = a := fun {T x M} hx hM a => by
    obtain ⟨La, ha⟩ := exists_hom F a P
    exact eq_of (hm hx ha (hM La)) ha
  have hinverse : ∀ {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ S),
      ∃ y, ∀ a, lift (lift x y ≫ m) a ≫ m = a := fun {T} x => by
    obtain ⟨L, hx⟩ := exists_hom F x P
    obtain ⟨L', M, hL, hM⟩ := exists_inverse L
    obtain ⟨y, hy, -⟩ := hP T L'
    exact ⟨y, hneutral (hm hx hy hL) hM⟩
  obtain ⟨O, -, hO⟩ :=
    exists_unit (A := A) (T := 𝟙_ (Over (Spec (CommRingCat.of k))))
  obtain ⟨e, ⟨pe⟩, -⟩ := hP _ O
  have he : ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ S),
      lift (toUnit T ≫ e) a ≫ m = a := fun {T} a => by
    obtain ⟨y, hy⟩ := hinverse (toUnit T ≫ e)
    have hidem : lift (toUnit T ≫ e) (toUnit T ≫ e) ≫ m = toUnit T ≫ e := by
      rw [← comp_lift, Category.assoc, hneutral ⟨pe⟩ hO e]
    have h : toUnit T ≫ e = lift (toUnit T ≫ e) y ≫ m := by
      conv_lhs => rw [← hy (toUnit T ≫ e), hcomm, ← hassoc, hidem]
    rw [h, hy]
  obtain ⟨i, hi⟩ := hinverse (𝟙 S)
  have hi' : lift (𝟙 S) i ≫ m = toUnit S ≫ e := by
    rw [← he (lift (𝟙 S) i ≫ m), hcomm, hi]
  let G : GrpObj S :=
    { one := e
      mul := m
      one_mul := by
        have h : e ▷ S = lift (toUnit _ ≫ e) (snd (𝟙_ _) S) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique (fst (𝟙_ _) S) (toUnit _)]
        rw [h, he, leftUnitor_hom]
      mul_one := by
        have h : S ◁ e = lift (fst S (𝟙_ _)) (toUnit _ ≫ e) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [toUnit_unique (snd S (𝟙_ _)) (toUnit _)]
        rw [h, hcomm, he, rightUnitor_hom]
      mul_assoc := by
        have h : m ▷ S = lift (lift (fst (S ⊗ S) S ≫ fst S S) (fst (S ⊗ S) S ≫ snd S S) ≫ m)
            (snd (S ⊗ S) S) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [← comp_lift]
        rw [h, hassoc, ← Category.assoc (α_ S S S).hom]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp only [lift_snd, Category.assoc, whiskerLeft_snd]
          rw [← Category.assoc, ← associator_hom_snd_fst, ← associator_hom_snd_snd, ← comp_lift,
            ← comp_lift, lift_fst_snd, Category.comp_id]
      inv := i
      left_inv := by rw [hcomm, hi']
      right_inv := hi' }
  refine ⟨G, fun T a b => ?_, ⟨?_⟩⟩
  · obtain ⟨La, ha⟩ := exists_hom F a P
    obtain ⟨Lb, hb⟩ := exists_hom F b P
    obtain ⟨L, -, hL⟩ := exists_isTensor La Lb
    exact ⟨La, Lb, L, ha, hb, hm ha hb hL, hL⟩
  · change (β_ S S).hom ≫ m = m
    have h : (β_ S S).hom = lift (snd S S) (fst S S) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h, hcomm, lift_fst_snd, Category.id_comp]

end ClassicalLanglands.ConnectionLineBundle

end
