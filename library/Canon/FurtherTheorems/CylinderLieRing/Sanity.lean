/-
Tests for the graded Lie ring of homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded.Sanity
import Canon.Lemmas.FurtherTheorems.CylinderLieRing.Existence
import Canon.FurtherTheorems.CylinderLieRing

/-!
# Tests for the graded Lie ring of homology cylinders

The relations of a filtered monoid have one graded Lie ring; for the discrete Heisenberg group it is
`ℤ³` with the Heisenberg bracket.  That of the homology cylinders is the sum of the groups
`C[k]/Y_{k+1}` and is not abelian from genus two on; tensored with `ℚ` it is `RationalGr`.
-/

noncomputable section

open scoped DirectSum TensorProduct

namespace FurtherTheorems.CylinderLieRingSanity

open CongruenceFiltration.Aux FiniteTypeFoundations FiniteTypeFoundations.CylinderLie GradedSanity
open FurtherTheory.HomologyCylinders

section FilteredMonoid

variable {M : Type*} [Monoid M] {T : CongruenceFiltration M} {r : ℕ → M → M → Prop}
  {L : Type*} [LieRing L] {cl : ∀ k : ℕ+, {x // r k x 1} → L}

/-- Elements have the same class exactly if they are equivalent in the next degree. -/
theorem eq_iff (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) (hcl : IsGradedLieRing r cl) (k : ℕ+)
    (x y : {x // r k x 1}) : cl k x = cl k y ↔ r (k + 1) x y := by
  have h1 : ∀ k : ℕ+, r k 1 1 := fun k => (h k 1 1).1 ((T.rel k).refl 1)
  have h0 := hcl.1 k ⟨1, h1 k⟩ ⟨1, h1 k⟩ ⟨1, h1 k⟩
  have e := hcl.1 k x ⟨1, h1 k⟩ y
  rw [mul_one] at h0 e
  rwa [add_eq_left.1 (h0.2 (h1 (k + 1))), add_zero] at e

/-- **Uniqueness.**  The relations of a filtration have only one graded Lie ring. -/
theorem exists_lieEquiv_associatedGraded (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y)
    (hcl : IsGradedLieRing r cl) :
    ∃ e : T.AssociatedGraded ≃ₗ⁅ℤ⁆ L,
      ∀ k x hx, e (pieceClass T k x hx) = cl k ⟨x, (h k x 1).1 hx⟩ := by
  choose s hs hs' using fun (k : ℕ+) (a : Additive (T.gradedPiece k)) => a.toMul.2
  have hr : ∀ (k : ℕ+) x y, T.unitsMk k x = T.unitsMk k y ↔ r (k + 1) x y := fun k x y =>
    unitsMk_eq_iff.trans (h (k + 1) x y)
  let f (k : ℕ+) : Additive (T.gradedPiece k) →+ L :=
    .mk' (fun a => cl k ⟨s k a, (h k _ 1).1 (hs' k a)⟩) fun a b => by
      refine ((hcl.1 k _ _ _).2 ((hr k _ _).1 ?_)).symm
      rw [map_mul, hs, hs, hs]
      rfl
  have hf : ∀ k x hx, f k (.ofMul ⟨T.unitsMk k x, x, rfl, hx⟩) = cl k ⟨x, (h k x 1).1 hx⟩ :=
    fun k x hx => (eq_iff h hcl k _ _).2 ((hr k _ _).1 (hs k _))
  let φ : T.AssociatedGraded →+ L := DirectSum.toAddMonoid f
  have hφ : ∀ k x hx, φ (pieceClass T k x hx) = cl k ⟨x, (h k x 1).1 hx⟩ := fun k x hx =>
    (DirectSum.toAddMonoid_of f k _).trans (hf k x hx)
  have hbij : Function.Bijective φ := by
    obtain ⟨A, hA, hint⟩ := hcl.2.1
    have hmem : ∀ k a, f k a ∈ A k := fun k a => (hA k).ge ⟨_, rfl⟩
    have e : φ = (DirectSum.coeAddMonoidHom A).comp
        (DirectSum.map fun k => (f k).codRestrict (A k) (hmem k)) :=
      DirectSum.addHom_ext fun k a => by simp [φ]
    rw [e]
    refine hint.comp ⟨(DirectSum.map_injective _).2 fun k a b hab => ?_,
      (DirectSum.map_surjective _).2 fun k b => ?_⟩
    · have hab' := (eq_iff h hcl k _ _).1 (congrArg Subtype.val hab)
      exact Additive.toMul.injective (Subtype.ext
        ((hs k a).symm.trans (((hr k _ _).2 hab').trans (hs k b))))
    · obtain ⟨x, hx⟩ := (hA k).le b.2
      exact ⟨_, Subtype.ext ((hf k x ((h k x 1).2 x.2)).trans hx)⟩
  have hlie : ∀ a b, φ ⁅a, b⁆ = ⁅φ a, φ b⁆ := fun a b => by
    induction a using DirectSum.induction_on with
    | zero => rw [zero_lie, map_zero, zero_lie]
    | add a a' ha ha' => rw [add_lie, map_add, ha, ha', map_add, add_lie]
    | of i a =>
      induction b using DirectSum.induction_on with
      | zero => rw [lie_zero, map_zero, lie_zero]
      | add b b' hb hb' => rw [lie_add, map_add, hb, hb', map_add, lie_add]
      | of j b =>
        obtain ⟨⟨_, x, rfl, hx⟩, rfl⟩ := Additive.ofMul.surjective a
        obtain ⟨⟨_, y, rfl, hy⟩, rfl⟩ := Additive.ofMul.surjective b
        obtain ⟨c, hc, e⟩ := exists_commutator hx hy
        obtain ⟨c', e', hc'⟩ := hcl.2.2 i j ⟨x, (h i x 1).1 hx⟩ ⟨y, (h j y 1).1 hy⟩
        refine (congrArg φ (lie_of_of hx hy hc e)).trans ((hφ _ c hc).trans ?_)
        refine Eq.trans ?_ (hc'.symm.trans (congrArg₂ _ (hφ i x hx) (hφ j y hy)).symm)
        refine (eq_iff h hcl _ _ _).2 ((hr _ _ _).1 ?_)
        have e₁ := (unitsMk_eq_iff.2 e).trans ((hr (i + j) _ _).2 e').symm
        rw [map_mul, map_mul _ c'.1] at e₁
        exact mul_right_cancel e₁
  exact ⟨{ (AddEquiv.ofBijective φ hbij).toIntLinearEquiv with
    map_lie' := fun {a b} => hlie a b }, hφ⟩

/-- Additive maps that agree on the classes are equal. -/
theorem addHom_ext (hcl : IsGradedLieRing r cl) {B : Type*} [AddCommGroup B] {φ ψ : L →+ B}
    (e : ∀ k x, φ (cl k x) = ψ (cl k x)) : φ = ψ := by
  obtain ⟨A, hA, hint⟩ := hcl.2.1
  have e' : φ.comp (DirectSum.coeAddMonoidHom A) = ψ.comp (DirectSum.coeAddMonoidHom A) :=
    DirectSum.addHom_ext fun k b => by
      obtain ⟨x, hx⟩ := (hA k).le b.2
      simp [← hx, e]
  exact AddMonoidHom.ext fun a => (hint.2 a).elim fun v hv => hv ▸ DFunLike.congr_fun e' v

/-- **An example where all is computed.**  The graded Lie ring of the discrete Heisenberg group
`ℤ² × ℤ` is `ℤ³` with the Heisenberg bracket, the centre being the part of degree two.  That of the
homology cylinders is the same construction for the `Y_k`-equivalences. -/
theorem heisenberg :
    (∀ (L : Type) [LieRing L] (cl : ∀ k : ℕ+, {x // TwoStep.filtration.rel k x 1} → L),
      IsGradedLieRing (fun k => TwoStep.filtration.rel k) cl →
        ∃ e : L ≃+ ℤ × ℤ × ℤ, (∀ x, e (cl 1 x) = (x.1.base.1, x.1.base.2, 0)) ∧
          (∀ x, e (cl 2 x) = (0, 0, x.1.centre)) ∧
          ∀ u v, e ⁅u, v⁆ = (0, 0, (e u).1 * (e v).2.1 - (e u).2.1 * (e v).1)) ∧
    ∀ {g : ℕ} {L : Type} [LieRing L] (cl : ∀ k : ℕ+, yTerm g k → L),
      IsCylinderLieRing cl ↔ IsGradedLieRing (YEquivalent (g := g)) cl := by
  refine ⟨fun L _ cl hcl => ?_, fun _ => .rfl⟩
  obtain ⟨f, hf⟩ := exists_lieEquiv_associatedGraded (fun _ _ _ => .rfl) hcl
  obtain ⟨e, h₁, h₂, he⟩ := FurtherTheory.Heisenberg.exists_intCoordinates
  have hf' : ∀ k x, f.symm (cl k x) = pieceClass _ k x.1 x.2 := fun k x =>
    f.symm_apply_eq.2 (hf k x.1 x.2).symm
  exact ⟨f.symm.toLinearEquiv.toAddEquiv.trans e,
    fun x => (congrArg e (hf' 1 x)).trans (h₁ x.1 x.2),
    fun x => (congrArg e (hf' 2 x)).trans (h₂ x.1 x.2),
    fun u v => (congrArg e (f.symm.map_lie u v)).trans (he _ _)⟩

/-- It exists. -/
theorem exists_heisenberg :
    ∃ cl : ∀ k : ℕ+, {x // TwoStep.filtration.rel k x 1} → TwoStep.filtration.AssociatedGraded,
      IsGradedLieRing (fun k => TwoStep.filtration.rel k) cl :=
  ⟨_, isGradedLieRing_pieceClass fun _ _ _ => .rfl⟩

end FilteredMonoid

section Cylinders

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)} {L L' : Type*} [LieRing L] [LieRing L']
  {cl : ∀ k : ℕ+, yTerm g k → L} {cl' : ∀ k : ℕ+, yTerm g k → L'}

/-- **Existence.**  The ring exists when the `Y_k`-equivalences filter the cylinders. -/
theorem exists_isCylinderLieRing (hT : IsYFiltration T) :
    ∃ (L : Type 1) (_ : LieRing L) (cl : ∀ k : ℕ+, yTerm g k → L), IsCylinderLieRing cl :=
  ⟨_, _, _, isCylinderLieRing_gradedClass hT⟩

/-- **The source's quotients**: cylinders of `C[k]` have the same class exactly if they are
`Y_{k+1}`-equivalent. -/
theorem class_eq_iff (hT : IsYFiltration T) (h : IsCylinderLieRing cl) (k : ℕ+) (x y : yTerm g k) :
    cl k x = cl k y ↔ YEquivalent (k + 1) x.1 y.1 :=
  eq_iff hT.2 h k x y

/-- **The source's ring** is that of the filtration by the `Y_k`-equivalences. -/
theorem exists_lieEquiv_gradedClass (hT : IsYFiltration T) (h : IsCylinderLieRing cl) :
    ∃ e : T.AssociatedGraded ≃ₗ⁅ℤ⁆ L, ∀ k x, e (gradedClass hT k x.1 x.2) = cl k x :=
  (exists_lieEquiv_associatedGraded hT.2 h).imp fun _ he k x => he k x ((hT.2 k x 1).2 x.2)

/-- **The source's bracket**: the classes of `x` and `y` have as bracket the class of each cylinder
`c` that is their commutator modulo `Y_{i+j+1}`. -/
theorem lie_class (hT : IsYFiltration T) (h : IsCylinderLieRing cl) (i j : ℕ+) (x : yTerm g i)
    (y : yTerm g j) (c : yTerm g (i + j : ℕ+))
    (hc : YEquivalent ((i + j : ℕ+) + 1) (c.1 * (y.1 * x.1)) (x.1 * y.1)) :
    ⁅cl i x, cl j y⁆ = cl (i + j) c := by
  obtain ⟨e, he⟩ := exists_lieEquiv_gradedClass hT h
  rw [← he, ← he, ← he, ← e.map_lie]
  exact congrArg e (lie_of_of ((hT.2 i x 1).2 x.2) ((hT.2 j y 1).2 y.2) ((hT.2 (i + j) c 1).2 c.2)
    ((hT.2 (i + j + 1) _ _).2 hc))

/-- **Uniqueness.**  There is one isomorphism between two such Lie rings that preserves the
classes. -/
theorem existsUnique_lieEquiv (hT : IsYFiltration T) (h : IsCylinderLieRing cl)
    (h' : IsCylinderLieRing cl') : ∃! e : L ≃ₗ⁅ℤ⁆ L', ∀ k x, e (cl k x) = cl' k x := by
  obtain ⟨e, he⟩ := exists_lieEquiv_gradedClass hT h
  obtain ⟨e', he'⟩ := exists_lieEquiv_gradedClass hT h'
  have hφ : ∀ k x, e' (e.symm (cl k x)) = cl' k x := fun k x => by
    rw [← he, e.symm_apply_apply, he']
  refine ⟨e.symm.trans e', hφ, fun ψ hψ => LieEquiv.ext fun a => ?_⟩
  exact DFunLike.congr_fun (addHom_ext h (φ := ψ.toLinearEquiv.toAddEquiv.toAddMonoidHom)
    (ψ := (e.symm.trans e').toLinearEquiv.toAddEquiv.toAddMonoidHom)
    fun k x => (hψ k x).trans (hφ k x).symm) a

/-- **The source's rational Lie algebra**: tensored with `ℚ`, the Lie ring is `Gr^Y C ⊗ ℚ`. -/
theorem exists_lieEquiv_rationalGr (hT : IsYFiltration T) (h : IsCylinderLieRing cl) :
    ∃ e : ℚ ⊗[ℤ] L ≃ₗ[ℚ] RationalGr hT, (∀ k x, e (1 ⊗ₜ cl k x) = rationalClass hT k x.1 x.2) ∧
      ∀ u v, e ⁅u, v⁆ = rationalBracket hT (e u) (e v) := by
  obtain ⟨φ, hφ⟩ := exists_lieEquiv_gradedClass hT h
  obtain ⟨e, he, hB⟩ := exists_lieEquiv hT
  let f : ℚ ⊗[ℤ] L ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded :=
    TensorProduct.AlgebraTensorModule.congr (.refl ℚ ℚ) φ.symm.toLinearEquiv
  have hf : ∀ u v, f ⁅u, v⁆ = ⁅f u, f v⁆ := fun u v =>
    (LieAlgebra.ExtendScalars.map (AlgHom.id ℤ ℚ) φ.symm.toLieHom).map_lie u v
  refine ⟨f.trans e.symm, fun k x => e.symm_apply_eq.2 ?_, fun u v => e.symm_apply_eq.2 ?_⟩
  · exact (congrArg (1 ⊗ₜ ·) (φ.symm_apply_eq.2 (hφ k x).symm)).trans (he k x.1 x.2).symm
  · refine (hf u v).trans ((hB _ _).trans ?_).symm
    exact congrArg₂ _ (e.apply_symm_apply _) (e.apply_symm_apply _)

/-- **The source's case**: from genus two on the Lie ring is not abelian, all cylinders being
`Y_1`-equivalent to the trivial one.  Some bracket of two elements has infinite order. -/
theorem exists_nsmul_lie_ne_zero (hg : 2 ≤ g) (hT : IsYFiltration T)
    (h1 : ∀ x : Cylinder g, x ∈ yTerm g 1) (h : IsCylinderLieRing cl) :
    ∃ a b : L, ∀ n : ℕ, n ≠ 0 → n • ⁅a, b⁆ ≠ 0 := by
  obtain ⟨u, v, huv⟩ : ∃ u v : RationalGr hT, rationalBracket hT u v ≠ 0 := by
    obtain ⟨_, _, hxy⟩ := exists_rationalBracket_ne_zero hg hT h1
    exact ⟨_, _, hxy⟩
  obtain ⟨e, -, hB⟩ := exists_lieEquiv_rationalGr hT h
  by_contra! hc
  have h0 : ∀ s t : ℚ ⊗[ℤ] L, ⁅s, t⁆ = 0 := fun s t => by
    induction s using TensorProduct.induction_on with
    | zero => exact zero_lie t
    | add s s' hs hs' =>
      exact (add_lie s s' t).trans
        ((congrArg₂ (fun x y : ℚ ⊗[ℤ] L => x + y) hs hs').trans (add_zero 0))
    | tmul p a =>
      induction t using TensorProduct.induction_on with
      | zero => exact lie_zero (M := ℚ ⊗[ℤ] L) (p ⊗ₜ[ℤ] a)
      | add t t' ht ht' =>
        exact (lie_add (p ⊗ₜ[ℤ] a) t t').trans
          ((congrArg₂ (fun x y : ℚ ⊗[ℤ] L => x + y) ht ht').trans (add_zero 0))
      | tmul q b =>
        obtain ⟨n, hn, hab⟩ := hc a b
        have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
        rw [LieAlgebra.ExtendScalars.bracket_tmul,
          ← inv_smul_smul₀ hn' ((p * q) ⊗ₜ[ℤ] ⁅a, b⁆), Nat.cast_smul_eq_nsmul,
          ← TensorProduct.tmul_smul, hab, TensorProduct.tmul_zero, smul_zero]
  refine huv ?_
  rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, ← hB, h0, map_zero]

/-- In genus two and more an abelian Lie ring is none, all cylinders being `Y_1`-equivalent to the
trivial one. -/
theorem not_isCylinderLieRing_of_isLieAbelian (hg : 2 ≤ g) (hT : IsYFiltration T)
    (h1 : ∀ x : Cylinder g, x ∈ yTerm g 1) [IsLieAbelian L] : ¬ IsCylinderLieRing cl := fun h => by
  obtain ⟨a, b, hab⟩ := exists_nsmul_lie_ne_zero hg hT h1 h
  exact hab 1 one_ne_zero (by rw [trivial_lie_zero, smul_zero])

/-- In genus three and more the zero ring is none: some class of degree one is not zero. -/
theorem not_isCylinderLieRing_of_subsingleton (hg : 3 ≤ g) [Subsingleton L] :
    ¬ IsCylinderLieRing cl := fun h => by
  obtain ⟨x, hx, hn⟩ := exists_yEquivalent_one_forall_pow_not_yEquivalent hg
  refine hn 1 one_ne_zero 2 le_rfl ?_
  simpa using (h.1 1 ⟨x, hx⟩ ⟨1, .refl _⟩ ⟨1, .refl _⟩).1 (Subsingleton.elim _ _)

end Cylinders

end FurtherTheorems.CylinderLieRingSanity

end
