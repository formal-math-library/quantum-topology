import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Widening.ExampleNatGammaSpace

noncomputable section

namespace GammaSegalExample

open CategoryTheory Limits Opposite Simplicial GammaSegalSanity

/-- A map of discrete simplicial sets into a pullback of discrete simplicial sets, bijective onto
the fibre product of sets, is a weak equivalence. -/
theorem weakEquivalences_pullbackLift_const {A B C D : Type} (u : A ⟶ B) (v : A ⟶ C)
    (f : B ⟶ D) (g : C ⟶ D)
    (w : (Functor.const SimplexCategoryᵒᵖ).map u ≫ (Functor.const SimplexCategoryᵒᵖ).map f =
      (Functor.const SimplexCategoryᵒᵖ).map v ≫ (Functor.const SimplexCategoryᵒᵖ).map g)
    (hw : ∀ a, f (u a) = g (v a)) (hinj : Function.Injective fun a => (u a, v a))
    (hsurj : ∀ b c, f b = g c → ∃ a, u a = b ∧ v a = c) :
    SSet.weakEquivalences (pullback.lift _ _ w) := by
  let S := {p : B × C // f p.1 = g p.2}
  have h : Function.Bijective fun a => (⟨(u a, v a), hw a⟩ : S) :=
    ⟨fun a a' e => hinj (congrArg Subtype.val e), fun ⟨⟨b, c⟩, hbc⟩ =>
      (hsurj b c hbc).elim fun a ha => ⟨a, Subtype.ext (Prod.ext ha.1 ha.2)⟩⟩
  let e := Equiv.ofBijective _ h
  let P := pullback ((Functor.const SimplexCategoryᵒᵖ).map f)
    ((Functor.const SimplexCategoryᵒᵖ).map g)
  have cond : ∀ k (q : P.obj k), f ((pullback.fst _ _ : P ⟶ _).app k q) =
      g ((pullback.snd _ _ : P ⟶ _).app k q) := fun k q =>
    congrArg (fun ψ => ψ.app k q) (pullback.condition (f := (Functor.const SimplexCategoryᵒᵖ).map f)
      (g := (Functor.const SimplexCategoryᵒᵖ).map g))
  let inv : P ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A :=
    { app k := ↾fun q => e.symm
        ⟨((pullback.fst _ _ : P ⟶ _).app k q, (pullback.snd _ _ : P ⟶ _).app k q), cond k q⟩
      naturality k m θ := by
        ext q
        exact congrArg e.symm (Subtype.ext (Prod.ext (app_map_const _ θ q)
          (app_map_const _ θ q))) }
  have : IsIso (pullback.lift _ _ w) := by
    refine ⟨⟨inv, ?_, ?_⟩⟩
    · ext k a
      have h₁ : (pullback.fst _ _ : P ⟶ _).app k ((pullback.lift _ _ w).app k a) = u a :=
        congrArg (fun ψ => ψ.app k a) (pullback.lift_fst _ _ w)
      have h₂ : (pullback.snd _ _ : P ⟶ _).app k ((pullback.lift _ _ w).app k a) = v a :=
        congrArg (fun ψ => ψ.app k a) (pullback.lift_snd _ _ w)
      change e.symm ⟨((pullback.fst _ _ : P ⟶ _).app k ((pullback.lift _ _ w).app k a),
        (pullback.snd _ _ : P ⟶ _).app k ((pullback.lift _ _ w).app k a)), _⟩ = a
      rw [e.symm_apply_eq]
      exact Subtype.ext (Prod.ext h₁ h₂)
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        ext k q
        change u (e.symm _) = _
        exact congrArg (fun p => p.1.1) (e.apply_symm_apply _)
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        ext k q
        change v (e.symm _) = _
        exact congrArg (fun p => p.1.2) (e.apply_symm_apply _)
  exact weakEquivalences_of_isIso _

/-- The two pieces of an `(a + b)`-simplex of `Δ[n]` share a vertex. -/
theorem stdSimplex_segal_compat (n a b : ℕ) (x : Δ[n] _⦋a + b⦌) :
    Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op
        (Δ[n].map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op x) =
      Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op
        (Δ[n].map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op x) := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  show x _ = x _
  exact congrArg x (Fin.ext (by
    show (Fin.last a).val + 0 = (0 : Fin (b + 1)).val + a
    simp))

theorem stdSimplex_segal_injective (n a b : ℕ) :
    Function.Injective fun x : Δ[n] _⦋a + b⦌ =>
      (Δ[n].map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op x,
        Δ[n].map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op x) := by
  intro x x' hxx
  simp only [Prod.mk.injEq] at hxx
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  by_cases hi : i.val ≤ a
  · have := congrArg (fun y : Δ[n] _⦋a⦌ => y ⟨i.val, by omega⟩) hxx.1
    exact this
  · have := congrArg (fun y : Δ[n] _⦋b⦌ => y ⟨i.val - a, by omega⟩) hxx.2
    have e : (⟨i.val - a + a, by omega⟩ : Fin (a + b + 1)) = i := Fin.ext (by simp; omega)
    change x ⟨i.val - a + a, _⟩ = x' ⟨i.val - a + a, _⟩ at this
    rwa [e] at this

/-- An `a`-simplex and a `b`-simplex of `Δ[n]` that share the last vertex of the one and the first
vertex of the other glue to an `(a + b)`-simplex. -/
theorem stdSimplex_segal_surjective (n a b : ℕ) (y : Δ[n] _⦋a⦌) (z : Δ[n] _⦋b⦌)
    (hyz : Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op y =
      Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op z) :
    ∃ x : Δ[n] _⦋a + b⦌,
      Δ[n].map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op x = y ∧
        Δ[n].map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op x = z := by
  have hv : y (Fin.last a) = z 0 := congrArg (fun t : Δ[n] _⦋0⦌ => t 0) hyz
  let glue : Fin (a + b + 1) → Fin (n + 1) := fun i =>
    if h : i.val ≤ a then y ⟨i.val, by omega⟩ else z ⟨i.val - a, by omega⟩
  have mono : Monotone glue := by
    intro i j hij
    simp only [glue]
    by_cases hi : i.val ≤ a <;> by_cases hj : j.val ≤ a
    · rw [dif_pos hi, dif_pos hj]
      exact SSet.stdSimplex.monotone_apply y (Fin.mk_le_mk.mpr hij)
    · rw [dif_pos hi, dif_neg hj]
      calc y ⟨i.val, _⟩ ≤ y (Fin.last a) :=
            SSet.stdSimplex.monotone_apply y (Fin.mk_le_mk.mpr hi)
        _ = z 0 := hv
        _ ≤ z ⟨j.val - a, _⟩ := SSet.stdSimplex.monotone_apply z (Fin.zero_le _)
    · exact absurd (le_trans (Fin.le_def.mp hij) hj) hi
    · rw [dif_neg hi, dif_neg hj]
      exact SSet.stdSimplex.monotone_apply z
        (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (Fin.le_def.mp hij) a))
  refine ⟨SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋a + b⦌) ⟨glue, mono⟩, ?_, ?_⟩
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    change glue ⟨i.val + 0, _⟩ = y i
    simp only [glue]
    rw [dif_pos (by omega)]
    rfl
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    change glue ⟨i.val + a, _⟩ = z i
    simp only [glue]
    by_cases hi : i.val = 0
    · rw [dif_pos (by omega)]
      have e : i = 0 := Fin.ext hi
      subst e
      rw [← hv]
      exact congrArg y (Fin.ext (by simp))
    · rw [dif_neg (by omega)]
      exact congrArg z (Fin.ext (by simp))

/-- The nerve of `[n]`, the levelwise discrete Δ-space on `Δ[n]`, satisfies Segal's special
Δ-condition.
Catalogue: qt-def-segal-condition. -/
theorem isSegalSpecial_discrete_stdSimplex (n : ℕ) :
    SimplicialPresheaf.IsSegalSpecial (SimplicialPresheaf.discrete.obj Δ[n]) := by
  refine SimplicialPresheaf.isSegalSpecial_of_fibrant _ (injectiveFibrations_discrete _)
    fun a b => ?_
  exact weakEquivalences_pullbackLift_const
    (Δ[n].map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
    (Δ[n].map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)
    (Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
    (Δ[n].map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) _ (stdSimplex_segal_compat n a b)
    (stdSimplex_segal_injective n a b) (stdSimplex_segal_surjective n a b)

/-- The nerve of `[1]` (the walking arrow) satisfies Segal's special Δ-condition, and it is not
the terminal Δ-space: its space of objects has the two distinct vertices `0` and `1`.
Catalogue: qt-def-segal-condition. -/
theorem isSegalSpecial_discrete_stdSimplex_one :
    SimplicialPresheaf.IsSegalSpecial (SimplicialPresheaf.discrete.obj Δ[1]) ∧
      ∃ x y : ((SimplicialPresheaf.discrete.obj Δ[1]).obj (op ⦋0⦌)) _⦋0⦌, x ≠ y :=
  ⟨isSegalSpecial_discrete_stdSimplex 1,
    ⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 1, fun h => by
      have h' := congrArg (SSet.stdSimplex.obj₀Equiv (n := 1)) h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact absurd h' (by decide)⟩⟩

end GammaSegalExample
