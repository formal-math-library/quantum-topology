import Canon.RepresentationTheory.Hecke.Cells.Twisted

/-!
# Twisted traces on a line

For objects `(A, φ)` and `(A', φ')` of the twisted category the map `f ↦ f^!` has order `n`. When it
acts on a line, its trace is an `n`-th root of unity, and one multiple of `φ` has trace `1`.
-/

universe v u

open CategoryTheory Module

namespace ComplementaryLemmas.TwistedTrace

variable {C : Type u} [Category.{v} C] {n : ℕ} (P : PeriodicFunctor C n) (k : Type*) [Field k]
  [Preadditive C] [Linear k C] [P.functor.Additive] [P.functor.Linear k]

/-- The iterates of `f ↦ f^!` in terms of those of `φ` and `φ'`. -/
theorem map_comp_iterateStr (X Y : P.Twisted) (f : X.obj.a ⟶ Y.obj.a) (m : ℕ) :
    (P.functor.nthIterate m).map f ≫ Y.obj.iterateStr m =
      X.obj.iterateStr m ≫ (P.bang k X Y)^[m] f := by
  induction m with
  | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
  | succ m ih =>
    have := X.property.1
    have h (g : X.obj.a ⟶ Y.obj.a) :
        P.functor.map g ≫ Y.obj.str = X.obj.str ≫ P.bang k X Y g := by
      change _ = X.obj.str ≫ inv X.obj.str ≫ P.functor.map g ≫ Y.obj.str
      rw [IsIso.hom_inv_id_assoc]
    rw [Function.iterate_succ_apply']
    change P.functor.map ((P.functor.nthIterate m).map f) ≫
      P.functor.map (Y.obj.iterateStr m) ≫ Y.obj.str =
        (P.functor.map (X.obj.iterateStr m) ≫ X.obj.str) ≫ _
    rw [← Functor.map_comp_assoc, ih, Functor.map_comp_assoc, h, Category.assoc]

/-- The map `f ↦ f^!` has order `n`. -/
theorem bang_iterate (X Y : P.Twisted) (f : X.obj.a ⟶ Y.obj.a) : (P.bang k X Y)^[n] f = f := by
  have h := map_comp_iterateStr P k X Y f n
  rw [X.property.2, Y.property.2] at h
  exact (cancel_epi _).1 (h.symm.trans (P.period.hom.naturality f))

variable {k}

/-- An endomorphism of a line is multiplication by its trace. -/
theorem eq_trace_smul {V : Type*} [AddCommGroup V] [Module k V] (hV : finrank k V = 1)
    (T : V →ₗ[k] V) : T = LinearMap.trace k V T • LinearMap.id := by
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 hV
  obtain ⟨c, hc⟩ := h (T v)
  have hT : T = c • LinearMap.id := LinearMap.ext fun w ↦ by
    obtain ⟨a, rfl⟩ := h w
    rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  have : FiniteDimensional k V := .of_finrank_eq_succ hV
  rw [hT, map_smul, LinearMap.trace_id, hV, Nat.cast_one, smul_eq_mul, mul_one]

variable (X Y : P.Twisted) (N : Submodule k (X.obj.a ⟶ Y.obj.a))
  (hN : N ≤ N.comap (P.bang k X Y))

/-- The trace of `f ↦ f^!` on a line is an `n`-th root of unity. -/
theorem twistedTrace_pow (h1 : finrank k ((X.obj.a ⟶ Y.obj.a) ⧸ N) = 1) :
    P.twistedTrace k X Y N hN ^ n = 1 := by
  set c := P.twistedTrace k X Y N hN
  have hT (v : (X.obj.a ⟶ Y.obj.a) ⧸ N) : N.mapQ N (P.bang k X Y) hN v = c • v :=
    DFunLike.congr_fun (eq_trace_smul h1 (N.mapQ N (P.bang k X Y) hN)) v
  have hm (m : ℕ) (f : X.obj.a ⟶ Y.obj.a) :
      N.mkQ ((P.bang k X Y)^[m] f) = c ^ m • N.mkQ f := by
    induction m with
    | zero => rw [pow_zero, one_smul, Function.iterate_zero, id]
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]
      exact hT (N.mkQ ((P.bang k X Y)^[m] f))
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨f, rfl⟩ := N.mkQ_surjective v
  have h := hm n f
  rw [bang_iterate] at h
  exact smul_left_injective k hv (h.symm.trans (one_smul k _).symm)

/-- The inverse of a multiple of an isomorphism. -/
theorem isIso_smul {A B : C} (φ : A ⟶ B) [IsIso φ] {c : k} (hc : c ≠ 0) : IsIso (c • φ) :=
  ⟨c⁻¹ • inv φ, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc],
    by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]⟩

omit [P.functor.Additive] in
/-- The multiples of `φ` by `n`-th roots of unity are again objects of the twisted category. -/
theorem isTwisted_smul {A : C} {φ : P.functor.obj A ⟶ A} (h : P.IsTwisted ⟨A, φ⟩) {c : k}
    (hc : c ^ n = 1) : P.IsTwisted ⟨A, c • φ⟩ := by
  have := h.1
  refine ⟨isIso_smul φ fun h0 ↦ ?_, ?_⟩
  · rw [h0, zero_pow P.pos.ne'] at hc
    exact zero_ne_one hc
  · have hm (m : ℕ) : (⟨A, c • φ⟩ : Endofunctor.Algebra P.functor).iterateStr m =
        c ^ m • (⟨A, φ⟩ : Endofunctor.Algebra P.functor).iterateStr m := by
      induction m with
      | zero => rw [pow_zero, one_smul]; rfl
      | succ m ih =>
        change P.functor.map _ ≫ (c • φ) = c ^ (m + 1) • (P.functor.map _ ≫ φ)
        rw [ih, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_succ]
    rw [hm, hc, one_smul]
    exact h.2

variable {P} in
/-- The trace of `(A, cφ)` is `c⁻¹` times that of `(A, φ)`. -/
theorem twistedTrace_smul {A : C} {φ : P.functor.obj A ⟶ A} (h : P.IsTwisted ⟨A, φ⟩) {c : k}
    (hc : c ≠ 0) (h' : P.IsTwisted ⟨A, c • φ⟩) (N : Submodule k (A ⟶ Y.obj.a))
    (hN : N ≤ N.comap (P.bang k ⟨⟨A, φ⟩, h⟩ Y)) (hN' : N ≤ N.comap (P.bang k ⟨⟨A, c • φ⟩, h'⟩ Y)) :
    P.twistedTrace k ⟨⟨A, c • φ⟩, h'⟩ Y N hN' = c⁻¹ * P.twistedTrace k ⟨⟨A, φ⟩, h⟩ Y N hN := by
  have := h.1
  have := h'.1
  have hb : P.bang k ⟨⟨A, c • φ⟩, h'⟩ Y = c⁻¹ • P.bang k ⟨⟨A, φ⟩, h⟩ Y := LinearMap.ext fun f ↦ by
    change inv (c • φ) ≫ P.functor.map f ≫ Y.obj.str = c⁻¹ • (inv φ ≫ P.functor.map f ≫ Y.obj.str)
    rw [← Linear.smul_comp]
    congr 1
    exact IsIso.inv_eq_of_hom_inv_id (by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc])
  have hT : N.mapQ N (P.bang k ⟨⟨A, c • φ⟩, h'⟩ Y) hN' =
      c⁻¹ • N.mapQ N (P.bang k ⟨⟨A, φ⟩, h⟩ Y) hN := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f ↦ ?_)
    exact congrArg N.mkQ (DFunLike.congr_fun hb f)
  rw [PeriodicFunctor.twistedTrace, hT, map_smul, smul_eq_mul]
  rfl

end ComplementaryLemmas.TwistedTrace
