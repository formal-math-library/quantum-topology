import Canon.Lemmas.BandInsulator.FreedMooreHom
import Canon.Lemmas.BandInsulator.ProductSplit
import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.KTheory.GradedPointClasses
import Canon.Lemmas.KTheory.GradedPointValues

/-!
# Odd automorphisms at a point of class D

At a point the particle-hole symmetry of class D is antilinear, has square one and exchanges even
and odd vectors.  With a complex conjugation of the even vectors it gives every graded bundle an odd
automorphism, so that Freed and Moore's K-group is zero.  In general none has square one, and the
classes of graded bundles modulo those with an odd automorphism of square one are Karoubi's group,
which has two elements.

## Main results

* `KTheory.GradedTwistedBundle.hasOddLinearAutomorphism_of_particleHole`: the odd automorphism.
* `AltlandZirnbauer.LatticeSymmetry.exists_not_hasOddInvolution_D`: the two conditions differ.
-/

noncomputable section

open AltlandZirnbauer Supplements.AlgebraClasses

namespace KTheory.GradedTwistedBundle

/-- An antilinear involution that exchanges even and odd vectors commutes with an odd
automorphism. -/
theorem exists_odd_commute {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : V →ₗ[ℂ] V} (hγ : ∀ v, γ (γ v) = v) {C : V →ₛₗ[starRingEnd ℂ] V} (hC : ∀ v, C (C v) = v)
    (h : ∀ v, C (γ v) = -γ (C v)) :
    ∃ u : V ≃ₗ[ℂ] V, (∀ v, u (γ v) = -γ (u v)) ∧ ∀ v, C (u v) = u (C v) := by
  obtain ⟨n, s, f, hf⟩ := exists_diagonal hγ
  -- a complex conjugation of the even vectors
  obtain ⟨K, hK⟩ : ∃ K : V →ₛₗ[starRingEnd ℂ] V,
      ∀ v i, f (K v) i = if s i = 1 then starRingEnd ℂ (f v i) else 0 :=
    ⟨{ toFun := fun v => f.symm fun i => if s i = 1 then starRingEnd ℂ (f v i) else 0
       map_add' := fun v w => f.injective (funext fun i => by
        simp only [LinearEquiv.apply_symm_apply, map_add, Pi.add_apply]
        split_ifs <;> simp)
       map_smul' := fun c v => f.injective (funext fun i => by simp) }, fun v i => by simp⟩
  have h₁ : ∀ v, K (γ v) = K v := fun v => f.injective (funext fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [hK, hf, h])
  have h₂ : ∀ v, γ (K v) = K v := fun v => f.injective (funext fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [hK, hf, h])
  have h₃ : ∀ v, K (K v) + K (K v) = v + γ v := fun v => f.injective (funext fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [hK, hf, h])
  have : IsAddTorsionFree V := .of_isTorsionFree ℂ V
  have h₄ : ∀ v, K (C (K v)) = 0 := fun v => by
    have h := congrArg K (h (K v))
    rw [h₂, map_neg, h₁] at h
    exact self_eq_neg.1 h
  let u : V →ₗ[ℂ] V :=
    { toFun := fun v => C (K v) + K (C v)
      map_add' := fun v w => by simp only [map_add]; abel
      map_smul' := fun c v => by simp }
  have hu : ∀ v, u v = C (K v) + K (C v) := fun _ => rfl
  have h₅ : Function.Involutive u := fun v => by
    have h₅ := congrArg C (h₃ (C v))
    rw [map_add, map_add, h, hC] at h₅
    simp only [hu, map_add, hC, h₄, map_zero]
    linear_combination (norm := module) (2⁻¹ : ℂ) • h₃ v + (2⁻¹ : ℂ) • h₅
  refine ⟨.ofInvolutive u h₅, fun v => ?_, fun v => ?_⟩
  · change u (γ v) = -γ (u v)
    rw [hu, hu, h, map_neg, h₁, h₁, map_add, neg_add, ← h, h₂, h₂]
  · simp [hu, hC, add_comm]

variable {τ : EquivariantTwist}

/-- **Odd automorphisms from a particle-hole symmetry**: over a point an odd antilinear symmetry of
square one gives every graded bundle an odd automorphism, if it generates the group with the
scalars. -/
theorem hasOddLinearAutomorphism_of_particleHole [Subsingleton τ.space]
    (P : GradedTwistedBundle τ (.trivial τ)) {s : τ.extension.carrier}
    (hφ : τ.antilinearSign (τ.extension.ext.rightHom s) = -1)
    (hc : τ.paritySign (τ.extension.ext.rightHom s) = -1) (hs : s * s = 1)
    (h : ∀ e, ∃ z, e = τ.extension.ext.inl z ∨ e = τ.extension.ext.inl z * s) :
    P.HasOddLinearAutomorphism := by
  obtain ⟨E, η, M, hM⟩ := P
  have hx : ∀ x, x = τ.liftAct s x := fun x => Subsingleton.elim _ _
  let C : ∀ x, E.bundle.E x →ₛₗ[starRingEnd ℂ] E.bundle.E x := fun x =>
    { toFun := E.op s (hx x)
      map_add' := map_add _
      map_smul' := fun c v => ((E.op s (hx x)).map_smulₛₗ c v).trans
        (congrArg (· • _) (by simp [signConj, hφ])) }
  have := fun x => finite_fibre E.bundle x
  choose u hu hu' using fun x => exists_odd_commute (η.toFun_toFun x) (C := C x)
    (fun v => (E.op_mul s s (hx x) (hx x) (Subsingleton.elim _ _) v).symm.trans
      ((op_eq_of_eq E hs _ (Subsingleton.elim _ _) v).trans (op_one E _ v)))
    fun v => (η.op_toFun s (hx x) v).trans (by rw [hc]; simp [C])
  refine ⟨u, continuous_of_subsingleton fun x => (u x).toLinearMap,
    continuous_of_subsingleton fun x => (u x).symm.toLinearMap, hu, fun e {x y} k v => ?_⟩
  obtain rfl := Subsingleton.elim x y
  obtain ⟨z, rfl | rfl⟩ := h e
  · exact (E.op_inl z k _).trans (((u x).map_smul _ v).symm.trans
      (congrArg (u x) (E.op_inl z k v).symm))
  · have hz : x = τ.liftAct (τ.extension.ext.inl z) x := Subsingleton.elim _ _
    have h₁ : ∀ w, E.op (τ.extension.ext.inl z * s) k w = (z : ℂ) • C x w := fun w =>
      (E.op_mul _ s (hx x) hz k w).trans (E.op_inl z hz _)
    exact (h₁ _).trans ((congrArg _ (hu' x v)).trans (((u x).map_smul _ _).symm.trans
      (congrArg (u x) (h₁ v).symm)))

end KTheory.GradedTwistedBundle

namespace AltlandZirnbauer.LatticeSymmetry

open KTheory

/-- **Odd automorphisms at a point of class D**: every graded bundle has an odd automorphism, but
not always one of square one.  So Freed and Moore's K-group is zero, while the classes modulo the
bundles with an odd automorphism of square one are Karoubi's group, which has two elements. -/
theorem exists_not_hasOddInvolution_D {σ : LatticeSymmetry 0}
    (h : σ.IsProductWithClass (.real .D)) :
    (∃ P : GradedTwistedBundle σ.twist (.trivial σ.twist), ¬ P.HasOddInvolution) ∧
      (∀ P : GradedTwistedBundle σ.twist (.trivial σ.twist), P.HasOddLinearAutomorphism) ∧
      Nonempty (ModuleClasses σ.twist ≃+ ZMod 2) ∧ Nonempty (KaroubiK σ.twist ≃+ ZMod 2) ∧
      Subsingleton (FreedMooreK σ.twist) := by
  have hσ : Subsingleton σ.twist.space := ⟨fun (χ ψ : σ.translations →* Circle) =>
    MonoidHom.ext fun n => by
      rw [← σ.basis.apply_symm_apply n, Subsingleton.elim (σ.basis.symm n) 1, map_one, map_one,
        map_one]⟩
  obtain ⟨e⟩ := (Supplements.moduleClasses_point_real h (s := 2) rfl).2.1 (.inr rfl)
  obtain ⟨f, -⟩ := ModuleClasses.exists_addEquiv_point (τ := σ.twist)
  have ho : ∀ P : GradedTwistedBundle σ.twist (.trivial σ.twist), P.HasOddLinearAutomorphism := by
    obtain ⟨S⟩ := nonempty_classSplit h
    let c : CartanLabel.symmetries (.real .D) := ⟨particleHole, Subgroup.mem_zpowers _⟩
    have hs : S.classLift c * S.classLift c = 1 := by
      rw [S.classLift_mul, show (CartanLabel.real .D).pairing c c = 1 from rfl,
        show c * c = 1 from rfl, S.classLift_one, mul_one, map_one, map_one]
    have hz : ∀ e, ∃ z, e = σ.extension.ext.inl z ∨ e = σ.extension.ext.inl z * S.classLift c := by
      refine fun e => ⟨(S.part e).circle, ?_⟩
      have hn : σ.splitting (S.shift e) = 1 := by
        rw [← σ.basis.apply_symm_apply (S.shift e), Subsingleton.elim (σ.basis.symm _) 1, map_one,
          map_one]
      have he := S.decomp e
      rw [hn, one_mul] at he
      rcases eq_one_or_eq_of_mem_zpowers (S.part e).base.2 with h | h
      · rw [show (S.part e).base = 1 from Subtype.ext h, S.classLift_one, mul_one] at he
        exact .inl he.symm
      · rw [show (S.part e).base = c from Subtype.ext h] at he
        exact .inr he.symm
    exact fun P => P.hasOddLinearAutomorphism_of_particleHole (s := S.classLift c)
      ((S.antiunitary_eq _).trans (by rw [S.part_classLift]; rfl))
      ((S.hamiltonian_eq _).trans (by rw [S.part_classLift]; rfl)) hs hz
  refine ⟨?_, ho, ⟨e⟩, ⟨f.symm.trans e⟩, ?_⟩
  · by_contra! hP
    have h₀ : AddMonoidHom.id (ModuleClasses σ.twist) = 0 :=
      ModuleClasses.hom_ext fun P => ModuleClasses.mk_of_hasOddInvolution (hP P)
    have h₁ : e.symm 1 = 0 := DFunLike.congr_fun h₀ (e.symm 1)
    exact absurd ((e.symm_apply_eq.1 h₁).trans (map_zero e)) (by decide)
  · have h₀ : AddMonoidHom.id (FreedMooreK σ.twist) = 0 :=
      FreedMooreK.hom_ext fun P => FreedMooreK.mk_of_hasOddLinearAutomorphism (ho P)
    exact ⟨fun a b => (DFunLike.congr_fun h₀ a).trans (DFunLike.congr_fun h₀ b).symm⟩

end AltlandZirnbauer.LatticeSymmetry

end
