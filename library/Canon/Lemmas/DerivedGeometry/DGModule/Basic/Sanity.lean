import Canon.DerivedGeometry.DG.HomComplex
import Canon.Lemmas.DerivedGeometry.DGExamples.OddGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.TwoTermModule
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Checks of the maps of dg modules

The maps are the cycles of degree zero of the complex of maps.  The maps out of the algebra are
the cycles of degree zero of the target, and over the dual numbers with `ε` in degree `1` and
`dε = 1` every map of the algebra to itself is a multiple of the identity.
-/

namespace DerivedGeometry.DGModuleMapSanity

universe u v

open CategoryTheory
open DGExamples (oddDual oddEps oddEps_mem d_oddEps)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- The maps are the cycles of degree zero of the complex of maps. -/
theorem exists_equiv_homCycles (M N : DGModule A) :
    ∃ e : DGModule.Hom M N ≃ DGModule.homCycles M N 0, ∀ f x, (e f).1 x = f.toLinearMap x := by
  refine ⟨Equiv.ofBijective (fun f => ⟨f.toLinearMap.toAddMonoidHom,
    ⟨fun hx => by rw [add_zero]; exact f.map_mem hx, fun _ x => by simp⟩, ?_⟩) ⟨?_, ?_⟩,
    fun _ _ => rfl⟩
  · exact AddMonoidHom.ext fun x => by simp [f.map_d]
  · exact fun f g h => DGModule.Hom.ext (LinearMap.ext fun x =>
      DFunLike.congr_fun (congrArg Subtype.val h) x)
  · rintro ⟨g, ⟨hmem, hsmul⟩, hd⟩
    refine ⟨⟨{ g with map_smul' := fun a x => ?_ }, fun hx => ?_, fun x => ?_⟩, rfl⟩
    · change g (a • x) = a • g x
      induction a using DirectSum.Decomposition.inductionOn A.deg with
      | zero => simp
      | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
      | @homogeneous e a => simpa using hsmul a.2 x
    · simpa using hmem hx
    · have h : N.d (g x) - ((0 : ℤ).negOnePow : ℤ) • g (M.d x) = 0 := DFunLike.congr_fun hd x
      rw [Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
      exact h.symm

/-- There is one map out of the algebra with a given value at one exactly if the value is a cycle
of degree zero. -/
theorem existsUnique_apply_one_iff (N : DGModule A) (y : N.carrier) :
    (∃! f : DGModule.Hom (DGModule.self A) N, f.toLinearMap (1 : A.carrier) = y) ↔
      y ∈ N.deg 0 ∧ N.d y = 0 := by
  constructor
  · rintro ⟨f, rfl, -⟩
    have h : A.d 1 = 0 := by simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
    exact ⟨f.map_mem (SetLike.one_mem_graded A.deg), (f.map_d (1 : A.carrier)).symm.trans
      ((congrArg f.toLinearMap h).trans (map_zero _))⟩
  · rintro ⟨h0, hd⟩
    refine ⟨⟨LinearMap.toSpanSingleton A.carrier N.carrier y, fun {n} (a : A.carrier) ha => ?_,
      fun (a : A.carrier) => ?_⟩, one_smul _ _,
      fun f hf => DGModule.Hom.ext (LinearMap.ext_ring ?_)⟩
    · change a • y ∈ N.deg n
      simpa using N.smul_mem ha h0
    · change A.d a • y = N.d (a • y)
      simp [N.d_smul_twist, hd]
    · exact hf.trans (one_smul _ _).symm

/-- A map of dg modules is an isomorphism exactly if it is bijective. -/
theorem isIso_iff_bijective {M N : DGModule A} (f : DGModule.Hom M N) :
    IsIso (C := DGModule A) (X := M) (Y := N) f ↔ Function.Bijective f.toLinearMap := by
  constructor
  · rintro ⟨g, h, h'⟩
    exact Function.bijective_iff_has_inverse.2 ⟨g.toLinearMap,
      fun x => LinearMap.congr_fun (congrArg DGModule.Hom.toLinearMap h) x,
      fun x => LinearMap.congr_fun (congrArg DGModule.Hom.toLinearMap h') x⟩
  · intro h
    have key (n : ℤ) (x : M.carrier) :
        f.toLinearMap (M.component n x) = N.component n (f.toLinearMap x) := by
      refine M.induction_on
        (C := fun x => f.toLinearMap (M.component n x) = N.component n (f.toLinearMap x)) x
        (by simp) (fun m y hy => ?_) fun y z hy hz => by simp [hy, hz]
      rcases eq_or_ne m n with rfl | hm
      · rw [M.component_of_mem hy, N.component_of_mem (f.map_mem hy)]
      · rw [M.component_of_mem_ne hy hm, N.component_of_mem_ne (f.map_mem hy) hm, map_zero]
    let e := LinearEquiv.ofBijective f.toLinearMap h
    have he (y : N.carrier) : f.toLinearMap (e.symm y) = y := e.apply_symm_apply y
    refine ⟨⟨e.symm, fun {n y} hy => ?_, fun y => ?_⟩, DGModule.hom_ext e.symm_apply_apply,
      DGModule.hom_ext he⟩
    · have hx : M.component n (e.symm y) = e.symm y := h.1 (by
        rw [key, he, N.component_of_mem hy])
      exact hx ▸ M.component_mem n _
    · exact h.1 (by rw [f.map_d]; exact (he _).trans (congrArg N.d (he y)).symm)

section TwoTerm

open DGExamples (twoTerm twoTerm_d_zero twoTerm_d_one)

variable {f g a b : A.carrier} (hf : f ∈ A.deg 0) (hdf : A.d f = 0) (hg : g ∈ A.deg 0)
  (hdg : A.d g = 0)

/-- Maps between two-term complexes are commutative squares: for cycles of degree zero,
`e₀ ↦ a e₀` and `e₁ ↦ b e₁` give a map from the complex of `f` to that of `g` exactly if
`f a = b g`. -/
theorem exists_twoTerm_iff (ha : a ∈ A.deg 0) (hda : A.d a = 0) (hb : b ∈ A.deg 0)
    (hdb : A.d b = 0) :
    (∃ φ : DGModule.Hom (twoTerm A hf hdf).toDGModule (twoTerm A hg hdg).toDGModule,
      φ.toLinearMap ((twoTerm A hf hdf).gen ⟨0⟩).val = Finsupp.single (⟨0⟩ : ULift (Fin 2)) a ∧
        φ.toLinearMap ((twoTerm A hf hdf).gen ⟨1⟩).val =
          Finsupp.single (⟨1⟩ : ULift (Fin 2)) b) ↔
      f * a = b * g := by
  let M := twoTerm A hf hdf
  let N := (twoTerm A hg hdg).toDGModule
  have d₀ : N.d (Finsupp.single ⟨0⟩ a) = (0 : ULift (Fin 2) →₀ A.carrier) := by
    refine Finsupp.ext fun ⟨i⟩ => ?_
    fin_cases i
    · exact (twoTerm_d_zero A hg hdg _).trans (by simp [hda])
    · exact (twoTerm_d_one A hg hdg _).trans (by simp)
  have d₁ : N.d (Finsupp.single ⟨1⟩ b) = Finsupp.single (⟨0⟩ : ULift (Fin 2)) (b * g) := by
    refine Finsupp.ext fun ⟨i⟩ => ?_
    fin_cases i
    · exact (twoTerm_d_zero A hg hdg _).trans (by simp [Twist.twist_apply hb])
    · exact (twoTerm_d_one A hg hdg _).trans (by simp [hdb])
  have key (w : M.basis → N.carrier) (h₀ : w ⟨0⟩ = Finsupp.single (⟨0⟩ : ULift (Fin 2)) a) :
      M.extend N w (M.differential ⟨1⟩) = Finsupp.single (⟨0⟩ : ULift (Fin 2)) (f * a) := by
    change M.extend N w (Finsupp.single ⟨0⟩ f) = _
    rw [Finsupp.linearCombination_single, h₀]
    exact Finsupp.smul_single ..
  constructor
  · rintro ⟨φ, h₀, h₁⟩
    have h := M.d_apply_gen φ ⟨1⟩
    rw [key _ h₀, h₁, d₁] at h
    exact (Finsupp.single_injective _ h).symm
  · intro h
    let v (i : ULift (Fin 2)) : ULift (Fin 2) →₀ A.carrier :=
      Finsupp.single i (if i.down = 0 then a else b)
    refine ⟨M.lift (N := N) v (fun ⟨i⟩ => ?_) fun ⟨i⟩ => ?_, M.lift_gen .., M.lift_gen ..⟩
    · fin_cases i
      · exact (twoTerm A hg hdg).single_mem ha (zero_add _)
      · exact (twoTerm A hg hdg).single_mem hb (zero_add _)
    · fin_cases i
      · exact d₀.trans (map_zero (M.extend N v)).symm
      · exact (d₁.trans (congrArg _ h.symm)).trans (key _ rfl).symm

end TwoTerm

/-- Over the dual numbers with `dε = 1` the maps from the algebra to itself are the multiples of
the identity. -/
theorem exists_smul_of_oddDual
    (f : DGModule.Hom (DGModule.self oddDual.obj) (DGModule.self oddDual.obj)) :
    ∃ c : ℚ, ∀ x : oddDual.obj.carrier, f.toLinearMap x = (c • x : oddDual.obj.carrier) := by
  have h₀ : f.toLinearMap (1 : oddDual.obj.carrier) ∈ (DGModule.self oddDual.obj).deg 0 :=
    f.map_mem (SetLike.one_mem_graded oddDual.obj.deg)
  obtain ⟨c, hc⟩ := h₀
  refine ⟨c, fun x => ?_⟩
  have h : f.toLinearMap x = x • f.toLinearMap (1 : oddDual.obj.carrier) := by
    refine Eq.trans ?_ (f.toLinearMap.map_smul x (1 : oddDual.obj.carrier))
    exact congrArg f.toLinearMap (mul_one x).symm
  rw [h, ← hc]
  exact (Algebra.commutes c x).symm.trans (Algebra.smul_def c x).symm

end DerivedGeometry.DGModuleMapSanity
