import Canon.Lemmas.ClassicalLanglands.DModule.DualityChartSequence

/-!
# The lowest cohomology of the dual of a chart module

Near a chart with `m` coordinates the sections in degree `-m` of the cohomology of the dual of a
module localising there with finitely generated sections are the maps of its sections to the
operators, naturally and through the transposition.

## Main results

* `ClassicalLanglands.chartDualEval`
* `ClassicalLanglands.bijective_chartDualEval`
* `ClassicalLanglands.isLocalizingOn_chartDual_lowest`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry Opposite
  LanglandsStatement SheafOfModules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {U : X.left.Opens} {m : ℕ} (hU : IsAffineOpen U)
  (c : CoordinateSystem k Γ(X.left, U) (Fin m)) (hn : U ≤ dimensionLocus X m)
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The sections of the dual of the free module on a chart as operators. -/
def freeChartDualEquiv :
    sectionsModule X ((chartDual X U (-(m : ℤ))).obj
      (op (freeOn (differentialOperatorSheaf X) U))) U ≃+ differentialOperatorsOn X U :=
  (exists_freeChartDual_equiv hU c hn).choose

theorem freeChartDualEquiv_generatorMul (a : differentialOperatorsOn X U)
    (s : sectionsModule X ((chartDual X U (-(m : ℤ))).obj
      (op (freeOn (differentialOperatorSheaf X) U))) U) :
    freeChartDualEquiv hU c hn
        (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (generatorMul U a).op) U s) =
      a * freeChartDualEquiv hU c hn s :=
  (exists_freeChartDual_equiv hU c hn).choose_spec.1 a s

theorem freeChartDualEquiv_smul (P : differentialOperatorsOn X U)
    (s : sectionsModule X ((chartDual X U (-(m : ℤ))).obj
      (op (freeOn (differentialOperatorSheaf X) U))) U) :
    freeChartDualEquiv hU c hn (P • s) =
      freeChartDualEquiv hU c hn s * ((differentialFrameOn X hU c).transposeEquiv P).unop :=
  (exists_freeChartDual_equiv hU c hn).choose_spec.2 P s

section Functor

variable (F : (SheafOfModules.{u} (differentialOperatorSheaf X))ᵒᵖ ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X)) [F.Additive]
  (θ : sectionsModule X (F.obj (op (freeOn (differentialOperatorSheaf X) U))) U ≃+
    differentialOperatorsOn X U) (y : sectionsModule X (F.obj (op M)) U)

omit [CharZero k] [Smooth X.hom] in
private theorem value_add (s t : sectionsModule X M U) :
    θ (sectionsMapLinear (F.map (sectionHom U (s + t)).op) U y) =
      θ (sectionsMapLinear (F.map (sectionHom U s).op) U y) +
        θ (sectionsMapLinear (F.map (sectionHom U t).op) U y) :=
  (congrArg (fun q : freeOn _ U ⟶ M => θ (sectionsMapLinear (F.map q.op) U y))
    (sectionHom_add U s t)).trans ((congrArg (fun q => θ (sectionsMapLinear q U y))
      (F.map_add (f := (sectionHom U s).op) (g := (sectionHom U t).op))).trans (map_add θ _ _))

omit [CharZero k] [Smooth X.hom] [F.Additive] in
private theorem value_comp {A B C : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : A ⟶ B)
    (g : B ⟶ C) (z : sectionsModule X (F.obj (op C)) U) :
    sectionsMapLinear (F.map (f ≫ g).op) U z =
      sectionsMapLinear (F.map f.op) U (sectionsMapLinear (F.map g.op) U z) :=
  congrArg (fun q => sectionsMapLinear q U z) (F.map_comp g.op f.op)

omit [CharZero k] [Smooth X.hom] [F.Additive] in
private theorem value_smul (h : ∀ (a : differentialOperatorsOn X U) s,
    θ (sectionsMapLinear (F.map (generatorMul U a).op) U s) = a * θ s)
    (a : differentialOperatorsOn X U) (s : sectionsModule X M U) :
    θ (sectionsMapLinear (F.map (sectionHom U (a • s)).op) U y) =
      a * θ (sectionsMapLinear (F.map (sectionHom U s).op) U y) :=
  (congrArg (fun q : freeOn _ U ⟶ M => θ (sectionsMapLinear (F.map q.op) U y))
    (generatorMul_sectionHom (R := differentialOperatorSheaf X) U a s).symm).trans
      ((congrArg θ (value_comp F (generatorMul U a) (sectionHom U s) y)).trans (h a _))

omit [CharZero k] [Smooth X.hom] [F.Additive] in
private theorem value_map (f : M ⟶ N) (z : sectionsModule X (F.obj (op N)) U)
    (s : sectionsModule X M U) :
    sectionsMapLinear (F.map (sectionHom U s).op) U (sectionsMapLinear (F.map f.op) U z) =
      sectionsMapLinear (F.map (sectionHom U (sectionsMapLinear f U s)).op) U z :=
  (value_comp F (sectionHom U s) f z).symm.trans
    (congrArg (fun q : freeOn _ U ⟶ N => sectionsMapLinear (F.map q.op) U z)
      (sectionHom_comp U s f))

omit [CharZero k] [Smooth X.hom] [F.Additive] in
private theorem exact_sections_of_exact {p : N ⟶ M} (hmono : Mono (F.map p.op))
    {w : F.map p.op ≫ F.map (kernel.ι p).op = 0} (h : (ShortComplex.mk _ _ w).Exact) :
    Function.Injective (sectionsMapLinear (F.map p.op) U) ∧
      Function.Exact (sectionsMapLinear (F.map p.op) U)
        (sectionsMapLinear (F.map (kernel.ι p).op) U) :=
  ⟨(ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono ((sectionsAt U).map (F.map p.op)))),
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (h.map_of_mono_of_preservesKernel (sectionsAt U) hmono inferInstance)⟩

end Functor

/-- The value at a section of a section of the lowest cohomology of the dual. -/
def chartDualEval (y : sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op M)) U) :
    sectionsModule X M U →ₗ[differentialOperatorsOn X U] differentialOperatorsOn X U where
  toFun s := freeChartDualEquiv hU c hn
    (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (sectionHom U s).op) U y)
  map_add' s t := value_add (chartDual X U (-(m : ℤ))) (freeChartDualEquiv hU c hn) y s t
  map_smul' a s := value_smul (chartDual X U (-(m : ℤ))) (freeChartDualEquiv hU c hn) y
    (freeChartDualEquiv_generatorMul hU c hn) a s

theorem chartDualEval_add (y z : sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op M)) U) :
    chartDualEval hU c hn (y + z) = chartDualEval hU c hn y + chartDualEval hU c hn z :=
  LinearMap.ext fun _ => (congrArg (freeChartDualEquiv hU c hn) (map_add _ y z)).trans
    (map_add (freeChartDualEquiv hU c hn) _ _)

/-- Operators act on the values through the transposition, on the right. -/
theorem chartDualEval_smul (P : differentialOperatorsOn X U)
    (y : sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op M)) U) :
    chartDualEval hU c hn (P • y) =
      (differentialFrameOn X hU c).transposeEquiv P • chartDualEval hU c hn y :=
  LinearMap.ext fun s => (congrArg (freeChartDualEquiv hU c hn)
    ((sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (sectionHom U s).op) U).map_smul P y)).trans
      (freeChartDualEquiv_smul hU c hn P _)

/-- The values are natural. -/
theorem chartDualEval_map (f : M ⟶ N)
    (y : sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op N)) U) :
    chartDualEval hU c hn (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map f.op) U y) =
      (chartDualEval hU c hn y).comp (sectionsMapLinear f U) :=
  LinearMap.ext fun s => congrArg (freeChartDualEquiv hU c hn)
    (value_map (chartDual X U (-(m : ℤ))) f y s)

omit [CharZero k] [Smooth X.hom] in
/-- A map of the sections after the sections of a map kills those of its kernel. -/
theorem comp_kernel_eq_zero (f : M ⟶ N)
    (φ : sectionsModule X N U →ₗ[differentialOperatorsOn X U] differentialOperatorsOn X U) :
    (φ.comp (sectionsMapLinear f U)).comp (sectionsMapLinear (kernel.ι f) U) = 0 :=
  LinearMap.ext fun s => (congrArg φ (sectionsMapLinear_kernel_condition f U s)).trans (map_zero φ)

theorem chartDualEval_zero : chartDualEval hU c hn (M := M) 0 = 0 :=
  (AddMonoidHom.mk' (chartDualEval hU c hn) (chartDualEval_add hU c hn)).map_zero

/-- The values of the dual of the free module are all the maps. -/
theorem bijective_chartDualEval_freeOn :
    Function.Bijective (chartDualEval hU c hn (M := freeOn (differentialOperatorSheaf X) U)) := by
  let g := freeOnSection (differentialOperatorSheaf X) U
  have h : ∀ y, chartDualEval hU c hn y g = freeChartDualEquiv hU c hn y := fun y => by
    refine congrArg (freeChartDualEquiv hU c hn) ?_
    refine (congrArg (fun q : freeOn _ U ⟶ freeOn _ U => sectionsMapLinear
      ((chartDual X U (-(m : ℤ))).map q.op) U y) (sectionHom_ext U (g := 𝟙 _)
        (sectionHom_app U g))).trans ?_
    exact congrArg (fun q => sectionsMapLinear q U y) ((chartDual X U (-(m : ℤ))).map_id _)
  refine ⟨fun y z e => (freeChartDualEquiv hU c hn).injective
    ((h y).symm.trans ((LinearMap.congr_fun e g).trans (h z))), fun φ => ?_⟩
  obtain ⟨y, hy⟩ := (freeChartDualEquiv hU c hn).surjective (φ g)
  refine ⟨y, LinearMap.ext fun s => ?_⟩
  obtain ⟨a, rfl⟩ := surjective_toSpanSingleton_freeOnSection U s
  rw [LinearMap.toSpanSingleton_apply, LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg (a • ·) ((h y).trans hy)

omit [CharZero k] [Smooth X.hom] in
/-- A section of the value of an additive functor at a finite sum is the sum of its parts. -/
private theorem eq_sum_sectionsMapLinear (F : (SheafOfModules.{u} (differentialOperatorSheaf X))ᵒᵖ ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X)) [F.Additive] {l : ℕ}
    (G : Fin l → SheafOfModules.{u} (differentialOperatorSheaf X))
    (y : sectionsModule X (F.obj (op (⨁ G))) U) :
    y = ∑ i, sectionsMapLinear (F.map (biproduct.π G i).op) U
      (sectionsMapLinear (F.map (biproduct.ι G i).op) U y) := by
  let Ψ : (⨁ G ⟶ ⨁ G) →+ sectionsModule X (F.obj (op (⨁ G))) U :=
    AddMonoidHom.mk' (fun q => sectionsMapLinear (F.map q.op) U y) fun q q' =>
      congrArg (fun p => sectionsMapLinear p U y) (F.map_add (f := q.op) (g := q'.op))
  have h1 : Ψ (𝟙 _) = y := congrArg (fun q => sectionsMapLinear q U y) (F.map_id _)
  rw [← biproduct.total, map_sum] at h1
  exact h1.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (fun q => sectionsMapLinear q U y)
    (F.map_comp (biproduct.ι G i).op (biproduct.π G i).op))

/-- The values of the duals of finite sums of the free module are all the maps. -/
theorem bijective_chartDualEval_sumFreeOn (l : ℕ) :
    Function.Bijective (chartDualEval hU c hn (M := sumFreeOn U l)) := by
  let e : sectionsModule X ((chartDual X U (-(m : ℤ))).obj (op (sumFreeOn U l))) U →+
      (sectionsModule X (sumFreeOn U l) U →ₗ[differentialOperatorsOn X U]
        differentialOperatorsOn X U) :=
    AddMonoidHom.mk' (chartDualEval hU c hn) (chartDualEval_add hU c hn)
  refine ⟨(injective_iff_map_eq_zero e).2 fun y hy => ?_, fun φ => ?_⟩
  · refine (eq_sum_sectionsMapLinear (chartDual X U (-(m : ℤ))) _ y).trans
      (Finset.sum_eq_zero fun i _ => (congrArg _ ((bijective_chartDualEval_freeOn hU c hn).1
        (((chartDualEval_map hU c hn _ y).trans ((congrArg (LinearMap.comp · _) hy).trans
          (LinearMap.zero_comp _))).trans (chartDualEval_zero hU c hn).symm))).trans (map_zero _))
  · choose y hy using fun i => (bijective_chartDualEval_freeOn hU c hn).2
      (φ.comp (sectionsMapLinear (biproduct.ι (fun _ : Fin l => freeOn _ U) i) U))
    refine ⟨∑ i, sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (biproduct.π _ i).op) U (y i),
      (map_sum e _ _).trans (LinearMap.ext fun s => ?_)⟩
    conv_rhs => rw [sectionsMapLinear_biproduct_total (fun _ => freeOn _ U) U s, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (LinearMap.congr_fun (chartDualEval_map hU c hn _ (y i)) s).trans
      (LinearMap.congr_fun (hy i) _)

section Affine

omit [CharZero k] [Smooth X.hom] in
/-- Localising on an open passes along isomorphisms. -/
theorem isLocalizingOn_of_iso (e : M ≅ N) (hM : ((forgetAction X).obj M).IsLocalizingOn U) :
    ((forgetAction X).obj N).IsLocalizingOn U :=
  isLocalizingOn_of_bijective e.hom
    (fun V _ => ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation _ (op V)).mapIso e).hom) hM

include hU c in
/-- The sections over the chart of the lowest cohomology of the duals are left exact. -/
theorem exact_sections_chartDual_lowest {P M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (p : P ⟶ M) (hp : ∀ x ∈ U, Epi ((stalkAb _ x).map p)) (hK : IsChartModule U (kernel p)) :
    Function.Injective (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map p.op) U) ∧
      Function.Exact (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map p.op) U)
        (sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (kernel.ι p).op) U) := by
  obtain ⟨-, δ, w₁, w₂, -, h₂⟩ :=
    exists_chartDual_kernel_sequence p hp (-(m : ℤ) - 1) (-(m : ℤ)) (sub_add_cancel _ 1)
  obtain ⟨⟨w₀, h₀⟩, -⟩ := exists_chartDual_kernel_sequence p hp (-(m : ℤ)) _ rfl
  have hmono : Mono ((chartDual X U (-(m : ℤ))).map p.op) :=
    h₂.mono_g ((isZero_chartDual_of_lt hU c hK (by omega)).eq_of_src _ _)
  exact exact_sections_of_exact (chartDual X U (-(m : ℤ))) hmono h₀

/-- An additive contravariant functor takes finite sums to finite sums. -/
private theorem nonempty_obj_biproduct_iso {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D] (F : Cᵒᵖ ⥤ D)
    [F.Additive] {l : ℕ} (G : Fin l → C) :
    Nonempty (F.obj (op (⨁ G)) ≅ ⨁ fun i => F.obj (op (G i))) :=
  ⟨{ hom := biproduct.lift fun i => F.map (biproduct.ι G i).op
     inv := biproduct.desc fun i => F.map (biproduct.π G i).op
     hom_inv_id := by
       rw [biproduct.lift_desc]
       simp only [← Functor.map_comp, ← op_comp, ← Functor.map_sum, ← op_sum, biproduct.total,
         op_id, CategoryTheory.Functor.map_id]
     inv_hom_id := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by
       simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id,
         ← Functor.map_comp, ← op_comp]
       rcases eq_or_ne i j with rfl | h
       · rw [biproduct.ι_π_self, biproduct.ι_π_self, op_id, CategoryTheory.Functor.map_id]
       · rw [biproduct.ι_π_ne _ h.symm, biproduct.ι_π_ne _ h, op_zero, Functor.map_zero] }⟩

include hU c hn in
/-- The lowest cohomology of the duals of finite sums of the free module localises on the
chart. -/
theorem isLocalizingOn_chartDual_sumFreeOn (l : ℕ) :
    ((forgetAction X).obj ((chartDual X U (-(m : ℤ))).obj (op (sumFreeOn U l)))).IsLocalizingOn
      U :=
  isLocalizingOn_of_iso (nonempty_obj_biproduct_iso (chartDual X U (-(m : ℤ)))
      fun _ : Fin l => freeOn (differentialOperatorSheaf X) U).some.symm
    (isLocalizingOn_biproduct U _ fun _ => isLocalizingOn_chartDual_freeOn hU c hn)

variable [IsNoetherianRing (differentialOperatorsOn X U)]

include hU c hn in
/-- The values of the duals of chart modules are injective. -/
theorem injective_chartDualEval (hM : IsChartModule U M) :
    Function.Injective (chartDualEval hU c hn (M := M)) := by
  obtain ⟨l, p, hK, -, hp⟩ := exists_chart_presentation hU hM
  refine fun y z h => (exact_sections_chartDual_lowest hU c p hp hK).1
    ((bijective_chartDualEval_sumFreeOn hU c hn l).1 ?_)
  rw [chartDualEval_map, chartDualEval_map, h]

/-- **The lowest cohomology of the dual of a chart module is the dual of its sections.** -/
theorem bijective_chartDualEval (hM : IsChartModule U M) :
    Function.Bijective (chartDualEval hU c hn (M := M)) := by
  obtain ⟨l, p, hK, hsurj, hp⟩ := exists_chart_presentation hU hM
  refine ⟨injective_chartDualEval hU c hn hM, fun φ => ?_⟩
  obtain ⟨y, hy⟩ := (bijective_chartDualEval_sumFreeOn hU c hn l).2
    (φ.comp (sectionsMapLinear p U))
  have h0 : sectionsMapLinear ((chartDual X U (-(m : ℤ))).map (kernel.ι p).op) U y = 0 :=
    injective_chartDualEval hU c hn hK ((chartDualEval_map hU c hn (kernel.ι p) y).trans
      ((congrArg (LinearMap.comp · (sectionsMapLinear (kernel.ι p) U)) hy).trans
        ((comp_kernel_eq_zero p φ).trans (chartDualEval_zero hU c hn).symm)))
  obtain ⟨z, hz⟩ := ((exact_sections_chartDual_lowest hU c p hp hK).2 y).1 h0
  refine ⟨z, LinearMap.ext fun s => ?_⟩
  obtain ⟨t, rfl⟩ := hsurj s
  exact LinearMap.congr_fun ((chartDualEval_map hU c hn p z).symm.trans
    ((congrArg (chartDualEval hU c hn) hz).trans hy)) t

/-- A contravariant functor under which a presentation stays exact and its maps become injective
takes the presented object to the kernel of its value at the relations. -/
theorem nonempty_kernel_iso_of_exact {C D : Type*} [Category* C] [Abelian C] [Category* D]
    [Abelian D] (F : Cᵒᵖ ⥤ D) {M P P' : C} {p : P ⟶ M} (p' : P' ⟶ kernel p) [Mono (F.map p.op)]
    [Mono (F.map p'.op)] {w : F.map p.op ≫ F.map (kernel.ι p).op = 0}
    (h : (ShortComplex.mk _ _ w).Exact) :
    Nonempty (kernel (F.map (kernel.ι p).op ≫ F.map p'.op) ≅ F.obj (op M)) := by
  have w' : F.map p.op ≫ F.map (kernel.ι p).op ≫ F.map p'.op = 0 := by
    rw [← Category.assoc, w, zero_comp]
  let φ : ShortComplex.mk (F.map p.op) (F.map (kernel.ι p).op) w ⟶ ShortComplex.mk _ _ w' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map p'.op }
  exact ⟨(kernelIsKernel _).conePointUniqueUpToIso
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h).fIsKernel⟩

include hU c hn in
/-- **The lowest cohomology of the dual of a chart module localises on the chart.** -/
theorem isLocalizingOn_chartDual_lowest (hM : IsChartModule U M) :
    ((forgetAction X).obj ((chartDual X U (-(m : ℤ))).obj (op M))).IsLocalizingOn U := by
  obtain ⟨l, p, hK, -, hp⟩ := exists_chart_presentation hU hM
  obtain ⟨l', p', hK', -, hp'⟩ := exists_chart_presentation hU hK
  have hmono : ∀ {P A : SheafOfModules.{u} (differentialOperatorSheaf X)} (q : P ⟶ A),
      (∀ x ∈ U, Epi ((stalkAb _ x).map q)) → IsChartModule U (kernel q) →
        Mono ((chartDual X U (-(m : ℤ))).map q.op) := fun q hq hKq => by
    obtain ⟨-, δ, w₁, w₂, -, h₂⟩ :=
      exists_chartDual_kernel_sequence q hq (-(m : ℤ) - 1) (-(m : ℤ)) (sub_add_cancel _ 1)
    exact h₂.mono_g ((isZero_chartDual_of_lt hU c hKq (by omega)).eq_of_src _ _)
  have := hmono p hp hK
  have := hmono p' hp' hK'
  obtain ⟨⟨w, h⟩, -⟩ := exists_chartDual_kernel_sequence p hp (-(m : ℤ)) _ rfl
  obtain ⟨e⟩ := nonempty_kernel_iso_of_exact _ p' h
  exact isLocalizingOn_of_iso e
    (isLocalizingOn_kernel U (isLocalizingOn_chartDual_sumFreeOn hU c hn l)
      (isLocalizingOn_chartDual_sumFreeOn hU c hn l'))

end Affine

end ClassicalLanglands

end
