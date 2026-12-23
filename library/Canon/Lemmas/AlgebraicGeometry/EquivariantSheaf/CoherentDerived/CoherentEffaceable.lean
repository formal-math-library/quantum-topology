import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentSubsheaf

/-!
# Extensions of coherent modules are killed by coherent covers

An extension of positive degree of a coherent module `M` by a coherent module, formed among all
modules on a finite cover, is killed by an epimorphism from a coherent module to `M`.  For direct
images from one open `v` in the second place it is killed by a module that is free on `v`, and a
quasi-coherent module embeds into the sum of its direct images.

## Main results

* `FurtherTheory.exists_isCoherent_comp_eq_zero`
-/

universe w

open CategoryTheory Limits Abelian AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- A map of modules that is surjective on all opens and weights is an epimorphism. -/
theorem epi_of_app_surjective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ A, Function.Surjective (φ.hom.app A)) : Epi φ :=
  (Linear.IsLinearCopresheaf ℂ X.Site).ι.epi_of_epi_map
    ((NatTrans.epi_iff_epi_app _).2 fun A => (ModuleCat.epi_iff_surjective _).2 (h A))

variable [HasIntersections P] [IsNoetherianFlat X]

/-- A coherent module is a quotient of a quasi-coherent one that is free on `v`, so that its
extensions by direct images from `v` vanish. -/
theorem exists_cover_ext_interFunctor_eq_zero [HasExt.{w} X.Modules] {M : X.Modules}
    (hM : IsCoherent M) (v : P) :
    ∃ (E : X.Modules) (p : E ⟶ M), isQuasiCoherent X E ∧ Epi p ∧
      ∀ (N : X.Modules) (n : ℕ) (e : Ext E ((interFunctor X v).obj N) (n + 1)), e = 0 := by
  obtain ⟨a, b, w, rel, x, c, hp⟩ := hM v
  obtain ⟨B, π, y, ⟨_, hB, -⟩, hy⟩ := exists_isFreeOn w x
  let η := (interUnit X v).app M
  let θ := (interFunctor X v).map π
  have : Epi θ := epi_of_app_surjective _ fun A s => by
    obtain ⟨f, hf⟩ := (hp ⟨inter A.pos v, A.wt⟩ (le_inter_right A.pos v)).1 s
    refine ⟨∑ i, B.obj.map (f i) (y i), Eq.trans ?_ hf⟩
    refine (map_sum (π.hom.app (⟨inter A.pos v, A.wt⟩ : X.Site)).hom _ _).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [← hy i]
    exact app_map π _ (y i)
  let γ : B ⟶ pullback η θ := pullback.lift π ((interUnit X v).app B) ((interUnit X v).naturality π)
  have hM' := isQuasiCoherent_of_isCoherent hM
  refine ⟨pullback η θ, pullback.fst η θ, isQuasiCoherent_pullback hM' hB
    (isQuasiCoherent_interFunctor hM' v) η θ, inferInstance, fun N n e => ?_⟩
  have : IsIso ((interFunctor X v).map γ) := by
    have hsnd : IsIso ((interFunctor X v).map (pullback.snd η θ)) :=
      ((IsPullback.of_hasPullback η θ).map (interFunctor X v)).isIso_snd_of_isIso
    have h : (interFunctor X v).map γ ≫ (interFunctor X v).map (pullback.snd η θ) =
        (interFunctor X v).map ((interUnit X v).app B) := by
      rw [← Functor.map_comp, pullback.lift_snd]
    have : IsIso ((interFunctor X v).map γ ≫ (interFunctor X v).map (pullback.snd η θ)) :=
      h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ ((interFunctor X v).map (pullback.snd η θ))
  exact ext_eq_zero_of_isIso_map (interFunctor X v) (interUnit X v) γ e

variable [HasExt.{w} X.Modules] [HasCuts X] [Finite P]

/-- Extensions by the direct images from finitely many opens are killed by one coherent cover. -/
theorem exists_isCoherent_comp_interFunctor_eq_zero {M : X.Modules} (hM : IsCoherent M)
    (N : X.Modules) {n : ℕ} (e : ∀ v, Ext M ((interFunctor X v).obj N) (n + 1)) (s : Finset P) :
    ∃ (L : X.Modules) (p : L ⟶ M), IsCoherent L ∧ Epi p ∧
      ∀ v ∈ s, (Ext.mk₀ p).comp (e v) (zero_add _) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨M, 𝟙 M, hM, inferInstance, by simp⟩
  | insert v s _ ih =>
    obtain ⟨L, p, hL, hp, hs⟩ := ih
    obtain ⟨E, q, hE, hq, h0⟩ := exists_cover_ext_interFunctor_eq_zero hL v
    obtain ⟨L', f, hL', hf⟩ := exists_isCoherent_cover hE hL q
    refine ⟨L', (f ≫ q) ≫ p, hL', epi_comp _ _, fun u hu => ?_⟩
    obtain rfl | hu := Finset.mem_insert.1 hu
    · rw [Category.assoc, ← Ext.mk₀_comp_mk₀_assoc, h0 N n ((Ext.mk₀ (q ≫ p)).comp (e u) _),
        Ext.comp_zero]
    · rw [← Ext.mk₀_comp_mk₀_assoc, hs u hu, Ext.comp_zero]

omit [HasExt.{w} X.Modules] [HasCuts X] [IsNoetherianFlat X] in
/-- A module embeds into the sum of its direct images from all opens. -/
theorem mono_lift_interUnit [HasFiniteBiproducts X.Modules] (N : X.Modules) :
    Mono (biproduct.lift fun v => (interUnit X v).app N) := by
  let F (v : P) : X.Modules := (interFunctor X v).obj N
  let f : N ⟶ biproduct F := biproduct.lift fun v => (interUnit X v).app N
  refine (Linear.IsLinearCopresheaf ℂ X.Site).ι.mono_of_mono_map
    ((NatTrans.mono_iff_mono_app _).2 fun A => ?_)
  let π : biproduct F ⟶ F A.pos := biproduct.π F A.pos
  let r : (F A.pos).obj.obj A ⟶ N.obj.obj A :=
    N.obj.map (resHom X (inter_le (le_refl A.pos) le_rfl) A.wt)
  have hf : f ≫ π = (interUnit X A.pos).app N := biproduct.lift_π _ A.pos
  have h : f.hom.app A ≫ π.hom.app A ≫ r = 𝟙 _ := by
    rw [← Category.assoc]
    refine (congrArg (fun φ : N ⟶ F A.pos => φ.hom.app A ≫ r) hf).trans ?_
    exact (N.obj.map_comp _ _).symm.trans ((congrArg N.obj.map
      (resHom_comp X (le_inter_left _ _) _ _)).trans (N.obj.map_id A))
  exact mono_of_mono_fac h

/-- After a coherent cover, an extension of a coherent module by a quasi-coherent one is the product
of an extension of lower degree and a short exact sequence of quasi-coherent modules. -/
theorem exists_comp_extClass_eq {M N : X.Modules} (hM : IsCoherent M) (hN : isQuasiCoherent X N)
    {n : ℕ} (e : Ext M N (n + 1)) :
    ∃ (I Q : X.Modules) (i : N ⟶ I) (q : I ⟶ Q) (w : i ≫ q = 0)
      (hS : (ShortComplex.mk i q w).ShortExact) (L : X.Modules) (p : L ⟶ M) (β : Ext L Q n),
      isQuasiCoherent X I ∧ isQuasiCoherent X Q ∧ IsCoherent L ∧ Epi p ∧
        β.comp hS.extClass rfl = (Ext.mk₀ p).comp e (zero_add _) := by
  cases nonempty_fintype P
  have := Abelian.hasFiniteBiproducts (C := X.Modules)
  let i := biproduct.lift fun v => (interUnit X v).app N
  have : Mono i := mono_lift_interUnit N
  have hI : isQuasiCoherent X (biproduct fun v => (interFunctor X v).obj N) :=
    (isQuasiCoherent X).prop_of_isLimit_fan (biproduct.isLimit _) fun v =>
      isQuasiCoherent_interFunctor hN v
  have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
  obtain ⟨L, p, hL, hp, h⟩ := exists_isCoherent_comp_interFunctor_eq_zero hM N
    (fun v => (e.comp (Ext.mk₀ i) (add_zero _)).comp (Ext.mk₀ (biproduct.π _ v)) (add_zero _))
    Finset.univ
  obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ L hS ((Ext.mk₀ p).comp e (zero_add _))
    ((Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans <|
      (Ext.addEquivBiproduct L (biproduct.isBilimit _) (n + 1)).map_eq_zero_iff.1 <|
        funext fun v => (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans (h v (Finset.mem_univ v)))
    rfl
  exact ⟨_, _, i, _, _, hS, L, p, β, hI, (isQuasiCoherent X).prop_cokernel i hN hI, hL, hp, hβ⟩

/-- **Extensions of coherent modules are killed by coherent covers.** -/
theorem exists_isCoherent_comp_eq_zero {n : ℕ} {M N : X.Modules} (hM : IsCoherent M)
    (hN : isQuasiCoherent X N) (e : Ext M N (n + 1)) :
    ∃ (L : X.Modules) (p : L ⟶ M), IsCoherent L ∧ Epi p ∧
      (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  induction n generalizing M N with
  | zero =>
    obtain ⟨I, Q, i, q, w, hS, L, p, β, hI, hQ, hL, hp, hβ⟩ := exists_comp_extClass_eq hM hN e
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective L Q).2 β
    have := hS.epi_g
    obtain ⟨L', f, hL', hf⟩ := exists_isCoherent_cover
      (isQuasiCoherent_pullback hI (isQuasiCoherent_of_isCoherent hL) hQ q b) hL (pullback.snd q b)
    refine ⟨L', (f ≫ pullback.snd q b) ≫ p, hL', epi_comp _ _, ?_⟩
    have h : (f ≫ pullback.snd q b) ≫ b = (f ≫ pullback.fst q b) ≫ q := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    rw [← Ext.mk₀_comp_mk₀_assoc, ← hβ, ← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) rfl,
      Ext.mk₀_comp_mk₀, h, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) rfl]
    exact (congrArg (fun z => (Ext.mk₀ _).comp z (zero_add 1)) hS.comp_extClass).trans
      (Ext.comp_zero _ _ _ _ _)
  | succ n ih =>
    obtain ⟨I, Q, i, q, w, hS, L, p, β, hI, hQ, hL, hp, hβ⟩ := exists_comp_extClass_eq hM hN e
    obtain ⟨L', p', hL', hp', h⟩ := ih hL hQ β
    refine ⟨L', p' ≫ p, hL', epi_comp _ _, ?_⟩
    rw [← Ext.mk₀_comp_mk₀_assoc, ← hβ, ← Ext.comp_assoc _ _ _ (zero_add (n + 1)) rfl (by omega), h,
      Ext.zero_comp]

end FurtherTheory

end
