import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.NonemptyIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap

/-!
# Finiteness for systems of modules on the intersections of an affine cover

Finitely generated modules over the functions on the intersections of a finite affine cover of a
separated locally Noetherian scheme, with transition maps that are base changes along restriction,
are the sections of a coherent module.  So on a scheme proper over a Noetherian ring the ordered
complex of such a system has finitely generated cohomology over the ring.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_coherent_of_isBaseChangeMap`: the module;
* `AlgebraicGeometry.Scheme.Modules.finite_homology_complex_of_isBaseChangeMap`: finiteness.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

namespace IsAffineOpen

variable {X : Scheme.{u}} [QuasiSeparatedSpace X] {W W' V : X.Opens} {hW : IsAffineOpen W}
  {hW' : IsAffineOpen W'} {P : ModuleCat.{u} Γ(X, W)} {P' : ModuleCat.{u} Γ(X, W')}

/-- Along a base change from `W` to `W'` the sections of the module of `P` over an open `V` which
meets `W` in `W'` are the elements of `P'`. -/
theorem bijective_toModuleOnSection_moduleOnMap (h : W' ≤ W) (h' : W' ≤ V) (hV : W ⊓ V ≤ W')
    (g : P →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] P')
    (hg : (X.presheaf.map (homOfLE h).op).hom.IsBaseChangeMap g.toAddMonoidHom) :
    Function.Bijective (hW'.toModuleOnSection h' (hW.moduleOnMap hW' h g)) := by
  have := hW.isQuasicoherent_moduleOn P
  let T := hW'.toModuleOnSection le_rfl (hW.moduleOnMap hW' h g)
  have hT : ⇑(hW'.toModuleOnSection h' (hW.moduleOnMap hW' h g)) =
      T ∘ (hW.moduleOn.obj P).res h' :=
    funext fun x ↦ (hW'.toModuleOnSection_res le_rfl h' (hW.moduleOnMap hW' h g) x).symm
  rw [hT]
  refine Function.Bijective.comp ?_ (hW.bijective_res_moduleOn h' hV)
  let v : Γ(hW.moduleOn.obj P, W) ≃+ P :=
    AddEquiv.ofBijective _ hW.bijective_toModuleOnSection_id
  have hv (r : Γ(X, W)) (z : Γ(hW.moduleOn.obj P, W)) : v (r • z) = r • v z :=
    (hW.toModuleOnSection_smul le_rfl _ r z).trans (congrArg (· • v z)
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op W)) r))
  let w : Γ(hW.moduleOn.obj P, W') →ₗ[Γ(X, W')] P' :=
    { toFun := T
      map_add' := map_add T
      map_smul' := fun r x ↦ (hW'.toModuleOnSection_smul le_rfl _ r x).trans (congrArg (· • T x)
        (ConcreteCategory.congr_hom (X.presheaf.map_id (op W')) r)) }
  refine (isBaseChangeMap_res (hW.moduleOn.obj P) hW hW' h).bijective_of_comp
    (hg.of_addEquiv (u' := g.toAddMonoidHom.comp v.toAddMonoidHom) (RingEquiv.refl _)
      (RingEquiv.refl _) (fun _ ↦ rfl) v.symm (AddEquiv.refl _) (fun r x ↦ v.injective ?_)
      (fun _ _ ↦ rfl) fun x ↦ ?_) w fun x ↦ ?_
  · rw [v.apply_symm_apply]
    exact ((hv r (v.symm x)).trans (congrArg (r • ·) (v.apply_symm_apply x))).symm
  · exact congrArg g (v.apply_symm_apply x)
  · refine (hW'.toModuleOnSection_res le_rfl h (hW.moduleOnMap hW' h g) x).trans ?_
    rw [← Category.id_comp (hW.moduleOnMap hW' h g)]
    exact toModuleOnSection_comp_moduleOnMap h le_rfl g _ x

end IsAffineOpen

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- Sections of the factors come from a section of the product. -/
theorem exists_pi_app_eq {σ : Type u} [Finite σ] (P : σ → X.Modules) (V : X.Opens)
    (x : ∀ i, Γ(P i, V)) : ∃ y : Γ(∏ᶜ P, V), ∀ i, (Pi.π P i).app V y = x i := by
  let F := Concrete.productEquiv (fun i ↦ Γ(P i, V))
  let e : Γ(∏ᶜ P, V) ≅ ∏ᶜ fun i ↦ Γ(P i, V) := PreservesProduct.iso (openSectionsFunctor V) P
  refine ⟨e.inv (F.symm x), fun i ↦ ?_⟩
  have he : F (e.hom (e.inv (F.symm x))) i = (Pi.π P i).app V (e.inv (F.symm x)) := by
    simp only [F, Concrete.productEquiv_apply_apply]
    rw [← ConcreteCategory.comp_apply]
    exact congr($(piComparison_comp_π (openSectionsFunctor V) P i) (e.inv (F.symm x)))
  rw [← he, Iso.inv_hom_id_apply, Equiv.apply_symm_apply]

variable {ι : Type}

/-- A system of quasi-coherent modules on the nonempty finite subsets of a finite set has a
quasi-coherent module mapping to it compatibly, whose sections are the families of sections at
the singletons that agree at the pairs. -/
theorem exists_glued_modules [Finite ι] (N : {s : Finset ι // s.Nonempty} → X.Modules)
    [∀ s, (N s).IsQuasicoherent] [DecidableEq ι] (μ : ∀ s t, s.1 ⊆ t.1 → (N s ⟶ N t))
    (hid : ∀ s, μ s s subset_rfl = 𝟙 _)
    (hcomp : ∀ s t r h h', μ s t h ≫ μ t r h' = μ s r (h.trans h')) :
    ∃ (M : X.Modules) (ψ : ∀ s, M ⟶ N s), M.IsQuasicoherent ∧
      (∀ s t h, ψ s ≫ μ s t h = ψ t) ∧
      (∀ V (x : Γ(M, V)),
        (∀ i, (ψ ⟨{i}, Finset.singleton_nonempty i⟩).app V x = 0) → x = 0) ∧
      ∀ V (x : ∀ i, Γ(N ⟨{i}, Finset.singleton_nonempty i⟩, V)),
        (∀ i l, (μ ⟨{i}, Finset.singleton_nonempty i⟩
            ⟨{i} ∪ {l}, (Finset.singleton_nonempty i).inl⟩ Finset.subset_union_left).app V (x i) =
          (μ ⟨{l}, Finset.singleton_nonempty l⟩
            ⟨{i} ∪ {l}, (Finset.singleton_nonempty i).inl⟩ Finset.subset_union_right).app V (x l)) →
        ∃ z, ∀ i, (ψ ⟨{i}, Finset.singleton_nonempty i⟩).app V z = x i := by
  let one (i : ι) : {s : Finset ι // s.Nonempty} := ⟨{i}, Finset.singleton_nonempty i⟩
  let two (q : ι × ι) : {s : Finset ι // s.Nonempty} :=
    ⟨{q.1} ∪ {q.2}, (Finset.singleton_nonempty q.1).inl⟩
  let F₀ (i : ULift.{u} ι) : X.Modules := N (one i.down)
  let F₁ (q : ULift.{u} (ι × ι)) : X.Modules := N (two q.down)
  let a : ∏ᶜ F₀ ⟶ ∏ᶜ F₁ := Pi.lift fun q ↦
    Pi.π F₀ ⟨q.down.1⟩ ≫ μ (one q.down.1) (two q.down) Finset.subset_union_left -
      Pi.π F₀ ⟨q.down.2⟩ ≫ μ (one q.down.2) (two q.down) Finset.subset_union_right
  have := isQuasicoherent_pi F₀
  have := isQuasicoherent_pi F₁
  let c (i : ι) : kernel a ⟶ N (one i) := kernel.ι a ≫ Pi.π F₀ ⟨i⟩
  have hc (i l : ι) (t : {s : Finset ι // s.Nonempty}) (hi : (one i).1 ⊆ t.1)
      (hl : (one l).1 ⊆ t.1) : c i ≫ μ (one i) t hi = c l ≫ μ (one l) t hl := by
    have h := congrArg (· ≫ Pi.π F₁ ⟨(i, l)⟩) (kernel.condition a)
    simp only [a, Category.assoc, Pi.lift_π, zero_comp, Preadditive.comp_sub, sub_eq_zero] at h
    rw [← hcomp (one i) (two (i, l)) t Finset.subset_union_left (Finset.union_subset hi hl),
      ← hcomp (one l) (two (i, l)) t Finset.subset_union_right (Finset.union_subset hi hl)]
    simpa only [c, Category.assoc] using congrArg (· ≫ μ (two (i, l)) t _) h
  let ψ (s : {s : Finset ι // s.Nonempty}) : kernel a ⟶ N s :=
    c s.2.choose ≫ μ (one s.2.choose) s (Finset.singleton_subset_iff.2 s.2.choose_spec)
  have hψ (i : ι) : ψ (one i) = c i := by
    refine (hc _ i (one i) _ subset_rfl).trans ?_
    rw [hid, Category.comp_id]
  refine ⟨kernel a, ψ, isQuasicoherent_kernel a, fun s t h ↦ ?_, fun V x hx ↦ ?_, fun V x hx ↦ ?_⟩
  · simp only [ψ, Category.assoc, hcomp]
    exact hc _ _ _ _ _
  · refine app_injective_of_mono (kernel.ι a) V ((pi_ext F₀ V fun i ↦ ?_).trans (map_zero _).symm)
    rw [map_zero]
    exact (congrArg (fun f : kernel a ⟶ N (one i.down) ↦ f.app V x) (hψ i.down)).symm.trans
      (hx i.down)
  · obtain ⟨z, hz⟩ := exists_pi_app_eq F₀ V fun i ↦ x i.down
    obtain ⟨w, hw⟩ := exists_app_eq_of_exact (S := ShortComplex.mk _ _ (kernel.condition a))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel a)) V z (pi_ext F₁ V fun q ↦ by
        rw [map_zero, ← ConcreteCategory.comp_apply, ← Hom.comp_app]
        simp only [a, Pi.lift_π]
        rw [Hom.sub_app]
        refine sub_eq_zero.2 ?_
        simp only [Hom.comp_app, ConcreteCategory.comp_apply, hz]
        exact hx q.down.1 q.down.2)
    refine ⟨w, fun i ↦ ?_⟩
    refine (congrArg (fun f : kernel a ⟶ N (one i) ↦ f.app V w) (hψ i)).trans ?_
    exact (congrArg ((Pi.π F₀ ⟨i⟩).app V) hw).trans (hz ⟨i⟩)

variable [X.IsSeparated] {U : ι → X.Opens}

/-- Modules on the intersections of an affine cover, with transition maps that are base changes
along restriction, are the sections of a coherent module. -/
theorem exists_coherent_of_isBaseChangeMap [IsLocallyNoetherian X] [Finite ι]
    (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (P : ∀ s : {s : Finset ι // s.Nonempty}, ModuleCat.{u} Γ(X, s.1.inf U))
    (hfin : ∀ s, Module.Finite Γ(X, s.1.inf U) (P s))
    (p : ∀ s t : {s : Finset ι // s.Nonempty}, s.1 ⊆ t.1 → (P s →+ P t))
    (hp : ∀ s t h, (X.presheaf.map (homOfLE (Finset.inf_mono h :
      t.1.inf U ≤ s.1.inf U)).op).hom.IsBaseChangeMap (p s t h))
    (hcomp : ∀ s t r h h' x, p t r h' (p s t h x) = p s r (h.trans h') x) :
    ∃ (M : X.Modules)
      (v : ∀ s : {s : Finset ι // s.Nonempty}, Γ(M, s.1.inf U) ≃ₗ[Γ(X, s.1.inf U)] P s),
      coherent M ∧
        ∀ s t h x, v t (M.res (Finset.inf_mono h : t.1.inf U ≤ s.1.inf U) x) = p s t h (v s x) := by
  classical
  have hW (s : {s : Finset ι // s.Nonempty}) : IsAffineOpen (s.1.inf U) :=
    isAffineOpen_finsetInf haff s.2
  have (s : {s : Finset ι // s.Nonempty}) := (hW s).isQuasicoherent_moduleOn (P s)
  have hex (s t : {s : Finset ι // s.Nonempty}) (h : s.1 ⊆ t.1) :
      ∃ μ : (hW s).moduleOn.obj (P s) ⟶ (hW t).moduleOn.obj (P t),
        (∀ (V : X.Opens) (h' : s.1.inf U ≤ V) (Z : X.Modules)
          (f : Z ⟶ (hW s).moduleOn.obj (P s)) (x : Γ(Z, V)),
          (hW t).toModuleOnSection ((Finset.inf_mono h).trans h') (f ≫ μ) x =
            p s t h ((hW s).toModuleOnSection h' f x)) ∧
        ∀ (V : X.Opens) (h' : t.1.inf U ≤ V), s.1.inf U ⊓ V ≤ t.1.inf U →
          Function.Bijective ((hW t).toModuleOnSection h' μ) :=
    ⟨(hW s).moduleOnMap (hW t) (Finset.inf_mono h)
      { toFun := p s t h, map_add' := map_add _, map_smul' := (hp s t h).map_smul },
      fun V h' Z f x ↦ IsAffineOpen.toModuleOnSection_comp_moduleOnMap _ h' _ f x,
      fun V h' hV ↦ IsAffineOpen.bijective_toModuleOnSection_moduleOnMap _ h' hV _ (hp s t h)⟩
  choose μ hμ hbij using hex
  have hpid (s : {s : Finset ι // s.Nonempty}) (y : P s) : p s s subset_rfl y = y :=
    LinearMap.congr_fun ((hp s s subset_rfl).hom_ext
      (w₁ := { toFun := p s s subset_rfl
               map_add' := map_add _
               map_smul' := fun r x ↦ ((hp s s subset_rfl).map_smul r x).trans
                 (congrArg (· • _) (ConcreteCategory.congr_hom
                   (X.presheaf.map_id (op (s.1.inf U))) r)) })
      (w₂ := LinearMap.id) fun x ↦ hcomp s s s subset_rfl subset_rfl x) y
  have hμid (s : {s : Finset ι // s.Nonempty}) : μ s s subset_rfl = 𝟙 _ := by
    refine (hW s).toModuleOn_ext (hW s) le_rfl fun x ↦ ?_
    rw [← Category.id_comp (μ s s subset_rfl)]
    exact (hμ s s subset_rfl _ le_rfl _ (𝟙 _) x).trans (hpid s _)
  have hμcomp (s t r : {s : Finset ι // s.Nonempty}) (h : s.1 ⊆ t.1) (h' : t.1 ⊆ r.1) :
      μ s t h ≫ μ t r h' = μ s r (h.trans h') := by
    refine (hW r).toModuleOn_ext (hW s) (Finset.inf_mono (h.trans h')) fun x ↦ ?_
    rw [← Category.id_comp (μ s r _), hμ t r h' _ (Finset.inf_mono h) _ _ x,
      hμ s r _ _ le_rfl _ _ x, ← Category.id_comp (μ s t h), hμ s t h _ le_rfl _ _ x, hcomp]
  obtain ⟨M, ψ, hM, hψ, hinj, hsurj⟩ := exists_glued_modules (fun s ↦ (hW s).moduleOn.obj (P s)) μ
    hμid hμcomp
  have hnat (s t : {s : Finset ι // s.Nonempty}) (h : s.1 ⊆ t.1) (x : Γ(M, s.1.inf U)) :
      (hW t).toModuleOnSection (Finset.inf_mono h) (ψ t) x =
        p s t h ((hW s).toModuleOnSection le_rfl (ψ s) x) := by
    rw [← hψ s t h]
    exact hμ s t h _ le_rfl _ _ x
  have hval (s : {s : Finset ι // s.Nonempty}) :
      Function.Bijective ((hW s).toModuleOnSection le_rfl (ψ s)) := by
    have hφ (a : {s : Finset ι // s.Nonempty}) (j : {s : Finset ι // s.Nonempty})
        (hj : j.1 = a.1 ∪ s.1) (ha : a.1 ⊆ j.1) (hs : s.1 ⊆ j.1) :
        Function.Bijective ((hW j).toModuleOnSection (Finset.inf_mono hs : _ ≤ s.1.inf U)
          (μ a j ha)) :=
      hbij a j ha _ _ (by rw [hj, Finset.inf_union])
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ hinj _ x fun i ↦
      (hφ ⟨{i}, Finset.singleton_nonempty i⟩ ⟨{i} ∪ s.1, s.2.inr⟩ rfl
        Finset.subset_union_left Finset.subset_union_right).1 ?_, fun y ↦ ?_⟩
    · rw [map_zero, ← IsAffineOpen.toModuleOnSection_comp, hψ, hnat s _ Finset.subset_union_right,
        hx, map_zero]
    · choose x hx using fun i ↦ (hφ ⟨{i}, Finset.singleton_nonempty i⟩ ⟨{i} ∪ s.1, s.2.inr⟩ rfl
        Finset.subset_union_left Finset.subset_union_right).2
          (p s ⟨{i} ∪ s.1, s.2.inr⟩ Finset.subset_union_right y)
      obtain ⟨z, hz⟩ := hsurj _ x fun i l ↦ by
        refine (hφ ⟨{i} ∪ {l}, (Finset.singleton_nonempty i).inl⟩ ⟨{i} ∪ {l} ∪ s.1, s.2.inr⟩ rfl
          Finset.subset_union_left Finset.subset_union_right).1 ?_
        rw [← IsAffineOpen.toModuleOnSection_comp, ← IsAffineOpen.toModuleOnSection_comp,
          hμcomp, hμcomp,
          ← hμcomp ⟨{i}, Finset.singleton_nonempty i⟩ ⟨{i} ∪ s.1, s.2.inr⟩
            ⟨{i} ∪ {l} ∪ s.1, s.2.inr⟩
            Finset.subset_union_left (Finset.union_subset_union_left Finset.subset_union_left),
          ← hμcomp ⟨{l}, Finset.singleton_nonempty l⟩ ⟨{l} ∪ s.1, s.2.inr⟩
            ⟨{i} ∪ {l} ∪ s.1, s.2.inr⟩
            Finset.subset_union_left (Finset.union_subset_union_left Finset.subset_union_right),
          hμ _ _ _ _ (Finset.inf_mono Finset.subset_union_right) _ _ (x i),
          hμ _ _ _ _ (Finset.inf_mono Finset.subset_union_right) _ _ (x l), hx, hx, hcomp, hcomp]
      refine ⟨z, ?_⟩
      obtain ⟨i, hi⟩ := s.2
      have hj : ({i} ∪ s.1) ⊆ s.1 :=
        Finset.union_subset (Finset.singleton_subset_iff.2 hi) subset_rfl
      have key : p s ⟨{i} ∪ s.1, s.2.inr⟩ Finset.subset_union_right
            ((hW s).toModuleOnSection le_rfl (ψ s) z) =
          p s ⟨{i} ∪ s.1, s.2.inr⟩ Finset.subset_union_right y := by
        rw [← hnat, ← hψ ⟨{i}, Finset.singleton_nonempty i⟩ _ Finset.subset_union_left,
          IsAffineOpen.toModuleOnSection_comp, hz, hx]
      have key' := congrArg (p ⟨{i} ∪ s.1, s.2.inr⟩ s hj) key
      rwa [hcomp, hcomp, hpid, hpid] at key'
  let v (s : {s : Finset ι // s.Nonempty}) : Γ(M, s.1.inf U) →ₗ[Γ(X, s.1.inf U)] P s :=
    { toFun := (hW s).toModuleOnSection le_rfl (ψ s)
      map_add' := map_add _
      map_smul' := fun r x ↦ ((hW s).toModuleOnSection_smul le_rfl (ψ s) r x).trans
        (congrArg (· • _) (ConcreteCategory.congr_hom (X.presheaf.map_id (op (s.1.inf U))) r)) }
  refine ⟨M, fun s ↦ .ofBijective (v s) (hval s), ⟨hM, ?_⟩, fun s t h x ↦
    ((hW t).toModuleOnSection_res le_rfl (Finset.inf_mono h) (ψ t) x).trans (hnat s t h x)⟩
  refine hasFiniteSections_of_iSup_eq_top (fun i : ι ↦ ({i} : Finset ι).inf U)
    (fun i ↦ hW ⟨{i}, Finset.singleton_nonempty i⟩) (by simpa using hU) fun i ↦ ?_
  have := hfin ⟨{i}, Finset.singleton_nonempty i⟩
  exact Module.Finite.equiv
    (LinearEquiv.ofBijective (v ⟨{i}, Finset.singleton_nonempty i⟩) (hval _)).symm

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (f : X ⟶ Spec A) [IsProper f]
  [LinearOrder ι] [Fintype ι]

omit [X.IsSeparated] in
/-- **Finiteness for systems on the intersections of an affine cover.** -/
theorem finite_homology_complex_of_isBaseChangeMap (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (G : Finset ι ⥤ ModuleCat.{u} A)
    (P : ∀ s : {s : Finset ι // s.Nonempty}, ModuleCat.{u} Γ(X, s.1.inf U))
    (hfin : ∀ s, Module.Finite Γ(X, s.1.inf U) (P s))
    (e : ∀ s : {s : Finset ι // s.Nonempty}, G.obj s.1 ≃+ P s)
    (he : ∀ s a x, e s (a • x) = baseToSections f (s.1.inf U) a • e s x)
    (hp : ∀ (s t : {s : Finset ι // s.Nonempty}) (h : s.1 ⊆ t.1),
      ∃ p : P s →+ P t,
        (X.presheaf.map (homOfLE (Finset.inf_mono h :
          t.1.inf U ≤ s.1.inf U)).op).hom.IsBaseChangeMap p ∧
          ∀ x, e t (FinsetComplex.trans G h x) = p (e s x)) (q : ℕ) :
    Module.Finite A ((FinsetComplex.complex G).homology q) := by
  classical
  have : X.IsSeparated := isSeparated_of_spec f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  choose p hbc hpe using hp
  have hcomp (s t r : {s : Finset ι // s.Nonempty}) (h : s.1 ⊆ t.1) (h' : t.1 ⊆ r.1) (x : P s) :
      p t r h' (p s t h x) = p s r (h.trans h') x := by
    obtain ⟨z, rfl⟩ := (e s).surjective x
    rw [← hpe, ← hpe, ← hpe, ← ConcreteCategory.comp_apply, FinsetComplex.trans_comp]
  obtain ⟨M, v, hM, hv⟩ := exists_coherent_of_isBaseChangeMap hU haff P hfin p hbc hcomp
  let α (s : Finset ι) (hs : s.Nonempty) : G.obj s ≅ (cechModuleSystem f U M).obj s :=
    let E := (e ⟨s, hs⟩).trans
      ((v ⟨s, hs⟩).symm.toAddEquiv.trans (cechTermEquiv f U M s).symm)
    (E.toLinearEquiv fun a x ↦ (cechTermEquiv f U M s).injective (by
      rw [cechTermEquiv_smul]
      simp [E, he])).toModuleIso
  have hfinM : Module.Finite A ((FinsetComplex.complex (cechModuleSystem f U M)).homology q) :=
    (isExactClass_hasFiniteCech f haff).of_coherent
      (fun η ↦ exists_isTestModule_hasFiniteCech f hU haff η) hM q
  refine Module.Finite.equiv ((HomologicalComplex.homologyMapIso
    (FinsetComplex.isoOfNonempty α fun s t hs ht h ↦ ?_) q).symm.toLinearEquiv)
  ext x
  apply (cechTermEquiv f U M t).injective
  apply (v ⟨t, ht⟩).injective
  simp only [ConcreteCategory.comp_apply, cechTermEquiv_trans]
  rw [hv ⟨s, hs⟩ ⟨t, ht⟩ h]
  simpa [α] using hpe ⟨s, hs⟩ ⟨t, ht⟩ h x

end Scheme.Modules

end AlgebraicGeometry
