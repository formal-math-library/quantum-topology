import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CechFinite

/-!
# Cocycles of degree zero of the Čech complex

A cochain of degree zero of the Čech complex of modules is a cocycle exactly when its sections
over the opens of the cover agree on the pairwise intersections, so the cocycles are the global
sections, linearly over the base and compatibly with pullback.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_cechComponent_eq_res`.
* `AlgebraicGeometry.Scheme.Modules.exists_cechComponent_eq_res`.
* `AlgebraicGeometry.Scheme.Modules.cechComponent_cechModulePullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) {ι : Type} [LinearOrder ι]
  [Fintype ι] (U : ι → X.Opens) (M : X.Modules)

/-- The sections of the differential of a cochain. -/
theorem cechComponent_d (n : ℕ) (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n))
    (t : FinsetComplex.Simplex ι (n + 1)) :
    cechComponent f U M (FinsetComplex.d (cechModuleSystem f U M) n x) t =
      ∑ i ∈ t.1.attach, FinsetComplex.sign i.1 t.1 •
        M.res (Finset.inf_mono (Finset.erase_subset i.1 t.1))
          (cechComponent f U M x ⟨t.1.erase i.1, by rw [Finset.card_erase_of_mem i.2, t.2]; rfl⟩) := by
  have h := congr($(FinsetComplex.d_proj (cechModuleSystem f U M) n t.2).hom x)
  rw [FinsetComplex.proj, dif_pos t.2, ← Finset.sum_attach] at h
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply] at h
  rw [cechComponent]
  refine (congrArg (cechTermEquiv f U M t.1) h).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul]
  congr 1
  refine (cechTermEquiv_trans f U M _ _).trans ?_
  rw [FinsetComplex.proj, dif_pos]

/-- The global sections are the cocycles of degree zero: existence. -/
theorem exists_cechComponent_eq_res (hU : ⨆ i, U i = ⊤)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0))
    (hx : FinsetComplex.d (cechModuleSystem f U M) 0 x = 0) :
    ∃ m : Γ(M, ⊤), ∀ s, cechComponent f U M x s = M.res le_top m := by
  classical
  -- the sections agree on overlaps
  have compat : ∀ (s t : FinsetComplex.Simplex ι 0) {W : X.Opens} (hs : W ≤ s.1.inf U)
      (ht : W ≤ t.1.inf U), M.res hs (cechComponent f U M x s) = M.res ht (cechComponent f U M x t) := by
    intro s t W hs ht
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 s.2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 t.2
    let F : Finset ι → Γ(M, W) := fun u ↦ if h : u.card = 0 + 1 ∧ W ≤ u.inf U then
      M.res h.2 (cechComponent f U M x ⟨u, h.1⟩) else 0
    have hF : ∀ (u : FinsetComplex.Simplex ι 0) (hu : W ≤ u.1.inf U),
        M.res hu (cechComponent f U M x u) = F u.1 := fun u hu ↦ by
      simp only [F]
      rw [dif_pos ⟨u.2, hu⟩]
    rw [hF, hF, ha, hb]
    suffices key : ∀ a b, a < b → W ≤ U a → W ≤ U b → F {a} = F {b} by
      have hWa : W ≤ U a := by rw [ha, Finset.inf_singleton] at hs; exact hs
      have hWb : W ≤ U b := by rw [hb, Finset.inf_singleton] at ht; exact ht
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact key a b hab hWa hWb
      · rfl
      · exact (key b a hab hWb hWa).symm
    intro a b hab hWa hWb
    let u : FinsetComplex.Simplex ι 1 := ⟨{a, b}, by rw [Finset.card_pair hab.ne]⟩
    have hWu : W ≤ u.1.inf U := by simp [u, hWa, hWb]
    have h0 : cechComponent f U M (FinsetComplex.d (cechModuleSystem f U M) 0 x) u = 0 := by
      rw [cechComponent, hx, map_zero, map_zero]
    rw [cechComponent_d] at h0
    have h1 := congrArg (M.presheaf.map (homOfLE hWu).op) h0
    simp only [map_sum, map_zsmul, map_zero] at h1
    have h2 : ∑ i ∈ u.1, FinsetComplex.sign i u.1 • F (u.1.erase i) = 0 := by
      rw [← Finset.sum_attach]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1
      congr 1
      refine Eq.trans ?_ (res_res _ _ _).symm
      exact (hF ⟨_, _⟩ _).symm
    rw [Finset.sum_pair hab.ne] at h2
    have e1 : ({a, b} : Finset ι).erase a = {b} := by
      rw [Finset.erase_insert (by simp [hab.ne])]
    have e2 : ({a, b} : Finset ι).erase b = {a} := by
      rw [Finset.pair_comm, Finset.erase_insert (by simp [hab.ne'])]
    simp only [u, e1, e2, FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hab,
      lt_irrefl, lt_asymm hab, ↓reduceIte, Finset.card_empty, Finset.card_singleton, pow_zero,
      one_smul, pow_one, insert_empty_eq, neg_smul] at h2
    exact (eq_of_sub_eq_zero (sub_eq_add_neg (F {b}) (F {a}) ▸ h2)).symm
  let S : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  obtain ⟨m, hm, -⟩ := S.existsUnique_gluing' (fun s : FinsetComplex.Simplex ι 0 ↦ s.1.inf U) ⊤
    (fun _ ↦ homOfLE le_top) (fun z _ ↦ by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (show z ∈ (⊤ : X.Opens) from trivial))
      exact Opens.mem_iSup.2 ⟨⟨{j}, Finset.card_singleton j⟩, by rwa [Finset.inf_singleton]⟩)
    (fun s ↦ cechComponent f U M x s) (fun s t ↦ compat s t inf_le_left inf_le_right)
  exact ⟨m, fun s ↦ (hm s).symm⟩

omit [LinearOrder ι] [Fintype ι] in
/-- A global section is determined by its restrictions to the cover. -/
theorem eq_of_res_eq (hU : ⨆ i, U i = ⊤) {m m' : Γ(M, ⊤)}
    (h : ∀ s : FinsetComplex.Simplex ι 0, M.res (le_top (a := s.1.inf U)) m = M.res le_top m') :
    m = m' := by
  let S : TopCat.Sheaf Ab X := ⟨_, M.isSheaf⟩
  exact S.eq_of_locally_eq' (fun s : FinsetComplex.Simplex ι 0 ↦ s.1.inf U) ⊤
    (fun _ ↦ homOfLE le_top) (fun z _ ↦ by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (show z ∈ (⊤ : X.Opens) from trivial))
      exact Opens.mem_iSup.2 ⟨⟨{j}, Finset.card_singleton j⟩, by rwa [Finset.inf_singleton]⟩)
    m m' h

/-- The restrictions of a global section form a cocycle. -/
theorem existsUnique_cechComponent_eq_res (m : Γ(M, ⊤)) :
    ∃! x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0),
      FinsetComplex.d (cechModuleSystem f U M) 0 x = 0 ∧
        ∀ s, cechComponent f U M x s = M.res le_top m := by
  let z := (cechTermEquiv f U M ∅).symm (M.res le_top m)
  let x := FinsetComplex.augmentation (cechModuleSystem f U M) z
  have hx : ∀ s : FinsetComplex.Simplex ι 0, cechComponent f U M x s = M.res le_top m := fun s ↦ by
    have h : Pi.π (fun s : FinsetComplex.Simplex ι 0 ↦ (cechModuleSystem f U M).obj s.1) s x =
        FinsetComplex.trans (cechModuleSystem f U M) (Finset.empty_subset s.1) z := by
      rw [← ConcreteCategory.comp_apply, FinsetComplex.augmentation, Pi.lift_π]
    rw [cechComponent, h, cechTermEquiv_trans, AddEquiv.apply_symm_apply, res_res]
  exact ⟨x, ⟨congr($(FinsetComplex.augmentation_comp_d (cechModuleSystem f U M)).hom z), hx⟩,
    fun y hy ↦ cechObj_ext f U fun s ↦ (hy.2 s).trans (hx s).symm⟩

omit [LinearOrder ι] in
/-- The sections of a scalar multiple of a cochain. -/
theorem cechComponent_smul {n : ℕ} (a : A) (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n))
    (s : FinsetComplex.Simplex ι n) :
    cechComponent f U M (a • x) s = baseToSections f (s.1.inf U) a • cechComponent f U M x s := by
  rw [cechComponent, _root_.map_smul, cechTermEquiv_smul]

/-- The cocycles of degree zero are the global sections, linearly over the base. -/
theorem exists_equiv_cocycles (hU : ⨆ i, U i = ⊤) :
    ∃ e : LinearMap.ker (FinsetComplex.d (cechModuleSystem f U M) 0).hom ≃+ Γ(M, ⊤),
      (∀ (a : A) x, e (a • x) = baseToSections f ⊤ a • e x) ∧
        ∀ x s, cechComponent f U M x.1 s = M.res le_top (e x) := by
  choose e he using fun x : LinearMap.ker (FinsetComplex.d (cechModuleSystem f U M) 0).hom ↦
    exists_cechComponent_eq_res f U M hU x.1 (LinearMap.mem_ker.1 x.2)
  have hext : ∀ x m, (∀ s, cechComponent f U M x.1 s = M.res le_top m) → e x = m := fun x m h ↦
    eq_of_res_eq U M hU fun s ↦ (he x s).symm.trans (h s)
  let eh : LinearMap.ker (FinsetComplex.d (cechModuleSystem f U M) 0).hom →+ Γ(M, ⊤) :=
    AddMonoidHom.mk' e fun x y ↦ hext _ _ fun s ↦ by
      refine Eq.trans ?_ (map_add (M.presheaf.map (homOfLE le_top).op).hom (e x) (e y)).symm
      refine Eq.trans ?_ (congr_arg₂ (· + ·) (he x s) (he y s))
      rw [cechComponent, cechComponent, cechComponent, ← map_add, ← map_add]
      rfl
  have hbij : Function.Bijective eh := by
    refine ⟨fun x y h ↦ Subtype.ext (cechObj_ext f U fun s ↦ ?_), fun m ↦ ?_⟩
    · exact (he x s).trans ((congrArg (M.res le_top) h).trans (he y s).symm)
    · obtain ⟨x, ⟨hx, hxs⟩, -⟩ := existsUnique_cechComponent_eq_res f U M m
      exact ⟨⟨x, LinearMap.mem_ker.2 hx⟩, hext _ _ hxs⟩
  refine ⟨AddEquiv.ofBijective eh hbij, fun a x ↦ hext _ _ fun s ↦ ?_, fun x s ↦ he x s⟩
  rw [res_smul]
  refine (cechComponent_smul f U M a x.1 s).trans ?_
  rw [he x s, ← baseToSections_res f (le_top (a := s.1.inf U))]
  rfl

variable {A' : CommRingCat.{u}} {φ : A ⟶ A'} {X' : Scheme.{u}} (f' : X' ⟶ Spec A') (g : X' ⟶ X)
  (h : g ≫ f = f' ≫ Spec.map φ)

/-- The sections of the pullback of a cochain are the pullbacks of its sections. -/
theorem cechComponent_cechModulePullback (n : ℕ)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) n)) (s : FinsetComplex.Simplex ι n) :
    cechComponent f' (preimageCover g U) ((pullback g).obj M)
        ((cechModulePullback g M U f f' h).f n x) s =
      pullbackSectionHom g M (inf_preimageCover g U s.1).le (cechComponent f U M x s) := by
  have hp := congr($(cechModulePullback_f_proj g M U f f' h n s.1).hom x)
  rw [FinsetComplex.proj, dif_pos s.2, FinsetComplex.proj, dif_pos s.2] at hp
  exact (congrArg (cechTermEquiv f' (preimageCover g U) ((pullback g).obj M) s.1) hp).trans
    (cechTermEquiv_pullback g M U f f' h s.1 _)

end AlgebraicGeometry.Scheme.Modules
