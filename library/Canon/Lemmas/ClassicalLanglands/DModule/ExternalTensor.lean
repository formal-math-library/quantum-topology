import Canon.ClassicalLanglands.DModule.ExternalTensor
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.LocalHomology
import Canon.Lemmas.Homology.KunnethField

/-!
# The tensor product over a field respects quasi-isomorphisms

Over a field the cohomology of the tensor product of two complexes of sections is the tensor
product of their cohomologies, so the tensor product of maps which are locally bijective on
cohomology is again one.

## Main results

* `ClassicalLanglands.quasiIso_externalTensor_map`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

universe u

namespace ClassicalLanglands

section Cycles

variable {k : Type u} [Ring k] (C : CochainComplex (ModuleCat.{u} k) ℤ)

theorem exists_cycle {n m : ℤ} (h : n + 1 = m) (z : C.X n) (hz : C.d n m z = 0) :
    ∃ c, C.iCycles n c = z :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk (C.iCycles n) (C.d n m) (C.iCycles_d n m)).exact_of_f_is_kernel
      (C.cyclesIsKernel n m ((ComplexShape.up ℤ).next_eq' h))) z hz

theorem homologyπ_eq_zero_iff {l n : ℤ} (h : l + 1 = n) (c : C.cycles n) :
    C.homologyπ n c = 0 ↔ ∃ w, C.d l n w = C.iCycles n c := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    ((ShortComplex.mk (C.toCycles l n) (C.homologyπ n)
      (C.toCycles_comp_homologyπ l n)).exact_of_g_is_cokernel
        (C.homologyIsCokernel l n ((ComplexShape.up ℤ).prev_eq' h)))
  refine ⟨fun hc => ?_, fun ⟨w, hw⟩ => ?_⟩
  · obtain ⟨w, hw⟩ := hex c hc
    exact ⟨w, (congrArg (fun g : C.X l ⟶ C.X n => g w) (C.toCycles_i l n)).symm.trans
      (congrArg (C.iCycles n) hw)⟩
  · obtain rfl : C.toCycles l n w = c :=
      (ModuleCat.mono_iff_injective (C.iCycles n)).1 inferInstance
        ((congrArg (fun g : C.X l ⟶ C.X n => g w) (C.toCycles_i l n)).trans hw)
    exact congrArg (fun g : C.X l ⟶ C.homology n => g w) (C.toCycles_comp_homologyπ l n)

theorem exists_homologyπ_eq (n : ℤ) (t : C.homology n) : ∃ c, C.homologyπ n c = t :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance t

variable {C} {D : CochainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D)

theorem homologyMap_homologyπ (n : ℤ) (c : C.cycles n) :
    homologyMap f n (C.homologyπ n c) = D.homologyπ n (cyclesMap f n c) :=
  congrArg (fun g : C.cycles n ⟶ D.homology n => g c) (homologyπ_naturality f n)

theorem iCycles_cyclesMap (n : ℤ) (c : C.cycles n) :
    D.iCycles n (cyclesMap f n c) = f.f n (C.iCycles n c) :=
  congrArg (fun g : C.cycles n ⟶ D.X n => g c) (cyclesMap_i f n)

variable {T : Type u} [TopologicalSpace T] {C D : Opens T → CochainComplex (ModuleCat.{u} k) ℤ}

/-- Maps of complexes over the opens which are locally injective on cohomology are so on cycles.
The opens are written as those of a presheaf, so that nothing is unfolded when this is used. -/
private theorem exists_boundary (f : ∀ U, C U ⟶ D U) (r : ∀ {U V}, V ≤ U → (C U ⟶ C V))
    (H : ∀ {U n} (z : (C U).homology n), homologyMap (f U) n z = 0 → ∀ x ∈ U,
      ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧ homologyMap (r h) n z = 0)
    (l n m : ℤ) (hl : l + 1 = n) (hm : n + 1 = m) (U : Opens T) (z : (C (op U).unop).X n)
    (w : (D (op U).unop).X l) (hz : (C (op U).unop).d n m z = 0)
    (hzw : (f (op U).unop).f n z = (D (op U).unop).d l n w) (x : T) (hx : x ∈ U) :
    ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧ ∃ a : (C (op V).unop).X l,
      (C (op V).unop).d l n a = (r (homOfLE h).op.unop.le).f n z := by
  obtain ⟨c, rfl⟩ := exists_cycle (C U) hm z hz
  obtain ⟨V, h, hxV, e⟩ := H ((C U).homologyπ n c) (by
    rw [homologyMap_homologyπ, homologyπ_eq_zero_iff _ hl]
    exact ⟨w, hzw.symm.trans (iCycles_cyclesMap (f U) n c).symm⟩) x hx
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff _ hl] at e
  obtain ⟨a, ha⟩ := e
  exact ⟨V, h, hxV, a, ha.trans (iCycles_cyclesMap (r h) n c)⟩

/-- Maps of complexes over the opens which are locally surjective on cohomology are so on cycles.
The opens are written as those of a presheaf, so that nothing is unfolded when this is used. -/
private theorem exists_cycle_add_boundary (f : ∀ U, C U ⟶ D U) (r : ∀ {U V}, V ≤ U → (D U ⟶ D V))
    (H : ∀ {U n} (z : (D U).homology n), ∀ x ∈ U, ∃ (V : Opens T) (h : V ≤ U)
      (y : (C V).homology n), x ∈ V ∧ homologyMap (f V) n y = homologyMap (r h) n z)
    (l n m : ℤ) (hl : l + 1 = n) (hm : n + 1 = m) (U : Opens T) (z : (D (op U).unop).X n)
    (hz : (D (op U).unop).d n m z = 0) (x : T) (hx : x ∈ U) :
    ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧ ∃ (a : (C (op V).unop).X n) (b : (D (op V).unop).X l),
      (C (op V).unop).d n m a = 0 ∧ (f (op V).unop).f n a + (D (op V).unop).d l n b =
        (r (homOfLE h).op.unop.le).f n z := by
  obtain ⟨c, rfl⟩ := exists_cycle (D U) hm z hz
  obtain ⟨V, h, y, hxV, e⟩ := H ((D U).homologyπ n c) x hx
  obtain ⟨c', rfl⟩ := exists_homologyπ_eq _ n y
  rw [homologyMap_homologyπ, homologyMap_homologyπ, eq_comm, ← sub_eq_zero, ← map_sub,
    homologyπ_eq_zero_iff _ hl] at e
  obtain ⟨b, hb⟩ := e
  rw [map_sub, iCycles_cyclesMap, iCycles_cyclesMap] at hb
  refine ⟨V, h, hxV, (C V).iCycles n c', b, ?_, ?_⟩
  · exact congrArg (fun g : (C V).cycles n ⟶ (C V).X m => g c') ((C V).iCycles_d n m)
  · exact (congrArg _ hb).trans (add_sub_cancel _ _)

end Cycles

/-- `DerivedTensor.quasiIso_sheafification_iff_localCycles` on a type with a topology, so that the
opens are not compared again when it is used. -/
private theorem quasiIso_sheafification_of_localCycles {T : Type u} [TopologicalSpace T]
    {R₀ : (Opens T)ᵒᵖ ⥤ RingCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
    (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) α]
    {K L : CochainComplex (PresheafOfModules.{u} R₀) ℤ} (φ : K ⟶ L)
    (h₁ : ∀ (l n m : ℤ), l + 1 = n → n + 1 = m → ∀ (U : Opens T) (z : (K.X n).obj (op U))
      (w : (L.X l).obj (op U)), (K.d n m).app (op U) z = 0 →
        (φ.f n).app (op U) z = (L.d l n).app (op U) w → ∀ x ∈ U, ∃ (V : Opens T) (h : V ≤ U),
          x ∈ V ∧ ∃ a : (K.X l).obj (op V), (K.d l n).app (op V) a = (K.X n).map (homOfLE h).op z)
    (h₂ : ∀ (l n m : ℤ), l + 1 = n → n + 1 = m → ∀ (U : Opens T) (z : (L.X n).obj (op U)),
      (L.d n m).app (op U) z = 0 → ∀ x ∈ U, ∃ (V : Opens T) (h : V ≤ U), x ∈ V ∧
        ∃ (a : (K.X n).obj (op V)) (b : (L.X l).obj (op V)), (K.d n m).app (op V) a = 0 ∧
          (φ.f n).app (op V) a + (L.d l n).app (op V) b = (L.X n).map (homOfLE h).op z) :
    QuasiIso (((PresheafOfModules.sheafification α).mapHomologicalComplex (ComplexShape.up ℤ)).map
      φ) :=
  (DerivedTensor.quasiIso_sheafification_iff_localCycles (T := .of T) α φ).2 ⟨h₁, h₂⟩

section LinearAlgebra

variable {k : Type u} [Field k] {M N M' N' : Type u} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- Over a field the kernel of a tensor product of maps is spanned by tensors with a factor in a
kernel. -/
theorem map_eq_zero_induction (f : M →ₗ[k] M') (g : N →ₗ[k] N') {P : M ⊗[k] N → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hl : ∀ a b, f a = 0 → P (a ⊗ₜ b)) (hr : ∀ a b, g b = 0 → P (a ⊗ₜ b))
    {z : M ⊗[k] N} (hz : TensorProduct.map f g z = 0) : P z := by
  have hinj : Function.Injective (TensorProduct.map f.range.subtype g.range.subtype) :=
    Module.Flat.tensorProduct_mapIncl_injective_of_left _ _
  have hz' : TensorProduct.map f.rangeRestrict g.rangeRestrict z = 0 := by
    refine hinj ?_
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.subtype_comp_codRestrict,
      LinearMap.subtype_comp_codRestrict, hz, map_zero]
  have hk := TensorProduct.map_ker (f := (LinearMap.ker f).subtype) (g := f.rangeRestrict)
    (f' := (LinearMap.ker g).subtype) (g' := g.rangeRestrict)
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
    f.surjective_rangeRestrict
    (LinearMap.exact_iff.2 (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]))
    g.surjective_rangeRestrict
  have hz'' : z ∈ LinearMap.ker (TensorProduct.map f.rangeRestrict g.rangeRestrict) := hz'
  rw [hk, Submodule.mem_sup] at hz''
  obtain ⟨y, ⟨y, rfl⟩, w, ⟨w, rfl⟩, rfl⟩ := hz''
  clear hz hz'
  refine hadd _ _ ?_ ?_
  · induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact h0
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
    | tmul a b => exact hr _ _ b.2
  · induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact h0
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact hadd _ _ h₁ h₂
    | tmul a b => exact hl _ _ a.2

end LinearAlgebra

section Kunneth

attribute [local instance 50] DivisionRing.toRing

variable {k : Type u} [Field k] {C C' D D' : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
  {P : (tensorObj C D).homology n → Prop}

/-- A property of classes of a tensor product of complexes over a field may be checked on cross
products. -/
theorem kunneth_induction (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hP : ∀ (p q : ℤ) (h : p + q = n) (a : C.homology p) (b : D.homology q),
      P (HomologicalComplex.kunnethPair C D p q n h (a ⊗ₜ[k] b)))
    (z : (tensorObj C D).homology n) : P z := by
  classical
  obtain ⟨s, rfl⟩ := (CochainComplex.bijective_kunnethMap C D n).2 z
  rw [← DirectSum.sum_support_of s, map_sum]
  refine Finset.sum_induction _ P hadd h0 fun pq _ => ?_
  rw [← DirectSum.lof_eq_of k, CochainComplex.kunnethMap_lof]
  generalize s pq = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h0
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | tmul a b => exact hP _ _ pq.2 a b

/-- A property of the classes killed by a tensor product of maps of complexes over a field may be
checked on cross products with a factor that is killed. -/
theorem kunneth_induction_of_eq_zero (f : C ⟶ C') (g : D ⟶ D') (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hl : ∀ (p q : ℤ) (h : p + q = n) (a : C.homology p) (b : D.homology q),
      homologyMap f p a = 0 → P (HomologicalComplex.kunnethPair C D p q n h (a ⊗ₜ[k] b)))
    (hr : ∀ (p q : ℤ) (h : p + q = n) (a : C.homology p) (b : D.homology q),
      homologyMap g q b = 0 → P (HomologicalComplex.kunnethPair C D p q n h (a ⊗ₜ[k] b)))
    {z : (tensorObj C D).homology n} (hz : homologyMap (tensorHom f g) n z = 0) : P z := by
  classical
  obtain ⟨s, rfl⟩ := (CochainComplex.bijective_kunnethMap C D n).2 z
  have hs := (CochainComplex.bijective_kunnethMap C' D' n).1
    (((LinearMap.congr_fun (CochainComplex.kunnethMap_naturality f g n) s).trans hz).trans
      (map_zero _).symm)
  rw [← DirectSum.sum_support_of s, map_sum]
  refine Finset.sum_induction _ P hadd h0 fun pq _ => ?_
  rw [← DirectSum.lof_eq_of k, CochainComplex.kunnethMap_lof]
  have hcomp := DFunLike.congr_fun hs pq
  rw [DirectSum.lmap_apply, DirectSum.zero_apply] at hcomp
  generalize s pq = t at hcomp
  exact map_eq_zero_induction _ _
    (P := fun t => P (HomologicalComplex.kunnethPair C D pq.1.1 pq.1.2 n pq.2 t))
    (by rw [map_zero]; exact h0) (fun a b ha hb => by rw [map_add]; exact hadd _ _ ha hb)
    (hl _ _ pq.2) (hr _ _ pq.2) hcomp

end Kunneth

section Zero

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

theorem subsingleton_sections_of_isZero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsZero M) (U : Opens X.left) : Subsingleton (M.val.obj (op U)) :=
  ⟨fun a b => (congrArg (fun g : M ⟶ M => g.val.app (op U) a) (hM.eq_of_src (𝟙 M) 0)).trans
    (congrArg (fun g : M ⟶ M => g.val.app (op U) b) (hM.eq_of_src 0 (𝟙 M)))⟩

/-- An elementary tensor with a zero factor is zero. -/
theorem externalTmul_eq_zero {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U))
    (hz : IsZero (K.X p) ∨ IsZero (L.X q)) : externalTmul K L h a b = 0 := by
  rcases hz with hz | hz
  · have := subsingleton_sections_of_isZero hz U
    refine (congrArg (externalTmul K L h · b) (Subsingleton.elim a 0)).trans ?_
    exact (congrArg _ (zero_tmul _ _)).trans (map_zero _)
  · have := subsingleton_sections_of_isZero hz U
    refine (congrArg (externalTmul K L h a) (Subsingleton.elim b 0)).trans ?_
    exact (congrArg _ (tmul_zero _ _)).trans (map_zero _)

end Zero

attribute [local instance] sectionsAlgebra
attribute [local instance 50] DivisionRing.toRing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A complex of left `D_X`-modules. -/
abbrev OperatorComplex (X : Over (Spec (CommRingCat.of k))) : Type (u + 1) :=
  CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ

variable {K K' L L' : OperatorComplex X}

/-- The map of complexes of sections. -/
abbrev sectionsMap (φ : K ⟶ K') (U : Opens X.left) : linearComplex K U ⟶ linearComplex K' U :=
  ((linearSections X U).mapHomologicalComplex (ComplexShape.up ℤ)).map φ

/-- Restriction of complexes of sections. -/
abbrev sectionsRes (K : OperatorComplex X) {U U' : Opens X.left} (h : U' ≤ U) :
    linearComplex K U ⟶ linearComplex K U' :=
  (NatTrans.mapHomologicalComplex (linearRestrict h) (ComplexShape.up ℤ)).app K

/-- A quasi-isomorphism of complexes of sheaves of D-modules is one on local cycles. -/
theorem isLocalQuasiIso_forget (φ : K ⟶ K') [QuasiIso φ] :
    DerivedTensor.IsLocalQuasiIso
      (((SheafOfModules.forget (differentialOperatorSheaf X)).mapHomologicalComplex _).map φ) :=
  (DerivedTensor.quasiIso_sheafification_iff_localCycles
    (𝟙 (differentialOperatorSheaf X).obj) _).1 (DerivedTensor.quasiIso_sheafification_forget_map φ)

/-- A quasi-isomorphism of complexes of sheaves is locally injective on cohomology of sections. -/
theorem locally_zero_of_homologyMap_eq_zero (φ : K ⟶ K') [QuasiIso φ] {U : Opens X.left} (p : ℤ)
    (a : (linearComplex K U).homology p) (ha : homologyMap (sectionsMap φ U) p a = 0) {x : X.left}
    (hx : x ∈ U) :
    ∃ (V : Opens X.left) (h : V ≤ U), x ∈ V ∧ homologyMap (sectionsRes K h) p a = 0 := by
  have H := isLocalQuasiIso_forget φ
  obtain ⟨c, rfl⟩ := exists_homologyπ_eq _ p a
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff _ (sub_add_cancel p 1)] at ha
  obtain ⟨w, hw⟩ := ha
  rw [iCycles_cyclesMap] at hw
  obtain ⟨V, h, hxV, b, hb⟩ := H.injective (p - 1) p (p + 1) (sub_add_cancel p 1) rfl U
    ((linearComplex K U).iCycles p c) w
    (congrArg (fun g : (linearComplex K U).cycles p ⟶ (linearComplex K U).X (p + 1) => g c)
      ((linearComplex K U).iCycles_d p (p + 1))) hw.symm x hx
  refine ⟨V, h, hxV, ?_⟩
  rw [homologyMap_homologyπ, homologyπ_eq_zero_iff _ (sub_add_cancel p 1)]
  exact ⟨b, hb.trans (iCycles_cyclesMap (sectionsRes K h) p c).symm⟩

/-- A quasi-isomorphism of complexes of sheaves is locally surjective on cohomology of
sections. -/
theorem locally_eq_homologyMap (φ : K ⟶ K') [QuasiIso φ] {U : Opens X.left} (p : ℤ)
    (a : (linearComplex K' U).homology p) {x : X.left} (hx : x ∈ U) :
    ∃ (V : Opens X.left) (h : V ≤ U) (b : (linearComplex K V).homology p), x ∈ V ∧
      homologyMap (sectionsMap φ V) p b = homologyMap (sectionsRes K' h) p a := by
  have H := isLocalQuasiIso_forget φ
  obtain ⟨c, rfl⟩ := exists_homologyπ_eq _ p a
  obtain ⟨V, h, hxV, b, w, hb, hbw⟩ := H.surjective (p - 1) p (p + 1) (sub_add_cancel p 1) rfl U
    ((linearComplex K' U).iCycles p c)
    (congrArg (fun g : (linearComplex K' U).cycles p ⟶ (linearComplex K' U).X (p + 1) => g c)
      ((linearComplex K' U).iCycles_d p (p + 1))) x hx
  obtain ⟨e, rfl⟩ := exists_cycle (linearComplex K V) rfl b hb
  refine ⟨V, h, (linearComplex K V).homologyπ p e, hxV, ?_⟩
  rw [homologyMap_homologyπ, homologyMap_homologyπ, ← sub_eq_zero, ← map_sub,
    homologyπ_eq_zero_iff _ (sub_add_cancel p 1)]
  refine ⟨-(show (linearComplex K' V).X (p - 1) from w), ?_⟩
  rw [map_neg, map_sub, iCycles_cyclesMap, iCycles_cyclesMap]
  exact (sub_add_cancel_left _ _).symm.trans (congrArg (HSub.hSub _) hbw)

theorem sectionsRes_trans {U V W : Opens X.left} (h : V ≤ U) (h' : W ≤ V) :
    sectionsRes K h ≫ sectionsRes K h' = sectionsRes K (h'.trans h) := by
  ext n z
  exact ((K.X n).val.map_comp_apply (homOfLE h).op (homOfLE h').op z).symm

theorem sectionsRes_sectionsMap (φ : K ⟶ K') {U V : Opens X.left} (h : V ≤ U) :
    sectionsRes K h ≫ sectionsMap φ V = sectionsMap φ U ≫ sectionsRes K' h := by
  ext n z
  exact PresheafOfModules.naturality_apply (φ.f n).val (homOfLE h).op z

theorem externalRestrict_comp {U V W : Opens X.left} (h : V ≤ U) (h' : W ≤ V) :
    externalRestrict K L h ≫ externalRestrict K L h' = externalRestrict K L (h'.trans h) :=
  HomologicalComplex.hom_ext _ _ (externalRestrict_trans h h')

theorem externalMapSections_restrict (φ : K ⟶ K') (ψ : L ⟶ L') {U V : Opens X.left} (h : V ≤ U) :
    externalRestrict K L h ≫ externalMapSections φ ψ V =
      externalMapSections φ ψ U ≫ externalRestrict K' L' h :=
  HomologicalComplex.hom_ext _ _ fun n => externalSections_ext
    (f := (externalRestrict K L h).f n ≫ (externalMapSections φ ψ V).f n)
    (g := (externalMapSections φ ψ U).f n ≫ (externalRestrict K' L' h).f n) fun p q hpq a b =>
      ((congrArg ((externalMapSections φ ψ V).f n) (externalRestrict_tmul h hpq a b)).trans
        (externalMapSections_tmul φ ψ hpq _ _)).trans ((congrArg₂ (externalTmul K' L' hpq)
          (PresheafOfModules.naturality_apply (φ.f p).val (homOfLE h).op a)
          (PresheafOfModules.naturality_apply (ψ.f q).val (homOfLE h).op b)).trans
        ((congrArg ((externalRestrict K' L' h).f n) (externalMapSections_tmul φ ψ hpq a b)).trans
          (externalRestrict_tmul h hpq _ _)).symm)

theorem homologyMap_comp_apply {C D E : CochainComplex (ModuleCat.{u} k) ℤ} (f : C ⟶ D)
    (g : D ⟶ E) (n : ℤ) (z : C.homology n) :
    homologyMap g n (homologyMap f n z) = homologyMap (f ≫ g) n z :=
  (congrArg (fun a : C.homology n ⟶ E.homology n => a z) (homologyMap_comp f g n)).symm

theorem homologyMap_crossProduct {C C' D D' : CochainComplex (ModuleCat.{u} k) ℤ} {f : C ⟶ C'}
    {g : D ⟶ D'} {t : tensorObj C D ⟶ tensorObj C' D'} (ht : tensorHom f g = t) {p q n : ℤ}
    (h : p + q = n) (a : C.homology p) (b : D.homology q) :
    homologyMap t n (HomologicalComplex.kunnethPair C D p q n h (a ⊗ₜ[k] b)) =
      HomologicalComplex.kunnethPair C' D' p q n h (homologyMap f p a ⊗ₜ[k] homologyMap g q b) := by
  rw [← ht]
  exact (congrArg (fun e => e (a ⊗ₜ[k] b)) (CochainComplex.kunnethPair_naturality f g p q n h)).symm

private theorem tensorHom_sectionsRes {U V : Opens X.left} (h : V ≤ U) :
    tensorHom (sectionsRes K h) (sectionsRes L h) = externalRestrict K L h :=
  rfl

private theorem tensorHom_sectionsMap (φ : K ⟶ K') (ψ : L ⟶ L') (U : Opens X.left) :
    tensorHom (sectionsMap φ U) (sectionsMap ψ U) = externalMapSections φ ψ U :=
  rfl

variable {x : X.left} {U : Opens X.left} {n : ℤ}

/-- A class whose image vanishes vanishes near every point. -/
theorem vanishesNear_of_homologyMap_eq_zero (φ : K ⟶ K') (ψ : L ⟶ L') [QuasiIso φ] [QuasiIso ψ]
    (hx : x ∈ U) (z : (externalSections K L U).homology n)
    (hz : homologyMap (externalMapSections φ ψ U) n z = 0) :
    ∃ (V : Opens X.left) (h : V ≤ U), x ∈ V ∧ homologyMap (externalRestrict K L h) n z = 0 := by
  refine kunneth_induction_of_eq_zero (P := fun z => ∃ (V : Opens X.left) (h : V ≤ U), x ∈ V ∧
      homologyMap (externalRestrict K L h) n z = 0) (sectionsMap φ U) (sectionsMap ψ U) ?_
    (fun z w => ?_) (fun p q hpq a b ha => ?_) (fun p q hpq a b hb => ?_)
    (by rw [tensorHom_sectionsMap]; exact hz)
  · exact ⟨U, le_rfl, hx, map_zero _⟩
  · rintro ⟨V, h, hV, ez⟩ ⟨W, h', hW, ew⟩
    refine ⟨V ⊓ W, inf_le_left.trans h, ⟨hV, hW⟩, ?_⟩
    rw [map_add]
    nth_rw 1 [← externalRestrict_comp h (inf_le_left : V ⊓ W ≤ V)]
    rw [← externalRestrict_comp h' (inf_le_right : V ⊓ W ≤ W), ← homologyMap_comp_apply,
      ← homologyMap_comp_apply, ez, ew, map_zero, map_zero, add_zero]
  · obtain ⟨V, h, hxV, e⟩ := locally_zero_of_homologyMap_eq_zero φ _ a ha hx
    refine ⟨V, h, hxV, (homologyMap_crossProduct (tensorHom_sectionsRes h) hpq a b).trans ?_⟩
    rw [e, TensorProduct.zero_tmul, map_zero]
  · obtain ⟨V, h, hxV, e⟩ := locally_zero_of_homologyMap_eq_zero ψ _ b hb hx
    refine ⟨V, h, hxV, (homologyMap_crossProduct (tensorHom_sectionsRes h) hpq a b).trans ?_⟩
    rw [e, TensorProduct.tmul_zero, map_zero]

/-- Every class of the target comes locally from the source. -/
theorem liftsNear (φ : K ⟶ K') (ψ : L ⟶ L') [QuasiIso φ] [QuasiIso ψ] (hx : x ∈ U)
    (z : (externalSections K' L' U).homology n) :
    ∃ (V : Opens X.left) (h : V ≤ U) (y : (externalSections K L V).homology n), x ∈ V ∧
      homologyMap (externalMapSections φ ψ V) n y = homologyMap (externalRestrict K' L' h) n z := by
  refine kunneth_induction (P := fun z => ∃ (V : Opens X.left) (h : V ≤ U)
      (y : (externalSections K L V).homology n), x ∈ V ∧
        homologyMap (externalMapSections φ ψ V) n y = homologyMap (externalRestrict K' L' h) n z)
    ?_ (fun z w => ?_) (fun p q hpq a b => ?_) z
  · exact ⟨U, le_rfl, 0, hx, (map_zero _).trans (map_zero _).symm⟩
  · rintro ⟨V, h, y, hV, ez⟩ ⟨W, h', y', hW, ew⟩
    refine ⟨V ⊓ W, inf_le_left.trans h,
      homologyMap (externalRestrict K L (inf_le_left : V ⊓ W ≤ V)) n y +
        homologyMap (externalRestrict K L (inf_le_right : V ⊓ W ≤ W)) n y', ⟨hV, hW⟩, ?_⟩
    rw [map_add, map_add, homologyMap_comp_apply, homologyMap_comp_apply,
      externalMapSections_restrict, externalMapSections_restrict, ← homologyMap_comp_apply, ez,
      ← homologyMap_comp_apply, ew, homologyMap_comp_apply, homologyMap_comp_apply,
      externalRestrict_comp, externalRestrict_comp]
  · obtain ⟨V, h, a', hV, ea⟩ := locally_eq_homologyMap φ _ a hx
    obtain ⟨W, h', b', hW, eb⟩ := locally_eq_homologyMap ψ _ b hx
    refine ⟨V ⊓ W, inf_le_left.trans h, HomologicalComplex.kunnethPair _ _ _ _ n hpq
      (homologyMap (sectionsRes K (inf_le_left : V ⊓ W ≤ V)) _ a' ⊗ₜ[k]
        homologyMap (sectionsRes L (inf_le_right : V ⊓ W ≤ W)) _ b'), ⟨hV, hW⟩, ?_⟩
    refine (homologyMap_crossProduct (tensorHom_sectionsMap φ ψ (V ⊓ W)) hpq _ _).trans
      (Eq.trans ?_ (homologyMap_crossProduct (tensorHom_sectionsRes _) hpq a b).symm)
    rw [homologyMap_comp_apply, homologyMap_comp_apply,
      sectionsRes_sectionsMap, sectionsRes_sectionsMap, ← homologyMap_comp_apply, ea,
      ← homologyMap_comp_apply, eb, homologyMap_comp_apply, homologyMap_comp_apply,
      sectionsRes_trans, sectionsRes_trans]

/-- A composite with a functor applied degreewise, with the objects and maps given up to
equality, so that nothing is unfolded when it is used. -/
theorem quasiIso_map_of_eq {P A B : Type*} [Category P] [Category A] [Category B] [Abelian A]
    [Abelian B] {T : P ⥤ CochainComplex B ℤ} {E : P ⥤ CochainComplex A ℤ} {F G : A ⥤ B}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (hT : T = E ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) (hG : F = G) {a b : P} (φ : a ⟶ b)
    {K L : CochainComplex A ℤ} (hK : E.obj a = K) (hL : E.obj b = L) {f : K ⟶ L}
    (hf : HEq (E.map φ) f) (q : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso (T.map φ) := by
  subst hT hG hK hL
  cases hf
  exact q

/-- The tensor product over a field of two quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_externalTensor_map (φ : K ⟶ K') (ψ : L ⟶ L') [QuasiIso φ] [QuasiIso ψ] :
    QuasiIso ((externalTensor X).map (show (K, L) ⟶ (K', L') from (φ, ψ))) := by
  refine quasiIso_map_of_eq (T := externalTensor X) (E := externalFunctor X)
    (F := biModuleSheafify X) (G := PresheafOfModules.sheafification (toBiOperatorSheaf X)) rfl rfl
    _ (K := externalComplex K L) (L := externalComplex K' L') rfl rfl (f := externalMap φ ψ)
    HEq.rfl ?_
  exact quasiIso_sheafification_of_localCycles (toBiOperatorSheaf X) (externalMap φ ψ)
    (exists_boundary (externalMapSections φ ψ) (externalRestrict K L)
      fun z hz _ hx => vanishesNear_of_homologyMap_eq_zero φ ψ hx z hz)
    (exists_cycle_add_boundary (externalMapSections φ ψ) (externalRestrict K' L')
      fun z _ hx => liftsNear φ ψ hx z)

end ClassicalLanglands
