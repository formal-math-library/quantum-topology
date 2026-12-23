import Canon.AlgebraicGeometry.Stack.BunG.TorsionSheaf
import Mathlib.Algebra.DualNumber

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry relativeModules Pseudofunctor ZeroObject

attribute [-instance] CoGrothendieck.categoryStruct

namespace TorsionSheafSanity

section Helpers

variable {Y : Scheme.{u}}

/-- The free sheaf `O_Y^n`. -/
abbrev freeMod (Y : Scheme.{u}) (n : ℕ) : Y.Modules := SheafOfModules.free (ULift.{u} (Fin n))

/-- `O_Y` as an `O_Y`-module. -/
abbrev unitMod (Y : Scheme.{u}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

lemma isZero_freeMod_zero : IsZero (freeMod Y 0) := by
  have h : IsZero (SheafOfModules.free (R := Y.ringCatSheaf) (ULift.{u} (Fin 0))) :=
    IsInitial.isZero (IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ i.down.elim0)
      (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ i.down.elim0))
  exact h

lemma dense_range_id : Dense (Set.range (𝟙 Y : Y ⟶ Y)) := by
  rw [show Set.range (𝟙 Y : Y ⟶ Y) = Set.univ from Set.eq_univ_of_forall fun y ↦ ⟨y, rfl⟩]
  exact dense_univ

lemma isGenericallyOfRank_zero_of_isZero {N : Y.Modules} (hN : IsZero N) :
    N.IsGenericallyOfRank 0 :=
  ⟨Y, 𝟙 Y, inferInstance, dense_range_id,
    ⟨(Scheme.Modules.restrictFunctorId (X := Y)).app N ≪≫ hN.iso isZero_freeMod_zero⟩⟩

lemma subsingleton_of_isZero {N : Y.Modules} (hN : IsZero N) : Subsingleton Γ(N, ⊤) := by
  have hx : ∀ z : Γ(N, ⊤), z = 0 := fun z ↦
    congrArg (fun φ : N ⟶ N ↦ (φ.app ⊤).hom z) (hN.eq_of_src (𝟙 N) 0)
  exact ⟨fun x y ↦ (hx x).trans (hx y).symm⟩

lemma hasGlobalRank_zero_of_isZero {K : CommRingCat.{u}} [Nontrivial K] (π : Y ⟶ Spec K)
    {N : Y.Modules} (hN : IsZero N) : N.HasGlobalRank π 0 := by
  have := subsingleton_of_isZero hN
  let _ : Module K Γ(N, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
  exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

lemma eq_zero_of_hasGlobalRank_of_isZero {K : CommRingCat.{u}} [Nontrivial K] {π : Y ⟶ Spec K}
    {N : Y.Modules} {a : ℕ} (hN : IsZero N) (h : N.HasGlobalRank π a) : a = 0 := by
  have := subsingleton_of_isZero hN
  let _ : Module K Γ(N, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
  obtain ⟨_, h⟩ := h
  rw [← h]
  exact Module.finrank_zero_of_subsingleton

lemma isFinitePresentation_freeMod (n : ℕ) :
    SheafOfModules.IsFinitePresentation (R := Y.ringCatSheaf) (freeMod Y n) := by
  let P : SheafOfModules.Presentation (freeMod Y n) :=
    SheafOfModules.presentationOfIsCokernelFree
      (0 : SheafOfModules.free (R := Y.ringCatSheaf) PEmpty.{u + 1} ⟶ _) (𝟙 _) zero_comp
      (CokernelCofork.IsColimit.ofId _ rfl)
  constructor
  refine ⟨P.quasicoherentData.shrink, ?_⟩
  constructor
  intro i
  exact ⟨⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩, ⟨inferInstanceAs (Finite PEmpty)⟩⟩

lemma hasDegree_of_iso {K : CommRingCat.{u}} [Nontrivial K] (π : Y ⟶ Spec K) {n : ℕ}
    {M : Y.Modules} (e : M ≅ freeMod Y n) : M.HasDegree π n 0 := by
  have hi : IsZero (cokernel (𝟙 M)) := isZero_cokernel_of_epi _
  have hj : IsZero (cokernel e.hom) := isZero_cokernel_of_epi _
  have he : Mono e.hom := ⟨fun g h w ↦ by
    rw [← Category.comp_id g, ← Category.comp_id h, ← e.hom_inv_id, ← Category.assoc,
      ← Category.assoc, w]⟩
  exact ⟨M, 𝟙 M, e.hom, 0, 0, inferInstance, he,
    isGenericallyOfRank_zero_of_isZero hi, isGenericallyOfRank_zero_of_isZero hj,
    hasGlobalRank_zero_of_isZero π hi, hasGlobalRank_zero_of_isZero π hj, by simp⟩

/-- Every sheaf on an empty scheme pushes forward to `0`. -/
lemma isZero_pushforward {Z : Scheme.{u}} [IsEmpty Z] (f : Z ⟶ Y) (N : Z.Modules) :
    IsZero ((Scheme.Modules.pushforward f).obj N) := by
  have hs (V : Z.Opens) : Subsingleton Γ(N, V) := ⟨fun a b ↦ by
    rw [← one_smul Γ(Z, V) a, ← one_smul Γ(Z, V) b, Subsingleton.elim (1 : Γ(Z, V)) 0,
      zero_smul, zero_smul]⟩
  rw [IsZero.iff_id_eq_zero]
  ext U a
  exact (hs (f ⁻¹ᵁ U)).elim _ _

/-- `I^0 = O`. -/
lemma pow_zero_eq_top (I : Y.IdealSheafData) : I ^ 0 = ⊤ := by
  ext1
  funext U
  simp only [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.ideal_top,
    Pi.top_apply]

instance (I : Y.IdealSheafData) : IsEmpty (I ^ 0).subscheme := by
  rw [pow_zero_eq_top]
  infer_instance

/-- `O/I^0 = 0`. -/
lemma isZero_thickeningSheaf_zero {Z : Scheme.{u}} (σ : Z ⟶ Y) : IsZero (σ.thickeningSheaf 0) :=
  isZero_pushforward _ _

/-- Multiplication by a global section acts on global sections by `•`. -/
lemma smulTop_app_top (r : Γ(Y, ⊤)) (M : Y.Modules) (x : Γ(M, ⊤)) :
    (Laumon.smulTop r M).app ⊤ x = r • x := by
  have h : Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op r = r := by
    rw [show homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  show Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op r • x = r • x
  rw [h]

/-- A coproduct whose summands other than the `i₀`-th are zero is its `i₀`-th summand. -/
lemma isIso_sigma_ι_of_isZero {C : Type*} [Category C] [HasZeroMorphisms C] {ι : Type*}
    [DecidableEq ι] (f : ι → C) [HasCoproduct f] (i₀ : ι) (hf : ∀ i, i ≠ i₀ → IsZero (f i)) :
    IsIso (Sigma.ι f i₀) := by
  refine ⟨Sigma.desc fun i ↦ if h : i = i₀ then eqToHom (congrArg f h) else 0, ?_, ?_⟩
  · rw [Sigma.ι_desc, dif_pos rfl, eqToHom_refl]
  · refine Sigma.hom_ext _ _ fun i ↦ ?_
    by_cases h : i = i₀
    · subst h
      rw [Sigma.ι_desc_assoc, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
    · exact (hf i h).eq_of_src _ _

/-- Sections of a finite sum of morphisms. -/
lemma sum_app_apply {M N : Y.Modules} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N))
    (U : Y.Opens) (x : Γ(M, U)) : (∑ i ∈ s, f i).app U x = ∑ i ∈ s, (f i).app U x :=
  map_sum (AddMonoidHom.mk' (fun φ : M ⟶ N ↦ φ.app U x) fun φ ψ ↦ by
    rw [Scheme.Modules.Hom.add_app]; rfl) f s

/-- Multiplication by a global section commutes with every morphism. -/
lemma smulTop_comp {M N : Y.Modules} (r : Γ(Y, ⊤)) (f : M ⟶ N) :
    Laumon.smulTop r M ≫ f = f ≫ Laumon.smulTop r N := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact Scheme.Modules.Hom.app_smul f (Y.presheaf.map (homOfLE le_top).op r) x

/-- An endomorphism of `O_Y` is multiplication by its value at `1`. -/
lemma eq_smulTop_app_one (f : unitMod Y ⟶ unitMod Y) :
    f = Laumon.smulTop (f.app ⊤ (1 : Γ(Y, ⊤))) (unitMod Y) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext a
  have h1 : (unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤)) =
      (1 : Γ(Y, U)) :=
    map_one (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have hn : f.app U ((unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤))) =
      (unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.app ⊤ (1 : Γ(Y, ⊤))) :=
    congrArg (fun g ↦ g (1 : Γ(Y, ⊤))) (f.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op)
  rw [h1] at hn
  have hsm := Scheme.Modules.Hom.app_smul (U := U) f a (1 : Γ(Y, U))
  have e1 : f.app U a = f.app U (@HMul.hMul Γ(Y, U) Γ(Y, U) Γ(Y, U) _ a 1) :=
    congrArg (f.app U) (@mul_one Γ(Y, U) _ a).symm
  have e2 := congrArg
    (fun z : Γ(unitMod Y, U) ↦ @HSMul.hSMul Γ(Y, U) Γ(unitMod Y, U) Γ(unitMod Y, U) _ a z) hn
  have e3 := @mul_comm Γ(Y, U) _ a
    (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.app ⊤ (1 : Γ(Y, ⊤))))
  exact e1.trans (hsm.trans (e2.trans e3))

/-- Endomorphisms of `O_Y` agreeing at `1` are equal. -/
lemma unitMod_hom_ext {f g : unitMod Y ⟶ unitMod Y}
    (h : f.app ⊤ (1 : Γ(Y, ⊤)) = g.app ⊤ (1 : Γ(Y, ⊤))) : f = g := by
  rw [eq_smulTop_app_one f, eq_smulTop_app_one g, h]

/-- `O_Y` is regular over `K` when `Γ(Y, O_Y)` has a `K`-basis `e` of `d` elements
(`K` acting through `π`): `End(O_Y) = Γ(Y, O_Y)` and `h⁰ = d`. -/
lemma isRegular_unitMod_of_basis {K : CommRingCat.{u}} [Nontrivial K] (π : Y ⟶ Spec K) {d : ℕ}
    (e : Fin d → Γ(Y, ⊤))
    (hli : ∀ c : Fin d → K,
      ∑ i, ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom (c i) * e i = 0 → c = 0)
    (hsp : ∀ v : Γ(Y, ⊤), ∃ c : Fin d → K,
      v = ∑ i, ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom (c i) * e i) :
    (unitMod Y).IsRegular π := by
  have hv (c : Fin d → K) : (∑ i, Scheme.Modules.endSmul π (c i) (unitMod Y) ≫
      Laumon.smulTop (e i) (unitMod Y)).app ⊤ (1 : Γ(Y, ⊤)) =
        ∑ i, ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom (c i) * e i := by
    refine (sum_app_apply _ _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    show (Laumon.smulTop (e i) (unitMod Y)).app ⊤ ((Laumon.smulTop
      (((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom (c i)) (unitMod Y)).app ⊤ (1 : Γ(Y, ⊤))) = _
    rw [smulTop_app_top]
    erw [smulTop_app_top]
    show e i * (((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom (c i) * 1) = _
    rw [mul_one, mul_comm]
  refine ⟨d, ?_, fun i ↦ Laumon.smulTop (e i) _, fun c hc ↦ hli c ?_, fun f ↦ ?_⟩
  · unfold Scheme.Modules.HasGlobalRank
    let _ : Module K Γ(Y, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
    let _ : Module K Γ(unitMod Y, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
    have hli' : LinearIndependent K e :=
      Fintype.linearIndependent_iff.mpr fun c h ↦ congrFun (hli c h)
    have hsp' : ⊤ ≤ Submodule.span K (Set.range e) := fun v _ ↦ by
      obtain ⟨c, hc⟩ := hsp v
      exact (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨c, hc.symm⟩
    let eq : Γ(Y, ⊤) ≃ₗ[K] Γ(unitMod Y, ⊤) :=
      { toFun := fun c ↦ c
        invFun := fun a ↦ a
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let B := (Module.Basis.mk hli' hsp').map eq
    exact ⟨Module.Finite.of_basis B, (Module.finrank_eq_card_basis B).trans (Fintype.card_fin d)⟩
  · rw [← hv c, hc]
    rfl
  · obtain ⟨c, hc⟩ := hsp (f.app ⊤ (1 : Γ(Y, ⊤)))
    exact ⟨c, unitMod_hom_ext (hc.trans (hv c).symm)⟩

/-- The pushforward of `O_X` along an isomorphism `f : X ≅ Y` is `O_Y`. -/
def pushforwardUnitIso {X : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pushforward f).obj (unitMod X) ≅ unitMod Y :=
  ((Scheme.Modules.restrictFunctorAdjCounitIso (inv f)).app _).symm ≪≫
    (Scheme.Modules.restrictFunctor (inv f)).mapIso
      (((Scheme.Modules.pushforwardComp f (inv f)).app _).symm ≪≫
        (Scheme.Modules.pushforwardCongr (IsIso.hom_inv_id f)).app _ ≪≫
        (Scheme.Modules.pushforwardId X).app _) ≪≫
    Scheme.Modules.restrictUnitIso (inv f)

/-- `O_Y` is locally free of rank `1`. -/
lemma isLocallyFreeWithRank_unitMod : Laumon.IsLocallyFreeWithRank (fun _ ↦ 1) (unitMod Y) := by
  intro y
  have := isIso_sigma_ι_of_isZero (fun _ : ULift.{u} (Fin 1) ↦ unitMod Y) ⟨0⟩
    fun i hi ↦ absurd (Subsingleton.elim i _) hi
  exact ⟨Y, 𝟙 Y, inferInstance, ⟨y, rfl⟩,
    ⟨Scheme.Modules.restrictUnitIso (𝟙 Y) ≪≫
      @asIso _ _ _ _ (Sigma.ι (fun _ : ULift.{u} (Fin 1) ↦ unitMod Y) ⟨0⟩) this⟩⟩

end Helpers

section Regular

variable {Y : Scheme.{u}}

/-- Degenerate case: the zero sheaf is regular (length `0`, `End = 0`).
Catalogue: rt-def-regular-torsion-sheaf. -/
theorem isRegular_of_isZero {K : CommRingCat.{u}} [Nontrivial K] (π : Y ⟶ Spec K)
    {M : Y.Modules} (hM : IsZero M) : M.IsRegular π :=
  ⟨0, hasGlobalRank_zero_of_isZero π hM, fun i ↦ i.elim0, fun _ _ ↦ funext fun i ↦ i.elim0,
    fun _ ↦ ⟨fun i ↦ i.elim0, hM.eq_of_src _ _⟩⟩

/-- Test, easiest instance: `O_Y` is regular over `K = Γ(Y, O_Y)` (`End(O) = K`, `h⁰ = 1`); on
`Y = Spec k_x` this is one skyscraper at a point, seen on its support.
Catalogue: rt-def-regular-torsion-sheaf. -/
theorem isRegular_unitMod (Y : Scheme.{u}) [Nontrivial Γ(Y, ⊤)] :
    (unitMod Y).IsRegular Y.toSpecΓ := by
  have hφ (c : Γ(Y, ⊤)) : ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop).hom c = c := by
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
    rfl
  have hs (c : Γ(Y, ⊤)) (a : Γ(unitMod Y, ⊤)) :
      (Scheme.Modules.endSmul Y.toSpecΓ c (unitMod Y)).app ⊤ a = c • a := by
    rw [Scheme.Modules.endSmul, smulTop_app_top, hφ]
  refine ⟨1, ?_, fun _ ↦ 𝟙 _, fun c hc ↦ ?_, fun f ↦ ?_⟩
  · unfold Scheme.Modules.HasGlobalRank
    let _ : Module Γ(Y, ⊤) Γ(unitMod Y, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop).hom
    let e : Γ(Y, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(unitMod Y, ⊤) :=
      { toFun := fun c ↦ c
        invFun := fun a ↦ a
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun c a ↦ by
          show c * a = ((Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop).hom c * a
          rw [hφ]
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (Module.finrank_self _)⟩
  · have h := congr(Scheme.Modules.Hom.app $hc ⊤ (1 : Γ(Y, ⊤)))
    rw [Fin.sum_univ_one, Category.comp_id] at h
    have h2 : c 0 * (1 : Γ(Y, ⊤)) = 0 := (hs (c 0) _).symm.trans h
    rw [mul_one] at h2
    funext i
    rw [Subsingleton.elim i 0]
    exact h2
  · refine ⟨fun _ ↦ f.app ⊤ (1 : Γ(Y, ⊤)), ?_⟩
    rw [Fin.sum_univ_one, Category.comp_id]
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext a
    have h1 : (unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤)) =
        (1 : Γ(Y, U)) :=
      map_one (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
    have hn : f.app U ((unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤))) =
        (unitMod Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.app ⊤ (1 : Γ(Y, ⊤))) :=
      congrArg (fun g ↦ g (1 : Γ(Y, ⊤))) (f.mapPresheaf.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    rw [h1] at hn
    have hsm := Scheme.Modules.Hom.app_smul (U := U) f a (1 : Γ(Y, U))
    have e1 : f.app U a = f.app U (@HMul.hMul Γ(Y, U) Γ(Y, U) Γ(Y, U) _ a 1) :=
      congrArg (f.app U) (@mul_one Γ(Y, U) _ a).symm
    have e2 := congrArg
      (fun z : Γ(unitMod Y, U) ↦ @HSMul.hSMul Γ(Y, U) Γ(unitMod Y, U) Γ(unitMod Y, U) _ a z) hn
    have e3 := @mul_comm Γ(Y, U) _ a
      (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.app ⊤ (1 : Γ(Y, ⊤))))
    have e4 : @HMul.hMul Γ(Y, U) Γ(Y, U) Γ(Y, U) _
        (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (f.app ⊤ (1 : Γ(Y, ⊤)))) a =
        (Scheme.Modules.endSmul Y.toSpecΓ (f.app ⊤ (1 : Γ(Y, ⊤))) (unitMod Y)).app U a :=
      congrArg (fun c : Γ(Y, ⊤) ↦ @HMul.hMul Γ(Y, U) Γ(Y, U) Γ(Y, U) _
        (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op c) a) (hφ (f.app ⊤ (1 : Γ(Y, ⊤)))).symm
    exact e1.trans (hsm.trans (e2.trans (e3.trans e4)))

/-- At `d = 2`: two skyscrapers at distinct `K`-points (`O` on `Spec (K × K)` over `K`)
form a regular sheaf (`End = K × K`, `h⁰ = 2`).
Catalogue: rt-def-regular-torsion-sheaf. -/
theorem isRegular_two_points (K : Type u) [Field K] :
    Scheme.Modules.IsRegular
      (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id K) (RingHom.id K))))
      (SheafOfModules.unit (Spec (CommRingCat.of (K × K))).ringCatSheaf) := by
  let ψ := Scheme.ΓSpecIso (CommRingCat.of (K × K))
  let g : K × K →+* Γ(Spec (CommRingCat.of (K × K)), ⊤) := ψ.inv.hom
  have hg (x : K × K) : ψ.hom.hom (g x) = x := Iso.inv_hom_id_apply ψ x
  have hφ (c : K) : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id K) (RingHom.id K)))).appTop).hom c =
        g (c, c) := by
    rw [← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hsum (c : Fin 2 → K) : ∑ i, ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id K) (RingHom.id K)))).appTop).hom
        (c i) * ![g (1, 0), g (0, 1)] i = g (c 0, c 1) := by
    rw [Fin.sum_univ_two, hφ, hφ]
    simp only [Fin.isValue, Matrix.cons_val_zero, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine isRegular_unitMod_of_basis _ ![g (1, 0), g (0, 1)] (fun c hc ↦ ?_) fun v ↦ ?_
  · rw [hsum] at hc
    have h0 := congrArg ψ.hom.hom hc
    rw [hg, map_zero] at h0
    funext i
    fin_cases i
    · exact congrArg Prod.fst h0
    · exact congrArg Prod.snd h0
  · refine ⟨![(ψ.hom.hom v).1, (ψ.hom.hom v).2], ?_⟩
    rw [hsum]
    exact (Iso.hom_inv_id_apply ψ v).symm

/-- `O_Y²` is not regular over `K` when `K → Γ(Y, O_Y)` is bijective (`dim_K End = 4`,
`h⁰ = 2`). -/
lemma not_isRegular_sigma_two {Y : Scheme.{u}} {K : CommRingCat.{u}} [Nontrivial K]
    (π : Y ⟶ Spec K) (hπ : Function.Bijective ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom) :
    ¬ (∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y).IsRegular π := by
  rintro ⟨a, ⟨hfin, hrank⟩, b, -, hsp⟩
  let e : K ≃+* Γ(Y, ⊤) := RingEquiv.ofBijective _ hπ
  let σ : Γ(unitMod Y, ⊤) →+ K :=
    { toFun := fun z ↦ e.symm z
      map_zero' := e.symm.map_zero
      map_add' := fun z w ↦ e.symm.map_add z w }
  have hσ (r : Γ(Y, ⊤)) (z : Γ(unitMod Y, ⊤)) : σ (r • z) = e.symm r * σ z := e.symm.map_mul r z
  have hσ1 : σ (1 : Γ(Y, ⊤)) = 1 := e.symm.map_one
  let inj (j : Fin 2) : unitMod Y ⟶ ∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y :=
    Sigma.ι (fun _ : ULift.{u} (Fin 2) ↦ unitMod Y) ⟨j⟩
  let prj (j : Fin 2) : (∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y) ⟶ unitMod Y :=
    Sigma.desc fun k ↦ if k = ⟨j⟩ then 𝟙 _ else 0
  have hip (j k : Fin 2) : inj j ≫ prj k = if j = k then 𝟙 _ else 0 := by
    simp only [colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, ULift.up.injEq, inj, prj]
  have htot : ∑ j, prj j ≫ inj j = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun ⟨k⟩ ↦ ?_
    rw [Preadditive.comp_sum, Category.comp_id]
    change ∑ j, inj k ≫ prj j ≫ inj j = inj k
    simp_rw [← Category.assoc, hip]
    fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two, ↓reduceIte,
        Category.id_comp, zero_ne_one, one_ne_zero, zero_comp, add_zero, zero_add]
  have hle : a ≤ 2 := by
    let _ : Module K Γ(∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y, ⊤) :=
      Module.compHom _ ((Scheme.ΓSpecIso K).inv ≫ π.appTop).hom
    let T : Γ(∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y, ⊤) →ₗ[K] (Fin 2 → K) :=
      { toFun := fun z j ↦ σ ((prj j).app ⊤ z)
        map_add' := fun z w ↦ by
          funext j
          simp only [map_add, Pi.add_apply]
        map_smul' := fun c z ↦ by
          funext j
          show σ ((prj j).app ⊤ (e c • z)) = c * σ ((prj j).app ⊤ z)
          rw [Scheme.Modules.Hom.app_smul, hσ, e.symm_apply_apply] }
    have hT : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      have h0 (j : Fin 2) : (prj j).app ⊤ z = 0 := by
        have h := congrFun hz j
        change e.symm ((prj j).app ⊤ z) = 0 at h
        exact (map_eq_zero_iff _ e.symm.injective).mp h
      have hz' := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤ z) htot
      simp only [sum_app_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h0,
        map_zero, Finset.sum_const_zero] at hz'
      exact hz'.symm
    have := LinearMap.finrank_le_finrank_of_injective hT
    rwa [hrank, Module.finrank_fin_fun] at this
  let Ψ (f : (∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y) ⟶ ∐ fun _ : ULift.{u} (Fin 2) ↦ unitMod Y) :
      Fin 2 × Fin 2 → K :=
    fun q ↦ σ ((inj q.1 ≫ f ≫ prj q.2).app ⊤ (1 : Γ(Y, ⊤)))
  have hΨ (c : Fin a → K) : Ψ (∑ i, Scheme.Modules.endSmul π (c i) _ ≫ b i) =
      ∑ i, c i • Ψ (b i) := by
    funext q
    simp only [Ψ, Preadditive.comp_sum, Preadditive.sum_comp, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    erw [sum_app_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Scheme.Modules.endSmul]
    simp only [Category.assoc]
    rw [← Category.assoc (inj q.1), ← smulTop_comp, Category.assoc]
    show σ ((inj q.1 ≫ b i ≫ prj q.2).app ⊤
      ((Laumon.smulTop (e (c i)) (unitMod Y)).app ⊤ (1 : Γ(Y, ⊤)))) = _
    erw [smulTop_app_top]
    exact (congrArg σ (Scheme.Modules.Hom.app_smul _ _ _)).trans
      ((hσ _ _).trans (congrArg (· * _) (e.symm_apply_apply (c i))))
  have hE (q : Fin 2 × Fin 2) : Ψ (prj q.1 ≫ inj q.2) = fun p ↦ if q = p then 1 else 0 := by
    funext p
    simp only [Ψ]
    rw [← Category.assoc, ← Category.assoc, hip, Category.assoc, hip]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : q.2 = p.2
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1.symm h2), Category.comp_id]
        exact hσ1
      · rw [if_pos h1, if_neg h2, if_neg fun h ↦ h2 (congrArg Prod.snd h), comp_zero]
        exact map_zero σ
    · rw [if_neg h1, if_neg fun h ↦ h1 (congrArg Prod.fst h).symm, zero_comp]
      exact map_zero σ
  have hspan : Submodule.span K (Set.range fun i ↦ Ψ (b i)) = ⊤ := by
    refine eq_top_iff.mpr fun m _ ↦ ?_
    rw [pi_eq_sum_univ m]
    refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨c, hc⟩ := hsp (prj q.1 ≫ inj q.2)
    rw [← hE q, hc, hΨ]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hge := finrank_range_le_card (R := K) fun i ↦ Ψ (b i)
  rw [Set.finrank, hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at hge
  simp only [Fintype.card_prod, Fintype.card_fin] at hge
  omega

/-- Non-instance: `O²` on `Spec K` is not regular over `K` (`dim_K End = 4`, `h⁰ = 2`): two
skyscrapers at the same point.
Catalogue: rt-def-regular-torsion-sheaf. -/
theorem not_isRegular_free_two (K : Type u) [Field K] :
    ¬ Scheme.Modules.IsRegular (𝟙 (Spec (CommRingCat.of K)))
      (SheafOfModules.free (R := (Spec (CommRingCat.of K)).ringCatSheaf) (ULift.{u} (Fin 2))) :=
  not_isRegular_sigma_two _ <| by
    rw [Scheme.Hom.id_appTop, Category.comp_id]
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.bijective

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- The zero sheaf is a torsion family of length `0`. -/
lemma isTorsionFamily_of_isZero {M : (Laumon.family p T).Modules} (hM : IsZero M) :
    Laumon.IsTorsionFamily p T (fun _ ↦ 0) M := by
  refine ⟨(SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((isZero_freeMod_zero (Y := Laumon.family p T)).iso hM) (isFinitePresentation_freeMod 0),
    ⟨∅, Scheme.emptyTo _, 0, inferInstance, inferInstance,
    ⟨(Functor.map_isZero _ (isZero_zero _)).iso hM⟩⟩, fun y ↦ ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩,
    ⟨IsZero.iso ?_ isZero_freeMod_zero⟩⟩⟩
  exact Functor.map_isZero _ (Functor.map_isZero _ hM)

/-- Degenerate case: `Coh^{r,0}_0(T)` contains the zero sheaf, for every `T`.
Catalogue: rt-def-regular-torsion-sheaf. -/
theorem nonempty_regular_zero : Nonempty (Laumon.TorsionSheaves.Regular p T 0) :=
  ⟨⟨⟨⟨0, _, isTorsionFamily_of_isZero p T (isZero_zero _)⟩,
    isTorsionFamily_of_isZero p T (isZero_zero _)⟩,
    fun _ ↦ isRegular_of_isZero _ (Functor.map_isZero _ (isZero_zero _))⟩⟩

end Regular

section RegularSemisimple

variable {Y : Scheme.{u}}

/-- Degenerate case: the zero sheaf is regular semisimple (`i_* 0` on the empty subscheme).
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
theorem isRegularSemisimple_of_isZero {K : CommRingCat.{u}} (π : Y ⟶ Spec K) {M : Y.Modules}
    (hM : IsZero M) : M.IsRegularSemisimple π :=
  ⟨⊤, inferInstance, inferInstance, 0, fun y ↦ isEmptyElim y,
    ⟨(isZero_pushforward _ _).iso hM⟩⟩

/-- Positive instance: `O` on `Spec K` is regular semisimple over `K` (`D = Spec K`, an
isomorphism onto `Spec K`, hence finite étale).
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
theorem isRegularSemisimple_unitMod_spec (K : CommRingCat.{u}) :
    (unitMod (Spec K)).IsRegularSemisimple (𝟙 (Spec K)) :=
  ⟨⊥, inferInstance, inferInstance, unitMod _, isLocallyFreeWithRank_unitMod,
    ⟨pushforwardUnitIso _⟩⟩

/-- Non-instance: `O` on `Spec K[ε]` (a double point) is not regular semisimple over `K`: `O` is
faithful, so any `D` carrying it is all of `Spec K[ε]`, which is not étale over `K`.
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
theorem not_isRegularSemisimple_dualNumber (K : Type u) [Field K] :
    ¬ Scheme.Modules.IsRegularSemisimple
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))
      (SheafOfModules.unit (Spec (CommRingCat.of (DualNumber K))).ringCatSheaf) := by
  rintro ⟨D, -, hD, N, -, ⟨e⟩⟩
  have hbot : D = ⊥ := by
    let Y := Spec (CommRingCat.of (DualNumber K))
    refine Scheme.IdealSheafData.ext_of_isAffine (le_bot_iff.mp fun r hr ↦ ?_)
    rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker] at hr
    have h1 : e.hom.app ⊤ (e.inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
      congr(Scheme.Modules.Hom.app $(e.inv_hom_id) ⊤ (1 : Γ(Y, ⊤)))
    have h2 : e.hom.app ⊤ (r • e.inv.app ⊤ (1 : Γ(Y, ⊤))) = r := by
      refine (Scheme.Modules.Hom.app_smul e.hom r _).trans ?_
      erw [h1]
      exact mul_one r
    have h3 : (r • e.inv.app ⊤ (1 : Γ(Y, ⊤)) :
        Γ((Scheme.Modules.pushforward D.subschemeι).obj N, ⊤)) = 0 := by
      change @HSMul.hSMul Γ(D.subscheme, D.subschemeι ⁻¹ᵁ ⊤) Γ(N, D.subschemeι ⁻¹ᵁ ⊤)
        Γ(N, D.subschemeι ⁻¹ᵁ ⊤) _ (D.subschemeι.app ⊤ r) (e.inv.app ⊤ (1 : Γ(Y, ⊤))) = 0
      erw [hr]
      exact zero_smul _ _
    exact Ideal.mem_bot.mpr (h2.symm.trans ((congrArg (e.hom.app ⊤) h3).trans (map_zero _)))
  subst hbot
  have : Etale (inv (⊥ : Scheme.IdealSheafData _).subschemeι ≫
      (⊥ : Scheme.IdealSheafData _).subschemeι ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) := inferInstance
  rw [IsIso.inv_hom_id_assoc] at this
  have hu := (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)
    (φ := CommRingCat.ofHom (algebraMap K (DualNumber K)))).mp inferInstance
  rw [CommRingCat.hom_ofHom, RingHom.formallyUnramified_algebraMap] at hu
  have : Module.Finite K (DualNumber K) := inferInstanceAs (Module.Finite K (K × K))
  have := Algebra.FormallyUnramified.isReduced_of_field K (DualNumber K)
  have h := IsReduced.eq_zero (DualNumber.eps : DualNumber K)
    ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

variable {X S : Scheme.{u}} (p : X ⟶ S)

/-- The zero family lies in FGKV's `Coh_{n,0}(T)`. -/
lemma isTorsionBounded_freeMod_zero (n : ℕ) (T : Over S) :
    IsTorsionBounded p n (some 0) (freeMod ((Over.pullback p).obj T).left 0) := by
  have hz (t : T.left) : IsZero ((fibre p t).obj (freeMod ((Over.pullback p).obj T).left 0)) :=
    Functor.map_isZero _ isZero_freeMod_zero
  refine ⟨⟨isFinitePresentation_freeMod 0, fun V W h _ _ ↦ ?_, fun t ↦
    ⟨isGenericallyOfRank_zero_of_isZero (hz t),
      fun _ h ↦ by simp only [Option.mem_def, reduceCtorEq] at h⟩⟩, fun t ↦
    ⟨fun y ↦ ?_, fun m' hm ↦ ?_⟩⟩
  · have : Subsingleton Γ(freeMod ((Over.pullback p).obj T).left 0, W) :=
      ⟨fun x y ↦ (congrArg (fun φ ↦ (φ.app W).hom x)
        (isZero_freeMod_zero.eq_of_src (𝟙 _) 0)).trans
        (congrArg (fun φ ↦ (φ.app W).hom y) (isZero_freeMod_zero.eq_of_src (𝟙 _) 0)).symm⟩
    infer_instance
  · have hr := Functor.map_isZero (Scheme.Modules.restrictFunctor (𝟙 _)) (hz t)
    exact ⟨_, 𝟙 _, inferInstance, ⟨y, rfl⟩, hr.from_ _, ⟨fun _ _ _ ↦ hr.eq_of_src _ _⟩⟩
  · obtain rfl : m' = 0 := by simpa only [Option.some.injEq] using hm.symm
    exact hasDegree_of_iso _ ((hz t).iso isZero_freeMod_zero)

/-- Degenerate case: the zero family lies in `Coh^rss_{n,0}(T)`.
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
theorem isRegularSemisimple_freeMod_zero (n : ℕ) (T : Over S) :
    relativeModules.IsRegularSemisimple p n 0 (freeMod ((Over.pullback p).obj T).left 0) :=
  ⟨isTorsionBounded_freeMod_zero p n T, fun _ ↦
    isRegularSemisimple_of_isZero _ (Functor.map_isZero _ isZero_freeMod_zero)⟩

/-- Non-instance: over a nonempty `T`, the zero family is in no `Coh^rss_{n,m}(T)` with `m ≥ 1`
(`m` distinct points carry a sheaf of degree `m`).
Catalogue: rt-con-open-substack-coh-rss-n-m-regular-semisimple-torsion-sheaves. -/
theorem not_isRegularSemisimple_freeMod_zero (n m : ℕ) (hm : m ≠ 0) (T : Over S) (t : T.left) :
    ¬ relativeModules.IsRegularSemisimple p n m (freeMod ((Over.pullback p).obj T).left 0) := by
  rintro ⟨⟨-, h⟩, -⟩
  obtain ⟨N, i, j, a, b, -, -, -, -, ha, -, hd⟩ := (h t).2 m rfl
  have hz : IsZero ((fibre p t).obj (freeMod ((Over.pullback p).obj T).left 0)) :=
    Functor.map_isZero _ isZero_freeMod_zero
  have ha0 := eq_zero_of_hasGlobalRank_of_isZero (IsZero.of_epi (cokernel.π i) hz) ha
  subst ha0
  omega

end RegularSemisimple

section Local

variable {X S : Scheme.{u}} (p : X ⟶ S) (x : X) {n : ℕ}

/-- Test (`Coh_{n,0}(x)` is a point), existence: the zero family lies in `Coh_{n,0}(x)(T)`.
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
theorem isLocal_freeMod_zero (n : ℕ) (T : Over (Spec (X.residueField x))) :
    IsLocal p x n 0 (freeMod ((Over.pullback (atPoint p x)).obj T).left 0) :=
  ⟨isTorsionBounded_freeMod_zero (atPoint p x) n T, 0,
    ⟨(isZero_pushforward _ _).iso isZero_freeMod_zero⟩⟩

/-- Test (`Coh_{n,0}(x)` is a point), uniqueness: every point of `Coh_{n,0}(x)(T)` is zero.
Catalogue: rt-con-coh-n-m-local-stack-torsion-sheaves-supported-point. -/
theorem isZero_of_isLocal_zero {T : Over (Spec (X.residueField x))}
    {M : ((Over.pullback (atPoint p x)).obj T).left.Modules} (h : IsLocal p x n 0 M) :
    IsZero M := by
  obtain ⟨-, N, ⟨e⟩⟩ := h
  exact (isZero_pushforward _ N).of_iso e.symm

/-- Degenerate case: `0 ∈ P^{++}_{n,0}`, and all of `Coh_{n,0}(x)` lies in its stratum (with
`V = T`: both the family and the model are zero).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
theorem stratum_zero (hz : (0 : Fin n → ℕ) ∈ partitionTypes n 0 := ⟨antitone_const,
    by simp only [Pi.zero_apply, Finset.sum_const_zero]⟩)
    (a : LocalStack p x n 0) : LocalStack.stratum p x ⟨0, hz⟩ a := fun t ↦ by
  refine ⟨⊤, trivial, ?_⟩
  have h0 := Functor.map_isZero (Scheme.Modules.pullback ((Over.pullback (atPoint p x)).map
    (Over.homMk (U := Over.mk ((⊤ : a.obj.obj.base.left.Opens).ι ≫ a.obj.obj.base.hom))
      (V := a.obj.obj.base) (⊤ : a.obj.obj.base.left.Opens).ι rfl)).left)
    (isZero_of_isLocal_zero p x a.property)
  have h1 : IsZero (partitionModel p x
      (Over.mk ((⊤ : a.obj.obj.base.left.Opens).ι ≫ a.obj.obj.base.hom)) (0 : Fin n → ℕ)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ fun i ↦ (isZero_thickeningSheaf_zero _).eq_of_src _ _
  exact ⟨h0.iso h1⟩

/-- The partition `(m, 0, …, 0)` is dominant, `∈ P^{++}_{n+1,m}` (weakly decreasing).
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
theorem single_mem_partitionTypes (n m : ℕ) :
    (Pi.single (0 : Fin (n + 1)) m : Fin (n + 1) → ℕ) ∈ partitionTypes (n + 1) m := by
  refine ⟨fun i j hij ↦ ?_, by
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]⟩
  by_cases hj : j = 0
  · subst hj
    obtain rfl := Fin.le_zero_iff.mp hij
    exact le_rfl
  · rw [Pi.single_apply, if_neg hj]
    exact Nat.zero_le _

/-- A point `(T, M)` of `Coh_{n+1,m}(x)` lies in the stratum of `(m, 0, …, 0)` iff `M` is
locally on `T` isomorphic to `O/O(-m x̃)`: every `t` has an open `V ∋ t` with
`M|_{X_x ×_{k_x} V} ≅ O/O(-m x̃_V)`.
Catalogue: rt-con-stratification-coh-n-m-partition-type. -/
theorem stratum_single_iff {X S : Scheme.{u}} (p : X ⟶ S) (x : X) (n m : ℕ)
    (h : (Pi.single (0 : Fin (n + 1)) m : Fin (n + 1) → ℕ) ∈ partitionTypes (n + 1) m)
    (a : LocalStack p x (n + 1) m) :
    LocalStack.stratum p x ⟨_, h⟩ a ↔ ∀ t, ∃ V : a.obj.obj.base.left.Opens, t ∈ V ∧
      Nonempty ((Scheme.Modules.pullback ((Over.pullback (atPoint p x)).map
        (Over.homMk (U := Over.mk (V.ι ≫ a.obj.obj.base.hom)) (V := a.obj.obj.base) V.ι
          rfl)).left).obj a.obj.obj.fiber ≅
        (pointSectionAt p x (Over.mk (V.ι ≫ a.obj.obj.base.hom))).thickeningSheaf m) := by
  have e (T : Over (Spec (X.residueField x))) :
      partitionModel p x T (Pi.single (0 : Fin (n + 1)) m : Fin (n + 1) → ℕ) ≅
        (pointSectionAt p x T).thickeningSheaf m := by
    have := isIso_sigma_ι_of_isZero (fun i ↦ (pointSectionAt p x T).thickeningSheaf
      ((Pi.single (0 : Fin (n + 1)) m : Fin (n + 1) → ℕ) i))
      0 fun i hi ↦ by
        rw [Pi.single_eq_of_ne hi]
        exact isZero_thickeningSheaf_zero _
    exact (asIso (Sigma.ι _ 0)).symm ≪≫ eqToIso (by rw [Pi.single_eq_same])
  exact forall_congr' fun t ↦ exists_congr fun V ↦ and_congr_right'
    ⟨fun ⟨φ⟩ ↦ ⟨φ ≪≫ e _⟩, fun ⟨φ⟩ ↦ ⟨φ ≪≫ (e _).symm⟩⟩

end Local

end TorsionSheafSanity
