import Canon.ClassicalLanglands.DiagonalNeighbourhood
import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.KaehlerKernel
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Functions on the first neighbourhood of the diagonal

The functions on the first neighbourhood of the diagonal of a scheme with a coordinate have the basis
`1` and `ε` over the functions on the scheme, where `ε` is the difference of the two coordinates. This
stays true after any change of the base.

## Main results

* `ComplementaryLemmas.HiggsForms.bijective_pullback_functions`: a basis of the functions on a scheme over
  an affine one is a basis after any change of the base.
* `ComplementaryLemmas.HiggsForms.bijective_functions`: the basis for a scheme with a coordinate.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

noncomputable section

namespace ComplementaryLemmas.HiggsForms

/-- Two elements are a basis of an algebra `S` exactly when each element is a unique combination of
them. -/
theorem exists_basis {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ε : S}
    (hε : Function.Bijective fun ab : R × R => algebraMap R S ab.1 + algebraMap R S ab.2 * ε) :
    ∃ b : Module.Basis (Fin 2) R S, b 0 = 1 ∧ b 1 = ε := by
  let L : (Fin 2 → R) →ₗ[R] S := Fintype.linearCombination R ![1, ε]
  have h : L = (fun ab : R × R => algebraMap R S ab.1 + algebraMap R S ab.2 * ε) ∘
      finTwoArrowEquiv R := funext fun v => by
    simp [L, Fintype.linearCombination_apply, Algebra.smul_def]
  have hL : Function.Bijective L := by
    rw [h]
    exact hε.comp (finTwoArrowEquiv R).bijective
  refine ⟨.ofEquivFun (LinearEquiv.ofBijective L hL).symm, ?_, ?_⟩ <;>
    simp [L, Fintype.linearCombination_apply_single]

/-- If `1` and `ε` are a basis of an algebra, then they are a basis after a change of the base. -/
theorem bijective_of_isPushout {R S A B : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ A} {i : S ⟶ B}
    {j : A ⟶ B} (h : IsPushout f g i j) (ε : S)
    (hε : Function.Bijective fun ab : R × R => f ab.1 + f ab.2 * ε) :
    Function.Bijective fun ab : A × A => j ab.1 + j ab.2 * i ε := by
  algebraize [f.hom, g.hom, i.hom, j.hom, i.hom.comp f.hom]
  have : IsScalarTower R A B := .of_algebraMap_eq' <| congr($(h.1.1).hom)
  have : Algebra.IsPushout R A S B := (CommRingCat.isPushout_iff_isPushout.mp h).symm
  obtain ⟨b, h0, h1⟩ := exists_basis hε
  let c := (Algebra.IsPushout.out (R := R) (S := A) (R' := S) (S' := B)).basis b
  have hc : (fun ab : A × A => j ab.1 + j ab.2 * i ε) =
      c.equivFun.symm ∘ (finTwoArrowEquiv A).symm := funext fun ab => by
    simp [c, Module.Basis.equivFun_symm_apply, IsBaseChange.basis_apply, h0, h1, Algebra.smul_def]
    rfl
  rw [hc]
  exact c.equivFun.symm.bijective.comp (finTwoArrowEquiv A).symm.bijective

/-- Functions on the members of an open cover that agree on the overlaps come from functions on the
whole scheme. -/
theorem exists_glue {T : Scheme.{u}} (𝒰 : T.OpenCover) {n : Type u} (a : ∀ i, n → Γ(𝒰.X i, ⊤))
    (h : ∀ i j m, (pullback.fst (𝒰.f i) (𝒰.f j)).appTop (a i m) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop (a j m)) :
    ∃ b : n → Γ(T, ⊤), ∀ i m, (𝒰.f i).appTop (b m) = a i m := by
  let φ i := (AffineSpace.toSpecMvPolyIntEquiv n).symm (a i)
  have hφ i j : pullback.fst (𝒰.f i) (𝒰.f j) ≫ φ i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ φ j :=
    (AffineSpace.toSpecMvPolyIntEquiv n).injective (funext fun m => by
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, h])
  refine ⟨AffineSpace.toSpecMvPolyIntEquiv n (𝒰.glueMorphisms φ hφ), fun i m => ?_⟩
  rw [← AffineSpace.toSpecMvPolyIntEquiv_comp, 𝒰.ι_glueMorphisms, Equiv.apply_symm_apply]

/-- The combination `a + b e` on a scheme over `T`, after a further map. -/
theorem appTop_sum {T T' N N' : Scheme.{u}} {q : N ⟶ T} {q' : N' ⟶ T'} {g : T' ⟶ T} {w : N' ⟶ N}
    (h : q' ≫ g = w ≫ q) (e : Γ(N, ⊤)) (a b : Γ(T, ⊤)) :
    w.appTop (q.appTop a + q.appTop b * e) =
      q'.appTop (g.appTop a) + q'.appTop (g.appTop b) * w.appTop e := by
  have key (c : Γ(T, ⊤)) : w.appTop (q.appTop c) = q'.appTop (g.appTop c) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, h]
  rw [map_add, map_mul, key, key]

/-- If `1` and `ε` are a basis of the functions on `D` over those on `X`, then for each scheme `T`
over `X` they are a basis of the functions on the fibre product over those on `T`. -/
theorem bijective_pullback_functions {D X T N : Scheme.{u}} [IsAffine D] [IsAffine X]
    {q : N ⟶ T} {s : N ⟶ D} {t : T ⟶ X} {r : D ⟶ X} (h : IsPullback q s t r) (ε : Γ(D, ⊤))
    (hε : Function.Bijective fun ab : Γ(X, ⊤) × Γ(X, ⊤) => r.appTop ab.1 + r.appTop ab.2 * ε) :
    Function.Bijective fun ab : Γ(T, ⊤) × Γ(T, ⊤) =>
      q.appTop ab.1 + q.appTop ab.2 * s.appTop ε := by
  have hpull {T N : Scheme.{u}} {q : N ⟶ T} {s : N ⟶ D} {t : T ⟶ X} (h : IsPullback q s t r)
      {T' : Scheme.{u}} (g : T' ⟶ T) :
      IsPullback (pullback.snd q g) (pullback.fst q g ≫ s) (g ≫ t) r :=
    ((IsPullback.of_hasPullback q g).paste_horiz h.flip).flip
  have haff {T N : Scheme.{u}} [IsAffine T] {q : N ⟶ T} {s : N ⟶ D} {t : T ⟶ X}
      (h : IsPullback q s t r) : Function.Bijective fun ab : Γ(T, ⊤) × Γ(T, ⊤) =>
        q.appTop ab.1 + q.appTop ab.2 * s.appTop ε :=
    bijective_of_isPushout (isPushout_appTop_of_isPullback h).flip ε hε
  have hsum {T N : Scheme.{u}} (q : N ⟶ T) (s : N ⟶ D) {T' : Scheme.{u}} (g : T' ⟶ T)
      (a b : Γ(T, ⊤)) : (pullback.snd q g).appTop (g.appTop a) + (pullback.snd q g).appTop
        (g.appTop b) * (pullback.fst q g ≫ s).appTop ε =
          (pullback.fst q g).appTop (q.appTop a + q.appTop b * s.appTop ε) := by
    rw [appTop_sum pullback.condition.symm, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hinj {T N : Scheme.{u}} {q : N ⟶ T} {s : N ⟶ D} {t : T ⟶ X} (h : IsPullback q s t r) :
      Function.Injective fun ab : Γ(T, ⊤) × Γ(T, ⊤) =>
        q.appTop ab.1 + q.appTop ab.2 * s.appTop ε := by
    intro ab cd hab
    have key (i : T.affineCover.I₀) := (haff (hpull h (T.affineCover.f i))).1
      (a₁ := ((T.affineCover.f i).appTop ab.1, (T.affineCover.f i).appTop ab.2))
      (a₂ := ((T.affineCover.f i).appTop cd.1, (T.affineCover.f i).appTop cd.2))
      ((hsum q s _ _ _).trans ((congrArg _ hab).trans (hsum q s _ _ _).symm))
    exact Prod.ext (T.affineCover.ext_elem _ _ fun i => congrArg Prod.fst (key i))
      (T.affineCover.ext_elem _ _ fun i => congrArg Prod.snd (key i))
  refine ⟨hinj h, fun n => ?_⟩
  let 𝒰 := T.affineCover
  choose ab hab using fun i => (haff (hpull h (𝒰.f i))).2 ((pullback.fst q (𝒰.f i)).appTop n)
  have hloc (i : 𝒰.I₀) {V : Scheme.{u}} (v : V ⟶ 𝒰.X i) (g : V ⟶ T) (hg : v ≫ 𝒰.f i = g) :
      (pullback.snd q g).appTop (v.appTop (ab i).1) + (pullback.snd q g).appTop
        (v.appTop (ab i).2) * (pullback.fst q g ≫ s).appTop ε = (pullback.fst q g).appTop n := by
    let w : pullback q g ⟶ pullback q (𝒰.f i) :=
      pullback.lift (pullback.fst q g) (pullback.snd q g ≫ v) (by
        rw [Category.assoc, hg, pullback.condition])
    have h1 : w ≫ pullback.fst q (𝒰.f i) = pullback.fst q g := pullback.lift_fst _ _ _
    have h2 : pullback.snd q g ≫ v = w ≫ pullback.snd q (𝒰.f i) :=
      (pullback.lift_snd _ _ _).symm
    have h3 : (pullback.fst q g ≫ s).appTop ε =
        w.appTop ((pullback.fst q (𝒰.f i) ≫ s).appTop ε) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, reassoc_of% h1]
    rw [h3, ← appTop_sum h2]
    refine (congrArg w.appTop (hab i)).trans ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1]
  have hover (i j : 𝒰.I₀) := hinj (hpull h (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
    (a₁ := ((pullback.fst (𝒰.f i) (𝒰.f j)).appTop (ab i).1,
      (pullback.fst (𝒰.f i) (𝒰.f j)).appTop (ab i).2))
    (a₂ := ((pullback.snd (𝒰.f i) (𝒰.f j)).appTop (ab j).1,
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop (ab j).2))
    ((hloc i _ _ rfl).trans (hloc j _ _ pullback.condition.symm).symm)
  obtain ⟨a, ha⟩ := exists_glue 𝒰 (n := PUnit) (fun i _ => (ab i).1)
    fun i j _ => congrArg Prod.fst (hover i j)
  obtain ⟨b, hb⟩ := exists_glue 𝒰 (n := PUnit) (fun i _ => (ab i).2)
    fun i j _ => congrArg Prod.snd (hover i j)
  refine ⟨(a ⟨⟩, b ⟨⟩), Scheme.OpenCover.ext_elem _ _ (𝒰.pullback₁ q) fun (i : 𝒰.I₀) =>
    (hsum q s (𝒰.f i) _ _).symm.trans (Eq.trans ?_ (hab i))⟩
  rw [ha, hb]

section Parts

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The structure morphism of the affine scheme of an algebra. -/
abbrev str : Spec (.of A) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- The functions on the square of an affine scheme are the tensor square of its ring. -/
theorem exists_square : ∃ e : A ⊗[R] A →+* Γ(pullback (str R A) (str R A), ⊤),
    Function.Bijective e ∧
      (∀ a, e (a ⊗ₜ 1) = (pullback.fst (str R A) (str R A)).appTop
        ((Scheme.ΓSpecIso (.of A)).inv a)) ∧
      ∀ a, e (1 ⊗ₜ a) = (pullback.snd (str R A) (str R A)).appTop
        ((Scheme.ΓSpecIso (.of A)).inv a) := by
  have h : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R A))
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.fst (str R A) (str R A)).appTop)
      ((Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd (str R A) (str R A)).appTop) :=
    (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback (str R A) (str R A))).of_iso
      (Scheme.ΓSpecIso (.of R)) (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of A)) (Iso.refl _)
      (Scheme.ΓSpecIso_naturality _) (Scheme.ΓSpecIso_naturality _) (by simp) (by simp)
  have hT := CommRingCat.isPushout_tensorProduct R A A
  exact ⟨(hT.isoIsPushout _ _ h).hom.hom, ConcreteCategory.bijective_of_isIso _,
    ConcreteCategory.congr_hom (hT.inl_isoIsPushout_hom _ _ h),
    ConcreteCategory.congr_hom (hT.inr_isoIsPushout_hom _ _ h)⟩

open Scheme.diagonalNeighbourhood

/-- The functions on the first neighbourhood of the diagonal of an affine scheme are the quotient of
the tensor square of its ring by the square of the kernel of multiplication. -/
theorem exists_parts : ∃ (π : A ⊗[R] A →+* Γ(Scheme.diagonalNeighbourhood (str R A) 1, ⊤))
    (δ : Γ(Scheme.diagonalNeighbourhood (str R A) 1, ⊤) →+* A), Function.Surjective π ∧
      RingHom.ker π = KaehlerDifferential.ideal R A ^ 2 ∧
      (∀ x, δ (π x) = Algebra.TensorProduct.lmul' (S := A) R x) ∧
      (∀ a, π (a ⊗ₜ 1) = (fst (str R A) 1).appTop ((Scheme.ΓSpecIso (.of A)).inv a)) ∧
      ∀ a, π (1 ⊗ₜ a) = (snd (str R A) 1).appTop ((Scheme.ΓSpecIso (.of A)).inv a) := by
  obtain ⟨e, he, h1, h2⟩ := exists_square R A
  have hQ := isAffineOpen_top (pullback (str R A) (str R A))
  let d := (Scheme.ΓSpecIso (.of A)).hom.hom.comp (pullback.diagonal (str R A)).appTop.hom
  have hd (x : A ⊗[R] A) : d (e x) = Algebra.TensorProduct.lmul' (S := A) R x := by
    have key (g : Spec (.of A) ⟶ Spec (.of A)) (hg : g = 𝟙 _) (a : A) :
        (Scheme.ΓSpecIso (.of A)).hom (g.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) = a := by
      subst hg
      simp
    have hl (a : A) : d (e (a ⊗ₜ 1)) = a := by
      rw [h1]
      refine Eq.trans ?_ (key _ (pullback.diagonal_fst (str R A)) a)
      rw [Scheme.Hom.comp_appTop]
      rfl
    have hr (a : A) : d (e (1 ⊗ₜ a)) = a := by
      rw [h2]
      refine Eq.trans ?_ (key _ (pullback.diagonal_snd (str R A)) a)
      rw [Scheme.Hom.comp_appTop]
      rfl
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      rw [show a ⊗ₜ[R] b = a ⊗ₜ 1 * 1 ⊗ₜ b by simp, map_mul, map_mul, hl, hr]
      simp
  have hker : RingHom.ker (ι (str R A) 1).appTop.hom = RingHom.ker d ^ 2 := by
    have h3 : RingHom.ker d = RingHom.ker (pullback.diagonal (str R A)).appTop.hom :=
      Ideal.ext fun _ => map_eq_zero_iff (Scheme.ΓSpecIso (.of A)).hom.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).hom).1
    rw [h3]
    refine (Scheme.Hom.ker_apply (ι (str R A) 1) ⟨_, hQ⟩).symm.trans ?_
    rw [ker_ι, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply]
    rfl
  refine ⟨(ι (str R A) 1).appTop.hom.comp e,
    (Scheme.ΓSpecIso (.of A)).hom.hom.comp (diag (str R A) 1).appTop.hom,
    ((ι (str R A) 1).app_surjective _ hQ).comp he.2, ?_, fun x => ?_, fun a => ?_, fun a => ?_⟩
  · have h4 : (RingHom.ker d).comap e = KaehlerDifferential.ideal R A :=
      Ideal.ext fun x => by rw [Ideal.mem_comap, RingHom.mem_ker, hd]; rfl
    let E := RingEquiv.ofBijective e he
    rw [← RingHom.comap_ker, hker, ← h4]
    change (RingHom.ker d ^ 2).comap E = (RingHom.ker d).comap E ^ 2
    rw [← Ideal.map_symm, ← Ideal.map_symm, Ideal.map_pow]
  · rw [← hd]
    refine congrArg (Scheme.ΓSpecIso (.of A)).hom ?_
    rw [← diag_ι (str R A) 1, Scheme.Hom.comp_appTop]
    rfl
  · rw [RingHom.comp_apply, h1, fst, Scheme.Hom.comp_appTop]
    rfl
  · rw [RingHom.comp_apply, h2, snd, Scheme.Hom.comp_appTop]
    rfl

end Parts

open Scheme.diagonalNeighbourhood in
/-- If the differential of `x` is a basis of the differentials of an algebra, then `1` and the
difference `ε` of the two inverse images of `x` are a basis of the functions on the first
neighbourhood of the diagonal, and `ε` has square zero. -/
theorem bijective_functions (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (x : A)
    (e : Ω[A⁄R] ≃ₗ[A] A) (he : e.symm 1 = KaehlerDifferential.D R A x) :
    let ε := (snd (str R A) 1).appTop ((Scheme.ΓSpecIso (.of A)).inv x) -
      (fst (str R A) 1).appTop ((Scheme.ΓSpecIso (.of A)).inv x)
    IsAffine (Scheme.diagonalNeighbourhood (str R A) 1) ∧ ε * ε = 0 ∧
    Function.Bijective fun ab : Γ(Spec (.of A), ⊤) × Γ(Spec (.of A), ⊤) =>
      (fst (str R A) 1).appTop ab.1 + (fst (str R A) 1).appTop ab.2 * ε := by
  intro ε
  obtain ⟨π, δ, hs, hk, hδ, h1, h2⟩ := exists_parts R A
  obtain ⟨θ, hi, h0, hx, hmul, hsmul, hD⟩ := KaehlerDifferential.exists_kernelHom π hs hk δ hδ
  have hε : θ (KaehlerDifferential.D R A x) = ε := by rw [hD, h1, h2]
  refine ⟨isAffine_of_isAffineHom (ι (str R A) 1), ?_, ?_⟩
  · rw [← hε]
    exact hmul _ _ (h0 _) (h0 _)
  · let i := (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv
    have hδ' (a : A) : δ (π (a ⊗ₜ 1)) = a := by
      rw [hδ, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]
    have key (ab : A × A) : (fst (str R A) 1).appTop (i ab.1) +
        (fst (str R A) 1).appTop (i ab.2) * ε = π (ab.1 ⊗ₜ 1) + θ (e.symm ab.2) := by
      have h : e.symm ab.2 = ab.2 • KaehlerDifferential.D R A x := by
        rw [← he, ← map_smul, smul_eq_mul, mul_one]
      rw [h, hsmul, h1, h1, hε]
      rfl
    refine (Function.Bijective.of_comp_iff _ (i.bijective.prodMap i.bijective)).1
      ⟨fun ab cd h => ?_, fun t => ?_⟩
    · replace h := (key ab).symm.trans (h.trans (key cd))
      have h3 := congrArg δ h
      simp only [map_add, hδ', h0, add_zero] at h3
      refine Prod.ext h3 (e.symm.injective (hi ?_))
      simpa only [h3, add_right_inj] using h
    · obtain ⟨ω, hω⟩ := hx (t - π (δ t ⊗ₜ 1)) (by rw [map_sub, hδ', sub_self])
      refine ⟨(δ t, e ω), (key (δ t, e ω)).trans ?_⟩
      rw [e.symm_apply_apply, hω, add_sub_cancel]

/-- The affine line over `Spec k`. -/
abbrev line (k : Type u) [CommRing k] : Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
  str k (Polynomial k)

end ComplementaryLemmas.HiggsForms
