import Canon.AlgebraicGeometry.FormalGroup.LieAlgebra
import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.GroupTheory.Commutator.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped commutatorElement

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- A `U[ε]`-point `t` of a group scheme `G` lies in `Lie_G` iff its restriction along `ε ↦ 0` is
the identity point `U → S → G`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 4.1.
Catalogue: ht-def-lie-algebra-of-a-group-scheme. -/
theorem mem_groupLieAlgebra_iff (G : Over S) [GrpObj G] {U : Over S}
    (t : U ⊗ dualNumbers S ⟶ G) :
    t ∈ (groupLieAlgebra G).obj (op U) ↔ dualNumbersι U ≫ t = toUnit U ≫ η[G] := by
  change (∃ a : U ⟶ 𝟙_ (Over S), a ≫ η[G] = dualNumbersι U ≫ t) ↔ _
  exact ⟨fun ⟨a, ha⟩ => ha.symm.trans (by rw [toUnit_unique a (toUnit U)]),
    fun h => ⟨toUnit U, h.symm⟩⟩

/-- The trivial tangent vector `U[ε] → S → G` at the identity lies in `Lie_G`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 4.1.
Catalogue: ht-def-lie-algebra-of-a-group-scheme. -/
theorem toUnit_comp_one_mem_groupLieAlgebra (G : Over S) [GrpObj G] (U : Over S) :
    (toUnit (U ⊗ dualNumbers S) ≫ η[G] : U ⊗ dualNumbers S ⟶ G) ∈
      (groupLieAlgebra G).obj (op U) :=
  (mem_groupLieAlgebra_iff G _).2 (by rw [comp_toUnit_assoc])

/-- A homomorphism of group schemes `f : G → H` maps `Lie_G` into `Lie_H`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 4.1.
Catalogue: ht-def-lie-algebra-of-a-group-scheme. -/
theorem comp_mem_groupLieAlgebra {G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]
    {U : Over S} {t : U ⊗ dualNumbers S ⟶ G} (ht : t ∈ (groupLieAlgebra G).obj (op U)) :
    (t ≫ f : U ⊗ dualNumbers S ⟶ H) ∈ (groupLieAlgebra H).obj (op U) := by
  rw [mem_groupLieAlgebra_iff] at ht ⊢
  rw [reassoc_of% ht, IsMonHom.one_hom]

/-- For a commutative group scheme the bracket `[x, y]` maps to the identity along `ε ↦ ε₁ε₂`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
theorem LieBracket.bracket_spec_eq_one_of_isCommMonObj {G : Over S} [GrpObj G] [IsCommMonObj G]
    (B : LieBracket G) {U : Over S} (x y : (groupLieAlgebra G).obj (op U)) :
    U ◁ dualNumbersTensorMul S ≫ ((B.bracket x y).1 : U ⊗ dualNumbers S ⟶ G) =
      toUnit _ ≫ η[G] := by
  rw [B.bracket_spec, ← Hom.one_def]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

/-- For every group scheme, `[x, 0]` maps to the identity along `ε ↦ ε₁ε₂`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.2, part 3.
Catalogue: ht-def-lie-bracket. -/
theorem LieBracket.bracket_spec_zero_right {G : Over S} [GrpObj G] (B : LieBracket G)
    {U : Over S} (x : (groupLieAlgebra G).obj (op U)) :
    U ◁ dualNumbersTensorMul S ≫
        ((B.bracket x ⟨_, toUnit_comp_one_mem_groupLieAlgebra G U⟩).1 :
          U ⊗ dualNumbers S ⟶ G) = toUnit _ ≫ η[G] := by
  rw [B.bracket_spec]
  simp only [comp_toUnit_assoc]
  rw [← Hom.one_def, commutatorElement_one_right]

/-- The trivial group scheme `S → S` has `ω = 0`: the identity section `𝟙 S` has zero ideal.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 71, prose.
Catalogue: ht-con-sheaf-of-invariant-differentials-of-a-group-scheme. -/
theorem isZero_invariantDifferentials_tensorUnit :
    IsZero (invariantDifferentials (𝟙_ (Over S))) := by
  change IsZero ((Modules.pullback (𝟙 S)).obj (Hom.ker (𝟙 S)).idealModule)
  rw [Hom.ker_eq_bot_of_isIso]
  refine IsZero.of_iso ?_ ((Modules.pullbackId S).app _)
  have : Mono (SheafOfModules.unitToPushforwardObjUnit
      (IdealSheafData.subschemeι (⊥ : S.IdealSheafData)).toRingCatSheafHom).val :=
    PresheafOfModules.mono_of_injective (f := _) fun X =>
      (ConcreteCategory.bijective_of_isIso
        ((IdealSheafData.subschemeι (⊥ : S.IdealSheafData)).app X.unop)).1
  have : Mono (SheafOfModules.unitToPushforwardObjUnit
      (IdealSheafData.subschemeι (⊥ : S.IdealSheafData)).toRingCatSheafHom) :=
    (SheafOfModules.forget _).mono_of_mono_map this
  exact isZero_kernel_of_mono (SheafOfModules.unitToPushforwardObjUnit
    (IdealSheafData.subschemeι (⊥ : S.IdealSheafData)).toRingCatSheafHom)

/-- Over the empty open `lie_{G/S}` has exactly one section (`∅[ε] = ∅`).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.7.
Catalogue: ht-def-lie-g-s-the-sheaf-of-invariant-derivations-of-a-group-scheme. -/
theorem nonempty_unique_invariantDerivations_bot (G : Over S) [GrpObj G] :
    Nonempty (Unique ((invariantDerivations G).obj (op ⊥))) := by
  have hE : IsEmpty (S.restrictFunctor.obj ⊥).left :=
    ⟨fun x => by simpa only [TopologicalSpace.Opens.mem_bot] using x.2⟩
  have : IsEmpty (S.restrictFunctor.obj ⊥ ⊗ dualNumbers S).left :=
    ⟨fun x => hE.false (pullback.fst (S.restrictFunctor.obj ⊥).hom (dualNumbers S).hom x)⟩
  exact ⟨{ default := ⟨_, toUnit_comp_one_mem_groupLieAlgebra G _⟩
           uniq := fun _ => Subtype.ext (Over.OverMorphism.ext
             ((isInitialOfIsEmpty (X := (S.restrictFunctor.obj ⊥ ⊗ dualNumbers S).left)).hom_ext
               _ _)) }⟩

/-- For the trivial group scheme `S → S`, `lie_{G/S}` has exactly one section over every open `W`:
a `W[ε]`-point of `S` over `S` is unique.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.7.
Catalogue: ht-def-lie-g-s-the-sheaf-of-invariant-derivations-of-a-group-scheme. -/
theorem nonempty_unique_invariantDerivations_tensorUnit (W : S.Opens) :
    Nonempty (Unique ((invariantDerivations (𝟙_ (Over S))).obj (op W))) :=
  ⟨{ default := ⟨_, toUnit_comp_one_mem_groupLieAlgebra (𝟙_ (Over S)) _⟩
     uniq := fun _ => Subtype.ext (toUnit_unique _ _) }⟩

/-- A `U[ε]`-point `t` of a formal group lies in `Lie_G` iff `t|_{ε = 0} = 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.3, final
paragraph.
Catalogue: ht-def-lie-algebra-of-a-formal-group. -/
theorem FormalGroup.mem_lieAlgebra_iff (G : S.FormalGroup) {U : Over S}
    (t : G.sheaf.obj.obj (op (U ⊗ dualNumbers S))) :
    t ∈ G.lieAlgebra.obj (op U) ↔ G.sheaf.obj.map (dualNumbersι U).op t = 0 := by
  change (∃ _ : U ⟶ Over.mk (𝟙 S), (0 : G.sheaf.obj.obj (op U)) = _) ↔ _
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨Over.homMk U.hom, h.symm⟩⟩

/-- `0 ∈ Lie_G(U)` for a formal group.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.3, final
paragraph.
Catalogue: ht-def-lie-algebra-of-a-formal-group. -/
theorem FormalGroup.zero_mem_lieAlgebra (G : S.FormalGroup) (U : Over S) :
    (0 : G.sheaf.obj.obj (op (U ⊗ dualNumbers S))) ∈ G.lieAlgebra.obj (op U) :=
  (G.mem_lieAlgebra_iff _).2 (map_zero _)

/-- `Lie_G(U)` of a formal group is closed under addition.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.3, final
paragraph.
Catalogue: ht-def-lie-algebra-of-a-formal-group. -/
theorem FormalGroup.add_mem_lieAlgebra (G : S.FormalGroup) {U : Over S}
    {t t' : G.sheaf.obj.obj (op (U ⊗ dualNumbers S))} (ht : t ∈ G.lieAlgebra.obj (op U))
    (ht' : t' ∈ G.lieAlgebra.obj (op U)) : t + t' ∈ G.lieAlgebra.obj (op U) :=
  (G.mem_lieAlgebra_iff _).2 (by
    rw [map_add, (G.mem_lieAlgebra_iff _).1 ht, (G.mem_lieAlgebra_iff _).1 ht', add_zero])

namespace DualSum

/-- `ℤ[ε]` in universe `u`. -/
private abbrev dualRing : CommRingCat.{u} := CommRingCat.of (DualNumber (ULift.{u} ℤ))

/-- `ε` on `Spec ℤ[ε]`. -/
private noncomputable def epsΓ : Γ(Spec dualRing.{u}, ⊤) :=
  (Scheme.ΓSpecIso dualRing).inv DualNumber.eps

private theorem ulift_ringHom_ext {R : Type*} [Ring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  have h := RingHom.ext_int (f.comp ULift.ringEquiv.symm.toRingHom)
    (g.comp ULift.ringEquiv.symm.toRingHom)
  ext x
  exact congrArg (fun φ : ℤ →+* R => φ x.down) h

private theorem specZ_hom_ext {B : CommRingCat.{u}}
    (f g : Γ(Spec (CommRingCat.of (ULift.{u} ℤ)), ⊤) ⟶ B) : f = g := by
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ))).inv]
  ext1
  exact ulift_ringHom_ext _ _

/-- `ℤ[ε] → A[ε]`. -/
private noncomputable def dualMap (A : Type u) [CommRing A] :
    DualNumber (ULift.{u} ℤ) →+* DualNumber A :=
  letI : Algebra (ULift.{u} ℤ) (DualNumber A) :=
    RingHom.toAlgebra' ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) fun _ _ =>
      Commute.all _ _
  (DualNumber.lift ⟨(Algebra.ofId _ _, DualNumber.eps), DualNumber.eps_mul_eps,
    fun _ => Commute.all _ _⟩).toRingHom

private theorem dualMap_eps (A : Type u) [CommRing A] :
    dualMap A DualNumber.eps = DualNumber.eps := by
  simp only [dualMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, DualNumber.lift_apply_eps]

/-- Over an affine `V`, `a + bε = 0` on `V ×_ℤ Spec ℤ[ε]` forces `a = b = 0`. -/
private theorem injective_of_isPullback {W V : Scheme.{u}} [IsAffine V] (fst : W ⟶ V)
    (snd : W ⟶ Spec dualRing)
    (h : IsPullback fst snd (specULiftZIsTerminal.from V) (specULiftZIsTerminal.from _)) :
    Function.Injective (fun ab : Γ(V, ⊤) × Γ(V, ⊤) =>
      fst.appTop ab.1 + fst.appTop ab.2 * snd.appTop epsΓ) := by
  have hpo := isPushout_appTop_of_isPullback h
  let inl' : Γ(V, ⊤) ⟶ CommRingCat.of (DualNumber Γ(V, ⊤)) :=
    CommRingCat.ofHom (TrivSqZeroExt.inlHom _ _)
  let inr' : Γ(Spec dualRing, ⊤) ⟶ CommRingCat.of (DualNumber Γ(V, ⊤)) :=
    (Scheme.ΓSpecIso dualRing).hom ≫ CommRingCat.ofHom (dualMap _)
  let ψ := hpo.desc inl' inr' (specZ_hom_ext _ _)
  have hψl : ∀ a, ψ.hom (fst.appTop a) = TrivSqZeroExt.inl a := fun a =>
    congrArg (fun φ => φ.hom a) (hpo.inl_desc inl' inr' (specZ_hom_ext _ _))
  have hψe : ψ.hom (snd.appTop epsΓ) = DualNumber.eps := by
    have := congrArg (fun φ => φ.hom epsΓ) (hpo.inr_desc inl' inr' (specZ_hom_ext _ _))
    refine this.trans ?_
    simp only [CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, epsΓ, RingHom.coe_comp,
      Function.comp_apply, Iso.inv_hom_id_apply, dualMap_eps, inr']
  intro ab cd hab
  have h1 := congrArg ψ.hom hab
  simp only [map_add, map_mul, hψl, hψe] at h1
  have h2 := congrArg TrivSqZeroExt.fst h1
  have h3 := congrArg TrivSqZeroExt.snd h1
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul,
    DualNumber.fst_eps, mul_zero, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_mul, DualNumber.snd_eps, smul_eq_mul, _root_.mul_one, MulOpposite.op_zero,
    smul_zero, zero_add] at h2 h3
  exact Prod.ext h2 h3

private theorem res_res {Y : Scheme.{u}} {A B C : Y.Opens} (i : op A ⟶ op B) (j : op B ⟶ op C)
    (k : op A ⟶ op C) (x : Γ(Y, A)) :
    Y.presheaf.map j (Y.presheaf.map i x) = Y.presheaf.map k x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem eq_of_affine {X : Scheme.{u}} {W : X.Opens} {s t : Γ(X, W)}
    (h : ∀ V : X.affineOpens, ∀ hV : (V : X.Opens) ≤ W,
      X.presheaf.map (homOfLE hV).op s = X.presheaf.map (homOfLE hV).op t) : s = t := by
  refine TopCat.Presheaf.section_ext X.sheaf W s t fun x hx => ?_
  obtain ⟨V, hV, hxV, hVW⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_affineOpens X)) hx
  have h1 := X.presheaf.germ_res_apply (homOfLE hVW) x hxV s
  have h2 := X.presheaf.germ_res_apply (homOfLE hVW) x hxV t
  change X.presheaf.germ W x hx s = X.presheaf.germ W x hx t
  rw [← h1, ← h2, h ⟨V, hV⟩ hVW]

variable {X P : Scheme.{u}} (p : P ⟶ X) (r : P ⟶ Spec dualRing.{u})

/-- `(a, b) ↦ p^*a + p^*b · ε` over an open `W` of `X`. -/
private noncomputable def dualSum (W : X.Opens) (ab : Γ(X, W) × Γ(X, W)) : Γ(P, p ⁻¹ᵁ W) :=
  p.app W ab.1 + p.app W ab.2 * P.presheaf.map (homOfLE le_top).op (r.appTop epsΓ)

private theorem dualSum_res {W W' : X.Opens} (h : W' ≤ W) (ab : Γ(X, W) × Γ(X, W)) :
    dualSum p r W' (X.presheaf.map (homOfLE h).op ab.1, X.presheaf.map (homOfLE h).op ab.2) =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map (homOfLE h)).op
        (dualSum p r W ab) := by
  have hn : ∀ c : Γ(X, W), p.app W' (X.presheaf.map (homOfLE h).op c) =
      P.presheaf.map ((TopologicalSpace.Opens.map p.base).map (homOfLE h)).op (p.app W c) :=
    fun c => congrArg (fun φ => φ.hom c) (p.naturality (homOfLE h).op)
  simp only [dualSum, map_add, map_mul, hn]
  congr 2
  exact (res_res _ _ _ _).symm

private theorem dualSum_top (ab : Γ(X, ⊤) × Γ(X, ⊤)) :
    dualSum p r ⊤ ab = p.appTop ab.1 + p.appTop ab.2 * r.appTop epsΓ := by
  simp only [dualSum]
  congr 2
  exact congrArg (fun φ => φ.hom (r.appTop epsΓ)) (P.presheaf.map_id (op ⊤))

variable {p r}

private theorem dualSum_injective_affine
    (hpb : IsPullback p r (specULiftZIsTerminal.from X) (specULiftZIsTerminal.from _))
    (V : X.affineOpens) : Function.Injective (dualSum p r V) := by
  have hV : IsPullback (p ∣_ V) ((p ⁻¹ᵁ V).ι ≫ r) (specULiftZIsTerminal.from (V : X.Opens))
      (specULiftZIsTerminal.from _) := by
    have := ((isPullback_morphismRestrict p V).flip.paste_horiz hpb.flip).flip
    rwa [show (V : X.Opens).ι ≫ specULiftZIsTerminal.from X = specULiftZIsTerminal.from _ from
      specULiftZIsTerminal.hom_ext _ _] at this
  have : IsAffine (V : X.Opens) := V.2
  have hb := injective_of_isPullback _ _ hV
  let g := P.presheaf.map (eqToHom (image_morphismRestrict_preimage p V ⊤)).op
  have e1 : ∀ c : Γ(X, (V : X.Opens).ι ''ᵁ ⊤), (p ∣_ V).appTop c = g (p.app _ c) := fun c =>
    congrArg (fun φ => φ.hom c) (morphismRestrict_appTop p V)
  have e2 : ((p ⁻¹ᵁ V).ι ≫ r).appTop epsΓ =
      g (P.presheaf.map (homOfLE le_top).op (r.appTop epsΓ)) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Opens.ι_appTop]
    simp only [g]
    exact (res_res _ _ _ _).symm
  have hfun : (g ∘ dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) = fun ab =>
      (p ∣_ V).appTop ab.1 + (p ∣_ V).appTop ab.2 * ((p ⁻¹ᵁ V).ι ≫ r).appTop epsΓ := by
    funext ab
    simp only [Function.comp_apply, dualSum, map_add, map_mul, e1, e2]
    rfl
  have hb' : Function.Injective (g ∘ dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) := by
    rw [hfun]
    exact hb
  have hb'' : Function.Injective (dualSum p r ((V : X.Opens).ι ''ᵁ ⊤)) :=
    Function.Injective.of_comp hb'
  rwa [Scheme.Opens.ι_image_top] at hb''

private theorem dualSum_injective
    (hpb : IsPullback p r (specULiftZIsTerminal.from X) (specULiftZIsTerminal.from _))
    (W : X.Opens) : Function.Injective (dualSum p r W) := by
  intro x y hxy
  have key : ∀ V : X.affineOpens, ∀ h : (V : X.Opens) ≤ W,
      (X.presheaf.map (homOfLE h).op x.1, X.presheaf.map (homOfLE h).op x.2) =
        (X.presheaf.map (homOfLE h).op y.1, X.presheaf.map (homOfLE h).op y.2) := fun V h =>
    (dualSum_injective_affine hpb V) (by rw [dualSum_res, dualSum_res, hxy])
  exact Prod.ext (eq_of_affine fun V h => congrArg Prod.fst (key V h))
    (eq_of_affine fun V h => congrArg Prod.snd (key V h))

private theorem isPullback_dualNumbers {S : Scheme.{u}} (U : Over S) :
    IsPullback (fst U (dualNumbers S)).left ((snd U (dualNumbers S)).left ≫ prod.snd)
      (specULiftZIsTerminal.from U.left) (specULiftZIsTerminal.from (Spec dualRing)) := by
  have h1 : IsPullback (pullback.snd U.hom (dualNumbers S).hom)
      (pullback.fst U.hom (dualNumbers S).hom) (prod.fst : S ⨯ Spec dualRing ⟶ S) U.hom :=
    (IsPullback.of_hasPullback U.hom (dualNumbers S).hom).flip
  have h2 : IsPullback (prod.snd : S ⨯ Spec dualRing ⟶ _) prod.fst
      (specULiftZIsTerminal.from (Spec dualRing)) (specULiftZIsTerminal.from S) :=
    (IsPullback.of_is_product' (prodIsProd _ _) specULiftZIsTerminal).flip
  have := (h1.paste_horiz h2).flip
  rwa [show U.hom ≫ specULiftZIsTerminal.from S = specULiftZIsTerminal.from U.left from
    specULiftZIsTerminal.hom_ext _ _] at this

end DualSum

/-- `b ↦ bε`, `Γ(U) → Γ(U[ε])`, is injective. -/
private theorem eq_zero_of_mul_dualNumbersEps {S : Scheme.{u}} {U : Over S} {b : Γ(U.left, ⊤)}
    (h : (fst U (dualNumbers S)).left.appTop b * dualNumbersEps U = 0) : b = 0 := by
  have hε : dualNumbersEps U = ((snd U (dualNumbers S)).left ≫ prod.snd).appTop DualSum.epsΓ :=
    congrArg (fun φ => φ.hom DualSum.epsΓ)
      (Scheme.Hom.comp_appTop (snd U (dualNumbers S)).left prod.snd).symm
  have := DualSum.dualSum_injective (DualSum.isPullback_dualNumbers U) ⊤
    (a₁ := (0, b)) (a₂ := (0, 0))
    (by
      rw [DualSum.dualSum_top, DualSum.dualSum_top, ← hε]
      simp only [map_zero, zero_add, zero_mul, add_zero]
      exact h)
  exact congrArg Prod.snd this

/-- `ε² = 0` on `U[ε]`. -/
private theorem dualNumbersEps_mul_self (U : Over S) : dualNumbersEps U * dualNumbersEps U = 0 := by
  rw [dualNumbersEps, ← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]

/-- The coordinate of `λ_x(a)` vanishes only for `a = 0`: `x(λ_x(a)) = aε` and
`Γ(U[ε]) = Γ(U) ⊕ Γ(U)ε`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.4.
Catalogue: ht-con-a-coordinate-on-a-formal-group-determines-an-isomorphism-ga. -/
theorem FormalGroup.LieIsoOfCoordinate.eq_zero_of_coord_eq_zero {G : S.FormalGroup}
    {x : G.FunctionOver (Over.mk (𝟙 S))} {hx : G.IsCoordinate x} (L : G.LieIsoOfCoordinate x hx)
    {U : Over S} (a : (additiveGroupOver S).obj (op U))
    (p : (⨆ n, G.nbhd n).toFunctor.obj (op (U ⊗ dualNumbers S)))
    (hp : p.1 = (L.iso.hom.app (op U) a).1) (h : x.app _ (p, toUnit _) = 0) : a = 0 :=
  eq_zero_of_mul_dualNumbersEps ((L.coord a p hp).symm.trans h)

/-- The coordinates of points over `λ_x(a)` and `λ_x(b)` multiply to `0`, since `ε² = 0`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 4.4.
Catalogue: ht-con-a-coordinate-on-a-formal-group-determines-an-isomorphism-ga. -/
theorem FormalGroup.LieIsoOfCoordinate.coord_mul_coord {G : S.FormalGroup}
    {x : G.FunctionOver (Over.mk (𝟙 S))} {hx : G.IsCoordinate x} (L : G.LieIsoOfCoordinate x hx)
    {U : Over S} (a b : (additiveGroupOver S).obj (op U))
    (p q : (⨆ n, G.nbhd n).toFunctor.obj (op (U ⊗ dualNumbers S)))
    (hp : p.1 = (L.iso.hom.app (op U) a).1) (hq : q.1 = (L.iso.hom.app (op U) b).1) :
    x.app _ (p, toUnit _) * x.app _ (q, toUnit _) = 0 := by
  rw [L.coord a p hp, L.coord b q hq, _root_.mul_mul_mul_comm, dualNumbersEps_mul_self,
    mul_zero]

namespace SplitConormal

variable {X : Scheme.{0}}

variable (X) in
/-- `O_X`. -/
private noncomputable abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- Multiplication by a global function `r` on `O_X`. -/
private noncomputable def mulSection (r : Γ(X, ⊤)) : unitMod X ⟶ unitMod X :=
  (SheafOfModules.unitHomEquiv _).symm
    ⟨fun U => (X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r : Γ(X, U.unop)), fun {U V} f => by
      change X.presheaf.map f (X.presheaf.map _ r) = _
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl⟩

private theorem mulSection_app (r : Γ(X, ⊤)) (U : X.Opensᵒᵖ) (y : Γ(X, U.unop)) :
    (mulSection r).val.app U y = y * X.presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op r := by
  have h1 := SheafOfModules.unitHomEquiv_apply_coe _ (mulSection r) U
  erw [mulSection, Equiv.apply_symm_apply] at h1
  have h2 := ((mulSection r).val.app U).hom.map_smul y (1 : Γ(X, U.unop))
  refine (congrArg _ (_root_.mul_one y).symm).trans (h2.trans ?_)
  erw [← h1]
  rfl

private theorem res_top_top (r : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op r = r := by
  rw [show (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.id_apply]

private theorem unit_hom_ext {M : X.Modules} {f g : unitMod X ⟶ M}
    (h : f.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) =
      g.val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  ext U
  rw [← (M.unitHomEquiv f).property (homOfLE le_top).op,
    ← (M.unitHomEquiv g).property (homOfLE le_top).op]
  exact congrArg _ h

private theorem mulSection_comp_eq_zero {Y : Scheme.{0}} (f : Y ⟶ X) (r : Γ(X, ⊤))
    (hr : f.appTop r = 0) {M : Y.Modules}
    (g : unitMod X ⟶ (Scheme.Modules.pushforward f).obj M) :
    mulSection r ≫ g = 0 := by
  apply unit_hom_ext
  change g.val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, _root_.one_mul, res_top_top]
  have h2 := (g.val.app (op ⊤)).hom.map_smul r (1 : Γ(X, ⊤))
  refine (congrArg _ (_root_.mul_one r).symm).trans (h2.trans ?_)
  have hr' : f.app ⊤ r = 0 := hr
  change f.app ⊤ r • _ = (0 : Γ(M, f ⁻¹ᵁ ⊤))
  rw [hr']
  exact zero_smul _ _

private theorem mulSection_comp_mulSection (r s : Γ(X, ⊤)) (h : s * r = 0) :
    mulSection r ≫ mulSection s = 0 := by
  apply unit_hom_ext
  change (mulSection s).val.app (op ⊤) ((mulSection r).val.app (op ⊤) (1 : Γ(X, ⊤))) = 0
  rw [mulSection_app, mulSection_app, res_top_top, res_top_top, _root_.one_mul, mul_comm, h]
  rfl

private theorem subschemeι_app_eq_zero_iff {Y : Scheme.{0}} (A : Y.IdealSheafData) (U : Y.Opens)
    (x : Γ(Y, U)) : A.subschemeι.app U x = 0 ↔ ∀ (V : Y.affineOpens) (h : (V : Y.Opens) ≤ U),
      Y.presheaf.map (homOfLE h).op x ∈ A.ideal V := by
  have e : ∀ {V : Y.Opens} (h : V ≤ U), A.subschemeι.app V (Y.presheaf.map (homOfLE h).op x) =
      A.subscheme.presheaf.map (homOfLE (A.subschemeι.preimage_mono h)).op
        (A.subschemeι.app U x) := fun h => by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  refine ⟨fun hx V h => by rw [← A.ker_subschemeι_app V, RingHom.mem_ker, e, hx, map_zero],
    fun hx => TopCat.Presheaf.section_ext A.subscheme.sheaf _ _ _ fun z hz => ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
  replace hVU : V ≤ U := hVU
  have h0 : A.subschemeι.app V (Y.presheaf.map (homOfLE hVU).op x) = 0 := by
    rw [← RingHom.mem_ker, A.ker_subschemeι_app ⟨V, hV⟩]; exact hx ⟨V, hV⟩ hVU
  rw [e] at h0
  change A.subscheme.presheaf.germ _ z hz _ = A.subscheme.presheaf.germ _ z hz 0
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (A.subschemeι.preimage_mono hVU)) z hzV, h0]
  simp only [map_zero]

variable {B T : Scheme.{0}} (i : B ⟶ T) (eps : Γ(T, ⊤))

private theorem opens_cases [Subsingleton T] (W : T.Opens) : W = ⊥ ∨ W = ⊤ := by
  rcases (W : Set T).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl (TopologicalSpace.Opens.ext (by rw [h, TopologicalSpace.Opens.coe_bot]))
  · refine Or.inr (TopologicalSpace.Opens.ext ?_)
    rw [TopologicalSpace.Opens.coe_top]
    exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx

private theorem subschemeι_appTop_eps [QuasiCompact i] (hi : i.appTop eps = 0) :
    i.ker.subschemeι.app ⊤ eps = 0 := by
  refine (subschemeι_app_eq_zero_iff _ ⊤ _).mpr fun V _ => ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← CommRingCat.comp_apply, Scheme.Hom.naturality,
    CommRingCat.comp_apply]
  erw [hi]
  exact map_zero _

/-- `O_T → ℐ`, `1 ↦ ε`. -/
private noncomputable def idealπ [QuasiCompact i] (hi : i.appTop eps = 0) :
    unitMod T ⟶ i.ker.idealModule :=
  kernel.lift _ (mulSection eps) (mulSection_comp_eq_zero i.ker.subschemeι _
    (subschemeι_appTop_eps i eps hi) _)

/-- `ℐ ⊆ O_T`. -/
private noncomputable abbrev idealι : i.ker.idealModule ⟶ unitMod T := kernel.ι _

private theorem idealπ_ι [QuasiCompact i] (hi : i.appTop eps = 0) :
    idealπ i eps hi ≫ idealι i = mulSection eps := kernel.lift_ι _ _ _

private theorem mulSection_comp_idealπ [QuasiCompact i] (hi : i.appTop eps = 0)
    (h2 : eps * eps = 0) : mulSection eps ≫ idealπ i eps hi = 0 := by
  have : Mono (idealι i) := inferInstanceAs (Mono (kernel.ι
    (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom)))
  rw [← cancel_mono (idealι i), Category.assoc, idealπ_ι, zero_comp]
  exact mulSection_comp_mulSection _ _ h2

private theorem app_top_eq_zero_of_subschemeι [IsAffine T] [QuasiCompact i] (x : Γ(T, ⊤))
    (h : i.ker.subschemeι.app ⊤ x = 0) : i.appTop x = 0 := by
  have := (subschemeι_app_eq_zero_iff _ ⊤ x).mp h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at this
  erw [res_top_top] at this
  exact this

private theorem epi_idealπ [IsAffine T] [Subsingleton T] [QuasiCompact i]
    (hi : i.appTop eps = 0) (hker : ∀ x, i.appTop x = 0 → ∃ c, x = eps * c) :
    Epi (idealπ i eps hi) := by
  have hsurj : ∀ W : T.Opensᵒᵖ, Function.Surjective
      (((SheafOfModules.forget _).map (idealπ i eps hi)).app W) := by
    intro W y
    have : Mono ((SheafOfModules.forget T.ringCatSheaf).map (kernel.ι
        (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom))) :=
      inferInstance
    have hinj := PresheafOfModules.injective_of_mono ((SheafOfModules.forget _).map (kernel.ι
      (SheafOfModules.unitToPushforwardObjUnit i.ker.subschemeι.toRingCatSheafHom))) W
    induction W using Opposite.rec with | op W => ?_
    rcases opens_cases W with rfl | rfl
    · exact ⟨0, hinj (Subsingleton.elim (α := Γ(T, ⊥)) _ _)⟩
    · let x : Γ(T, ⊤) := (idealι i).val.app (op ⊤) y
      have hx0 : i.ker.subschemeι.app ⊤ x = 0 := congrArg (fun g => g.val.app (op ⊤) y)
        (kernel.condition (SheafOfModules.unitToPushforwardObjUnit
          i.ker.subschemeι.toRingCatSheafHom))
      obtain ⟨c, hc⟩ := hker x (app_top_eq_zero_of_subschemeι i x hx0)
      refine ⟨c, hinj ?_⟩
      change (idealπ i eps hi ≫ idealι i).val.app (op ⊤) _ = x
      rw [idealπ_ι, mulSection_app]
      erw [res_top_top]
      rw [mul_comm]
      exact hc.symm
  have : Epi ((SheafOfModules.forget _).map (idealπ i eps hi)) :=
    PresheafOfModules.epi_of_surjective hsurj
  exact (SheafOfModules.forget _).epi_of_epi_map this

private theorem kernel_comp_eq_zero [Subsingleton T] [QuasiCompact i] (hi : i.appTop eps = 0)
    (hker : ∀ x, i.appTop x = 0 → ∃ c, x = eps * c)
    (hann : ∀ x, x * eps = 0 → i.appTop x = 0) {Z : T.Modules} (g : unitMod T ⟶ Z)
    (hg : mulSection eps ≫ g = 0) : kernel.ι (idealπ i eps hi) ≫ g = 0 := by
  apply SheafOfModules.hom_ext
  ext W z
  let c := (kernel.ι (idealπ i eps hi)).val.app W z
  have hc0 : (idealπ i eps hi).val.app W c = 0 := congrArg (fun h => h.val.app W z)
    (kernel.condition (idealπ i eps hi))
  have hc1 : (show Γ(T, W.unop) from c) *
      T.presheaf.map (homOfLE le_top : W.unop ⟶ ⊤).op eps = 0 := by
    refine (mulSection_app eps W c).symm.trans ?_
    refine (congrArg (fun h => h.val.app W c) (idealπ_ι i eps hi)).symm.trans ?_
    change (idealι i).val.app W ((idealπ i eps hi).val.app W c) = 0
    erw [hc0]
    exact map_zero _
  change g.val.app W c = 0
  induction W using Opposite.rec with | op W => ?_
  rcases opens_cases W with rfl | rfl
  · rw [Subsingleton.elim (α := Γ(T, ⊥)) c 0]
    exact map_zero _
  · erw [res_top_top] at hc1
    let c' : Γ(T, ⊤) := c
    change g.val.app (op ⊤) c' = 0
    change c' * eps = 0 at hc1
    obtain ⟨d, hd⟩ := hker c' (hann c' hc1)
    have hcd : c' = (mulSection eps).val.app (op ⊤) d := by
      rw [mulSection_app]
      erw [res_top_top]
      rw [mul_comm]
      exact hd
    rw [hcd]
    change (mulSection eps ≫ g).val.app (op ⊤) _ = 0
    rw [hg]
    rfl

/-- `ℐ = coker(ε : O_T → O_T)`. -/
private noncomputable def idealIsColimit [IsAffine T] [Subsingleton T] [QuasiCompact i]
    (hi : i.appTop eps = 0) (h2 : eps * eps = 0)
    (hker : ∀ x, i.appTop x = 0 → ∃ c, x = eps * c)
    (hann : ∀ x, x * eps = 0 → i.appTop x = 0) :
    IsColimit (CokernelCofork.ofπ (idealπ i eps hi) (mulSection_comp_idealπ i eps hi h2)) :=
  haveI := epi_idealπ i eps hi hker
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => Abelian.epiDesc (idealπ i eps hi) g (kernel_comp_eq_zero i eps hi hker hann g hg))
    (fun g hg => Abelian.comp_epiDesc _ _ _)
    (fun g hg m hm => by rw [← cancel_epi (idealπ i eps hi), hm, Abelian.comp_epiDesc])

private theorem pullback_map_mulSection (hi : i.appTop eps = 0) :
    (Scheme.Modules.pullback i).map (mulSection eps) = 0 := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Functor.map_zero, comp_zero]
  exact mulSection_comp_eq_zero i _ hi _

private theorem final_opensMap [Subsingleton T] : (TopologicalSpace.Opens.map i.base).Final := by
  have ho : IsOpenMap i.base := fun U _ => by
    rcases (i.base '' U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isOpen_empty
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  exact Functor.final_of_adjunction ho.adjunction

/-- `i^* O_T → O_B`, adjoint to `O_T → i_* O_B`. -/
private noncomputable def pullbackUnitToUnit :
    (Scheme.Modules.pullback i).obj (unitMod T) ⟶ unitMod B :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom)

private theorem isIso_pullbackUnitToUnit [Subsingleton T] : IsIso (pullbackUnitToUnit i) := by
  have := final_opensMap i
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).bijective.of_comp_iff']
  refine ((SheafOfModules.unitHomEquiv
    ((Scheme.Modules.pushforward i).obj M)).bijective.of_comp_iff' _).mp ?_
  have key : (SheafOfModules.unitHomEquiv ((Scheme.Modules.pushforward i).obj M)) ∘
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _) ∘
        (fun x => pullbackUnitToUnit i ≫ x) =
      (SheafOfModules.pushforwardSections i.toRingCatSheafHom) ∘
        (SheafOfModules.unitHomEquiv M) := by
    funext f
    refine Eq.trans ?_
      (SheafOfModules.pushforwardSections_unitHomEquiv i.toRingCatSheafHom f).symm
    refine congrArg (SheafOfModules.unitHomEquiv _) (((Scheme.Modules.pullbackPushforwardAdjunction
      i).homEquiv_naturality_right _ _).trans ?_)
    exact congrArg (fun g => g ≫ (Scheme.Modules.pushforward i).map f)
      (Equiv.apply_symm_apply _ _)
  have hb := (SheafOfModules.bijective_pushforwardSections i.toRingCatSheafHom M).comp
    (SheafOfModules.unitHomEquiv M).bijective
  rw [← key] at hb
  exact hb

/-- `ω_i ≅ O_B` for such a section. -/
private theorem nonempty_conormalSheaf_iso_unit [IsAffine T] [Subsingleton T] [QuasiCompact i]
    (hi : i.appTop eps = 0) (h2 : eps * eps = 0)
    (hker : ∀ x, i.appTop x = 0 → ∃ c, x = eps * c)
    (hann : ∀ x, x * eps = 0 → i.appTop x = 0) :
    Nonempty (i.conormalSheaf ≅ unitMod B) :=
  ⟨(@asIso _ _ _ _ ((Scheme.Modules.pullback i).map (idealπ i eps hi))
    (CokernelCofork.IsColimit.isIso_π _
      (CokernelCofork.mapIsColimit _ (idealIsColimit i eps hi h2 hker hann)
        (Scheme.Modules.pullback i))
      (pullback_map_mulSection i eps hi))).symm ≪≫
    @asIso _ _ _ _ (pullbackUnitToUnit i) (isIso_pullbackUnitToUnit i)⟩

end SplitConormal

/-- `Γ(S)[X]/(X²) = Γ(S) ⊕ Γ(S)X`. -/
private theorem exists_eq_of_add_root_mul {K : Type} [CommRing K]
    (a : AdjoinRoot (Polynomial.X ^ (2 ^ 1) : Polynomial K)) :
    ∃ c b, a = AdjoinRoot.of _ c + AdjoinRoot.root _ * b := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2
    (show (p - Polynomial.C (p.coeff 0)).coeff 0 = 0 by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self])
  refine ⟨p.coeff 0, AdjoinRoot.mk _ q, ?_⟩
  rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_mul, ← hq, ← map_add, add_sub_cancel]

private theorem root_mul_root {K : Type} [CommRing K] :
    AdjoinRoot.root (Polynomial.X ^ (2 ^ 1) : Polynomial K) * AdjoinRoot.root _ = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_mul, ← pow_two]
  exact AdjoinRoot.mk_self

private theorem eq_zero_of_of_mul_root {K : Type} [CommRing K] {c : K}
    (h : AdjoinRoot.of (Polynomial.X ^ (2 ^ 1) : Polynomial K) c * AdjoinRoot.root _ = 0) :
    c = 0 := by
  rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_mul, AdjoinRoot.mk_eq_zero, pow_one,
    Polynomial.X_pow_dvd_iff] at h
  have := h 1 one_lt_two
  rwa [Polynomial.coeff_C_mul_X, if_pos rfl] at this

set_option backward.isDefEq.respectTransparency false in
/-- `ω` of `α₂ = Spec_S O_S[X]/(X²)` over a field `k` of characteristic `2` is free of rank one:
`ω_{α₂} ≅ O_{Spec k}` (the ideal of the identity section is `(X)`, with `X² = 0` and annihilator
`(X)`, so `e^*(X) ≅ e^*O`). In particular `ω_{α₂} ≠ 0`, unlike `ω` of the trivial group.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 71, prose.
Catalogue: ht-con-sheaf-of-invariant-differentials-of-a-group-scheme. -/
theorem nonempty_invariantDifferentials_alpha_iso_unit (k : Type) [Field k]
    (hp : ((2 : ℕ) : Γ(Spec (.of k), ⊤)) = 0) :
    Nonempty (invariantDifferentials (GroupScheme.alpha (Spec (.of k)) 2 1 hp).X ≅
      SheafOfModules.unit (Spec (.of k)).ringCatSheaf) := by
  let P : Polynomial Γ(Spec (.of k), ⊤) := Polynomial.X ^ (2 ^ 1)
  let G := (GroupScheme.alpha (Spec (.of k)) 2 1 hp).X
  let fst : G.left ⟶ Spec (.of (AdjoinRoot P)) :=
    pullback.fst (Spec.map (GroupScheme.alphaCoordHom (Spec (.of k)) (2 ^ 1)))
      (Spec (.of k)).toSpecΓ
  have : IsIso (Spec (.of k)).toSpecΓ := IsAffine.affine
  have : IsIso fst := by dsimp only [fst]; infer_instance
  have : IsIso (𝟙_ (Over (Spec (.of k)))).hom := by change IsIso (𝟙 _); infer_instance
  have : IsAffine G.left := IsAffine.of_isIso fst
  have : IsAffine (𝟙_ (Over (Spec (.of k)))).left := by change IsAffine (Spec _); infer_instance
  let ψ : AdjoinRoot P →+* Γ(G.left, ⊤) := ((ΓSpecIso (.of (AdjoinRoot P))).inv ≫ fst.appTop).hom
  have hψ : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso _
  let i := η[G].left
  let eps : Γ(G.left, ⊤) := ψ (AdjoinRoot.root P)
  let bc := GroupScheme.baseChangeHomEquiv (GroupScheme.alphaCoordHom (Spec (.of k)) (2 ^ 1))
    (𝟙_ (Over (Spec (.of k)))) η[G]
  have h1 : (GroupScheme.alphaRepresentableBy (Spec (.of k)) 2 1 hp).homEquiv η[G] = 1 :=
    Equiv.apply_symm_apply _ _
  have hroot : bc.1.hom (AdjoinRoot.root P) = 0 :=
    congrArg (fun a => (Multiplicative.toAdd a).1) h1
  have hbc : ∀ a, bc.1.hom a = i.appTop (ψ a) := fun a => by
    change ((ΓSpecIso _).inv ≫ (i ≫ fst).appTop).hom a = _
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hbase : ∀ c, i.appTop (ψ (AdjoinRoot.of P c)) = (𝟙_ (Over (Spec (.of k)))).hom.appTop c :=
    fun c => (hbc _).symm.trans (congrArg (fun f => f.hom c) bc.2)
  have hinj : Function.Injective (𝟙_ (Over (Spec (.of k)))).hom.appTop :=
    (ConcreteCategory.bijective_of_isIso _).1
  have hi : i.appTop eps = 0 := (hbc _).symm.trans hroot
  have hval : ∀ c b, i.appTop (ψ (AdjoinRoot.of P c + AdjoinRoot.root P * b)) =
      (𝟙_ (Over (Spec (.of k)))).hom.appTop c := fun c b => by
    rw [map_add, map_mul, map_add, map_mul, hbase]
    change _ + i.appTop eps * _ = _
    rw [hi, zero_mul, add_zero]
  have h2 : eps * eps = 0 := by
    change ψ _ * ψ _ = 0
    rw [← map_mul, root_mul_root, map_zero]
  have hker : ∀ x, i.appTop x = 0 → ∃ c, x = eps * c := by
    intro x hx
    obtain ⟨a, rfl⟩ := hψ.2 x
    obtain ⟨c, b, rfl⟩ := exists_eq_of_add_root_mul a
    have hc : c = 0 := hinj ((hval c b).symm.trans (hx.trans (map_zero _).symm))
    exact ⟨ψ b, by rw [hc, map_zero, zero_add, map_mul]⟩
  have hann : ∀ x, x * eps = 0 → i.appTop x = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := hψ.2 x
    obtain ⟨c, b, rfl⟩ := exists_eq_of_add_root_mul a
    have ha : (AdjoinRoot.of P c + AdjoinRoot.root P * b) * AdjoinRoot.root P = 0 :=
      hψ.1 (by rw [map_mul, map_zero]; exact hx)
    rw [add_mul, mul_right_comm, root_mul_root, zero_mul, add_zero] at ha
    rw [hval, eq_zero_of_of_mul_root ha, map_zero]
  have hsub : Subsingleton (PrimeSpectrum (AdjoinRoot P)) := by
    have hmem : ∀ Q : PrimeSpectrum (AdjoinRoot P), ∀ c b,
        AdjoinRoot.of P c + AdjoinRoot.root P * b ∈ Q.asIdeal ↔ c = 0 := by
      intro Q c b
      have hr : AdjoinRoot.root P ∈ Q.asIdeal :=
        (Q.isPrime.mem_or_mem (by rw [root_mul_root]; exact Q.asIdeal.zero_mem)).elim id id
      refine ⟨fun h => by_contra fun hc => Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h ?_),
        fun hc => by rw [hc, map_zero, zero_add]; exact Q.asIdeal.mul_mem_right _ hr⟩
      have hu : IsUnit c := by
        let e := ΓSpecIso (CommRingCat.of k)
        have he : e.hom.hom c ≠ 0 := fun h0 => hc (by
          rw [← e.hom_inv_id_apply c]
          erw [h0]
          exact map_zero _)
        have := (Ne.isUnit he).map e.inv.hom
        rwa [e.hom_inv_id_apply] at this
      refine IsNilpotent.isUnit_add_left_of_commute ⟨2, ?_⟩ (hu.map _) (Commute.all _ _)
      rw [mul_pow, pow_two, root_mul_root, zero_mul]
    refine ⟨fun Q Q' => PrimeSpectrum.ext (Ideal.ext fun a => ?_)⟩
    obtain ⟨c, b, rfl⟩ := exists_eq_of_add_root_mul a
    rw [hmem Q, hmem Q']
  have : Subsingleton (Spec (.of (AdjoinRoot P))) := hsub
  have : Subsingleton G.left := (asIso fst).hom.homeomorph.toEquiv.subsingleton
  have : QuasiCompact i := inferInstance
  exact SplitConormal.nonempty_conormalSheaf_iso_unit i eps hi h2 hker hann

end AlgebraicGeometry.Scheme

