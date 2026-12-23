import Canon.AlgebraicGeometry.DModule.GlobalSections
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits

/-- A nonzero `Q` with `Q (b x) = (b + d) Q x`, `d ≠ 0`, over a domain is no differential operator:
every iterated commutator with `b` is a nonzero multiple of `Q`. -/
theorem Algebra.notMem_diffOp_of_mul_eq {k A : Type*} [CommRing k] [CommRing A] [IsDomain A]
    [Algebra k A] (Q : Module.End k A) (hQ : Q ≠ 0) (b d : A) (hd : d ≠ 0)
    (hb : ∀ x, Q (b * x) = (b + d) * Q x) : Q ∉ Algebra.diffOp k A := by
  have key : ∀ n (c : A), c ≠ 0 → c • Q ∉ Algebra.diffOpOrderLT (AlgHom.id k A) n := by
    intro n
    induction n with
    | zero =>
      intro c hc h
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at h
      obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := by
        by_contra! h'
        exact hQ (LinearMap.ext h')
      exact mul_ne_zero hc hx (LinearMap.congr_fun h x)
    | succ n ih =>
      intro c hc h
      refine ih (c * d) (mul_ne_zero hc hd) ?_
      convert (Algebra.mem_diffOpOrderLT_succ _ _ _).1 h b using 1
      refine LinearMap.ext fun x => ?_
      simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.smul_apply,
        smul_eq_mul, hb]
      ring
  have hmono : Monotone (Algebra.diffOpOrderLT (AlgHom.id k A)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero =>
      intro P hP
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
      rw [hP]
      exact zero_mem _
    | succ n ih => exact fun P hP b => ih (hP b)
  intro h
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1
    (show Q ∈ Algebra.diffOpAlong (AlgHom.id k A) from h)
  exact key n 1 one_ne_zero (by rwa [one_smul])

namespace AlgebraicGeometry.Scheme

open Polynomial in
/-- `X² − 2` is irreducible over `ℚ` (`2` is not a square). -/
theorem irreducible_X_sq_sub_two : Irreducible (X ^ 2 - C 2 : ℚ[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => by
    have h2 : IsSquare ((2 : ℕ) : ℚ) := ⟨b, by rw [← sq, hb]; norm_num⟩
    rw [Rat.isSquare_natCast_iff] at h2
    obtain ⟨r, hr⟩ := h2
    have : r ≤ 1 := by nlinarith
    interval_cases r <;> omega

open Polynomial in
open scoped Classical in
/-- Exclusion: on `Spec ℚ(√2)` over `ℚ` (affine opens `∅` and `⊤`) the compatible family `0` on
`∅`, Galois conjugation `√2 ↦ -√2` on `⊤`, is `ℚ`-linear but not a section of `D_X`: the
conjugation is not a differential operator (`[σ, √2] = -2√2 σ`).
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem conj_notMem_diffOpFamilies :
    let K := AdjoinRoot (X ^ 2 - C 2 : ℚ[X])
    let R := CommRingCat.of K
    let σ : K →+* K := AdjoinRoot.lift (algebraMap ℚ K) (-AdjoinRoot.root _) (by
      have := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
      rwa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← AdjoinRoot.algebraMap_eq] at this)
    let τ : Γ(Spec R, ⊤) →+* Γ(Spec R, ⊤) :=
      (ΓSpecIso R).inv.hom.comp (σ.comp (ΓSpecIso R).hom.hom)
    (fun W : {W : (Spec R).affineOpens // W.1 ≤ ⊤} => if h : W.1.1 = ⊤ then
        ((Spec R).presheaf.map (homOfLE le_top).op).hom.toAddMonoidHom.comp
          (τ.toAddMonoidHom.comp ((Spec R).presheaf.map (homOfLE h.ge).op).hom.toAddMonoidHom)
      else 0) ∉ (Spec R).diffOpFamilies ((ΓSpecIso R).inv.hom.comp (algebraMap ℚ K)) ⊤ := by
  intro K R σ τ hP
  have : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) := ⟨irreducible_X_sq_sub_two⟩
  have hK2 : (2 : K) ≠ 0 := by
    simpa only [ne_eq, eq_ratCast, Rat.cast_ofNat, Rat.cast_zero] using
      (algebraMap ℚ K).injective.ne (two_ne_zero (α := ℚ))
  have hr : AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X]) ≠ 0 := by
    intro h0
    have := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
    simp only [h0, eval₂_sub, eval₂_X_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, eval₂_C, eq_ratCast, Rat.cast_ofNat, zero_sub, neg_eq_zero] at this
    exact hK2 this
  let e : Γ(Spec R, ⊤) ≃+* K := (ΓSpecIso R).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec R, ⊤) := e.toMulEquiv.isDomain
  let T : {W : (Spec R).affineOpens // W.1 ≤ ⊤} := ⟨⟨⊤, isAffineOpen_top _⟩, le_rfl⟩
  let := sectionsAlgebra (Spec R) ((ΓSpecIso R).inv.hom.comp (algebraMap ℚ K)) T.1.1
  obtain ⟨Q, hQ, eQ⟩ := hP.1 T
  have e1 : ∀ g : (⊤ : (Spec R).Opens) ⟶ ⊤, (Spec R).presheaf.map g.op = 𝟙 _ := fun g => by
    rw [Subsingleton.elim g (𝟙 _)]
    exact (Spec R).presheaf.map_id _
  have eQ' : ∀ f, Q f = τ f := fun f => by
    rw [eQ f]
    dsimp only
    rw [dif_pos (show T.1.1 = ⊤ from rfl)]
    simp only [RingHom.toAddMonoidHom_eq_coe]
    erw [e1]
    rfl
  let b : Γ(Spec R, ⊤) := (ΓSpecIso R).inv.hom (AdjoinRoot.root _)
  have hinv : ∀ y, (ΓSpecIso R).hom.hom ((ΓSpecIso R).inv.hom y) = y := fun y => by
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  have hτb : τ b = -b := by
    change (ΓSpecIso R).inv.hom (σ ((ΓSpecIso R).hom.hom ((ΓSpecIso R).inv.hom _))) = _
    rw [hinv, AdjoinRoot.lift_root, map_neg]
  have hb0 : b ≠ 0 := fun h => hr (by
    have := congrArg (ΓSpecIso R).hom.hom h
    rwa [hinv, map_zero] at this)
  have h20 : (2 : Γ(Spec R, ⊤)) ≠ 0 := fun h => hK2 (by
    have := congrArg (ΓSpecIso R).hom.hom h
    rwa [map_ofNat, map_zero] at this)
  refine Algebra.notMem_diffOp_of_mul_eq Q (fun h0 => ?_) b (-2 * b)
    (mul_ne_zero (neg_ne_zero.2 h20) hb0) (fun x => ?_) hQ
  · have := eQ' 1
    rw [h0, LinearMap.zero_apply, map_one] at this
    exact zero_ne_one this
  · rw [eQ', eQ', map_mul, hτb]
    ring

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- `O_X ⊆ D_X`: multiplication by a section `s ∈ Γ(X, U)` (restricted to each affine `W ⊆ U`)
is a section of the presheaf of differential operators over `U` (an operator of order `0`).
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem mulLeft_mem_diffOpFamilies (U : X.Opens) (s : Γ(X, U)) :
    (fun W => AddMonoidHom.mulLeft ((X.presheaf.map (homOfLE W.2).op).hom s)) ∈
      diffOpFamilies X ι U := by
  refine ⟨fun W => ?_, fun W W' h f => ?_⟩
  · let := sectionsAlgebra X ι W.1.1
    refine ⟨LinearMap.mulLeft k ((X.presheaf.map (homOfLE W.2).op).hom s), ?_, fun _ => rfl⟩
    show _ ∈ Algebra.diffOpAlong (AlgHom.id k _)
    refine Submodule.mem_iSup_of_mem 1 ((Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_)
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
    ring
  · change (X.presheaf.map (homOfLE h).op).hom ((X.presheaf.map (homOfLE W.2).op).hom s * f) =
      (X.presheaf.map (homOfLE W'.2).op).hom s * (X.presheaf.map (homOfLE h).op).hom f
    rw [map_mul]
    congr 1
    exact congrArg (fun φ => φ.hom s) (X.presheaf.map_comp (homOfLE W.2).op (homOfLE h).op).symm

/-- Every component of a section of `D_X` is `k`-linear.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem diffOpFamilies_map_smul {U : X.Opens} {P} (hP : P ∈ diffOpFamilies X ι U)
    (W : {W : X.affineOpens // W.1 ≤ U}) (c : k) (f : Γ(X, W.1.1)) :
    letI := sectionsAlgebra X ι W.1.1; P W (c • f) = c • P W f := by
  let := sectionsAlgebra X ι W.1.1
  obtain ⟨Q, -, eQ⟩ := hP.1 W
  exact (eQ _).symm.trans ((map_smul Q c f).trans (congrArg (c • ·) (eQ f)))

/-- Components of a section of `D_X` commute with restriction: `(P_W f)|_{W'} = P_{W'}(f|_{W'})`.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem diffOpFamilies_restrict {U : X.Opens} {P} (hP : P ∈ diffOpFamilies X ι U)
    (W W' : {W : X.affineOpens // W.1 ≤ U}) (h : W'.1.1 ≤ W.1.1) (f : Γ(X, W.1.1)) :
    (X.presheaf.map (homOfLE h).op).hom (P W f) = P W' ((X.presheaf.map (homOfLE h).op).hom f) :=
  hP.2 W W' h f

/-- Degenerate case: on the empty scheme `D_X` is the zero sheaf of rings.
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem subsingleton_diffOpSheaf_of_isEmpty [IsEmpty X] (U : X.Opens) :
    Subsingleton ((X.diffOpSheaf ι).obj.obj (op U)) := by
  have key : ∀ R : RingCat.{u}, IsTerminal R → Subsingleton R := by
    intro R h
    constructor
    intro a b
    have e := h.hom_ext (RingCat.ofHom (FreeRing.lift fun _ : PUnit.{u + 1} => a))
      (RingCat.ofHom (FreeRing.lift fun _ : PUnit.{u + 1} => b))
    have := congrArg (fun φ => φ.hom (FreeRing.of PUnit.unit)) e
    simpa only [ConcreteCategory.hom_ofHom, FreeRing.lift_of] using this
  have hT : U = ⊥ := by
    ext x
    exact isEmptyElim x
  exact key _ (TopCat.Sheaf.isTerminalOfEqEmpty (X := X.toTopCat) (X.diffOpSheaf ι) hT)

/-- `O(U) ↪ D(U)` before sheafification: `s` is recovered from the components `P_W 1 = s|_W`
on the affine `W ⊆ U`, which cover `U`. -/
theorem toDiffOpPresheaf_app_injective (U : X.Opens) :
    Function.Injective ((X.toDiffOpPresheaf ι).app (op U)).hom := by
  intro s t h
  have hW : ∀ W : {W : X.affineOpens // W.1 ≤ U},
      (X.presheaf.map (homOfLE W.2).op).hom s = (X.presheaf.map (homOfLE W.2).op).hom t := by
    intro W
    have := congrArg (fun P : X.diffOpFamilies ι U => P.1 W 1) h
    change (X.presheaf.map (homOfLE W.2).op).hom s * 1 =
      (X.presheaf.map (homOfLE W.2).op).hom t * 1 at this
    rwa [mul_one, mul_one] at this
  refine X.sheaf.eq_of_locally_eq' (fun W : {W : X.affineOpens // W.1 ≤ U} => W.1.1) U
    (fun W => homOfLE W.2) (fun x hx => ?_) s t hW
  obtain ⟨W, hWa, hxW, hWU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨W, hWa⟩, hWU⟩, hxW⟩

/-- `O(U) ⊆ D(U)` after sheafification: `O_X → D_X` is injective on sections over every `U`
(`toDiffOpPresheaf` is injective and the sheafification unit is locally injective).
Catalogue: rt-def-sheaf-differential-operators-d-x. -/
theorem toDiffOpSheaf_app_injective (U : X.Opens) :
    Function.Injective ((X.toDiffOpSheaf ι).hom.app (op U)).hom := by
  have h₁ : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (X.toDiffOpPresheaf ι) :=
    Presheaf.isLocallyInjective_of_injective _ _ fun U =>
      toDiffOpPresheaf_app_injective X ι U.unop
  have h₂ : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (toSheafify (Opens.grothendieckTopology X) (X.diffOpPresheaf ι)) :=
    (GrothendieckTopology.W_toSheafify _ _).isLocallyInjective
  have : Sheaf.IsLocallyInjective (X.toDiffOpSheaf ι) :=
    @Presheaf.isLocallyInjective_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
  exact (Sheaf.isLocallyInjective_iff_injective _).1 this (op U)

/-- The ring of global differential operators is the ring of global sections of `D_X`.
Catalogue: rt-not-ring-global-differential-operators-x. -/
theorem globalDiffOp_eq : X.globalDiffOp ι = (X.diffOpSheaf ι).obj.obj (op ⊤) := rfl

/-- Degenerate case: the ring of global differential operators of the empty scheme is zero.
Catalogue: rt-not-ring-global-differential-operators-x. -/
theorem subsingleton_globalDiffOp_of_isEmpty [IsEmpty X] : Subsingleton (X.globalDiffOp ι) :=
  subsingleton_diffOpSheaf_of_isEmpty X ι ⊤

/-- `O_X ⊆ D_X` on global sections: a ring map `Γ(X, O_X) → D_X`.
Catalogue: rt-not-ring-global-differential-operators-x. -/
theorem nonempty_ringHom_globalDiffOp : Nonempty (Γ(X, ⊤) →+* X.globalDiffOp ι) :=
  ⟨((X.toDiffOpSheaf ι).hom.app (op ⊤)).hom⟩

/-- Non-degeneracy: on a nonempty scheme the ring of global differential operators is nonzero
(it contains `Γ(X, O_X) ≠ 0` through `toDiffOpSheaf` at `⊤`).
Catalogue: rt-not-ring-global-differential-operators-x. -/
theorem nontrivial_globalDiffOp [Nonempty X] : Nontrivial (X.globalDiffOp ι) := by
  have : Nontrivial (X.ringCatSheaf.obj.obj (op ⊤)) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (X.presheaf.germ ⊤ x trivial).hom.domain_nontrivial
  exact (toDiffOpSheaf_app_injective X ι ⊤).nontrivial

end AlgebraicGeometry.Scheme

namespace SheafOfModules

variable {X : TopCat.{u}} (𝒜 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- `Δ ⊣ Γ(X, -)`: the localization functor is left adjoint to global sections.
Catalogue: rt-con-localization-functor. -/
theorem nonempty_localization_adjunction :
    Nonempty (localization 𝒜 ⊣ evaluation.{u} 𝒜 (op ⊤)) :=
  ⟨localizationAdjunction 𝒜⟩

/-- A global section of a sheaf of modules is its value on `⊤`. -/
lemma bijective_sections_eval_top (M : SheafOfModules.{u} 𝒜) :
    Function.Bijective (fun s : M.sections => s.val (op ⊤)) := by
  refine ⟨fun s t h => Subtype.ext (funext fun U => ?_), fun m => ?_⟩
  · rw [← s.2 (homOfLE le_top).op, ← t.2 (homOfLE le_top).op]
    exact congrArg _ h
  · let F := M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
    refine ⟨⟨fun U => F.map (homOfLE (le_top : U.unop ≤ ⊤)).op m, fun {U V} f => ?_⟩,
      F.map_id_apply (op ⊤) m⟩
    rw [← Functor.map_comp_apply]
    rfl

/-- The transpose `Δ(A) → 𝒜` of `A = Γ(X, 𝒜)` is an isomorphism (by Yoneda and `unitHomEquiv`). -/
lemma isIso_localizationAdjunction_homEquiv_symm_id :
    IsIso (((localizationAdjunction 𝒜).homEquiv ((evaluation 𝒜 (op ⊤)).obj (unit 𝒜))
      (unit 𝒜)).symm (𝟙 _)) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← ((localizationAdjunction 𝒜).homEquiv _ M).bijective.of_comp_iff']
  let e1 : ((evaluation 𝒜 (op ⊤)).obj (unit 𝒜) ⟶ (evaluation 𝒜 (op ⊤)).obj M) ≃
      (evaluation 𝒜 (op ⊤)).obj M :=
    ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf (𝒜.obj.obj (op ⊤)) ℕ _).toEquiv
  have hb : Function.Bijective (fun f : unit 𝒜 ⟶ M => (evaluation 𝒜 (op ⊤)).map f) := by
    rw [← e1.bijective.of_comp_iff']
    exact (bijective_sections_eval_top 𝒜 M).comp M.unitHomEquiv.bijective
  convert hb using 1
  funext f
  simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    Category.id_comp]

/-- `Δ(A) ≅ 𝒜`: the rank-one free `A`-module goes to the unit sheaf of modules.
Catalogue: rt-con-localization-functor. -/
theorem nonempty_localization_obj_self_iso :
    Nonempty ((localization 𝒜).obj (ModuleCat.of (𝒜.obj.obj (op ⊤)) (𝒜.obj.obj (op ⊤))) ≅
      unit 𝒜) :=
  ⟨@asIso _ _ _ _ _ (isIso_localizationAdjunction_homEquiv_symm_id 𝒜)⟩

/-- `Δ` is right exact.
Catalogue: rt-con-localization-functor. -/
theorem localization_preservesFiniteColimits : PreservesFiniteColimits (localization 𝒜) :=
  have := (localizationAdjunction 𝒜).leftAdjoint_preservesColimits
  inferInstance

/-- `λ_A : A → Γ(X, Δ(A))` is an isomorphism for `A = Γ(X, 𝒜)`.
Catalogue: rt-con-unit-map-d-x-module-global-sections-induced-quasicoherent-mo. -/
theorem isIso_localizationUnit_app_self :
    IsIso ((localizationUnit 𝒜).app (ModuleCat.of (𝒜.obj.obj (op ⊤)) (𝒜.obj.obj (op ⊤)))) := by
  let φ := ((localizationAdjunction 𝒜).homEquiv ((evaluation 𝒜 (op ⊤)).obj (unit 𝒜))
    (unit 𝒜)).symm (𝟙 _)
  have hφ : IsIso φ := isIso_localizationAdjunction_homEquiv_symm_id 𝒜
  have h : (localizationAdjunction 𝒜).unit.app ((evaluation 𝒜 (op ⊤)).obj (unit 𝒜)) ≫
      (evaluation 𝒜 (op ⊤)).map φ = 𝟙 _ :=
    ((localizationAdjunction 𝒜).homEquiv_unit _ _ φ).symm.trans (Equiv.apply_symm_apply _ _)
  have : IsIso ((evaluation 𝒜 (op ⊤)).map φ) :=
    ((evaluation 𝒜 (op ⊤)).mapIso (asIso φ)).isIso_hom
  change IsIso ((localizationAdjunction 𝒜).unit.app ((evaluation 𝒜 (op ⊤)).obj (unit 𝒜)))
  exact ⟨⟨(evaluation 𝒜 (op ⊤)).map φ, h, (cancel_mono ((evaluation 𝒜 (op ⊤)).map φ)).1 (by
    rw [Category.assoc, h, Category.comp_id, Category.id_comp])⟩⟩

/-- `μ_𝒜 : Δ(Γ(X, 𝒜)) → 𝒜` is an isomorphism.
Catalogue: rt-con-counit-map-induced-module-global-sections-back-quasicoherent. -/
theorem isIso_localizationCounit_app_unit : IsIso ((localizationCounit 𝒜).app (unit 𝒜)) := by
  have := isIso_localizationAdjunction_homEquiv_symm_id 𝒜
  rwa [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp] at this

/-- Triangle identity `Γ(μ_M) ∘ λ_{Γ(M)} = id` on global sections.
Catalogue: rt-con-unit-map-d-x-module-global-sections-induced-quasicoherent-mo. -/
theorem localizationUnit_comp_map_localizationCounit (M : SheafOfModules.{u} 𝒜) :
    (localizationUnit 𝒜).app ((evaluation.{u} 𝒜 (op ⊤)).obj M) ≫
      (evaluation.{u} 𝒜 (op ⊤)).map ((localizationCounit 𝒜).app M) = 𝟙 _ :=
  (localizationAdjunction 𝒜).right_triangle_components M

/-- Triangle identity `μ_{Δ(V)} ∘ Δ(λ_V) = id`.
Catalogue: rt-con-counit-map-induced-module-global-sections-back-quasicoherent. -/
theorem map_localizationUnit_comp_localizationCounit (V : ModuleCat.{u} (𝒜.obj.obj (op ⊤))) :
    (localization 𝒜).map ((localizationUnit 𝒜).app V) ≫
      (localizationCounit 𝒜).app ((localization 𝒜).obj V) = 𝟙 _ :=
  (localizationAdjunction 𝒜).left_triangle_components V

end SheafOfModules

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- The induction functor `V ↦ D_X ⊗_{D_X} V` is left adjoint to `Γ(X, -)` on `D_X`-modules.
Catalogue: rt-con-induction-functor-d-x-modules-quasicoherent-d-x-modules-proj. -/
theorem nonempty_diffOpLocalization_adjunction :
    Nonempty
      (X.diffOpLocalization ι ⊣ SheafOfModules.evaluation.{u} (X.diffOpSheaf ι) (op ⊤)) :=
  ⟨SheafOfModules.localizationAdjunction _⟩

/-- The induction functor is right exact.
Catalogue: rt-con-induction-functor-d-x-modules-quasicoherent-d-x-modules-proj. -/
theorem diffOpLocalization_preservesFiniteColimits :
    PreservesFiniteColimits (X.diffOpLocalization ι) :=
  SheafOfModules.localization_preservesFiniteColimits _

/-- `Δ(D_X) ≅ D_X`: the rank-one free `D_X`-module goes to the unit sheaf of `D_X`-modules.
Catalogue: rt-con-induction-functor-d-x-modules-quasicoherent-d-x-modules-proj. -/
theorem nonempty_diffOpLocalization_obj_self_iso :
    Nonempty ((X.diffOpLocalization ι).obj (ModuleCat.of (X.globalDiffOp ι) (X.globalDiffOp ι)) ≅
      SheafOfModules.unit (X.diffOpSheaf ι)) :=
  SheafOfModules.nonempty_localization_obj_self_iso _

end AlgebraicGeometry.Scheme

namespace CategoryTheory

/-- `Q(M) = 0` in the quotient exactly when `M` has no global sections.
Catalogue: rt-con-quotient-category-qmqc. -/
theorem Functor.isZero_serreQuotientFunctor_obj_iff {C D : Type*} [Category C] [Abelian C]
    [Category D] (Γ : C ⥤ D) [Γ.kernel.IsSerreClass] (M : C) :
    IsZero (Γ.serreQuotientFunctor.obj M) ↔ IsZero (Γ.obj M) :=
  ObjectProperty.SerreClassLocalization.isZero_obj_iff Γ.serreQuotientFunctor Γ.kernel M

/-- `Q` inverts `f` iff `ker f` and `coker f` have no global sections.
Catalogue: rt-con-quotient-category-qmqc. -/
theorem Functor.isIso_serreQuotientFunctor_map_iff {C D : Type*} [Category C] [Abelian C]
    [Category D] (Γ : C ⥤ D) [Γ.kernel.IsSerreClass] {M N : C} (f : M ⟶ N) :
    IsIso (Γ.serreQuotientFunctor.map f) ↔
      IsZero (Γ.obj (Limits.kernel f)) ∧ IsZero (Γ.obj (Limits.cokernel f)) :=
  ObjectProperty.SerreClassLocalization.isIso_map_iff Γ.serreQuotientFunctor Γ.kernel f

/-- Degenerate case `Γ = 𝟭 C`: the quotient by the zero objects inverts exactly the isomorphisms.
Catalogue: rt-con-quotient-category-qmqc. -/
theorem Functor.isIso_serreQuotientFunctor_id_map_iff {C : Type*} [Category C] [Abelian C]
    [(𝟭 C).kernel.IsSerreClass] {M N : C} (f : M ⟶ N) :
    IsIso ((𝟭 C).serreQuotientFunctor.map f) ↔ IsIso f := by
  rw [isIso_serreQuotientFunctor_map_iff, Functor.id_obj, Functor.id_obj]
  refine ⟨fun ⟨hk, hc⟩ => ?_, fun _ => ⟨isZero_kernel_of_mono f, isZero_cokernel_of_epi f⟩⟩
  have := Preadditive.mono_of_isZero_kernel f hk
  have := Preadditive.epi_of_isZero_cokernel f hc
  exact isIso_of_mono_of_epi f

end CategoryTheory
