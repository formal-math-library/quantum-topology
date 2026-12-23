import Canon.AlgebraicGeometry.Perverse.Kummer
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) {I : Type u} (t : I → Γ(X, ⊤)) (n : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- On `X_n` the coordinates satisfy the defining equations `T_i^n = π^* t_i`.
Catalogue: rt-con-kummer-covering. -/
theorem kummerCoordinate_pow (i : I) :
    X.kummerCoordinate t n i ^ n = (X.kummerCoveringπ t n).appTop (t i) := by
  have h := congrArg (fun f => f.appTop (AffineSpace.coord X i))
    (pullback.condition (f := AffineSpace.homOfVector (𝟙 X) t) (g := kummerPowerMap X I n))
  simp only [Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
    kummerPowerMap, map_pow] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- For `n = 1` the Kummer covering is `X` itself: `π : X_1 ⟶ X` is an isomorphism.
Catalogue: rt-con-kummer-covering. -/
theorem isIso_kummerCoveringπ_one : IsIso (X.kummerCoveringπ t 1) := by
  have h : kummerPowerMap X I 1 = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · simp [kummerPowerMap]
    · intro i
      simp [kummerPowerMap]
  have key : ∀ g : 𝔸(I; X) ⟶ 𝔸(I; X), g = 𝟙 _ →
      IsIso (pullback.fst (AffineSpace.homOfVector (𝟙 X) t) g) := by
    rintro g rfl
    infer_instance
  exact key _ h

set_option backward.isDefEq.respectTransparency false in
/-- `ζ ∈ μ_n^I` acts on `X_n` by `T_i ↦ ζ_i T_i`.
Catalogue: rt-con-kummer-covering. -/
theorem kummerAction_act_coordinate (ζ : I → rootsOfUnity n Γ(X, ⊤)) (i : I) :
    ((X.kummerAction t n).act ζ).appTop (X.kummerCoordinate t n i) =
      (X.kummerCoveringπ t n).appTop ((ζ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) *
        X.kummerCoordinate t n i := by
  have hs : pullback.snd (AffineSpace.homOfVector (𝟙 X) t) (kummerPowerMap X I n) ≫
      (𝔸(I; X) ↘ X) = pullback.fst _ _ := by
    have := pullback.condition (f := AffineSpace.homOfVector (𝟙 X) t)
      (g := kummerPowerMap X I n) =≫ (𝔸(I; X) ↘ X)
    simp only [Category.assoc, AffineSpace.homOfVector_over, Category.comp_id,
      kummerPowerMap] at this
    exact this.symm
  have ha : (X.kummerAction t n).act ζ ≫
      pullback.snd (AffineSpace.homOfVector (𝟙 X) t) (kummerPowerMap X I n) =
      pullback.snd _ _ ≫ X.kummerScale fun i => ((ζ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) :=
    pullback.lift_snd _ _ _
  have e := congrArg (fun f => f.appTop (AffineSpace.coord X i)) ha
  simp only [Hom.comp_appTop, CommRingCat.comp_apply, kummerScale,
    AffineSpace.homOfVector_appTop_coord, map_mul] at e
  have e2 := congrArg (fun f => f.appTop ((ζ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) hs
  simp only [Hom.comp_appTop, CommRingCat.comp_apply] at e2
  exact e.trans (congrArg (fun r => r * X.kummerCoordinate t n i) e2)

/-- Over `E`, the section `T_i = 0` is a section of `π`: composed with `π : X_n ⟶ X` it is the
closed immersion `E ⟶ X`.
Catalogue: rt-con-kummer-covering. -/
theorem kummerZeroSection_π (hn : n ≠ 0) :
    X.kummerZeroSection t n hn ≫ X.kummerCoveringπ t n =
      (IdealSheafData.ofIdealTop (Ideal.span (Set.range t))).subschemeι :=
  pullback.lift_fst _ _ _

/-- The section over `E` is `T_i = 0`: it pulls every coordinate `T_i` of `X_n` back to `0`.
Catalogue: rt-con-kummer-covering. -/
theorem kummerZeroSection_appTop_coordinate (hn : n ≠ 0) (i : I) :
    (X.kummerZeroSection t n hn).appTop (X.kummerCoordinate t n i) = 0 := by
  rw [kummerCoordinate, ← CommRingCat.comp_apply, ← Hom.comp_appTop, kummerZeroSection,
    pullback.lift_snd, AffineSpace.homOfVector_appTop_coord, Pi.zero_apply]

variable {R : Type u} [CommRing R]

/-- The Kummer covering of `t`, indexed by one coordinate. -/
abbrev kummerActionOfUnit (t : Γ(X, ⊤)ˣ) :
    GroupActionOver (PUnit.{u + 1} → rootsOfUnity n Γ(X, ⊤)) X :=
  X.kummerAction (fun _ : PUnit.{u + 1} => (t : Γ(X, ⊤))) n

/-- The Kummer covering of `t` with `G` acting through `ι : G →* μ_n`: `g` acts as `ι g`
(`GroupActionOver.actBaseChange_res`). -/
abbrev kummerActionOf {G : Type*} [Group G] (t : Γ(X, ⊤)ˣ) (ι : G →* rootsOfUnity n Γ(X, ⊤)) :
    GroupActionOver G X :=
  (X.kummerAction (fun _ : PUnit.{u + 1} => (t : Γ(X, ⊤))) n).res
    ((Pi.constMonoidHom PUnit.{u + 1} _).comp ι)

/-- `b` acts on `P ×_X U` for the restriction along `φ` as `φ b` does. -/
theorem GroupActionOver.actBaseChange_res {Y : Scheme.{u}} {A B : Type*} [Group A] [Group B]
    (T : GroupActionOver A Y) (φ : B →* A) (U : Y.Etale) (b : B) :
    (T.res φ).actBaseChange U b = T.actBaseChange U (φ b) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- An element acting trivially acts trivially on `P ×_X U`. -/
theorem GroupActionOver.actBaseChange_of_eq_one {Y : Scheme.{u}}
    {A : Type*} [Group A] (T : GroupActionOver A Y) (U : Y.Etale) {a : A} (ha : a = 1) :
    T.actBaseChange U a = 𝟙 _ := by
  subst ha
  apply pullback.hom_ext <;>
    simp only [GroupActionOver.actBaseChange, GroupActionOver.act_one, pullback.map,
      Category.comp_id, Category.id_comp, limit.lift_π, PullbackCone.mk_π_app]

set_option backward.isDefEq.respectTransparency false in
/-- For a trivial group every locally constant function on `P ×_X U` is an isotypic section. -/
theorem GroupActionOver.mem_isotypicSections_of_forall_eq_one {Y : Scheme.{u}} {A : Type*}
    [Group A] (T : GroupActionOver A Y) (ψ : A →* Rˣ) (U : Y.Etale) (hA : ∀ a : A, a = 1)
    (f : LocallyConstant (pullback T.π U.hom : Scheme.{u}) R) :
    f ∈ T.isotypicSections ψ U := fun a y => by
  obtain rfl := hA a
  rw [T.actBaseChange_of_eq_one U rfl, map_one, inv_one, Units.val_one, one_mul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A section `s` of `K_χ(t)` over `U`, a function on `X_n ×_X U`, satisfies
`s(g·y) = χ(g) s(y)`, where `g` acts as `ι g` (`actBaseChange_res`): the Kummer covering is pushed
out along `χ⁻¹`, not `χ`, with the group `G` of `χ` acting through `ι`.
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerPresheaf_equivariant {G : Type*} [Group G] (t : Γ(X, ⊤)ˣ)
    (ι : G →* rootsOfUnity n Γ(X, ⊤)) (χ : G →* Rˣ)
    (U : X.Etale) (s : (X.kummerPresheaf n t ι χ).obj (op U)) (g : G)
    (y : (pullback (X.kummerActionOf n t ι).π U.hom : Scheme.{u})) :
    (Subtype.val s : LocallyConstant _ R) ((X.kummerActionOf n t ι).actBaseChange U g y) =
      (χ g : R) * (Subtype.val s : LocallyConstant _ R) y := by
  have h := Subtype.property s g y
  simpa only [MonoidHom.inv_apply, inv_inv] using h

set_option backward.isDefEq.respectTransparency false in
/-- For the trivial character, the sections of `K_1(t)` over `U` are exactly the
`ι(G)`-invariant locally constant functions on `X_n ×_X U`.
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerPresheaf_one_iff {G : Type*} [Group G] (t : Γ(X, ⊤)ˣ)
    (ι : G →* rootsOfUnity n Γ(X, ⊤)) (U : X.Etale)
    (f : LocallyConstant (pullback (X.kummerActionOf n t ι).π U.hom : Scheme.{u}) R) :
    (∃ s : (X.kummerPresheaf n t ι (1 : G →* Rˣ)).obj (op U),
      (Subtype.val s : LocallyConstant _ R) = f) ↔
      ∀ g y, f ((X.kummerActionOf n t ι).actBaseChange U g y) = f y := by
  constructor
  · rintro ⟨s, rfl⟩ g y
    have h := Subtype.property s g y
    simpa only [MonoidHom.inv_apply, inv_inv, MonoidHom.one_apply, Units.val_one,
      one_mul] using h
  · intro h
    refine ⟨Subtype.mk f ?_, rfl⟩
    intro g y
    simpa only [MonoidHom.inv_apply, inv_inv, MonoidHom.one_apply, Units.val_one,
      one_mul] using h g y

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate case `n = 1` (`G = μ_1`, `ι = id`): `μ_1` is trivial, so every locally constant
function on `X_1 ×_X U` is a section of `K_χ(t)` over `U`, and since `X_1 ≅ X` these are exactly
the pullbacks of the locally constant functions on `U`: `K_χ(t)` is the constant sheaf `R`.
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerPresheaf_one_sections (t : Γ(X, ⊤)ˣ) (χ : rootsOfUnity 1 Γ(X, ⊤) →* Rˣ)
    (U : X.Etale) :
    (∀ f : LocallyConstant
        (pullback (X.kummerActionOf 1 t (MonoidHom.id _)).π U.hom : Scheme.{u}) R,
      ∃ s : (X.kummerPresheaf 1 t (MonoidHom.id _) χ).obj (op U),
        (Subtype.val s : LocallyConstant _ R) = f) ∧
    Function.Bijective (LocallyConstant.comap (Z := R)
      ⟨pullback.snd (X.kummerActionOfUnit 1 t).π U.hom,
        (pullback.snd (X.kummerActionOfUnit 1 t).π U.hom).continuous⟩) := by
  have : IsIso (X.kummerActionOfUnit 1 t).π :=
    X.isIso_kummerCoveringπ_one (fun _ : PUnit.{u + 1} => (t : Γ(X, ⊤)))
  set q := pullback.snd (X.kummerActionOfUnit 1 t).π U.hom
  have hq : ∀ y, inv q (q y) = y := fun y => by
    rw [← Hom.comp_apply, IsIso.hom_inv_id]; rfl
  have hq' : ∀ y, q (inv q y) = y := fun y => by
    rw [← Hom.comp_apply, IsIso.inv_hom_id]; rfl
  refine ⟨fun f => ⟨⟨f, GroupActionOver.mem_isotypicSections_of_forall_eq_one _ _ U
    (fun ζ => Subtype.ext (by simpa using ζ.2)) f⟩, rfl⟩, fun f g h => ?_, fun g => ?_⟩
  · ext x
    have := congrArg (fun F : LocallyConstant _ R => F (inv q x)) h
    simpa only [LocallyConstant.coe_comap, ContinuousMap.coe_mk, Function.comp_apply,
      hq'] using this
  · refine ⟨g.comap ⟨inv q, (inv q).continuous⟩, LocallyConstant.ext fun y => ?_⟩
    simp only [LocallyConstant.coe_comap, ContinuousMap.coe_mk, Function.comp_apply, hq]

section Adic

variable {k : Type*} [CommRing k] {S : Set ℕ} {O : Type u} [CommRing O] {ϖ : O}

/-- The levels determine the character: if `⋂_m (ϖ^{m+1}) = 0` (`O = ℤ_ℓ`, `ϖ = ℓ`) and two
characters `χ, χ'` of `lim_{N ∈ S} μ_N(k)` have levels whose characters `χ_m ∘ pr_{N_m}` agree
for every `m`, then `χ = χ'`.
Catalogue: rt-def-kummer-sheaf. -/
theorem KummerCharacterLevels.eq_of_level_eq (hϖ : ⨅ m : ℕ, Ideal.span {ϖ ^ (m + 1)} = ⊥)
    {χ χ' : rootsOfUnityLimitOn k S →* Oˣ} (L : KummerCharacterLevels k S ϖ χ)
    (L' : KummerCharacterLevels k S ϖ χ')
    (h : ∀ m x, L.level m (kummerLevelProj k S (L.order m) x) =
      L'.level m (kummerLevelProj k S (L'.order m) x)) :
    χ = χ' := by
  refine MonoidHom.ext fun x => Units.ext ?_
  have hm : ∀ m, (χ x : O) - χ' x ∈ Ideal.span {ϖ ^ (m + 1)} := fun m => by
    have e := congrArg Units.val (h m x)
    rw [L.level_comp, L'.level_comp] at e
    exact Ideal.Quotient.eq.1 e
  have hb : (χ x : O) - χ' x ∈ (⊥ : Ideal O) := hϖ ▸ Submodule.mem_iInf _ |>.2 hm
  exact sub_eq_zero.1 ((Submodule.mem_bot _).1 hb)

variable (ϖ) in
/-- The levels `N_m = 1`, `χ_m = 1` of the trivial character (`1 ∈ S`). -/
def trivialLevels (h1 : 1 ∈ S) :
    KummerCharacterLevels k S ϖ (1 : rootsOfUnityLimitOn k S →* Oˣ) where
  order _ := ⟨1, h1⟩
  level _ := 1
  level_comp _ _ := by simp

set_option backward.isDefEq.respectTransparency false in
/-- Degenerate case of the `ϖ`-adic layer: for `χ = 1` with levels `N_m = 1`, `χ_m = 1`, every
locally constant `O/ϖ^{m+1}`-valued function on `X_1 ×_X U` (`≅ U`) is a section over `U` of the
level-`m` presheaf: the level `m` of `K_1` is the constant sheaf `O/ϖ^{m+1}`.
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerLevelPresheaf_trivialLevels_sections (h1 : 1 ∈ S) (φ : k →+* Γ(X, ⊤))
    (t : Γ(X, ⊤)ˣ) (m : ℕ) (U : X.Etale)
    (f : LocallyConstant
      (pullback (X.kummerActionOf 1 t (restrictRootsOfUnity φ 1)).π U.hom : Scheme.{u})
      (O ⧸ Ideal.span {ϖ ^ (m + 1)})) :
    ∃ s : (X.kummerLevelPresheaf φ t (trivialLevels ϖ h1) m).obj (op U),
      (Subtype.val s : LocallyConstant _ (O ⧸ Ideal.span {ϖ ^ (m + 1)})) = f := by
  exact ⟨⟨f, GroupActionOver.mem_isotypicSections_of_forall_eq_one _ _ U
    (fun g => Subtype.ext (by simpa using (mem_rootsOfUnity 1 (g : kˣ)).1 g.2)) f⟩, rfl⟩

end Adic

namespace GroupActionOver

variable {A : Type u} [CommGroup A] {J : Scheme.{u}} (T : GroupActionOver A J)

set_option backward.isDefEq.respectTransparency false in
/-- A section `s` of `L_χ` over `U` satisfies `s(a·y) = χ(a) s(y)` (pushout along `χ⁻¹`).
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
theorem langPresheaf_equivariant (χ : A →* Rˣ) (U : J.Etale)
    (s : (T.langPresheaf χ).obj (op U)) (a : A) (y : (pullback T.π U.hom : Scheme.{u})) :
    (Subtype.val s : LocallyConstant _ R) (T.actBaseChange U a y) =
      (χ a : R) * (Subtype.val s : LocallyConstant _ R) y := by
  have h := Subtype.property s a y
  simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- Non-instance: at a point `y` fixed by `a` with `χ(a) ≠ 1` every section of `L_χ` vanishes,
so the sections are not all functions on `P ×_X U`.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
theorem langPresheaf_eq_zero_of_fixed [IsDomain R] (χ : A →* Rˣ) (U : J.Etale)
    (s : (T.langPresheaf χ).obj (op U)) (a : A) (y : (pullback T.π U.hom : Scheme.{u}))
    (hy : T.actBaseChange U a y = y) (hχ : (χ a : R) ≠ 1) :
    (Subtype.val s : LocallyConstant _ R) y = 0 := by
  have h := Subtype.property s a y
  rw [hy] at h
  simp only [MonoidHom.inv_apply, inv_inv] at h
  have h1 : (1 - (χ a : R)) *
      (Subtype.val s : LocallyConstant _ R) y = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hχ.symm)

end GroupActionOver

end AlgebraicGeometry.Scheme

namespace KummerSanity

open AlgebraicGeometry LaurentPolynomial

/-- The ring `𝔽₃[T, T⁻¹]` (restated from the witness module). -/
abbrev gmRing : CommRingCat.{0} := CommRingCat.of (LaurentPolynomial (ZMod 3))

/-- `𝔾_{m,𝔽₃} = Spec 𝔽₃[T, T⁻¹]` (restated from the witness module). -/
abbrev gm : Scheme.{0} := Spec gmRing

/-- The coordinate `T` on `𝔾_{m,𝔽₃}` (restated from the witness module). -/
def coordT : Γ(gm, ⊤) := (Scheme.ΓSpecIso gmRing).inv (T 1)

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

instance : CharP (LaurentPolynomial (ZMod 3)) 3 := charP_of_injective_algebraMap' (ZMod 3) 3

/-- The Lang isogeny `L(x) = x⁻¹ Frob(x)` of `𝔾_{m,𝔽₃}` on functions, `T ↦ T⁻¹ · Frob(T)`,
built from Mathlib's `frobenius` and not from the Kummer covering. -/
def langGmRingHom : gmRing ⟶ gmRing :=
  CommRingCat.ofHom (eval₂ C ((isUnit_T (R := ZMod 3) 1).unit⁻¹ *
    Units.map (frobenius (LaurentPolynomial (ZMod 3)) 3).toMonoidHom
      (isUnit_T (R := ZMod 3) 1).unit))

/-- The Lang isogeny of `𝔾_{m,𝔽₃}` is `x ↦ x^{q-1} = x²`: it sends `T` to `T²`. -/
theorem langGmRingHom_T : langGmRingHom (T 1) = T 2 := by
  have hinv : (((isUnit_T (R := ZMod 3) 1).unit⁻¹ : (LaurentPolynomial (ZMod 3))ˣ) :
      LaurentPolynomial (ZMod 3)) = T (-1) := by
    have h1 : ((isUnit_T (R := ZMod 3) 1).unit : LaurentPolynomial (ZMod 3)) * T (-1) = 1 := by
      rw [IsUnit.unit_spec, ← T_add]; simp
    calc (((isUnit_T (R := ZMod 3) 1).unit⁻¹ : (LaurentPolynomial (ZMod 3))ˣ) :
          LaurentPolynomial (ZMod 3)) = (((isUnit_T (R := ZMod 3) 1).unit⁻¹ :
            (LaurentPolynomial (ZMod 3))ˣ) : LaurentPolynomial (ZMod 3)) *
          (((isUnit_T (R := ZMod 3) 1).unit : LaurentPolynomial (ZMod 3)) * T (-1)) := by
            rw [h1, mul_one]
      _ = T (-1) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  simp only [langGmRingHom, CommRingCat.hom_ofHom, eval₂_T, zpow_one, Units.val_mul, hinv,
    Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, IsUnit.unit_spec,
    frobenius_def, T_pow, ← T_add]
  norm_num

/-- Ring maps out of `𝔽₃[T, T⁻¹]` are determined by the image of `T`. -/
theorem laurent_ringHom_ext {A : Type*} [CommRing A] (φ ψ : LaurentPolynomial (ZMod 3) →+* A)
    (h : φ (T 1) = ψ (T 1)) : φ = ψ := by
  have hC : φ.comp C = ψ.comp C := Subsingleton.elim _ _
  have hTn : ∀ n : ℕ, φ (T n) = ψ (T n) := fun n => by
    rw [show (T n : LaurentPolynomial (ZMod 3)) = T 1 ^ n by rw [T_pow, mul_one], map_pow,
      map_pow, h]
  have hTneg : ∀ n : ℕ, φ (T (-n)) = ψ (T (-n)) := fun n => by
    have e : (T (-n) : LaurentPolynomial (ZMod 3)) * T n = 1 := by rw [← T_add]; simp
    have u1 := congrArg φ e
    have u2 := congrArg ψ e
    rw [map_mul, map_one] at u1 u2
    rw [hTn] at u1
    calc φ (T (-n)) = φ (T (-n)) * (ψ (T n) * ψ (T (-n))) := by
          rw [mul_comm (ψ (T n)), u2, mul_one]
      _ = ψ (T (-n)) := by rw [← mul_assoc, u1, one_mul]
  refine RingHom.ext fun p => p.induction_on' (fun p q hp hq => by rw [map_add, map_add, hp, hq])
    (fun n a => ?_)
  rw [map_mul, map_mul, show φ (C a) = ψ (C a) from congrArg (fun f => f a) hC]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [hTn]
  · rw [hTneg]

/-- `T` is a unit on `𝔾_m`. -/
theorem isUnit_coordT : IsUnit coordT := (isUnit_T 1).map (Scheme.ΓSpecIso gmRing).inv.hom

/-- The map `W ⟶ 𝔾_m` of a ring map `φ : 𝔽₃[T, T⁻¹] ⟶ Γ(W, 𝒪_W)` pulls `r` back to `φ r`. -/
theorem appTop_toSpecΓ_comp {W : Scheme.{0}} (φ : gmRing ⟶ Γ(W, ⊤))
    (r : LaurentPolynomial (ZMod 3)) :
    (W.toSpecΓ ≫ Spec.map φ).appTop ((Scheme.ΓSpecIso gmRing).inv r) = φ r := by
  simp [Scheme.toSpecΓ_appTop]

/-- Maps into `𝔾_{m,𝔽₃}` are determined by the pullback of `T`. -/
theorem gm_hom_ext {W : Scheme.{0}} {f g : W ⟶ gm}
    (h : f.appTop coordT = g.appTop coordT) :
    f = g := by
  have key : ∀ f : W ⟶ gm,
      f = W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso gmRing).inv ≫ f.appTop) := fun f => by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [key f, key g]
  congr 2
  exact CommRingCat.hom_ext (laurent_ringHom_ext _ _ h)

/-- The map `W ⟶ 𝔾_m` with `T ↦ s` for a unit `s` of `Γ(W, 𝒪_W)`. -/
def gmLift {W : Scheme.{0}} (a : W ⟶ gm) (s : Γ(W, ⊤)) (hs : IsUnit s) : W ⟶ gm :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (eval₂ (a.appTop.hom.comp ((Scheme.ΓSpecIso gmRing).inv.hom.comp C)) hs.unit))

/-- `gmLift a s` pulls `T` back to `s`. -/
theorem gmLift_appTop {W : Scheme.{0}} (a : W ⟶ gm) (s : Γ(W, ⊤)) (hs : IsUnit s) :
    (gmLift a s hs).appTop coordT = s := by
  rw [gmLift, coordT, appTop_toSpecΓ_comp]
  simp

/-- Test of `K_χ` at the covering level (`k = 𝔽₃`, `N = q - 1 = 2`): the Kummer covering
`S² = T` of `𝔾_{m,𝔽₃}` is the Lang isogeny `L(x) = x⁻¹ Frob(x)` of `𝔾_m` (built from Mathlib's
`frobenius`): there is an isomorphism `X_2 ≅ 𝔾_m` carrying `π` to `L`.
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerCovering_two_iso_lang (ι : Type) [Unique ι] :
    ∃ e : gm.kummerCovering (fun _ : ι => coordT) 2 ≅ gm,
      e.hom ≫ Spec.map langGmRingHom = gm.kummerCoveringπ (fun _ : ι => coordT) 2 := by
  set sec := AffineSpace.homOfVector (𝟙 gm) (fun _ : ι => coordT)
  set pw := Scheme.kummerPowerMap gm ι 2
  set fst := Spec.map langGmRingHom
  set snd : gm ⟶ 𝔸(ι; gm) := AffineSpace.homOfVector fst (fun _ => coordT)
  have hlang : fst.appTop coordT = coordT ^ 2 := by
    apply (Scheme.ΓSpecIso gmRing).commRingCatIsoToRingEquiv.injective
    change ((Spec.map langGmRingHom).appTop ≫ (Scheme.ΓSpecIso gmRing).hom) coordT =
      (Scheme.ΓSpecIso gmRing).hom (coordT ^ 2)
    rw [Scheme.ΓSpecIso_naturality, map_pow, coordT]
    simp only [Iso.inv_hom_id_apply, T_pow]
    norm_num
    exact langGmRingHom_T
  have key : ∀ {W : Scheme.{0}} (a : W ⟶ gm) (b : W ⟶ 𝔸(ι; gm)), a ≫ sec = b ≫ pw →
      a.appTop coordT = (b.appTop (AffineSpace.coord gm default)) ^ 2 := by
    intro W a b h
    have := congrArg (fun f => f.appTop (AffineSpace.coord gm default)) h
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, pw, Scheme.kummerPowerMap, sec, map_pow] at this
    exact this
  have over : ∀ {W : Scheme.{0}} (a : W ⟶ gm) (b : W ⟶ 𝔸(ι; gm)), a ≫ sec = b ≫ pw →
      a = b ≫ (𝔸(ι; gm) ↘ gm) := by
    intro W a b h
    have := h =≫ (𝔸(ι; gm) ↘ gm)
    simpa [sec, pw, Scheme.kummerPowerMap, AffineSpace.homOfVector_over] using this
  have w : fst ≫ sec = snd ≫ pw := by
    apply AffineSpace.hom_ext
    · simp [sec, pw, snd, Scheme.kummerPowerMap, AffineSpace.homOfVector_over]
    · intro i
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sec, snd, pw,
        Scheme.kummerPowerMap, AffineSpace.homOfVector_appTop_coord, map_pow, hlang]
  have hu : ∀ c : PullbackCone sec pw,
      IsUnit (c.snd.appTop (AffineSpace.coord gm default)) := fun c =>
    (isUnit_pow_iff two_ne_zero).1 (key _ _ c.condition ▸ isUnit_coordT.map c.fst.appTop.hom)
  have hlim : IsLimit (PullbackCone.mk fst snd w) := by
    refine PullbackCone.IsLimit.mk w (fun c => gmLift c.fst _ (hu c)) (fun c => ?_)
      (fun c => ?_) (fun c m h1 h2 => ?_)
    · apply gm_hom_ext
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hlang, map_pow, gmLift_appTop,
        key _ _ c.condition]
    · apply AffineSpace.hom_ext
      · rw [Category.assoc, AffineSpace.homOfVector_over, ← over _ _ c.condition]
        apply gm_hom_ext
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hlang, map_pow, gmLift_appTop,
          key _ _ c.condition]
      · intro i
        obtain rfl := Subsingleton.elim i default
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
          gmLift_appTop]
    · apply gm_hom_ext
      rw [gmLift_appTop, ← h2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.homOfVector_appTop_coord]
  refine ⟨(IsPullback.of_isLimit hlim).isoPullback.symm, ?_⟩
  rw [Iso.symm_hom]
  exact (IsPullback.of_isLimit hlim).isoPullback_inv_fst

/-- `𝔽₃[T, T⁻¹]` is a domain (a localisation of `𝔽₃[T]`). -/
instance : IsDomain (LaurentPolynomial (ZMod 3)) := by
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (M := Submonoid.powers (Polynomial.X : Polynomial (ZMod 3)))
    (Submonoid.powers_le.2 Polynomial.X_mem_nonzeroDivisors)

/-- `𝔾_{m,𝔽₃}` is connected. -/
instance : PreconnectedSpace gm :=
  ⟨(IrreducibleSpace.isIrreducible_univ
    (PrimeSpectrum (LaurentPolynomial (ZMod 3)))).2.isPreconnected⟩

/-- A locally constant function on a scheme isomorphic to `𝔾_{m,𝔽₃}` is constant. -/
theorem apply_eq_of_iso_gm {Y : Scheme.{0}} (φ : gm ≅ Y) {Z : Type*} (f : LocallyConstant Y Z)
    (y y' : Y) : f y = f y' := by
  have h := fun x x' => IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f.comap ⟨φ.hom, φ.hom.continuous⟩).isLocallyConstant x x'
  have hy : ∀ y, φ.hom (φ.inv y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have := h (φ.inv y) (φ.inv y')
  change f (φ.hom (φ.inv y)) = f (φ.hom (φ.inv y')) at this
  rwa [hy, hy] at this

/-- `J` as the étale `J`-scheme `𝟙 J`. -/
abbrev etaleSelf (J : Scheme.{0}) : J.Etale := MorphismProperty.Over.mk ⊤ (𝟙 J) inferInstance

/-- `X_2 ×_X X ≅ 𝔾_{m,𝔽₃}` for the Kummer covering `S² = T`, with one coordinate. -/
theorem exists_iso_pullback_self (ι : Type) [Unique ι] :
    Nonempty (gm ≅ pullback (gm.kummerAction (fun _ : ι => coordT) 2).π (etaleSelf gm).hom) := by
  obtain ⟨e, -⟩ := kummerCovering_two_iso_lang ι
  have : IsIso (etaleSelf gm).hom := inferInstanceAs (IsIso (𝟙 gm))
  exact ⟨e.symm ≪≫ (asIso (pullback.fst (gm.kummerAction (fun _ : ι => coordT) 2).π
    (etaleSelf gm).hom)).symm⟩

/-- A locally constant function on `P ×_J J` is constant when `P ≅ 𝔾_{m,𝔽₃}`. -/
theorem apply_eq_of_iso_P {G : Type*} [Group G] (T : Scheme.GroupActionOver G gm) (e : T.P ≅ gm)
    {Z : Type*} (f : LocallyConstant (pullback T.π (etaleSelf gm).hom : Scheme.{0}) Z)
    (y y' : (pullback T.π (etaleSelf gm).hom : Scheme.{0})) : f y = f y' := by
  have : IsIso (etaleSelf gm).hom := inferInstanceAs (IsIso (𝟙 gm))
  exact apply_eq_of_iso_gm (e.symm ≪≫ (asIso (pullback.fst T.π (etaleSelf gm).hom)).symm) f y y'

/-- `-1 ∈ μ₂(Γ(𝔾_m, 𝒪))` (restated from the witness module). -/
def negOne : rootsOfUnity 2 Γ(gm, ⊤) :=
  ⟨-1, (mem_rootsOfUnity' 2 _).2 (by simp)⟩

/-- The Lang torsor of `𝔾_{m,𝔽₃}` (restated from the witness module). -/
def langTorsorGm : Scheme.GroupActionOver (Fin 1 → rootsOfUnity 2 Γ(gm, ⊤)) gm :=
  gm.kummerAction (fun _ => coordT) 2

/-- Nontriviality on the `𝔽₃` witness, over `U = X`: for `χ` nontrivial on `-1 ∈ μ₂`, the
Kummer sheaf `K_χ(T)` on `𝔾_{m,𝔽₃}` (`G = μ₂`, `ι = id`) has no nonzero section over `X` (so
`K_χ ≠ R`).
Catalogue: rt-def-kummer-sheaf. -/
theorem kummerPresheaf_gm_eq_zero {R : Type} [CommRing R] [IsDomain R]
    (χ : rootsOfUnity 2 Γ(gm, ⊤) →* Rˣ) (hχ : χ negOne ≠ 1)
    (s : (gm.kummerPresheaf 2 isUnit_coordT.unit (MonoidHom.id _) χ).obj
      (Opposite.op (etaleSelf gm))) :
    (Subtype.val s : LocallyConstant _ R) = 0 := by
  obtain ⟨e, -⟩ := kummerCovering_two_iso_lang PUnit
  ext y
  have h := s.2 negOne y
  simp only [MonoidHom.inv_apply, inv_inv] at h
  have h2 := apply_eq_of_iso_P _ e s.1
  have h1 := sub_eq_zero.2 ((h2 y _).trans h)
  rw [← one_sub_mul] at h1
  have hne : (χ negOne : R) ≠ 1 := fun e => hχ (Units.ext e)
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne.symm)

/-- On the witness `langTorsorGm`, for `χ` nontrivial on `-1 ∈ 𝔽₃^×`: `L_χ` has no nonzero section
over `U = J`.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
theorem langPresheaf_gm_eq_zero {R : Type} [CommRing R] [IsDomain R]
    (χ : (Fin 1 → rootsOfUnity 2 Γ(gm, ⊤)) →* Rˣ) (hχ : χ (fun _ => negOne) ≠ 1)
    (s : (langTorsorGm.langPresheaf χ).obj (Opposite.op (etaleSelf gm))) :
    (Subtype.val s : LocallyConstant _ R) = 0 := by
  obtain ⟨φ⟩ := exists_iso_pullback_self (Fin 1)
  ext y
  have h := s.2 (fun _ => negOne) y
  simp only [MonoidHom.inv_apply, inv_inv] at h
  have hc : (Subtype.val s : LocallyConstant _ R)
      ((langTorsorGm.actBaseChange (etaleSelf gm) fun _ => negOne) y) =
        (Subtype.val s : LocallyConstant _ R) y :=
    apply_eq_of_iso_gm φ (Subtype.val s) _ _
  rw [hc] at h
  have h1 : (1 - (χ (fun _ => negOne) : R)) * s.1 y = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  have hne : (χ (fun _ => negOne) : R) ≠ 1 := fun e => hχ (Units.ext e)
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne.symm)

set_option backward.isDefEq.respectTransparency false in
/-- `L_1 ≅ R` on the witness `langTorsorGm`: the sections of `L_1` over `U = J` are exactly the
pullbacks of the locally constant functions on `J`.
Catalogue: rt-con-rank-1-local-system-l-attached-character-j-via-lang-isogeny. -/
theorem langPresheaf_gm_one_sections {R : Type} [CommRing R] :
    (∀ s : (langTorsorGm.langPresheaf (1 : _ →* Rˣ)).obj (Opposite.op (etaleSelf gm)),
      ∃ g : LocallyConstant gm R, (Subtype.val s : LocallyConstant _ R) =
        g.comap ⟨pullback.snd langTorsorGm.π (etaleSelf gm).hom,
          (pullback.snd langTorsorGm.π (etaleSelf gm).hom).continuous⟩) ∧
    ∀ g : LocallyConstant gm R,
      ∃ s : (langTorsorGm.langPresheaf (1 : _ →* Rˣ)).obj (Opposite.op (etaleSelf gm)),
        (Subtype.val s : LocallyConstant _ R) =
          g.comap ⟨pullback.snd langTorsorGm.π (etaleSelf gm).hom,
            (pullback.snd langTorsorGm.π (etaleSelf gm).hom).continuous⟩ := by
  obtain ⟨φ⟩ := exists_iso_pullback_self (Fin 1)
  refine ⟨fun s => ?_, fun g => ⟨⟨g.comap _, fun a y => ?_⟩, rfl⟩⟩
  · obtain ⟨x0⟩ : Nonempty gm := inferInstanceAs (Nonempty (PrimeSpectrum _))
    refine ⟨LocallyConstant.const _ (s.1 (φ.hom x0)), LocallyConstant.ext fun y => ?_⟩
    exact apply_eq_of_iso_gm φ s.1 y (φ.hom x0)
  · have hs : langTorsorGm.actBaseChange (etaleSelf gm) a ≫
        pullback.snd langTorsorGm.π (etaleSelf gm).hom =
          pullback.snd langTorsorGm.π (etaleSelf gm).hom := by
      rw [Scheme.GroupActionOver.actBaseChange, pullback.map, pullback.lift_snd,
        Category.comp_id]
    have e : pullback.snd langTorsorGm.π (etaleSelf gm).hom
        (langTorsorGm.actBaseChange (etaleSelf gm) a y) =
          pullback.snd langTorsorGm.π (etaleSelf gm).hom y := by
      rw [← Scheme.Hom.comp_apply, hs]
    simp only [MonoidHom.inv_apply, inv_inv, MonoidHom.one_apply, Units.val_one, one_mul]
    exact congrArg g e

end KummerSanity

namespace CategoryTheory.ShriekSheafFormalism

/-- The trivial shift on a discrete category. -/
instance (α : Type) : HasShift (Discrete α) ℤ :=
  hasShiftMk (h :=
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ })

/-- Precomposition `g ↦ g ∘ f` of `ℤ^×`-valued functions. -/
def precompHom {X Y : Type} (f : X ⟶ Y) :
    (Y → Multiplicative ℤ) →* (X → Multiplicative ℤ) where
  toFun g x := g (f x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The function model: `D(X) = X → ℤ^×` (discrete), `f^*` precomposition, `f_!` the product
over the fibres. -/
abbrev functionModel : ShriekSheafFormalism.{0} Type where
  D X := Discrete (X → Multiplicative ℤ)
  pull f := Discrete.monoidalFunctor (precompHom f)
  pushShriek f := Discrete.functor fun g => Discrete.mk fun y => ∏ᶠ (x) (_ : f x = y), g x
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun g => Discrete.eqToIso (funext fun y => by
    change (∏ᶠ (x) (_ : x = y), g.as x) = g.as y
    exact finprod_cond_eq_left)

/-- The monoid `ℤ^×` as a monoid object of `Type`. -/
instance : MonObj (Multiplicative ℤ) :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of (Multiplicative ℤ))).mon

/-- In the function model the dual of `L` is `L⁻¹`. -/
@[instance_reducible]
def functionModelDual {X : Type} (L : Discrete (X → Multiplicative ℤ)) : HasRightDual L where
  rightDual := Discrete.mk L.as⁻¹
  exact :=
    { coevaluation' := Discrete.eqToHom (by simp)
      evaluation' := Discrete.eqToHom (by simp)
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }

/-- In the function model, `Θ(L) = 1` iff `L(xy) = L(x) L(y)`: the multiplicativity defect is
trivial exactly on characters.
Catalogue: rt-con-multiplicativity-defect-sheaf-rank-1-local-system-commutativ. -/
theorem multiplicativityDefect_functionModel_eq_one_iff
    (L : Discrete (Multiplicative ℤ → Multiplicative ℤ)) :
    Discrete.as (functionModel.multiplicativityDefect (Multiplicative ℤ) L
        (hL := functionModelDual L)) = 1 ↔
      ∀ x y, L.as (x * y) = L.as x * L.as y := by
  constructor
  · intro h x y
    have hxy : L.as (x * y) * ((L.as x)⁻¹ * (L.as y)⁻¹) = 1 :=
      congrFun h ((x, y) : Multiplicative ℤ × Multiplicative ℤ)
    rwa [← mul_inv, mul_inv_eq_one] at hxy
  · intro h
    funext ⟨x, y⟩
    change L.as (x * y) * ((L.as x)⁻¹ * (L.as y)⁻¹) = 1
    rw [h, ← mul_inv, mul_inv_cancel]

/-- Non-instance: for the constant `L = g`, `Θ(L) = g · g⁻¹ · g⁻¹ = g⁻¹`, nontrivial for
`g ≠ 1`.
Catalogue: rt-con-multiplicativity-defect-sheaf-rank-1-local-system-commutativ. -/
theorem multiplicativityDefect_functionModel_const (g : Multiplicative ℤ) :
    Discrete.as (functionModel.multiplicativityDefect (Multiplicative ℤ)
        (Discrete.mk fun _ => g) (hL := functionModelDual _)) = fun _ => g⁻¹ := by
  funext ⟨x, y⟩
  change g * (g⁻¹ * g⁻¹) = g⁻¹
  rw [← mul_assoc, mul_inv_cancel, one_mul]

end CategoryTheory.ShriekSheafFormalism
