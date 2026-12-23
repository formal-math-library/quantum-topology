import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided.TiedGrading

universe v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
open TannakaDuality.FiniteGroup

namespace BraidedCategory.Deequivariantization

namespace TiedGradingSanity

noncomputable section

variable {G : Type} [Group G]

theorem hom_ext' {X Y : FDRep ℂ G} {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) :
    f = g := by
  ext : 2
  exact LinearMap.ext h

theorem tensor_ext {X Y W : FDRep ℂ G} {f g : X ⊗ Y ⟶ W}
    (h : ∀ (a : X) (b : Y), f.hom.hom.hom (a ⊗ₜ b) = g.hom.hom.hom (a ⊗ₜ b)) : f = g := by
  ext : 2
  exact TensorProduct.ext' h

theorem tensor_ext₃ {X Y Z W : FDRep ℂ G} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ (a : X) (b : Y) (c : Z),
      f.hom.hom.hom ((a ⊗ₜ b) ⊗ₜ c) = g.hom.hom.hom ((a ⊗ₜ b) ⊗ₜ c)) : f = g := by
  ext : 2
  exact TensorProduct.ext_threefold fun (a : X) (b : Y) (c : Z) => h a b c

variable [Finite G]

/-- The unit `𝟙_ ⟶ Fun G`, `c ↦ c · 1`. -/
def funOne : 𝟙_ (FDRep ℂ G) ⟶ rightFDRep (k := ℂ) (G := G) where
  hom := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ (G → ℂ) 1))
  comm _ := by
    ext
    funext t
    rfl

/-- `Fun G` with its pointwise product, a monoid in `Rep(G)`. -/
abbrev funMonObj : MonObj (rightFDRep (k := ℂ) (G := G)) where
  one := funOne
  mul := mulRepHom
  one_mul := tensor_ext fun (c : ℂ) (x : G → ℂ) => by
    change (c • (1 : G → ℂ)) * x = c • x
    rw [smul_mul_assoc, _root_.one_mul]
  mul_one := tensor_ext fun (x : G → ℂ) (c : ℂ) => by
    change x * (c • (1 : G → ℂ)) = c • x
    rw [mul_smul_comm, _root_.mul_one]
  mul_assoc := tensor_ext₃ fun (x y z : G → ℂ) => by
    change x * y * z = x * (y * z)
    exact _root_.mul_assoc x y z

/-- The left translations `L_g f = f(g⁻¹ ·)` as automorphisms of `Fun G` in `Rep(G)`. -/
def transl : G →* Aut (rightFDRep (k := ℂ) (G := G)) where
  toFun g :=
    { hom := leftRegularFDRepHom g
      inv := leftRegularFDRepHom g⁻¹
      hom_inv_id := hom_ext' fun x => by
        funext t
        change x (g⁻¹ * (g⁻¹⁻¹ * t)) = x t
        rw [inv_inv, inv_mul_cancel_left]
      inv_hom_id := hom_ext' fun x => by
        funext t
        change x (g⁻¹⁻¹ * (g⁻¹ * t)) = x t
        rw [inv_inv, mul_inv_cancel_left] }
  map_one' := Iso.ext (hom_ext' fun x => by
    funext t
    change x (1⁻¹ * t) = x t
    rw [inv_one, _root_.one_mul])
  map_mul' g h := Iso.ext (hom_ext' fun x => by
    funext t
    change x ((g * h)⁻¹ * t) = x (h⁻¹ * (g⁻¹ * t))
    rw [mul_inv_rev, _root_.mul_assoc])

theorem transl_hom_apply (g : G) (x : G → ℂ) (t : G) :
    (transl g).hom.hom.hom.hom x t = x (g⁻¹ * t) := rfl

theorem transl_isMonHom (g : G) :
    @IsMonHom _ _ _ _ _ funMonObj funMonObj (transl g).hom :=
  @IsMonHom.mk _ _ _ _ _ funMonObj funMonObj _
    (hom_ext' fun (c : ℂ) => by
      funext t
      rfl)
    (tensor_ext fun (x y : G → ℂ) => by
      funext t
      rfl)

theorem transl_injective : Function.Injective (transl (G := G)) := by
  classical
  intro g h hgh
  have := congrFun (congr($(congrArg Iso.hom hgh).hom.hom.hom (Pi.single (1 : G) (1 : ℂ)))) g
  rw [transl_hom_apply, transl_hom_apply, inv_mul_cancel, Pi.single_eq_same] at this
  by_contra hne
  rw [Pi.single_eq_of_ne (fun h' => hne (by rw [inv_mul_eq_one] at h'; exact h'.symm))] at this
  exact one_ne_zero this

theorem rightFDRep_ρ_apply (s : G) (x : G → ℂ) (t : G) :
    (rightFDRep (k := ℂ) (G := G)).ρ s x t = x (t * s) := rfl

/-- For a commutative `H` with an element `g`, `g² ≠ 1`, no automorphism `e` of `Fun H` in
`Rep(H)` carries `L_{g⁻¹}` to `L_g`: `e` commutes with the right translations, and `L_{g⁻¹} = R_g`,
so `L_g = R_g` would follow, false on `δ_1` at `g`. -/
theorem transl_inv_comp_ne {H : Type} [CommGroup H] [Finite H] (g : H) (hg : g * g ≠ 1)
    (e : rightFDRep (k := ℂ) (G := H) ≅ rightFDRep (k := ℂ) (G := H)) :
    (transl g⁻¹).hom ≫ e.hom ≠ e.hom ≫ leftRegularFDRepHom g := by
  classical
  intro he
  let d : H → ℂ := Pi.single (1 : H) (1 : ℂ)
  let x : rightFDRep (k := ℂ) (G := H) := e.inv.hom.hom.hom d
  have hx : e.hom.hom.hom.hom x = d := congr($(e.inv_hom_id).hom.hom.hom d)
  have h1 := congr($(he).hom.hom.hom x)
  have hR : e.hom.hom.hom.hom ((rightFDRep (k := ℂ) (G := H)).ρ g x) =
      (rightFDRep (k := ℂ) (G := H)).ρ g (e.hom.hom.hom.hom x) :=
    congr($(e.hom.comm g).hom.hom x)
  have hL : (transl g⁻¹).hom.hom.hom.hom x = (rightFDRep (k := ℂ) (G := H)).ρ g x := by
    funext t
    change x (g⁻¹⁻¹ * t) = x (t * g)
    rw [inv_inv, _root_.mul_comm]
  change e.hom.hom.hom.hom ((transl g⁻¹).hom.hom.hom.hom x) =
    (leftRegularFDRepHom g).hom.hom.hom (e.hom.hom.hom.hom x) at h1
  rw [hL, hR, hx] at h1
  have h2 := congrFun h1 g
  change d (g * g) = d (g⁻¹ * g) at h2
  rw [inv_mul_cancel] at h2
  simp only [d, Pi.single_eq_same, Pi.single_eq_of_ne hg] at h2
  exact zero_ne_one h2

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

theorem z2_cases (g : Z2) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨Multiplicative.toAdd g, rfl⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The generator `u` of `ℤ/2`. -/
abbrev u2 : Z2 := Multiplicative.ofAdd 1

/-- A linear map commuting with `u` is a morphism of `ℤ/2`-representations. -/
def mkHom2 {S X : FDRep ℂ Z2} (φ : S →ₗ[ℂ] X) (h : ∀ s, φ (S.ρ u2 s) = X.ρ u2 (φ s)) :
    S ⟶ X where
  hom := FGModuleCat.ofHom φ
  comm g := by
    rcases z2_cases g with rfl | rfl
    · ext s
      change φ (S.ρ 1 s) = X.ρ 1 (φ s)
      rw [map_one, map_one]
      rfl
    · ext s
      exact h s

/-- The dual-number product on `Z2 → ℂ`: writing `f = s + d χ` (`χ 1 = 1`, `χ u = -1`),
`(s + d χ)(s' + d' χ) = s s' + (s d' + d s') χ`. -/
def dualMulFun (f h : Z2 → ℂ) : Z2 → ℂ := fun t =>
  if t = 1 then
    (f 1 + f u2) / 2 * ((h 1 + h u2) / 2) + ((f 1 + f u2) / 2 * ((h 1 - h u2) / 2) +
      (f 1 - f u2) / 2 * ((h 1 + h u2) / 2))
  else
    (f 1 + f u2) / 2 * ((h 1 + h u2) / 2) - ((f 1 + f u2) / 2 * ((h 1 - h u2) / 2) +
      (f 1 - f u2) / 2 * ((h 1 + h u2) / 2))

theorem dualMulFun_one (f h : Z2 → ℂ) : dualMulFun f h 1 =
    (f 1 + f u2) / 2 * ((h 1 + h u2) / 2) + ((f 1 + f u2) / 2 * ((h 1 - h u2) / 2) +
      (f 1 - f u2) / 2 * ((h 1 + h u2) / 2)) := if_pos rfl

theorem dualMulFun_u2 (f h : Z2 → ℂ) : dualMulFun f h u2 =
    (f 1 + f u2) / 2 * ((h 1 + h u2) / 2) - ((f 1 + f u2) / 2 * ((h 1 - h u2) / 2) +
      (f 1 - f u2) / 2 * ((h 1 + h u2) / 2)) := if_neg (by decide)

theorem z2_funext {f h : Z2 → ℂ} (h1 : f 1 = h 1) (hu : f u2 = h u2) : f = h := by
  funext t
  rcases z2_cases t with rfl | rfl
  · exact h1
  · exact hu

/-- The dual-number product, bilinear. -/
def dualMulLin : (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ) →ₗ[ℂ] (Z2 → ℂ) :=
  LinearMap.mk₂ ℂ dualMulFun
    (fun f f' h => z2_funext (by simp only [dualMulFun_one, Pi.add_apply]; ring)
      (by simp only [dualMulFun_u2, Pi.add_apply]; ring))
    (fun c f h => z2_funext (by simp only [dualMulFun_one, Pi.smul_apply, smul_eq_mul]; ring)
      (by simp only [dualMulFun_u2, Pi.smul_apply, smul_eq_mul]; ring))
    (fun f h h' => z2_funext (by simp only [dualMulFun_one, Pi.add_apply]; ring)
      (by simp only [dualMulFun_u2, Pi.add_apply]; ring))
    (fun c f h => z2_funext (by simp only [dualMulFun_one, Pi.smul_apply, smul_eq_mul]; ring)
      (by simp only [dualMulFun_u2, Pi.smul_apply, smul_eq_mul]; ring))

theorem u2_mul_u2 : u2 * u2 = 1 := rfl

theorem swap_one (f : Z2 → ℂ) : (rightFDRep (k := ℂ) (G := Z2)).ρ u2 f 1 = f u2 := rfl

theorem swap_u2 (f : Z2 → ℂ) : (rightFDRep (k := ℂ) (G := Z2)).ρ u2 f u2 = f 1 := rfl

/-- The dual-number product as a morphism of `Rep(ℤ/2)`. -/
def dualMul : rightFDRep (k := ℂ) (G := Z2) ⊗ rightFDRep ⟶ rightFDRep :=
  mkHom2 (TensorProduct.lift dualMulLin) (fun z => by
    refine LinearMap.congr_fun
      (f := TensorProduct.lift dualMulLin ∘ₗ (rightFDRep (k := ℂ) (G := Z2) ⊗ rightFDRep).ρ u2)
      (g := (rightFDRep (k := ℂ) (G := Z2)).ρ u2 ∘ₗ TensorProduct.lift dualMulLin)
      (TensorProduct.ext' fun (f h : Z2 → ℂ) => ?_) z
    change dualMulFun ((rightFDRep (k := ℂ) (G := Z2)).ρ u2 f)
      ((rightFDRep (k := ℂ) (G := Z2)).ρ u2 h) = (rightFDRep (k := ℂ) (G := Z2)).ρ u2
        (dualMulFun f h)
    refine z2_funext ?_ ?_
    · change dualMulFun (fun t => (f : Z2 → ℂ) (t * u2)) (fun t => (h : Z2 → ℂ) (t * u2)) 1 =
        dualMulFun f h u2
      rw [dualMulFun_one, dualMulFun_u2]
      simp only [_root_.one_mul, u2_mul_u2]
      ring
    · change dualMulFun (fun t => (f : Z2 → ℂ) (t * u2)) (fun t => (h : Z2 → ℂ) (t * u2)) u2 =
        dualMulFun f h 1
      rw [dualMulFun_one, dualMulFun_u2]
      simp only [_root_.one_mul, u2_mul_u2]
      ring)

theorem u2_inv : u2⁻¹ = u2 := rfl

/-- `Fun(ℤ/2)` with the dual-number product (unit the constants, `χ² = 0` for the sign `χ`):
a monoid in `Rep(ℤ/2)` on the representation of `Fun(ℤ/2)` that is not `Fun(ℤ/2)` as an algebra. -/
abbrev dualMonObj : MonObj (rightFDRep (k := ℂ) (G := Z2)) where
  one := funOne
  mul := dualMul
  one_mul := tensor_ext fun (c : ℂ) (x : Z2 → ℂ) => by
    change dualMulFun (c • (1 : Z2 → ℂ)) x = c • x
    refine z2_funext ?_ ?_
    · rw [dualMulFun_one]
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    · rw [dualMulFun_u2]
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
  mul_one := tensor_ext fun (x : Z2 → ℂ) (c : ℂ) => by
    change dualMulFun x (c • (1 : Z2 → ℂ)) = c • x
    refine z2_funext ?_ ?_
    · rw [dualMulFun_one]
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
    · rw [dualMulFun_u2]
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      ring
  mul_assoc := tensor_ext₃ fun (x y z : Z2 → ℂ) => by
    change dualMulFun (dualMulFun x y) z = dualMulFun x (dualMulFun y z)
    refine z2_funext ?_ ?_
    · simp only [dualMulFun_one, dualMulFun_u2]
      ring
    · simp only [dualMulFun_one, dualMulFun_u2]
      ring

theorem transl_isMonHom_dual (g : Z2) :
    @IsMonHom _ _ _ _ _ dualMonObj dualMonObj (transl g).hom :=
  @IsMonHom.mk _ _ _ _ _ dualMonObj dualMonObj _
    (hom_ext' fun (c : ℂ) => by
      funext t
      rfl)
    (tensor_ext fun (x y : Z2 → ℂ) => by
      change (fun t => dualMulFun x y (g⁻¹ * t)) =
        dualMulFun (fun t => x (g⁻¹ * t)) (fun t => y (g⁻¹ * t))
      rcases z2_cases g with rfl | rfl
      · simp only [inv_one, _root_.one_mul]
      · refine z2_funext ?_ ?_
        · change dualMulFun x y (u2⁻¹ * 1) = _
          rw [u2_inv, _root_.mul_one, dualMulFun_u2, dualMulFun_one]
          simp only [_root_.mul_one, u2_mul_u2]
          ring
        · change dualMulFun x y (u2⁻¹ * u2) = _
          rw [u2_inv, u2_mul_u2, dualMulFun_u2, dualMulFun_one]
          simp only [_root_.mul_one, u2_mul_u2]
          ring)

/-- The dual numbers are not `Fun(ℤ/2)`: no isomorphism onto `rightFDRep` is multiplicative,
since the sign `χ` has `χ ⋆ χ = 0` while `Fun(ℤ/2)` has no nonzero nilpotent. -/
theorem dual_not_mul (e : rightFDRep (k := ℂ) (G := Z2) ≅ (𝟭 (FDRep ℂ Z2)).obj rightFDRep)
    (hmul : dualMul ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ (𝟭 (FDRep ℂ Z2)) _ _ ≫ (𝟭 (FDRep ℂ Z2)).map mulRepHom) : False := by
  classical
  let χ : Z2 → ℂ := fun t => if t = 1 then 1 else -1
  have hχ1 : χ 1 = 1 := if_pos rfl
  have hχu : χ u2 = -1 := if_neg (by decide)
  have h0 : dualMulFun χ χ = 0 := z2_funext
    (by rw [dualMulFun_one, hχ1, hχu, Pi.zero_apply]; ring)
    (by rw [dualMulFun_u2, hχ1, hχu, Pi.zero_apply]; ring)
  let E : (Z2 → ℂ) → (Z2 → ℂ) := fun f => e.hom.hom.hom.hom f
  let Ei : (Z2 → ℂ) → (Z2 → ℂ) := fun f => e.inv.hom.hom.hom f
  have hE0 : E 0 = 0 := map_zero e.hom.hom.hom.hom
  have hEi0 : Ei 0 = 0 := map_zero e.inv.hom.hom.hom
  have h : E (dualMulFun χ χ) = E χ * E χ := congr($(hmul).hom.hom.hom (χ ⊗ₜ χ))
  rw [h0, hE0] at h
  have he : E χ = 0 := funext fun t => by
    have := congrFun h t
    rw [Pi.zero_apply, Pi.mul_apply] at this
    exact mul_self_eq_zero.mp this.symm
  have hinv : Ei (E χ) = χ := congr($(e.hom_inv_id).hom.hom.hom χ)
  rw [he, hEi0] at hinv
  have h1 := congrFun hinv 1
  rw [hχ1, Pi.zero_apply] at h1
  exact zero_ne_one h1

end

end TiedGradingSanity

/-- On `Fun(ℤ/3)` in `Rep(ℤ/3)` there is an injective action of `ℤ/3` by algebra automorphisms
(the left translations) that is tied to the identity functor, while its relabelling
`g ↦ σ(g⁻¹)`, again an injective action by algebra automorphisms, is not tied. -/
theorem IsTranslationTied.exists_tied_and_inv_not_tied :
    ∃ (A : FDRep ℂ (Multiplicative (ZMod 3))) (_ : MonObj A)
      (σ : Multiplicative (ZMod 3) →* Aut A),
      (∀ g, IsMonHom (σ g).hom) ∧ Function.Injective σ ∧
        IsTranslationTied (𝟭 (FDRep ℂ (Multiplicative (ZMod 3)))) A σ ∧
        ¬ IsTranslationTied (𝟭 (FDRep ℂ (Multiplicative (ZMod 3)))) A
          (σ.comp (MulEquiv.inv (Multiplicative (ZMod 3))).toMonoidHom) :=
  ⟨_, TiedGradingSanity.funMonObj, TiedGradingSanity.transl, TiedGradingSanity.transl_isMonHom,
    TiedGradingSanity.transl_injective,
    ⟨Iso.refl _, by
      change mulRepHom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ mulRepHom
      rw [id_tensorHom_id, Category.id_comp]
      exact (Category.comp_id _).trans (Category.id_comp _).symm, fun g => by
      change (TiedGradingSanity.transl g).hom ≫ 𝟙 _ = 𝟙 _ ≫ leftRegularFDRepHom g
      simp only [Category.comp_id, Category.id_comp]
      rfl⟩,
    fun ⟨e, _, he⟩ => TiedGradingSanity.transl_inv_comp_ne (Multiplicative.ofAdd 1) (by decide) e
      (he (Multiplicative.ofAdd 1))⟩

/-- The algebra clause bites: on the representation `Fun(ℤ/2)` of `ℤ/2` there is a monoid (the
dual numbers, unit the constants and `χ² = 0` for the sign `χ`) with an injective action of `ℤ/2`
by algebra automorphisms that an isomorphism of representations carries to the left translations,
and that is not tied, as no algebra isomorphism onto `Fun(ℤ/2)` exists. -/
theorem IsTranslationTied.exists_not_tied_of_plain_iso :
    ∃ (A : FDRep ℂ (Multiplicative (ZMod 2))) (_ : MonObj A)
      (σ : Multiplicative (ZMod 2) →* Aut A),
      (∀ g, IsMonHom (σ g).hom) ∧ Function.Injective σ ∧
        (∃ e : A ≅ rightFDRep (k := ℂ) (G := Multiplicative (ZMod 2)),
          ∀ g, (σ g).hom ≫ e.hom = e.hom ≫ leftRegularFDRepHom g) ∧
        ¬ IsTranslationTied (𝟭 (FDRep ℂ (Multiplicative (ZMod 2)))) A σ :=
  ⟨_, TiedGradingSanity.dualMonObj, TiedGradingSanity.transl,
    TiedGradingSanity.transl_isMonHom_dual, TiedGradingSanity.transl_injective,
    ⟨Iso.refl _, fun g => by
      change (TiedGradingSanity.transl g).hom ≫ 𝟙 _ = 𝟙 _ ≫ leftRegularFDRepHom g
      rw [Category.comp_id, Category.id_comp]
      rfl⟩,
    fun ⟨e, hmul, _⟩ => TiedGradingSanity.dual_not_mul e hmul⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type} [Group G] [Finite G]
  {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {F : FunctionAlgebra ι A} {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] [Linear ℂ D]

/-- In a tied grading the component `D_g` is read off `ι` of the left translation `L_g`: for one
algebra isomorphism `e : A ≅ ι(Fun G)`, `X ∈ D_g` iff the monodromy of `e(X)` with `A` is
`e ∘ ι(L_g) ∘ e⁻¹`. -/
theorem TiedTannakianGrading.exists_component_iff (T : TiedTannakianGrading F D) :
    ∃ e : A ≅ ι.obj (rightFDRep (k := ℂ) (G := G)), ∀ (g : G) (X : D),
      T.component g X ↔
        (β_ A (T.equivalence.functor.obj X).X).hom ≫ (β_ (T.equivalence.functor.obj X).X A).hom ≫
            ModObj.smul (M := A) (X := (T.equivalence.functor.obj X).X) =
          (e.hom ≫ ι.map (leftRegularFDRepHom g) ≫ e.inv) ▷ (T.equivalence.functor.obj X).X ≫
            ModObj.smul (M := A) (X := (T.equivalence.functor.obj X).X) := by
  obtain ⟨e, -, he⟩ := T.tied
  refine ⟨e, fun g X => ?_⟩
  have hσ : (F.σ g).hom = e.hom ≫ ι.map (leftRegularFDRepHom g) ≫ e.inv := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [T.component_iff, ← hσ]
  rfl

end BraidedCategory.Deequivariantization

end CategoryTheory
