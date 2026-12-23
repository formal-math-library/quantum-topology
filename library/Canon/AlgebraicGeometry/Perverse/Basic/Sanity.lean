import Canon.AlgebraicGeometry.Perverse.Basic
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Data.Int.Cast.Lemmas

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)

/-- A perverse sheaf (an object of the heart) has no perverse cohomology outside degree `0`:
`pH^i(K) = 0` for `i ≠ 0`. -/
theorem isZero_homology_obj_of_heart (X : C) (hX : t.heart X) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((t.homology i).obj X).obj := by
  obtain ⟨h₁, h₂⟩ := (t.mem_heart_iff X).1 hX
  change IsZero ((t.truncGE 0).obj ((t.truncLE 0).obj (X⟦i⟧)))
  rcases lt_or_gt_of_ne hi with h | h
  · have : t.IsGE (X⟦i⟧) (-i) := t.isGE_shift X 0 i (-i)
    have : t.IsGE (X⟦i⟧) 1 := t.isGE_of_ge _ 1 (-i)
    exact Functor.map_isZero _ (t.isZero_truncLE_obj_of_isGE 0 1 rfl _)
  · have : t.IsLE (X⟦i⟧) (-i) := t.isLE_shift X 0 i (-i)
    have : t.IsLE (X⟦i⟧) (-1) := t.isLE_of_le _ (-i) (-1)
    exact t.isZero_truncGE_obj_of_isLE (-1) 0 (by norm_num) _

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.BeilinsonGluing

/-- The law read through `T⁻¹`: `v ∘ u ∘ T⁻¹ = I − T⁻¹` (this separates `T − I` from
`T⁻¹ − I`). -/
theorem u_comp_v_comp_monodromy_inv {PU PY : Type*} [Category PU] [Category PY] [Preadditive PY]
    {Ψ : PU ⥤ PY} {T : Ψ ≅ Ψ} (G : BeilinsonGluing Ψ T) :
    G.u ≫ G.v ≫ T.inv.app G.objU = 𝟙 _ - T.inv.app G.objU := by
  rw [← Category.assoc, G.u_comp_v]
  simp only [Preadditive.sub_comp, Iso.hom_inv_id_app, Category.id_comp]

variable (P : Type*) [Category P] [Preadditive P]

/-- The monodromy `T = −1` on the identity functor of a preadditive category. -/
def negOne : 𝟭 P ≅ 𝟭 P :=
  NatIso.ofComponents
    (fun X => ⟨-𝟙 X, -𝟙 X,
      by simp only [Functor.id_obj, Preadditive.comp_neg, Category.comp_id, neg_neg],
      by simp only [Functor.id_obj, Preadditive.comp_neg, Category.comp_id, neg_neg]⟩)
    (by intros; simp only [Functor.id_obj, Functor.id_map, Preadditive.comp_neg,
      Category.comp_id, Preadditive.neg_comp, Category.id_comp])

/-- With `Ψ = 𝟭` and `T = −1`, every object of `Gl` has `v ∘ u = T − I = −2`. -/
theorem u_comp_v_add_two (G : BeilinsonGluing (𝟭 P) (negOne P)) :
    G.u ≫ G.v + 𝟙 _ + 𝟙 _ = 0 := by
  rw [G.u_comp_v]
  simp only [negOne, Functor.id_obj, NatIso.ofComponents_hom_app, sub_add_cancel,
    neg_add_cancel]

/-- With `Ψ = 𝟭` and `T = −1`, the quadruple `(K, K, 𝟙, −2)` is an object of `Gl`. -/
theorem exists_obj_u_eq_id (K : P) :
    ∃ G : BeilinsonGluing (𝟭 P) (negOne P), G.objU = K ∧ G.objY = K :=
  ⟨⟨K, K, 𝟙 K, -𝟙 K - 𝟙 K, by simp only [Functor.id_obj, Preadditive.comp_sub,
    Preadditive.comp_neg, Category.comp_id, negOne, NatIso.ofComponents_hom_app]⟩, rfl, rfl⟩

/-- Morphisms of `Gl` commute with `v`: a morphism `(α, β)` with `α = 0` has `v' ∘ β = 0`. -/
theorem homY_comp_v_of_homU_eq_zero {G G' : BeilinsonGluing (𝟭 P) (negOne P)} (f : G ⟶ G')
    (h : f.homU = 0) : f.homY ≫ G'.v = 0 := by
  rw [← f.v_comm, h]
  simp only [Functor.map_zero, Limits.comp_zero]

/-- The stalk functor `Ψ` from local systems on `ℂ^*` (representations of `π₁ = ℤ`) to
`ℚ`-vector spaces. -/
abbrev stalk : Rep ℚ (Multiplicative ℤ) ⥤ ModuleCat ℚ :=
  forget₂ (Rep ℚ (Multiplicative ℤ)) (ModuleCat ℚ)

/-- The monodromy `T` of a local system on `ℂ^*`: the action of the loop generator. -/
def monodromy : stalk ≅ stalk :=
  NatIso.ofComponents
    (fun X => { hom := ModuleCat.ofHom (X.ρ (Multiplicative.ofAdd 1))
                inv := ModuleCat.ofHom (X.ρ (Multiplicative.ofAdd 1)⁻¹)
                hom_inv_id := by ext x; exact Representation.inv_self_apply _ _ x
                inv_hom_id := by ext x; exact Representation.self_inv_apply _ _ x })
    (fun f => by ext x; exact (Rep.hom_comm_apply f _ x).symm)

/-- The nilpotent part `N(x, y) = (y, 0)` of the unipotent Jordan block on `ℚ²`. -/
def jordanNil : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- The unipotent Jordan block `J = 1 + N`, `J(x, y) = (x + y, y)`, with inverse `1 − N`. -/
def jordanUnit : (Module.End ℚ (ℚ × ℚ))ˣ where
  val := 1 + jordanNil
  inv := 1 - jordanNil
  val_inv := by ext <;> simp [jordanNil]
  inv_val := by ext <;> simp [jordanNil]

/-- The local system on `ℂ^*` with stalk `ℚ²` and unipotent monodromy the Jordan block. -/
abbrev jordanLocalSystem : Rep ℚ (Multiplicative ℤ) :=
  Rep.of ((Units.coeHom _).comp (zpowersHom _ jordanUnit))

/-- The gluing data `(K, Ψ K, 𝟙, T − I)` of `j_*K`, `K` the Jordan local system. -/
def jLowerStarData : BeilinsonGluing stalk monodromy where
  objU := jordanLocalSystem
  objY := stalk.obj jordanLocalSystem
  u := 𝟙 _
  v := monodromy.hom.app jordanLocalSystem - 𝟙 _
  u_comp_v := Category.id_comp _

/-- The gluing data `(K, Ψ K, T − I, 𝟙)` of `j_!K`, `K` the Jordan local system. -/
def jLowerShriekData : BeilinsonGluing stalk monodromy where
  objU := jordanLocalSystem
  objY := stalk.obj jordanLocalSystem
  u := monodromy.hom.app jordanLocalSystem - 𝟙 _
  v := 𝟙 _
  u_comp_v := Category.comp_id _

/-- The morphism `(𝟙, T − I)` of `Gl` from the gluing data of `j_*K` to that of `j_!K`. -/
def jLowerStarToShriek : Hom jLowerStarData jLowerShriekData where
  homU := 𝟙 _
  homY := monodromy.hom.app jordanLocalSystem - 𝟙 _
  u_comm := by simp only [jLowerStarData, jLowerShriekData, Functor.map_id, Category.id_comp]
  v_comm := by simp only [jLowerStarData, jLowerShriekData, Functor.map_id, Category.comp_id]

/-- The morphism is not zero: `T − I` sends `(0, 1)` to `(1, 0)` on the Jordan block. -/
theorem jLowerStarToShriek_homY_apply :
    (jLowerStarToShriek.homY).hom ((0, 1) : ℚ × ℚ) = (1, 0) := by
  change (ModuleCat.ofHom (jordanLocalSystem.ρ (Multiplicative.ofAdd 1)) -
    𝟙 (ModuleCat.of ℚ jordanLocalSystem)).hom ((0, 1) : ℚ × ℚ) = (1, 0)
  rw [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_ofHom, ModuleCat.hom_id]
  simp [jordanLocalSystem, jordanUnit, jordanNil]

/-- Hence `(𝟙, T − I)` is not the zero morphism on the `Ψ` side. -/
theorem jLowerStarToShriek_homY_ne_zero : jLowerStarToShriek.homY ≠ 0 := by
  intro h
  have := jLowerStarToShriek_homY_apply
  rw [h] at this
  have h0 : (0 : ℚ × ℚ) = (1, 0) := this
  exact zero_ne_one (congrArg (_root_.Prod.fst : ℚ × ℚ → ℚ) h0)

end CategoryTheory.BeilinsonGluing

namespace CategoryTheory.Triangulated.NearbyCycleDatum

variable {DY : Type*} [Category DY] [Preadditive DY] [HasZeroObject DY] [HasShift DY ℤ]
  [∀ n : ℤ, (shiftFunctor DY n).Additive] [Pretriangulated DY]
  {DX : Type*} [Category DX] [Preadditive DX] [HasZeroObject DX] [HasShift DX ℤ]
  [∀ n : ℤ, (shiftFunctor DX n).Additive] [Pretriangulated DX]
  {DU : Type*} [Category DU] [Preadditive DU] [HasZeroObject DU] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- `(T − I)[1]` kills the natural map `i^*j_*K ⟶ Ψ^u_f(K)[1]` (consecutive maps of a
distinguished triangle). -/
theorem toNearbyCycles_comp_monodromy_sub_one (N : NearbyCycleDatum DY DX DU) (K : DU) :
    N.toNearbyCycles.app K ≫
      (shiftFunctor DY (1 : ℤ)).map (N.monodromy.hom.app K - 𝟙 _) = 0 := by
  obtain ⟨h, hT⟩ := N.exists_triangle K
  exact comp_distTriang_mor_zero₁₂ _ hT

/-- Unipotency: `T − I` is an isomorphism of `Ψ^u_f(K)` only if `Ψ^u_f(K) = 0`. -/
theorem isZero_of_isIso_monodromy_sub_one (N : NearbyCycleDatum DY DX DU) (K : DU)
    (h : IsIso (N.monodromy.hom.app K - 𝟙 _)) : IsZero (N.nearbyCycles.obj K) := by
  rw [IsZero.iff_id_eq_zero]
  by_contra h₀
  have : Nontrivial (End (N.nearbyCycles.obj K)) := ⟨⟨𝟙 _, 0, h₀⟩⟩
  exact IsNilpotent.not_isUnit (x := (N.monodromy.hom.app K - 𝟙 _ : End _))
    (N.isNilpotent_monodromy_sub_one K) ((isUnit_iff_isIso _).2 h)

variable (N : NearbyCycleDatum DY DX DU)

/-- The triangle `i_*Ψ^u_f(K) ⟶ Ξ(K) ⟶ j_*K ⟶ i_*Ψ^u_f(K)[1]` is distinguished. -/
theorem maximalExtensionTriangle_distinguished (K : DU) :
    N.maximalExtensionTriangle K ∈ distTriang DX :=
  (distinguished_cocone_triangle₂ (N.extensionClass K)).choose_spec.choose_spec.choose_spec

/-- The extension class `j_*K ⟶ i_*Ψ^u_f(K)[1]` of `Ξ(K)` corresponds, under `i^* ⊣ i_*` and
`i_*(Ψ[1]) ≅ (i_*Ψ)[1]`, to the natural map `i^*j_*K ⟶ Ψ^u_f(K)[1]`. -/
theorem homEquiv_symm_maximalExtensionTriangle_mor₃ (K : DU) :
    (N.adjI.homEquiv _ _).symm ((N.maximalExtensionTriangle K).mor₃ ≫
      (N.iLowerStar.commShiftIso (1 : ℤ)).inv.app (N.nearbyCycles.obj K)) =
      N.toNearbyCycles.app K := by
  change (N.adjI.homEquiv (N.jLowerStar.obj K) _).symm (N.extensionClass K ≫
    (N.iLowerStar.commShiftIso (1 : ℤ)).inv.app (N.nearbyCycles.obj K)) = _
  rw [extensionClass, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  exact Equiv.symm_apply_apply _ _

/-- Away from the nearby cycles (`Ψ^u_f(K) = 0`) the maximal extension is `j_*K`. -/
theorem nonempty_maximalExtension_iso_of_isZero (K : DU) (hK : IsZero (N.nearbyCycles.obj K)) :
    Nonempty (N.maximalExtension K ≅ N.jLowerStar.obj K) := by
  have : N.iLowerStar.IsRightAdjoint := ⟨_, ⟨N.adjI⟩⟩
  have h₁ : IsZero (N.maximalExtensionTriangle K).obj₁ := Functor.map_isZero _ hK
  have hI : IsIso (N.maximalExtensionTriangle K).mor₂ :=
    (Triangle.isZero₁_iff_isIso₂ _ (N.maximalExtensionTriangle_distinguished K)).1 h₁
  exact ⟨@asIso _ _ _ _ (N.maximalExtensionTriangle K).mor₂ hI⟩

/-- The maximal extension restricts to `K` on `U = X ∖ X₀`: `j^*Ξ(K) ≅ K` (apply `j^*` to the
triangle, then `j^*i_* = 0` and `j^*j_* ≅ 𝟭`). -/
theorem nonempty_jUpperStar_maximalExtension_iso (K : DU) :
    Nonempty (N.jUpperStar.obj (N.maximalExtension K) ≅ K) := by
  have hT := N.jUpperStar.map_distinguished _ (N.maximalExtensionTriangle_distinguished K)
  have h₁ : IsZero (N.jUpperStar.mapTriangle.obj (N.maximalExtensionTriangle K)).obj₁ :=
    N.isZero_jUpperStar_iLowerStar _
  have hI := (Triangle.isZero₁_iff_isIso₂ _ hT).1 h₁
  have : IsIso N.adjJ.counit := N.isIso_adjJ_counit
  exact ⟨@asIso _ _ _ _ _ hI ≪≫ @asIso _ _ _ _ (N.adjJ.counit.app K)
    (NatIso.isIso_app_of_isIso _ K)⟩

end CategoryTheory.Triangulated.NearbyCycleDatum
