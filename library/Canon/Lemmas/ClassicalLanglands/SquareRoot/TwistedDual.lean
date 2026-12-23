import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# The dual of a twisted bundle

For a module `M`, a line bundle `L` and a map `ε : Ω → L ⊗ L` there is the map
`(M ⊗ L)^∨ ⊗ Ω → M^∨ ⊗ L` that feeds one factor of `L` to the functional. It commutes with
inverse images, and is an isomorphism if `M` is a vector bundle and `ε` an isomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.contractHom`: the map `(M ⊗ L)^∨ ⊗ L → M^∨`.
* `AlgebraicGeometry.Scheme.Modules.dualTwistHom`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_dualTwistHom`.
* `AlgebraicGeometry.Scheme.Modules.dualTwistHom_pullback`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge (IsFrame HasFrames exists_frame_of_isVectorBundle
  tensorMap_app_tmul tensorDesc_app_tmul)

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A functional on `M ⊗ L` and a section of `L` give a functional on `M`. -/
def contractFunctional {M L : X.Modules} {U : X.Opens}
    (φ : functionals (Scheme.Modules.tensorObj M L) U) (l : Γ(L, U)) : functionals M U :=
  ⟨fun V =>
    { toFun := fun m => φ.1 V (tmul m (sectionRes L V.2 l))
      map_add' := fun m m' => by
        rw [add_tmul_left, map_add]
      map_smul' := fun r m => by
        rw [smul_tmul_left, LinearMap.map_smul, RingHom.id_apply] },
    fun V W hV h m => by
      refine (φ.2 V W hV h (tmul m (sectionRes L hV l))).trans ?_
      rw [res_tmul, sectionRes_sectionRes]
      rfl⟩

theorem contractFunctional_apply {M L : X.Modules} {U : X.Opens}
    (φ : functionals (Scheme.Modules.tensorObj M L) U) (l : Γ(L, U))
    (V : {V : X.Opens // V ≤ U}) (m : Γ(M, V.1)) :
    (contractFunctional φ l).1 V m = φ.1 V (tmul m (sectionRes L V.2 l)) :=
  rfl

/-- The map `(M ⊗ L)^∨ ⊗ L → M^∨` that feeds a section of `L` to a functional. -/
def contractHom (M L : X.Modules) :
    Scheme.Modules.tensorObj (dual (Scheme.Modules.tensorObj M L)) L ⟶ dual M :=
  tensorDesc
    (fun U => LinearMap.mk₂ Γ(X, U)
      (fun (φ : functionals (Scheme.Modules.tensorObj M L) U) l =>
        (show Γ(dual M, U) from contractFunctional φ l))
      (fun φ ψ l => rfl)
      (fun r φ l => rfl)
      (fun φ l l' => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
        show φ.1 V (tmul m (sectionRes L V.2 (l + l'))) =
          φ.1 V (tmul m (sectionRes L V.2 l)) + φ.1 V (tmul m (sectionRes L V.2 l'))
        rw [map_add, tmul_add_right, map_add])
      (fun r φ l => Subtype.ext <| funext fun V => LinearMap.ext fun m => by
        show φ.1 V (tmul m (sectionRes L V.2 (r • l))) =
          resRing V.2 r * φ.1 V (tmul m (sectionRes L V.2 l))
        rw [sectionRes_smul, tmul_smul_right, LinearMap.map_smul, smul_eq_mul]))
    fun U V h φ l => Subtype.ext <| funext fun W => LinearMap.ext fun m => by
      show φ.1 ⟨W.1, _⟩ (tmul m (sectionRes L _ l)) =
        φ.1 ⟨W.1, _⟩ (tmul m (sectionRes L W.2 (sectionRes L h l)))
      rw [sectionRes_sectionRes]

theorem contractHom_tmul {M L : X.Modules} {U : X.Opens}
    (φ : Γ(dual (Scheme.Modules.tensorObj M L), U)) (l : Γ(L, U)) :
    (contractHom M L).app U (tmul φ l) = contractFunctional φ l :=
  tensorDesc_app_tmul _ _ φ l

/-- For a vector bundle and a line bundle the contraction is an isomorphism. -/
theorem isIso_contractHom {M L : X.Modules} (hM : M.IsVectorBundle)
    (hL : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin 1 → Γ(L, U)), IsFrame L e) :
    IsIso (contractHom M L) := by
  classical
  refine isIso_of_frames _ fun x => ?_
  obtain ⟨U₁, h₁, n, e, he⟩ := exists_frame_of_isVectorBundle hM x
  obtain ⟨U₂, h₂, l, hl⟩ := hL x
  have he' := he.restrict (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  have hl' := hl.restrict (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  let ε : Fin n ≃ (Fin n × Fin 1) × Fin 1 :=
    ⟨fun i => ((i, 0), 0), fun p => p.1.1, fun _ => rfl,
      fun _ => Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) (Subsingleton.elim _ _)⟩
  refine ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, Fin n, inferInstance, _,
    ((he'.tmul hl').isFrame_dualFrame.tmul hl').reindex ε, ?_⟩
  refine (congrArg (IsFrame _) (funext fun i => ?_)).mpr he'.isFrame_dualFrame
  refine (contractHom_tmul _ _).trans (Subtype.ext <| funext fun V => ?_)
  refine (he'.basis V.2).ext fun j => ?_
  rw [he'.basis_apply]
  refine Eq.trans ?_ (he'.dualFrame_apply i j V).symm
  show ((he'.tmul hl').dualFrame (i, (0 : Fin 1))).1 V
    (tmul (sectionRes M V.2 _) (sectionRes L V.2 _)) = _
  rw [← res_tmul]
  refine ((he'.tmul hl').dualFrame_apply (i, 0) (j, 0) V).trans ?_
  simp

section Pullback

variable (g : X ⟶ Y)

/-- Functionals on an inverse image agree if they agree on pulled back sections. -/
theorem functionals_pullback_ext {M : Y.Modules} {U : Y.Opens}
    {ψ ψ' : functionals ((pullback g).obj M) (g ⁻¹ᵁ U)}
    (h : ∀ (V : Y.Opens) (hV : V ≤ U) (m : Γ(M, V)),
      ψ.1 ⟨g ⁻¹ᵁ V, g.preimage_mono hV⟩ (pullbackSec g M V m) =
        ψ'.1 ⟨g ⁻¹ᵁ V, g.preimage_mono hV⟩ (pullbackSec g M V m)) : ψ = ψ' := by
  have key : functionalWithin ψ = functionalWithin ψ' := by
    refine pullback_sec_hom_ext fun V m => ?_
    show ψ.1 ⟨g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U, inf_le_right⟩
        (sectionRes _ (g.preimage_mono inf_le_left) (pullbackSec g M V m)) =
      ψ'.1 ⟨g ⁻¹ᵁ V ⊓ g ⁻¹ᵁ U, inf_le_right⟩
        (sectionRes _ (g.preimage_mono inf_le_left) (pullbackSec g M V m))
    rw [res_pullbackSec g M (inf_le_left : V ⊓ U ≤ V)]
    exact h (V ⊓ U) inf_le_right _
  refine Subtype.ext <| funext fun W => LinearMap.ext fun t => ?_
  have hW : W.1 ≤ W.1 ⊓ g ⁻¹ᵁ U := le_inf le_rfl W.2
  have hv : ∀ χ : functionals ((pullback g).obj M) (g ⁻¹ᵁ U),
      χ.1 W t = resRing hW ((functionalWithin χ).app W.1 t) := fun χ => by
    refine Eq.trans ?_ (χ.2 _ _ inf_le_right hW _).symm
    rw [sectionRes_sectionRes, sectionRes_self]
  rw [hv, hv, key]

/-- Maps from an inverse image of a tensor product to the dual of an inverse image agree if their
values at pulled back sections do. -/
theorem pullback_tensor_dual_hom_ext {A B M : Y.Modules}
    {φ ψ : (pullback g).obj (Scheme.Modules.tensorObj A B) ⟶ dual ((pullback g).obj M)}
    (h : ∀ (U : Y.Opens) (a : Γ(A, U)) (b : Γ(B, U)) (m : Γ(M, U)),
      (show functionals ((pullback g).obj M) (g ⁻¹ᵁ U) from
          φ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul a b))).1 ⟨g ⁻¹ᵁ U, le_rfl⟩
            (pullbackSec g M U m) =
        (show functionals ((pullback g).obj M) (g ⁻¹ᵁ U) from
          ψ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul a b))).1 ⟨g ⁻¹ᵁ U, le_rfl⟩
            (pullbackSec g M U m)) : φ = ψ := by
  refine pullback_tensor_hom_ext fun U a b => functionals_pullback_ext g fun V hV m => ?_
  have e : ∀ χ : (pullback g).obj (Scheme.Modules.tensorObj A B) ⟶ dual ((pullback g).obj M),
      sectionRes (dual ((pullback g).obj M)) (g.preimage_mono hV)
          (χ.app (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul a b))) =
        χ.app (g ⁻¹ᵁ V) (pullbackSec g _ V (tmul (sectionRes A hV a) (sectionRes B hV b))) :=
    fun χ => by rw [← app_sectionRes, res_pullbackSec, res_tmul]
  have hm := h V (sectionRes A hV a) (sectionRes B hV b) m
  rw [← e φ, ← e ψ] at hm
  exact hm

/-- The contraction commutes with inverse images. -/
theorem contractHom_pullback {M L : Y.Modules} {M' L' : X.Modules}
    (a : (pullback g).obj M ⟶ M') (b : (pullback g).obj L ⟶ L')
    (x : (pullback g).obj (dual (Scheme.Modules.tensorObj M L)) ⟶
      dual (Scheme.Modules.tensorObj M' L'))
    (hx : x ≫ dualMap (tensorPullback g M L ≫ tensorMap a b) = dualPullback g _) :
    (pullback g).map (contractHom M L) ≫ dualPullback g M =
      tensorPullback g _ _ ≫ tensorMap x b ≫ contractHom M' L' ≫ dualMap a := by
  refine pullback_tensor_dual_hom_ext g fun U φ l m => ?_
  let φ' := x.app (g ⁻¹ᵁ U) (pullbackSec g _ U φ)
  let l' := b.app (g ⁻¹ᵁ U) (pullbackSec g L U l)
  let m' := a.app (g ⁻¹ᵁ U) (pullbackSec g M U m)
  have hl : ((pullback g).map (contractHom M L) ≫ dualPullback g M).app (g ⁻¹ᵁ U)
      (pullbackSec g _ U (tmul φ l)) =
        (dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g _ U (contractFunctional φ l)) :=
    (pullback_map_comp_pullbackSec g _ _ _).trans
      (congrArg (fun z => (dualPullback g M).app _ (pullbackSec g _ U z)) (contractHom_tmul φ l))
  have hr : (tensorPullback g _ _ ≫ tensorMap x b ≫ contractHom M' L' ≫ dualMap a).app
      (g ⁻¹ᵁ U) (pullbackSec g _ U (tmul φ l)) =
        (dualMap a).app (g ⁻¹ᵁ U) (contractFunctional φ' l') :=
    (congrArg ((tensorMap x b ≫ contractHom M' L' ≫ dualMap a).app (g ⁻¹ᵁ U))
      (tensorPullback_pullbackSec g φ l)).trans
      ((congrArg ((contractHom M' L' ≫ dualMap a).app (g ⁻¹ᵁ U)) (tensorMap_app_tmul x b _ _)).trans
        (congrArg ((dualMap a).app (g ⁻¹ᵁ U)) (contractHom_tmul φ' l')))
  refine ((congrArg (fun z : functionals _ _ => z.1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (pullbackSec g M U m))
    hl).trans ?_).trans (congrArg (fun z : functionals _ _ => z.1 ⟨g ⁻¹ᵁ U, le_rfl⟩
      (pullbackSec g M U m)) hr).symm
  refine (dualPullback_pullbackSec_apply g m _).trans ?_
  show g.app U ((show functionals _ U from φ).1 ⟨U, le_rfl⟩ (tmul m (sectionRes L le_rfl l))) =
    (show functionals _ (g ⁻¹ᵁ U) from φ').1 ⟨g ⁻¹ᵁ U, le_rfl⟩
      (tmul m' (sectionRes L' le_rfl l'))
  rw [sectionRes_self, sectionRes_self]
  refine (dualPullback_pullbackSec_apply g (tmul m l) φ).symm.trans ?_
  rw [← hx]
  refine congrArg ((show functionals _ (g ⁻¹ᵁ U) from φ').1 ⟨g ⁻¹ᵁ U, le_rfl⟩) ?_
  exact (congrArg ((tensorMap a b).app (g ⁻¹ᵁ U)) (tensorPullback_pullbackSec g m l)).trans
    (tensorMap_app_tmul a b _ _)

/-- Associativity of tensor products commutes with inverse images. -/
theorem tensorAssocOfFrames_pullback {M N P : Y.Modules} {M' N' P' : X.Modules}
    (hM : HasFrames M) (hN : HasFrames N) (hP : HasFrames P) (hM' : HasFrames M')
    (hN' : HasFrames N') (hP' : HasFrames P') (a : (pullback g).obj M ⟶ M')
    (b : (pullback g).obj N ⟶ N') (c : (pullback g).obj P ⟶ P') :
    (pullback g).map (tensorAssocOfFrames hM hN hP).hom ≫ tensorPullback g _ _ ≫
        tensorMap a (tensorPullback g N P ≫ tensorMap b c) =
      tensorPullback g _ _ ≫ tensorMap (tensorPullback g M N ≫ tensorMap a b) c ≫
        (tensorAssocOfFrames hM' hN' hP').hom := by
  refine pullback_tensor_hom_ext₃ hM hN hP fun U m n p => ?_
  refine (pullback_map_comp_pullbackSec g _ _ _).trans ?_
  rw [tensorAssocOfFrames_tmul]
  refine (congrArg ((tensorMap a _).app (g ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g m (tmul n p))).trans ?_
  refine (tensorMap_app_tmul _ _ _ _).trans ?_
  refine (congrArg (tmul _) ((congrArg ((tensorMap b c).app (g ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g n p)).trans (tensorMap_app_tmul b c _ _))).trans ?_
  refine (tensorAssocOfFrames_tmul hM' hN' hP' _ _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg
    ((tensorMap (tensorPullback g M N ≫ tensorMap a b) c ≫
      (tensorAssocOfFrames hM' hN' hP').hom).app (g ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g (tmul m n) p)).symm
  refine congrArg ((tensorAssocOfFrames hM' hN' hP').hom.app (g ⁻¹ᵁ U)) ?_
  refine (congrArg (tmul · _) ?_).trans (tensorMap_app_tmul _ _ _ _).symm
  exact ((congrArg ((tensorMap a b).app (g ⁻¹ᵁ U))
    (tensorPullback_pullbackSec g m n)).trans (tensorMap_app_tmul a b _ _)).symm

end Pullback

/-- For `ε : Ω → L ⊗ L`, the map `(M ⊗ L)^∨ ⊗ Ω → M^∨ ⊗ L`. -/
def dualTwistHom {M L Ω : X.Modules} (hM : HasFrames M) (hL : HasFrames L)
    (ε : Ω ⟶ Scheme.Modules.tensorObj L L) :
    Scheme.Modules.tensorObj (dual (Scheme.Modules.tensorObj M L)) Ω ⟶
      Scheme.Modules.tensorObj (dual M) L :=
  tensorMap (𝟙 _) ε ≫ (tensorAssocOfFrames (hM.tensorObj hL).dual hL hL).inv ≫
    tensorMap (contractHom M L) (𝟙 L)

/-- For a vector bundle, a line bundle `L` and `Ω ≅ L ⊗ L` the map
`(M ⊗ L)^∨ ⊗ Ω → M^∨ ⊗ L` is an isomorphism. -/
theorem isIso_dualTwistHom {M L Ω : X.Modules} (hM : M.IsVectorBundle)
    (hL : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin 1 → Γ(L, U)), IsFrame L e)
    (hM' : HasFrames M) (hL' : HasFrames L)
    (ε : Ω ⟶ Scheme.Modules.tensorObj L L) [IsIso ε] : IsIso (dualTwistHom hM' hL' ε) := by
  have := isIso_contractHom hM hL
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' inferInstance ?_)
  · exact ⟨tensorMap (𝟙 _) (inv ε), by
      rw [← tensorMap_comp, Category.comp_id, IsIso.hom_inv_id, tensorMap_id], by
      rw [← tensorMap_comp, Category.comp_id, IsIso.inv_hom_id, tensorMap_id]⟩
  · exact ⟨tensorMap (inv (contractHom M L)) (𝟙 L), by
      rw [← tensorMap_comp, Category.comp_id, IsIso.hom_inv_id, tensorMap_id], by
      rw [← tensorMap_comp, Category.comp_id, IsIso.inv_hom_id, tensorMap_id]⟩

/-- The map `(M ⊗ L)^∨ ⊗ Ω → M^∨ ⊗ L` commutes with inverse images. -/
theorem dualTwistHom_pullback (g : X ⟶ Y) {M L Ω : Y.Modules} {M' L' Ω' : X.Modules}
    (hM : HasFrames M) (hL : HasFrames L) (hM' : HasFrames M') (hL' : HasFrames L')
    (ε : Ω ⟶ Scheme.Modules.tensorObj L L) (ε' : Ω' ⟶ Scheme.Modules.tensorObj L' L')
    (a : (pullback g).obj M ⟶ M') (b : (pullback g).obj L ⟶ L')
    (c : (pullback g).obj Ω ⟶ Ω')
    (x : (pullback g).obj (dual (Scheme.Modules.tensorObj M L)) ⟶
      dual (Scheme.Modules.tensorObj M' L'))
    (hx : x ≫ dualMap (tensorPullback g M L ≫ tensorMap a b) = dualPullback g _)
    (hε : (pullback g).map ε ≫ tensorPullback g L L ≫ tensorMap b b = c ≫ ε') :
    (pullback g).map (dualTwistHom hM hL ε) ≫ tensorPullback g _ _ ≫
        tensorMap (dualPullback g M) b =
      tensorPullback g _ _ ≫ tensorMap x c ≫ dualTwistHom hM' hL' ε' ≫
        tensorMap (dualMap a) (𝟙 L') := by
  let D := tensorAssocOfFrames (hM.tensorObj hL).dual hL hL
  let D' := tensorAssocOfFrames (hM'.tensorObj hL').dual hL' hL'
  let m₀ := tensorPullback g (dual (Scheme.Modules.tensorObj M L)) L ≫ tensorMap x b
  -- the last factor
  have h₁ : (pullback g).map (tensorMap (contractHom M L) (𝟙 L)) ≫ tensorPullback g _ _ ≫
      tensorMap (dualPullback g M) b =
        tensorPullback g _ _ ≫ tensorMap m₀ b ≫ tensorMap (contractHom M' L') (𝟙 L') ≫
          tensorMap (dualMap a) (𝟙 L') := by
    rw [← Category.assoc, tensorPullback_natural, Category.assoc, ← tensorMap_comp,
      CategoryTheory.Functor.map_id, Category.id_comp, contractHom_pullback g a b x hx,
      ← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.comp_id]
    simp only [m₀, Category.assoc]
  -- associativity
  have h₂ : (pullback g).map D.inv ≫ tensorPullback g _ _ ≫ tensorMap m₀ b =
      tensorPullback g _ _ ≫ tensorMap x (tensorPullback g L L ≫ tensorMap b b) ≫ D'.inv := by
    rw [← cancel_epi ((pullback g).map D.hom), ← Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have h := tensorAssocOfFrames_pullback g (hM.tensorObj hL).dual hL hL
      (hM'.tensorObj hL').dual hL' hL' x b b
    refine Eq.trans ?_ (congrArg (· ≫ D'.inv) h.symm |>.trans ?_)
    · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) D'.hom_inv_id.symm).trans (Category.assoc _ _ _).symm))
    · simp only [Category.assoc]
      rfl
  -- the first factor
  have h₃ : (pullback g).map (tensorMap (𝟙 _) ε) ≫ tensorPullback g _ _ ≫
      tensorMap x (tensorPullback g L L ≫ tensorMap b b) =
        tensorPullback g _ _ ≫ tensorMap x c ≫ tensorMap (𝟙 _) ε' := by
    rw [← Category.assoc, tensorPullback_natural, Category.assoc, ← tensorMap_comp,
      CategoryTheory.Functor.map_id, Category.id_comp, hε, ← tensorMap_comp, Category.comp_id]
  rw [dualTwistHom, dualTwistHom, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, h₁]
  rw [reassoc_of% h₂, reassoc_of% h₃]
  simp only [Category.assoc]
  rfl

/-- With `D : N ≅ M^∨` and `D' : N' ≅ M'^∨` compatible with inverse images, so is the map
`(M ⊗ L)^∨ ⊗ Ω → N ⊗ L`. -/
theorem dualTwistHom_comp_pullback (g : X ⟶ Y) {M N L Ω : Y.Modules} {M' N' L' Ω' : X.Modules}
    (hM : HasFrames M) (hL : HasFrames L) (hM' : HasFrames M') (hL' : HasFrames L')
    (ε : Ω ⟶ Scheme.Modules.tensorObj L L) (ε' : Ω' ⟶ Scheme.Modules.tensorObj L' L')
    (a : (pullback g).obj M ⟶ M') [IsIso a] (b : (pullback g).obj L ⟶ L')
    (c : (pullback g).obj Ω ⟶ Ω')
    (x : (pullback g).obj (dual (Scheme.Modules.tensorObj M L)) ⟶
      dual (Scheme.Modules.tensorObj M' L'))
    (hx : x ≫ dualMap (tensorPullback g M L ≫ tensorMap a b) = dualPullback g _)
    (hε : (pullback g).map ε ≫ tensorPullback g L L ≫ tensorMap b b = c ≫ ε')
    (D : N ≅ dual M) (D' : N' ≅ dual M') (n : (pullback g).obj N ⟶ N')
    (hD : (pullback g).map D.hom ≫ dualPullback g M = n ≫ D'.hom ≫ dualMap a) :
    (pullback g).map (dualTwistHom hM hL ε ≫ tensorMap D.inv (𝟙 L)) ≫
        tensorPullback g N L ≫ tensorMap n b =
      tensorPullback g _ _ ≫ tensorMap x c ≫ dualTwistHom hM' hL' ε' ≫
        tensorMap D'.inv (𝟙 L') := by
  have hn : (pullback g).map D.inv ≫ n = dualPullback g M ≫ dualMap (inv a) ≫ D'.inv := by
    rw [← cancel_epi ((pullback g).map D.hom), ← Category.assoc, ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hD]
    refine ((Category.comp_id n).symm.trans (congrArg (n ≫ ·) ?_))
    rw [← Category.assoc (dualMap a), show dualMap a ≫ dualMap (inv a) = 𝟙 _ from
      (congrArg dualMap (IsIso.inv_hom_id a) : dualMap (inv a ≫ a) = dualMap (𝟙 _)),
      Category.id_comp, Iso.hom_inv_id]
  rw [Functor.map_comp, Category.assoc,
    ← Category.assoc ((pullback g).map (tensorMap D.inv (𝟙 L))), tensorPullback_natural,
    Category.assoc, ← tensorMap_comp, hn, CategoryTheory.Functor.map_id, Category.id_comp,
    show tensorMap (dualPullback g M ≫ dualMap (inv a) ≫ D'.inv) b =
      tensorMap (dualPullback g M) b ≫ tensorMap (dualMap (inv a) ≫ D'.inv) (𝟙 _) by
      rw [← tensorMap_comp, Category.comp_id],
    reassoc_of% (dualTwistHom_pullback g hM hL hM' hL' ε ε' a b c x hx hε)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← tensorMap_comp, Category.id_comp, ← Category.assoc,
    show dualMap a ≫ dualMap (inv a) = 𝟙 _ from
      (congrArg dualMap (IsIso.inv_hom_id a) : dualMap (inv a ≫ a) = dualMap (𝟙 _)),
    Category.id_comp]

/-- The compatibility of `(M ⊗ L)^∨ ⊗ Ω → N ⊗ L` with inverse images, with objects and maps
that are variables, equal to the standard ones by hypothesis, and an isomorphism
`g^*(M ⊗ L) ≅ M' ⊗ L'` in place of its standard value. -/
theorem map_dualTwistHom_of_eq (g : X ⟶ Y) {M N L Ω : Y.Modules} {M' N' L' Ω' : X.Modules}
    (hM : HasFrames M) (hL : HasFrames L) (hM' : HasFrames M') (hL' : HasFrames L')
    (ε : Ω ⟶ Scheme.Modules.tensorObj L L) (ε' : Ω' ⟶ Scheme.Modules.tensorObj L' L')
    (a : (pullback g).obj M ⟶ M') [IsIso a] (b : (pullback g).obj L ⟶ L')
    (c : (pullback g).obj Ω ⟶ Ω')
    (hε : (pullback g).map ε ≫ tensorPullback g L L ≫ tensorMap b b = c ≫ ε')
    (D : N ≅ dual M) (D' : N' ≅ dual M') (n : (pullback g).obj N ⟶ N')
    (hD : (pullback g).map D.hom ≫ dualPullback g M = n ≫ D'.hom ≫ dualMap a)
    {T S : Y.Modules} {T' S' : X.Modules} (hT : T = Scheme.Modules.tensorObj M L)
    (hT' : T' = Scheme.Modules.tensorObj M' L') (hS : S = Scheme.Modules.tensorObj N L)
    (hS' : S' = Scheme.Modules.tensorObj N' L')
    (e : Scheme.Modules.tensorObj (dual T) Ω ⟶ S)
    (he : HEq e (dualTwistHom hM hL ε ≫ tensorMap D.inv (𝟙 L)))
    (e' : Scheme.Modules.tensorObj (dual T') Ω' ⟶ S')
    (he' : HEq e' (dualTwistHom hM' hL' ε' ≫ tensorMap D'.inv (𝟙 L')))
    (s : (pullback g).obj S ⟶ S') (hs : HEq s (tensorPullback g N L ≫ tensorMap n b))
    (t : (pullback g).obj T ≅ T') (ht : HEq t.hom (tensorPullback g M L ≫ tensorMap a b))
    (c₀ : (pullback g).obj Ω ⟶ Ω') (hc : c₀ = c) :
    (pullback g).map e ≫ s =
      tensorPullback g _ _ ≫ tensorMap (dualPullback g T ≫ dualMap t.inv) c₀ ≫ e' := by
  subst hT hT' hS hS' hc
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq he'
  obtain rfl := eq_of_heq hs
  refine dualTwistHom_comp_pullback g hM hL hM' hL' ε ε' a b c₀ _ ?_ hε D D' n hD
  rw [← eq_of_heq ht, Category.assoc, show dualMap t.inv ≫ dualMap t.hom = 𝟙 _ from
    (congrArg dualMap t.hom_inv_id : dualMap (t.hom ≫ t.inv) = dualMap (𝟙 _)), Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
