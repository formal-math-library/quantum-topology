import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.Mukai.IdealModule
import Canon.Lemmas.ClassicalLanglands.Mukai.Rigidity
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorSections
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Proper subvarieties on which a divisor pairs trivially

Let an ideal sheaf cut out a closed subscheme with affine open complement `U`. If the pullbacks of
the ideal along two morphisms from a proper integral scheme over a field have trivial tensor
product and both morphisms send some point into `U`, then the first sends everything to a single
point of `U`. With `g'` the composite of an inclusion `g` with inversion this makes the kernel
`K(L)` of the line bundle of an affine open finite.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.apply_eq_of_tensorObj_iso_unit`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

namespace Modules

/-- The function which a map to the structure sheaf assigns to a section. -/
abbrev funApp {M : X.Modules} (φ : M ⟶ structureModule X) (U : X.Opens) (m : Γ(M, U)) : Γ(X, U) :=
  φ.app U m

theorem funApp_smul {M : X.Modules} (φ : M ⟶ structureModule X) (U : X.Opens) (r : Γ(X, U))
    (m : Γ(M, U)) : funApp φ U (r • m) = r * funApp φ U m :=
  φ.app_smul r m

theorem resRing_funApp {M : X.Modules} (φ : M ⟶ structureModule X) {U V : X.Opens} (h : V ≤ U)
    (m : Γ(M, U)) : resRing h (funApp φ U m) = funApp φ V (sectionRes M h m) :=
  congr($(φ.mapPresheaf.naturality (homOfLE h).op) m).symm

/-- The structure sheaf's evaluation at a point, as a map to a skyscraper module. -/
abbrev evalPoint (x : X) : structureModule X ⟶
    (pushforward (X.fromSpecResidueField x)).obj (structureModule (Spec (X.residueField x))) :=
  unitToPushforward (X.fromSpecResidueField x)

theorem fromSpecResidueField_app_eq_zero_iff {x : X} {U : X.Opens} {a : Γ(X, U)} :
    (X.fromSpecResidueField x).app U a = 0 ↔ x ∉ X.basicOpen a := by
  rw [← basicOpen_eq_bot_iff, ← preimage_basicOpen]
  refine ⟨fun h hx => ?_, fun h => Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun s hs => h ?_)⟩
  · obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
    have hs : s ∈ X.fromSpecResidueField x ⁻¹ᵁ X.basicOpen a := by
      change X.fromSpecResidueField x s ∈ X.basicOpen a
      rwa [fromSpecResidueField_apply]
    rw [h] at hs
    exact hs
  · rwa [← fromSpecResidueField_apply x s]

theorem comp_evalPoint_eq_zero_iff {M : X.Modules} (φ : M ⟶ structureModule X) (x : X) :
    φ ≫ evalPoint x = 0 ↔ ∀ (U : X.Opens) (m : Γ(M, U)), x ∉ X.basicOpen (funApp φ U m) := by
  refine ⟨fun h U m => fromSpecResidueField_app_eq_zero_iff.1 congr(Hom.app $h U m),
    fun h => hom_ext _ _ fun U => ?_⟩
  ext m
  exact fromSpecResidueField_app_eq_zero_iff.2 (h U m)

/-- If two maps to the structure sheaf of a proper integral scheme over a field, from modules with
trivial tensor product, are non-zero at one point, then the first is non-zero at every point. -/
theorem exists_mem_basicOpen_of_tensorObj_iso_unit [IsIntegral X] {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [UniversallyClosed p] {L₁ L₂ : X.Modules}
    (σ₁ : L₁ ⟶ structureModule X) (σ₂ : L₂ ⟶ structureModule X)
    (e : tensorObj L₁ L₂ ≅ structureModule X) {x₀ : X}
    (h₁ : ∃ (U : X.Opens) (m : Γ(L₁, U)), x₀ ∈ X.basicOpen (funApp σ₁ U m))
    (h₂ : ∃ (U : X.Opens) (n : Γ(L₂, U)), x₀ ∈ X.basicOpen (funApp σ₂ U n)) (x : X) :
    ∃ (U : X.Opens) (m : Γ(L₁, U)), x ∈ X.basicOpen (funApp σ₁ U m) := by
  let Φ : tensorObj L₁ L₂ ⟶ structureModule X := tensorDesc
    (fun U => LinearMap.mk₂ Γ(X, U)
      (fun m n => (show Γ(structureModule X, U) from funApp σ₁ U m * funApp σ₂ U n))
      (fun m m' n => (congrArg (fun z : Γ(X, U) => z * funApp σ₂ U n)
        ((σ₁.app U).hom.map_add m m')).trans (add_mul (funApp σ₁ U m) (funApp σ₁ U m') _))
      (fun r m n => (congrArg (fun z : Γ(X, U) => z * funApp σ₂ U n)
        (funApp_smul σ₁ U r m)).trans (mul_assoc _ _ _))
      (fun m n n' => (congrArg (fun z : Γ(X, U) => funApp σ₁ U m * z)
        ((σ₂.app U).hom.map_add n n')).trans (mul_add _ (funApp σ₂ U n) (funApp σ₂ U n')))
      (fun r m n => (congrArg (fun z : Γ(X, U) => funApp σ₁ U m * z)
        (funApp_smul σ₂ U r n)).trans (mul_left_comm _ _ _)))
    (fun U V h m n => (map_mul (resRing h) _ _).trans
      (congr_arg₂ (· * ·) (resRing_funApp σ₁ h m) (resRing_funApp σ₂ h n)))
  have hΦ : ∀ (U : X.Opens) (m : Γ(L₁, U)) (n : Γ(L₂, U)),
      funApp Φ U (tmul m n) = funApp σ₁ U m * funApp σ₂ U n :=
    fun U m n => ClassicalLanglands.CurveBridge.tensorDesc_app_tmul _ _ m n
  let c : structureModule X ⟶ structureModule X := e.inv ≫ Φ
  let a : Γ(X, ⊤) := funApp c ⊤ (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤)))
  have hc : ∀ (U : X.Opens) (r : Γ(structureModule X, U)),
      funApp c U r = (show Γ(X, U) from r) * resRing (le_top (a := U)) a := by
    intro U r
    have hr : r = (show Γ(X, U) from r) •
        sectionRes (structureModule X) (le_top (a := U))
          (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤))) := by
      change _ = (show Γ(X, U) from r) * resRing (le_top (a := U)) 1
      rw [map_one, mul_one]
    conv_lhs => rw [hr]
    rw [funApp_smul, ← resRing_funApp]
  have ha : a ≠ 0 := by
    obtain ⟨U, m, hm⟩ := h₁
    obtain ⟨V, n, hn⟩ := h₂
    intro ha
    let W := U ⊓ V
    have hx : x₀ ∈ W := ⟨X.basicOpen_le _ hm, X.basicOpen_le _ hn⟩
    let z := tmul (sectionRes L₁ (inf_le_left : W ≤ U) m) (sectionRes L₂ (inf_le_right : W ≤ V) n)
    have hz : funApp Φ W z = 0 := by
      have hfac : Φ = e.hom ≫ c := by simp [c]
      rw [hfac]
      refine (hc W _).trans ?_
      rw [ha, map_zero, mul_zero]
    rw [hΦ, ← resRing_funApp, ← resRing_funApp] at hz
    have hmem : x₀ ∈ X.basicOpen (resRing (inf_le_left : W ≤ U) (funApp σ₁ U m) *
        resRing (inf_le_right : W ≤ V) (funApp σ₂ V n)) := by
      rw [basicOpen_mul, basicOpen_res, basicOpen_res]
      exact ⟨⟨hx, hm⟩, ⟨hx, hn⟩⟩
    rw [hz, basicOpen_zero] at hmem
    exact hmem
  by_contra! hx
  have hΦx : Φ ≫ evalPoint x = 0 := tensorObj_hom_ext fun U m n => by
    refine (fromSpecResidueField_app_eq_zero_iff (a := funApp Φ U (tmul m n))).2 ?_
    rw [hΦ, basicOpen_mul]
    exact fun h => hx U m h.1
  have hcx : c ≫ evalPoint x = 0 := by simp [c, hΦx]
  refine (comp_evalPoint_eq_zero_iff c x).1 hcx ⊤
    (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤))) ?_
  let := (isField_of_universallyClosed k p).toField
  change x ∈ X.basicOpen a
  rw [basicOpen_of_isUnit _ (Ne.isUnit ha)]
  trivial

end Modules

namespace IdealSheafData

variable (I : Y.IdealSheafData) (g : X ⟶ Y)

/-- The pullback of an ideal sheaf as a module, mapped to the structure sheaf. -/
abbrev pullbackCosection : (Modules.pullback g).obj I.toModule ⟶ Modules.structureModule X :=
  ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (I.toModuleι ≫ Modules.unitToPushforward g)

/-- The pullback of an ideal vanishes at the points over its subscheme. -/
theorem notMem_basicOpen_pullbackCosection {x : X} (hx : g x ∈ I.support) (U : X.Opens)
    (m : Γ((Modules.pullback g).obj I.toModule, U)) :
    x ∉ X.basicOpen (Modules.funApp (I.pullbackCosection g) U m) := by
  revert U m
  rw [← Modules.comp_evalPoint_eq_zero_iff, ← Adjunction.homEquiv_naturality_right_symm]
  have h0 : (I.toModuleι ≫ Modules.unitToPushforward g) ≫
      (Modules.pushforward g).map (Modules.evalPoint x) = 0 := by
    refine Modules.hom_ext _ _ fun U => ?_
    ext m
    refine (Modules.fromSpecResidueField_app_eq_zero_iff (x := x)
      (a := g.app U (Modules.funApp I.toModuleι U m))).2 ?_
    rw [← preimage_basicOpen]
    intro hx'
    obtain ⟨z, hz⟩ : g x ∈ Set.range I.subschemeι := by rw [I.range_subschemeι]; exact hx
    have hz' : z ∈ I.subschemeι ⁻¹ᵁ Y.basicOpen (Modules.funApp I.toModuleι U m) := by
      change I.subschemeι z ∈ Y.basicOpen _
      rw [hz]; exact hx'
    rw [preimage_basicOpen, (I.mem_range_toModuleι_app _).1 ⟨m, rfl⟩, basicOpen_zero] at hz'
    exact hz'
  rw [h0, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

/-- Away from the subscheme the pullback of an ideal takes the value one. -/
theorem exists_mem_basicOpen_pullbackCosection {x : X} (hx : g x ∉ I.support) :
    ∃ (U : X.Opens) (m : Γ((Modules.pullback g).obj I.toModule, U)),
      x ∈ X.basicOpen (Modules.funApp (I.pullbackCosection g) U m) := by
  let U₀ : Y.Opens := I.support.compl
  obtain ⟨t, ht⟩ := (I.bijective_toModuleι_app (U := U₀) disjoint_compl_left).2
    (show Γ(Modules.structureModule Y, U₀) from (1 : Γ(Y, U₀)))
  refine ⟨g ⁻¹ᵁ U₀, Modules.pullbackSec g I.toModule U₀ t, ?_⟩
  have heq : Modules.funApp (I.pullbackCosection g) (g ⁻¹ᵁ U₀)
      (Modules.pullbackSec g I.toModule U₀ t) = g.app U₀ (Modules.funApp I.toModuleι U₀ t) :=
    congr(Modules.Hom.app $(((Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _
      (I.pullbackCosection g)).symm.trans
      (((Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply
        (I.toModuleι ≫ Modules.unitToPushforward g))) U₀ t)
  rw [heq, show Modules.funApp I.toModuleι U₀ t = 1 from ht, map_one,
    basicOpen_of_isUnit _ isUnit_one]
  exact hx

variable {I}

/-- **A proper subvariety on which a divisor pairs trivially is a point**: if the complement of
the subscheme is affine, the pullbacks of its ideal along `g` and `g'` from a proper integral
scheme have trivial tensor product and some point is sent into the complement by both, then `g`
is constant on points. -/
theorem apply_eq_of_tensorObj_iso_unit [IsIntegral X] {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [UniversallyClosed p] {V : Y.Opens} (hV : IsAffineOpen V)
    (hI : (I.support : Set Y) = (V : Set Y)ᶜ) (g g' : X ⟶ Y)
    (e : Modules.tensorObj ((Modules.pullback g).obj I.toModule)
      ((Modules.pullback g').obj I.toModule) ≅ Modules.structureModule X)
    {x₀ : X} (h : g x₀ ∈ V) (h' : g' x₀ ∈ V) (x : X) : g x = g x₀ := by
  have hnot : ∀ y, y ∈ V ↔ y ∉ I.support := fun y => by
    change y ∈ V ↔ y ∉ (I.support : Set Y)
    rw [hI, Set.mem_compl_iff, not_not, SetLike.mem_coe]
  have key : ∀ y, g y ∈ V := fun y => (hnot _).2 fun hy => by
    obtain ⟨U, m, hm⟩ := Modules.exists_mem_basicOpen_of_tensorObj_iso_unit p
      (I.pullbackCosection g) (I.pullbackCosection g') e
      (I.exists_mem_basicOpen_pullbackCosection g ((hnot _).1 h))
      (I.exists_mem_basicOpen_pullbackCosection g' ((hnot _).1 h')) y
    exact I.notMem_basicOpen_pullbackCosection g hy U m hm
  have : IsAffine V := hV
  have hrange : Set.range g ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨y, rfl⟩; exact key y
  have := apply_eq_of_isAffine_of_universallyClosed p (IsOpenImmersion.lift V.ι g hrange) x x₀
  simpa only [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac] using congrArg V.ι this

end IdealSheafData

end AlgebraicGeometry.Scheme
