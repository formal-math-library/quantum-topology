import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundle
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of functionals on a bundle on two charts

For a bundle on the two charts of a model, a functional over an open `W` is a compatible triple of
semilinear maps from the three modules to the functions on the traces of `W` on the charts and on
their intersection. Functionals form a sheaf of modules; one inside a chart is given there.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.dualSheaf`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.functional_ext₀`, `functional_ext₁`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y) (D : C.Bundle R)

/-- Restriction of functions to a smaller open. -/
abbrev fnRes {U V : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

theorem fnRes_fnRes {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(Y, U)) :
    fnRes h' (fnRes h x) = fnRes (h'.trans h) x := by
  rw [fnRes, fnRes, fnRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem fnRes_self {U : Y.Opens} (x : Γ(Y, U)) : fnRes le_rfl x = x :=
  ConcreteCategory.congr_hom (Y.presheaf.map_id (op U)) x

theorem fnRes_injective_of_le {U V : Y.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Injective (fnRes h) := fun x y e ↦ by
  rw [← fnRes_self x, ← fnRes_self y, ← fnRes_fnRes h h', e, fnRes_fnRes]

/-- The functions on the traces of an open on the charts and on their intersection, for each
element of the three modules. -/
abbrev Triple (W : Y.Opens) : Type u :=
  (D.M₀ →+ Γ(Y, W ⊓ M.U₀)) × (D.M₁ →+ Γ(Y, W ⊓ M.U₁)) × (D.M →+ Γ(Y, W ⊓ (M.U₀ ⊓ M.U₁)))

/-- The functionals over an open: compatible semilinear triples. -/
def functionals (W : Y.Opens) : AddSubgroup (M.Triple D W) where
  carrier := {φ |
    (∀ (a : R ⊗[k] C.A₀) (p : D.M₀), φ.1 (a • p) = fnRes inf_le_right (M.e₀ a) * φ.1 p) ∧
    (∀ (a : R ⊗[k] C.A₁) (p : D.M₁), φ.2.1 (a • p) = fnRes inf_le_right (M.e₁ a) * φ.2.1 p) ∧
    (∀ (a : R ⊗[k] C.A) (p : D.M), φ.2.2 (a • p) = fnRes inf_le_right (M.e a) * φ.2.2 p) ∧
    (∀ p : D.M₀, fnRes (inf_le_inf_left W inf_le_left) (φ.1 p) = φ.2.2 (D.ι₀ p)) ∧
    ∀ p : D.M₁, fnRes (inf_le_inf_left W inf_le_right) (φ.2.1 p) = φ.2.2 (D.ι₁ p)}
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨a₀, a₁, a, c₀, c₁⟩ := hφ
    obtain ⟨b₀, b₁, b, d₀, d₁⟩ := hψ
    exact ⟨fun r p ↦ by simp [a₀ r p, b₀ r p, mul_add], fun r p ↦ by simp [a₁ r p, b₁ r p, mul_add],
      fun r p ↦ by simp [a r p, b r p, mul_add], fun p ↦ by simp [c₀ p, d₀ p],
      fun p ↦ by simp [c₁ p, d₁ p]⟩
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp⟩
  neg_mem' {φ} hφ := by
    obtain ⟨a₀, a₁, a, c₀, c₁⟩ := hφ
    exact ⟨fun r p ↦ by simp [a₀ r p], fun r p ↦ by simp [a₁ r p], fun r p ↦ by simp [a r p],
      fun p ↦ by simp [c₀ p], fun p ↦ by simp [c₁ p]⟩

instance functionalsSMul (W : Y.Opens) : SMul Γ(Y, W) (M.functionals D W) where
  smul r φ := ⟨((AddMonoidHom.mulLeft (fnRes inf_le_left r)).comp φ.1.1,
      (AddMonoidHom.mulLeft (fnRes inf_le_left r)).comp φ.1.2.1,
      (AddMonoidHom.mulLeft (fnRes inf_le_left r)).comp φ.1.2.2), by
    obtain ⟨a₀, a₁, a, c₀, c₁⟩ := φ.2
    refine ⟨fun s p ↦ ?_, fun s p ↦ ?_, fun s p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
    · simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, a₀]
      exact mul_left_comm _ _ _
    · simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, a₁]
      exact mul_left_comm _ _ _
    · simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, a]
      exact mul_left_comm _ _ _
    · simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, map_mul,
        c₀, fnRes_fnRes]
    · simp only [AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft, Function.comp_apply, map_mul,
        c₁, fnRes_fnRes]⟩

variable {M D}

theorem smul_fst {W : Y.Opens} (r : Γ(Y, W)) (φ : M.functionals D W) (p : D.M₀) :
    (r • φ).1.1 p = fnRes inf_le_left r * φ.1.1 p := rfl

theorem smul_snd {W : Y.Opens} (r : Γ(Y, W)) (φ : M.functionals D W) (p : D.M₁) :
    (r • φ).1.2.1 p = fnRes inf_le_left r * φ.1.2.1 p := rfl

theorem smul_thd {W : Y.Opens} (r : Γ(Y, W)) (φ : M.functionals D W) (p : D.M) :
    (r • φ).1.2.2 p = fnRes inf_le_left r * φ.1.2.2 p := rfl

/-- Functionals are equal when their three maps are. -/
theorem functional_ext {W : Y.Opens} {φ ψ : M.functionals D W}
    (h₀ : ∀ p, φ.1.1 p = ψ.1.1 p) (h₁ : ∀ p, φ.1.2.1 p = ψ.1.2.1 p)
    (h : ∀ p, φ.1.2.2 p = ψ.1.2.2 p) : φ = ψ :=
  Subtype.ext (Prod.ext (AddMonoidHom.ext h₀)
    (Prod.ext (AddMonoidHom.ext h₁) (AddMonoidHom.ext h)))

variable (M D)

instance functionalsModule (W : Y.Opens) : Module Γ(Y, W) (M.functionals D W) where
  one_smul φ := functional_ext (fun _ ↦ by simp [smul_fst]) (fun _ ↦ by simp [smul_snd])
    (fun _ ↦ by simp [smul_thd])
  mul_smul r s φ := functional_ext (fun _ ↦ by simp [smul_fst, mul_assoc])
    (fun _ ↦ by simp [smul_snd, mul_assoc]) (fun _ ↦ by simp [smul_thd, mul_assoc])
  smul_zero r := functional_ext (fun _ ↦ by simp [smul_fst]) (fun _ ↦ by simp [smul_snd])
    (fun _ ↦ by simp [smul_thd])
  smul_add r φ ψ := functional_ext (fun _ ↦ by simp [smul_fst, mul_add])
    (fun _ ↦ by simp [smul_snd, mul_add]) (fun _ ↦ by simp [smul_thd, mul_add])
  add_smul r s φ := functional_ext (fun _ ↦ by simp [smul_fst, add_mul])
    (fun _ ↦ by simp [smul_snd, add_mul]) (fun _ ↦ by simp [smul_thd, add_mul])
  zero_smul φ := functional_ext (fun _ ↦ by simp [smul_fst]) (fun _ ↦ by simp [smul_snd])
    (fun _ ↦ by simp [smul_thd])

/-- Restriction of functionals. -/
def restrictFunctional {W W' : Y.Opens} (h : W' ≤ W) :
    M.functionals D W →+ M.functionals D W' :=
  AddMonoidHom.mk'
    (fun φ ↦ ⟨((fnRes (inf_le_inf_right M.U₀ h)).toAddMonoidHom.comp φ.1.1,
        (fnRes (inf_le_inf_right M.U₁ h)).toAddMonoidHom.comp φ.1.2.1,
        (fnRes (inf_le_inf_right (M.U₀ ⊓ M.U₁) h)).toAddMonoidHom.comp φ.1.2.2), by
      obtain ⟨a₀, a₁, a, c₀, c₁⟩ := φ.2
      refine ⟨fun r p ↦ ?_, fun r p ↦ ?_, fun r p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
      · simp [a₀, fnRes_fnRes]
      · simp [a₁, fnRes_fnRes]
      · simp [a, fnRes_fnRes]
      · simp [← c₀ p, fnRes_fnRes]
      · simp [← c₁ p, fnRes_fnRes]⟩)
    fun φ ψ ↦ functional_ext (fun _ ↦ by simp) (fun _ ↦ by simp) fun _ ↦ by simp

/-- The presheaf of groups of functionals. -/
def functionalsPresheaf : TopCat.Presheaf Ab.{u} Y where
  obj W := AddCommGrpCat.of (M.functionals D W.unop)
  map i := AddCommGrpCat.ofHom (M.restrictFunctional D i.unop.le)
  map_id _ := AddCommGrpCat.ext fun _ ↦ functional_ext (fun _ ↦ fnRes_self _)
    (fun _ ↦ fnRes_self _) fun _ ↦ fnRes_self _
  map_comp _ _ := AddCommGrpCat.ext fun _ ↦ functional_ext (fun _ ↦ (fnRes_fnRes _ _ _).symm)
    (fun _ ↦ (fnRes_fnRes _ _ _).symm) fun _ ↦ (fnRes_fnRes _ _ _).symm

theorem fnRes_eq_of_cover {ι : Type u} (V : ι → Y.Opens) {U : Y.Opens} {x y : Γ(Y, U)}
    (hV : U ≤ ⨆ i, V i) (h : ∀ i, fnRes (inf_le_left : U ⊓ V i ≤ U) x = fnRes inf_le_left y) :
    x = y :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨Y.presheaf, Y.IsSheaf⟩ : TopCat.Sheaf CommRingCat.{u} Y)
    (fun i ↦ U ⊓ V i) U (fun i ↦ homOfLE inf_le_left)
    (fun p hp ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hp)
      exact Opens.mem_iSup.2 ⟨i, hp, hi⟩) x y h

theorem isSheaf_functionalsPresheaf : TopCat.Presheaf.IsSheaf (M.functionalsPresheaf D) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι W s hs
  let O : TopCat.Sheaf CommRingCat.{u} Y := ⟨Y.presheaf, Y.IsSheaf⟩
  -- gluing of the values at one element on the trace on `U`
  have glue : ∀ (U : Y.Opens) (x : ∀ i, Γ(Y, W i ⊓ U)),
      (∀ i j, fnRes (inf_le_inf_right U (inf_le_left : W i ⊓ W j ≤ W i)) (x i) =
        fnRes (inf_le_inf_right U (inf_le_right : W i ⊓ W j ≤ W j)) (x j)) →
      ∃ g : Γ(Y, iSup W ⊓ U), ∀ i, fnRes (inf_le_inf_right U (le_iSup W i)) g = x i := by
    intro U x hx
    obtain ⟨g, hg, -⟩ := O.existsUnique_gluing' (fun i ↦ W i ⊓ U) (iSup W ⊓ U)
      (fun i ↦ homOfLE (inf_le_inf_right U (le_iSup W i)))
      (by rw [iSup_inf_eq]) x fun i j ↦ by
        have hle : (W i ⊓ U) ⊓ (W j ⊓ U) ≤ (W i ⊓ W j) ⊓ U :=
          le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right)
        have := congrArg (fnRes hle) (hx i j)
        rw [fnRes_fnRes, fnRes_fnRes] at this
        exact this
    exact ⟨g, hg⟩
  have eqOn : ∀ (U : Y.Opens) {x y : Γ(Y, iSup W ⊓ U)},
      (∀ i, fnRes (inf_le_inf_right U (le_iSup W i)) x =
        fnRes (inf_le_inf_right U (le_iSup W i)) y) → x = y := fun U x y h ↦
    fnRes_eq_of_cover W inf_le_left fun i ↦ by
      have := congrArg (fnRes (le_inf inf_le_right (inf_le_left.trans inf_le_right) :
        (iSup W ⊓ U) ⊓ W i ≤ W i ⊓ U)) (h i)
      rwa [fnRes_fnRes, fnRes_fnRes] at this
  choose g₀ hg₀ using fun p ↦ glue M.U₀ (fun i ↦ (s i).1.1 p) fun i j ↦
    DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.1) (hs i j)) p
  choose g₁ hg₁ using fun p ↦ glue M.U₁ (fun i ↦ (s i).1.2.1 p) fun i j ↦
    DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.2.1) (hs i j)) p
  choose g hg using fun p ↦ glue (M.U₀ ⊓ M.U₁) (fun i ↦ (s i).1.2.2 p) fun i j ↦
    DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.2.2) (hs i j)) p
  refine ⟨⟨(AddMonoidHom.mk' g₀ fun p q ↦ eqOn _ fun i ↦ by simp [hg₀],
      AddMonoidHom.mk' g₁ fun p q ↦ eqOn _ fun i ↦ by simp [hg₁],
      AddMonoidHom.mk' g fun p q ↦ eqOn _ fun i ↦ by simp [hg]),
    fun a p ↦ eqOn _ fun i ↦ by simp [hg₀, (s i).2.1 a p, fnRes_fnRes],
    fun a p ↦ eqOn _ fun i ↦ by simp [hg₁, (s i).2.2.1 a p, fnRes_fnRes],
    fun a p ↦ eqOn _ fun i ↦ by simp [hg, (s i).2.2.2.1 a p, fnRes_fnRes],
    fun p ↦ eqOn _ fun i ↦ ?_, fun p ↦ eqOn _ fun i ↦ ?_⟩, fun i ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [AddMonoidHom.mk'_apply, hg, ← (s i).2.2.2.2.1 p, ← hg₀ p i, fnRes_fnRes]
  · simp only [AddMonoidHom.mk'_apply, hg, ← (s i).2.2.2.2.2 p, ← hg₁ p i, fnRes_fnRes]
  · exact functional_ext (fun p ↦ hg₀ p i) (fun p ↦ hg₁ p i) fun p ↦ hg p i
  · refine functional_ext (fun p ↦ eqOn _ fun i ↦ ?_) (fun p ↦ eqOn _ fun i ↦ ?_)
      fun p ↦ eqOn _ fun i ↦ ?_
    · exact (DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.1) (ht i)) p).trans
        (hg₀ p i).symm
    · exact (DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.2.1) (ht i)) p).trans
        (hg₁ p i).symm
    · exact (DFunLike.congr_fun (congrArg (fun φ : M.functionals D _ ↦ φ.1.2.2) (ht i)) p).trans
        (hg p i).symm

/-- The sheaf of functionals on a bundle on two charts. -/
def dualSheaf : Y.Modules where
  val :=
    letI (W : (Opens Y)ᵒᵖ) : Module (Y.ringCatSheaf.obj.obj W) ((M.functionalsPresheaf D).obj W) :=
      inferInstanceAs (Module Γ(Y, W.unop) (M.functionals D W.unop))
    _root_.PresheafOfModules.ofPresheaf (R := Y.ringCatSheaf.obj) (M.functionalsPresheaf D)
      fun _ _ _ _ _ ↦ functional_ext
        (fun _ ↦ (map_mul (fnRes _) _ _).trans
          (congrArg (· * _) ((fnRes_fnRes _ _ _).trans (fnRes_fnRes _ _ _).symm)))
        (fun _ ↦ (map_mul (fnRes _) _ _).trans
          (congrArg (· * _) ((fnRes_fnRes _ _ _).trans (fnRes_fnRes _ _ _).symm)))
        fun _ ↦ (map_mul (fnRes _) _ _).trans
          (congrArg (· * _) ((fnRes_fnRes _ _ _).trans (fnRes_fnRes _ _ _).symm))
  isSheaf := M.isSheaf_functionalsPresheaf D

variable {M D}

/-- Inside the first chart a functional is given by its values there. -/
theorem functional_ext₀ {W : Y.Opens} (hW : W ≤ M.U₀) {φ ψ : M.functionals D W}
    (h : ∀ p, φ.1.1 p = ψ.1.1 p) : φ = ψ := by
  have hu : IsUnit (fnRes (inf_le_right : W ⊓ (M.U₀ ⊓ M.U₁) ≤ M.U₀ ⊓ M.U₁) (M.e (C.coord R))) :=
    ((C.coord R).isUnit.map M.e).map _
  have h2 : ∀ m, φ.1.2.2 m = ψ.1.2.2 m := fun m ↦ by
    obtain ⟨n, p, hp⟩ := D.exists_pow₀ m
    refine (hu.pow n).mul_left_cancel ?_
    rw [← map_pow, ← map_pow, ← φ.2.2.2.1, ← ψ.2.2.2.1, ← hp, ← φ.2.2.2.2.1 p,
      ← ψ.2.2.2.2.1 p, h]
  refine functional_ext h (fun q ↦ fnRes_injective_of_le (inf_le_inf_left W inf_le_right)
    (le_inf inf_le_left (le_inf (inf_le_left.trans hW) inf_le_right)) ?_) h2
  rw [φ.2.2.2.2.2 q, ψ.2.2.2.2.2 q, h2]

/-- Inside the second chart a functional is given by its values there. -/
theorem functional_ext₁ {W : Y.Opens} (hW : W ≤ M.U₁) {φ ψ : M.functionals D W}
    (h : ∀ p, φ.1.2.1 p = ψ.1.2.1 p) : φ = ψ := by
  have hu : IsUnit (fnRes (inf_le_right : W ⊓ (M.U₀ ⊓ M.U₁) ≤ M.U₀ ⊓ M.U₁)
      (M.e ↑(C.coord R)⁻¹)) :=
    ((C.coord R)⁻¹.isUnit.map M.e).map _
  have h2 : ∀ m, φ.1.2.2 m = ψ.1.2.2 m := fun m ↦ by
    obtain ⟨n, p, hp⟩ := D.exists_pow₁ m
    refine (hu.pow n).mul_left_cancel ?_
    rw [← map_pow, ← map_pow, ← φ.2.2.2.1, ← ψ.2.2.2.1, ← hp, ← φ.2.2.2.2.2 p,
      ← ψ.2.2.2.2.2 p, h]
  refine functional_ext (fun q ↦ fnRes_injective_of_le (inf_le_inf_left W inf_le_left)
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hW))) ?_) h h2
  rw [φ.2.2.2.2.1 q, ψ.2.2.2.2.1 q, h2]

end ClassicalLanglands.Picard.TwoChartCurve.Model
