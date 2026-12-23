import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Complex
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Mathlib.RingTheory.Flat.Basic

/-!
# The complexes of the trivial twist and of a twist on two charts

For the trivial twist the sections on a chart are those of the bundle, of the structure sheaf and
of the determinant of the bundle; for the twist by a line bundle they are those of the tensor
products. The complexes of two boxes map to those of the two charts, bijectively on cohomology.

## Main statements

* `DetCohomology.Weil.Triple.spanX_trivial`, `DetCohomology.Weil.Triple.spanZ_trivial`.
* `AlgebraicGeometry.DetCohomology.spanK_chartSections`,
  `AlgebraicGeometry.DetCohomology.span_one_chartSections`.
* `AlgebraicGeometry.DetCohomology.chartSquareTo`,
  `AlgebraicGeometry.DetCohomology.isQuis_chartSquareTo`.
* `AlgebraicGeometry.DetCohomology.spanX₀_boxTrivial`, `spanZ₀_boxTrivial`,
  `spanX₀_boxTwisted`, `spanZ₀_boxTwisted`, and their companions on the second chart.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}

/-- A base change of a flat module along an injective map of rings is injective. -/
theorem injective_of_module_flat [Module.Flat R M] (hu : φ.IsBaseChangeMap u)
    (hφ : Function.Injective φ) : Function.Injective u := by
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ => rfl
  let v : M →ₗ[R] N := { toFun := u, map_add' := map_add u, map_smul' := hu.map_smul }
  have hv : IsBaseChange S v := hu.isBaseChange rfl v fun _ => rfl
  intro a b h
  have h' : (1 : S) ⊗ₜ[R] a = 1 ⊗ₜ[R] b := hv.equiv.injective (by simpa [v] using h)
  have hinj : Function.Injective (LinearMap.rTensor M (Algebra.linearMap R S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hφ
  have h'' : (1 : R) ⊗ₜ[R] a = 1 ⊗ₜ[R] b := hinj (by simpa using h')
  simpa using congrArg (TensorProduct.lid R M) h''

end RingHom.IsBaseChangeMap

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {A : Subalgebra R P}
  (S : Setting P r) (SE : Submodule A S.E.carrier)

/-- The products of a bundle with the functions on a chart are the bundle. -/
theorem Triple.spanX_trivial :
    (Triple.trivial S).spanX SE (Submodule.span A {(1 : P)}) = SE := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    show ((a : P) * 1) • v ∈ SE
    rw [mul_one]
    exact SE.smul_mem a hv
  · refine Submodule.subset_span ⟨v, hv, 1, Submodule.mem_span_singleton_self _, ?_⟩
    exact one_smul P v

/-- The products of the determinant with the functions on a chart are the determinant. -/
theorem Triple.spanZ_trivial :
    (Triple.trivial S).spanZ SE (Submodule.span A {(1 : P)}) = S.spanK SE := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨v, hv, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    show ((a : P) * 1) • S.α v ∈ S.spanK SE
    rw [mul_one]
    exact (S.spanK SE).smul_mem a (Submodule.subset_span ⟨v, hv, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    refine Submodule.subset_span ⟨v, hv, 1, Submodule.mem_span_singleton_self _, ?_⟩
    exact one_smul P (S.α v)

end DetCohomology.Weil

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {r : ℕ} {U U' : X.Opens}
  {E L M : (Total f S).Modules}

/-- The wedges of sections on a box restrict to the sections of the determinant. -/
theorem spanK_chartSections (hE : E.IsVectorBundle) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U' ≤ U) :
    (boxSetting E r U' V).spanK (chartSections V E h) =
      chartSections V (Scheme.Modules.det E r) h := by
  have hwedge : ∀ v : Fin r → Γ(E, box f S U V),
      resSec (Scheme.Modules.det E r) (box_mono h le_rfl)
          (wedge (exteriorPower.ιMulti _ r v)) =
        (boxSetting E r U' V).α fun i => resSec E (box_mono h le_rfl) (v i) := fun v =>
    res_wedge_ιMulti (box_mono h le_rfl) v
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    choose w hw using hv
    refine ⟨wedge (exteriorPower.ιMulti _ r w), ?_⟩
    exact (hwedge w).trans (congrArg _ (funext hw))
  · rintro _ ⟨z, rfl⟩
    obtain ⟨d, rfl⟩ := (hE.bijective_wedge r (isAffineOpen_box hU hV)).2 z
    have hd : d ∈ Submodule.span Γ(Total f S, box f S U V)
        (Set.range (exteriorPower.ιMulti Γ(Total f S, box f S U V) r
          (M := Γ(E, box f S U V)))) :=
      (exteriorPower.ιMulti_span _ r _).ge Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, fun i => ⟨v i, rfl⟩, (hwedge v).symm⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul c x _ hx =>
      rw [LinearMap.map_smul, resBox_smul_resFunBox]
      exact Submodule.smul_mem _ (⟨_, c, rfl⟩ : (resFunBox (f := f) (V := V) h).range) hx

/-- The functions on a chart are generated by one, as sections of the structure sheaf. -/
theorem span_one_chartSections (h : U' ≤ U) :
    Submodule.span (resFunBox (f := f) (S := S) (V := V) h).range
        ({(1 : Γ(Total f S, box f S U' V))} :
          Set (boxObj (structureModule (Total f S)) U' V).carrier) =
      chartSections V (structureModule (Total f S)) h := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ rfl
    exact ⟨(1 : Γ(Total f S, box f S U V)), map_one (resFunBox (f := f) (S := S) (V := V) h)⟩
  · rintro _ ⟨a, rfl⟩
    exact Submodule.mem_span_singleton.2
      ⟨⟨_, a, rfl⟩, mul_one (resFunBox (f := f) (S := S) (V := V) h a)⟩

variable (V) in
/-- The map of `chartSquare` to the complex of submodules equal to the sections on the charts:
restriction, negated on the first chart. -/
def chartSquareTo (M : (Total f S).Modules) (U₀ U₁ : X.Opens)
    {S₀ S₁ : Submodule Γ(S.left, V) (boxObj M (U₀ ⊓ U₁) V).carrier}
    (e₀ : (chartSections V M (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).restrictScalars Γ(S.left, V) = S₀)
    (e₁ : (chartSections V M (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).restrictScalars Γ(S.left, V) = S₁) :
    Square (pairDiff M V U₀ U₁) (Weil.cech S₀ S₁) where
  φ₀ :=
    ((-resBox (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).codRestrict S₀ fun m =>
      e₀.le (neg_mem ⟨m, rfl⟩ : -(_ : Γ(M, box f S (U₀ ⊓ U₁) V)) ∈
        chartSections V M (inf_le_left : U₀ ⊓ U₁ ≤ U₀))).prodMap
    ((resBox (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).codRestrict S₁ fun m => e₁.le ⟨m, rfl⟩)
  φ₁ := LinearMap.id
  comm := (chartSquare V M U₀ U₁).comm

variable [IsIntegral X] (C : TwoChartCover f)

theorem resFunBox_inf_left_injective (hV : IsAffineOpen V) :
    Function.Injective
      (resFunBox (f := f) (S := S) (V := V) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)) :=
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  (resFunBox_injective_and_exists_pow (f := f) C.isAffineOpen₀ hV C.finite₀ C.transcendental₀
    inf_le_left C.basicOpen_t).1

theorem resFunBox_inf_right_injective (hV : IsAffineOpen V) :
    Function.Injective
      (resFunBox (f := f) (S := S) (V := V) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)) :=
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  (resFunBox_injective_and_exists_pow (f := f) C.isAffineOpen₁ hV C.finite₁ C.transcendental₁
    inf_le_right C.basicOpen_s).1

/-- For a bundle the map to the complex of the charts is bijective on cohomology. -/
theorem isQuis_chartSquareTo (hV : IsAffineOpen V) (hM : M.IsVectorBundle)
    {S₀ S₁ : Submodule Γ(S.left, V) (boxObj M (C.U₀ ⊓ C.U₁) V).carrier}
    (e₀ : (chartSections V M (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)).restrictScalars Γ(S.left, V) = S₀)
    (e₁ : (chartSections V M (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)).restrictScalars Γ(S.left, V) = S₁) :
    (chartSquareTo V M C.U₀ C.U₁ e₀ e₁).IsQuis := by
  subst e₀ e₁
  have hI : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have := hM.isQuasicoherent
  have := (hM.finitePresentation_and_flat (isAffineOpen_box (f := f) C.isAffineOpen₀ hV)).2
  have h₀ := (isBaseChangeMap_res M (isAffineOpen_box (f := f) C.isAffineOpen₀ hV)
    (isAffineOpen_box hI hV) (box_mono inf_le_left le_rfl)).injective_of_module_flat
      (resFunBox_inf_left_injective C hV)
  have := (hM.finitePresentation_and_flat (isAffineOpen_box (f := f) C.isAffineOpen₁ hV)).2
  have h₁ := (isBaseChangeMap_res M (isAffineOpen_box (f := f) C.isAffineOpen₁ hV)
    (isAffineOpen_box hI hV) (box_mono inf_le_right le_rfl)).injective_of_module_flat
      (resFunBox_inf_right_injective C hV)
  exact isQuis_chartSquare h₀ h₁

theorem isVectorBundle_structureModule (Y : Scheme.{u}) : (structureModule Y).IsVectorBundle :=
  isVectorBundle_of_frames fun _ => ⟨⊤, trivial, 1, _, isFrame_structureModule (X := Y) ⊤⟩

variable (hV : IsAffineOpen V) (hE : E.IsLocallyFreeOfRank r) (hL : L.IsInvertible)

theorem spanX₀_boxTrivial :
    (boxTwisted C hV hE hL).trivial.T.spanX (boxBundle C hV E r).E₀
        (boxTwisted C hV hE hL).trivial.Y₀ =
      chartSections V E (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) :=
  Weil.Triple.spanX_trivial _ _

theorem spanX₁_boxTrivial :
    (boxTwisted C hV hE hL).trivial.T.spanX (boxBundle C hV E r).E₁
        (boxTwisted C hV hE hL).trivial.Y₁ =
      chartSections V E (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) :=
  Weil.Triple.spanX_trivial _ _

theorem spanZ₀_boxTrivial :
    (boxTwisted C hV hE hL).trivial.T.spanZ (boxBundle C hV E r).E₀
        (boxTwisted C hV hE hL).trivial.Y₀ =
      chartSections V (Scheme.Modules.det E r) (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) :=
  (Weil.Triple.spanZ_trivial _ _).trans
    (spanK_chartSections hE.isVectorBundle C.isAffineOpen₀ hV inf_le_left)

theorem spanZ₁_boxTrivial :
    (boxTwisted C hV hE hL).trivial.T.spanZ (boxBundle C hV E r).E₁
        (boxTwisted C hV hE hL).trivial.Y₁ =
      chartSections V (Scheme.Modules.det E r) (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) :=
  (Weil.Triple.spanZ_trivial _ _).trans
    (spanK_chartSections hE.isVectorBundle C.isAffineOpen₁ hV inf_le_right)

theorem spanX₀_boxTwisted :
    (boxTwisted C hV hE hL).T.spanX (boxBundle C hV E r).E₀ (boxTwisted C hV hE hL).Y₀ =
      chartSections V (Scheme.Modules.tensorObj E L)
        (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) :=
  have := hE.isVectorBundle.isQuasicoherent
  have := hL.isVectorBundle.isQuasicoherent
  spanX_chartSections C.isAffineOpen₀ hV inf_le_left

theorem spanX₁_boxTwisted :
    (boxTwisted C hV hE hL).T.spanX (boxBundle C hV E r).E₁ (boxTwisted C hV hE hL).Y₁ =
      chartSections V (Scheme.Modules.tensorObj E L)
        (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) :=
  have := hE.isVectorBundle.isQuasicoherent
  have := hL.isVectorBundle.isQuasicoherent
  spanX_chartSections C.isAffineOpen₁ hV inf_le_right

theorem spanZ₀_boxTwisted :
    (boxTwisted C hV hE hL).T.spanZ (boxBundle C hV E r).E₀ (boxTwisted C hV hE hL).Y₀ =
      chartSections V (Scheme.Modules.tensorObj (Scheme.Modules.det E r) L)
        (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀) :=
  have := hL.isVectorBundle.isQuasicoherent
  spanZ_chartSections hE.isVectorBundle C.isAffineOpen₀ hV inf_le_left

theorem spanZ₁_boxTwisted :
    (boxTwisted C hV hE hL).T.spanZ (boxBundle C hV E r).E₁ (boxTwisted C hV hE hL).Y₁ =
      chartSections V (Scheme.Modules.tensorObj (Scheme.Modules.det E r) L)
        (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁) :=
  have := hL.isVectorBundle.isQuasicoherent
  spanZ_chartSections hE.isVectorBundle C.isAffineOpen₁ hV inf_le_right

end AlgebraicGeometry.DetCohomology
