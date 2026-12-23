import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Charts
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Frames
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Transfer
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Triple

/-!
# A bundle and a line bundle on a product as data on two charts

For a bundle `E` of rank `r` and a line bundle `L` on `X × S` and an affine open `V` of `S`, the
sections of `E`, `det E`, `L`, `E ⊗ L` and `det E ⊗ L` over the two boxes and their overlap are a
bundle and a twist on the two charts of the overlap.

## Main definitions

* `AlgebraicGeometry.DetCohomology.boxCharts`, `AlgebraicGeometry.DetCohomology.boxBundle`,
  `AlgebraicGeometry.DetCohomology.boxTwisted`.

## Main statements

* `AlgebraicGeometry.DetCohomology.exists_tripleCover_box`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace DetCohomology.Weil

/-- A chart with its coordinate and ring replaced by equal ones. -/
def Chart.copy {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {u u' : Pˣ} (C : Chart R u)
    (hu : u = u') {A : Subalgebra R P} (hA : C.ring = A) : Chart R u' where
  ring := A
  rank := C.rank
  basis := C.basis
  basis_apply i k := hu ▸ C.basis_apply i k
  mem_iff p := hA ▸ C.mem_iff p

end DetCohomology.Weil

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {V : S.left.Opens} {r : ℕ}

/-- The sections of a module over a box as a module over the functions there. -/
abbrev boxObj (M : (Total f S).Modules) (U : X.Opens) (V : S.left.Opens) :
    Weil.Obj Γ(Total f S, box f S U V) :=
  ⟨Γ(M, box f S U V)⟩

/-- The restriction to a smaller box is semilinear. -/
theorem resBox_smul_resFunBox (M : (Total f S).Modules) {U U' : X.Opens} (h : U' ≤ U)
    (b : Γ(Total f S, box f S U V)) (x : Γ(M, box f S U V)) :
    resSec M (box_mono (f := f) (V' := V) h le_rfl) (b • x) =
      resFunBox h b • resSec M (box_mono (f := f) (V' := V) h le_rfl) x :=
  M.map_smul (homOfLE (box_mono h le_rfl)) b x

variable (V) in
/-- The sections on a box as sections on a chart of a smaller box. -/
abbrev chartSections (M : (Total f S).Modules) {U U' : X.Opens} (h : U' ≤ U) :
    Submodule (resFunBox (f := f) (S := S) (V := V) h).range (boxObj M U' V).carrier :=
  Weil.rangeSubmodule (resFunBox h) (resSec M (box_mono h le_rfl)) (resBox_smul_resFunBox M h)

/-- A bundle with the wedge of its sections over a box. -/
abbrev boxSetting (E : (Total f S).Modules) (r : ℕ) (U : X.Opens) (V : S.left.Opens) :
    Weil.Setting Γ(Total f S, box f S U V) r where
  E := boxObj E U V
  K := boxObj (Scheme.Modules.det E r) U V
  α := wedge.compAlternatingMap (exteriorPower.ιMulti Γ(Total f S, box f S U V) r)

/-- A line bundle with its products with a bundle and its determinant over a box. -/
abbrev boxTriple (E L : (Total f S).Modules) (r : ℕ) (U : X.Opens) (V : S.left.Opens) :
    Weil.Triple (boxSetting E r U V) where
  Y := boxObj L U V
  X := boxObj (Scheme.Modules.tensorObj E L) U V
  Z := boxObj (Scheme.Modules.tensorObj (Scheme.Modules.det E r) L) U V
  β := (TensorProduct.mk _ _ _).compr₂ (tmulLinear E L (box f S U V))
  γ := (TensorProduct.mk _ _ _).compr₂ (tmulLinear (Scheme.Modules.det E r) L (box f S U V))

variable {E L : (Total f S).Modules}

/-- The frames of a bundle, a line bundle and their twists on a chart of a box. -/
theorem exists_tripleCover_box (hE : E.IsLocallyFreeOfRank r) (hL : L.IsInvertible)
    {U U' : X.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hV : IsAffineOpen V)
    (h : U' ≤ U) :
    Nonempty (Weil.TripleCover (boxTriple E L r U' V) (chartSections V E h)
      (chartSections V L h)) := by
  have hB := isAffineOpen_box (f := f) hU hV
  have hB' := isAffineOpen_box (f := f) hU' hV
  have hEv := hE.isVectorBundle
  have hKv := hEv.det r
  have hLv := hL.isVectorBundle
  have := hEv.isQuasicoherent
  have := hKv.isQuasicoherent
  have := hLv.isQuasicoherent
  obtain ⟨N, g, e, φ, l, ψ, hg, hφ, hψ⟩ := Weil.exists_finite_frames
    (M := Γ(E, box f S U V)) (L := Γ(L, box f S U V))
    (hE.exists_scaledFrame hB) (hL.exists_scaledFrame hB)
  obtain ⟨φ', -, hm, hd, hs, hsp⟩ := Weil.exists_cover_of_frames (resFunBox (f := f) h)
    (resSec E (box_mono h le_rfl)) (isBaseChangeMap_res E hB hB' (box_mono h le_rfl)) hg hφ
  obtain ⟨ψ', -, hm', hd', hs', -⟩ := Weil.exists_cover_of_frames (resFunBox (f := f) h)
    (resSec L (box_mono h le_rfl)) (isBaseChangeMap_res L hB hB' (box_mono h le_rfl)) hg hψ
  refine Weil.exists_tripleCover (boxTriple E L r U' V)
    { size := N
      f := fun i => (resFunBox h).rangeRestrict (g i)
      span_f := hsp
      e := fun i j => resSec E (box_mono h le_rfl) (e i j)
      e_mem := fun i j => ⟨_, rfl⟩
      φ := φ'
      φ_mem := hm
      φ_e := hd
      smul_eq := hs }
    (fun i => resSec L (box_mono h le_rfl) (l i 0)) (fun i => ⟨_, rfl⟩) (fun i => ψ' i 0)
    (fun i => hm' i 0) (fun i => (hd' i 0 0).trans (if_pos rfl))
    (fun i y => (hs' i y).trans (Fin.sum_univ_one _)) ?_ ?_ ?_
  · convert bijective_tmulLinear (M := E) (N := L) hB' using 2
    exact TensorProduct.ext' fun m n => rfl
  · convert hEv.bijective_wedge r hB' using 2
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  · convert bijective_tmulLinear (M := Scheme.Modules.det E r) (N := L) hB' using 2
    exact TensorProduct.ext' fun m n => rfl

variable [IsIntegral X] (C : TwoChartCover f) (hV : IsAffineOpen V)

/-- The two charts of the overlap box over an affine open. -/
def boxCharts : Weil.Charts Γ(S.left, V) Γ(Total f S, box f S (C.U₀ ⊓ C.U₁) V) where
  t := overlapCoord C S V
  zero := (exists_weilCharts C hV).choose.zero.copy (exists_weilCharts C hV).choose_spec.1
    (exists_weilCharts C hV).choose_spec.2.1
  infty := (exists_weilCharts C hV).choose.infty.copy
    (congrArg (·⁻¹) (exists_weilCharts C hV).choose_spec.1)
    (exists_weilCharts C hV).choose_spec.2.2

/-- A bundle on the two charts. -/
def boxBundle (E : (Total f S).Modules) (r : ℕ) : Weil.Bundle (boxCharts C hV) r where
  S := boxSetting E r (C.U₀ ⊓ C.U₁) V
  E₀ := chartSections V E (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)
  E₁ := chartSections V E (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)

/-- A line bundle as a twist of a bundle on the two charts. -/
def boxTwisted (hE : E.IsLocallyFreeOfRank r) (hL : L.IsInvertible) :
    Weil.Twisted (boxBundle C hV E r) where
  T := boxTriple E L r (C.U₀ ⊓ C.U₁) V
  Y₀ := chartSections V L (inf_le_left : C.U₀ ⊓ C.U₁ ≤ C.U₀)
  Y₁ := chartSections V L (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)
  cover₀ := (exists_tripleCover_box hE hL C.isAffineOpen₀
    (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) hV inf_le_left).some
  cover₁ := (exists_tripleCover_box hE hL C.isAffineOpen₁
    (C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t) hV inf_le_right).some

end AlgebraicGeometry.DetCohomology
