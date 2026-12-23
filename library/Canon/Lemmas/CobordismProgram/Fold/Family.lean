import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.FibrePreimage
import Canon.Lemmas.CobordismProgram.Fold.Preimage

/-!
# Families of bordisms pulled back along folds

A function `X` of the first coordinate of `ℝ^(r+1)`, the times and the parameters gives the map of
`ℝ^(r+1) × ℝ^d × |Δ^l|_e` that puts its value in the place of the first coordinate.  The preimage
of a family of bordisms under this map is again a family, when it is bounded and when, at the
points where `X` is critical in the first coordinate, the family crosses the critical value
transversally, also inside the cuts.  Its vertical vectors are those that the derivative of the
map sends to vertical vectors of the family.

## Main definitions

* `CobordismProgram.Fold.foldPoint`: the map.
* `CobordismProgram.Fold.multiplier`, `CobordismProgram.Fold.shear`: its derivative on vertical
  vectors is the fold of this multiplier followed by this shear.
* `CobordismProgram.Fold.preimage`: the pulled back family.

## Main results

* `CobordismProgram.Fold.mem_verticalSpace_foldPoint_preimage`: its vertical vectors.
-/

open HigherBord
open scoped ContDiff

namespace CobordismProgram.Fold

noncomputable section

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The coordinates on which a fold depends: the first coordinate, the times and the
parameters. -/
def baseProj (r d l : ℕ) :
    Ambient (r + 1) d l →L[ℝ] ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) :=
  ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) _)).prod
    (ContinuousLinearMap.snd ℝ (Fin (r + 1) → ℝ) _)

variable (X : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ)

/-- The position after the fold by `X`: the first coordinate becomes the value of `X`. -/
def foldFst (e : Ambient (r + 1) d l) : Fin (r + 1) → ℝ :=
  e.1 + (X (baseProj r d l e) - e.1 0) • (Pi.single 0 1 : Fin (r + 1) → ℝ)

/-- The fold by `X` of the space of a family. -/
abbrev foldPoint : Total (r + 1) d l → Total (r + 1) d l := Total.fibreMap (foldFst X)

/-- The derivative of `X` in the first coordinate. -/
def multiplier (x : Total (r + 1) d l) : ℝ :=
  fderiv ℝ X (baseProj r d l x.toAmbient) (1, 0, 0)

/-- The derivative of `X` in the times. -/
def slope (x : Total (r + 1) d l) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  (fderiv ℝ X (baseProj r d l x.toAmbient) :
    ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
      LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)

/-- The first coordinate of a vertical vector. -/
def vecCoord (r d : ℕ) : ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 ∘ₗ LinearMap.fst ℝ _ _

/-- The unit vector of the first coordinate. -/
def vecUnit (r d : ℕ) : (Fin (r + 1) → ℝ) × (Fin d → ℝ) := (Pi.single 0 1, 0)

/-- The first coordinate of its unit vector is one. -/
theorem vecCoord_vecUnit (r d : ℕ) : vecCoord r d (vecUnit r d) = 1 := by
  simp [vecCoord, vecUnit]

/-- The shear by the derivative of `X` in the times. -/
def shear (x : Total (r + 1) d l) :
    ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  LinearMap.id + (slope X x ∘ₗ LinearMap.snd ℝ _ _).smulRight (vecUnit r d)

/-- The shear changes the first coordinate only. -/
theorem shear_apply (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    shear X x u = u + slope X x u.2 • vecUnit r d := rfl

/-- The derivative of the fold on vertical vectors. -/
def vertMap (x : Total (r + 1) d l) :
    ((Fin (r + 1) → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  shear X x ∘ₗ (LinearMap.id + ((multiplier X x - 1) • vecCoord r d).smulRight (vecUnit r d))

/-- The derivative of the fold changes no time. -/
theorem snd_vertMap (x : Total (r + 1) d l) (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    (vertMap X x u).2 = u.2 := by
  simp [vertMap, shear, vecUnit]

variable {X} {W : Set ((Fin d → ℝ) × (Fin (l + 1) → ℝ))}

/-- The fold is smooth where `X` is. -/
theorem contDiffOn_foldMap (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W)) :
    ContDiffOn ℝ ∞ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) (Prod.snd ⁻¹' W) := by
  have h1 : ContDiffOn ℝ ∞ (fun e => X (baseProj r d l e)) (Prod.snd ⁻¹' W) :=
    hX.comp (baseProj r d l).contDiff.contDiffOn fun e he => ⟨trivial, he⟩
  have h2 : ContDiff ℝ ∞ fun e : Ambient (r + 1) d l => e.1 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin (r + 1))).comp contDiff_fst
  exact (contDiff_fst.contDiffOn.add ((h1.sub h2.contDiffOn).smul contDiffOn_const)).prodMk
    contDiff_snd.contDiffOn

/-- The derivative of the fold. -/
theorem fderiv_foldMap (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W))
    {e : Ambient (r + 1) d l} (he : e.2 ∈ W) (u : Ambient (r + 1) d l) :
    fderiv ℝ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) e u =
      (u.1 + (fderiv ℝ X (baseProj r d l e) (u.1 0, u.2) - u.1 0) •
        (Pi.single 0 1 : Fin (r + 1) → ℝ), u.2) := by
  have hd : HasFDerivAt X (fderiv ℝ X (baseProj r d l e)) (baseProj r d l e) :=
    ((hX.differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod hW).mem_nhds ⟨trivial, he⟩)).hasFDerivAt
  let L : Ambient (r + 1) d l →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp (baseProj r d l)
  have h2 : HasFDerivAt (fun e : Ambient (r + 1) d l => e.1 0) L e := L.hasFDerivAt
  have h := (hasFDerivAt_fst.add (((hd.comp e (baseProj r d l).hasFDerivAt).sub h2).smul_const
    (Pi.single 0 1 : Fin (r + 1) → ℝ))).prodMk hasFDerivAt_snd
  exact congrArg (fun L => L u) h.fderiv

/-- On vertical vectors the derivative of the fold is `vertMap`. -/
theorem fderiv_foldMap_vertical (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W))
    {x : Total (r + 1) d l} (hx : (x.2.1, x.2.2.1) ∈ W)
    (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    fderiv ℝ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) x.toAmbient (u.1, u.2, 0) =
      ((vertMap X x u).1, (vertMap X x u).2, 0) := by
  rw [fderiv_foldMap hW hX hx, snd_vertMap]
  refine Prod.ext ?_ rfl
  have hsplit : ((u.1 0, u.2, 0) : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) =
      u.1 0 • (1, 0, 0) + (0, u.2, 0) := by simp
  show u.1 + _ = _
  rw [hsplit, map_add, map_smul]
  simp only [vertMap, shear, multiplier, slope, vecCoord, vecUnit, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply, LinearMap.smul_apply,
    Prod.smul_fst, Prod.fst_add, Prod.snd_add, Prod.smul_snd, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul, smul_zero, add_zero]
  module

/-- A fold is transverse, within the fibres of a projection that forgets the position, to a set
with a tangent vector in these fibres that leaves the image of its derivative. -/
theorem range_fderiv_foldMap_sup_eq_top {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient (r + 1) d l →ₗ[ℝ] G} (hW : IsOpen W)
    (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W)) {x : Total (r + 1) d l}
    (hx : (x.2.1, x.2.2.1) ∈ W) {M : Set (Total (r + 1) d l)}
    (h : multiplier X x ≠ 0 ∨ ∃ u ∈ verticalSpace M (foldPoint X x),
      p (u.1, u.2, 0) = 0 ∧ u.1 0 ≠ slope X x u.2) :
    LinearMap.range (fderiv ℝ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) x.toAmbient :
        Ambient (r + 1) d l →ₗ[ℝ] Ambient (r + 1) d l) ⊔
      (tangentSpace (Total.toAmbient '' M) (foldPoint X x).toAmbient ⊓ LinearMap.ker p) = ⊤ := by
  rw [eq_top_iff]
  rintro e -
  have hlift : ∀ v : Ambient (r + 1) d l, ∀ a : ℝ,
      v.1 0 = a * multiplier X x + fderiv ℝ X (baseProj r d l x.toAmbient) (0, v.2) →
      v ∈ LinearMap.range (fderiv ℝ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2))
        x.toAmbient : Ambient (r + 1) d l →ₗ[ℝ] Ambient (r + 1) d l) := by
    refine fun v a ha => ⟨(v.1 + (a - v.1 0) • (Pi.single 0 1 : Fin (r + 1) → ℝ), v.2), ?_⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_foldMap hW hX hx]
    refine Prod.ext ?_ rfl
    have hsplit : ((a, v.2) : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) =
        a • (1, 0, 0) + (0, v.2) := by simp
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_sub_cancel, hsplit, map_add, map_smul]
    change v.1 + (a - v.1 0) • _ + (a * multiplier X x + _ - a) • _ = v.1
    rw [← ha]
    module
  by_cases hc : multiplier X x = 0
  · obtain ⟨u, hu, hpu, hne⟩ := h.resolve_left (not_not_intro hc)
    have hDu : fderiv ℝ X (baseProj r d l x.toAmbient) (0, u.2, 0) = slope X x u.2 := rfl
    set q : Ambient (r + 1) d l := (u.1, u.2, 0) with hq
    let b := (e.1 0 - fderiv ℝ X (baseProj r d l x.toAmbient) (0, e.2)) /
      (u.1 0 - slope X x u.2)
    have hu' : q ∈ tangentSpace (Total.toAmbient '' M) (foldPoint X x).toAmbient ⊓
        LinearMap.ker p := ⟨hu, hpu⟩
    rw [← sub_add_cancel e (b • q)]
    refine Submodule.add_mem_sup (hlift _ 0 ?_) (Submodule.smul_mem _ b hu')
    have h0 : ((0, (e - b • q).2) : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) =
        (0, e.2) - b • (0, u.2, 0) := by simp [hq]
    rw [h0, map_sub, map_smul, hDu]
    simp only [hq, zero_mul, zero_add, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, b]
    field_simp [sub_ne_zero.2 hne]
    ring
  · refine Submodule.mem_sup_left (hlift e
      ((e.1 0 - fderiv ℝ X (baseProj r d l x.toAmbient) (0, e.2)) / multiplier X x) ?_)
    field_simp
    ring

section Preimage

variable (σ : PBordSimplex (r + 1) n d k l) (hW : IsOpen W)
  (hX : ContDiffOn ℝ ∞ X (Set.univ ×ˢ W))
  (hbox : ∀ q ∈ boxFamily σ.I, (q.1, q.2.1) ∈ W)

include hW hX hbox in
/-- A family is closed over its boxes after a fold. -/
theorem mem_of_mem_closure_foldPoint_preimage {x : Total (r + 1) d l}
    (hx : x ∈ closure (foldPoint X ⁻¹' σ.M)) (hxb : x.2 ∈ boxFamily σ.I) :
    x ∈ foldPoint X ⁻¹' σ.M := by
  have hc : ContinuousAt (foldPoint X : Total (r + 1) d l → Total (r + 1) d l) x := by
    have h1 : ContinuousAt (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) x.toAmbient :=
      (contDiffOn_foldMap hX).continuousOn.continuousAt
        ((hW.preimage continuous_snd).mem_nhds (hbox _ hxb))
    exact (continuous_fst.continuousAt.comp
      (h1.comp Total.continuous_toAmbient.continuousAt)).prodMk
      continuousAt_snd
  exact σ.isClosed _ (closure_mono (Set.image_preimage_subset _ _)
    (hc.continuousWithinAt.mem_closure_image hx)) hxb

include hW hX hbox in
/-- The tangent space of a family after a fold, at a point where the fold is transverse. -/
theorem tangentSpace_foldPoint_preimage {x : Total (r + 1) d l} (hx : x ∈ foldPoint X ⁻¹' σ.M)
    (h : multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x), u.1 0 ≠ slope X x u.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (foldPoint X ⁻¹' σ.M))
        (simplexProj (r + 1) d l) (simplexDirection l) x.toAmbient ∧
      tangentSpace (Total.toAmbient '' (foldPoint X ⁻¹' σ.M)) x.toAmbient =
        (tangentSpace (Total.toAmbient '' σ.M) (foldPoint X x).toAmbient).comap
          (fderiv ℝ (fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) x.toAmbient :
            Ambient (r + 1) d l →ₗ[ℝ] Ambient (r + 1) d l) := by
  have hxW : (x.2.1, x.2.2.1) ∈ W := hbox _ (σ.subset_box (foldPoint X x) hx)
  rw [Total.image_preimage_fibreMap]
  exact CobordismProgram.isSubmersiveOnAt_preimage_of_sup_eq_top (h := σ.submersion _ hx)
    (hW.preimage continuous_snd) hxW
    (contDiffOn_foldMap hX)
    (fun e => by rw [fderiv_foldMap hW hX hxW]; rfl)
    (range_fderiv_foldMap_sup_eq_top hW hX hxW
      (h.imp_right fun ⟨u, hu, hne⟩ => ⟨u, hu, rfl, hne⟩))

include hW hX hbox in
/-- The vertical vectors of a family after a fold are those that the derivative of the fold sends
to vertical vectors of the family. -/
theorem mem_verticalSpace_foldPoint_preimage {x : Total (r + 1) d l}
    (hx : x ∈ foldPoint X ⁻¹' σ.M)
    (h : multiplier X x ≠ 0 ∨ ∃ u ∈ verticalSpace σ.M (foldPoint X x), u.1 0 ≠ slope X x u.2)
    (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (foldPoint X ⁻¹' σ.M) x ↔
      vertMap X x u ∈ verticalSpace σ.M (foldPoint X x) := by
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap,
    (tangentSpace_foldPoint_preimage σ hW hX hbox hx h).2, Submodule.mem_comap]
  show fderiv ℝ _ x.toAmbient (u.1, u.2, 0) ∈ _ ↔ _
  rw [fderiv_foldMap_vertical (x := x) hW hX (hbox _ (σ.subset_box (foldPoint X x) hx))]
  rfl

/-- The preimage of a family of bordisms under a fold that is transverse to it, also inside the
cuts, where it is singular. -/
def preimage (hbd : Bornology.IsBounded (Prod.fst '' (foldPoint X ⁻¹' σ.M)))
    (hcross : ∀ x ∈ foldPoint X ⁻¹' σ.M, multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x), u.1 0 ≠ slope X x u.2)
    (hcut : ∀ i j, ∀ x ∈ foldPoint X ⁻¹' σ.M, (σ.I i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (σ.I i).b j x.2.2 → multiplier X x ≠ 0 ∨
      ∃ u ∈ verticalSpace σ.M (foldPoint X x),
        (∀ j', i ≤ j' → u.2 j' = 0) ∧ u.1 0 ≠ slope X x u.2) :
    PBordSimplex (r + 1) n d k l where
  I := σ.I
  M := foldPoint X ⁻¹' σ.M
  subset_box x hx := σ.subset_box (foldPoint X x) hx
  isBounded := hbd
  isClosed _ hx hxb := mem_of_mem_closure_foldPoint_preimage σ hW hX hbox hx hxb
  proper K hK hKc := isCompact_inter_preimage_of_isBounded hbd
    (fun _ hx hxb => mem_of_mem_closure_foldPoint_preimage σ hW hX hbox hx hxb) hK hKc
  submersion x hx := (tangentSpace_foldPoint_preimage σ hW hX hbox hx (hcross x hx)).1
  cut_submersive i j x hx h1 h2 := by
    have hxW : (x.2.1, x.2.2.1) ∈ W := hbox _ (σ.subset_box (foldPoint X x) hx)
    rw [Total.image_preimage_fibreMap]
    refine (CobordismProgram.isSubmersiveOnAt_preimage_of_sup_eq_top
      (Ψ := fun e : Ambient (r + 1) d l => (foldFst X e, e.2)) (x := x.toAmbient)
      (hW.preimage continuous_snd) hxW (contDiffOn_foldMap hX)
      (fun e => by rw [fderiv_foldMap hW hX hxW]; rfl) (range_fderiv_foldMap_sup_eq_top hW hX hxW
        ((hcut i j x hx h1 h2).imp_right fun ⟨u, hu, h0, hne⟩ => ⟨u, hu, ?_, hne⟩))
      (σ.cut_submersive i j _ hx h1 h2)).1
    exact Prod.ext (funext fun j' => h0 j'.1 j'.2) rfl

end Preimage

end

end CobordismProgram.Fold
