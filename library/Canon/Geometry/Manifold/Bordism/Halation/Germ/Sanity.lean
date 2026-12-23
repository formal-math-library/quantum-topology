import Canon.Geometry.Manifold.Bordism.Halation.Germ
import Canon.Geometry.Manifold.Bordism.Halation.Sanity
import Canon.Lemmas.Bordism.HalationCoorientation
import Canon.Lemmas.Bordism.HalationInclusion

/-!
# Coorientations under a change of presentation

Two embeddings that present one halation differ by the germ of a smooth map, and that map matches
their coorientations one to one. The reflection of the plane in the `x`-axis shows that the match
is the one of normal bundles: it exchanges the two coorientations of the axis.
-/

noncomputable section

namespace HalationChecks

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace Topology SmoothManifoldCat
open scoped ContDiff

variable {X Y Y' : SmoothManifoldCat} {P : ProManifold}

/-- The coorientations of two embeddings presenting one halation correspond one to one: the
change of presentation is the germ of a smooth map, and `c` corresponds to `c'` exactly when that
map carries `c` to `c'`, whichever smooth map represents the germ. -/
theorem exists_equiv_coorientation_of_presentations (f : ProManifold.of X ⟶ P)
    (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y')
    (φ : Under.mk f ≅ Under.mk e.toNbhd) (φ' : Under.mk f ≅ Under.mk e'.toNbhd) :
    (∃ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'),
      e.IsInducedBy e' (φ.inv.right ≫ φ'.hom.right) U g) ∧
    ∃ Φ : e.Coorientation ≃ e'.Coorientation, ∀ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'),
      e.IsInducedBy e' (φ.inv.right ≫ φ'.hom.right) U g →
        ∀ c c', e.CarriesCoorientation e' U g c c' ↔ Φ c = c' :=
  ⟨InteriorEmbedding.exists_isInducedBy _,
    InteriorEmbedding.exists_equiv_carriesCoorientation (φ.symm ≪≫ φ')⟩

/-- Any smooth map inducing the identity of a halation carries every coorientation to itself and
to no other. -/
theorem carriesCoorientation_iff_eq_of_refl (e : X.InteriorEmbedding Y) (U : e.NbhdIndex)
    (g : Y.ofOpens U.1 ⟶ Y) (h : e.IsInducedBy e (𝟙 e.nbhd) U g) (c c' : e.Coorientation) :
    e.CarriesCoorientation e U g c c' ↔ c = c' :=
  InteriorEmbedding.carriesCoorientation_iff_eq (fun x => h.mfderiv_eq_id x) c c'

/-- The reflection `(x, y) ↦ (x, -y)` of the plane in the `x`-axis. -/
def reflection : plane ⟶ plane :=
  ⟨fun p => (p.1, -p.2), contMDiff_iff_contDiff.2 (contDiff_fst.prodMk contDiff_snd.neg)⟩

/-- The reflection in the `x`-axis, as a smooth map from a neighbourhood of the axis to the
plane. -/
def reflectionNear : plane.ofOpens xAxis.interiorNbhd.1 ⟶ plane :=
  plane.inclusion xAxis.interiorNbhd.1 ≫ reflection

theorem mfderiv_reflectionNear (x : ℝ) (w : ℝ × ℝ) :
    (mfderiv plane.I plane.I reflectionNear.1
      ⟨xAxis.toFun x, xAxis.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ) w = (w.1, -w.2) := by
  let q : (xAxis.interiorNbhd.1 : Opens (ℝ × ℝ)) :=
    ⟨xAxis.toFun x, xAxis.interiorNbhd.2.1 ⟨x, rfl⟩⟩
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hval : MDifferentiableAt plane.I plane.I
      (Subtype.val : (xAxis.interiorNbhd.1 : Opens (ℝ × ℝ)) → ℝ × ℝ) q :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hrefl : MDifferentiableAt plane.I plane.I reflection.1 q.1 :=
    (reflection.2 q.1).mdifferentiableAt (by simp)
  have hL : mfderiv plane.I plane.I reflection.1 q.1 = L := by
    rw [mfderiv_eq_fderiv]
    exact (show HasFDerivAt reflection.1 L q.1 from L.hasFDerivAt).fderiv
  have h := mfderiv_comp q hrefl hval
  rw [Manifold.mfderiv_opens_subtype_val, hL] at h
  exact (DFunLike.congr_fun h w).trans rfl

/-- The reflection of the plane in the `x`-axis fixes the axis and carries its coorientation by
the upward normal to its coorientation by the downward normal. -/
theorem carriesCoorientation_reflectionNear :
    xAxis.CarriesCoorientation xAxis xAxis.interiorNbhd reflectionNear
      (xAxisCoorientation 1 one_ne_zero) (xAxisCoorientation (-1) (by norm_num)) := by
  intro x b b' hrel
  have k : Fin xAxis.codim := Fin.cast codim_xAxis.symm 0
  obtain ⟨v, hv, hv'⟩ := hrel k k rfl
  have hup := orientation_eq_normalBasis_iff_pos x b k v hv
  have hdown := orientation_eq_normalBasis_iff_pos x b' k _ hv'
  have hheight : height ⟨xAxis.toFun x, (mfderiv plane.I plane.I reflectionNear.1
      ⟨xAxis.toFun x, xAxis.interiorNbhd.2.1 ⟨x, rfl⟩⟩ : ℝ × ℝ →L[ℝ] ℝ × ℝ) v⟩ =
      -height ⟨xAxis.toFun x, v⟩ := congrArg Prod.snd (mfderiv_reflectionNear x v)
  have hne : height ⟨xAxis.toFun x, v⟩ ≠ 0 := fun h0 => b.ne_zero k (by
    rw [hv, mk_eq_smul_normalBasis x v k, h0, zero_smul])
  change b.orientation = (normalBasis 1 one_ne_zero x).orientation ↔
    b'.orientation = (normalBasis (-1) (by norm_num) x).orientation
  rw [orientation_normalBasis_neg_one, ← Basis.orientation_ne_iff_eq_neg, Ne, hup, hdown, hheight]
  constructor
  · intro h h'
    linarith
  · intro h
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd (by linarith) h
    · exact h'

/-- The reflection in the `x`-axis induces an isomorphism of the halation of the axis with
itself. -/
theorem exists_iso_isInducedBy_reflectionNear :
    ∃ χ : Under.mk xAxis.toNbhd ≅ Under.mk xAxis.toNbhd,
      xAxis.IsInducedBy xAxis χ.hom.right xAxis.interiorNbhd reflectionNear := by
  obtain ⟨φ, hφ, hφg⟩ := InteriorEmbedding.exists_hom_isInducedBy xAxis xAxis xAxis.interiorNbhd
    reflectionNear fun x => Prod.ext rfl neg_zero
  have hid : φ ≫ φ = 𝟙 xAxis.nbhd := by
    obtain ⟨W, hWU, k, hk, hcomp⟩ := hφg.comp hφg
    refine InteriorEmbedding.IsInducedBy.hom_ext (hcomp.trans ?_)
      InteriorEmbedding.isInducedBy_id
    refine (xAxis.germ_eq_germ_iff _ _).2 ⟨W, 𝟙 W, homOfLE W.2.2,
      Subtype.ext (funext fun q => ?_)⟩
    have h1 : ((k.1 q : (xAxis.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ) = (q.1.1, -q.1.2) :=
      hk q
    have h2 : ((k.1 q : (xAxis.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).1 = q.1.1 := by
      rw [h1]
    have h3 : -((k.1 q : (xAxis.interiorNbhd.1 : Opens (ℝ × ℝ))) : ℝ × ℝ).2 = q.1.2 := by
      rw [h1]
      exact neg_neg _
    exact Prod.ext h2 h3
  exact ⟨Under.isoMk ⟨φ, φ, hid, hid⟩ hφ, hφg⟩

/-- The correspondence is that of the normal bundles and not of the ambient frames: the
automorphism of the halation of the `x`-axis given by the reflection exchanges its two
coorientations. -/
theorem exists_equiv_exchanging_xAxisCoorientations :
    ∃ (χ : Under.mk xAxis.toNbhd ≅ Under.mk xAxis.toNbhd)
      (Φ : xAxis.Coorientation ≃ xAxis.Coorientation),
      (∀ (U : xAxis.NbhdIndex) (g : plane.ofOpens U.1 ⟶ plane),
        xAxis.IsInducedBy xAxis χ.hom.right U g →
          ∀ c c', xAxis.CarriesCoorientation xAxis U g c c' ↔ Φ c = c') ∧
      Φ (xAxisCoorientation 1 one_ne_zero) = xAxisCoorientation (-1) (by norm_num) := by
  obtain ⟨χ, hχ⟩ := exists_iso_isInducedBy_reflectionNear
  obtain ⟨Φ, hΦ⟩ := InteriorEmbedding.exists_equiv_carriesCoorientation χ
  exact ⟨χ, Φ, hΦ, (hΦ _ _ hχ _ _).1 carriesCoorientation_reflectionNear⟩

end HalationChecks

end
