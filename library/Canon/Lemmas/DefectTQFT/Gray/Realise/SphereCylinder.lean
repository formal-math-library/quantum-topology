/-
Cylinders between the spheres of two sequences.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.PresentationIndependence
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.PresentationCoherent

/-!
# Cylinders between two spheres of the same sequences

A cube between two sequences with the product cube over the upper one stacked on it, the latter
filled, leads from a sphere of the two sequences to any other one. It is the transfer between
them, so it does not depend on the filling.

## Main results

* `DefectTQFT.exists_stackedCube`: the stacked cubes exist between any charts.
* `DefectTQFT.isSphereTransfer_stackedCube`: they give the transfer.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X Y : StepSequence G f g}

/-- Transfers carry a ball of an identity to every other one. -/
theorem idBall_comp_sphereTransfer (hglyph : glyph.IsLineOrTurn) {S T : DefectObj D}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]}
    {V : DefectBordism (DefectObj.empty D) S} (hV : V.IsBall (productMark glyph X) ![1, 1, 1] ψS)
    {V' : DefectBordism (DefectObj.empty D) T}
    (hV' : V'.IsBall (productMark glyph X) ![1, 1, 1] ψT) {t : S ⟶ T}
    (ht : IsSphereTransfer (sphereMark glyph X X) (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψT.toHomeomorph x).1) t) : V.toHom ≫ t = V'.toHom := by
  obtain ⟨η, hη₀, hη, hX⟩ := X.exists_margin glyph
  have hn := fun {M : DefectObj D} {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X X)
      fun q => [cubeOutward q]} {U : DefectBordism (DefectObj.empty D) M}
      (hU : U.IsBall (productMark glyph X) ![1, 1, 1] ψ) =>
    isNormal_of_idBall hglyph hU (hX η le_rfl) hη (half_pos hη₀) (by linarith) fun _ => 0
  have hb : EqOn (productMark glyph X) (sphereMark glyph X X) cubeBoundary := by
    have := eqOn_heightSwitch (hX η le_rfl) (hX η le_rfl) hη₀.le (by linarith)
      (le_refl (0 : ℝ)) one_pos
    rwa [heightSwitch_self] at this
  exact (ht _ _ _ _ _ (hn hV) hb).pictured.unique (hn hV').pictured

/-- Between any spheres with the right pictures there is a stack of the cube between two sequences
and the product cube on the upper one. -/
theorem exists_stackedCube (hglyph : glyph.IsLineOrFold) {S T N : DefectObj D}
    (ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q])
    (ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y Y) fun q => [cubeOutward q])
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]) :
    ∃ W : DefectBordism (S.tensor T) N,
      W.IsBallWithHoles (vcompMark glyph X Y Y) ![1, 1, 2] ψ ψS 0 ψT (Pi.single 2 1) := by
  have hlt : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  obtain ⟨F, δ, hF⟩ := exists_isBallFrame_vcomp hlt X Y Y
  have hreg := isRegularPicture_vcompMark glyph hlt X Y Y ![1, 1, 2]
  obtain ⟨W, hW⟩ := exists_pictured_ballWithHoles hglyph ψ ψS ψT
    hF.toIsCollarFrame (o := 0) (o' := Pi.single 2 1) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> simp <;> norm_num) ⟨2, .inl (by simp)⟩
    (fun p hp _ => (vcompMark_holePlace glyph X Y Y hp).1)
    (fun p hp _ => (vcompMark_holePlace glyph X Y Y hp).2) hreg.isBent
    (isSemilinear_vcompMark glyph X Y Y) fun p hp =>
      hasLocalModel_vcompMark glyph hglyph X Y Y hp
  exact ⟨W, isBallWithHoles_of_isPictured hF _ _ _ _ _ hreg.isTame hW⟩

/-- A stacked cube with its upper hole filled by the product ball is the transfer between its
lower hole and its outside. -/
theorem isSphereTransfer_stackedCube (hglyph : glyph.IsLineOrFold) {S T N : DefectObj D}
    {ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph Y Y) fun q => [cubeOutward q]}
    {ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X Y) fun q => [cubeOutward q]}
    {V : DefectBordism (DefectObj.empty D) T} (hV : V.IsBall (productMark glyph Y) ![1, 1, 1] ψT)
    {W : DefectBordism (S.tensor T) N}
    (hW : W.IsBallWithHoles (vcompMark glyph X Y Y) ![1, 1, 2] ψ ψS 0 ψT (Pi.single 2 1)) :
    IsSphereTransfer (sphereMark glyph X Y) (fun x => (ψS.toHomeomorph x).1)
      (fun x => (ψ.toHomeomorph x).1)
      ((ρ_ S).inv ≫ (S ◁ (V.toHom : 𝟙_ (DefectObj D) ⟶ T)) ≫ W.toHom) := by
  have hlt : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  obtain ⟨P⟩ := nonempty_presentation hglyph
  obtain ⟨t₀, ht₀⟩ := exists_sphereTransfer hglyph (P.sphereChart X Y) ψ
  obtain ⟨s₁, hs₁⟩ := exists_sphereTransfer hglyph (P.sphereChart X Y) ψS
  obtain ⟨s₂, hs₂⟩ := exists_sphereTransfer hglyph (P.sphereChart Y Y) ψT
  obtain ⟨u, hu⟩ := exists_sphereTransfer hglyph ψS ψ
  obtain ⟨η, hη₀, hη, hm⟩ := exists_hasMargin (glyph := glyph) [X, Y]
  have hX := hm η le_rfl X (by simp)
  have hY := hm η le_rfl Y (by simp)
  obtain ⟨F, hF, hn⟩ := exists_isFrameNormal_vcomp glyph hlt P hη₀ hη hX hY hY
  obtain ⟨F', hF', hn'⟩ := hW.exists_isFrameNormal_vcomp glyph hlt hη₀ hη hX hY hY
  obtain rfl : F' = F := Homeomorph.ext fun q => (hF' q).trans (hF q).symm
  obtain ⟨ι, hι, eι⟩ := exists_scaledBox (Pi.single 2 2) one_pos
  have eι' : ∀ p, ι p = p + Pi.single 2 2 := fun p =>
    (eι p).trans (funext fun i => by simp only [Pi.add_apply]; ring)
  have key : (P.vcomp X Y Y).toHom ≫ t₀ = (s₁ ⊗ₘ s₂) ≫ W.toHom := by
    refine IsSphereTransfer.comp_eq_tensor_comp hlt (ψ₁ := P.sphereChart X Y) (ψ₁' := ψS)
      (ψ₂ := P.sphereChart Y Y) (ψ₂' := ψT) (ι₁ := Homeomorph.refl _) (ι₂ := ι)
      (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn)
      (by simpa only [Homeomorph.refl_apply, id_eq, eι'] using hn')
      ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ _ _ _ => Iff.rfl⟩ (.of_axisBox hι)
      (fun p hp => ?_) (fun p hp => ?_) (fun p q hp hq e => ?_) ht₀ hs₁ hs₂
    all_goals simp only [Homeomorph.refl_apply, id_eq, eι'] at *
    · obtain ⟨hb, -, hm', -⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y Y) hp
      refine ⟨⟨fun i => (hp i).1, fun i => (hp i).2.trans ?_⟩, fun h => ⟨hb h, ?_⟩⟩
      · fin_cases i <;> norm_num
      · exact hm'.trans (congrArg (sphereMark glyph _ _)
          (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
    · obtain ⟨-, hb, -, hm'⟩ := besidePart_cube 2 (sphereCell glyph X Y) (sphereCell glyph Y Y) hp
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ⟨hb h, ?_⟩⟩
      · have := (hp i).1
        fin_cases i <;> simp at this ⊢ <;> linarith
      · have := (hp i).2
        fin_cases i <;> simp at this ⊢ <;> linarith
      · exact hm'.trans (congrArg (sphereMark glyph _ _)
          (cubeClamp_of_mem ⟨fun i => (hp i).1, fun i => (hp i).2⟩))
    · have := congrFun e 2
      simp at this
      linarith [(hp 2).2, (hq 2).1]
  let v₀ : 𝟙_ (DefectObj D) ⟶ P.sphere Y Y := (P.idBall Y).toHom
  let v : 𝟙_ (DefectObj D) ⟶ T := V.toHom
  have he : v₀ ≫ s₂ = v := idBall_comp_sphereTransfer hlt (P.idBall_isBall Y) hV hs₂
  have hunit : (P.sphere X Y ◁ v₀) ≫ (P.vcomp X Y Y).toHom = (ρ_ (P.sphere X Y)).hom :=
    (P.isCoherent hglyph).vcomp_id (X := X) (Y := Y)
  have hfirst : t₀ = s₁ ≫ (ρ_ S).inv ≫ (S ◁ v) ≫ W.toHom := by
    calc t₀ = (ρ_ (P.sphere X Y)).inv ≫ ((P.sphere X Y ◁ v₀) ≫ (P.vcomp X Y Y).toHom) ≫ t₀ := by
          rw [hunit, Iso.inv_hom_id_assoc]
      _ = (ρ_ (P.sphere X Y)).inv ≫ (P.sphere X Y ◁ v₀) ≫ (s₁ ⊗ₘ s₂) ≫ W.toHom := by
          rw [Category.assoc]
          exact congrArg (fun m => (ρ_ (P.sphere X Y)).inv ≫ (P.sphere X Y ◁ v₀) ≫ m) key
      _ = (ρ_ (P.sphere X Y)).inv ≫ (s₁ ⊗ₘ v) ≫ W.toHom := by
          rw [← he]
          simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def, Category.assoc, rightUnitor_inv_naturality_assoc]
  have htri : s₁ ≫ u = t₀ := by
    obtain ⟨δ, Z, μ, ρ, hn₀, hb₀⟩ := exists_isNormal_id_sphere hlt X Y (P.sphereChart X Y)
    exact IsSphereTransfer.unique (hs₁.trans hu) ht₀ hn₀ hb₀
  obtain ⟨s₁', hs₁'⟩ := exists_sphereTransfer hglyph ψS (P.sphereChart X Y)
  have hinv : s₁' ≫ s₁ = 𝟙 S := by
    obtain ⟨δ, Z, μ, ρ, hn₀, hb₀⟩ := exists_isNormal_id_sphere hlt X Y ψS
    exact IsSphereTransfer.unique (hs₁'.trans hs₁) (.refl _ _) hn₀ hb₀
  have : (ρ_ S).inv ≫ (S ◁ v) ≫ W.toHom = u := by
    have h2 := congrArg (s₁' ≫ ·) (hfirst.symm.trans htri.symm)
    simpa only [← Category.assoc, hinv, Category.id_comp] using h2
  exact this ▸ hu

end DefectTQFT

end
