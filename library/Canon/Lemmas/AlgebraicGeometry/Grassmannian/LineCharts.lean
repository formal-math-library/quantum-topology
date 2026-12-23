import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData

/-!
# The charts of the lines in a plane

The quotient of two Plücker coordinates is invertible exactly where both charts meet, and scalars
are constants on the charts. For lines in a coordinate space on two letters the chart of either
coordinate is the affine line.

* `Grassmannian.basicOpen_chartRatio`, `Grassmannian.baseHom_chart`;
* `Grassmannian.lineChartEquiv`: `k[t] ≃ₐ Away (coordinate of i₀)`, with `t` the ratio of `i₁`.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

noncomputable section

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- A morphism to an affine base, known on an open subscheme, gives the scalars there. -/
private theorem baseHom_of_comp {A : Type u} [CommRing A] {X : Scheme.{u}} (t : X ⟶ Spec (.of A))
    (U : X.Opens) (φ : CommRingCat.of A ⟶ Γ(X, U)) (h : U.ι ≫ t = U.toSpecΓ ≫ Spec.map φ) :
    baseHom t U = φ.hom := by
  have h' := congrArg
    (fun f => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop ≫ U.topIso.hom) h
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Scheme.Opens.ι_appTop] at h'
  exact congrArg CommRingCat.Hom.hom (Eq.trans (congrArg ((Scheme.ΓSpecIso (.of A)).inv ≫ ·)
    ((congrArg (t.appTop ≫ ·) (X.presheaf.map_comp _ _)).trans (Category.assoc _ _ _).symm)) h')

/-- Scalars are constant on a chart. -/
theorem baseHom_chart (J : Fin d → ι) (c : k) :
    baseHom (toBase k ι d) (Proj.basicOpen (grading k ι d) (coordinate J)) c =
      Proj.awayToSection (grading k ι d) (coordinate J)
        (algebraMap k (Away (grading k ι d) (coordinate (k := k) J)) c) := by
  let U : (scheme k ι d).Opens := Proj.basicOpen (grading k ι d) (coordinate J)
  let φ : CommRingCat.of k ⟶ Γ(scheme k ι d, U) :=
    CommRingCat.ofHom (scalarHom (k := k) (ι := ι) (d := d)) ≫
      CommRingCat.ofHom (fromZeroRingHom (grading k ι d) (.powers (coordinate (k := k) J))) ≫
        Proj.awayToSection (grading k ι d) (coordinate J)
  have h : U.ι ≫ toBase k ι d = U.toSpecΓ ≫ Spec.map φ := by
    simp only [φ, Spec.map_comp, ← Category.assoc, toBase]
    congr 1
    rw [Category.assoc, ← Category.assoc U.toSpecΓ]
    exact (Iso.inv_comp_eq _).mp ((Category.assoc _ _ _).symm.trans
      (Proj.awayι_toSpecZero (grading k ι d) (coordinate J) (coordinate_mem_grading J) one_pos))
  exact DFunLike.congr_fun (baseHom_of_comp _ U φ h) c

/-- Two charts meet where the ratio of their coordinates is invertible. -/
theorem basicOpen_chartRatio (J K : Fin d → ι) :
    (scheme k ι d).basicOpen
        (Proj.awayToSection (grading k ι d) (coordinate J) (chartCoordinate J K)) =
      Proj.basicOpen (grading k ι d) (coordinate J) ⊓
        Proj.basicOpen (grading k ι d) (coordinate K) := by
  let 𝒜 := grading k ι d
  let U : (scheme k ι d).Opens := Proj.basicOpen 𝒜 (coordinate J)
  have h := Proj.awayι_preimage_basicOpen 𝒜 (coordinate_mem_grading (k := k) J) one_pos
    (coordinate_mem_grading K) one_pos
  replace h := congrArg (fun W => Proj.basicOpenToSpec 𝒜 (coordinate J) ⁻¹ᵁ W) h
  simp only [← Scheme.Hom.comp_preimage] at h
  have hι : Proj.basicOpenToSpec 𝒜 (coordinate J) ≫
      Proj.awayι 𝒜 (coordinate J) (coordinate_mem_grading J) one_pos = U.ι := by
    rw [← Proj.basicOpenIsoSpec_hom 𝒜 (coordinate J) (coordinate_mem_grading J) one_pos,
      Proj.awayι, Iso.hom_inv_id_assoc]
  rw [hι] at h
  have h' := congrArg (fun W => U.ι ''ᵁ W) h
  simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h'
  refine Eq.trans ?_ h'.symm
  let z : CommRingCat.of (Away 𝒜 (coordinate (k := k) J)) := chartCoordinate J K
  show _ = U.ι ''ᵁ Proj.basicOpenToSpec _ (coordinate J) ⁻¹ᵁ PrimeSpectrum.basicOpen
    (Away.isLocalizationElem (coordinate_mem_grading J) (coordinate_mem_grading K))
  have e : Away.isLocalizationElem (coordinate_mem_grading J) (coordinate_mem_grading K) = z :=
    HomogeneousLocalization.val_injective _ (by
      simp [z, chartCoordinate, Away.isLocalizationElem, Away.val_mk])
  rw [e]
  have hz : (Spec _).basicOpen ((Scheme.ΓSpecIso _).inv z) = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine z
  erw [← hz, Scheme.preimage_basicOpen, Proj.basicOpenToSpec_app_top,
    Scheme.Opens.ι_image_basicOpen_topIso_inv]
  exact congrArg _ (congrArg _ (Iso.inv_hom_id_apply (Scheme.ΓSpecIso _) z).symm)

/-- An algebra map out of a chart is determined by the chart matrix. -/
theorem algHom_ext_chartMatrix {A : Type*} [CommRing A] [Algebra k A] {J : Fin d → ι}
    {θ θ' : Away (grading k ι d) (coordinate (k := k) J) →ₐ[k] A}
    (h : (chartMatrix J).map θ = (chartMatrix J).map θ') : θ = θ' := by
  refine (liftPoint_map_chartMatrix θ).symm.trans (Eq.trans ?_ (liftPoint_map_chartMatrix θ'))
  simp only [h]

section Line

variable (i₀ i₁ : ι)

/-- The map `k[t] → Away` sending `t` to the ratio of the coordinate `i₁`. -/
def lineChartHom :
    Polynomial k →ₐ[k] Away (grading k ι 1) (coordinate (k := k) fun _ : Fin 1 => i₀) :=
  Polynomial.aeval (chartCoordinate (fun _ => i₀) fun _ => i₁)

variable {i₀ i₁} [DecidableEq ι]

/-- The row `(1, t)`. -/
def lineMatrix (i₀ : ι) : Matrix (Fin 1) ι (Polynomial k) :=
  Matrix.of fun _ i => if i = i₀ then 1 else Polynomial.X

theorem isUnit_eval_lineMatrix (i₀ : ι) :
    IsUnit (eval (k := k) (lineMatrix (k := k) i₀) (coordinate fun _ : Fin 1 => i₀)) :=
  isUnit_eval_coordinate (by simp [lineMatrix])

theorem liftPoint_lineMatrix_chartCoordinate (i : ι) :
    liftPoint (lineMatrix (k := k) i₀) (isUnit_eval_lineMatrix i₀)
      (chartCoordinate (fun _ => i₀) fun _ => i) = if i = i₀ then 1 else Polynomial.X := by
  have h : (↑(isUnit_eval_lineMatrix (k := k) i₀).unit⁻¹ : Polynomial k) = 1 :=
    Units.inv_eq_of_mul_eq_one_right (by simp [eval_coordinate, lineMatrix])
  rw [chartCoordinate, liftPoint_mk, pow_one, h, mul_one, eval_coordinate]
  simp [lineMatrix]

/-- The chart of a coordinate on the lines in a plane is the affine line. -/
def lineChartEquiv (hne : i₁ ≠ i₀) (htwo : ∀ i : ι, i = i₀ ∨ i = i₁) :
    Polynomial k ≃ₐ[k] Away (grading k ι 1) (coordinate (k := k) fun _ : Fin 1 => i₀) :=
  AlgEquiv.ofAlgHom (lineChartHom i₀ i₁)
    (liftPoint (lineMatrix i₀) (isUnit_eval_lineMatrix i₀))
    (by
      refine algHom_ext_chartMatrix ?_
      ext a i
      have hup : Function.update (fun _ : Fin 1 => i₀) a i = fun _ => i :=
        funext fun b => by rw [Subsingleton.elim b a, Function.update_self]
      simp only [Matrix.map_apply, chartMatrix, Matrix.of_apply, hup, AlgHom.comp_apply,
        AlgHom.id_apply, liftPoint_lineMatrix_chartCoordinate]
      rcases htwo i with rfl | rfl
      · rw [if_pos rfl, map_one]
        have h1 := congrFun (congrFun (chartMatrix_submatrix (k := k) (J := fun _ : Fin 1 => i)) a) a
        simp only [Matrix.submatrix_apply, id, Matrix.one_apply_eq, chartMatrix, Matrix.of_apply,
          hup] at h1
        exact congrArg _ h1.symm
      · rw [if_neg hne, lineChartHom, Polynomial.aeval_X])
    (by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, lineChartHom, Polynomial.aeval_X, AlgHom.id_apply,
        liftPoint_lineMatrix_chartCoordinate, if_neg hne])

/-- The equivalence sends `t` to the ratio of coordinates. -/
theorem lineChartEquiv_X (hne : i₁ ≠ i₀) (htwo : ∀ i : ι, i = i₀ ∨ i = i₁) :
    lineChartEquiv (k := k) hne htwo Polynomial.X = chartCoordinate (fun _ => i₀) fun _ => i₁ :=
  Polynomial.aeval_X _

end Line

end Grassmannian

end
