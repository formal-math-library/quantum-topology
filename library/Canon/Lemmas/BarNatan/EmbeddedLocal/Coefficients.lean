/-
Coefficients of embedded cobordisms in combinations that are related by local relations.
-/
import Canon.Lemmas.BarNatan.CylinderSphereModels
import Canon.Lemmas.BarNatan.EmbeddedLocal.ClosedComponents
import Canon.Lemmas.BarNatan.SphereComponent

/-!
# Coefficients and local relations

A surface without closed components does not occur in a stack with a surface that has one.  So its
coefficient does not change by the relation `S`, and modulo `m` it does not change if a closed torus
is replaced by the factor `m`.

## Main results

* `RefinedNotions.EmbeddedLocal.dvd_coeff_of_sphereRel`, `RefinedNotions.EmbeddedLocal.dvd_coeff_torus`.
-/

open Set Metric CategoryTheory BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open BarNatan.Underlying

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {B : Set ℂ} {S S' T T' : EmbeddedCob3 B} {n : ℤ}

/-- A number divides the coefficient of a surface in a combination if it does so in the generators
of a group that contains the combination. -/
theorem dvd_coeff_of_mem_closure {D : T ⟶ T'} {s : Set (freeOf T ⟶ freeOf T')}
    (h : ∀ y ∈ s, n ∣ coeff y D) {x : freeOf T ⟶ freeOf T'} (hx : x ∈ AddSubgroup.closure s) :
    n ∣ coeff x D :=
  AddSubgroup.closure_induction (p := fun y _ => n ∣ coeff y D) h (dvd_zero n)
    (fun _ _ _ _ hy hz => dvd_add hy hz) (fun _ _ hy => (dvd_neg (α := ℤ)).2 hy) hx

/-- The same for the composites of the combination. -/
theorem dvd_coeff_comp {D : T ⟶ T'} {s : Set (freeOf S ⟶ freeOf S')}
    (h : ∀ (f : T ⟶ S) (g : S' ⟶ T'), ∀ y ∈ s, n ∣ coeff (freeMk f ≫ y ≫ freeMk g) D)
    (a : freeOf T ⟶ freeOf S) (b : freeOf S' ⟶ freeOf T') {x : freeOf S ⟶ freeOf S'}
    (hx : x ∈ AddSubgroup.closure s) : n ∣ coeff (a ≫ x ≫ b) D :=
  dvd_coeff_of_mem_closure (s := {y | n ∣ coeff y D}) (fun _ h => h)
    (comp_mem_closure (fun f g y hy => AddSubgroup.subset_closure (h f g y hy)) a b hx)

/-- Three cobordisms, composed as formal combinations. -/
theorem freeMk_comp_comp (f : T ⟶ S) (h : S ⟶ S') (g : S' ⟶ T') :
    freeMk f ≫ freeMk h ≫ freeMk g = freeMk (f ≫ h ≫ g) :=
  (congrArg (freeMk f ≫ ·) ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp h g).symm).trans
    ((Free.embedding ℤ (EmbeddedCob3 B)).map_comp f (h ≫ g)).symm

variable {C D : Set (ℂ × ℝ)}

/-- A surface without closed components does not occur in a stack with a closed component. -/
theorem coeff_comp_eq_zero (f : T ⟶ S) (g : S' ⟶ T') (hC : IsCobordism B (curve S') (curve S) C)
    (hv : IsVertical C) (hD : IsCobordism B (curve T') (curve T) D) (hv' : IsVertical D) {p : ℂ × ℝ}
    (hp : (connectedComponentIn C p).Nonempty)
    (h : connectedComponentIn C p ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (h' : closedPieces D = ∅) :
    coeff (freeMk f ≫ freeMk (homMk C hC hv) ≫ freeMk g) (homMk D hD hv') = 0 := by
  classical
  rw [freeMk_comp_comp, coeff_freeMk, if_neg]
  exact comp_homMk_comp_ne f g hC hv hD hv' ⟨_, ⟨p, connectedComponentIn_nonempty_iff.1 hp, rfl⟩, h⟩
    h'

/-- The relation `S` does not change the coefficient of a surface without closed components. -/
theorem dvd_coeff_of_sphereRel (n : ℤ) (hD : IsCobordism B (curve T') (curve T) D)
    (hv' : IsVertical D) (h' : closedPieces D = ∅) (a : freeOf T ⟶ freeOf S)
    (b : freeOf S' ⟶ freeOf T') {x x' : freeOf S ⟶ freeOf S'} (h : sphereRel x x') :
    n ∣ coeff (a ≫ (x - x') ≫ b) (homMk D hD hv') := by
  refine dvd_coeff_comp ?_ a b h
  rintro f g y ⟨C, hC, hv, ⟨p, hp, hs, -⟩, rfl⟩
  rw [coeff_comp_eq_zero f g hC hv hD hv' ⟨p, mem_connectedComponentIn hp⟩ hs h']
  exact dvd_zero n

/-- If a closed component is replaced by the factor `m`, then the coefficient of a surface without
closed components does not change modulo `m`. -/
theorem dvd_coeff_torus (m : ℤ) (f : T ⟶ S) (g : S' ⟶ T')
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C)
    (hD : IsCobordism B (curve T') (curve T) D) (hv' : IsVertical D) {p : ℂ × ℝ}
    (hp : (connectedComponentIn C p).Nonempty)
    (h : connectedComponentIn C p ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) (h' : closedPieces D = ∅)
    (k : S ⟶ S') : m ∣ coeff (freeMk f ≫ (freeMk (homMk C hC hv) - m • freeMk k) ≫ freeMk g)
      (homMk D hD hv') := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, coeff_sub,
    coeff_comp_eq_zero f g hC hv hD hv' hp h h', zero_sub, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul]
  exact (dvd_neg (α := ℤ)).2 (Dvd.intro _ rfl)

/-- The empty surface does not occur in a stack with a surface that is not empty. -/
theorem coeff_comp_id (hT : curve T = ∅) (f : T ⟶ S) (g : S' ⟶ T)
    (hC : IsCobordism B (curve S') (curve S) C) (hv : IsVertical C) (h : C.Nonempty) :
    coeff (freeMk f ≫ freeMk (homMk C hC hv) ≫ freeMk g) (𝟙 T) = 0 := by
  classical
  rw [freeMk_comp_comp, coeff_freeMk, if_neg]
  obtain ⟨⟨A, hA, hAv⟩, rfl⟩ := Quotient.exists_rep f
  obtain ⟨⟨D, hD, hDv⟩, rfl⟩ := Quotient.exists_rep g
  intro e
  obtain ⟨H, -, -, -, -, -, hH⟩ : BoundaryIsotopic (stack A (stack C D)) (curtain (curve T)) :=
    Quotient.exact e
  obtain ⟨⟨z, t⟩, hz⟩ := h
  have h1 : (z, (t + 1) / 4) ∈ stack A (stack C D) :=
    Or.inl (Or.inr (by convert hz using 2; ring))
  have h2 : H 1 (z, (t + 1) / 4) ∈ curtain (curve T) := hH ▸ mem_image_of_mem _ h1
  rw [hT] at h2
  exact h2.1

/-- The empty surface does not occur in a stack with one of four surfaces that are not empty. -/
theorem coeff_comp_fourTube_id (hT : curve T = ∅) (f : T ⟶ S) (g : S' ⟶ T)
    {C : Fin 4 → Set (ℂ × ℝ)} (hC : ∀ k, IsCobordism B (curve S') (curve S) (C k))
    (hv : ∀ k, IsVertical (C k)) (h : ∀ k, (C k).Nonempty) :
    coeff (freeMk f ≫ (freeMk (homMk (C 0) (hC 0) (hv 0)) + freeMk (homMk (C 2) (hC 2) (hv 2)) -
      (freeMk (homMk (C 1) (hC 1) (hv 1)) + freeMk (homMk (C 3) (hC 3) (hv 3)))) ≫ freeMk g)
        (𝟙 T) = 0 := by
  have hadd : ∀ x y : freeOf T ⟶ freeOf T, coeff (x + y) (𝟙 T) = coeff x (𝟙 T) + coeff y (𝟙 T) :=
    fun _ _ => rfl
  simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_sub, Preadditive.comp_add,
    coeff_sub, hadd, coeff_comp_id hT f g (hC _) (hv _) (h _), add_zero, sub_zero]

/-- A surface with two discs and a tube in a window is not empty. -/
theorem nonempty_of_tubeAndDiscs {e : ℂ × ℝ → ℂ × ℝ} {k : ℕ}
    (h : ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e (Complex.I ^ k * q.1, q.2) ∈ C ↔
      (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)) :
    C.Nonempty := by
  refine ⟨_, (h (⟨1, -1⟩, 0) ?_).2 ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, by norm_num⟩
    norm_num
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num

/-- The coefficient of the empty surface in the difference between a torus and a multiple of the
empty surface. -/
theorem coeff_torus_sub_id (m : ℤ) (hT : curve T = ∅)
    (h : IsCobordism B (curve T) (curve T) SphereModels.torus) :
    coeff (freeMk (homMk _ h SphereModels.isVertical_torus) - m • freeMk (𝟙 T)) (𝟙 T) = -m := by
  classical
  obtain ⟨e⟩ := SphereModels.nonempty_homeomorph_torus
  have h1 := coeff_comp_id hT (𝟙 T) (𝟙 T) h SphereModels.isVertical_torus ⟨_, (e (1, 1)).2⟩
  rw [freeMk_comp_comp, Category.id_comp, Category.comp_id] at h1
  have h2 : coeff (m • freeMk (𝟙 T)) (𝟙 T) = m * coeff (freeMk (𝟙 T)) (𝟙 T) := rfl
  rw [coeff_sub, h1, h2, coeff_freeMk, if_pos rfl, mul_one, zero_sub]

end RefinedNotions.EmbeddedLocal
