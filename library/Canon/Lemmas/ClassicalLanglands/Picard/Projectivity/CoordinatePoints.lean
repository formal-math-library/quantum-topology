import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.Coordinates
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Points with the same image in projective space, and products of coordinates

Two points in one chart have the same image exactly when the coordinate ratios take the same
values at them. The products of two systems of coordinates (the Segre map) therefore separate
everything that one of the two separates.

## Main results

* `ProjectiveCoordinates.comp_toProjectiveSpace_eq_iff`.
* `ProjectiveCoordinates.exists_separates`.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjectiveCoordinates

section

variable {A : Type u} [CommRing A] {Y Z : Scheme.{u}} {n : ℕ} {s : Y ⟶ Spec (.of A)}
  (D : ProjectiveCoordinates s n)

/-- Pulling back a restricted function. -/
theorem appLE_res (w : Z ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U) (hw : ⊤ ≤ w ⁻¹ᵁ V) (x : Γ(Y, U)) :
    w.appLE V ⊤ hw (Y.presheaf.map (homOfLE hVU).op x) =
      w.appLE U ⊤ (hw.trans (w.preimage_mono hVU)) x := by
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE]

/-- Two maps into a chart over the base have the same composite to projective space exactly when
they pull back the ratios to the same functions. -/
theorem comp_toProjectiveSpace_eq_iff (u v : Z ⟶ Y) (i : D.index) (hu : ⊤ ≤ u ⁻¹ᵁ D.chart i)
    (hv : ⊤ ≤ v ⁻¹ᵁ D.chart i) (h : u ≫ s = v ≫ s) :
    u ≫ D.toProjectiveSpace = v ≫ D.toProjectiveSpace ↔
      ∀ l, u.appLE (D.chart i) ⊤ hu (D.ratio i l) = v.appLE (D.chart i) ⊤ hv (D.ratio i l) := by
  constructor
  · intro he l
    rw [← D.appLE_coordinateRatio i l, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [he]
  · intro hl
    have hfac : ∀ (w : Z ⟶ Y) (hw : ⊤ ≤ w ⁻¹ᵁ D.chart i), ∃ w' : Z ⟶ Spec Γ(Y, D.chart i),
        w ≫ D.toProjectiveSpace = w' ≫ Spec.map (CommRingCat.ofHom (D.chartHom i)) ≫
          Proj.awayι (grading n A) (X (D.pivot i)) (coordinate_mem n A _) one_pos ∧
        w'.appTop = (Scheme.ΓSpecIso _).hom ≫ w.appLE (D.chart i) ⊤ hw := by
      intro w hw
      have hr : Set.range w ⊆ Set.range (D.chart i).ι := by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact hw (Opens.mem_top z)
      refine ⟨IsOpenImmersion.lift (D.chart i).ι w hr ≫ (D.chart i).toSpecΓ, ?_, ?_⟩
      · conv_lhs => rw [← IsOpenImmersion.lift_fac (D.chart i).ι w hr]
        rw [Category.assoc, D.ι_toProjectiveSpace, chartMap, Category.assoc]
      · have e := appLE_comp_ι (IsOpenImmersion.lift (D.chart i).ι w hr)
        simp only [IsOpenImmersion.lift_fac] at e
        rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, Category.assoc, e]
    obtain ⟨u', hu', hu''⟩ := hfac u hu
    obtain ⟨v', hv', hv''⟩ := hfac v hv
    rw [hu', hv']
    simp only [← Category.assoc]
    congr 1
    refine ext_of_isAffine ?_
    simp only [Scheme.Hom.comp_appTop, hu'', hv'']
    rw [Scheme.ΓSpecIso_naturality_assoc, Scheme.ΓSpecIso_naturality_assoc]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (grading n A) (coordinate_mem n A (D.pivot i)) z
    change u.appLE _ _ hu (D.chartHom i _) = v.appLE _ _ hv (D.chartHom i _)
    rw [D.chartHom_mk, evalHom, ← RingHom.comp_apply, ← RingHom.comp_apply,
      MvPolynomial.comp_eval₂Hom, MvPolynomial.comp_eval₂Hom]
    refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
    · refine RingHom.ext fun a ↦ ?_
      simp only [RingHom.comp_apply]
      simp only [baseHom, ← ConcreteCategory.comp_apply, Category.assoc,
        Scheme.Hom.appLE_comp_appLE, h]
    · funext l
      simpa using hl l

/-- A map sends a one point scheme into a chart or its complement. -/
theorem exists_top_le_preimage [Subsingleton Z] (u : Z ⟶ Y) (z : Z) :
    ∃ i, ⊤ ≤ u ⁻¹ᵁ D.chart i := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top (u z)))
  exact ⟨i, fun y _ ↦ by rwa [Subsingleton.elim y z]⟩

/-- Maps with the same composite to projective space map into the same charts. -/
theorem top_le_preimage_of_eq (u v : Z ⟶ Y) (i : D.index) (hu : ⊤ ≤ u ⁻¹ᵁ D.chart i)
    (he : u ≫ D.toProjectiveSpace = v ≫ D.toProjectiveSpace) : ⊤ ≤ v ⁻¹ᵁ D.chart i := by
  rwa [← D.preimage_basicOpen, ← Scheme.Hom.comp_preimage, ← he, Scheme.Hom.comp_preimage,
    D.preimage_basicOpen]

/-- The products of the coordinates of two systems. -/
noncomputable def prod {m N : ℕ} (E : ProjectiveCoordinates s m)
    (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1)) : ProjectiveCoordinates s N where
  index := D.index × E.index
  pivot i := e (D.pivot i.1, E.pivot i.2)
  chart i := D.chart i.1 ⊓ E.chart i.2
  iSup_chart := by
    simp only [iSup_prod, ← inf_iSup_eq, E.iSup_chart, inf_top_eq, D.iSup_chart]
  ratio i l := Y.presheaf.map (homOfLE inf_le_left).op (D.ratio i.1 (e.symm l).1) *
    Y.presheaf.map (homOfLE inf_le_right).op (E.ratio i.2 (e.symm l).2)
  ratio_pivot i := by simp [D.ratio_pivot, E.ratio_pivot]
  basicOpen_ratio i j := by
    simp only [Equiv.symm_apply_apply, Scheme.basicOpen_mul, Scheme.basicOpen_res,
      D.basicOpen_ratio, E.basicOpen_ratio]
    refine le_antisymm (le_inf (le_inf ?_ ?_) (le_inf ?_ ?_))
      (le_inf (le_inf inf_le_left (le_inf ?_ ?_)) (le_inf inf_le_left (le_inf ?_ ?_)))
    · exact inf_le_left.trans (inf_le_left.trans inf_le_left)
    · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
    · exact inf_le_left.trans (inf_le_right.trans inf_le_right)
    · exact inf_le_right.trans (inf_le_right.trans inf_le_right)
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_right.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right.trans inf_le_right
  ratio_mul i j l := by
    have hD := congrArg (Y.presheaf.map (homOfLE (inf_le_inf inf_le_left inf_le_left :
      (D.chart i.1 ⊓ E.chart i.2) ⊓ (D.chart j.1 ⊓ E.chart j.2) ≤ D.chart i.1 ⊓ D.chart j.1)).op)
      (D.ratio_mul i.1 j.1 (e.symm l).1)
    have hE := congrArg (Y.presheaf.map (homOfLE (inf_le_inf inf_le_right inf_le_right :
      (D.chart i.1 ⊓ E.chart i.2) ⊓ (D.chart j.1 ⊓ E.chart j.2) ≤ E.chart i.2 ⊓ E.chart j.2)).op)
      (E.ratio_mul i.2 j.2 (e.symm l).2)
    simp only [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp, Equiv.symm_apply_apply] at hD hE ⊢
    rw [← hD, ← hE]
    ring

/-- Maps from a point that the product does not separate are not separated by the first factor. -/
theorem comp_eq_of_prod_left [Subsingleton Z] (z : Z) {m N : ℕ} (E : ProjectiveCoordinates s m)
    (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1)) {u v : Z ⟶ Y} (h : u ≫ s = v ≫ s)
    (he : u ≫ (D.prod E e).toProjectiveSpace = v ≫ (D.prod E e).toProjectiveSpace) :
    u ≫ D.toProjectiveSpace = v ≫ D.toProjectiveSpace := by
  obtain ⟨⟨i, j⟩, hu⟩ := (D.prod E e).exists_top_le_preimage u z
  have hv := (D.prod E e).top_le_preimage_of_eq u v (i, j) hu he
  have hl := ((D.prod E e).comp_toProjectiveSpace_eq_iff u v (i, j) hu hv h).1 he
  refine (D.comp_toProjectiveSpace_eq_iff u v i (hu.trans (u.preimage_mono inf_le_left))
    (hv.trans (v.preimage_mono inf_le_left)) h).2 fun l ↦ ?_
  have := hl (e (l, E.pivot j))
  simp only [prod, Equiv.symm_apply_apply, E.ratio_pivot, map_one, mul_one] at this
  exact ((appLE_res u inf_le_left hu _).symm.trans this).trans (appLE_res v inf_le_left hv _)

/-- Maps from a point that the product does not separate are not separated by the second factor. -/
theorem comp_eq_of_prod_right [Subsingleton Z] (z : Z) {m N : ℕ} (E : ProjectiveCoordinates s m)
    (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1)) {u v : Z ⟶ Y} (h : u ≫ s = v ≫ s)
    (he : u ≫ (D.prod E e).toProjectiveSpace = v ≫ (D.prod E e).toProjectiveSpace) :
    u ≫ E.toProjectiveSpace = v ≫ E.toProjectiveSpace := by
  obtain ⟨⟨i, j⟩, hu⟩ := (D.prod E e).exists_top_le_preimage u z
  have hv := (D.prod E e).top_le_preimage_of_eq u v (i, j) hu he
  have hl := ((D.prod E e).comp_toProjectiveSpace_eq_iff u v (i, j) hu hv h).1 he
  refine (E.comp_toProjectiveSpace_eq_iff u v j (hu.trans (u.preimage_mono inf_le_right))
    (hv.trans (v.preimage_mono inf_le_right)) h).2 fun l ↦ ?_
  have := hl (e (D.pivot i, l))
  simp only [prod, Equiv.symm_apply_apply, D.ratio_pivot, map_one, one_mul] at this
  exact ((appLE_res u inf_le_right hu _).symm.trans this).trans (appLE_res v inf_le_right hv _)

end

variable {k : Type u} [Field k] {Y : Scheme.{u}} {s : Y ⟶ Spec (.of k)}

/-- For finitely many systems of coordinates one system separates all the rational points that
one of them separates. -/
theorem exists_separates {ι : Type*} {n : ι → ℕ} (D : ∀ i, ProjectiveCoordinates s (n i))
    (F : Finset ι) : ∃ (N : ℕ) (E : ProjectiveCoordinates s N),
      ∀ u v : Spec (.of k) ⟶ Y, u ≫ s = v ≫ s →
        u ≫ E.toProjectiveSpace = v ≫ E.toProjectiveSpace →
          ∀ i ∈ F, u ≫ (D i).toProjectiveSpace = v ≫ (D i).toProjectiveSpace := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0, {
      index := Unit
      pivot := fun _ ↦ 0
      chart := fun _ ↦ ⊤
      iSup_chart := iSup_const
      ratio := fun _ _ ↦ 1
      ratio_pivot := fun _ ↦ rfl
      basicOpen_ratio := fun _ _ ↦ by simp
      ratio_mul := fun _ _ _ ↦ by simp }, fun _ _ _ _ i hi ↦ by simp at hi⟩
  | insert a F _ ih =>
    obtain ⟨N, E, hE⟩ := ih
    have e : Fin (n a + 1) × Fin (N + 1) ≃ Fin (n a * N + n a + N + 1) :=
      finProdFinEquiv.trans (finCongr (by ring))
    refine ⟨_, (D a).prod E e, fun u v h he i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact comp_eq_of_prod_left _ (IsLocalRing.closedPoint k) E e h he
    · exact hE u v h (comp_eq_of_prod_right _ (IsLocalRing.closedPoint k) E e h he) i hi

end AlgebraicGeometry.ProjectiveCoordinates
