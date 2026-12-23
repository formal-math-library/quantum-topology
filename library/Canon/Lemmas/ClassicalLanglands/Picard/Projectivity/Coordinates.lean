import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Local coordinates and maps to projective space

Coordinates on `s : Y ⟶ Spec A` in `ℙⁿ` are finitely many opens covering `Y`, each with one of
the `n + 1` homogeneous coordinates non-vanishing on it, and the ratios of all coordinates to that
one. This is what sections of a line bundle without common zero give. They define a morphism to
`ℙⁿ` over `A` with these opens and ratios.

## Main results

* `ProjectiveCoordinates.preimage_basicOpen`, `ProjectiveCoordinates.appLE_coordinateRatio`.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-- Scaling the arguments of a homogeneous polynomial multiplies its value by a power. -/
theorem eval₂_mul_left_of_isHomogeneous {σ R S : Type*} [CommRing R] [CommRing S]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) (c : R →+* S) (a : S) (v : σ → S) :
    eval₂ c (fun i => a * v i) p = a ^ d * eval₂ c v p := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hp.degree_eq_sum_deg_support he, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {A : Type u} [CommRing A] {Y : Scheme.{u}}

/-- Restricting the map from the base ring to a smaller open. -/
theorem map_baseHom (s : Y ⟶ Spec (.of A)) {U W : Y.Opens} (h : W ≤ U) (a : A) :
    Y.presheaf.map (homOfLE h).op (baseHom s U a) = baseHom s W a := by
  simp only [baseHom, ← ConcreteCategory.comp_apply, Category.assoc, Scheme.Hom.appLE_map]

/-- Functions on an open pulled back along a map into it. -/
theorem appLE_comp_ι {X : Scheme.{u}} {U : Y.Opens} (g : X ⟶ U.toScheme) :
    (g ≫ U.ι).appLE U ⊤
        (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]) =
      U.topIso.inv ≫ g.appTop := by
  rw [← Scheme.Hom.appLE_comp_appLE (V := ⊤) g U.ι U ⊤ (by rw [Scheme.Opens.ι_preimage_self])
      (by rw [Scheme.Hom.preimage_top])]
  congr 1
  · simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  · exact g.app_eq_appLE.symm

/-- A map that is given on an open by a map of the ring of an affine open of the target pulls the
functions back by that map. -/
theorem comp_appLE_eq {P : Scheme.{u}} {U : P.Opens} {R : CommRingCat.{u}}
    (e : U.toScheme ≅ Spec R) (σ : R ⟶ Γ(P, U))
    (he : e.hom.appTop = (Scheme.ΓSpecIso R).hom ≫ σ ≫ U.topIso.inv) (f : Y ⟶ P) {V : Y.Opens}
    (hV : V ≤ f ⁻¹ᵁ U) (ρ : R ⟶ Γ(Y, V))
    (hf : V.ι ≫ f = V.toSpecΓ ≫ Spec.map ρ ≫ e.inv ≫ U.ι) : σ ≫ f.appLE U V hV = ρ := by
  have h : e.hom.appTop ≫ e.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    rfl
  rw [he, Category.assoc, Category.assoc, ← Iso.eq_inv_comp, Category.comp_id] at h
  have hV' : ⊤ ≤ V.ι ⁻¹ᵁ V := by rw [Scheme.Opens.ι_preimage_self]
  have h1 : f.appLE U V hV ≫ V.topIso.inv = (V.ι ≫ f).appLE U ⊤ (hV'.trans
      (V.ι.preimage_mono hV)) := by
    rw [← Scheme.Hom.appLE_comp_appLE V.ι f U V ⊤ hV hV']
    congr 1
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have h2 := appLE_comp_ι (V.toSpecΓ ≫ Spec.map ρ ≫ e.inv)
  simp only [Category.assoc] at h2
  rw [← cancel_mono V.topIso.inv, Category.assoc, h1]
  simp only [hf]
  rw [h2, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
  simp only [Category.assoc]
  rw [reassoc_of% h, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  erw [Iso.inv_hom_id_assoc]

/-- Coordinates of a scheme over `Spec A` in projective `n`-space, given on finitely many opens on
each of which one coordinate is invertible. -/
structure ProjectiveCoordinates (s : Y ⟶ Spec (.of A)) (n : ℕ) where
  /-- The index type of the opens. -/
  index : Type
  /-- There are finitely many opens. -/
  [finite_index : Finite index]
  /-- The coordinate that does not vanish on an open. -/
  pivot : index → Fin (n + 1)
  /-- The opens. -/
  chart : index → Y.Opens
  /-- The opens cover. -/
  iSup_chart : ⨆ i, chart i = ⊤
  /-- The ratio of a coordinate to the pivot. -/
  ratio (i : index) (l : Fin (n + 1)) : Γ(Y, chart i)
  /-- The pivot over itself is one. -/
  ratio_pivot (i : index) : ratio i (pivot i) = 1
  /-- An open meets another where the ratio of the pivots is invertible. -/
  basicOpen_ratio (i j : index) : Y.basicOpen (ratio i (pivot j)) = chart i ⊓ chart j
  /-- Ratios multiply on overlaps. -/
  ratio_mul (i j : index) (l : Fin (n + 1)) :
    Y.presheaf.map (homOfLE (inf_le_left : chart i ⊓ chart j ≤ chart i)).op (ratio i (pivot j)) *
        Y.presheaf.map (homOfLE (inf_le_right : chart i ⊓ chart j ≤ chart j)).op (ratio j l) =
      Y.presheaf.map (homOfLE (inf_le_left : chart i ⊓ chart j ≤ chart i)).op (ratio i l)

namespace ProjectiveCoordinates

variable {n : ℕ} {s : Y ⟶ Spec (.of A)} (D : ProjectiveCoordinates s n)

instance : Finite D.index := D.finite_index

/-- The value of a polynomial at the ratios, restricted to a smaller open. -/
noncomputable def evalHom (i : D.index) {W : Y.Opens} (h : W ≤ D.chart i) :
    MvPolynomial (Fin (n + 1)) A →+* Γ(Y, W) :=
  eval₂Hom (baseHom s W) fun l => Y.presheaf.map (homOfLE h).op (D.ratio i l)

/-- The value of a pivot on the overlap is a unit. -/
theorem isUnit_evalHom_mul (i j : D.index) :
    IsUnit (D.evalHom i (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i)
      (X (D.pivot i) * X (D.pivot j))) := by
  simp only [evalHom, map_mul, eval₂Hom_X', D.ratio_pivot, map_one, one_mul]
  exact isUnit_of_isUnit_res (Y := Y) (D.ratio i (D.pivot j)) (D.basicOpen_ratio i j)
where
  isUnit_of_isUnit_res {Y : Scheme.{u}} {U W : Y.Opens} {h : W ≤ U} (f : Γ(Y, U))
      (hf : Y.basicOpen f = W) : IsUnit (Y.presheaf.map (homOfLE h).op f) := by
    subst hf
    exact Y.toRingedSpace.isUnit_res_basicOpen f

/-- The map from the chart ring of projective space. -/
noncomputable def chartHom (i : D.index) :
    Away (grading n A) (X (D.pivot i) : MvPolynomial (Fin (n + 1)) A) →+* Γ(Y, D.chart i) :=
  (Localization.awayLift (D.evalHom i le_rfl) (X (D.pivot i))
      (by simp [evalHom, D.ratio_pivot])).comp
    (algebraMap (Away (grading n A) (X (D.pivot i))) (Localization.Away (X (D.pivot i))))

/-- The value of a fraction on a chart. -/
theorem chartHom_mk (i : D.index) (m : ℕ) (p : MvPolynomial (Fin (n + 1)) A)
    (hp : p ∈ grading n A (m • 1)) :
    D.chartHom i (Away.mk (grading n A) (coordinate_mem n A (D.pivot i)) m p hp) =
      D.evalHom i le_rfl p := by
  rw [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  refine (Localization.awayLift_mk _ _ p 1 ?_ m).trans (by simp)
  simp [evalHom, D.ratio_pivot]

/-- The value of the ratio of two coordinates. -/
theorem chartHom_coordinateFraction (i : D.index) (l : Fin (n + 1)) :
    D.chartHom i (coordinateFraction n A (D.pivot i) l) = D.ratio i l := by
  rw [coordinateFraction, Away.isLocalizationElem, D.chartHom_mk]
  simp [evalHom]

/-- The map from one chart to projective space. -/
noncomputable def chartMap (i : D.index) : (D.chart i).toScheme ⟶ projectiveSpaceRing n A :=
  (D.chart i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (D.chartHom i)) ≫
    Proj.awayι (grading n A) (X (D.pivot i)) (coordinate_mem n A _) one_pos

/-- The map from the ring of the intersection of two charts. -/
noncomputable def interHom (i j : D.index) :
    Away (grading n A) (X (D.pivot i) * X (D.pivot j) : MvPolynomial (Fin (n + 1)) A) →+*
      Γ(Y, D.chart i ⊓ D.chart j) :=
  (Localization.awayLift (D.evalHom i inf_le_left) _ (D.isUnit_evalHom_mul i j)).comp
    (algebraMap (Away (grading n A) (X (D.pivot i) * X (D.pivot j)))
      (Localization.Away (X (D.pivot i) * X (D.pivot j))))

/-- The value of a fraction on the intersection of two charts. -/
theorem interHom_mk_mul (i j : D.index) (m : ℕ) (p : MvPolynomial (Fin (n + 1)) A)
    (hx : (X (D.pivot i) * X (D.pivot j) : MvPolynomial (Fin (n + 1)) A) ∈ grading n A (1 + 1))
    (hp : p ∈ grading n A (m • (1 + 1))) :
    D.interHom i j (Away.mk (grading n A) hx m p hp) *
        D.evalHom i inf_le_left ((X (D.pivot i) * X (D.pivot j)) ^ m) =
      D.evalHom i inf_le_left p := by
  rw [interHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  have h : Localization.mk p
      (⟨(X (D.pivot i) * X (D.pivot j)) ^ m, m, rfl⟩ :
        Submonoid.powers (X (D.pivot i) * X (D.pivot j) : MvPolynomial (Fin (n + 1)) A)) *
      algebraMap _ _ ((X (D.pivot i) * X (D.pivot j) : MvPolynomial (Fin (n + 1)) A) ^ m) =
        algebraMap _ _ p := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ p _
  have := congrArg (Localization.awayLift (D.evalHom i inf_le_left) _ (D.isUnit_evalHom_mul i j)) h
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  exact this

/-- On an overlap the first chart ring maps through that of the overlap. -/
theorem interHom_awayMap_left (i j : D.index) :
    (D.interHom i j).comp (awayMap (grading n A) (coordinate_mem n A (D.pivot j)) rfl) =
      (Y.presheaf.map (homOfLE (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i)).op).hom.comp
        (D.chartHom i) := by
  refine RingHom.ext fun z => ?_
  obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (grading n A) (coordinate_mem n A (D.pivot i)) z
  refine ((D.isUnit_evalHom_mul i j).pow m).mul_right_cancel ?_
  rw [← map_pow, RingHom.comp_apply, RingHom.comp_apply, awayMap_mk, D.interHom_mk_mul,
    D.chartHom_mk]
  have : Y.presheaf.map (homOfLE (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i)).op
      (D.evalHom i le_rfl p) = D.evalHom i inf_le_left p := by
    rw [evalHom, evalHom, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
    · exact RingHom.ext fun a => map_baseHom s _ a
    · funext l
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
  rw [this, map_mul, map_pow]
  simp only [evalHom, eval₂Hom_X', D.ratio_pivot, map_one, map_mul, map_pow, one_mul]

/-- On an overlap the second chart ring maps through that of the overlap. -/
theorem interHom_awayMap_right (i j : D.index) :
    (D.interHom i j).comp (awayMap (grading n A) (coordinate_mem n A (D.pivot i)) (mul_comm _ _)) =
      (Y.presheaf.map (homOfLE (inf_le_right : D.chart i ⊓ D.chart j ≤ D.chart j)).op).hom.comp
        (D.chartHom j) := by
  refine RingHom.ext fun z => ?_
  obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective (grading n A) (coordinate_mem n A (D.pivot j)) z
  refine ((D.isUnit_evalHom_mul i j).pow m).mul_right_cancel ?_
  rw [← map_pow, RingHom.comp_apply, RingHom.comp_apply, awayMap_mk, D.interHom_mk_mul,
    D.chartHom_mk]
  have hm : p.IsHomogeneous m := by simpa using hp
  simp only [evalHom, map_mul, map_pow, eval₂Hom_X', D.ratio_pivot, map_one, one_mul, one_pow,
    mul_one, coe_eval₂Hom]
  have h1 : (fun l => Y.presheaf.map (homOfLE (inf_le_left :
      D.chart i ⊓ D.chart j ≤ D.chart i)).op (D.ratio i l)) = fun l =>
      Y.presheaf.map (homOfLE (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i)).op
        (D.ratio i (D.pivot j)) *
      Y.presheaf.map (homOfLE (inf_le_right : D.chart i ⊓ D.chart j ≤ D.chart j)).op
        (D.ratio j l) := funext fun l => (D.ratio_mul i j l).symm
  rw [h1, eval₂_mul_left_of_isHomogeneous hm, mul_comm]
  congr 1
  rw [← coe_eval₂Hom, ← coe_eval₂Hom, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
  refine (MvPolynomial.eval₂Hom_congr ?_ ?_ rfl).symm
  · exact RingHom.ext fun a => map_baseHom s _ a
  · funext l
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

/-- The chart ring of a product maps to projective space through that of a factor. -/
theorem specMap_awayMap_awayι {m m' : ℕ} {f g x : MvPolynomial (Fin (n + 1)) A}
    (hf : f ∈ grading n A m) (hm : 0 < m) (hg : g ∈ grading n A m') (hx : x = f * g)
    (hx' : x ∈ grading n A (m + m')) (hm' : 0 < m + m') :
    Spec.map (CommRingCat.ofHom (awayMap (grading n A) hg hx)) ≫ Proj.awayι (grading n A) f hf hm =
      Proj.awayι (grading n A) x hx' hm' := by
  subst hx
  exact Proj.SpecMap_awayMap_awayι _ _ _ _ _

/-- The maps of two charts agree on their overlap. -/
theorem homOfLE_chartMap (i j : D.index) :
    Y.homOfLE (inf_le_left : D.chart i ⊓ D.chart j ≤ D.chart i) ≫ D.chartMap i =
      Y.homOfLE (inf_le_right : D.chart i ⊓ D.chart j ≤ D.chart j) ≫ D.chartMap j := by
  simp only [chartMap]
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, ← Spec.map_comp_assoc,
    ← Spec.map_comp_assoc]
  have hl := congrArg CommRingCat.ofHom (D.interHom_awayMap_left i j)
  have hr := congrArg CommRingCat.ofHom (D.interHom_awayMap_right i j)
  simp only [CommRingCat.ofHom_comp, CommRingCat.ofHom_hom] at hl hr
  rw [← hl, ← hr, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  have hX := SetLike.mul_mem_graded (coordinate_mem n A (D.pivot i))
    (coordinate_mem n A (D.pivot j))
  exact congrArg _ (congrArg _ ((specMap_awayMap_awayι _ _ _ _ hX two_pos).trans
    (specMap_awayMap_awayι _ _ _ _ hX two_pos).symm))

/-- The covering of the source. -/
noncomputable abbrev openCover : Y.OpenCover :=
  Y.openCoverOfIsOpenCover D.chart (IsOpenCover.mk D.iSup_chart)

/-- The morphism to projective space with the given coordinates. -/
noncomputable def toProjectiveSpace : Y ⟶ projectiveSpaceRing n A :=
  D.openCover.glueMorphisms D.chartMap fun i j => by
    refine (cancel_epi (isPullback_opens_inf (X := Y) (D.chart i) (D.chart j)).isoPullback.hom).1 ?_
    refine (IsPullback.isoPullback_hom_fst_assoc _ _).trans
      ((D.homOfLE_chartMap i j).trans (IsPullback.isoPullback_hom_snd_assoc _ _).symm)

/-- On each open the morphism is the map of that chart. -/
@[reassoc]
theorem ι_toProjectiveSpace (i : D.index) :
    (D.chart i).ι ≫ D.toProjectiveSpace = D.chartMap i :=
  D.openCover.ι_glueMorphisms _ _ i

/-- The morphism lies over the base. -/
theorem toProjectiveSpace_toBase : D.toProjectiveSpace ≫ projectiveSpaceToBase n A = s := by
  refine D.openCover.hom_ext _ _ fun (i : D.index) => ?_
  change (D.chart i).ι ≫ D.toProjectiveSpace ≫ _ = (D.chart i).ι ≫ s
  rw [← Category.assoc, D.ι_toProjectiveSpace, chartMap, projectiveSpaceToBase, Category.assoc,
    Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  have h : (CommRingCat.ofHom (algebraMap A (grading n A 0)) ≫
      CommRingCat.ofHom (fromZeroRingHom (grading n A) (.powers (X (D.pivot i))))) ≫
      CommRingCat.ofHom (D.chartHom i) = (Scheme.ΓSpecIso (.of A)).inv ≫
        s.appLE ⊤ (D.chart i) (le_top.trans_eq s.preimage_top.symm) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have h1 : fromZeroRingHom (grading n A) (Submonoid.powers (X (D.pivot i)))
        (algebraMap A (grading n A 0) a) =
        Away.mk (grading n A) (coordinate_mem n A (D.pivot i)) 0 (C a)
          (by rw [zero_smul]; exact isHomogeneous_C _ a) := by
      refine HomogeneousLocalization.val_injective _ ?_
      rw [Away.val_mk]
      rfl
    change D.chartHom i (fromZeroRingHom (grading n A) _ (algebraMap A (grading n A 0) a)) = _
    rw [h1, D.chartHom_mk, evalHom, eval₂Hom_C]
    rfl
  erw [h]
  refine ext_of_isAffine ?_
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
  rw [Scheme.ΓSpecIso_naturality_assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← cancel_mono (D.chart i).topIso.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Scheme.Opens.ι_appTop]
  simp [Scheme.Hom.appLE, Scheme.Opens.topIso_hom]
  exact congrArg (s.appTop ≫ ·) (Y.presheaf.map_comp _ _)

/-- Inside a chart the preimage of the open of a coordinate is where its ratio is invertible. -/
theorem chart_inf_preimage_basicOpen (i : D.index) (l : Fin (n + 1)) :
    D.chart i ⊓ D.toProjectiveSpace ⁻¹ᵁ Proj.basicOpen (grading n A) (X l) =
      Y.basicOpen (D.ratio i l) := by
  rw [show D.chart i ⊓ D.toProjectiveSpace ⁻¹ᵁ Proj.basicOpen (grading n A) (X l) =
      (D.chart i).ι ''ᵁ (D.chart i).ι ⁻¹ᵁ D.toProjectiveSpace ⁻¹ᵁ
        Proj.basicOpen (grading n A) (X l) by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι],
    ← Scheme.Hom.comp_preimage, D.ι_toProjectiveSpace, chartMap, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (grading n A) (coordinate_mem n A _) one_pos
      (coordinate_mem n A l) one_pos]
  have h : Spec.map (CommRingCat.ofHom (D.chartHom i)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (coordinate_mem n A (D.pivot i))
        (coordinate_mem n A l)) = PrimeSpectrum.basicOpen (D.ratio i l) :=
    (SpecMap_preimage_basicOpen _ _).trans
      (congrArg PrimeSpectrum.basicOpen (D.chartHom_coordinateFraction i l))
  refine (congrArg (fun W => (D.chart i).ι ''ᵁ (D.chart i).toSpecΓ ⁻¹ᵁ W) h).trans ?_
  rw [Scheme.Opens.toSpecΓ_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  exact inf_eq_right.2 (Y.basicOpen_le _)

/-- The preimage of the open of a pivot is its chart. -/
theorem preimage_basicOpen (i : D.index) :
    D.toProjectiveSpace ⁻¹ᵁ Proj.basicOpen (grading n A) (X (D.pivot i)) = D.chart i := by
  refine le_antisymm (fun y hy => ?_) (inf_eq_left.1 ?_)
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top y))
    have : y ∈ Y.basicOpen (D.ratio j (D.pivot i)) :=
      (D.chart_inf_preimage_basicOpen j (D.pivot i)).le ⟨hj, hy⟩
    rw [D.basicOpen_ratio] at this
    exact this.2
  · rw [D.chart_inf_preimage_basicOpen, D.basicOpen_ratio, inf_idem]

/-- A coordinate ratio pulls back to the given ratio. -/
theorem appLE_coordinateRatio (i : D.index) (l : Fin (n + 1)) :
    D.toProjectiveSpace.appLE (Proj.basicOpen (grading n A) (X (D.pivot i))) (D.chart i)
        (D.preimage_basicOpen i).ge (coordinateRatio n A (D.pivot i) l) = D.ratio i l := by
  have h := comp_appLE_eq
    (Proj.basicOpenIsoSpec (grading n A) (X (D.pivot i)) (coordinate_mem n A _) one_pos)
    (Proj.awayToSection (grading n A) (X (D.pivot i)))
    ((congrArg Scheme.Hom.appTop (Proj.basicOpenIsoSpec_hom _ _ _ _)).trans
      (Proj.basicOpenToSpec_app_top _ _)) D.toProjectiveSpace (D.preimage_basicOpen i).ge
    (CommRingCat.ofHom (D.chartHom i)) (D.ι_toProjectiveSpace i)
  exact (congrArg (fun φ => φ.hom (coordinateFraction n A (D.pivot i) l)) h).trans
    (D.chartHom_coordinateFraction i l)

end ProjectiveCoordinates

end AlgebraicGeometry
