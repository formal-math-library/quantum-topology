import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Cover.Open

/-!
# The functor of points of the Grassmannian

For a `k`-algebra `A`, the morphisms over `k` from `Spec A` to the Grassmannian of `d`-dimensional
quotients of `k^ι` correspond bijectively, and naturally in `A`, to the submodules of `A^ι` that
are locally kernels of `d × ι` matrices with an invertible maximal minor.
-/

open CategoryTheory AlgebraicGeometry HomogeneousLocalization TensorProduct

universe u

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {d : ℕ} {A : Type u} [CommRing A]
  [Algebra k A]

omit [Fintype ι] in
lemma isUnit_minor_map (B : Type u) [CommRing B] [Algebra A B] {M : Matrix (Fin d) ι A}
    {J : Fin d → ι} (h : IsUnit (M.submatrix id J).det) :
    IsUnit ((M.map (algebraMap A B)).submatrix id J).det := by
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact h.map _

omit [Fintype ι] in
/-- Restricting the point of a matrix along `A → B` gives the point of the image matrix. -/
lemma chartPoint_map (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Matrix (Fin d) ι A) (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det)
    (h' : IsUnit ((M.map (algebraMap A B)).submatrix id J).det) :
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ chartPoint (k := k) M J h =
      chartPoint (M.map (algebraMap A B)) J h' :=
  point_map (IsScalarTower.toAlgHom k A B) M _ _ _

/-- Matrices presenting the same submodule give the same point, in any charts. -/
lemma chartPoint_eq_of_presents {M M' : Matrix (Fin d) ι A} {N : Submodule A (ι → A)}
    (hM : Presents M N) (hM' : Presents M' N) {J J' : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (h' : IsUnit (M'.submatrix id J').det) :
    chartPoint (k := k) M J h = chartPoint M' J' h' := by
  obtain ⟨g, hg, rfl⟩ := hM.exists_eq_mul hM'
  have h'' : IsUnit (M.submatrix id J').det := by
    rw [Matrix.submatrix_mul _ _ id id J' Function.bijective_id, Matrix.submatrix_id_id,
      Matrix.det_mul] at h'
    exact isUnit_of_mul_isUnit_right h'
  rw [chartPoint_mul M hg J' h'' h']
  exact point_eq_point M _ _ _ _ _ _

omit [Fintype ι] in
lemma chartPoint_preimage_basicOpen (M : Matrix (Fin d) ι A) {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (J' : Fin d → ι) :
    chartPoint (k := k) M J h ⁻¹ᵁ Proj.basicOpen (grading k ι d) (coordinate J') =
      PrimeSpectrum.basicOpen (M.submatrix id J').det := by
  rw [chartPoint, point, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (grading k ι d) (coordinate_mem_grading J) one_pos
      (coordinate_mem_grading J') one_pos]
  refine TopologicalSpace.Opens.ext (Set.ext fun p ↦ ?_)
  show liftPoint M _ (Away.isLocalizationElem (coordinate_mem_grading J)
    (coordinate_mem_grading J')) ∉ PrimeSpectrum.asIdeal p ↔ _
  rw [liftPoint_mk, pow_one, pow_one, eval_coordinate]
  exact not_congr ((PrimeSpectrum.asIdeal p).mul_unit_mem_iff_mem (Units.isUnit _))

lemma isUnit_minor_of_chartPoint_eq {M M' : Matrix (Fin d) ι A} {J J' : Fin d → ι}
    {h : IsUnit (M.submatrix id J).det} {h' : IsUnit (M'.submatrix id J').det}
    (he : chartPoint (k := k) M J h = chartPoint M' J' h') :
    IsUnit (M.submatrix id J').det := by
  by_contra hu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  have hp : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈
      PrimeSpectrum.basicOpen (M'.submatrix id J').det :=
    fun hmem' ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' h')
  rw [← chartPoint_preimage_basicOpen (k := k) M' h', ← he,
    chartPoint_preimage_basicOpen] at hp
  exact hp hmem

/-- Matrices giving the same point have the same kernel. -/
lemma ker_eq_of_chartPoint_eq {M M' : Matrix (Fin d) ι A} {J J' : Fin d → ι}
    {h : IsUnit (M.submatrix id J).det} {h' : IsUnit (M'.submatrix id J').det}
    (he : chartPoint (k := k) M J h = chartPoint M' J' h') :
    LinearMap.ker M.mulVecLin = LinearMap.ker M'.mulVecLin := by
  have h'' := isUnit_minor_of_chartPoint_eq he
  have key := normalize_eq_of_chartPoint_eq (k := k)
    (M := M) (M' := M') (J := J') (h := h'') (h' := h')
    ((point_eq_point M _ _ _ _ _ _).trans he)
  have hker : ∀ (L : Matrix (Fin d) ι A), IsUnit (L.submatrix id J').det →
      LinearMap.ker ((L.submatrix id J')⁻¹ * L).mulVecLin = LinearMap.ker L.mulVecLin := by
    intro L hL
    refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have := congrArg ((L.submatrix id J').mulVec) hv
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.one_mul,
        Matrix.mulVec_zero] at this
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [← hker M h'', ← hker M' h', key]

variable (k) in
/-- `φ` classifies `N`: over every algebra on which `N` has a presentation, `φ` is its point. -/
def Classifies (φ : Spec (.of A) ⟶ scheme k ι d) (N : Submodule A (ι → A)) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Matrix (Fin d) ι B) (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det),
    Presents M (extendSubmodule B N) →
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ φ = chartPoint M J h

lemma Classifies.map {φ : Spec (.of A) ⟶ scheme k ι d} {N : Submodule A (ι → A)}
    (h : Classifies k φ N) (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra A A']
    [IsScalarTower k A A'] :
    Classifies k (Spec.map (CommRingCat.ofHom (algebraMap A A')) ≫ φ)
      (extendSubmodule A' N) := by
  intro B _ _ _ _ M J hJ hM
  let _ : Algebra A B := ((algebraMap A' B).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k A' B, IsScalarTower.algebraMap_eq k A A']; rfl
  rw [extendSubmodule_extendSubmodule] at hM
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  exact h B M J hJ hM

lemma isLocallyPresented_extendSubmodule {N : Submodule A (ι → A)} (hN : IsLocallyPresented d N)
    (A' : Type u) [CommRing A'] [Algebra A A'] :
    IsLocallyPresented d (extendSubmodule A' N) := by
  intro q
  obtain ⟨g, hg, M, hM⟩ := hN (PrimeSpectrum.comap (algebraMap A A') q)
  let g' := algebraMap A A' g
  let φ : Localization.Away g →+* Localization.Away g' :=
    IsLocalization.Away.lift g (g := (algebraMap A' (Localization.Away g')).comp (algebraMap A A'))
      (IsLocalization.Away.algebraMap_isUnit g')
  let _ : Algebra (Localization.Away g) (Localization.Away g') := φ.toAlgebra
  have : IsScalarTower A (Localization.Away g) (Localization.Away g') :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp g _).symm
  refine ⟨g', hg, M.map (algebraMap (Localization.Away g) (Localization.Away g')), ?_⟩
  have := hM.map (Localization.Away g')
  rw [extendSubmodule_extendSubmodule] at this
  rwa [extendSubmodule_extendSubmodule]

omit [Fintype ι] [Algebra k A] in
lemma span_range_eq_top_of_forall {α : Type*} {g : α → A}
    (hg : ∀ p : PrimeSpectrum A, ∃ i, g i ∉ p.asIdeal) : Ideal.span (Set.range g) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨i, hi⟩ := hg ⟨m, hm.isPrime⟩
  exact hi (hle (Ideal.subset_span ⟨i, rfl⟩))

omit [Fintype ι] [Algebra k A] in
/-- Morphisms from an affine scheme agree if they agree on a cover by basic opens. -/
lemma hom_ext_of_span_range {X : Scheme.{u}} {α : Type u} {g : α → A}
    (hg : Ideal.span (Set.range g) = ⊤) {φ ψ : Spec (.of A) ⟶ X}
    (h : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))) ≫ φ =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))) ≫ ψ) : φ = ψ :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) g hg).openCover.hom_ext _ _ h

omit [Fintype ι] [Algebra k A] in
/-- Morphisms on a cover by basic opens that agree on the overlaps are restrictions of one. -/
lemma exists_hom_of_span_range {X : Scheme.{u}} {α : Type u} {g : α → A}
    (hg : Ideal.span (Set.range g) = ⊤) (φ : ∀ i, Spec (.of (Localization.Away (g i))) ⟶ X)
    (h : ∀ i j,
      Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))))
          (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g j))))) ≫ φ i =
        Limits.pullback.snd _ _ ≫ φ j) :
    ∃ ψ : Spec (.of A) ⟶ X, ∀ i,
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))) ≫ ψ = φ i :=
  ⟨(Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) g hg).openCover.glueMorphisms φ h,
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) g hg).openCover.ι_glueMorphisms φ h⟩

/-- A classifying morphism is unique. -/
lemma Classifies.unique {φ ψ : Spec (.of A) ⟶ scheme k ι d} {N : Submodule A (ι → A)}
    (hN : IsLocallyPresented d N) (hφ : Classifies k φ N) (hψ : Classifies k ψ N) : φ = ψ := by
  choose g hg M hM using hN
  refine hom_ext_of_span_range (span_range_eq_top_of_forall fun p ↦ ⟨p, hg p⟩) fun p ↦ ?_
  obtain ⟨J, hJ⟩ := (hM p).exists_isUnit_minor
  exact (hφ _ _ J hJ (hM p)).trans (hψ _ _ J hJ (hM p)).symm

lemma Classifies.comp_toBase {φ : Spec (.of A) ⟶ scheme k ι d} {N : Submodule A (ι → A)}
    (hN : IsLocallyPresented d N) (hφ : Classifies k φ N) :
    φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  choose g hg M hM using hN
  refine hom_ext_of_span_range (span_range_eq_top_of_forall fun p ↦ ⟨p, hg p⟩) fun p ↦ ?_
  obtain ⟨J, hJ⟩ := (hM p).exists_isUnit_minor
  rw [← Category.assoc, hφ _ _ J hJ (hM p), chartPoint, point_toBase, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- Matrices over two `A`-algebras presenting the same submodule give the same point over both. -/
lemma pullback_fst_comp_chartPoint {S T : Type u} [CommRing S] [Algebra k S] [Algebra A S]
    [IsScalarTower k A S] [CommRing T] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    {N : Submodule A (ι → A)} {M : Matrix (Fin d) ι S} (hM : Presents M (extendSubmodule S N))
    {M' : Matrix (Fin d) ι T} (hM' : Presents M' (extendSubmodule T N)) {J J' : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (h' : IsUnit (M'.submatrix id J').det) :
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A S)))
        (Spec.map (CommRingCat.ofHom (algebraMap A T))) ≫ chartPoint (k := k) M J h =
      Limits.pullback.snd _ _ ≫ chartPoint M' J' h' := by
  let _ : Algebra T (S ⊗[A] T) := Algebra.TensorProduct.rightAlgebra
  rw [← cancel_epi (pullbackSpecIso A S T).inv, pullbackSpecIso_inv_fst'_assoc,
    pullbackSpecIso_inv_snd_assoc]
  have hl := hM.map (S ⊗[A] T)
  have hr := hM'.map (S ⊗[A] T)
  rw [extendSubmodule_extendSubmodule] at hl hr
  have : IsScalarTower k T (S ⊗[A] T) := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k A T, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A T (S ⊗[A] T), ← IsScalarTower.algebraMap_eq k A (S ⊗[A] T)]
  exact (chartPoint_map _ M J h (isUnit_minor_map _ h)).trans <|
    (chartPoint_eq_of_presents hl hr _ _).trans
      (chartPoint_map _ M' J' h' (isUnit_minor_map _ h')).symm

/-- Every locally presented submodule is classified by a morphism. -/
theorem exists_classifies {N : Submodule A (ι → A)} (hN : IsLocallyPresented d N) :
    ∃ φ : Spec (.of A) ⟶ scheme k ι d, Classifies k φ N := by
  classical
  choose g hg M hM using hN
  choose J hJ using fun p ↦ (hM p).exists_isUnit_minor
  have hspan : Ideal.span (Set.range g) = ⊤ := span_range_eq_top_of_forall fun p ↦ ⟨p, hg p⟩
  obtain ⟨φ, hφ⟩ := exists_hom_of_span_range hspan
    (fun p ↦ chartPoint (k := k) (M p) (J p) (hJ p))
    fun p q ↦ pullback_fst_comp_chartPoint (hM p) (hM q) (hJ p) (hJ q)
  refine ⟨φ, fun B _ _ _ _ M' J' h' hM' ↦ ?_⟩
  have hspanB : Ideal.span (Set.range fun p ↦ algebraMap A B (g p)) = ⊤ := by
    rw [Set.range_comp' (algebraMap A B) g, ← Ideal.map_span, hspan, Ideal.map_top]
  refine hom_ext_of_span_range hspanB fun p ↦ ?_
  let C := Localization.Away (algebraMap A B (g p))
  let θ : Localization.Away (g p) →+* C :=
    IsLocalization.Away.lift (g p) (g := (algebraMap B C).comp (algebraMap A B))
      (IsLocalization.Away.algebraMap_isUnit (algebraMap A B (g p)))
  let _ : Algebra (Localization.Away (g p)) C := θ.toAlgebra
  have hθ : θ.comp (algebraMap A (Localization.Away (g p))) = algebraMap A C := by
    rw [IsLocalization.Away.lift_comp, ← IsScalarTower.algebraMap_eq]
  have : IsScalarTower A (Localization.Away (g p)) C := IsScalarTower.of_algebraMap_eq' hθ.symm
  have : IsScalarTower k (Localization.Away (g p)) C := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k A (Localization.Away (g p)), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A (Localization.Away (g p)) C,
      IsScalarTower.algebraMap_eq A B C, IsScalarTower.algebraMap_eq k B C,
      IsScalarTower.algebraMap_eq k A B, RingHom.comp_assoc]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq, ← hθ,
    CommRingCat.ofHom_comp, Spec.map_comp_assoc, hφ p]
  have hl := (hM p).map C
  have hr := hM'.map C
  rw [extendSubmodule_extendSubmodule] at hl hr
  exact (chartPoint_map C (M p) (J p) (hJ p) (isUnit_minor_map C (hJ p))).trans <|
    (chartPoint_eq_of_presents hl hr _ _).trans
      (chartPoint_map C M' J' h' (isUnit_minor_map C h')).symm

/-- A morphism classifies at most one locally presented submodule. -/
lemma Classifies.submodule_unique {φ : Spec (.of A) ⟶ scheme k ι d} {N N' : Submodule A (ι → A)}
    (hN : IsLocallyPresented d N) (hN' : IsLocallyPresented d N') (h : Classifies k φ N)
    (h' : Classifies k φ N') : N = N' := by
  refine eq_of_forall_exists fun p ↦ ?_
  obtain ⟨g, hg, M, hM⟩ := hN p
  obtain ⟨g', hg', M', hM'⟩ := hN' p
  have hgg : g * g' ∉ p.asIdeal := fun hmem ↦ (p.2.mem_or_mem hmem).elim hg hg'
  refine ⟨g * g', hgg, ?_⟩
  let _ : Algebra (Localization.Away g) (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away g) g g').toAlgebra
  let _ : Algebra (Localization.Away g') (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayLeft (S := Localization.Away g') g' g).toAlgebra
  have : IsScalarTower A (Localization.Away g) (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.Away.awayToAwayRight_eq g g' a).symm
  have : IsScalarTower A (Localization.Away g') (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsLocalization.Away.awayToAwayLeft_eq g' g a).symm
  have e1 := hM.map (Localization.Away (g * g'))
  have e2 := hM'.map (Localization.Away (g * g'))
  rw [extendSubmodule_extendSubmodule] at e1 e2
  obtain ⟨J, hJ⟩ := e1.exists_isUnit_minor
  obtain ⟨J', hJ'⟩ := e2.exists_isUnit_minor
  rw [e1.eq_ker, e2.eq_ker]
  exact ker_eq_of_chartPoint_eq ((h _ _ J hJ e1).symm.trans (h' _ _ J' hJ' e2))

omit [Fintype ι] in
/-- Near each point of `Spec A`, a morphism over `k` to the Grassmannian is the point of a
matrix. -/
lemma exists_comp_eq_chartPoint (φ : Spec (.of A) ⟶ scheme k ι d)
    (hφ : φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (p : PrimeSpectrum A) : ∃ g ∉ p.asIdeal,
      ∃ (M : Matrix (Fin d) ι (Localization.Away g)) (J : Fin d → ι)
        (h : IsUnit (M.submatrix id J).det),
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ φ =
          chartPoint M J h := by
  obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_basicOpen_coordinate k ι d).ge (Set.mem_univ (φ p)))
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open (a := p)
      (ou := (φ ⁻¹ᵁ Proj.basicOpen (grading k ι d) (coordinate J)).isOpen) hJ
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))) ≫ φ)
      ⊆ Set.range (Proj.awayι (grading k ι d) _ (coordinate_mem_grading J) one_pos) := by
    rintro _ ⟨x, rfl⟩
    show φ _ ∈ (Proj.awayι (grading k ι d) _ (coordinate_mem_grading J) one_pos).opensRange
    rw [Proj.opensRange_awayι]
    refine hsub ?_
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away g) g).le ⟨x, rfl⟩
  have hfac := IsOpenImmersion.lift_fac _ _ hrange
  obtain ⟨M, h, hM⟩ := exists_chartPoint_eq J (IsOpenImmersion.lift _ _ hrange) (by
    rw [reassoc_of% hfac, hφ, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])
  exact ⟨g, hpg, M, J, h, by rw [← hM, hfac]⟩

/-- If two matrices over localizations of `A` are restrictions of one morphism, a vector killed by
the first is killed by the second after multiplication by a power. -/
lemma exists_pow_smul_mulVec_eq_zero {φ : Spec (.of A) ⟶ scheme k ι d} (g : A) {S T : Type u}
    [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S] [IsLocalization.Away g S]
    [CommRing T] [Algebra k T] [Algebra A T] [IsScalarTower k A T]
    {M : Matrix (Fin d) ι S} {J : Fin d → ι} {h : IsUnit (M.submatrix id J).det}
    (hM : Spec.map (CommRingCat.ofHom (algebraMap A S)) ≫ φ = chartPoint M J h)
    {M' : Matrix (Fin d) ι T} {J' : Fin d → ι} {h' : IsUnit (M'.submatrix id J').det}
    (hM' : Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ φ = chartPoint M' J' h')
    {y : ι → A} (hy : M.mulVec (vectorMap S y) = 0) :
    ∃ r : ℕ, algebraMap A T (g ^ r) • M'.mulVec (vectorMap T y) = 0 := by
  let B := Localization.Away (algebraMap A T g)
  let θ : S →+* B := IsLocalization.Away.lift g (g := algebraMap A B) (by
    rw [IsScalarTower.algebraMap_apply A T B]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap A T g))
  let _ : Algebra S B := θ.toAlgebra
  have hθ : IsScalarTower A S B := .of_algebraMap_eq' (IsLocalization.Away.lift_comp g _).symm
  have : IsScalarTower k S B := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq k A S, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A S B, IsScalarTower.algebraMap_eq A T B,
      IsScalarTower.algebraMap_eq k T B, IsScalarTower.algebraMap_eq k A T, RingHom.comp_assoc]
  have hMM' : chartPoint (k := k) (M.map (algebraMap S B)) J (isUnit_minor_map B h) =
      chartPoint (M'.map (algebraMap T B)) J' (isUnit_minor_map B h') := by
    rw [← chartPoint_map B M J h, ← chartPoint_map B M' J' h', ← hM, ← hM',
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have hv : ∀ (R : Type u) [CommRing R] [Algebra A R] [Algebra R B] [IsScalarTower A R B]
      (L : Matrix (Fin d) ι R), (L.map (algebraMap R B)).mulVec (vectorMap B y) =
        algebraMap R B ∘ L.mulVec (vectorMap R y) := fun R _ _ _ _ L ↦ funext fun a ↦ by
    rw [Function.comp_apply, RingHom.map_mulVec]
    exact congrFun (congrArg _ (funext fun i ↦ IsScalarTower.algebraMap_apply A R B (y i))) a
  have hmem : vectorMap B y ∈ LinearMap.ker (M'.map (algebraMap T B)).mulVecLin := by
    rw [← ker_eq_of_chartPoint_eq hMM', LinearMap.mem_ker, Matrix.mulVecLin_apply, hv S M, hy]
    exact funext fun _ ↦ map_zero _
  have hzero : ∀ a, ∃ r : ℕ, algebraMap A T (g ^ r) * M'.mulVec (vectorMap T y) a = 0 := fun a ↦ by
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (algebraMap A T g)) B _).1
      ((congrFun (hv T M') a).symm.trans (congrFun (LinearMap.mem_ker.1 hmem) a))
    exact ⟨r, by rw [map_pow]; exact hr⟩
  choose r hr using hzero
  refine ⟨Finset.univ.sup r, funext fun a ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul,
    ← Nat.sub_add_cancel (Finset.le_sup (f := r) (Finset.mem_univ a)), pow_add, map_mul,
    mul_assoc, hr a, mul_zero, Pi.zero_apply]

/-- If a morphism is given by a matrix on each of finitely many basic opens, these matrices
present one submodule. -/
lemma exists_forall_presents {φ : Spec (.of A) ⟶ scheme k ι d} {α : Type*} [Finite α]
    {g : α → A} {M : ∀ i, Matrix (Fin d) ι (Localization.Away (g i))} {J : α → Fin d → ι}
    {hJ : ∀ i, IsUnit ((M i).submatrix id (J i)).det}
    (hM : ∀ i, Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g i)))) ≫ φ =
      chartPoint (M i) (J i) (hJ i)) :
    ∃ N : Submodule A (ι → A), ∀ i,
      Presents (M i) (extendSubmodule (Localization.Away (g i)) N) := by
  cases nonempty_fintype α
  refine ⟨⨅ i, ((LinearMap.ker (M i).mulVecLin).restrictScalars A).comap (vectorMap _),
    fun i ↦ ⟨⟨J i, hJ i⟩, le_antisymm ?_ fun x hx ↦ ?_⟩⟩
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.mem_iInf _).1 hv i
  obtain ⟨m, y, hy⟩ := exists_vectorMap_eq (g i) x
  have hy0 : (M i).mulVec (vectorMap _ y) = 0 := by
    rw [← hy, Matrix.mulVec_smul, ← Matrix.mulVecLin_apply, LinearMap.mem_ker.1 hx, smul_zero]
  choose r hr using fun j ↦ exists_pow_smul_mulVec_eq_zero (g i) (hM i) (hM j) hy0
  have hmem : g i ^ Finset.univ.sup r • y ∈
      ⨅ i, ((LinearMap.ker (M i).mulVecLin).restrictScalars A).comap (vectorMap _) := by
    refine (Submodule.mem_iInf _).2 fun j ↦ ?_
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, map_smul, ← algebraMap_smul (Localization.Away (g j)),
      Matrix.mulVec_smul, ← Nat.sub_add_cancel (Finset.le_sup (f := r) (Finset.mem_univ j)),
      pow_add, map_mul, mul_smul, hr j, smul_zero]
  have hu : IsUnit (algebraMap A (Localization.Away (g i)) (g i ^ (Finset.univ.sup r + m))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit _).pow _
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 ?_
  rw [pow_add, map_mul, mul_smul, hy, algebraMap_smul, ← map_smul]
  exact vectorMap_mem_extendSubmodule hmem

/-- Every morphism over `k` classifies a locally presented submodule. -/
theorem exists_isLocallyPresented_classifies (φ : Spec (.of A) ⟶ scheme k ι d)
    (hφ : φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ N, IsLocallyPresented d N ∧ Classifies k φ N := by
  classical
  choose g hg h using exists_comp_eq_chartPoint φ hφ
  obtain ⟨t, ht, htop⟩ := (Ideal.span_eq_top_iff_finite _).1
    (span_range_eq_top_of_forall fun p ↦ ⟨p, hg p⟩)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ.symm ▸ ht)
  have hspan : Ideal.span (Set.range fun q : s ↦ g q) = ⊤ := by
    rwa [Finset.coe_image, Set.image_eq_range] at htop
  choose M J hJ hM using fun q : s ↦ h q
  obtain ⟨N, hN⟩ := exists_forall_presents hM
  have hN' : IsLocallyPresented d N := fun p ↦ by
    by_contra! hall
    refine p.2.ne_top (top_le_iff.1 (hspan.ge.trans (Ideal.span_le.2 ?_)))
    rintro _ ⟨q, rfl⟩
    exact not_not.1 fun hq ↦ hall _ hq _ (hN q)
  obtain ⟨ψ, hψ⟩ := exists_classifies (k := k) hN'
  refine ⟨N, hN', ?_⟩
  rwa [hom_ext_of_span_range hspan fun q ↦ (hM q).trans (hψ _ _ (J q) (hJ q) (hN q)).symm]

variable (k ι d A) in
/-- The functor of points of the Grassmannian: morphisms over `k` from `Spec A` are the submodules
of `A^ι` locally presented by `d × ι` matrices. -/
noncomputable def pointsEquiv :
    {φ : Spec (.of A) ⟶ scheme k ι d //
        φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))} ≃
      {N : Submodule A (ι → A) // IsLocallyPresented d N} where
  toFun φ := ⟨(exists_isLocallyPresented_classifies φ.1 φ.2).choose,
    (exists_isLocallyPresented_classifies φ.1 φ.2).choose_spec.1⟩
  invFun N := ⟨(exists_classifies N.2).choose,
    (exists_classifies N.2).choose_spec.comp_toBase N.2⟩
  left_inv φ := Subtype.ext <| Classifies.unique
    (exists_isLocallyPresented_classifies φ.1 φ.2).choose_spec.1
    (exists_classifies (exists_isLocallyPresented_classifies φ.1 φ.2).choose_spec.1).choose_spec
    (exists_isLocallyPresented_classifies φ.1 φ.2).choose_spec.2
  right_inv N := Subtype.ext <|
    have h := (exists_classifies (k := k) N.2).choose_spec
    Classifies.submodule_unique
      (exists_isLocallyPresented_classifies _ (h.comp_toBase N.2)).choose_spec.1 N.2
      (exists_isLocallyPresented_classifies _ (h.comp_toBase N.2)).choose_spec.2 h

lemma classifies_pointsEquiv (φ) : Classifies k φ.1 (pointsEquiv k ι d A φ).1 :=
  (exists_isLocallyPresented_classifies φ.1 φ.2).choose_spec.2

/-- Pulling a point back along `A → A'` extends its submodule. -/
theorem pointsEquiv_map {A' : Type u} [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A')
    (φ : {φ : Spec (.of A) ⟶ scheme k ι d //
        φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))})
    (hφ : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ φ.1) ≫ toBase k ι d =
      Spec.map (CommRingCat.ofHom (algebraMap k A'))) :
    (pointsEquiv k ι d A' ⟨_, hφ⟩).1 =
      @extendSubmodule A _ ι A' _ f.toRingHom.toAlgebra (pointsEquiv k ι d A φ).1 := by
  let _ : Algebra A A' := f.toRingHom.toAlgebra
  have : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  exact Classifies.submodule_unique (k := k) (pointsEquiv k ι d A' ⟨_, hφ⟩).2
    (isLocallyPresented_extendSubmodule (pointsEquiv k ι d A φ).2 A')
    (classifies_pointsEquiv _) ((classifies_pointsEquiv φ).map A')

end Grassmannian
