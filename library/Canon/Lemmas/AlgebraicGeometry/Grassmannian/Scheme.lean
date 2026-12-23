import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Chart
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.ProjectiveSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# The Grassmannian as a projective scheme

`Grassmannian.scheme k ι d` is the projective spectrum of the Plücker coordinate ring.  For finite
`ι` it is a closed subscheme of a projective space over `k` (Plücker embedding), and it is covered
by the charts of the Plücker coordinates.
-/

open CategoryTheory HomogeneousLocalization HomogeneousIdeal

universe u

namespace AlgebraicGeometry.Proj

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

lemma irrelevant_le_map_of_surjective (f : GradedRingHom 𝒜 ℬ) (hf : Function.Surjective f) :
    ℬ₊ ≤ (𝒜₊).map f := by
  classical
  rw [← toIdeal_le_toIdeal_iff, toIdeal_irrelevant_le]
  intro i hi x hx
  obtain ⟨y, rfl⟩ := hf x
  have : (DirectSum.decompose 𝒜 y i : A) ∈ 𝒜₊ := mem_irrelevant_of_mem _ hi (SetLike.coe_mem _)
  have h := Ideal.mem_map_of_mem f this
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same ℬ hx] at h
  exact h

lemma away_map_surjective (f : GradedRingHom 𝒜 ℬ) (hf : Function.Surjective f) {m : ℕ} {s : A}
    (hs : s ∈ 𝒜 m) : Function.Surjective (Away.map f s) := by
  classical
  intro z
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective ℬ (GradedFunLike.map_mem f hs) z
  obtain ⟨y, hy⟩ := hf x
  refine ⟨Away.mk 𝒜 hs n (DirectSum.decompose 𝒜 y (n • m)) (SetLike.coe_mem _), ?_⟩
  rw [Away.map_mk]
  congr 1
  rw [GradedRingHom.map_directSumDecompose, hy, DirectSum.decompose_of_mem_same ℬ hx]

lemma isClosedImmersion_pullback_awayι (f : GradedRingHom 𝒜 ℬ) (hf : Function.Surjective f)
    {m : ℕ} (hm : 0 < m) {s : A} (hs : s ∈ 𝒜 m) :
    IsClosedImmersion (Limits.pullback.snd (Proj.map f (irrelevant_le_map_of_surjective f hf))
      (Proj.awayι 𝒜 s hs hm)) := by
  have hpb := IsOpenImmersion.isPullback
    (Spec.map (CommRingCat.ofHom (Away.map f s)))
    (Proj.awayι ℬ (f s) (GradedFunLike.map_mem f hs) hm) (Proj.awayι 𝒜 s hs hm)
    (Proj.map f (irrelevant_le_map_of_surjective f hf)) (Proj.awayι_comp_map f _ hm _ hs)
    (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])
  rw [← hpb.flip.isoPullback_inv_snd]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map f s))) :=
    IsClosedImmersion.spec_of_surjective _ (away_map_surjective f hf hs)
  infer_instance

/-- A surjective map of graded rings gives a closed immersion of projective spectra. -/
lemma isClosedImmersion_map_of_surjective (f : GradedRingHom 𝒜 ℬ) (hf : Function.Surjective f) :
    IsClosedImmersion (Proj.map f (irrelevant_le_map_of_surjective f hf)) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (𝒰 := (Proj.affineOpenCover 𝒜).openCover) fun s ↦ ?_
  exact isClosedImmersion_pullback_awayι f hf s.1.2 s.2.2

/-- `Proj.map` commutes with the structure maps to the spectra of the degree-zero parts. -/
lemma map_toSpecZero (f : GradedRingHom 𝒜 ℬ) (hf : ℬ₊ ≤ (𝒜₊).map f) :
    Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s ↦ ?_
  have key : ∀ (m : ℕ) (hm : 0 < m) (a : A) (ha : a ∈ 𝒜 m),
      Proj.awayι ℬ (f a) (GradedFunLike.map_mem f ha) hm ≫ Proj.map f hf ≫ Proj.toSpecZero 𝒜 =
        Proj.awayι ℬ (f a) (GradedFunLike.map_mem f ha) hm ≫ Proj.toSpecZero ℬ ≫
          Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := fun m hm a ha ↦ by
    rw [Proj.awayι_comp_map_assoc _ _ hm _ ha, Proj.awayι_toSpecZero,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z
    show (HomogeneousLocalization.map f (Q := Submonoid.powers (f a))
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩) (HomogeneousLocalization.mk _)).val =
      (HomogeneousLocalization.mk _).val
    rw [HomogeneousLocalization.map_mk, val_mk, val_mk]
    simp
    rfl
  exact key _ s.1.2 _ s.2.2

end AlgebraicGeometry.Proj

namespace Grassmannian

open AlgebraicGeometry

variable (k : Type u) [CommRing k] (ι : Type u) (d : ℕ)

/-- The Grassmannian of `d`-dimensional quotients of `k^ι`. -/
noncomputable abbrev scheme : Scheme.{u} :=
  Proj (grading k ι d)

/-- The structure map of the Grassmannian. -/
noncomputable def toBase : scheme k ι d ⟶ Spec (.of k) :=
  Proj.toSpecZero (grading k ι d) ≫ Spec.map (CommRingCat.ofHom scalarHom)

variable {k ι d}

/-- The morphism to the Grassmannian given by a matrix at which a homogeneous element of positive
degree is invertible. -/
noncomputable def point {A : Type u} [CommRing A] [Algebra k A] (M : Matrix (Fin d) ι A)
    {f : CoordinateRing k ι d} {m : ℕ} (hf : f ∈ grading k ι d m) (hm : 0 < m)
    (h : IsUnit (eval M f)) : Spec (.of A) ⟶ scheme k ι d :=
  Spec.map (CommRingCat.ofHom (liftPoint M h).toRingHom) ≫ Proj.awayι _ f hf hm

variable {A : Type u} [CommRing A] [Algebra k A]

lemma point_toBase (M : Matrix (Fin d) ι A) {f : CoordinateRing k ι d} {m : ℕ}
    (hf : f ∈ grading k ι d m) (hm : 0 < m) (h : IsUnit (eval M f)) :
    point M hf hm h ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [point, toBase, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact (liftPoint M h).commutes c

/-- The point of a matrix does not depend on the chart used. -/
lemma point_eq_point (M : Matrix (Fin d) ι A) {f g : CoordinateRing k ι d} {m e : ℕ}
    (hf : f ∈ grading k ι d m) (hm : 0 < m) (h : IsUnit (eval M f))
    (hg : g ∈ grading k ι d e) (he : 0 < e) (h' : IsUnit (eval M g)) :
    point M hf hm h = point M hg he h' := by
  have hfg : IsUnit (eval M (f * g)) := by rw [map_mul]; exact h.mul h'
  calc point M hf hm h = point M (SetLike.mul_mem_graded hf hg) (by omega) hfg := by
        rw [point, point, ← Proj.SpecMap_awayMap_awayι (grading k ι d) hf hm hg rfl,
          ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, liftPoint_awayMap M hf hg rfl h hfg]
    _ = point M hg he h' := by
        rw [point, point, ← liftPoint_awayMap M hg hf (mul_comm f g) h' hfg,
          CommRingCat.ofHom_comp, Spec.map_comp_assoc,
          Proj.SpecMap_awayMap_awayι (grading k ι d) hg he hf (mul_comm f g)]
        rfl

lemma point_map {B : Type u} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (M : Matrix (Fin d) ι A)
    {f : CoordinateRing k ι d} {m : ℕ} (hf : f ∈ grading k ι d m) (hm : 0 < m)
    (h : IsUnit (eval M f)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ point M hf hm h =
      point (M.map φ) hf hm (by rw [eval_map]; exact h.map φ) := by
  rw [point, point, ← Spec.map_comp_assoc]
  congr 2
  ext z
  obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective _ hf z
  show φ (liftPoint M h (Away.mk _ hf n s hs)) = liftPoint (M.map φ) _ (Away.mk _ hf n s hs)
  rw [liftPoint_mk, liftPoint_mk, map_mul, map_pow]
  simp only [eval_map, AlgHom.comp_apply]
  congr 2
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  rw [IsUnit.unit_spec, ← map_mul, IsUnit.mul_val_inv, map_one]

/-- The point given by a matrix with invertible minor on the columns `J`. -/
noncomputable def chartPoint (M : Matrix (Fin d) ι A) (J : Fin d → ι)
    (h : IsUnit (M.submatrix id J).det) : Spec (.of A) ⟶ scheme k ι d :=
  point M (coordinate_mem_grading J) one_pos (isUnit_eval_coordinate h)

lemma chartPoint_mul (M : Matrix (Fin d) ι A) {g : Matrix (Fin d) (Fin d) A} (hg : IsUnit g.det)
    (J : Fin d → ι) (h : IsUnit (M.submatrix id J).det)
    (h' : IsUnit ((g * M).submatrix id J).det) :
    chartPoint (k := k) (g * M) J h' = chartPoint M J h := by
  rw [chartPoint, chartPoint, point, point,
    ← liftPoint_mul hg (coordinate_mem_grading J) (isUnit_eval_coordinate (k := k) h)]

/-- Two matrices give the same point in one chart only if they differ by the change of basis
normalising that chart. -/
lemma normalize_eq_of_chartPoint_eq {M M' : Matrix (Fin d) ι A} {J : Fin d → ι}
    {h : IsUnit (M.submatrix id J).det} {h' : IsUnit (M'.submatrix id J).det}
    (he : chartPoint (k := k) M J h = chartPoint M' J h') :
    (M.submatrix id J)⁻¹ * M = (M'.submatrix id J)⁻¹ * M' := by
  simp only [chartPoint, point, cancel_mono] at he
  have he' := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  simp only [CommRingCat.hom_ofHom] at he'
  rw [← map_liftPoint_chartMatrix (k := k) M h, ← map_liftPoint_chartMatrix (k := k) M' h']
  ext a i
  exact RingHom.congr_fun he' _

/-- Every point in a chart is given by a matrix normalised in that chart. -/
lemma exists_chartPoint_eq (J : Fin d → ι)
    (φ : Spec (.of A) ⟶ Spec (.of (Away (grading k ι d) (coordinate (k := k) J))))
    (hφ : φ ≫ Proj.awayι _ _ (coordinate_mem_grading J) one_pos ≫ toBase k ι d =
      Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (M : Matrix (Fin d) ι A) (h : IsUnit (M.submatrix id J).det),
      φ ≫ Proj.awayι _ _ (coordinate_mem_grading J) one_pos = chartPoint M J h := by
  obtain ⟨θ, rfl⟩ := Spec.map_surjective φ
  rw [toBase, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp] at hφ
  have hc := Spec.map_injective hφ
  let θ' : Away (grading k ι d) (coordinate (k := k) J) →ₐ[k] A :=
    { θ.hom with commutes' := fun c ↦ RingHom.congr_fun (congrArg CommRingCat.Hom.hom hc) c }
  refine ⟨(chartMatrix J).map θ', isUnit_minor_map_chartMatrix θ', ?_⟩
  rw [chartPoint, point, liftPoint_map_chartMatrix θ']
  rfl

variable (k ι d)

/-- The charts of the Plücker coordinates cover the Grassmannian. -/
lemma iSup_basicOpen_coordinate :
    ⨆ J : Fin d → ι, Proj.basicOpen (grading k ι d) (coordinate J) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun J ↦ ⟨1, coordinate_mem_grading J⟩) ?_
  rw [_root_.eq_top_iff]
  rintro s -
  obtain ⟨p, rfl⟩ := (pluckerMap k ι d).rangeRestrict_surjective s
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.adjoin _ _).algebraMap_mem (scalarHom c)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p J hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨J, rfl⟩)

section Projective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Plücker embedding: the Grassmannian is a closed subscheme of a projective space. -/
theorem exists_isClosedImmersion_projectiveSpace [Finite ι] :
    ∃ (n : ℕ) (g : scheme k ι d ⟶ projectiveSpaceRing n k),
      IsClosedImmersion g ∧ g ≫ projectiveSpaceToBase n k = toBase k ι d := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin d → ι)
  let g : Fin (n + 1) → CoordinateRing k ι d := Fin.cons 0 fun i ↦ coordinate (e.symm i)
  have hg : ∀ i, g i ∈ grading k ι d 1 :=
    Fin.cases (zero_mem _) fun i ↦ coordinate_mem_grading _
  let ψ : GradedRingHom (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (grading k ι d) :=
    { (MvPolynomial.aeval g).toRingHom with
      map_mem := fun {i p} hp ↦ by
        have hp' : p.IsHomogeneous i := hp
        show MvPolynomial.aeval g p ∈ grading k ι d i
        rw [p.as_sum, map_sum]
        refine Submodule.sum_mem _ fun c hc ↦ ?_
        rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ ?_
        have hci : c.degree = i := by
          by_contra hne
          exact MvPolynomial.mem_support_iff.1 hc (hp'.coeff_eq_zero hne)
        have := SetLike.prod_pow_mem_graded (grading k ι d) (fun _ ↦ 1) g
          (F := c.support) (fun j ↦ c j) fun j _ ↦ hg j
        simpa [Finsupp.prod, ← hci, Finsupp.degree_apply] using this }
  have hψ : Function.Surjective ψ := by
    intro s
    have hrange : ∀ p, (pluckerMap k ι d).rangeRestrict p =
        MvPolynomial.aeval g (MvPolynomial.rename (fun J ↦ (e J).succ) p) := fun p ↦ by
      refine AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (pluckerMap k ι d).rangeRestrict)
        (g := (MvPolynomial.aeval g).comp (MvPolynomial.rename fun J ↦ (e J).succ)) fun J ↦ ?_) p
      simp [g, coordinate]
    obtain ⟨p, rfl⟩ := (pluckerMap k ι d).rangeRestrict_surjective s
    exact ⟨_, (hrange p).symm⟩
  refine ⟨n, Proj.map ψ (Proj.irrelevant_le_map_of_surjective ψ hψ),
    Proj.isClosedImmersion_map_of_surjective ψ hψ, ?_⟩
  rw [projectiveSpaceToBase, toBase, ← Category.assoc,
    Proj.map_toSpecZero ψ (Proj.irrelevant_le_map_of_surjective ψ hψ), Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext c : 1
  exact Subtype.ext ((MvPolynomial.aeval g).commutes c)

end Projective

end Grassmannian
