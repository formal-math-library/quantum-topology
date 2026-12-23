import Canon.ClassicalLanglands.DiscAroundTuple.BaseChange
import Canon.ClassicalLanglands.DiscAroundTuple.Sanity

/-!
# Tests of the punctured disc around a tuple

The punctured disc is what the inclusion of the disc maps off the graphs. Around the tautological
point of the base it is empty, around the origin of the line it is not. Around a point that does not
move on a smooth projective curve its functions are the Laurent series. Change of test scheme is
functorial, and it is the only map of the discs over that of `X ×_B S`; around a point that does not
move it acts on the coefficients of the power series.
-/

namespace ClassicalLanglands.DiscAroundTupleSanity

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]

/-- The image of an element of the kernel lies in every ideal. -/
theorem image_mem_of_mem_ker {R R' : CommRingCat.{u}} (φ : R ⟶ R') {a : R}
    (ha : a ∈ RingHom.ker φ.hom) (P : Ideal R') : φ.hom a ∈ P := by
  rw [RingHom.mem_ker.mp ha]
  exact P.zero_mem

/-- The graphs themselves avoid the punctured disc. -/
theorem puncturedDisc_avoids (x : ι → (S ⟶ X)) (t : (graphsNeighbourhood x).obj 0) :
    neighbourhoodToDisc x 0 t ∉ puncturedDisc x := by
  intro h
  refine h fun a ha ↦ ?_
  change (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)).hom a ∈
    (((graphsNeighbourhood x).obj 0).toSpecΓ t).asIdeal
  exact image_mem_of_mem_ker _ ha _

/-- The inclusion of the disc maps the punctured disc, and no other point, off the graphs. -/
theorem puncturedDisc_eq_preimage [IsProper X.hom] [IsAffine S.left] {x : ι → (S ⟶ X)}
    {i : Spec (discRing x) ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i) :
    puncturedDisc x = i ⁻¹ᵁ (graphsIdeal x).support.compl :=
  hi.preimage_compl_support.symm

/-- The punctured disc around the tautological point of the base is empty. -/
theorem puncturedDisc_point_of_base (S : Over B) [Nonempty S.left] :
    puncturedDisc (fun _ : Unit ↦ (Over.homMk S.hom : S ⟶ Over.mk (𝟙 B))) = ⊥ := by
  let x : Unit → (S ⟶ Over.mk (𝟙 B)) := fun _ ↦ Over.homMk S.hom
  obtain ⟨-, hiso, -⟩ := point_of_base S
  have hinj : Function.Injective (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op 0)).hom := by
    intro a b hab
    refine Concrete.limit_ext _ a b fun n ↦ ?_
    have := hiso 0 n.unop (homOfLE (Nat.zero_le _))
    have hi : IsIso (((graphsNeighbourhood x).op ⋙ Scheme.Γ).map
        (homOfLE (Nat.zero_le n.unop)).op) := by
      change IsIso (Scheme.Γ.map ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n.unop))).op)
      infer_instance
    refine ((ConcreteCategory.isIso_iff_bijective _).mp hi).1 ?_
    simp only [← ConcreteCategory.comp_apply, limit.w]
    exact hab
  refine eq_bot_iff.mpr fun p hp ↦ (hp fun a ha ↦ ?_).elim
  rw [hinj (ha.trans (map_zero _).symm)]
  exact Ideal.zero_mem _

/-- Around the origin of the line the punctured disc has a point. -/
theorem puncturedDisc_line_ne_bot : puncturedDisc lineOrigin ≠ ⊥ := by
  obtain ⟨r, hr, hnil⟩ := exists_function_line
  intro hbot
  refine hnil (nilpotent_iff_mem_prime.2 fun J hJ ↦ ?_)
  by_contra haJ
  have hmem : (⟨J, hJ⟩ : PrimeSpectrum (discRing lineOrigin)) ∈ puncturedDisc lineOrigin :=
    fun h ↦ haJ (pow_one r ▸ h (hr 0))
  rw [hbot] at hmem
  exact hmem

section BaseChange

variable {S' S'' : Over B}

/-- Change of test scheme commutes with the inclusions of the neighbourhoods of the graphs, and
these with the change of test scheme on `X ×_B S`. -/
theorem affineDiscMap_neighbourhood (a : S' ⟶ S) [IsAffineHom a.left] (x : ι → (S ⟶ X)) (n : ℕ) :
    neighbourhoodToDisc (fun i ↦ a ≫ x i) n ≫ affineDiscMap a x =
        (graphsNeighbourhoodMap a x).app n ≫ neighbourhoodToDisc x n ∧
      (graphsNeighbourhoodMap a x).app n ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
        (graphsIdeal (fun i ↦ a ≫ x i) ^ (n + 1)).subschemeι ≫ testMap a :=
  ⟨neighbourhoodToDisc_affineDiscMap a x n, Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _
    (graphsIdeal_pow_le_map a x (n + 1))⟩

/-- A map of rings is determined by the map to the spectrum. -/
theorem toSpecΓ_injective {Z : Scheme.{u}} {R : CommRingCat.{u}} {p q : R ⟶ Γ(Z, ⊤)}
    (h : Z.toSpecΓ ≫ Spec.map p = Z.toSpecΓ ≫ Spec.map q) : p = q :=
  Quiver.Hom.op_inj ((ΓSpec.adjunction.homEquiv Z (op R)).injective
    ((ΓSpec.adjunction.homEquiv_unit ..).trans (h.trans (ΓSpec.adjunction.homEquiv_unit ..).symm)))

/-- No other map of the discs does so. -/
theorem affineDiscMap_unique (a : S' ⟶ S) [IsAffineHom a.left] (x : ι → (S ⟶ X))
    {f : affineDisc (fun i ↦ a ≫ x i) ⟶ affineDisc x}
    (h : ∀ n, ∃ m, neighbourhoodToDisc (fun i ↦ a ≫ x i) n ≫ f = m ≫ neighbourhoodToDisc x n ∧
      m ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
        (graphsIdeal (fun i ↦ a ≫ x i) ^ (n + 1)).subschemeι ≫ testMap a) :
    f = affineDiscMap a x := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  refine congrArg Spec.map (limit.hom_ext fun n ↦
    toSpecΓ_injective (Z := (graphsNeighbourhood fun i ↦ a ≫ x i).obj n.unop) ?_)
  obtain ⟨m, hm, hι⟩ := h n.unop
  obtain ⟨h1, h2⟩ := affineDiscMap_neighbourhood a x n.unop
  have e := hm.trans ((congrArg (· ≫ neighbourhoodToDisc x n.unop)
    ((cancel_mono (graphsIdeal x ^ (n.unop + 1)).subschemeι).1 (hι.trans h2.symm))).trans h1.symm)
  exact ((congrArg (_ ≫ ·) (Spec.map_comp _ _)).trans (Category.assoc _ _ _).symm).trans
    (e.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Spec.map_comp _ _).symm)))

instance : IsAffineHom (𝟙 S : S ⟶ S).left :=
  inferInstanceAs (IsAffineHom (𝟙 S.left))

instance (b : S'' ⟶ S') (a : S' ⟶ S) [IsAffineHom b.left] [IsAffineHom a.left] :
    IsAffineHom (b ≫ a).left :=
  inferInstanceAs (IsAffineHom (b.left ≫ a.left))

/-- Equal tuples have the same neighbourhoods and the same disc. -/
theorem eqToHom_neighbourhood {x y : ι → (S ⟶ X)} (h : y = x) (n : ℕ) :
    neighbourhoodToDisc y n ≫ eqToHom (congrArg affineDisc h) =
        eqToHom (by rw [h]) ≫ neighbourhoodToDisc x n ∧
      eqToHom (by rw [h]) ≫ (graphsIdeal x ^ (n + 1)).subschemeι =
        (graphsIdeal y ^ (n + 1)).subschemeι := by
  subst h
  simp

/-- The change to the same test scheme is the identity. -/
theorem affineDiscMap_id (x : ι → (S ⟶ X)) :
    affineDiscMap (𝟙 S) x =
      eqToHom (congrArg affineDisc (funext fun i ↦ Category.id_comp (x i))) := by
  refine (affineDiscMap_unique (𝟙 S) x fun n ↦ ?_).symm
  obtain ⟨h1, h2⟩ := eqToHom_neighbourhood (funext fun i ↦ Category.id_comp (x i)) n
  refine ⟨_, h1, h2.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))⟩
  apply pullback.hom_ext <;> simp [testMap]

/-- Changes of test scheme compose. -/
theorem affineDiscMap_comp (b : S'' ⟶ S') (a : S' ⟶ S) [IsAffineHom b.left] [IsAffineHom a.left]
    (x : ι → (S ⟶ X)) :
    affineDiscMap (b ≫ a) x =
      eqToHom (congrArg affineDisc (funext fun i ↦ Category.assoc b a (x i))) ≫
        affineDiscMap b (fun i ↦ a ≫ x i) ≫ affineDiscMap a x := by
  refine (affineDiscMap_unique (b ≫ a) x fun n ↦ ?_).symm
  obtain ⟨h1, h2⟩ := eqToHom_neighbourhood (funext fun i ↦ Category.assoc b a (x i)) n
  obtain ⟨hb, hb'⟩ := affineDiscMap_neighbourhood b (fun i ↦ a ≫ x i) n
  obtain ⟨ha, ha'⟩ := affineDiscMap_neighbourhood a x n
  refine ⟨eqToHom (by simp) ≫ (graphsNeighbourhoodMap b fun i ↦ a ≫ x i).app n ≫
    (graphsNeighbourhoodMap a x).app n, ?_, ?_⟩
  · rw [reassoc_of% h1, reassoc_of% hb, ha]
    simp
  · have e : testMap (X := X) b ≫ testMap a = testMap (b ≫ a) := by
      refine (pullback.map_comp ..).trans ?_
      simp only [Category.comp_id]
      rfl
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (congrArg (_ ≫ ·) e))))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha').trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb').trans (Category.assoc _ _ _))))

/-- The inclusions of the discs carry it to the change of test scheme on `X ×_B S`. -/
theorem affineDiscMap_inclusion [IsSeparated X.hom] [IsAffine S.left] [IsAffine S'.left]
    (a : S' ⟶ S) {x : ι → (S ⟶ X)} {i : affineDisc x ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) {i' : affineDisc (fun j ↦ a ≫ x j) ⟶ pullback X.hom S'.hom}
    (hi' : IsDiscInclusion (fun j ↦ a ≫ x j) i') : affineDiscMap a x ≫ i = i' ≫ testMap a :=
  hi.affineDiscMap_comp a hi'

/-- The punctured disc over the new test scheme is the inverse image of the punctured disc. -/
theorem affineDiscMap_preimage_puncturedDisc [IsProper X.hom] [IsAffine S.left] [IsAffine S'.left]
    (a : S' ⟶ S) (x : ι → (S ⟶ X)) :
    affineDiscMap a x ⁻¹ᵁ puncturedDisc x = puncturedDisc fun i ↦ a ≫ x i :=
  preimage_puncturedDisc x a

end BaseChange

section Curve

open SatakeTheory.PointFibre
open scoped PowerSeries LaurentSeries

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The functions on a basic open set are a localization. -/
theorem nonempty_functions_basicOpen {A : CommRingCat.{u}} {A' : Type u} [CommRing A'] (f : A)
    {f' : A'} (e : A ≃+* A') (h : e f = f') (L : Type u) [CommRing L] [Algebra A' L]
    [IsLocalization.Away f' L] : Nonempty (Γ(Spec A, PrimeSpectrum.basicOpen f) ≃+* L) := by
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen f
  have : IsLocalization.Away f Γ(Spec A, U) := StructureSheaf.IsLocalization.to_basicOpen _ _
  exact ⟨IsLocalization.ringEquivOfRingEquiv (M := .powers f) (T := .powers f') Γ(Spec A, U) L e
    (by simp [h])⟩

/-- Around a rational point of a smooth projective curve that does not move, the functions on the
punctured disc are the Laurent series over the test ring. -/
theorem puncturedDisc_constantPoint :
    let p := fun _ : PUnit.{u + 1} ↦ constantPoint x R
    Nonempty (Γ(affineDisc p, puncturedDisc p) ≃+* R⸨X⸩) := by
  intro p
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  obtain ⟨e, -, -, he⟩ := exists_discEquiv ht (R := R) (p := p) rfl
  let f : discRing p := e.symm PowerSeries.X
  have hf : discKer p 0 = Ideal.span {f} := by
    ext r
    have hr : e r ∈ (discKer p 0).map e.toAlgHom ↔ r ∈ discKer p 0 :=
      SetLike.ext_iff.1 (Ideal.comap_map_of_bijective e.toAlgHom e.bijective) r
    rw [← hr, he, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff e,
      e.apply_symm_apply]
  have hU : puncturedDisc p = PrimeSpectrum.basicOpen f := by
    refine TopologicalSpace.Opens.ext
      (Eq.trans ?_ (PrimeSpectrum.basicOpen_eq_zeroLocus_compl f).symm)
    rw [← PrimeSpectrum.zeroLocus_span, ← hf]
    rfl
  rw [hU]
  exact nonempty_functions_basicOpen f e.toRingEquiv (e.apply_symm_apply _) R⸨X⸩

instance {R' : Type u} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R') :
    IsAffineHom (algHomEquivSpec g).left :=
  inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom g.toRingHom)))

/-- Around a rational point of a smooth projective curve that does not move, the change of test ring
acts on the coefficients of the power series. -/
theorem affineDiscMap_constantPoint {R' : Type u} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R') :
    ∃ (e : affineDisc (fun _ : PUnit.{u + 1} ↦ constantPoint x R) ≅ Spec (.of R⟦X⟧))
      (e' : affineDisc (fun _ : PUnit.{u + 1} ↦ algHomEquivSpec g ≫ constantPoint x R) ≅
        Spec (.of R'⟦X⟧)),
      affineDiscMap (algHomEquivSpec g) (fun _ : PUnit.{u + 1} ↦ constantPoint x R) ≫ e.hom =
        e'.hom ≫ Spec.map (CommRingCat.ofHom (PowerSeries.map g.toRingHom)) := by
  have := CurveBridge.isDomain_stalk X.hom (ratPointImage x)
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  let p := fun _ : PUnit.{u + 1} ↦ constantPoint x R
  let p' := fun i : PUnit.{u + 1} ↦ algHomEquivSpec g ≫ p i
  have hp' : p' default = constantPoint x R' := by
    refine Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.left) ?_))
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext g.comp_algebraMap))
  obtain ⟨e, -, he, -⟩ := exists_discEquiv ht (R := R) (p := p) rfl
  obtain ⟨e', -, he', heX⟩ := exists_discEquiv ht (R := R') (p := p') hp'
  let d : discRing p →ₐ[k] discRing p' := discHom fun _ ↦ rfl
  have key : e'.toAlgHom.comp d = (PowerSeries.mapAlgHom g).comp e.toAlgHom := by
    have : IsHausdorff ((discKer p 0).map (e'.toAlgHom.comp d)) R'⟦X⟧ := by
      have hk : (discKer p 0).map (e'.toAlgHom.comp d) = Ideal.span {PowerSeries.X} := by
        rw [← heX, ← map_discKer_discHom (x := p) (y := p') fun _ ↦ rfl]
        exact (Ideal.map_map _ _).symm
      rw [hk]
      infer_instance
    refine discHom_ext (R := R) ht (p := p) rfl ?_
    have h1 := discHom_comp_discι (x := p) (y := p') (g := g) fun _ ↦ rfl
    have h2 := AlgebraicGeometry.discOverMap_discMapOver ht (CommAlgCat.ofHom g)
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, he, h1,
      ← Category.assoc, he']
    exact h2.symm
  have hd r : e' ((discRingMap (algHomEquivSpec g) p).hom r) =
      PowerSeries.map g.toRingHom (e r) := by
    rw [← discRingHom_eq (fun _ ↦ rfl), ← toRingHom_discHom]
    exact DFunLike.congr_fun key r
  refine ⟨(Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm,
    (Scheme.Spec.mapIso e'.toRingEquiv.toCommRingCatIso.op).symm, ?_⟩
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
  ext f
  refine e'.injective ((hd (e.symm f)).trans ?_)
  exact (congrArg _ (e.apply_symm_apply f)).trans (e'.apply_symm_apply _).symm

end Curve

end ClassicalLanglands.DiscAroundTupleSanity
