import Canon.AlgebraicGeometry.Conic.Basic

/-!
# Changes of coordinates of the projective plane

Changes of coordinates compose, lie over the base, and carry zero loci to zero loci.
-/

universe u

open CategoryTheory Limits MvPolynomial HomogeneousLocalization AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ComplementaryLemmas

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- A change of coordinates on the coefficients. -/
theorem planeScaling_C (φ : R →+* S) (c : Fin 3 → S) (r : R) :
    (planeScaling φ c).toRingHom (C r) = C (φ r) :=
  eval₂Hom_C _ _ _

/-- A change of coordinates on the variables. -/
theorem planeScaling_X (φ : R →+* S) (c : Fin 3 → S) (l : Fin 3) :
    (planeScaling φ c).toRingHom (X l) = C (c l) * X l :=
  eval₂Hom_X' _ _ _

/-- A change of coordinates with trivial scalars applies the ring map to the coefficients. -/
theorem planeScaling_one (φ : R →+* S) :
    (planeScaling φ fun l => ((1 : Fin 3 → Sˣ) l : S)).toRingHom = MvPolynomial.map φ :=
  MvPolynomial.ringHom_ext (fun r => by rw [planeScaling_C, map_C]) fun l => by
    rw [planeScaling_X, map_X, Pi.one_apply, Units.val_one, C_1, one_mul]

/-- The scalars of a composite of changes of coordinates. -/
theorem planeScaling_comp (φ : R →+* S) (ψ : S →+* T) (c : Fin 3 → S) (e : Fin 3 → T) :
    (planeScaling ψ e).comp (planeScaling φ c) =
      planeScaling (ψ.comp φ) fun l => ψ (c l) * e l := by
  refine GradedRingHom.ext fun p => RingHom.congr_fun (f := (planeScaling ψ e).toRingHom.comp
    (planeScaling φ c).toRingHom) (g := (planeScaling (ψ.comp φ) fun l => ψ (c l) * e l).toRingHom)
    (MvPolynomial.ringHom_ext (fun r => ?_) fun l => ?_) p
  · rw [RingHom.comp_apply, planeScaling_C, planeScaling_C, planeScaling_C, RingHom.comp_apply]
  · rw [RingHom.comp_apply, planeScaling_X, planeScaling_X, map_mul, planeScaling_C,
      planeScaling_X, C_mul, mul_assoc]

/-- `Proj` of equal graded maps. -/
theorem projMap_congr {f g : homogeneousSubmodule (Fin 3) R →+*ᵍ homogeneousSubmodule (Fin 3) S}
    (h : f = g) (hf) (hg) : Proj.map f hf = Proj.map g hg := by
  subst h
  rfl

/-- Changes of coordinates compose. -/
theorem planeChange_comp (φ : R →+* S) (ψ : S →+* T) (c : Fin 3 → Sˣ) (e : Fin 3 → Tˣ) :
    planeChange ψ e ≫ planeChange φ c =
      planeChange (ψ.comp φ) fun l => Units.map ψ (c l) * e l :=
  (Proj.map_comp _ _ _ _).symm.trans (projMap_congr (planeScaling_comp φ ψ _ _) _ _)

/-- Changes of coordinates with the same coefficient map and the same scalars agree. -/
theorem planeChange_congr {φ ψ : R →+* S} {c e : Fin 3 → Sˣ} (h : φ = ψ) (h' : c = e) :
    planeChange φ c = planeChange ψ e := by
  subst h h'
  rfl

/-- On a chart a change of coordinates lies over the base. -/
theorem awayι_planeChange (φ : R →+* S) (c : Fin 3 → Sˣ) {i : ℕ} (hi : 0 < i)
    (t : MvPolynomial (Fin 3) R) (ht : t ∈ homogeneousSubmodule (Fin 3) R i) :
    Proj.awayι (homogeneousSubmodule (Fin 3) S) (planeScaling φ (fun l => c l) t)
        ((planeScaling φ fun l => c l).2 ht) hi ≫ planeChange φ c ≫ planeToSpec R =
      Proj.awayι (homogeneousSubmodule (Fin 3) S) (planeScaling φ (fun l => c l) t)
        ((planeScaling φ fun l => c l).2 ht) hi ≫ planeToSpec S ≫
          Spec.map (CommRingCat.ofHom φ) := by
  rw [planeChange, planeToSpec, planeToSpec, Proj.awayι_comp_map_assoc _ _ hi t ht,
    Proj.awayι_toSpecZero_assoc, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => HomogeneousLocalization.val_injective _ ?_)
  have h : (planeScaling φ fun l => (c l : S)) (C r) = C (φ r) := planeScaling_C _ _ _
  exact Localization.mk_eq_mk_iff.2 (Localization.r_iff_exists.2 ⟨1, by
    simp only [OneMemClass.coe_one, one_mul]
    exact (one_mul _).trans (h.trans ((one_mul _).symm.trans
      (congrArg (· * C (φ r)) (map_one (planeScaling φ fun l => (c l : S))).symm)))⟩)

/-- A change of coordinates along `φ : R → S` lies over `Spec S ⟶ Spec R`. -/
theorem planeChange_planeToSpec (φ : R →+* S) (c : Fin 3 → Sˣ) :
    planeChange φ c ≫ planeToSpec R = planeToSpec S ≫ Spec.map (CommRingCat.ofHom φ) :=
  (Proj.mapAffineOpenCover _ (irrelevant_le_map φ c)).openCover.hom_ext _ _ fun s =>
    awayι_planeChange φ c s.1.2 _ s.2.2

/-- Along a bijective `φ : R → S`, the chart `D₊(xⱼ)` of `ℙ²_S` is that of `ℙ²_R`. -/
theorem exists_away_isPullback {φ : R →+* S} (hφ : Function.Bijective φ) (j : Fin 3)
    (x : MvPolynomial (Fin 3) S) (hx : MvPolynomial.map φ (X j) = x)
    (hX : x ∈ homogeneousSubmodule (Fin 3) S 1)
    (hX' : X j ∈ homogeneousSubmodule (Fin 3) R 1) :
    ∃ a : Away (homogeneousSubmodule (Fin 3) R) (X j) →+* Away (homogeneousSubmodule (Fin 3) S) x,
      Function.Bijective a ∧
      (∀ (m : ℕ) (p : MvPolynomial (Fin 3) R) (hp) (hp'),
        a (Away.mk _ hX' m p hp) = Away.mk _ hX m (MvPolynomial.map φ p) hp') ∧
      IsPullback (Spec.map (CommRingCat.ofHom a)) (Proj.awayι _ x hX one_pos)
        (Proj.awayι _ (X j) hX' one_pos) (planeChange φ 1) := by
  have hΦ (p : MvPolynomial (Fin 3) R) :
      (planeScaling φ fun l => ((1 : Fin 3 → Sˣ) l : S)) p = MvPolynomial.map φ p :=
    RingHom.congr_fun (planeScaling_one φ) p
  rw [← hΦ] at hx
  subst hx
  refine ⟨Away.map (planeScaling φ fun l => ((1 : Fin 3 → Sˣ) l : S)) (X j),
    ⟨?_, fun z => ?_⟩, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective _ hX' z
    rw [Away.map_mk] at hz
    replace hz := congrArg HomogeneousLocalization.val hz
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'_apply,
      IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hz
    have hk' : MvPolynomial.map φ (X j ^ k * p) = 0 := by
      rw [map_mul, map_pow, ← hΦ, ← hΦ]
      exact hk
    have h0 := MvPolynomial.map_injective φ hφ.1 (hk'.trans (map_zero _).symm)
    ext
    rw [Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk'_apply,
      IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨_, k, rfl⟩, h0⟩
  · obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective _ hX z
    obtain ⟨p', rfl⟩ := MvPolynomial.map_surjective φ hφ.2 p
    refine ⟨Away.mk _ hX' m p' ((mem_homogeneousSubmodule _ _).2
      (.of_map hφ.1 ((mem_homogeneousSubmodule _ _).1 hp))), ?_⟩
    rw [Away.map_mk]
    simp only [hΦ]
  · intro m p hp hp'
    rw [Away.map_mk]
    simp only [hΦ]
  · refine IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map _ _ one_pos _ hX') ?_
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
    exact Proj.map_preimage_basicOpen _ _ _

/-- Zero loci are carried to zero loci by an isomorphism of the coefficients. -/
theorem IsZeroLocus.comp_planeChange {Y : Scheme.{u}} {d : ℕ} {φ : R →+* S}
    (hφ : Function.Bijective φ) {s : MvPolynomial (Fin 3) R} (hs : s.IsHomogeneous d)
    {i : Y ⟶ Proj (homogeneousSubmodule (Fin 3) S)}
    (h : i.IsZeroLocus d (MvPolynomial.map φ s)) : (i ≫ planeChange φ 1).IsZeroLocus d s := by
  refine ⟨hs, fun j => ?_⟩
  obtain ⟨hs', H⟩ := h
  obtain ⟨e, he⟩ := H j
  obtain ⟨a, ha, hmk, hP⟩ := exists_away_isPullback hφ j (X j) (map_X φ j)
    ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X S j))
    ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X R j))
  have Q := (IsPullback.of_hasPullback i _).paste_vert hP.flip
  have hd : s ∈ homogeneousSubmodule (Fin 3) R (d • 1) :=
    (mem_homogeneousSubmodule _ _).2 (by simpa only [smul_eq_mul, mul_one] using hs)
  have hd' : MvPolynomial.map φ s ∈ homogeneousSubmodule (Fin 3) S (d • 1) :=
    (mem_homogeneousSubmodule _ _).2 (by simpa only [smul_eq_mul, mul_one] using hs')
  let q := Ideal.quotientEquiv _ _ (RingEquiv.ofBijective a ha)
    (((Ideal.map_span a _).trans (congrArg Ideal.span (Set.image_singleton.trans
      (congrArg _ (hmk d s hd hd'))))).symm)
  obtain ⟨f, hf⟩ : ∃ f : pullback (i ≫ planeChange φ 1) _ ≅ pullback i _, f.hom ≫ _ = _ :=
    ⟨Q.isoPullback.symm, Q.isoPullback_inv_snd⟩
  refine ⟨f ≪≫ e ≪≫ Scheme.Spec.mapIso q.toCommRingCatIso.op, ?_⟩
  have h0 : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {Away.mk _ _ d s hd})) ≫
      q.toCommRingCatIso.hom = CommRingCat.ofHom a ≫ CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span {Away.mk _ _ d (MvPolynomial.map φ s) hd'})) :=
    CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  rw [← he] at hf
  refine Eq.trans ?_ hf
  simp only [Iso.trans_hom, Category.assoc]
  refine congrArg (fun g => f.hom ≫ e.hom ≫ g) ?_
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h0).trans (Spec.map_comp _ _))

/-- Applying a ring map to a diagonal form. -/
theorem map_diagonal (φ : R →+* S) (c : Fin 3 → R) :
    MvPolynomial.map φ (∑ l, C (c l) * X l ^ 2) = ∑ l, C (φ (c l)) * X l ^ 2 := by
  simp only [map_sum, map_mul, map_pow, map_C, map_X]

/-- A diagonal form is homogeneous of degree 2. -/
theorem isHomogeneous_diagonal (c : Fin 3 → R) :
    (∑ l, C (c l) * X l ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X_pow _ _ _

end ComplementaryLemmas
