import Canon.AlgebraicGeometry.IndScheme.Formal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tests for inf-schemes

An affine scheme is an inf-scheme, reduced or not. The ind-affine space `colim 𝔸ⁿ` is not one: its
points over reduced affine schemes are not those of a scheme, because infinitely many of its axes
pass through the origin, and a scheme inside it contains only finitely many of them.
-/

namespace ComplementaryLemmas.InfScheme

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Classical

noncomputable section

/-- Over the reduced affine schemes, `Spec R` has the points of `Spec` of `R` modulo its
nilradical. -/
theorem exists_reduced_spec (R : CommRingCat.{0}) :
    ∃ (Z : Scheme.{0}) (_ : AlgebraicGeometry.IsReduced Z)
      (z : Scheme.affinePoints.obj Z ⟶ Scheme.affinePoints.obj (Spec R)),
      ∀ S : AffineScheme.{0}, AlgebraicGeometry.IsReduced S.obj →
        Function.Bijective (z.app (op S)) := by
  let q : R ⟶ CommRingCat.of (R ⧸ nilradical R) := CommRingCat.ofHom (Ideal.Quotient.mk _)
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  have : _root_.IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  refine ⟨Spec (.of (R ⧸ nilradical R)),
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (R ⧸ nilradical R)))),
    Scheme.affinePoints.map (Spec.map q),
    fun S hS => ⟨fun a b h => (cancel_mono (Spec.map q)).1 h, fun a => ?_⟩⟩
  obtain ⟨f, rfl⟩ := (ΓSpec.adjunction.homEquiv S.obj (op R)).surjective a
  let Γ : CommRingCat := unop (Scheme.Γ.rightOp.obj S.obj)
  have : _root_.IsReduced Γ := AlgebraicGeometry.IsReduced.component_reduced (X := S.obj) ⊤
  have hf (r : R) (hr : r ∈ nilradical R) : (f.unop.hom r : Γ) = 0 :=
    (IsNilpotent.map (mem_nilradical.1 hr) f.unop.hom).eq_zero
  refine ⟨ΓSpec.adjunction.homEquiv S.obj (op (.of (R ⧸ nilradical R)))
    (CommRingCat.ofHom (Ideal.Quotient.lift _ f.unop.hom hf)).op, ?_⟩
  exact (ΓSpec.adjunction.homEquiv_naturality_right _ q.op).symm.trans
    (congrArg _ (Quiver.Hom.unop_inj (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))))

/-- Example: an affine scheme is an inf-scheme, also when it has nilpotent functions. -/
theorem isInfScheme_spec (R : CommRingCat.{0}) :
    IsInfScheme (Scheme.affinePoints.obj (Spec R)) where
  exists_reduced := exists_reduced_spec R
  isPullback_of_isPushout S T S' P i g j k h _ _ := by
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h.w]
    · rintro a b ⟨h1, h2⟩
      let a' : P ⟶ AffineScheme.of (Spec R) := InducedCategory.homMk a
      let b' : P ⟶ AffineScheme.of (Spec R) := InducedCategory.homMk b
      have : a' = b' := h.hom_ext (InducedCategory.hom_ext h1) (InducedCategory.hom_ext h2)
      exact congrArg AffineScheme.forgetToScheme.map this
    · intro a b hab
      let a' : T ⟶ AffineScheme.of (Spec R) := InducedCategory.homMk a
      let b' : S' ⟶ AffineScheme.of (Spec R) := InducedCategory.homMk b
      have w : i ≫ a' = g ≫ b' := InducedCategory.hom_ext hab
      exact ⟨AffineScheme.forgetToScheme.map (h.desc a' b' w),
        congrArg AffineScheme.forgetToScheme.map (h.inl_desc a' b' w),
        congrArg AffineScheme.forgetToScheme.map (h.inr_desc a' b' w)⟩

/-! ### The ind-affine space -/

/-- The coordinate ring of the affine space `𝔸^F`, for a finite set `F` of natural numbers. -/
abbrev A (F : Finset ℕ) : Type := MvPolynomial F ℚ

/-- Restriction to the coordinate subspace `𝔸^F ⊆ 𝔸^F'`. -/
def res {F F' : Finset ℕ} (_ : F ≤ F') : A F' →+* A F :=
  (MvPolynomial.aeval (R := ℚ)
    (fun j : F' => if hj : j.1 ∈ F then (MvPolynomial.X ⟨j.1, hj⟩ : A F) else 0)).toRingHom

theorem res_X {F F' : Finset ℕ} (h : F ≤ F') (j : F') : res h (MvPolynomial.X j) =
    if hj : j.1 ∈ F then (MvPolynomial.X ⟨j.1, hj⟩ : A F) else 0 := MvPolynomial.aeval_X _ _

theorem res_C {F F' : Finset ℕ} (h : F ≤ F') (c : ℚ) :
    res h (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ _

theorem res_surjective {F F' : Finset ℕ} (h : F ≤ F') : Function.Surjective (res h) := by
  intro y
  refine ⟨MvPolynomial.rename (fun j : F => (⟨j.1, h j.2⟩ : F')) y, ?_⟩
  induction y using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.rename_C, res_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, res_X, dif_pos j.2]

theorem res_id {F : Finset ℕ} (h : F ≤ F) (x : A F) : res h x = x := by
  have : res h = RingHom.id _ := MvPolynomial.ringHom_ext (fun c => res_C _ _) fun j => by
    rw [res_X, dif_pos j.2]; rfl
  rw [this]; rfl

theorem res_comp {F F' F'' : Finset ℕ} (h : F ≤ F') (h' : F' ≤ F'') (h'' : F ≤ F'') (x : A F'') :
    res h'' x = res h (res h' x) := by
  have : res h'' = (res h).comp (res h') := MvPolynomial.ringHom_ext
    (fun c => by rw [RingHom.comp_apply, res_C, res_C, res_C]) fun j => by
    rw [RingHom.comp_apply, res_X, res_X]
    split_ifs with h1 h2 h2
    · rw [res_X, dif_pos h1]
    · exact (h2 (h h1)).elim
    · rw [res_X, dif_neg h1]
    · rw [map_zero]
  rw [this]; rfl

/-- The coordinate rings and the restrictions. -/
def rings : (Finset ℕ)ᵒᵖ ⥤ CommRingCat.{0} where
  obj F := CommRingCat.of (A F.unop)
  map f := CommRingCat.ofHom (res (leOfHom f.unop))
  map_id F := CommRingCat.hom_ext (RingHom.ext fun x => res_id (leOfHom (𝟙 F.unop)) x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x =>
    res_comp (leOfHom g.unop) (leOfHom f.unop) (leOfHom (f ≫ g).unop) x)

/-- The affine spaces `𝔸^F` and their inclusions. -/
def spaces : Finset ℕ ⥤ AffineScheme.{0} where
  obj F := AffineScheme.of (Spec (rings.obj (op F)))
  map f := AffineScheme.ofHom (Spec.map (rings.map f.op))
  map_id F := by
    apply InducedCategory.hom_ext
    change Spec.map (rings.map (𝟙 (op F))) = 𝟙 _
    rw [rings.map_id, Spec.map_id]
  map_comp f g := by
    apply InducedCategory.hom_ext
    change Spec.map (rings.map (g.op ≫ f.op)) = Spec.map _ ≫ Spec.map _
    rw [rings.map_comp, Spec.map_comp]

instance : (MorphismProperty.inverseImage @IsClosedImmersion
    AffineScheme.forgetToScheme.{0}).IsStableUnderBaseChange where
  of_isPullback h h' := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (h.map AffineScheme.forgetToScheme) h'

theorem isClosedEmbedding_affinePoints {S T : AffineScheme.{0}} (f : S ⟶ T)
    (hf : IsClosedImmersion (AffineScheme.forgetToScheme.map f)) :
    AffineScheme.IsClosedEmbedding
      (Scheme.affinePoints.map (AffineScheme.forgetToScheme.map f)) := by
  have h1 : AffineScheme.IsClosedEmbedding (yoneda.map f) :=
    MorphismProperty.relative_map (P := MorphismProperty.inverseImage @IsClosedImmersion
      AffineScheme.forgetToScheme) (F := yoneda) hf
  let e (T : AffineScheme.{0}) : yoneda.obj T ≅
      Scheme.affinePoints.obj (AffineScheme.forgetToScheme.obj T) :=
    NatIso.ofComponents (fun U =>
      ((Functor.FullyFaithful.ofFullyFaithful AffineScheme.forgetToScheme).homEquiv).toIso)
      (by intros; ext; simp [Functor.FullyFaithful.homEquiv])
  have h2 := (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.relative yoneda
    (MorphismProperty.inverseImage @IsClosedImmersion AffineScheme.forgetToScheme))
    (Arrow.isoMk (e S) (e T) (by ext; simp [e, Functor.FullyFaithful.homEquiv]) :
      Arrow.mk (yoneda.map f) ≅
        Arrow.mk (Scheme.affinePoints.map (AffineScheme.forgetToScheme.map f))))
  exact h2.1 h1

/-- The ind-affine space, the union of the affine spaces `𝔸^F` of the finite `F ⊆ ℕ`. -/
def indAffineSpace : AffineScheme.{0}ᵒᵖ ⥤ Type :=
  colimit ((spaces ⋙ AffineScheme.forgetToScheme) ⋙ Scheme.affinePoints)

/-- Its presentation by the affine spaces. -/
def presentation : IndPresentation Scheme.affinePoints indAffineSpace where
  I := Finset ℕ
  X := spaces ⋙ AffineScheme.forgetToScheme
  isClosedEmbedding_map _ _ f := isClosedEmbedding_affinePoints (spaces.map f)
    (IsClosedImmersion.spec_of_surjective (rings.map f.op) (res_surjective (leOfHom f)))
  ι := (colimit.cocone ((spaces ⋙ AffineScheme.forgetToScheme) ⋙ Scheme.affinePoints)).ι
  isColimit := colimit.isColimit _

section Points

variable {Z : AffineScheme.{0}ᵒᵖ ⥤ Type} (P : IndPresentation Scheme.affinePoints Z)

/-- The `S`-points of the `i`-th scheme, seen in the colimit. -/
def point (i : P.I) (S : AffineScheme.{0}) (d : S.obj ⟶ P.X.obj i) : Z.obj (op S) :=
  (P.ι.app i).app (op S) d

/-- The points over `S` are a colimit of sets. -/
def isColimitPoints (S : AffineScheme.{0}) :
    IsColimit (((evaluation AffineScheme.{0}ᵒᵖ Type).obj (op S)).mapCocone (Cocone.mk Z P.ι)) :=
  isColimitOfPreserves _ P.isColimit

theorem exists_point (S : AffineScheme.{0}) (y : Z.obj (op S)) : ∃ i d, point P i S d = y :=
  Types.jointly_surjective_of_isColimit (isColimitPoints P S) y

theorem point_injective (i : P.I) (S : AffineScheme.{0}) : Function.Injective (point P i S) := by
  intro d d' h
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (isColimitPoints P S) d d').1 h
  have hm : Mono (Scheme.affinePoints.map (P.X.map f)) := by
    refine MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone ?_ _ (P.isClosedEmbedding_map f))
    intro S T g hg
    have : IsClosedImmersion (AffineScheme.forgetToScheme.map g) := hg
    exact AffineScheme.forgetToScheme.mono_of_mono_map inferInstance
  have := (NatTrans.mono_iff_mono_app _).1 hm (op S)
  exact (mono_iff_injective _).1 this hf

theorem point_comp {i j : P.I} (f : i ⟶ j) (S : AffineScheme.{0}) (d : S.obj ⟶ P.X.obj i) :
    point P j S (d ≫ P.X.map f) = point P i S d :=
  congrFun (congrArg (fun t => (t.app (op S) : _ → _)) (P.ι.naturality f)) d

theorem map_point {i : P.I} {S T : AffineScheme.{0}} (g : T ⟶ S) (d : S.obj ⟶ P.X.obj i) :
    Z.map g.op (point P i S d) = point P i T (AffineScheme.forgetToScheme.map g ≫ d) :=
  (NatTrans.naturality_apply (P.ι.app i) g.op d).symm

end Points

section RingPoints

variable (R : Type) [CommRing R]

/-- The point of the ind-affine space over `Spec R` given by a point of `𝔸^F`. -/
def ringPoint (F : Finset ℕ) (f : A F →+* R) :
    indAffineSpace.obj (op (AffineScheme.of (Spec (CommRingCat.of R)))) :=
  point presentation F _ (Spec.map (CommRingCat.ofHom f))

variable {R}

theorem ringPoint_res {F F' : Finset ℕ} (h : F ≤ F') (f : A F →+* R) :
    ringPoint R F' (f.comp (res h)) = ringPoint R F f := by
  have := point_comp presentation (i := F) (j := F') (homOfLE h : (F : Finset ℕ) ⟶ F')
    (AffineScheme.of (Spec (CommRingCat.of R))) (Spec.map (CommRingCat.ofHom f))
  rw [ringPoint, ringPoint, ← this]
  congr 1
  exact Spec.map_comp (CommRingCat.ofHom (res h)) (CommRingCat.ofHom f)

theorem ringPoint_injective {F : Finset ℕ} {f g : A F →+* R}
    (h : ringPoint R F f = ringPoint R F g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective (point_injective presentation F _ h))

theorem map_ringPoint {R' : Type} [CommRing R'] (g : R →+* R') {F : Finset ℕ} (f : A F →+* R) :
    indAffineSpace.map (AffineScheme.ofHom (Spec.map (CommRingCat.ofHom g))).op
      (ringPoint R F f) = ringPoint R' F (g.comp f) := by
  refine (map_point presentation (AffineScheme.ofHom (Spec.map (CommRingCat.ofHom g))) _).trans ?_
  rw [ringPoint]
  congr 1
  exact (Spec.map_comp _ _).symm

end RingPoints

/-- `Spec ℚ⟦t⟧`. -/
abbrev arc : AffineScheme.{0} := AffineScheme.of (Spec (CommRingCat.of (PowerSeries ℚ)))

/-- `Spec ℚ`. -/
abbrev specRat : AffineScheme.{0} := AffineScheme.of (Spec (CommRingCat.of ℚ))

/-- The closed point of `Spec ℚ⟦t⟧`. -/
def closedPoint : specRat ⟶ arc :=
  AffineScheme.ofHom (Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff))

/-- The arc `t ↦ t` in the affine line with coordinate `r`. -/
def axisHom (r : ℕ) : A ({r} : Finset ℕ) →+* PowerSeries ℚ :=
  (MvPolynomial.aeval (R := ℚ) fun _ => PowerSeries.X).toRingHom

/-- The arc `t ↦ t e_r` along the `r`-th axis. -/
def axis (r : ℕ) : indAffineSpace.obj (op arc) := ringPoint _ {r} (axisHom r)

/-- The arcs along the axes begin at the origin. -/
theorem map_closedPoint_axis (r : ℕ) : indAffineSpace.map closedPoint.op (axis r) =
    ringPoint ℚ ∅ (MvPolynomial.aeval (R := ℚ) (fun _ => (0 : ℚ))).toRingHom := by
  rw [axis, closedPoint, map_ringPoint, ← ringPoint_res (Finset.empty_subset {r})]
  congr 1
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, res_C]
    simp [axisHom]
  · rw [RingHom.comp_apply, RingHom.comp_apply, res_X]
    simp [axisHom]

/-- If the arc along the `r`-th axis lies in `𝔸^F`, then `r ∈ F`. -/
theorem mem_of_axis {r : ℕ} {F : Finset ℕ} (f : A F →+* PowerSeries ℚ)
    (h : ringPoint _ F f = axis r) : r ∈ F := by
  by_contra hr
  rw [axis, ← ringPoint_res (Finset.subset_union_left (s₂ := {r})) f,
    ← ringPoint_res (Finset.subset_union_right (s₁ := F)) (axisHom r)] at h
  have := congrArg (fun g => g (MvPolynomial.X ⟨r, by simp⟩)) (ringPoint_injective h)
  simp only [RingHom.comp_apply, res_X, Finset.mem_singleton, dif_neg hr, map_zero] at this
  simp [axisHom] at this
  exact PowerSeries.X_ne_zero this.symm

/-- A scheme that maps to the ind-affine space, injectively on the points over `ℚ`, contains only
finitely many of the arcs along the axes. -/
theorem finite_axes (Z : Scheme.{0}) (z : Scheme.affinePoints.obj Z ⟶ indAffineSpace)
    (hz : Function.Injective (z.app (op specRat))) :
    {r : ℕ | ∃ d, z.app (op arc) d = axis r}.Finite := by
  rcases Set.eq_empty_or_nonempty {r : ℕ | ∃ d, z.app (op arc) d = axis r} with h | ⟨r₀, d₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  let c : arc.obj := IsLocalRing.closedPoint (PowerSeries ℚ)
  change arc.obj ⟶ Z at d₀
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := Z) (U := ⊤) (x := d₀ c) trivial
  have : IsAffine U.toScheme := hU
  obtain ⟨F, h, hF⟩ := exists_point presentation (AffineScheme.of U.toScheme)
    (z.app (op (AffineScheme.of U.toScheme)) U.ι)
  refine F.finite_toSet.subset ?_
  rintro r ⟨d, hd⟩
  change arc.obj ⟶ Z at d
  -- the closed points of `d` and `d₀` agree
  have e : AffineScheme.forgetToScheme.map closedPoint ≫ d =
      AffineScheme.forgetToScheme.map closedPoint ≫ d₀ := by
    apply hz
    have n (d : arc.obj ⟶ Z) := NatTrans.naturality_apply z closedPoint.op d
    refine (n d).trans (Eq.trans ?_ (n d₀).symm)
    rw [hd, h₀, map_closedPoint_axis, map_closedPoint_axis]
  have : IsLocalHom (PowerSeries.constantCoeff (R := ℚ)) :=
    ⟨fun a h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩
  have hc : (AffineScheme.forgetToScheme.map closedPoint)
      (IsLocalRing.closedPoint ℚ : PrimeSpectrum ℚ) = c :=
    IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff (R := ℚ))
  have e' : d c = d₀ c := (congrArg d hc).symm.trans
    ((congrArg (fun g : Spec (CommRingCat.of ℚ) ⟶ Z =>
      g (IsLocalRing.closedPoint ℚ : PrimeSpectrum ℚ)) e).trans (congrArg d₀ hc))
  have ht : d ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff (R := PowerSeries ℚ) (d ⁻¹ᵁ U)).1
    (show d c ∈ U from e' ▸ hx)
  have hr : Set.range d ⊆ Set.range U.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact (ht.ge trivial : p ∈ d ⁻¹ᵁ U)
  let d' : arc.obj ⟶ U.toScheme := IsOpenImmersion.lift U.ι d hr
  have hd' : d' ≫ U.ι = d := IsOpenImmersion.lift_fac _ _ _
  have k : point presentation F arc (d' ≫ h) = axis r := by
    have h1 := map_point presentation (AffineScheme.ofHom d' : arc ⟶ AffineScheme.of U.toScheme) h
    refine h1.symm.trans ?_
    rw [hF, ← hd, ← hd']
    exact (NatTrans.naturality_apply z
      (AffineScheme.ofHom d' : arc ⟶ AffineScheme.of U.toScheme).op U.ι).symm
  obtain ⟨f, hf⟩ := Spec.map_surjective
    (d' ≫ h : Spec (CommRingCat.of (PowerSeries ℚ)) ⟶ Spec (rings.obj (op F)))
  exact mem_of_axis f.hom ((congrArg (point presentation F arc) hf).trans k)

/-- Non-example: the ind-affine space is a reduced ind-scheme, so an ind-inf-scheme, but it is not an
inf-scheme. -/
theorem not_isInfScheme_indAffineSpace :
    IsIndP (fun W => AlgebraicGeometry.IsReduced W) indAffineSpace ∧
      ¬IsInfScheme indAffineSpace := by
  refine ⟨⟨presentation, fun F => ?_⟩, fun h => ?_⟩
  · change Finset ℕ at F
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (A F))))
  · obtain ⟨Z, _, z, h⟩ := h.exists_reduced
    have hQ : AlgebraicGeometry.IsReduced specRat.obj :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of ℚ)))
    have hL : AlgebraicGeometry.IsReduced arc.obj :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (PowerSeries ℚ))))
    exact Set.infinite_univ (α := ℕ)
      ((finite_axes Z z (h specRat hQ).1).subset fun r _ => (h arc hL).2 (axis r))

end

end ComplementaryLemmas.InfScheme
