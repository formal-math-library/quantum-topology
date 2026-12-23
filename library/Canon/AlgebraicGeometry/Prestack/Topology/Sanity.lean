import Canon.AlgebraicGeometry.Prestack.Topology
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.AffineScheme

/-- `Spec ℤ` as an affine scheme. -/
noncomputable abbrev specInt : AffineScheme.{0} :=
  AffineScheme.of (AlgebraicGeometry.Spec (CommRingCat.of ℤ))

/-- `Spec 𝔽₂` as an affine scheme. -/
noncomputable abbrev specZModTwo : AffineScheme.{0} :=
  AffineScheme.of (AlgebraicGeometry.Spec (CommRingCat.of (ZMod 2)))

/-- The empty affine scheme `Spec 0`. -/
noncomputable abbrev emptyScheme : AffineScheme.{0} :=
  AffineScheme.of (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{1}))

/-- The closed point `Spec 𝔽₂ → Spec ℤ`. -/
noncomputable abbrev closedPoint : specZModTwo ⟶ specInt :=
  AffineScheme.ofHom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))

/-- The inclusion of the empty scheme `Spec 0 → Spec ℤ`. -/
noncomputable abbrev emptyInclusion : emptyScheme ⟶ specInt :=
  AffineScheme.ofHom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Int.castRingHom PUnit.{1})))

/-- `𝔽₂` is not flat over `ℤ` (it has `2`-torsion). -/
theorem not_flat_intCast_zmod_two : ¬ (Int.castRingHom (ZMod 2)).Flat := by
  intro h
  have : Module.Flat ℤ (ZMod 2) := RingHom.flat_algebraMap_iff.mp h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (R := ℤ) (M := ZMod 2) (r := 2)
    (mem_nonZeroDivisors_of_ne_zero two_ne_zero)
  exact absurd (hreg (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) by decide)) (by decide)

/-- ppf agrees with Mathlib's ring-level notions on `Spec`: `Spec S → Spec R` is ppf iff
`R → S` is flat and of finite presentation. -/
theorem ppf_ofHom_Spec_map_iff {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    ppf (AffineScheme.ofHom (AlgebraicGeometry.Spec.map φ)) ↔
      φ.hom.Flat ∧ φ.hom.FinitePresentation :=
  and_congr (HasRingHomProperty.Spec_iff (P := @Flat))
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation))

/-- The closed immersion `Spec 𝔽₂ → Spec ℤ` is of finite presentation but not ppf. -/
theorem not_ppf_closedPoint : ¬ ppf closedPoint := fun h =>
  not_flat_intCast_zmod_two
    ((ppf_ofHom_Spec_map_iff (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))).mp h).1

/-- Every open immersion of affine schemes is Zariski. -/
theorem zariski_of_isOpenImmersion {S' S : AffineScheme.{0}} (f : S' ⟶ S)
    [IsOpenImmersion (forgetToScheme.map f)] : zariski f := by
  refine ⟨{⊤}, Set.pairwiseDisjoint_singleton _ _, sSup_singleton, ?_⟩
  rintro U rfl
  infer_instance

/-- A Zariski morphism is étale (hence flat, GR's clause (1)). -/
theorem etale_of_zariski {S' S : AffineScheme.{0}} {f : S' ⟶ S} (hf : zariski f) :
    Etale (forgetToScheme.map f) := by
  obtain ⟨s, -, hs, h⟩ := hf
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale)
    (fun U : s => (U : (forgetToScheme.obj S').Opens)) (by rwa [sSup_eq_iSup'] at hs) fun U => ?_
  have := h U U.2
  infer_instance

/-- The closed immersion `Spec 𝔽₂ → Spec ℤ` is not Zariski. -/
theorem not_zariski_closedPoint : ¬ zariski closedPoint := fun h => by
  have := etale_of_zariski h
  exact not_flat_intCast_zmod_two ((HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom (Int.castRingHom (ZMod 2)))).mp
      (inferInstance : Flat (forgetToScheme.map closedPoint)))

/-- An open immersion has each of the five properties flat, ppf, smooth, étale, Zariski. -/
theorem morphismProperty_of_isOpenImmersion (τ : TopologyKind) {S' S : AffineScheme.{0}}
    (f : S' ⟶ S) [IsOpenImmersion (forgetToScheme.map f)] : τ.morphismProperty f := by
  cases τ
  · exact (inferInstance : Flat (forgetToScheme.map f))
  · exact ⟨(inferInstance : Flat (forgetToScheme.map f)),
      (inferInstance : LocallyOfFinitePresentation (forgetToScheme.map f))⟩
  · exact (inferInstance : Smooth (forgetToScheme.map f))
  · exact (inferInstance : Etale (forgetToScheme.map f))
  · exact zariski_of_isOpenImmersion f

/-- The identity of an affine scheme is a covering for each of the five topologies. -/
theorem covering_id (τ : TopologyKind) (S : AffineScheme.{0}) : covering τ (𝟙 S) := by
  have : IsOpenImmersion (forgetToScheme.map (𝟙 S)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  have : Surjective (forgetToScheme.map (𝟙 S)) := by
    rw [CategoryTheory.Functor.map_id]; infer_instance
  exact ⟨morphismProperty_of_isOpenImmersion τ _, inferInstance⟩

/-- The open immersion `∅ → Spec ℤ` is not a covering for any of the five topologies. -/
theorem not_covering_emptyInclusion (τ : TopologyKind) : ¬ covering τ emptyInclusion := by
  rintro ⟨-, ⟨hs⟩⟩
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum ℤ) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨y, -⟩ := hs x
  exact (inferInstance : IsEmpty (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{1}))).false y

/-- The hierarchy of coverings: Zariski ⊆ étale ⊆ smooth ⊆ ppf ⊆ flat. -/
theorem covering_hierarchy {S' S : AffineScheme.{0}} (f : S' ⟶ S) :
    (covering .zariski f → covering .etale f) ∧ (covering .etale f → covering .smooth f) ∧
      (covering .smooth f → covering .ppf f) ∧ (covering .ppf f → covering .flat f) := by
  refine ⟨fun h => ⟨etale_of_zariski h.1, h.2⟩, fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩,
    fun h => ⟨h.1.1, h.2⟩⟩
  · have : Etale (forgetToScheme.map f) := h.1
    exact (inferInstance : Smooth (forgetToScheme.map f))
  · have : Smooth (forgetToScheme.map f) := h.1
    exact ⟨(inferInstance : Flat (forgetToScheme.map f)),
      (inferInstance : LocallyOfFinitePresentation (forgetToScheme.map f))⟩

/-- A single `τ`-covering morphism is a covering family. -/
theorem singleton_mem_precoverage (τ : TopologyKind) {S' S : AffineScheme.{0}} (f : S' ⟶ S)
    (hf : covering τ f) : Presieve.singleton f ∈ precoverage τ S := by
  rw [← Presieve.ofArrows_pUnit.{0}]
  refine ⟨⟨?_, MorphismProperty.ofArrows_mem_precoverage.mpr fun _ => hf.1⟩,
    Precoverage.ofArrows_mem_finite _ _⟩
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.jointlySurjectivePrecoverage,
    Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
  exact fun x => ⟨PUnit.unit, hf.2.surj x⟩

/-- A `τ`-covering morphism generates a covering sieve of the `τ`-topology. -/
theorem generate_mem_grothendieckTopology (τ : TopologyKind) {S' S : AffineScheme.{0}}
    (f : S' ⟶ S) (hf : covering τ f) :
    Sieve.generate (Presieve.singleton f) ∈ grothendieckTopology τ S :=
  Precoverage.generate_mem_toGrothendieck (singleton_mem_precoverage τ f hf)

/-- Every covering sieve of the `τ`-topology is jointly surjective on underlying points. -/
theorem exists_mem_range_of_mem_grothendieckTopology (τ : TopologyKind) {S : AffineScheme.{0}}
    {R : Sieve S} (hR : R ∈ grothendieckTopology τ S) (x : forgetToScheme.obj S) :
    ∃ (T : AffineScheme.{0}) (g : T ⟶ S), R g ∧ x ∈ Set.range (forgetToScheme.map g) := by
  induction hR with
  | of X P hP =>
    obtain ⟨ι, Y, f, rfl⟩ := P.exists_eq_ofArrows
    have h := hP.1.1
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.jointlySurjectivePrecoverage,
      Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff] at h
    obtain ⟨i, hi⟩ := h x
    exact ⟨Y i, f i, ⟨_, 𝟙 _, f i, Presieve.ofArrows.mk i, Category.id_comp _⟩, hi⟩
  | top X => exact ⟨X, 𝟙 X, trivial, x, by simp only [CategoryTheory.Functor.map_id,
      Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.id_apply]⟩
  | pullback X S _ Y f ih =>
    obtain ⟨T, g, hg, y, hy⟩ := ih (forgetToScheme.map f x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := forgetToScheme.map f)
      (g := forgetToScheme.map g) x y hy.symm
    refine ⟨pullback f g, pullback.fst f g, ?_, ?_⟩
    · change S _
      rw [pullback.condition]
      exact S.downward_closed hg _
    · refine ⟨(PreservesPullback.iso forgetToScheme f g).inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply, PreservesPullback.iso_inv_fst]
      exact hz
  | transitive X S R _ _ ih₁ ih₂ =>
    obtain ⟨T, g, hg, y, rfl⟩ := ih₁ x
    obtain ⟨W, k, hk, z, rfl⟩ := ih₂ hg y
    exact ⟨W, k ≫ g, hk, z, by simp only [Functor.map_comp, Scheme.Hom.comp_base, TopCat.hom_comp,
        ContinuousMap.comp_apply]⟩

/-- The empty sieve covers the empty scheme (the empty family is a covering of `∅`). -/
theorem bot_mem_grothendieckTopology_emptyScheme (τ : TopologyKind) :
    (⊥ : Sieve emptyScheme) ∈ grothendieckTopology τ emptyScheme := by
  rw [← Sieve.generate_bot]
  refine Precoverage.generate_mem_toGrothendieck
    ⟨⟨fun x => ?_, MorphismProperty.bot_mem_precoverage _⟩, by simp only
        [Precoverage.mem_finite_iff, Presieve.uncurry, bot_apply, Set.ofPred_false,
        Set.finite_empty]⟩
  exact (inferInstance : IsEmpty (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{1}))).elim x

/-- The empty sieve does not cover `Spec ℤ`. -/
theorem bot_not_mem_grothendieckTopology_specInt (τ : TopologyKind) :
    (⊥ : Sieve specInt) ∉ grothendieckTopology τ specInt := fun h => by
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum ℤ) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨T, g, hg, -⟩ := exists_mem_range_of_mem_grothendieckTopology τ h x
  exact hg

/-- `forgetToScheme` preserves binary coproducts (a coproduct of affine schemes is affine). -/
instance preservesColimit_pair_forgetToScheme (S₁ S₂ : AffineScheme.{0}) :
    PreservesColimit (pair S₁ S₂) forgetToScheme := by
  let c : BinaryCofan S₁ S₂ := BinaryCofan.mk (P := AffineScheme.of (S₁.obj ⨿ S₂.obj))
    (AffineScheme.ofHom (coprod.inl : S₁.obj ⟶ S₁.obj ⨿ S₂.obj))
    (AffineScheme.ofHom (coprod.inr : S₂.obj ⟶ S₁.obj ⨿ S₂.obj))
  have hc : IsColimit (forgetToScheme.mapCocone c) :=
    (isColimitMapCoconeBinaryCofanEquiv _ _ _).symm (coprodIsCoprod S₁.obj S₂.obj)
  exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects _ hc) hc

/-- The two coprojections into `S₁ ⨿ S₂`, as a family indexed by `Bool`. -/
noncomputable def coprojections (S₁ S₂ : AffineScheme.{0}) :
    (b : Bool) → (cond b S₁ S₂ ⟶ S₁ ⨿ S₂)
  | true => coprod.inl
  | false => coprod.inr

/-- The sieve generated by `coprod.inl` and `coprod.inr` covers `S₁ ⨿ S₂` for each of the five
topologies (a covering family of two maps, none of which need be surjective). -/
theorem generate_coprojections_mem_grothendieckTopology (τ : TopologyKind)
    (S₁ S₂ : AffineScheme.{0}) :
    Sieve.generate (Presieve.ofArrows _ (coprojections S₁ S₂)) ∈
      grothendieckTopology τ (S₁ ⨿ S₂) := by
  refine Precoverage.generate_mem_toGrothendieck ⟨⟨?_, ?_⟩, Precoverage.ofArrows_mem_finite _ _⟩
  · rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.jointlySurjectivePrecoverage,
      Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    intro x
    let e := PreservesColimitPair.iso forgetToScheme S₁ S₂
    have h := (isCompl_range_inl_inr (forgetToScheme.obj S₁) (forgetToScheme.obj S₂)).sup_eq_top
    have hx : e.inv x ∈ Set.range ⇑(coprod.inl : forgetToScheme.obj S₁ ⟶ _ ⨿ forgetToScheme.obj S₂)
        ⊔ Set.range ⇑(coprod.inr : forgetToScheme.obj S₂ ⟶ forgetToScheme.obj S₁ ⨿ _) := by
      rw [h]; trivial
    have hex : x = e.hom (e.inv x) := by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl
    rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine ⟨true, y, ?_⟩
      change (forgetToScheme.map coprod.inl) y = x
      rw [hex, ← hy, ← Scheme.Hom.comp_apply, PreservesColimitPair.iso_hom, coprodComparison_inl]
    · refine ⟨false, y, ?_⟩
      change (forgetToScheme.map coprod.inr) y = x
      rw [hex, ← hy, ← Scheme.Hom.comp_apply, PreservesColimitPair.iso_hom, coprodComparison_inr]
  · rw [MorphismProperty.ofArrows_mem_precoverage]
    rintro (_ | _)
    · have : IsOpenImmersion (forgetToScheme.map (coprod.inr : S₂ ⟶ S₁ ⨿ S₂)) := by
        rw [← coprodComparison_inr]; infer_instance
      exact morphismProperty_of_isOpenImmersion τ (coprod.inr : S₂ ⟶ S₁ ⨿ S₂)
    · have : IsOpenImmersion (forgetToScheme.map (coprod.inl : S₁ ⟶ S₁ ⨿ S₂)) := by
        rw [← coprodComparison_inl]; infer_instance
      exact morphismProperty_of_isOpenImmersion τ (coprod.inl : S₁ ⟶ S₁ ⨿ S₂)

/-- The Zariski topology is coarser than the étale topology. -/
theorem grothendieckTopology_zariski_le_etale :
    (grothendieckTopology .zariski : GrothendieckTopology AffineScheme.{0}) ≤
      grothendieckTopology .etale :=
  Precoverage.toGrothendieck_monotone fun _ _ ⟨⟨h₁, h₂⟩, h₃⟩ =>
    ⟨⟨h₁, fun _ _ hg => etale_of_zariski (h₂ hg)⟩, h₃⟩

/-- A cone in `Type` over a diagram of subsingletons, with a subsingleton inhabited vertex, is
a limit cone. -/
def isLimitOfSubsingleton {J : Type*} [Category J] {F : J ⥤ Type} (c : Cone F)
    (hF : ∀ j (a b : F.obj j), a = b) (hc : ∀ a b : c.pt, a = b) (x : c.pt) : IsLimit c where
  lift _ := ↾fun _ => x
  fac _ j := by ext y; exact hF j _ _
  uniq _ _ _ := by ext y; exact hc _ _

/-- The prestack `S ↦ (S ≠ ∅ → Bool)`: a point on the empty scheme and `Bool` on every nonempty
affine scheme, with identity restriction maps between nonempty ones. -/
noncomputable def boolOfNonempty : AffineScheme.{0}ᵒᵖ ⥤ Type where
  obj S := Nonempty (forgetToScheme.obj S.unop) → Bool
  map f := ↾fun φ h => φ (h.map ⇑(forgetToScheme.map f.unop))

/-- The initial affine scheme has no points. -/
theorem isEmpty_initial : IsEmpty (forgetToScheme.obj (⊥_ AffineScheme.{0})) :=
  ⟨fun x => (inferInstance : IsEmpty (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{1}))).false
    (forgetToScheme.map (initial.to emptyScheme) x)⟩

/-- `boolOfNonempty` satisfies the first descent clause: it sends `∅` to a point. -/
theorem isTerminal_boolOfNonempty :
    Nonempty (IsTerminal (boolOfNonempty.obj (op (⊥_ AffineScheme.{0})))) := by
  have := isEmpty_initial
  exact ⟨IsTerminal.ofUniqueHom (fun _ => ↾fun _ h => isEmptyElim h.some)
    fun _ _ => by ext _; funext h; exact isEmptyElim h.some⟩

/-- `boolOfNonempty` satisfies the Čech descent clause for every covering `f` (all terms of the
Čech nerve of a surjection onto a nonempty `S` are nonempty). -/
theorem isLimit_boolOfNonempty (τ : TopologyKind) {S' S : AffineScheme.{0}} (f : S' ⟶ S)
    (hf : covering τ f) :
    Nonempty (IsLimit (boolOfNonempty.mapCone
      (Cocone.mk S (Arrow.mk f).augmentedCechNerve.hom : Cocone (Arrow.mk f).cechNerve).op)) := by
  have hne : Nonempty (forgetToScheme.obj S) →
      Nonempty (forgetToScheme.obj ((Arrow.mk f).cechNerve.obj (op (SimplexCategory.mk 0)))) :=
    fun ⟨x⟩ => by
      obtain ⟨y, -⟩ := hf.2.surj x
      exact ⟨forgetToScheme.map (WidePullback.lift f (fun _ => 𝟙 S') (by simp only [zero_add,
          Arrow.mk_hom, Category.id_comp, implies_true])) y⟩
  refine ⟨{ lift := fun s => ↾fun p h => s.π.app (op (op (SimplexCategory.mk 0))) p (hne h),
            fac := fun s j => ?_, uniq := fun s m hm => ?_ }⟩
  · ext p; funext h
    rw [← s.w (Quiver.Hom.op (Quiver.Hom.op
      (SimplexCategory.const (SimplexCategory.mk 0) j.unop.unop 0)))]
    rfl
  · ext p; funext h
    exact congrFun (ConcreteCategory.congr_hom (hm (op (op (SimplexCategory.mk 0)))) p) (hne h)

/-- `Spec ℝ` as an affine scheme. -/
noncomputable abbrev specReal : AffineScheme.{0} :=
  AffineScheme.of (AlgebraicGeometry.Spec (CommRingCat.of ℝ))

/-- `Spec ℂ` as an affine scheme. -/
noncomputable abbrev specComplex : AffineScheme.{0} :=
  AffineScheme.of (AlgebraicGeometry.Spec (CommRingCat.of ℂ))

/-- The morphism `Spec ℂ → Spec ℝ`. -/
noncomputable abbrev complexification : specComplex ⟶ specReal :=
  AffineScheme.ofHom (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))

/-- `Spec ℂ → Spec ℝ` is an étale covering. -/
theorem covering_etale_complexification : covering .etale complexification := by
  refine ⟨?_, ⟨fun x => ⟨(inferInstance : Nonempty (PrimeSpectrum ℂ)).some,
    Subsingleton.elim (α := PrimeSpectrum ℝ) _ _⟩⟩⟩
  show Etale (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have : Algebra.IsSeparable ℝ ℂ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have : Algebra.FinitePresentation ℝ ℂ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩

/-- There is no morphism `Spec ℝ → Spec ℂ`: a ring map `ℂ → ℝ` would send `i` to a square root
of `-1`. -/
theorem isEmpty_specReal_hom_specComplex : IsEmpty (specReal ⟶ specComplex) := by
  refine ⟨fun h => ?_⟩
  let φ := (AlgebraicGeometry.Spec.preimage (forgetToScheme.map h)).hom
  have h₁ : φ Complex.I * φ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (φ Complex.I)]

/-- The prestack of maps to `Spec ℝ` that lift to `Spec ℂ`, the image of
`Hom(-, Spec ℂ) → Hom(-, Spec ℝ)`. -/
noncomputable def complexImage : AffineScheme.{0}ᵒᵖ ⥤ Type where
  obj S := {g : S.unop ⟶ specReal // ∃ h : S.unop ⟶ specComplex, h ≫ complexification = g}
  map f := ↾fun g => ⟨f.unop ≫ g.1,
    g.2.elim fun h hh => ⟨f.unop ≫ h, by rw [Category.assoc, hh]⟩⟩
  map_id _ := by ext g; exact Category.id_comp _
  map_comp _ _ := by ext g; exact Category.assoc _ _ _

/-- `complexImage` satisfies the first descent clause: it sends `∅` to a point. -/
theorem isTerminal_complexImage :
    Nonempty (IsTerminal (complexImage.obj (op (⊥_ AffineScheme.{0})))) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ => ↾fun _ => ⟨initial.to _, initial.to specComplex, initial.hom_ext _ _⟩)
    fun _ _ => by ext _; exact Subtype.ext (initial.hom_ext _ _)⟩

/-- `complexImage` satisfies the product descent clause: it sends `S₁ ⨿ S₂` to a product. -/
theorem isLimit_complexImage (S₁ S₂ : AffineScheme.{0}) :
    Nonempty (IsLimit (BinaryFan.mk (complexImage.map (coprod.inl : S₁ ⟶ S₁ ⨿ S₂).op)
      (complexImage.map (coprod.inr : S₂ ⟶ S₁ ⨿ S₂).op))) := by
  refine ⟨BinaryFan.IsLimit.mk _ (fun a b => ↾fun t => ⟨coprod.desc (a t).1 (b t).1, ?_⟩)
    (fun a b => ?_) (fun a b => ?_) (fun a b m ha hb => ?_)⟩
  · obtain ⟨h₁, e₁⟩ := (a t).2
    obtain ⟨h₂, e₂⟩ := (b t).2
    exact ⟨coprod.desc h₁ h₂, by ext <;> simp only [coprod.desc_comp, e₁, e₂]⟩
  · ext t; exact Subtype.ext (coprod.inl_desc _ _)
  · ext t; exact Subtype.ext (coprod.inr_desc _ _)
  · ext t
    refine Subtype.ext (coprod.hom_ext ?_ ?_)
    · exact (congrArg Subtype.val (ConcreteCategory.congr_hom ha t)).trans
        (coprod.inl_desc (a t).1 (b t).1).symm
    · exact (congrArg Subtype.val (ConcreteCategory.congr_hom hb t)).trans
        (coprod.inr_desc (a t).1 (b t).1).symm

/-- The identity of a prestack is an étale surjection. -/
theorem isEtaleSurjection_id (Y : AffineScheme.{0}ᵒᵖ ⥤ Type) : IsEtaleSurjection (𝟙 Y) :=
  fun S y => ⟨S, 𝟙 S, covering_id .etale S, Y.map (𝟙 S).op y, rfl⟩

/-- The unique map from the prestack represented by the empty scheme to the terminal
prestack. -/
noncomputable def emptyToPoint :
    yoneda.obj emptyScheme ⟶ (Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1} where
  app _ := ↾fun _ => PUnit.unit

/-- The map from the prestack represented by `∅` to the terminal prestack is not an étale
surjection: it is surjective over `∅` only, and an étale cover of `Spec ℤ` is nonempty. -/
theorem not_isEtaleSurjection_emptyToPoint : ¬ IsEtaleSurjection emptyToPoint := by
  intro h
  obtain ⟨S', φ, ⟨-, ⟨hsurj⟩⟩, ⟨g, -⟩⟩ := h specInt PUnit.unit
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum ℤ) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨y, -⟩ := hsurj x
  exact (inferInstance : IsEmpty (AlgebraicGeometry.Spec (CommRingCat.of PUnit.{1}))).false
    ((forgetToScheme.map (g : S' ⟶ emptyScheme)).base y)

end AlgebraicGeometry.AffineScheme

namespace AlgebraicGeometry.AffineScheme

universe u

/-- Each of the four kinds built by `MorphismProperty.inverseImage` holds of a morphism `f` of
affine schemes exactly when Mathlib's property holds of the morphism of schemes underlying `f`:
flat, flat and locally of finite presentation (ppf), smooth, étale.
Catalogue: ht-def-covering-map-grothendieck-topology. -/
theorem kind_inverseImage_iff {S' S : AffineScheme.{u}} (f : S' ⟶ S) :
    (TopologyKind.flat.morphismProperty f ↔ Flat (forgetToScheme.map f)) ∧
      (TopologyKind.ppf.morphismProperty f ↔
        Flat (forgetToScheme.map f) ∧ LocallyOfFinitePresentation (forgetToScheme.map f)) ∧
      (TopologyKind.smooth.morphismProperty f ↔ Smooth (forgetToScheme.map f)) ∧
      (TopologyKind.etale.morphismProperty f ↔ Etale (forgetToScheme.map f)) :=
  ⟨MorphismProperty.inverseImage_iff @Flat forgetToScheme f,
    MorphismProperty.inverseImage_iff
      (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme) forgetToScheme f,
    MorphismProperty.inverseImage_iff @Smooth forgetToScheme f,
    MorphismProperty.inverseImage_iff @Etale forgetToScheme f⟩

/-- The morphism `Spec (ℚ × ℚ) → Spec ℚ` is flat but is not an open embedding: an open immersion
is a monomorphism, while the two projections `ℚ × ℚ → ℚ` agree on `ℚ` and differ at `(1, 0)`.
So flatness alone does not make a morphism of affine schemes an open embedding.
Catalogue: ht-def-open-embedding. -/
theorem flat_not_isOpenImmersion_fold :
    Flat (forgetToScheme.map (AffineScheme.ofHom (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))))) ∧
    ¬ IsOpenImmersion (forgetToScheme.map (AffineScheme.ofHom (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))))) := by
  refine ⟨?_, fun h => ?_⟩
  · show Flat (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · have : IsOpenImmersion
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))) := h
    have key : AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ)) =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ)) := by
      rw [← cancel_mono
          (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))),
        ← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp]
      congr 1
    have h10 := congrArg (fun g => g.hom ((1, 0) : ℚ × ℚ))
      (AlgebraicGeometry.Spec.map_injective key)
    simp only [CommRingCat.hom_ofHom, RingHom.coe_fst, RingHom.coe_snd] at h10
    exact one_ne_zero h10

/-- The morphism `Spec ℤ[1/2] → Spec ℤ` is an open embedding that is not an isomorphism: an
inverse would give a ring map `ℤ[1/2] → ℤ`, making `2` a unit of `ℤ`.
Catalogue: ht-def-open-embedding. -/
theorem isOpenImmersion_not_isIso_localizationAway_two :
    IsOpenImmersion (forgetToScheme.map (AffineScheme.ofHom (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))))) ∧
    ¬ IsIso (forgetToScheme.map (AffineScheme.ofHom (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))))) := by
  refine ⟨(inferInstance : IsOpenImmersion (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ)))))), fun h => ?_⟩
  have : IsIso (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))) := h
  let ψ := (AlgebraicGeometry.Spec.preimage (inv (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))))).hom
  have h1 := congrArg ψ
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ))
  rw [map_mul, map_one, map_ofNat (algebraMap ℤ (Localization.Away (2 : ℤ))) 2,
    map_ofNat] at h1
  have h2 : (2 : ℤ) * ψ (IsLocalization.Away.invSelf (2 : ℤ)) = 1 := h1
  omega

end AlgebraicGeometry.AffineScheme
