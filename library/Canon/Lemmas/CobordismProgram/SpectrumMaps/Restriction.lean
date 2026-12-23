import Canon.Lemmas.CobordismProgram.SpectrumMaps.Family
import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Restriction of spaces of maps of spectra along monomorphisms

Maps into the space of maps of spectra are families of coherent maps.  Restriction along a
monomorphism of spectra is a Kan fibration when the target has Kan levels, and it lifts against
every monomorphism when that map is moreover a weak equivalence at every level.  In particular the
spaces of maps into a spectrum with Kan levels are Kan complexes.

## Main definitions

* `CobordismProgram.CoherentSpectrumMap.homEquiv`: maps into the space of maps are families.
* `CobordismProgram.coherentMapsSpace.restriction`: restriction along a map of the sources.
* `CobordismProgram.coherentMapsSpace.restrictionNat`: restriction, natural in the target.

## Main statements

* `CobordismProgram.coherentMapsSpace.fibration_restriction`
* `CobordismProgram.coherentMapsSpace.isWeakEquivalence_restriction_of_mono`
* `CobordismProgram.coherentMapsSpace.kanComplex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram

namespace CoherentSpectrumMap

variable {E E' E'' F : SSet.Spectrum.{u}} {K L : SSet.{u}}

/-- Families are equal when they agree on simplices. -/
theorem ext_apply {f g : CoherentSpectrumMap E F K}
    (happ : ∀ n k (x : (E.X n).obj k) (κ : K.obj k),
      (f.app n).app k (x, κ) = (g.app n).app k (x, κ))
    (hhom : ∀ n k (x : (E.X n).obj k) (κ : K.obj k) e h,
      (f.homotopy n).app k (((x, κ), e), h) = (g.homotopy n).app k (((x, κ), e), h)) :
    f = g := by
  refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
  · ext k ⟨x, κ⟩
    exact happ n k x κ
  · ext k ⟨⟨⟨x, κ⟩, e⟩, h⟩
    exact hhom n k x κ e h

/-- Restriction along a composite of parameters. -/
theorem precomp_precomp {K' K'' : SSet.{u}} (g : K' ⟶ K) (g' : K'' ⟶ K')
    (f : CoherentSpectrumMap E F K) : (f.precomp g).precomp g' = f.precomp (g' ≫ g) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- Restriction along the identity of a spectrum. -/
theorem source_id (f : CoherentSpectrumMap E F K) : source (𝟙 E) f = f :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- Restriction along a composite of maps of spectra. -/
theorem source_comp (g : E ⟶ E') (g' : E' ⟶ E'') (f : CoherentSpectrumMap E'' F K) :
    source (g ≫ g') f = source g (source g' f) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- A family given by its members over the simplices of the parameters, naturally. -/
noncomputable def ofMembers (member : ∀ k, L.obj k → CoherentSpectrumMap E F
      (SSet.stdSimplex.obj k.unop))
    (hnat : ∀ {k l} (θ : k ⟶ l) (κ : L.obj k),
      member l (L.map θ κ) = (member k κ).precomp (SSet.stdSimplex.map θ.unop)) :
    CoherentSpectrumMap E F L :=
  ofApply
    (fun n =>
      { app := fun k => ↾fun p => ((member k p.2).app n).app k (p.1, genericSimplex k)
        naturality := fun k l θ => by
          ext ⟨x, κ⟩
          exact (congrArg (fun f => (CoherentSpectrumMap.app f n).app l
              ((E.X n).map θ x, genericSimplex l)) (hnat θ κ)).trans
            (NatTrans.naturality_apply ((member k κ).app n) θ
              ((x, genericSimplex k) : (E.X n ⊗ SSet.stdSimplex.obj k.unop).obj k)) })
    (fun n =>
      { app := fun k => ↾fun p => ((member k p.1.1.2).homotopy n).app k
          (((p.1.1.1, genericSimplex k), p.1.2), p.2)
        naturality := fun k l θ => by
          ext ⟨⟨⟨x, κ⟩, e⟩, h⟩
          exact (congrArg (fun f => (CoherentSpectrumMap.homotopy f n).app l
              ((((E.X n).map θ x, genericSimplex l), (Δ[1] : SSet.{u}).map θ e),
                (Δ[1] : SSet.{u}).map θ h)) (hnat θ κ)).trans
            (NatTrans.naturality_apply ((member k κ).homotopy n) θ
              ((((x, genericSimplex k), e), h) :
                (((E.X n ⊗ SSet.stdSimplex.obj k.unop) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k)) })
    (fun n k κ => app_base_apply (member k κ) n k _)
    (fun n k x κ e => homotopy_zero_apply (member k κ) n k x _ e)
    (fun n k x κ e => homotopy_one_apply (member k κ) n k x _ e)
    (fun n k κ e h => homotopy_base_apply (member k κ) n k _ e h)
    fun n k x κ _ h he => homotopy_boundary_apply (member k κ) n k x _ he h

/-- The map into the space of maps of a family. -/
noncomputable def toMap (c : CoherentSpectrumMap E F L) : L ⟶ coherentMapsSpace E F where
  app k := ↾fun κ => c.precomp (SSet.yonedaEquiv.symm κ)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun κ => ?_
    have h : (SSet.yonedaEquiv (n := l.unop)).symm (L.map θ κ) =
        SSet.stdSimplex.map θ.unop ≫ (SSet.yonedaEquiv (n := k.unop)).symm κ :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop κ).symm
    change c.precomp ((SSet.yonedaEquiv (n := l.unop)).symm (L.map θ κ)) =
      (c.precomp ((SSet.yonedaEquiv (n := k.unop)).symm κ)).precomp (SSet.stdSimplex.map θ.unop)
    rw [h, precomp_precomp]

/-- The member of a map into the space of maps at a simplex of the parameters. -/
abbrev member (φ : L ⟶ coherentMapsSpace E F) (k : SimplexCategoryᵒᵖ) (κ : L.obj k) :
    CoherentSpectrumMap E F (SSet.stdSimplex.obj k.unop) :=
  φ.app k κ

/-- The members of a map are natural. -/
theorem member_map (φ : L ⟶ coherentMapsSpace E F) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (κ : L.obj k) :
    member φ l (L.map θ κ) = (member φ k κ).precomp (SSet.stdSimplex.map θ.unop) :=
  NatTrans.naturality_apply φ θ κ

/-- The family of a map into the space of maps. -/
noncomputable def toFamily (φ : L ⟶ coherentMapsSpace E F) : CoherentSpectrumMap E F L :=
  ofMembers (member φ) (member_map φ)

/-- The map of the family of a map is the map. -/
theorem toMap_toFamily (φ : L ⟶ coherentMapsSpace E F) : toMap (toFamily φ) = φ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  refine ext_apply (g := member φ k κ) (fun n l x s => ?_) fun n l x s e h => ?_
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    exact (congrArg (fun f => (CoherentSpectrumMap.app f n).app l (x, genericSimplex l))
      (member_map φ s.op κ)).trans
        (congrArg (fun t => ((member φ k κ).app n).app l (x, t))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s)))
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
    exact (congrArg (fun f => (CoherentSpectrumMap.homotopy f n).app l
        (((x, genericSimplex l), e), h)) (member_map φ s.op κ)).trans
        (congrArg (fun t => ((member φ k κ).homotopy n).app l (((x, t), e), h))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s)))

/-- The family of the map of a family is the family. -/
theorem toFamily_toMap (c : CoherentSpectrumMap E F L) : toFamily (toMap c) = c :=
  ext_apply (fun n k x κ => congrArg (fun t => (c.app n).app k (x, t))
      (SSet.yonedaEquiv.apply_symm_apply κ))
    fun n k x κ e h => congrArg (fun t => (c.homotopy n).app k (((x, t), e), h))
      (SSet.yonedaEquiv.apply_symm_apply κ)

/-- **Maps into the space of maps are the families of coherent maps.** -/
noncomputable def homEquiv :
    (L ⟶ coherentMapsSpace E F) ≃ CoherentSpectrumMap E F L :=
  ⟨toFamily, toMap, toMap_toFamily, toFamily_toMap⟩

/-- The family of a composite is the restricted family. -/
theorem homEquiv_comp (ψ : K ⟶ L) (φ : L ⟶ coherentMapsSpace E F) :
    homEquiv (ψ ≫ φ) = (homEquiv φ).precomp ψ :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

end CoherentSpectrumMap

open CoherentSpectrumMap

namespace coherentMapsSpace

variable {E E' E'' : SSet.Spectrum.{u}}

/-- Restriction of the space of maps along a map of the sources. -/
noncomputable def restriction (g : E ⟶ E') (F : SSet.Spectrum.{u}) :
    coherentMapsSpace E' F ⟶ coherentMapsSpace E F where
  app _ := ↾source g
  naturality _ _ _ := by
    ext c
    exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- Restriction along the identity is the identity. -/
theorem restriction_id (E F : SSet.Spectrum.{u}) : restriction (𝟙 E) F = 𝟙 _ := by
  ext k c
  exact source_id c

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restriction_comp (g : E ⟶ E') (g' : E' ⟶ E'') (F : SSet.Spectrum.{u}) :
    restriction (g ≫ g') F = restriction g' F ≫ restriction g F := by
  ext k c
  exact source_comp g g' c

/-- Restriction commutes with composition of the target. -/
theorem restriction_map (g : E ⟶ E') {F F' : SSet.Spectrum.{u}} (h : F ⟶ F') :
    restriction g F ≫ coherentMapsSpace.map E h =
      coherentMapsSpace.map E' h ≫ restriction g F' := by
  ext k c
  exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- Restriction along a map of sources, natural in the target. -/
noncomputable def restrictionNat (g : E ⟶ E') :
    coherentMapsFunctor E' ⟶ coherentMapsFunctor E where
  app F := restriction g F
  naturality _ _ h := (restriction_map g h).symm

/-- The family of a restricted map. -/
theorem homEquiv_restriction (g : E ⟶ E') {F : SSet.Spectrum.{u}} {L : SSet.{u}}
    (φ : L ⟶ coherentMapsSpace E' F) :
    homEquiv (φ ≫ restriction g F) = source g (homEquiv φ) :=
  ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

variable (g : E ⟶ E') (hg : ∀ n, Mono (g.app n)) {F : SSet.Spectrum.{u}}
  (hF : ∀ n, SSet.KanComplex (F.X n))

include hg hF in
/-- Restriction along a monomorphism lifts against a monomorphism when one of the two is a weak
equivalence. -/
theorem hasLiftingProperty_restriction {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (h : (∀ n, IsWeakEquivalence (g.app n)) ∨ IsWeakEquivalence j) :
    HasLiftingProperty j (restriction g F) where
  sq_hasLift {top bottom} sq := by
    have hab : source g (homEquiv top) = (homEquiv bottom).precomp j := by
      rw [← homEquiv_restriction, ← homEquiv_comp, sq.w]
    obtain ⟨c, hc, hc'⟩ :=
      CoherentSpectrumMap.exists_extension g j (homEquiv bottom) (homEquiv top) hg hab h hF
    refine CommSq.HasLift.mk' ⟨homEquiv.symm c, homEquiv.injective ?_, homEquiv.injective ?_⟩
    · rw [homEquiv_comp, Equiv.apply_symm_apply, hc']
    · rw [homEquiv_restriction, Equiv.apply_symm_apply, hc]

/-- A horn inclusion is a weak equivalence. -/
theorem isWeakEquivalence_horn_ι {n : ℕ} (i : Fin (n + 2)) :
    IsWeakEquivalence (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι := fun W _ =>
  HomotopyClass.precomp_bijective_of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i) W

include hg hF in
/-- Restriction along a monomorphism is a Kan fibration. -/
theorem fibration_restriction : Fibration (restriction g F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact hasLiftingProperty_restriction g hg hF _ (Or.inr (isWeakEquivalence_horn_ι i))

include hg hF in
/-- Restriction along a monomorphism that is a weak equivalence at every level is a weak
equivalence. -/
theorem isWeakEquivalence_restriction_of_mono (hwe : ∀ n, IsWeakEquivalence (g.app n)) :
    IsWeakEquivalence (restriction g F) :=
  isWeakEquivalence_of_rlp_monomorphisms fun _ _ j hj => by
    have : Mono j := hj
    exact hasLiftingProperty_restriction g hg hF j (Or.inl hwe)

/-- The spectrum with a point at every level. -/
noncomputable def pointSpectrum : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (fun _ => 𝟙_ _) (fun _ => 𝟙 _) (fun _ => toUnit _)
    (fun _ => toUnit_unique _ _) fun _ => toUnit_unique _ _

/-- The base points as a map of spectra. -/
noncomputable def fromPoint (E : SSet.Spectrum.{u}) : pointSpectrum ⟶ E :=
  SSet.Spectrum.Hom.mk E.base (fun _ => Category.id_comp _) fun n => (E.σ_base n).symm

/-- A family out of the point is unique. -/
theorem pointFamily_unique {L : SSet.{u}} (a b : CoherentSpectrumMap pointSpectrum F L) :
    a = b :=
  ext_apply (fun n k _ κ => (app_base_apply a n k κ).trans (app_base_apply b n k κ).symm)
    fun n k _ κ e h =>
      (homotopy_base_apply a n k κ e h).trans (homotopy_base_apply b n k κ e h).symm

/-- The constant family out of the point. -/
noncomputable def pointFamily (F : SSet.Spectrum.{u}) (L : SSet.{u}) :
    CoherentSpectrumMap pointSpectrum F L :=
  ofApply (fun n => toUnit _ ≫ F.base n) (fun n => toUnit _ ≫ F.base (n + 1))
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun n k _ _ e => (σ_base_apply F n k e).symm)
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ => rfl

include hF in
/-- **The space of maps into a spectrum with Kan levels is a Kan complex.** -/
theorem kanComplex (E : SSet.Spectrum.{u}) : SSet.KanComplex (coherentMapsSpace E F) := by
  refine (isFibrant_iff _).2 ?_
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {top bottom} sq => ?_⟩
  have hp : ∀ m, Mono ((fromPoint E).app m) := fun m =>
    SplitMono.mono ⟨toUnit _, toUnit_unique _ _⟩
  obtain ⟨c, -, hc⟩ := CoherentSpectrumMap.exists_extension (fromPoint E)
    (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (pointFamily F _) (homEquiv top) hp
    (pointFamily_unique _ _) (Or.inr (isWeakEquivalence_horn_ι i)) hF
  exact CommSq.HasLift.mk' ⟨homEquiv.symm c,
    homEquiv.injective (by rw [homEquiv_comp, Equiv.apply_symm_apply, hc]),
    Limits.terminal.hom_ext _ _⟩

end coherentMapsSpace

end CobordismProgram
