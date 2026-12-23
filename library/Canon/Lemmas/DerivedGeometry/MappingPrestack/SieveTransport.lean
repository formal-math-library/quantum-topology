import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Transporting restriction along trivial fibrations

Restriction of maps into a left fibration to a simplicial subset stays a trivial fibration when
the subset is pulled back along a trivial fibration.  For a left fibration `p : X ⟶ B` the arrows
out of a point of `X` map by a trivial fibration to the arrows out of its image, so descent from
the points may be tested on arrows in the base.

## Main results

* `InfinityCat.LeftLocalization.restricts_preimage_of_rlp`: pullback along a trivial fibration.
* `InfinityCat.LeftLocalization.rlp_sliceMap`: slices of a left fibration are those of the base.
* `InfinityCat.LeftLocalization.restricts_of_slices`: it is enough to test on slices of the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B X E E' : SSet.{u}} {W : Over B}

/-- The inclusion of a simplicial subset of a simplicial set over `B`, over `B`. -/
abbrev subι (p : X ⟶ B) (R : X.Subcomplex) : sub p R ⟶ Over.mk p :=
  Over.homMk R.ι rfl

/-- Restriction from the largest simplicial subset is restriction from the whole. -/
theorem restricts_subInclusion_top_iff (p : X ⟶ B) (R : X.Subcomplex) :
    Restricts (subInclusion p (le_top : R ≤ ⊤)) W ↔ Restricts (subι p R) W := by
  let e : Arrow.mk (subInclusion p (le_top : R ≤ ⊤)) ≅ Arrow.mk (subι p R) :=
    Arrow.isoMk (Iso.refl _) (Over.isoMk (SSet.Subcomplex.topIso X) rfl) (by ext1; rfl)
  exact ⟨Restricts.of_arrowIso e, Restricts.of_arrowIso e.symm⟩

/-- A trivial fibration has a section and a deformation onto it along the fibres. -/
theorem exists_deformation_of_rlp {φ : E' ⟶ E}
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) :
    ∃ (σ : E ⟶ E') (H : E' ⊗ Δ[1] ⟶ E'), σ ≫ φ = 𝟙 E ∧ SSet.ι₀ ≫ H = 𝟙 E' ∧
      SSet.ι₁ ≫ H = φ ≫ σ ∧ H ≫ φ = fst _ _ ≫ φ := by
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hφ ((⊥ : E.Subcomplex).ι)
    (default : ((⊥ : E.Subcomplex) : SSet.{u}) ⟶ E') (𝟙 E) (Subsingleton.elim _ _)
  have : Mono ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E') :=
    (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x y e ↦
      Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  obtain ⟨L, hL, hLφ⟩ := exists_lift_of_rlp_mono hφ
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ E')
    (HigherCat.boundaryOneTensorDesc (𝟙 E') (φ ≫ σ)) (snd _ _ ≫ φ) (by
      rw [HigherCat.boundary_ι_whiskerRight_comp]
      ext n s
      change φ.app n (if _ then s.2 else σ.app n (φ.app n s.2)) = if _ then φ.app n s.2 else
        φ.app n s.2
      rw [ite_self]
      split
      · rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) (φ.app n s.2))
  obtain ⟨h₀, h₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hL
  refine ⟨σ, (β_ E' Δ[1]).hom ≫ L, hσ, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ h₀
    rw [← Category.assoc]
    rfl
  · refine Eq.trans ?_ h₁
    rw [← Category.assoc]
    rfl
  · rw [Category.assoc, hLφ, ← Category.assoc, braiding_hom_snd]

/-- **Pullback along a trivial fibration.** If restriction to a simplicial subset `R` is a trivial
fibration on maps into a left fibration, so is restriction to its preimage under a trivial
fibration. -/
theorem restricts_preimage_of_rlp (p : E ⟶ B) (φ : E' ⟶ E)
    (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (R : E.Subcomplex)
    (hW : SSet.leftFibrations W.hom) (h : Restricts (subι p R) W) :
    Restricts (subι (φ ≫ p) (R.preimage φ)) W := by
  obtain ⟨σ, H, hσ, h₀, h₁, hH⟩ := exists_deformation_of_rlp hφ
  let R' := R.preimage φ
  have hrσ : SSet.Subcomplex.range (R.ι ≫ σ) ≤ R' := by
    rintro m _ ⟨x, rfl⟩
    change φ.app m (σ.app m x.1) ∈ R.obj m
    exact Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ m) x.1) x.2
  let σR : (R : SSet.{u}) ⟶ (R' : SSet.{u}) := SSet.Subcomplex.lift (R.ι ≫ σ) hrσ
  have hσR : σR ≫ R'.ι = R.ι ≫ σ := SSet.Subcomplex.lift_ι _ _
  have hrH : SSet.Subcomplex.range ((R'.ι ▷ Δ[1]) ≫ H) ≤ R' := by
    rintro m _ ⟨z, rfl⟩
    change φ.app m (H.app m ((R'.ι ▷ Δ[1]).app m z)) ∈ R.obj m
    exact Set.mem_of_eq_of_mem
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH m) ((R'.ι ▷ Δ[1]).app m z)) z.1.2
  let HR : (R' : SSet.{u}) ⊗ Δ[1] ⟶ (R' : SSet.{u}) := SSet.Subcomplex.lift _ hrH
  have hσp : σ ≫ φ ≫ p = p := by rw [← Category.assoc, hσ, Category.id_comp]
  have hσRp : σR ≫ R'.ι ≫ φ ≫ p = R.ι ≫ p := by
    rw [reassoc_of% hσR, hσp]
  have w₁ : HigherCat.IsWeakEquivalence (mapOver.precomp σ hσp W.hom) :=
    isWeakEquivalence_precomp_of_deformation W.hom σ hσp φ rfl hσ H h₀ h₁
      (by rw [← Category.assoc, hH, Category.assoc])
  have w₂ : HigherCat.IsWeakEquivalence (mapOver.precomp σR hσRp W.hom) := by
    refine isWeakEquivalence_precomp_of_deformation W.hom σR hσRp (R.fromPreimage φ)
      (SSet.Subcomplex.fromPreimage_ι_assoc R φ p) ?_ HR ?_ ?_ ?_
    · rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.fromPreimage_ι, reassoc_of% hσR, hσ,
        Category.id_comp, Category.comp_id]
    · rw [← cancel_mono R'.ι, Category.assoc, SSet.Subcomplex.lift_ι, SSet.ι₀_comp_assoc, h₀,
        Category.comp_id, Category.id_comp]
    · rw [← cancel_mono R'.ι, Category.assoc, SSet.Subcomplex.lift_ι, SSet.ι₁_comp_assoc, h₁,
        Category.assoc, hσR, SSet.Subcomplex.fromPreimage_ι_assoc]
    · rw [reassoc_of% (SSet.Subcomplex.lift_ι _ hrH), ← Category.assoc H, hH]
      simp only [Category.assoc, whiskerRight_fst_assoc]
  have : Fibration (restr (subι (φ ≫ p) R') W) := hW.fibration_precomp R'.ι rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := restr (subι (φ ≫ p) R') W) ?_
  have hR : HigherCat.IsWeakEquivalence (restr (subι p R) W) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
      h i (MorphismProperty.monomorphisms.infer_property i)
  refine HigherCat.IsWeakEquivalence.of_comp_right w₂ ?_
  have e : mapOver.precomp R'.ι rfl W.hom ≫ mapOver.precomp σR hσRp W.hom =
      mapOver.precomp σ hσp W.hom ≫ mapOver.precomp R.ι rfl W.hom := by
    rw [precomp_comp, precomp_comp]
    congr 1
  change HigherCat.IsWeakEquivalence (mapOver.precomp R'.ι rfl W.hom ≫ _)
  rw [e]
  exact w₁.comp hR

/-- The arrows of `S` out of the point `s`. -/
abbrev slice {S : SSet.{u}} (s : S _⦋0⦌) : SSet.{u} :=
  pullback (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (arrowSource S)

/-- The end of an arrow out of a point. -/
abbrev sliceEnd {S : SSet.{u}} (s : S _⦋0⦌) : slice s ⟶ S :=
  pullback.snd _ _ ≫ arrowTarget S

/-- Taking the image of an arrow commutes with its ends. -/
theorem map_evalAt {S : SSet.{u}} (p : X ⟶ S) (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (ihom (Δ[1] : SSet.{u})).map p ≫ SSet.evalAt S i = SSet.evalAt X i ≫ p := by
  rw [SSet.evalAt, SSet.evalAt, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    ← Category.assoc (lift (SSet.const i) (𝟙 _)), lift_whiskerLeft, comp_lift, SSet.comp_const,
    Category.comp_id, Category.id_comp]

/-- The map on arrows out of a point induced by a map `p`. -/
def sliceMap (p : X ⟶ B) (x : X _⦋0⦌) : slice x ⟶ slice (p.app _ x) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{u})).map p) (by
    rw [Category.assoc, InfinityCat.mappingFibration.map_arrowSource, ← pullback.condition_assoc,
      SSet.const_comp])

/-- The map on arrows out of a point commutes with their ends. -/
theorem sliceMap_sliceEnd (p : X ⟶ B) (x : X _⦋0⦌) :
    sliceMap p x ≫ sliceEnd (p.app _ x) = sliceEnd x ≫ p := by
  rw [sliceMap, pullback.lift_snd_assoc, Category.assoc, InfinityCat.mappingFibration.map_arrowTarget,
    Category.assoc]

/-- **Slices of a left fibration.** For a left fibration `p` the arrows out of a point map to the
arrows out of its image by a trivial fibration. -/
theorem rlp_sliceMap {p : X ⟶ B} (hp : SSet.leftFibrations p) (x : X _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sliceMap p x) := by
  intro P Q a ha
  have : Mono a := ha
  refine ⟨fun {f g} sq ↦ ?_⟩
  let F : Δ[1] ⊗ P ⟶ X := MonoidalClosed.uncurry (f ≫ pullback.snd _ _)
  let G : Δ[1] ⊗ Q ⟶ B := MonoidalClosed.uncurry (g ≫ pullback.snd _ _)
  have hFG : F ≫ p = (Δ[1] ◁ a) ≫ G := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
    refine congrArg MonoidalClosed.uncurry ?_
    rw [← Category.assoc a g, ← sq.w, Category.assoc f (sliceMap p x), sliceMap, pullback.lift_snd,
      Category.assoc]
  have hend : ∀ {Z S : SSet.{u}} {s : S _⦋0⦌} (h : Z ⟶ slice s),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫
        MonoidalClosed.uncurry (h ≫ pullback.snd _ _) = SSet.const s := fun {Z S s} h ↦ by
    have e : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫
        MonoidalClosed.uncurry (h ≫ pullback.snd _ _) =
          (h ≫ pullback.snd _ _) ≫ arrowSource S := by
      dsimp only [arrowSource, SSet.evalAt]
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp,
        comp_lift_assoc, SSet.comp_const, Category.comp_id]
    rw [e, Category.assoc, ← pullback.condition, SSet.comp_const, SSet.comp_const]
  have hι : ∀ Z : SSet.{u}, (SSet.ι₀ : Z ⟶ Z ⊗ Δ[1]) ≫ (β_ Z Δ[1]).hom =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := fun Z ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  obtain ⟨L, hLp, hLa, hL₀⟩ := hp.exists_homotopy_lift a ((β_ Q Δ[1]).hom ≫ G)
    ((β_ P Δ[1]).hom ≫ F) (SSet.const x)
    (by rw [Category.assoc, hFG, BraidedCategory.braiding_naturality_left_assoc])
    (by rw [reassoc_of% (hι Q), hend g, SSet.const_comp])
    (by rw [reassoc_of% (hι P), hend f, SSet.comp_const])
  let L' : Δ[1] ⊗ Q ⟶ X := (β_ Δ[1] Q).hom ≫ L
  have hL₀' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Q) ≫ L' = SSet.const x := by
    rw [← hι Q, Category.assoc, SymmetricCategory.symmetry_assoc, hL₀]
  let l : Q ⟶ slice x := pullback.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (MonoidalClosed.curry L') (by
      dsimp only [arrowSource, SSet.evalAt]
      rw [SSet.comp_const, comp_lift_assoc, SSet.comp_const,
        Category.comp_id, ← hL₀']
      conv_lhs => rw [← MonoidalClosed.uncurry_curry L']
      rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp])
  refine ⟨⟨⟨l, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_,
    pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩⟩⟩
  · rw [Category.assoc, pullback.lift_snd, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_eq_iff]
    change (Δ[1] ◁ a) ≫ (β_ Δ[1] Q).hom ≫ L = F
    rw [BraidedCategory.braiding_naturality_right_assoc, hLa, SymmetricCategory.symmetry_assoc]
  · rw [Category.assoc, sliceMap, pullback.lift_snd, pullback.lift_snd_assoc,
      ← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_eq_iff]
    change ((β_ Δ[1] Q).hom ≫ L) ≫ p = G
    rw [Category.assoc, hLp, SymmetricCategory.symmetry_assoc]

/-- Restriction along a map over `X` into a base change is restriction over `B`. -/
theorem restricts_over_pullback_iff {p : X ⟶ B} {S T : Over X} (j : S ⟶ T) :
    Restricts j (Over.mk (pullback.snd W.hom p)) ↔ Restricts ((Over.map p).map j) W := by
  let sq : IsPullback (pullback.fst W.hom p) (pullback.snd W.hom p) W.hom p :=
    IsPullback.of_hasPullback _ _
  have e := mapOverIsoOfIsPullback_precomp sq j.left (Over.w j)
  have e' : Arrow.mk (restr j (Over.mk (pullback.snd W.hom p))) ≅
      Arrow.mk (restr ((Over.map p).map j) W) :=
    Arrow.isoMk (mapOverIsoOfIsPullback sq T.hom) (mapOverIsoOfIsPullback sq S.hom) e.symm
  exact ⟨fun h _ _ a ha ↦ (HasLiftingProperty.iff_of_arrow_iso_right a e').1 (h a ha),
    fun h _ _ a ha ↦ (HasLiftingProperty.iff_of_arrow_iso_right a e').2 (h a ha)⟩

/-- **Descent from the slices of the base.** For a left fibration `p : X ⟶ B` over a
quasicategory, restriction to a simplicial subset `R` of `X` is a trivial fibration on maps over
`B` into a left fibration `W` when, for every point `x`, the arrows into `R` out of `x` are the
preimage of a simplicial subset of the arrows out of `p x` to which restriction is one. -/
theorem restricts_of_slices [SSet.Quasicategory B] {p : X ⟶ B} (hp : SSet.leftFibrations p)
    (R : X.Subcomplex) (hW : SSet.leftFibrations W.hom)
    (h : ∀ x : X _⦋0⦌, ∃ R₀ : (slice (p.app _ x)).Subcomplex,
      R₀.preimage (sliceMap p x) = R.preimage (sliceEnd x) ∧
        Restricts (subι (sliceEnd (p.app _ x)) R₀) W) :
    Restricts (subι p R) W := by
  have := hp.innerFibration
  have : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration p
  let W' : Over X := Over.mk (pullback.snd W.hom p)
  have hW' : SSet.leftFibrations W'.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom p) hW
  have key := restricts_ι_of_points (W := W') R hW' fun x ↦ by
    obtain ⟨R₀, hR₀, hR⟩ := h x
    refine (restricts_subInclusion_top_iff (sliceEnd x) (R.preimage (sliceEnd x))).2 ?_
    rw [restricts_over_pullback_iff, ← hR₀]
    have h' := restricts_preimage_of_rlp (sliceEnd (p.app _ x)) (sliceMap p x)
      (rlp_sliceMap hp x) R₀ hW hR
    refine Restricts.of_arrowIso ?_ h'
    refine Arrow.isoMk (Over.isoMk (Iso.refl _) ?_) (Over.isoMk (Iso.refl _) ?_) (by ext1; simp)
    · exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans
        (congrArg ((R₀.preimage (sliceMap p x)).ι ≫ ·) (sliceMap_sliceEnd p x).symm))
    · exact (Category.id_comp _).trans (sliceMap_sliceEnd p x).symm
  rw [restricts_over_pullback_iff] at key
  exact Restricts.of_arrowIso (Arrow.isoMk (Iso.refl _)
    (Over.isoMk (Iso.refl _) (by simp)) (by ext1; simp)) key

end InfinityCat.LeftLocalization
