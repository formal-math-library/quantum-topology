import Canon.Bridge.Proofs.InfinityCat.Filtered.ElementsSmall
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointTotals
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.Filtered.CylinderSolvable
import Canon.Lemmas.InfinityCat.Filtered.FunctorCommaColimit
import Canon.Lemmas.InfinityCat.Representability.SquareExtension

/-!
# The points of a filtered colimit of spaces

Let `h` be a colimit cocone with apex `a` in the spaces on a small filtered `K`.  The points over
the stages form a left fibration over `K` whose fibres have their spaces as colimits of constant
diagrams at the point, so together they make a colimit cocone of the constant diagram at the point
with apex `a`; hence their total is weakly equivalent to the points of `a`.  As `K` is weakly
contractible, the points over the start of the cylinder of `h` carry all the points over the
cylinder up to weak equivalence.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3.

## Main results

* `InfinityCat.isWeakEquivalence_pullback_fst_comma_of_isColimitCocone`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

/-- In the spaces, the points over the stages of a small filtered colimit cocone account up to
weak equivalence for those over the whole cocone. -/
theorem isWeakEquivalence_pullback_fst_comma_of_isColimitCocone {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) (hf : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K)
    (h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (a : kanComplexNerve.{u} _⦋0⦌)
    (hh : IsColimitCocone h a) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) h ≫
        snd _ _) (ι₀ : K ⟶ K ⊗ Δ[1])) := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  let pt := kanComplexNerve.point.{u}
  let pt₀ : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} := SSet.const pt
  let z := comma.toProd pt₀ h ≫ snd _ _
  let j := pullback.fst z (ι₀ : K ⟶ K ⊗ Δ[1])
  let p := pullback.snd z (ι₀ : K ⟶ K ⊗ Δ[1])
  have hjp : j ≫ z = p ≫ ι₀ := pullback.condition
  have hz : leftFibrations z := leftFibrations_comma_const_snd pt h
  have hp : leftFibrations p := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback z ι₀) hz
  let τ := commaCylinder j
  have hτ₀ : ι₀ ≫ τ = SSet.const pt := by
    rw [ι₀_commaCylinder]
    simp only [pt₀, comp_const]
  have hτ₁ : ι₁ ≫ τ = p ≫ ι₀ ≫ h := by
    rw [ι₁_commaCylinder, ← reassoc_of% hjp]
    simp only [z, Category.assoc]
  have : ∀ m, Small.{u} ((pullback z (ι₀ : K ⟶ K ⊗ Δ[1])).obj m) := fun m => by
    have : ∀ m, Small.{u} ((K ⊗ Δ[1] : SSet.{u + 1}).obj m) := fun m => by
      have : Small.{u} ((Δ[1] : SSet.{u + 1}).obj m) := small_map stdSimplex.objEquiv
      exact small_prod (α := K.obj m) (β := (Δ[1] : SSet.{u + 1}).obj m)
    have : Mono (ι₀ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst K)
    have := (hasSmallSimplices_simplicialNerve.{u} _).small_comma pt h m
    exact small_of_injective ((mono_iff_injective (j.app m)).1 inferInstance)
  -- the points over the end are those of `a`, as `K` is contractible
  let e := pullback.fst z (ι₁ : K ⟶ K ⊗ Δ[1])
  let g := pullback.snd z (ι₁ : K ⟶ K ⊗ Δ[1])
  have heg : e ≫ z = g ≫ ι₁ := pullback.condition
  have he₁ : ι₁ ≫ commaCylinder e = SSet.const a := by
    rw [ι₁_commaCylinder]
    rw [← Category.assoc (comma.toProd pt₀ h), reassoc_of% heg, hh.1, comp_const]
  obtain ⟨κ, hκ⟩ := MapSpace.exists_family_eq (a := pt) (b := a) (commaCylinder e)
    (by rw [ι₀_commaCylinder]; simp only [pt₀, comp_const]) he₁
  have hκw : HigherCat.IsWeakEquivalence κ := by
    let M := SSet.mapSpace kanComplexNerve.{u} pt a
    obtain ⟨f, hfc, hfe⟩ := exists_commaCylinder_eq (p := pt₀) (q := h)
      (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from (M ⊗ K)) (snd M K ≫ ι₁))
      (fst M K ▷ Δ[1] ≫ mapSpaceEval kanComplexNerve.{u} pt a)
      (by rw [SSet.ι₀_comp_assoc, MapSpace.ι₀_eval]; simp only [pt₀, comp_const])
      (by rw [SSet.ι₁_comp_assoc, MapSpace.ι₁_eval, lift_snd_assoc, Category.assoc, hh.1,
        comp_const, comp_const])
    have hfz : f ≫ z = snd M K ≫ ι₁ := by
      rw [reassoc_of% hfe, lift_snd]
    let ω : pullback z (ι₁ : K ⟶ K ⊗ Δ[1]) ⟶ M ⊗ K := CartesianMonoidalCategory.lift κ g
    let η : M ⊗ K ⟶ pullback z (ι₁ : K ⟶ K ⊗ Δ[1]) := pullback.lift f (snd M K) hfz
    have : IsIso ω := by
      refine ⟨η, ?_, CartesianMonoidalCategory.hom_ext _ _ (MapSpace.family_injective ?_) ?_⟩
      · refine pullback.hom_ext (comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)) ?_
        · rw [Category.assoc, pullback.lift_fst, commaCylinder_comp, hfc,
            ← comp_whiskerRight_assoc, lift_fst, Category.id_comp]
          exact hκ
        · simp only [η, Category.assoc, pullback.lift_fst_assoc, Category.id_comp]
          change ω ≫ f ≫ z = e ≫ z
          rw [hfz, lift_snd_assoc, heg]
        · rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
      · change MapSpace.family ((η ≫ ω) ≫ fst M K) = MapSpace.family (𝟙 _ ≫ fst M K)
        rw [Category.assoc, lift_fst, MapSpace.family_comp, hκ, ← commaCylinder_comp,
          pullback.lift_fst, hfc, Category.id_comp]
        rfl
      · rw [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
    obtain ⟨k₀, -⟩ := exists_cylinder_of_isCardinalFiltered hf
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) (Subcomplex.isInitialBot.to K)
    have hKc : HigherCat.IsWeakEquivalence (toUnit K) := by
      have hc := CobordismProgram.isWeakEquivalence_of_sSet
        (isContractible_of_finite_nullhomotopic (exists_cylinder_of_isCardinalFiltered hf))
      rw [toUnit_unique (toUnit K) (stdSimplex.isTerminalObj₀.from K ≫ toUnit _)]
      exact hc.comp Eventual.isWeakEquivalence_toUnit_point
    rw [show κ = ω ≫ fst M K from (lift_fst _ _).symm]
    exact (HigherCat.isWeakEquivalence_of_isIso ω).comp
      (Eventual.isWeakEquivalence_fst_of_contractible M hKc k₀)
  -- the points over the stages move to the end
  let bot : (((⊥ : (pullback z (ι₀ : K ⟶ K ⊗ Δ[1])).Subcomplex) : SSet.{u + 1}) ⊗ Δ[1]) ⟶
      comma pt₀ h := fst _ _ ≫ Subcomplex.isInitialBot.to _
  have hbot : ∀ {V : SSet.{u + 1}}
      (f f' : ((⊥ : (pullback z (ι₀ : K ⟶ K ⊗ Δ[1])).Subcomplex) : SSet.{u + 1}) ⊗ Δ[1] ⟶ V),
      f = f' := fun f f' => by
    rw [← cylinderOf_pathsOf f, ← cylinderOf_pathsOf f']
    exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨L, hL, -, hL₀⟩ := hz.exists_homotopy_lift
    (⊥ : (pullback z (ι₀ : K ⟶ K ⊗ Δ[1])).Subcomplex).ι (p ▷ Δ[1]) bot j (hbot _ _)
    (by rw [hjp, SSet.ι₀_comp]) (Subcomplex.isInitialBot.hom_ext _ _)
  let r : pullback z (ι₀ : K ⟶ K ⊗ Δ[1]) ⟶ pullback z (ι₁ : K ⟶ K ⊗ Δ[1]) :=
    pullback.lift (ι₁ ≫ L) p (by rw [Category.assoc, hL, SSet.ι₁_comp])
  have hrκ : HigherCat.IsWeakEquivalence (r ≫ κ) := by
    refine isWeakEquivalence_of_isColimitCocone_totals hh hp hτ₀ hτ₁ (fun b ν hν => ?_) (r ≫ κ)
      (σ := commaCylinder L) (by rw [ι₀_commaCylinder]; simp only [pt₀, pt, comp_const])
      (by
        rw [ι₁_commaCylinder, ← hL]
        simp only [z, Category.assoc])
      (by rw [← commaCylinder_comp, hL₀])
      (by rw [← commaCylinder_comp, MapSpace.family_comp, hκ, ← commaCylinder_comp,
        pullback.lift_fst])
    -- the fibres are the points of the stages
    have hι : (fibre p b).ι ≫ p = SSet.const b := fibre_ι_comp p b
    let M := SSet.mapSpace kanComplexNerve.{u} pt ((ι₀ ≫ h).app _ b)
    obtain ⟨f, hfc, hfe⟩ := exists_commaCylinder_eq (p := pt₀) (q := h)
      (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from M)
        (SSet.const b ≫ ι₀)) (mapSpaceEval kanComplexNerve.{u} pt ((ι₀ ≫ h).app _ b))
      (by rw [MapSpace.ι₀_eval]; simp only [pt₀, comp_const])
      (by rw [MapSpace.ι₁_eval, lift_snd_assoc, Category.assoc, const_comp])
    have hfz : f ≫ z = SSet.const b ≫ ι₀ := by
      rw [reassoc_of% hfe, lift_snd]
    let μ₀ : M ⟶ pullback z (ι₀ : K ⟶ K ⊗ Δ[1]) := pullback.lift f (SSet.const b) hfz
    let μ : M ⟶ (fibre p b : SSet.{u + 1}) := Subcomplex.lift μ₀
      (range_le_fibre p b μ₀ (pullback.lift_snd _ _ _))
    have hμ : μ ≫ (fibre p b).ι = μ₀ := Subcomplex.lift_ι _ _
    have : IsIso ν := by
      refine ⟨μ, ?_, MapSpace.family_injective ?_⟩
      · rw [← cancel_mono (fibre p b).ι, Category.assoc, hμ, Category.id_comp]
        refine pullback.hom_ext (comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)) ?_
        · rw [Category.assoc, pullback.lift_fst, commaCylinder_comp, hfc, commaCylinder_comp]
          exact hν
        · simp only [μ₀, Category.assoc, pullback.lift_fst_assoc]
          change ν ≫ f ≫ z = (fibre p b).ι ≫ j ≫ z
          rw [hfz, hjp, reassoc_of% hι]
          simp only [const_comp, comp_const]
        · rw [Category.assoc, pullback.lift_snd, comp_const]
          exact hι.symm
      · change MapSpace.family (μ ≫ ν) = MapSpace.family (𝟙 M)
        rw [MapSpace.family_comp, hν, MapSpace.family_id, ← comp_whiskerRight_assoc, hμ,
          ← commaCylinder_comp, pullback.lift_fst, hfc]
    exact HigherCat.isWeakEquivalence_of_isIso ν
  refine ((hκw.of_comp_right hrκ).comp
    (Eventual.isWeakEquivalence_end hz (IsPullback.of_hasPullback z ι₁))).of_homotopyClass_eq ?_
  refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
    (RelativeMorphism.Homotopy.mk L hL₀ (pullback.lift_fst _ _ _).symm ?_)).symm
  ext n ⟨⟨x, hx⟩, _⟩
  exact hx.elim

end InfinityCat
