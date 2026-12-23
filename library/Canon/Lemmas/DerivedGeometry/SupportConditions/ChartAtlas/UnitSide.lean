import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPieces
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SeparatedPairs

/-!
# The side of `U` of the charts

Points `u₀` of `U` and `x₀` of `X` give an affine smooth over `U`, that maps to the base change of
a separated `f : V ⟶ X` to the affine of `x₀`, where it meets the image of a section in a closed
set.  Near a prime of this affine there is either a basic open inside one of the pieces around
the section, which gives a chart, or one that misses the section.

## Main results

* `DerivedGeometry.Prestack.unitSide`: the affine, with `unitSide.toPoints` and `unitSide.lift`.
* `DerivedGeometry.Prestack.exists_unitPoint`: its point over a discrete algebra.
* `DerivedGeometry.Prestack.exists_chart_or_empty`: the two cases near a prime.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat

noncomputable section

namespace DerivedGeometry

/-- An element with unit image under a map followed by another has nonzero image in a field. -/
private theorem apply_ne_zero_of_isUnit {k : Type u} [CommRing k] {A B K : CommAlgCat.{u} k}
    (hK : IsField K) {θ θ' : A ⟶ B} {m : B ⟶ K} {c : A ⟶ K} (h : c = θ ≫ m) (hθ : θ = θ') {e : A}
    (he : InvertsUniversally θ' e) : c.hom e ≠ 0 := by
  subst h hθ
  replace he := he.1
  let := hK.toField
  exact (he.map m.hom).ne_zero

/-- An element outside a prime stays nonzero in a field of that prime. -/
private theorem notMem_of_ne_zero {k : Type u} [CommRing k] {A K : CommAlgCat.{u} k}
    {q : PrimeSpectrum A} {ξ c : A ⟶ K} (h : RingHom.ker ξ.hom = q.asIdeal) (hc : c = ξ) {e : A}
    (he : c.hom e ≠ 0) : e ∉ q.asIdeal := fun hq ↦ by
  subst hc
  exact he (RingHom.mem_ker.1 (h.symm ▸ hq))

/-- An element of an ideal inside a kernel has image zero. -/
private theorem apply_eq_zero_of_le_ker {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) {I : Ideal A} (h : I ≤ RingHom.ker f.hom) {e : A} (he : e ∈ I) : f.hom e = 0 :=
  h he

/-- An element inverted universally becomes a unit along a map equal to the inversion. -/
private theorem isUnit_of_eq {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {θ c : A ⟶ B}
    {e : A} (h : InvertsUniversally θ e) (hc : c = θ) : IsUnit (c.hom e) :=
  hc ▸ h.1

/-- Every element is inverted universally by some map. -/
private theorem exists_invertsUniversally {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}
    (e : A) : ∃ (L : CommAlgCat.{u} k) (θ : A ⟶ L), InvertsUniversally θ e := by
  let θ : A ⟶ CommAlgCat.of k (Localization.Away e) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away e))
  exact ⟨_, θ, InvertsUniversally.of_isLocalization θ e
    ((show θ.hom.toRingHom.toAlgebra = (inferInstance : Algebra A (Localization.Away e)) from
      Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸ inferInstance)⟩

namespace Prestack

variable {k : Type u} [CommRing k] {X V U : Prestack k} (f : V ⟶ X) (g : U ⟶ V)
  (u₀ : U.points _⦋0⦌) (x₀ : X.points _⦋0⦌)

/-- The product over `X` of the affines of a point of `U` and of a point of `X`. -/
abbrev unitSide : SSet.{u + 1} :=
  pointFibreProduct
    ((altSlice.forget (SSet.const u₀ : Δ[0] ⟶ U.points) ≫ Hom.points g) ≫ Hom.points f) x₀

/-- Its map to the points of `U`. -/
abbrev unitSide.toPoints : unitSide f g u₀ x₀ ⟶ U.points :=
  ((pointFibreProduct
    ((altSlice.forget (SSet.const u₀ : Δ[0] ⟶ U.points) ≫ Hom.points g) ≫ Hom.points f) x₀).ι ≫
      fst _ _) ≫ altSlice.forget _

/-- Its map to the base change of `f`. -/
abbrev unitSide.lift : unitSide f g u₀ x₀ ⟶
    (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) :=
  pointFibreProductMap (altSlice.forget (SSet.const u₀ : Δ[0] ⟶ U.points) ≫ Hom.points g)
    (Hom.points f) x₀

/-- The map to the base change is over animated algebras. -/
theorem unitSide.lift_baseChangeProj :
    unitSide.lift f g u₀ x₀ ≫ baseChangeProj f x₀ = unitSide.toPoints f g u₀ x₀ ≫ U.proj := by
  refine (pointFibreProductMap_fst_assoc _ (Hom.points f) x₀ V.proj).trans ?_
  simp only [Category.assoc, Hom.points_proj]

/-- The point of `V` under the image in the base change. -/
theorem unitSide.fst_lift (a : (unitSide f g u₀ x₀) _⦋0⦌) :
    ((unitSide.lift f g u₀ x₀).app _ a).1.1 =
      (Hom.points g).app _ ((unitSide.toPoints f g u₀ x₀).app _ a) :=
  have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
    (pointFibreProductMap_fst (altSlice.forget (SSet.const u₀ : Δ[0] ⟶ U.points) ≫ Hom.points g)
      (Hom.points f) x₀) (op ⦋0⦌)) w
  h a

variable [Quasicategory X.points] [Quasicategory U.points]

/-- The map to the points of `U` is a left fibration. -/
theorem unitSide.leftFibrations_toPoints : leftFibrations (unitSide.toPoints f g u₀ x₀) :=
  MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (leftFibrations_pointFibreProduct_fst _ _)
    (altSlice.leftFibrations_forget _)

/-- **The point of the product.**  For smooth points the product is the affine of a point over a
discrete algebra that is smooth over `U`. -/
theorem exists_unitPoint (hU : IsSmoothStack U) (hx₀ : IsSmoothPoint X x₀)
    (hu₀ : IsSmoothPoint U u₀) :
    ∃ a : DiscretePoint (unitSide.toPoints f g u₀ x₀ ≫ U.proj), IsStronglyInitial a.pt ∧
      IsSmoothPoint U ((unitSide.toPoints f g u₀ x₀).app _ a.pt) := by
  have := animatedAlgebras.quasicategory k
  let σU := altSlice.forget (SSet.const u₀ : Δ[0] ⟶ U.points)
  let φ := (σU ≫ Hom.points g) ≫ Hom.points f
  have hG : (Hom.points g ≫ Hom.points f) ≫ X.proj = U.proj := by
    simp only [Category.assoc, Hom.points_proj]
  obtain ⟨d, hd, -⟩ := exists_smooth_pullback hx₀ φ
    (by simp only [φ, Category.assoc, Hom.points_proj]
        exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _
          (altSlice.leftFibrations_forget _) U.2)
    (InfinityCat.HomInitial.isStronglyInitial_identity (X := U.points) u₀)
  let e := (IsPullback.of_hasPullback φ (altSlice.forget _)).isoIsPullback _ _
    (isPullback_fibreProduct φ (altSlice.forget (SSet.const x₀ : Δ[0] ⟶ X.points)))
  have hd' : IsStronglyInitial (X := unitSide f g u₀ x₀) (e.hom.app _ d) :=
    (InfinityCat.isStronglyInitial_app_iff_of_isIso e.hom d).2 hd
  have hs : IsSmoothPoint U ((unitSide.toPoints f g u₀ x₀).app _ (e.hom.app _ d)) :=
    isSmoothPoint_comp (Y := U) (X := X) (Hom.points g ≫ Hom.points f) hG hx₀ hu₀
      (isPullback_fibreProduct φ _).flip hd'
  have hp : leftFibrations (unitSide.toPoints f g u₀ x₀ ≫ U.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (unitSide.leftFibrations_toPoints f g u₀ x₀) U.2
  have := quasicategory_of_leftFibrations hp
  obtain ⟨a, j, hj⟩ := exists_discretePoint_of_isSmoothPoint hU hp
    (unitSide.toPoints f g u₀ x₀) rfl (e.hom.app _ d) hs
  obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct hj
  exact ⟨a, hd'.of_invStruct (J.ofEq rfl),
    IsSmoothPoint.of_isInvertibleEdge hs (j.map _) (hj.map _)⟩

end Prestack

namespace Prestack

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}

omit [CharZero k] [Quasicategory V.points] in
/-- A point of the base change of `f` over an algebra gives one of the section over it, through
which its maps to the section factor. -/
theorem exists_sectionPoint_pair (x₀ : DiscretePoint X.proj)
    {t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial
      (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt))
    (ω : DiscretePoint (baseChangeProj f x₀.pt)) :
    ∃ (tE : (pointFibreProduct (Hom.points (s ≫ f)) x₀.pt : SSet.{u + 1}) _⦋0⦌)
      (htE : (baseChangeProj (s ≫ f) x₀.pt).app _ tE = discreteVertex ω.R),
      ∀ (z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt))
        (az : SSet.Edge ω.pt (z.map (pullbackSection f s x₀.pt)
          (pointFibreProductMap_baseChangeProj f s x₀.pt)).pt),
        ∃ b : SSet.Edge tE z.pt,
          DiscretePoint.hom (x := ⟨tE, ω.R, htE⟩) (y := z) b = DiscretePoint.hom az := by
  let τ := pullbackSection f s x₀.pt
  let ψ := (pointFibreProduct (Hom.points f) x₀.pt).ι ≫ snd _ _
  have hτ := pointFibreProductMap_baseChangeProj f s x₀.pt
  have hψ := baseChangeProj_eq f x₀.pt
  have hpT := leftFibrations_baseChangeProj (s ≫ f) x₀.pt
  have hpQ : leftFibrations (altSlice.forget (SSet.const x₀.pt : Δ[0] ⟶ X.points) ≫ X.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ (altSlice.leftFibrations_forget _) X.2
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hpQ
  have hιw : IsStronglyInitial ((t.map τ hτ).map ψ hψ).pt := by
    have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (pointFibreProductMap_snd (Hom.points s) (Hom.points f) x₀.pt) (op ⦋0⦌)) w
    exact ((h t.pt).symm ▸ hι :)
  obtain ⟨o⟩ := hιw.nonempty_edge (ω.map ψ hψ).pt
  obtain ⟨tE, htE, lt, -, hlt⟩ := DiscretePoint.exists_lift hpT t
    (DiscretePoint.hom (x := (t.map τ hτ).map ψ hψ) (y := ω.map ψ hψ) o)
  refine ⟨tE, htE, fun z az ↦ ?_⟩
  obtain ⟨eT⟩ := ht.nonempty_edge z.pt
  obtain ⟨oz, hoz⟩ := DiscretePoint.exists_comp hpQ (x := (t.map τ hτ).map ψ hψ)
    (y := ω.map ψ hψ) (z := (z.map τ hτ).map ψ hψ) o (az.map ψ)
  have h := DiscretePoint.hom_eq_of_isStronglyInitial (x := (t.map τ hτ).map ψ hψ)
    (y := (z.map τ hτ).map ψ hψ) hιw ((eT.map τ).map ψ) oz
  have h' := ((DiscretePoint.hom_map (x := t) (y := z) eT τ hτ).symm.trans
    (DiscretePoint.hom_map (x := t.map τ hτ) (y := z.map τ hτ) (eT.map τ) ψ hψ).symm).trans
      ((h.trans hoz).trans (congrArg (DiscretePoint.hom (x := (t.map τ hτ).map ψ hψ)
        (y := ω.map ψ hψ) o ≫ ·) (DiscretePoint.hom_map (x := ω) (y := z.map τ hτ) az ψ hψ)))
  obtain ⟨b, hb, -⟩ := DiscretePoint.exists_factor hpT (x := t) (y := ⟨tE, ω.R, htE⟩) (z := z)
    lt eT (φ := DiscretePoint.hom (x := ω) (y := z.map τ hτ) az)
    ((congrArg (· ≫ _) hlt).trans h'.symm)
  exact ⟨b, DiscretePoint.hom_eq_of_edge (x := ⟨tE, ω.R, htE⟩) (y := z) hb⟩

omit [CharZero k] [Quasicategory V.points] in
/-- **Near a prime of a point of the base change.**  An element outside the prime either has its
basic open in a piece or is killed by every map to the section over a field. -/
theorem exists_mem_opens_or_eq_zero (hfsep : IsSeparatedMap f) (x₀ : DiscretePoint X.proj)
    {t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial
      (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt))
    {m : ℕ} (P : Fin m → SectionPiece f s x₀.pt)
    (hP : ∀ z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt), IsField z.R →
      ∃ i, (pullbackSection f s x₀.pt).app _ z.pt ∈ (P i).opens)
    (ω : DiscretePoint (baseChangeProj f x₀.pt)) (q : PrimeSpectrum ω.R) :
    ∃ e : ω.R, e ∉ q.asIdeal ∧
      ((∃ i, ∀ (y : DiscretePoint (baseChangeProj f x₀.pt)) (ey : SSet.Edge ω.pt y.pt),
          IsUnit ((DiscretePoint.hom ey).hom e) → y.pt ∈ (P i).opens) ∨
        ∀ (z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt))
          (az : SSet.Edge ω.pt (z.map (pullbackSection f s x₀.pt)
            (pointFibreProductMap_baseChangeProj f s x₀.pt)).pt),
          (DiscretePoint.hom az).hom e = 0) := by
  let τ := pullbackSection f s x₀.pt
  have hτ := pointFibreProductMap_baseChangeProj f s x₀.pt
  have hpW := leftFibrations_baseChangeProj f x₀.pt
  have hpT := leftFibrations_baseChangeProj (s ≫ f) x₀.pt
  obtain ⟨tE, htE, pair⟩ := exists_sectionPoint_pair x₀ ht hι ω
  let TE : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt) := ⟨tE, ω.R, htE⟩
  obtain ⟨I, hI, hIξ⟩ :=
    DiscretePoint.exists_ideal_of_diagonal hpW (hfsep x₀.pt) ω (TE.map τ hτ).over
  by_cases hq : I ≤ q.asIdeal
  · obtain ⟨K, ξ, hK, hξ⟩ := exists_map_field q
    obtain ⟨z, hz, az, bz, haz, hbz⟩ := hIξ ξ (hξ.symm ▸ hq)
    obtain ⟨tκ, htκ, lκ, -, hlκ⟩ := DiscretePoint.exists_lift hpT TE ξ
    let Tκ : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt) := ⟨tκ, K, htκ⟩
    obtain ⟨w, -, -⟩ := DiscretePoint.exists_factor hpW (x := TE.map τ hτ) (y := Tκ.map τ hτ)
      (z := ⟨z, K, hz⟩) (lκ.map τ) bz (φ := 𝟙 K) (((congrArg (· ≫ 𝟙 K)
        (DiscretePoint.hom_map (x := TE) (y := Tκ) lκ τ hτ)).trans
          ((Category.comp_id _).trans hlκ)).trans hbz.symm)
    obtain ⟨i, hi⟩ := hP Tκ hK
    obtain ⟨e, hne, hin⟩ :=
      (P i).exists_apply_ne_zero ω ⟨z, K, hz⟩ az hK ((P i).closed _ _ w hi)
    exact ⟨e, notMem_of_ne_zero hξ haz hne, Or.inl ⟨i, hin⟩⟩
  · obtain ⟨e, heI, heq⟩ := SetLike.not_le_iff_exists.1 hq
    refine ⟨e, heq, Or.inr fun z az ↦ ?_⟩
    obtain ⟨b, hb⟩ := pair z az
    have h := hI (z.map τ hτ) az (b.map τ)
      ((DiscretePoint.hom_map (x := TE) (y := z) b τ hτ).trans hb).symm
    with_reducible exact apply_eq_zero_of_le_ker (DiscretePoint.hom az) h heI

/-- **Near a prime of the product.**  Some element outside the prime has a basic open that is
either the side of `U` of a chart or has empty base change to `X`. -/
theorem exists_chart_or_empty (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hU : IsSmoothStack U) (hfsep : IsSeparatedMap f)
    (x₀ : DiscretePoint X.proj) {u₀ : U.points _⦋0⦌}
    {t : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt)} (ht : IsStronglyInitial t.pt)
    (hι : IsStronglyInitial
      (((pointFibreProduct (Hom.points (s ≫ f)) x₀.pt).ι ≫ snd _ _).app _ t.pt))
    {m : ℕ} (P : Fin m → SectionPiece f s x₀.pt)
    (hP : ∀ z : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt), IsField z.R →
      ∃ i, (pullbackSection f s x₀.pt).app _ z.pt ∈ (P i).opens)
    {a : DiscretePoint (unitSide.toPoints f g u₀ x₀.pt ≫ U.proj)} (ha : IsStronglyInitial a.pt)
    (has : IsSmoothPoint U ((unitSide.toPoints f g u₀ x₀.pt).app _ a.pt))
    (q : PrimeSpectrum a.R) :
    ∃ e : a.R, e ∉ q.asIdeal ∧
      ∃ (a' : DiscretePoint (unitSide.toPoints f g u₀ x₀.pt ≫ U.proj)) (l : SSet.Edge a.pt a'.pt),
        InvertsUniversally (DiscretePoint.hom l) e ∧
        IsSmoothPoint U ((unitSide.toPoints f g u₀ x₀.pt).app _ a'.pt) ∧
        ((∃ K : KoszulChart f s g, K.w = (unitSide.toPoints f g u₀ x₀.pt).app _ a'.pt) ∨
          ∀ d : (pointFibreProduct (Hom.points s) ((Hom.points g).app _
              ((unitSide.toPoints f g u₀ x₀.pt).app _ a'.pt)) : SSet.{u + 1}) _⦋0⦌,
            Subsingleton (pointRing (animatedAlgebras.piZero k) X.proj d.1.1)) := by
  have := animatedAlgebras.quasicategory k
  let Ω := unitSide.lift f g u₀ x₀.pt
  let toU := unitSide.toPoints f g u₀ x₀.pt
  let fW := (pointFibreProduct (Hom.points f) x₀.pt).ι ≫ fst _ _
  have hΩ := unitSide.lift_baseChangeProj f g u₀ x₀.pt
  have hfW : leftFibrations fW := leftFibrations_pointFibreProduct_fst _ _
  have hpW := leftFibrations_baseChangeProj f x₀.pt
  have htoU : leftFibrations toU := unitSide.leftFibrations_toPoints f g u₀ x₀.pt
  have hpA : leftFibrations (toU ≫ U.proj) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ htoU U.2
  obtain ⟨e, heq, he⟩ := exists_mem_opens_or_eq_zero hfsep x₀ ht hι P hP (a.map Ω hΩ) q
  -- inverting the element
  obtain ⟨L, θ, hθ⟩ := exists_invertsUniversally e
  obtain ⟨a₁, ha₁, l, hl, hlθ⟩ := DiscretePoint.exists_lift hpA a θ
  let a' : DiscretePoint (toU ≫ U.proj) := ⟨a₁, L, ha₁⟩
  have hl' : InvertsUniversally (DiscretePoint.hom (y := a') l) e := hlθ.symm ▸ hθ
  have hs' : IsSmoothPoint U (toU.app _ a'.pt) :=
    isSmoothPoint_localisation hT htoU ha has l
      (DiscretePoint.isCoCartesianEdge_piZero hT (y := a') hl hθ)
      (DiscretePoint.invertsUniversally_pointMap (y := a') l hl')
  refine ⟨e, heq, a', l, hl', hs', ?_⟩
  let y : DiscretePoint (baseChangeProj f x₀.pt) := a'.map Ω hΩ
  rcases he with ⟨i, hin⟩ | he
  · have hy : y.pt ∈ (InfinityCat.fullSubcomplex
        (pointFibreProduct (Hom.points f) x₀.pt : SSet.{u + 1}) (P i).opens).obj (op ⦋0⦌) :=
      (vertex_mem_fullSubcomplex_iff _).2 (hin y (l.map Ω)
        (isUnit_of_eq hθ ((DiscretePoint.hom_map (x := a) (y := a') l Ω hΩ).trans hlθ)))
    obtain ⟨cy⟩ := (P i).v_initial.nonempty_edge ⟨y.pt, hy⟩
    obtain ⟨c, hc, -⟩ := DiscretePoint.exists_edge_over hpW (x := (P i).v) (y := y)
      (cy.map (InfinityCat.fullSubcomplex _ (P i).opens).ι)
    exact Or.inl ⟨{ A := (P i).A, B := (P i).v.R, C := a'.R
                    smooth_A := (P i).smooth_A, smooth_B := (P i).smooth_B
                    smooth_C := DiscretePoint.algebra_smooth hU (a'.map toU rfl) hs'
                    sigma := (P i).sigma, eps := (P i).eps
                    gamma := DiscretePoint.hom (x := (P i).v) (y := y)
                      (cy.map (InfinityCat.fullSubcomplex _ (P i).opens).ι)
                    retraction := (P i).retraction
                    x := (P i).x, v := (P i).v.pt.1.1, w := toU.app _ a'.pt
                    x_proj := (P i).x_proj, v_proj := (P i).v.over, w_proj := a'.over
                    a := (P i).a, e := (P i).e
                    c := (c.map fW).ofEq rfl (unitSide.fst_lift f g u₀ x₀.pt a'.pt)
                    a_over := (P i).a_over, e_over := (P i).e_over, c_over := hc
                    smooth_x := (P i).smooth_x, smooth_v := (P i).smooth_v, smooth_w := hs'
                    exists_initial := (P i).exists_initial }, rfl⟩
  · refine Or.inr fun d ↦ not_nontrivial_iff_subsingleton.1 fun hd ↦ ?_
    obtain ⟨r⟩ := PrimeSpectrum.nonempty_iff_nontrivial.2 hd
    obtain ⟨zX, ex, hzX, -⟩ := exists_field_point X.2 d.1.1 r
    obtain ⟨δ, -⟩ := TwoCells.exists_homMk_eq
      (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj V.points)
        ((slicePointEdge d.1.2).ofEq rfl d.2.symm).toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj V.points)
        (ex.map (Hom.points s)).toTruncated)
    obtain ⟨z, ez, hz, -⟩ := hfW.exists_edge_lift y.pt
      (δ.ofEq (unitSide.fst_lift f g u₀ x₀.pt a'.pt).symm rfl)
    let zT : DiscretePoint (baseChangeProj (s ≫ f) x₀.pt) :=
      ⟨⟨(zX.pt, z.1.2), (congrArg ((Hom.points f).app _) hz).symm.trans z.2⟩, zX.R, zX.over⟩
    have hτz : (pullbackSection f s x₀.pt).app _ zT.pt = z := by
      refine Subtype.ext (Prod.ext ((fst_pullbackSection zT.pt).trans hz.symm) ?_)
      have h := fun w ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
        (pointFibreProductMap_snd (Hom.points s) (Hom.points f) x₀.pt) (op ⦋0⦌)) w
      exact h zT.pt
    obtain ⟨az, haz⟩ := DiscretePoint.exists_comp hpW (x := a.map Ω hΩ) (y := y)
      (z := zT.map (pullbackSection f s x₀.pt) (pointFibreProductMap_baseChangeProj f s x₀.pt))
      (l.map Ω) (ez.ofEq rfl hτz.symm)
    have h2 := apply_ne_zero_of_isUnit (K := (zT.map (pullbackSection f s x₀.pt)
      (pointFibreProductMap_baseChangeProj f s x₀.pt)).R) (A := (a.map Ω hΩ).R) hzX haz
      ((DiscretePoint.hom_map (x := a) (y := a') l Ω hΩ).trans hlθ) hθ
    exact h2 (he zT az)

end Prestack

end DerivedGeometry
