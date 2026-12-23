/-
The correspondence of a cap as a scheme.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Projection

/-!
# The correspondence of a cap as a scheme

For `j ≤ n` with `n + 2 ≤ N` the locus of `Y_{n+2}` where `L (j+2) = z⁻¹ (L j)` is a smooth closed
subscheme of dimension `n + 1`, and its map to `Y_n` is the base change of the `ℙ¹`-bundle
`Y_{j+1} → Y_j` along the morphism `Y_n → Y_j` keeping the first `j` steps.

## Main results

* `CautisKamnitzer.exists_take_hom`
* `CautisKamnitzer.exists_capScheme`
* `CautisKamnitzer.isClosedImmersion_capGraph`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Scheme Limits

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

open Chain

variable {N n j : ℕ}

/-- Keeping the first `j` steps is a morphism. -/
theorem exists_take_hom {Y Y' : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}
    (hj : j ≤ n) (P : PointsModel N n p) (P' : PointsModel N j p') :
    ∃ t : Y ⟶ Y', t ≫ p' = p ∧ ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (g : complexAlgebraPoints p A) (g' : complexAlgebraPoints p' A), g'.1 = g.1 ≫ t →
        P'.pointsEquiv A g' = (P.pointsEquiv A g).take hj :=
  exists_hom_of_chainMap P P' (fun _ _ _ L => L.take hj) fun _ _ _ _ _ _ _ _ => rfl

/-- A scheme with chains as points is proper over `ℂ`. -/
theorem isProper_of_pointsModel {Y : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} (hn : n ≤ N)
    (P : PointsModel N n p) : IsProper p :=
  isProper_of_isProjectiveOverComplex (geometry_of_pointsModel hn P).2.2.2

variable {Y Y' Yj Yj₁ : Scheme.{0}} {p : Y ⟶ Spec (.of ℂ)} {p' : Y' ⟶ Spec (.of ℂ)}
  {pj : Yj ⟶ Spec (.of ℂ)} {pj₁ : Yj₁ ⟶ Spec (.of ℂ)}

/-- **The cap correspondence as a scheme.** The locus `L (j+2) = z⁻¹ (L j)` in `Y_{n+2}` is the
fibre product `Y_n ×_{Y_j} Y_{j+1}`, embedded as a smooth closed subscheme, and on it the first
projection drops the pair. -/
theorem exists_capScheme (hj : j ≤ n) (hN : n + 2 ≤ N) (P : PointsModel N n p)
    (P' : PointsModel N (n + 2) p') (Pj : PointsModel N j pj)
    (Pj₁ : PointsModel N (j + 1) pj₁) {t : Y ⟶ Yj} (htp : t ≫ pj = p)
    (ht : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p A)
      (g' : complexAlgebraPoints pj A), g'.1 = g.1 ≫ t →
        Pj.pointsEquiv A g' = (P.pointsEquiv A g).take hj)
    {π : Yj₁ ⟶ Yj} (hπp : π ≫ pj = pj₁)
    (hπ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints pj A)
      (g' : complexAlgebraPoints pj₁ A), g.1 = g'.1 ≫ π →
        Pj.pointsEquiv A g = (Pj₁.pointsEquiv A g').truncate) :
    ∃ (X : Scheme.{0}) (ι : X ⟶ Y') (q : X ⟶ Y) (r : X ⟶ Yj₁),
      IsClosedImmersion ι ∧ q ≫ p = ι ≫ p' ∧ IsPullback q r t π ∧
        SmoothOfRelativeDimension 1 q ∧ SmoothOfRelativeDimension (n + 1) (ι ≫ p') ∧
        ∀ (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p' A),
          ((∃ h, g.1 = h ≫ ι) ↔
            (P'.pointsEquiv A g).member (j + 2) =
              ((P'.pointsEquiv A g).member j).comap (shift A N)) ∧
          ∀ h, g.1 = h ≫ ι → ∀ (hL : (P'.pointsEquiv A g).member (j + 2) =
              ((P'.pointsEquiv A g).member j).comap (shift A N))
            (g₀ : complexAlgebraPoints p A), g₀.1 = h ≫ q →
              P.pointsEquiv A g₀ = dropPair (P'.pointsEquiv A g) hj hN hL := by
  let q := pullback.fst t π
  let r := pullback.snd t π
  let s : pullback t π ⟶ Spec (.of ℂ) := q ≫ p
  have hr : r ≫ pj₁ = s := by
    rw [← hπp, ← Category.assoc, ← pullback.condition, Category.assoc, htp]
  -- the pair of chains of a point of the fibre product
  have hpair (A : Type) [CommRing A] [Algebra ℂ A] (h : complexAlgebraPoints s A) :
      ∃ (g₀ : complexAlgebraPoints p A) (g₁ : complexAlgebraPoints pj₁ A),
        g₀.1 = h.1 ≫ q ∧ g₁.1 = h.1 ≫ r ∧
          (Pj₁.pointsEquiv A g₁).truncate = (P.pointsEquiv A g₀).take hj := by
    obtain ⟨g₀, h₀⟩ := exists_point_comp q rfl h
    obtain ⟨g₁, h₁⟩ := exists_point_comp r hr h
    obtain ⟨g', h'⟩ := exists_point_comp t htp g₀
    refine ⟨g₀, g₁, h₀, h₁, ?_⟩
    rw [← ht A g₀ g' h', hπ A g' g₁ ?_]
    rw [h', h₀, h₁, Category.assoc, pullback.condition, Category.assoc]
  choose G₀ G₁ hG₀ hG₁ hG using hpair
  let T (A : Type) [CommRing A] [Algebra ℂ A] (h : complexAlgebraPoints s A) :
      {L : Chain A N (n + 2) // L.member (j + 2) = (L.member j).comap (shift A N)} :=
    (capEquiv A hj hN).symm ⟨(P.pointsEquiv A (G₀ A h), Pj₁.pointsEquiv A (G₁ A h)), hG A h⟩
  obtain ⟨ι, hι, hT⟩ := exists_hom_of_natural (p := s) (p' := p')
    (fun A _ _ h => (P'.pointsEquiv A).symm (T A h).1) fun A B _ _ _ _ f h h' e => by
      rw [← pointsEquiv_symm_map P']
      refine congrArg (fun L => ((P'.pointsEquiv B).symm L).1) ?_
      refine congrArg Subtype.val ((capEquiv B hj hN).symm_apply_eq.2
        (Subtype.ext ?_) : T B h' = ⟨(T A h).1.map f.toRingHom,
          member_map_eq_comap _ hj hN (T A h).2 _⟩)
      refine Eq.trans ?_ (capEquiv_map hj hN f.toRingHom (T A h)).symm
      simp only [T, Equiv.apply_symm_apply]
      refine Prod.ext (pointsEquiv_eq_map P f (G₀ A h) (G₀ B h') ?_)
        (pointsEquiv_eq_map Pj₁ f (G₁ A h) (G₁ B h') ?_)
      · rw [hG₀, hG₀, e, Category.assoc]
      · rw [hG₁, hG₁, e, Category.assoc]
  -- the chain of a point in the image
  have himage (A : Type) [CommRing A] [Algebra ℂ A] (g : complexAlgebraPoints p' A)
      (h : complexAlgebraPoints s A) (e : g.1 = h.1 ≫ ι) : P'.pointsEquiv A g = (T A h).1 := by
    rw [show g = (P'.pointsEquiv A).symm (T A h).1 from Subtype.ext (e.trans (hT A h).symm),
      Equiv.apply_symm_apply]
  have hmono : Mono ι := ⟨fun u v e => eq_of_forall_spec_comp_eq fun R c => by
    let := (Spec.preimage ((c ≫ u) ≫ s)).hom.toAlgebra
    have hu : (c ≫ u) ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      change (c ≫ u) ≫ s = Spec.map (CommRingCat.ofHom (Spec.preimage ((c ≫ u) ≫ s)).hom)
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    have e' : (c ≫ u) ≫ ι = (c ≫ v) ≫ ι := by simp only [Category.assoc, e]
    have hv : (c ≫ v) ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [← hι, ← Category.assoc, ← e', Category.assoc, hι, hu]
    obtain ⟨g, hg⟩ := exists_point_comp ι hι (⟨c ≫ u, hu⟩ : complexAlgebraPoints s R)
    have h2 := (himage R g ⟨c ≫ u, hu⟩ hg).symm.trans (himage R g ⟨c ≫ v, hv⟩ (hg.trans e'))
    have h3 := congrArg Subtype.val ((capEquiv R hj hN).symm.injective (Subtype.ext h2))
    refine pullback.hom_ext ?_ ?_
    · exact (hG₀ R ⟨c ≫ u, hu⟩).symm.trans ((congrArg Subtype.val
        ((P.pointsEquiv R).injective (congrArg Prod.fst h3))).trans (hG₀ R ⟨c ≫ v, hv⟩))
    · exact (hG₁ R ⟨c ≫ u, hu⟩).symm.trans ((congrArg Subtype.val
        ((Pj₁.pointsEquiv R).injective (congrArg Prod.snd h3))).trans (hG₁ R ⟨c ≫ v, hv⟩))⟩
  have hp := isProper_of_pointsModel (show n ≤ N by omega) P
  have hp' := isProper_of_pointsModel hN P'
  have := isProper_of_pointsModel (show j ≤ N by omega) Pj
  have := isProper_of_pointsModel (show j + 1 ≤ N by omega) Pj₁
  have : IsProper π := by
    have : IsProper (π ≫ pj) := by rw [hπp]; infer_instance
    exact IsProper.of_comp π pj
  have hq : IsProper q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper)
      (IsPullback.of_hasPullback t π).flip inferInstance
  have hclosed : IsClosedImmersion ι := by
    have : IsProper (ι ≫ p') := by rw [hι]; infer_instance
    exact (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨IsProper.of_comp ι p', hmono⟩
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have hsm : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback t π).flip
      (smoothOfRelativeDimension_truncateHom (by omega) Pj Pj₁ hπp hπ)
  refine ⟨pullback t π, ι, q, r, hclosed, hι.symm, IsPullback.of_hasPullback t π, hsm, ?_,
    fun A _ _ g => ⟨⟨?_, fun hL => ?_⟩, fun h e hL g₀ e₀ => ?_⟩⟩
  · have := (geometry_of_pointsModel (show n ≤ N by omega) P).1
    rw [hι, Nat.add_comm]
    infer_instance
  · rintro ⟨h, e⟩
    have hh : h ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      rw [← hι, ← Category.assoc, ← e, g.2]
    rw [himage A g ⟨h, hh⟩ e]
    exact (T A ⟨h, hh⟩).2
  · obtain ⟨⟨⟨M, L₁⟩, hx⟩, hML⟩ := (capEquiv A hj hN).symm.surjective ⟨_, hL⟩
    let g₀ := (P.pointsEquiv A).symm M
    let g₁ := (Pj₁.pointsEquiv A).symm L₁
    obtain ⟨gt, hgt⟩ := exists_point_comp t htp g₀
    obtain ⟨gπ, hgπ⟩ := exists_point_comp π hπp g₁
    have hsame : gt = gπ := (Pj.pointsEquiv A).injective (by
      rw [ht A g₀ gt hgt, hπ A gπ g₁ hgπ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx])
    have hcond : g₀.1 ≫ t = g₁.1 ≫ π := by rw [← hgt, ← hgπ, hsame]
    let h : complexAlgebraPoints s A := ⟨pullback.lift g₀.1 g₁.1 hcond, by
      rw [← Category.assoc, pullback.lift_fst, g₀.2]⟩
    have h₀ : G₀ A h = g₀ := Subtype.ext ((hG₀ A h).trans (pullback.lift_fst _ _ _))
    have h₁ : G₁ A h = g₁ := Subtype.ext ((hG₁ A h).trans (pullback.lift_snd _ _ _))
    refine ⟨h.1, (congrArg Subtype.val ?_ : g.1 = ((P'.pointsEquiv A).symm (T A h).1).1).trans
      (hT A h)⟩
    refine (Equiv.eq_symm_apply _).2 ?_
    refine (congrArg Subtype.val hML).symm.trans (congrArg (fun x => ((capEquiv A hj hN).symm x).1)
      (Subtype.ext (Prod.ext ?_ ?_)))
    · exact ((congrArg _ h₀).trans ((P.pointsEquiv A).apply_symm_apply M)).symm
    · exact ((congrArg _ h₁).trans ((Pj₁.pointsEquiv A).apply_symm_apply L₁)).symm
  · have hh : h ≫ s = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      rw [← hι, ← Category.assoc, ← e, g.2]
    have e₁ : (⟨_, hL⟩ : {L : Chain A N (n + 2) //
        L.member (j + 2) = (L.member j).comap (shift A N)}) = T A ⟨h, hh⟩ :=
      Subtype.ext (himage A g ⟨h, hh⟩ e)
    have e₂ := congrArg (fun x => ((capEquiv A hj hN) x).1.1) e₁
    simp only [T, Equiv.apply_symm_apply] at e₂
    rw [show g₀ = G₀ A ⟨h, hh⟩ from Subtype.ext (e₀.trans (hG₀ A ⟨h, hh⟩).symm)]
    exact e₂.symm

/-- The correspondence embeds as a closed subscheme into the product of the two varieties. -/
theorem isClosedImmersion_capGraph {X : Scheme.{0}} (hn : n ≤ N) (P : PointsModel N n p)
    (ι : X ⟶ Y') (q : X ⟶ Y) [IsClosedImmersion ι] (h : q ≫ p = ι ≫ p') :
    IsClosedImmersion (pullback.lift (f := p) (g := p') q ι h) := by
  have := isProper_of_pointsModel hn P
  have : IsClosedImmersion (pullback.lift (f := p) (g := p') q ι h ≫ pullback.snd p p') := by
    rw [pullback.lift_snd]
    infer_instance
  exact IsClosedImmersion.of_comp (pullback.lift (f := p) (g := p') q ι h) (pullback.snd p p')

end CautisKamnitzer
