import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CanonicalHomology
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalFamily
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalForms
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingSetup
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualityClause
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointTrace
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeArtin
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.TraceClasses
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothScheme
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CanonicalCoherent
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# The dualising sheaf of a smooth proper scheme

Let `X` be a classical scheme almost of finite type, smooth of dimension `d` over a point.  The
target of the trace on the diagonal has, at affine opens with coordinates, homology in degree `d`
only, which the trace identifies with the top Tor of the diagonal, hence naturally with the
highest exterior power of the differentials (Gaitsgory–Rozenblyum, *A study in derived algebraic
geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.isCanonicalSheafInDegree_of_trace`: the target of the trace;
* `DerivedGeometry.Prestack.exists_dualising_sheaf`: the duality clause.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Composition with an identification of objects does not change bijectivity. -/
private theorem bijective_map_eqToHom_comp {C D : Type*} [Category C] [Category D]
    (F : C × D ⥤ RingModule k) (z : C) {P P' W : D} (h : P = P') (g : P' ⟶ W)
    (hg : Function.Bijective (F.map (Prod.mkHom (𝟙 z) g)).map) :
    Function.Bijective (F.map (Prod.mkHom (𝟙 z) (eqToHom h ≫ g))).map := by
  subst h
  rwa [eqToHom_refl, Category.id_comp]

variable [SSet.Quasicategory (DGAlgebra k)] [SSet.InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

omit [SSet.InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The sheaf of the trace is canonical**: for a classical scheme almost of finite type, smooth
over a point, the target of a class with the property of the trace on the diagonal is the
canonical sheaf in degree `d`. -/
theorem isCanonicalSheafInDegree_of_trace {X Y : Prestack k} {f : X ⟶ Y}
    (hXs : IsSchemeAlmostFiniteType X) (hcl : IsClassical X)
    (hpt : InfinityCat.IsEquivalence Y.proj)
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme X.obj X₀ e) {d : ℕ}
    (hd : AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom)
    {GD : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (adjD : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f))) ⊣
      GD)
    (v : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1}))
        (structureSheaf (fibreProduct f f)) ⟶
      GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)))
    (hv : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).map v ≫
        adjD.counit.app (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)) =
      eqToHom (mapHomotopyCategory_structureSheaf (selfDiagonal f)))
    {ω : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (a : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
          (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X))) ⟶
      HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})) ω)
    (oX : (underlyingToColours (qcohMonoidal hq X)).obj
      ((mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
        (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1}))
        (structureSheaf (fibreProduct f f)))) ≅ 𝟙_ _)
    (hΦ : ∀ {M : Type (u + 1)} [Category.{u + 1} M] [MonoidalCategory M]
      (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ M) [F.Monoidal],
      ∃ Φ : ∀ z : M, (z ⊗ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
            ((mapHomotopyCategory
              ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
                (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X))))) ⟶
          F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
            (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})) ω))) ≃
        (z ⟶ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
            ((mapHomotopyCategory
              ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
                (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)))))),
      (∀ {z z' : M} (f : z' ⟶ z) (g : z ⊗ _ ⟶ _), Φ z' (f ▷ _ ≫ g) = f ≫ Φ z g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map ((underlyingToColours (qcohMonoidal hq X)).map a)) =
        Functor.LaxMonoidal.ε F ≫ F.map (oX.inv ≫
          (underlyingToColours (qcohMonoidal hq X)).map ((mapHomotopyCategory
            ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).map v))) :
    IsCanonicalSheafInDegree X d d ω := by
  have hT := isEquivalence_toAnimated k
  have hdiag := hXs.hasAffineDiagonal
  obtain ⟨Q, hQ⟩ := HomotopyCategory.mk_surjective
    (GD.obj (HomotopyCategory.mk (structureSheaf X)))
  obtain ⟨ν, B, φ, κ, hν, hκ, hκe, hfam⟩ := exists_diagonalFamily hT hpt hdiag (selfDiagonal f)
    (fibreProduct.lift_fst _ _ _) (fibreProduct.lift_snd _ _ _) adjD Q (eqToIso hQ.symm)
    (fun y : {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌ // IsAffineOpenPoint X y.1.1} => y.1)
    (fun y => y.2) fun y => exists_discrete_algebra hcl y.2
  have q : (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
      (GD.obj (HomotopyCategory.mk (structureSheaf X))) = HomotopyCategory.mk
        (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
        ((underlyingPullback (selfDiagonal f)).app _ Q) :=
    (congrArg (mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj hQ).symm
  obtain ⟨L, hlin, hnat, hbij⟩ :=
    exists_diagonalForms (selfDiagonal f) (eqToHom q.symm ≫ a) d _ ν hν B φ κ hκ hκe
  refine ⟨isSmoothOfDimension_of_isUnderlyingScheme hXs.1.1 (.of_finite hXs.1.2) hcl.isTruncated he
      hd,
    hasCanonicalHomology_of_sheafHomologyIn he hd ω (d : ℤ) (fun y hy => L ⟨y, hy⟩)
      (fun y hy => hlin ⟨y, hy⟩) (fun y y' hy hy' e => hnat ⟨y, hy⟩ ⟨y', hy'⟩ e)
      fun y hy r b hb => ?_⟩
  let c : AffineChart X := ⟨y, hy⟩
  have hR : (dgPoints.algebra X).app _ y = algebraVertex c.algebra :=
    (algebraVertex_algebraOf _).symm
  have hdisc : ∀ q : ℤ, q ≠ 0 → CommDGAlgCat.homogeneousCycles c.algebra.1 q ≤
      CommDGAlgCat.homogeneousBoundaries c.algebra.1 q := fun q hq₀ x hx =>
    c.isTruncated_zero_iff.1 (hcl.isTruncated _ hy) q hq₀ hx
  have := AffineChart.finiteType_zeroHomology hXs.isAlmostFiniteType c
  obtain ⟨r', b', hb'⟩ : ∃ (r' : Fin d → c.algebra.1.zeroHomology)
      (b' : Module.Basis (Fin d) c.algebra.1.zeroHomology Ω[c.algebra.1.zeroHomology⁄k]),
      ∀ j, b' j = KaehlerDifferential.D k _ (r' j) := by
    have key : ∀ {A A' : CommAlgCat.{u} k}, A = A' → ∀ (s : Fin d → A)
        (c : Module.Basis (Fin d) A Ω[A⁄k]), (∀ j, c j = KaehlerDifferential.D k A (s j)) →
        ∃ (s' : Fin d → A') (c' : Module.Basis (Fin d) A' Ω[A'⁄k]),
          ∀ j, c' j = KaehlerDifferential.D k A' (s' j) := by
      rintro A _ rfl s c hc
      exact ⟨s, c, hc⟩
    exact key (sheafHomologyIn_ring (d : ℤ) hR _) r b hb
  obtain ⟨hvan, hbij'⟩ := homology_of_trace_diagonal (hq := hq) hT hpt hdiag y hy _ hR hdisc r' b'
    hb' adjD v hv a oX hΦ
  obtain ⟨h₁, -, h₂⟩ := hfam ⟨y, hy⟩ _ hR r' b' hb'
  exact ⟨hbij ⟨y, hy⟩ h₁ h₂
    (bijective_map_eqToHom_comp (sheafHomologyIn (d : ℤ) X) _ q.symm a hbij'), hvan⟩

set_option maxHeartbeats 800000 in
/-- **The dualising sheaf of a smooth proper scheme over a point.** -/
theorem exists_dualising_sheaf {X Y : Prestack k} (f : X ⟶ Y) (hXs : IsSchemeAlmostFiniteType X)
    (hYs : IsSchemeAlmostFiniteType Y) (hcl : IsClassical X)
    (hpt : InfinityCat.IsEquivalence Y.proj)
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
    (he : IsUnderlyingScheme X.obj X₀ e) {d : ℕ}
    (hd : AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom)
    (hcoh : ∀ (G : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)),
      Nonempty (InfinityCat.Adjunction (qcatPullback hq f) G) →
        ∀ x ∈ coherentObjects X, G.hom.app _ x ∈ coherentObjects Y)
    (hdual : ∀ (G : underlyingQCat (qcohMonoidal hq X) ⟶
        underlyingQCat (qcohMonoidal hq (fibreProduct f f))),
      Nonempty (InfinityCat.Adjunction (qcatPullback hq (selfDiagonal f)) G) →
        ∀ z, (qcohMonoidal hq X).IsUnitObject z →
          InfinityCat.IsDualisable (qcohProj (fibreProduct f f)) (G.hom.app _ z)) :
    ∃ O : (coherentSheaves Y) _⦋0⦌, InfinityCat.IsUnitVertex (qcohProj Y) O.1.1 ∧
      ∃ ω : (coherentSheaves X) _⦋0⦌, IsCanonicalSheafInDegree X d d ω.1 ∧
        ∀ hX hY (fqc : (⟨(QCoh X : SSet.{u + 1}), hX⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(QCoh Y : SSet.{u + 1}), hY⟩),
          Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc) →
          ∃ ε : SSet.hoObj (fqc.hom.app _ ω.1) ⟶ SSet.hoObj O.1, ∀ c : (coherentSheaves X) _⦋0⦌,
            Function.Bijective fun g : SSet.hoObj c.1 ⟶ SSet.hoObj ω.1 =>
              (SSet.hoFunctor.map fqc.hom).toFunctor.map g ≫ ε := by
  have hXp := hXs.isPerfectArtinStack
  have hYp := hYs.isPerfectArtinStack
  obtain ⟨Γ, adjπ, Δ', adjC, E, ε, hε, τ, hτ⟩ := exists_dualising_setup.{u, u + 1, u + 1} hq f hXs
    hcl hpt hXp hYp hcoh hdual
  obtain ⟨GΔ, adjΔ, -⟩ := exists_pushforward_perfect hq (selfDiagonal f) hXp
    (fibreProduct.isPerfectArtinStack hq f f hXp hXp hYp)
  let adjD : mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f))) ⊣ HoCat.functor GΔ :=
    adjΔ.homotopyCategoryAdjunction
  let v := adjD.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf (selfDiagonal f)))
  have hv := (adjD.homEquiv_counit _ _ v).symm.trans ((adjD.homEquiv _ _).symm_apply_apply _)
  obtain ⟨ω, i, a, oX, hΦ⟩ := exists_trace_classes_structureSheaf hq f adjC τ hτ adjD v hv
  have hω : IsCanonicalSheafInDegree X d d ω :=
    isCanonicalSheafInDegree_of_trace hq hXs hcl hpt he hd adjD v hv a oX hΦ
  exact exists_duality_pairing hq f hpt adjπ ε hε
    ⟨ω, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      (mem_coherentObjects_of_hasCanonicalHomology hXs.isAlmostFiniteType hω.2)⟩ hω i

end DerivedGeometry.Prestack

end
