import Canon.Lemmas.AffineGroup.Torsor.ColimitDescent
import Canon.Lemmas.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.EtaleGroup
import Canon.Lemmas.DerivedGeometry.Laft.ComponentsPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.Filtered.GroupoidColimit
import Canon.Lemmas.FurtherNotions.PointCompact.Point

/-!
# Torsors under étale groups are locally almost of finite type

The torsors under an étale group over an animated algebra depend on its components only, so they
form a convergent prestack.  Those over a filtered colimit of algebras come from a stage, and so do
their maps, hence the prestack takes filtered colimits of truncated algebras to colimits.

## Main results

* `DerivedGeometry.torsorPrestack.isLocallyAlmostOfFiniteType`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityCat HopfAlgebra

noncomputable section

attribute [local instance] uliftCategory

/-- A torsor under an étale group is trivial over itself, which is étale over the base. -/
theorem HopfAlgebra.AffineTorsor.isLocallyTrivial_of_etale {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Etale k H] [CommRing B] [Algebra k B] (U : AffineTorsor k H B) :
    U.IsLocallyTrivial := by
  have hF := U.isTorsor.faithfullyFlat
  have hE := U.isTorsor.etale
  let f := IsScalarTower.toAlgHom k B U.A
  let e := U.baseChangeHom f
  obtain ⟨s, ⟨-, hs⟩, -⟩ := e.existsUnique_algHom (AlgHom.id k U.A) (AlgHom.id k U.A) fun _ => rfl
  obtain ⟨φ, -⟩ := exists_hom_unit_of_section (U.baseChange f)
    { s with commutes' := fun b => DFunLike.congr_fun hs b }
  exact ⟨U.A, inferInstance, inferInstance, f, RingHom.etale_algebraMap.mpr hE,
    RingHom.faithfullyFlat_algebraMap_iff.mpr hF, _, ⟨e⟩, ⟨φ⟩⟩

namespace DerivedGeometry.torsorPrestack

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The torsors over an animated algebra depend on its components only. -/
theorem isConvergent : (torsorPrestack k H).IsConvergent :=
  Prestack.isConvergent_of_isPullback_piZero
    (V := Over.mk (nerveMap (LocallyTrivialTorsor.forget k H)))
    (leftFibrations_nerveMap_of_existsUnique _ (ClassicalPrestack.torsors k H).exists_lift
      (ClassicalPrestack.torsors k H).existsUnique_factor) (𝟙 _)
    ((Category.comp_id (animatedAlgebras.piZero k)).symm ▸ isPullback_torsor k H)

variable {k H} {J : Type (u + 1)} [Category.{u} J] [IsFiltered J] [EssentiallySmall.{u} J]
  {F : J ⥤ CommAlgCat.{u} k} {c : Cocone F}

/-- A map of torsors over a map of algebras has that map under it. -/
theorem base_eq_of_isHomLift {a b : LocallyTrivialTorsor k H} {φ : a ⟶ b}
    {f : (LocallyTrivialTorsor.forget k H).obj a ⟶ (LocallyTrivialTorsor.forget k H).obj b}
    (h : (LocallyTrivialTorsor.forget k H).IsHomLift f φ) : f = φ.base :=
  have := h
  IsHomLift.eq_of_isHomLift (LocallyTrivialTorsor.forget k H) f φ

/-- **Torsors under an étale group take filtered colimits of algebras to colimits.** -/
theorem isWeakEquivalence_start [Algebra.Etale k H] (hc : IsColimit c) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd (nerveMap (LocallyTrivialTorsor.forget k H))
        (snd (Δ[0] : SSet.{u + 1}) (nerve J) ▷ Δ[1] ≫ nerveCocone c)) ι₀) := by
  refine Eventual.isWeakEquivalence_start_of_groupoid (LocallyTrivialTorsor.forget k H) c
    (ClassicalPrestack.torsors k H).exists_lift (ClassicalPrestack.torsors k H).existsUnique_factor
    (fun y hy => ?_) (fun {j a b y} m m' hm hm' => ?_)
    (fun {i j} f {a b y} χ χ' m hχ hχ' hm h => ?_)
  · obtain ⟨B, T, hT⟩ := y
    change B = c.pt at hy
    subst hy
    obtain ⟨j, T', ⟨e⟩⟩ := AffineTorsor.exists_stage hc T
    let a : LocallyTrivialTorsor k H := ⟨F.obj j, T', T'.isLocallyTrivial_of_etale⟩
    let m : a ⟶ ⟨c.pt, T, hT⟩ := ⟨c.ι.app j, e⟩
    exact ⟨j, a, m, IsHomLift.map (LocallyTrivialTorsor.forget k H) m⟩
  · obtain ⟨A, P, hP⟩ := a
    obtain ⟨A', Q, hQ⟩ := b
    obtain ⟨B, X, hX⟩ := y
    obtain rfl : A = F.obj j :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain rfl : A' = F.obj j :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m'
    obtain rfl : B = c.pt :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain ⟨mb, mm⟩ := m
    obtain ⟨mb', mm'⟩ := m'
    obtain rfl : c.ι.app j = mb := base_eq_of_isHomLift hm
    obtain rfl : c.ι.app j = mb' := base_eq_of_isHomLift hm'
    obtain ⟨l, f, X', g, g', t, hg, hg'⟩ := AffineTorsor.Hom.exists_stage_cospan hc mm mm'
    let d : LocallyTrivialTorsor k H := ⟨F.obj l, X', hP.of_hom g⟩
    let φ : (⟨F.obj j, P, hP⟩ : LocallyTrivialTorsor k H) ⟶ d := ⟨F.map f, g⟩
    let ψ : (⟨F.obj j, Q, hQ⟩ : LocallyTrivialTorsor k H) ⟶ d := ⟨F.map f, g'⟩
    let n : d ⟶ ⟨c.pt, X, hX⟩ := ⟨c.ι.app l, t⟩
    exact ⟨l, f, d, φ, ψ, n, IsHomLift.map (LocallyTrivialTorsor.forget k H) φ,
      IsHomLift.map (LocallyTrivialTorsor.forget k H) ψ,
      IsHomLift.map (LocallyTrivialTorsor.forget k H) n,
      LocallyTrivialTorsor.Hom.ext (c.w f) hg, LocallyTrivialTorsor.Hom.ext (c.w f) hg'⟩
  · obtain ⟨A, P, hP⟩ := a
    obtain ⟨A', Q, hQ⟩ := b
    obtain ⟨B, X, hX⟩ := y
    obtain rfl : A = F.obj i :=
      IsHomLift.domain_eq (LocallyTrivialTorsor.forget k H) (F.map f) χ
    obtain rfl : A' = F.obj j :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (F.map f) χ
    obtain rfl : B = c.pt :=
      IsHomLift.codomain_eq (LocallyTrivialTorsor.forget k H) (c.ι.app j) m
    obtain ⟨χb, g⟩ := χ
    obtain ⟨χb', g'⟩ := χ'
    obtain ⟨mb, t⟩ := m
    obtain rfl : F.map f = χb := base_eq_of_isHomLift hχ
    obtain rfl : F.map f = χb' := base_eq_of_isHomLift hχ'
    obtain rfl : c.ι.app j = mb := base_eq_of_isHomLift hm
    obtain ⟨l, u', hu⟩ := AffineTorsor.Hom.exists_stage_eq hc g g' t
      (congrArg (fun z : LocallyTrivialTorsor.Hom _ _ => z.map.toAlgHom) h)
    let d : LocallyTrivialTorsor k H :=
      ⟨F.obj l, Q.baseChange (F.map u').hom, hQ.of_hom (Q.baseChangeHom (F.map u').hom)⟩
    let s : (⟨F.obj j, Q, hQ⟩ : LocallyTrivialTorsor k H) ⟶ d :=
      ⟨F.map u', Q.baseChangeHom (F.map u').hom⟩
    exact ⟨l, u', d, s, IsHomLift.map (LocallyTrivialTorsor.forget k H) s,
      LocallyTrivialTorsor.Hom.ext rfl hu⟩

variable (k H) [Algebra.Etale k H]

/-- The torsors take filtered colimits of truncated animated algebras to colimits. -/
theorem preservesFilteredColimitsOfTruncated (n : ℕ) :
    Prestack.PreservesFilteredColimitsOfTruncated n (torsorPrestack k H) := by
  intro J _ _ h x hh
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart _ _ rfl).1 ?_)
  refine (Eventual.isWeakEquivalence_start_comp_iff (isPullback_torsor k H) _).2 ?_
  let e : nerve (ULift.{u + 1} J) ≅ nerve (AsSmall.{u + 1} J) :=
    { hom :=
        { app := fun d => ↾fun x => ((x : ComposableArrows (ULift.{u + 1} J) d.unop.len) ⋙
            ULift.downFunctor ⋙ AsSmall.up :)
          naturality := fun _ _ _ => rfl }
      inv :=
        { app := fun d => ↾fun x => ((x : ComposableArrows (AsSmall.{u + 1} J) d.unop.len) ⋙
            AsSmall.down ⋙ ULift.upFunctor :)
          naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have hc := FurtherNotions.isColimitCocone_whiskerRight_of_iso e
    (animatedAlgebras.isColimitCocone_comp_piZero hh)
  obtain ⟨c, hc', hx⟩ := exists_nerveCocone_eq _ _ (nerveMap_functorOfNerveMap _).symm hc.1
  rw [← hc', ← hx] at hc
  obtain ⟨hc⟩ := (isColimitCocone_nerveCocone_iff c).1 hc
  have : IsFiltered (ULift.{u + 1} J) := IsFiltered.of_equivalence ULift.equivalence
  have : EssentiallySmall.{u} (ULift.{u + 1} J) :=
    (essentiallySmall_congr ULift.equivalence).1 inferInstance
  have : IsIso (snd (Δ[0] : SSet.{u + 1}) (nerve (ULift.{u + 1} J))) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  have key : ∀ m, m = snd (Δ[0] : SSet.{u + 1}) (nerve (ULift.{u + 1} J)) ▷ Δ[1] ≫ nerveCocone c →
      HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd (nerveMap (LocallyTrivialTorsor.forget k H)) m) ι₀) := by
    rintro _ rfl
    exact isWeakEquivalence_start hc
  refine FurtherNotions.isWeakEquivalence_start_of_iso
    (asIso (snd (Δ[0] : SSet.{u + 1}) (nerve (ULift.{u + 1} J))) ≪≫ e) (key _ ?_)
  exact (comp_whiskerRight_assoc _ _ _ _).trans (congrArg (_ ≫ ·) hc'.symm)

/-- **Torsors under an étale group are locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType : (torsorPrestack k H).IsLocallyAlmostOfFiniteType :=
  ⟨isConvergent k H, preservesFilteredColimitsOfTruncated k H⟩

end DerivedGeometry.torsorPrestack

end
