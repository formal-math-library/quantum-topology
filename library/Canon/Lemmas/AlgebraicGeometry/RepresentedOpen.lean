import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Affine open subschemes recognised on points in algebras

A point of a scheme over `k` in an algebra `A` is an open immersion as soon as maps out of `A` are
determined by their points and, along every point in an algebra `B`, factoring through it is an
open condition on the spectrum of `B`.

## Main results

* `AlgebraicGeometry.Scheme.isOpenImmersion_of_forall_opens`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} {X : Over (Spec k)} {A : CommAlgCat.{u} k}
  {f : (algSpec k).obj (op A) ⟶ X}

/-- A point through which maps of algebras are determined is a monomorphism of schemes. -/
theorem mono_left_of_forall_algHom_ext
    (h : ∀ (B : CommAlgCat.{u} k) (g g' : A ⟶ B),
      (algSpec k).map g.op ≫ f = (algSpec k).map g'.op ≫ f → g = g') : Mono f.left := by
  refine ⟨fun {T} a b e => T.affineCover.hom_ext _ _ fun i => ?_⟩
  let T' : Over (Spec k) := Over.mk (a ≫ ((algSpec k).obj (op A)).hom)
  let a' : T' ⟶ (algSpec k).obj (op A) := Over.homMk a rfl
  let b' : T' ⟶ (algSpec k).obj (op A) := Over.homMk b (by
    change b ≫ _ = a ≫ _
    rw [← Over.w f, ← Category.assoc, ← Category.assoc, e])
  obtain ⟨alg, s, hs⟩ := exists_point_left_eq (Z := T') (T.affineCover.f i)
  obtain ⟨⟨g⟩, hg⟩ := (algSpec k).map_surjective (s ≫ a')
  obtain ⟨⟨g'⟩, hg'⟩ := (algSpec k).map_surjective (s ≫ b')
  have hf : a' ≫ f = b' ≫ f := Over.OverMorphism.ext e
  have hgg' : g = g' := h _ g g' ((congrArg (· ≫ f) hg).trans
    ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hf).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hg').symm))))
  subst hgg'
  have hab : s ≫ a' = s ≫ b' := hg.symm.trans hg'
  rw [← hs]
  exact congrArg CommaMorphism.left hab

/-- **Affine open subschemes, recognised on points.** -/
theorem isOpenImmersion_of_forall_opens
    (hinj : ∀ (B : CommAlgCat.{u} k) (g g' : A ⟶ B),
      (algSpec k).map g.op ≫ f = (algSpec k).map g'.op ≫ f → g = g')
    (hopen : ∀ (B : CommAlgCat.{u} k) (s : (algSpec k).obj (op B) ⟶ X),
      ∃ W : TopologicalSpace.Opens (PrimeSpectrum B), ∀ (C : CommAlgCat.{u} k) (h : B ⟶ C),
        (∃ g : A ⟶ C, (algSpec k).map g.op ≫ f = (algSpec k).map h.op ≫ s) ↔
          Set.range (PrimeSpectrum.comap h.hom.toRingHom) ⊆ (W : Set _)) :
    IsOpenImmersion f.left := by
  have : Mono f.left := mono_left_of_forall_algHom_ext hinj
  let ι := {p : Σ B : CommAlgCat.{u} k, (algSpec k).obj (op B) ⟶ X //
    IsOpenImmersion p.2.left ∧ ∃ g : A ⟶ p.1, (algSpec k).map g.op ≫ f = p.2}
  let U : ι → X.left.Opens := fun p => @Scheme.Hom.opensRange _ _ p.1.2.left p.2.1
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion) U ?_ fun p => ?_
  · rintro _ ⟨(q : PrimeSpectrum A), rfl⟩
    obtain ⟨j, y, hy⟩ := X.left.affineOpenCover.openCover.exists_eq (f.left q)
    obtain ⟨alg, s, hs⟩ := exists_point_left_eq (Z := X) (X.left.affineOpenCover.f j)
    let B : CommAlgCat.{u} k := @CommAlgCat.of k _ (X.left.affineOpenCover.X j) _ alg
    have hso : IsOpenImmersion s.left := by rw [hs]; exact X.left.affineOpenCover.map_prop j
    obtain ⟨W, hW⟩ := hopen B s
    let K : CommAlgCat.{u} k := CommAlgCat.of k q.asIdeal.ResidueField
    let res : A ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A q.asIdeal.ResidueField)
    have hres : Set.range (PrimeSpectrum.comap res.hom.toRingHom) = {q} :=
      PrimeSpectrum.residueField_comap q
    have hsub : Set.range ((algSpec k).map res.op ≫ f).left ⊆ Set.range s.left := by
      rintro _ ⟨z, rfl⟩
      refine ⟨y, ?_⟩
      have hz : ((algSpec k).map res.op).left z = q := hres.subset ⟨z, rfl⟩
      rw [Over.comp_left, Scheme.Hom.comp_apply, hz]
      exact (congrArg (fun m : _ ⟶ X.left => m y) hs).trans hy
    let l : (algSpec k).obj (op K) ⟶ (algSpec k).obj (op B) :=
      Over.homMk (IsOpenImmersion.lift s.left ((algSpec k).map res.op ≫ f).left hsub) (by
        rw [← Over.w s, IsOpenImmersion.lift_fac_assoc, Over.w])
    obtain ⟨h, hh⟩ := (algSpec k).map_surjective l
    have hls : (algSpec k).map h ≫ s = (algSpec k).map res.op ≫ f := by
      rw [hh]
      exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hW' := (hW K h.unop).1 ⟨res, by rw [Quiver.Hom.op_unop, hls]⟩
    obtain ⟨z⟩ : Nonempty (PrimeSpectrum K) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
    let z' : PrimeSpectrum B := PrimeSpectrum.comap h.unop.hom.toRingHom z
    have hz' : z' ∈ W := hW' ⟨z, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, hza, haW⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
      |>.exists_subset_of_mem_open hz' W.isOpen
    let C : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away a)
    let loc : B ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away a))
    have hloc : Set.range (PrimeSpectrum.comap loc.hom.toRingHom) =
        (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum B)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
    obtain ⟨g, hg⟩ := (hW C loc).2 (hloc.trans_subset haW)
    have : IsOpenImmersion ((algSpec k).map loc.op).left :=
      IsOpenImmersion.of_isLocalization a
    let p : ι := ⟨⟨C, (algSpec k).map loc.op ≫ s⟩, by
      rw [Over.comp_left]
      exact inferInstanceAs (IsOpenImmersion (_ ≫ _)), g, hg⟩
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨p, ?_⟩
    obtain ⟨c, hc⟩ := hloc.superset hza
    refine ⟨c, ?_⟩
    change s.left (PrimeSpectrum.comap loc.hom.toRingHom c) = _
    refine (congrArg (fun b : PrimeSpectrum B => s.left b) hc).trans ?_
    have hzq : ((algSpec k).map res.op).left z = q := hres.subset ⟨z, rfl⟩
    exact (congrArg (fun m => m.left z) hls).trans (congrArg f.left hzq)
  · obtain ⟨⟨B, s⟩, hs, g, hg⟩ := p
    change IsOpenImmersion (f.left ∣_ s.left.opensRange)
    rw [MorphismProperty.arrow_mk_iso_iff @IsOpenImmersion
      (morphismRestrictOpensRange f.left s.left)]
    have : Mono (pullback.snd f.left s.left) := inferInstance
    have : IsSplitEpi (pullback.snd f.left s.left) :=
      .mk' ⟨pullback.lift ((algSpec k).map g.op).left (𝟙 _) (by
          exact (congrArg CommaMorphism.left hg).trans (Category.id_comp _).symm),
        pullback.lift_snd _ _ _⟩
    have := isIso_of_mono_of_isSplitEpi (pullback.snd f.left s.left)
    infer_instance

end AlgebraicGeometry.Scheme

end
