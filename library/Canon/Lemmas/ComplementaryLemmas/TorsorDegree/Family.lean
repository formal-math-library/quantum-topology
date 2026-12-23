import Canon.Lemmas.ComplementaryLemmas.TorsorDegree
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents

/-!
# The degree of a family of principal bundles

A family of line bundles on a curve has one degree if its base is connected. So a family of
principal bundles with a connected base has a degree: the linear form that gives the degree of the
line bundle of each character.

## Main results

* `ComplementaryLemmas.TorsorDegree.existsUnique_hasFibreDegree`: the degree of a family of line bundles.
* `ComplementaryLemmas.TorsorDegree.existsUnique_familyDegree`: the degree of a family of torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open ClassicalLanglands.Picard

namespace ComplementaryLemmas.TorsorDegree

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S : Over (Spec (CommRingCat.of k))}

/-- Near each point of the base, a family of line bundles on a curve has one degree. -/
theorem exists_hasFibreDegree_near {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible) (q : S.left) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (j : U ⟶ S) (d : ℤ), IsOpenImmersion j.left ∧
      q ∈ Set.range j.left ∧
        HasFibreDegree ((Scheme.Modules.pullback (X ◁ j).left).obj L) d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨V, hV, hq, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top q)
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk (V.ι ≫ S.hom)
  have : IsAffine Y.left := hV
  obtain ⟨R, _, _, ⟨e⟩⟩ := nonempty_iso_specOver Y
  let i : Y ⟶ S := Over.homMk V.ι
  let j := e.inv ≫ i
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (e.inv.left ≫ i.left))
  obtain ⟨p, hp⟩ : ∃ p : PrimeSpectrum R, j.left p = q := by
    refine ⟨e.hom.left ⟨q, hq⟩, ?_⟩
    change (e.hom ≫ e.inv ≫ i).left ⟨q, hq⟩ = q
    rw [e.hom_inv_id_assoc]
    rfl
  obtain ⟨n, c, d, hc, hd⟩ := C.exists_degree_idempotents (R := R) ⟨_, hL.pullback (X ◁ j).left⟩
  obtain ⟨l, hl⟩ : ∃ l, c l ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.one_notMem (hc.complete ▸ sum_mem fun l _ => h l)
  let f := IsScalarTower.toAlgHom k R (Localization.Away (c l))
  have : IsOpenImmersion (specOverMap f).left := IsOpenImmersion.of_isLocalization (R := R) (c l)
  refine ⟨_, specOverMap f ≫ j, d l, ?_, ?_, (hd l _ f ?_).of_iso (pullbackWhiskerIso _ _ L)⟩
  · rw [Over.comp_left]
    infer_instance
  · obtain ⟨r, hr⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away (c l))
      (c l)).ge hl
    exact ⟨r, (congrArg j.left hr).trans hp⟩
  · exact (IsIdempotentElem.iff_eq_one_of_isUnit (IsLocalization.Away.algebraMap_isUnit _)).1
      ((hc.idem l).map f)

/-- **The degree of a family of line bundles** on a curve: if the base is connected, then all fibres
have the same degree. -/
theorem existsUnique_hasFibreDegree [ConnectedSpace S.left] {L : (X ⊗ S).left.Modules}
    (hL : L.IsInvertible) : ∃! d, HasFibreDegree L d := by
  choose U j d hj hq hd using exists_hasFibreDegree_near hL
  have key (q r : S.left) (hr : r ∈ Set.range (j q).left) (K : Type u) [Field K]
      (b : Spec (.of K) ⟶ Spec (.of k)) (s : Over.mk b ⟶ S) (hs : Set.range s.left ⊆ {r}) :
      ((Scheme.Modules.pullback (X ◁ s).left).obj L).HasLineDegree (snd X (Over.mk b)).left
        (d q) := by
    have := hj q
    have h : Set.range s.left ⊆ Set.range (j q).left := hs.trans (Set.singleton_subset_iff.2 hr)
    let t : Over.mk b ⟶ U q := Over.homMk (IsOpenImmersion.lift (j q).left s.left h) (by
      rw [← Over.w (j q), IsOpenImmersion.lift_fac_assoc, Over.w s])
    have ht : t ≫ j q = s := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    exact ht ▸ (hd q K b t).of_iso (pullbackWhiskerIso t (j q) L)
  have hloc : IsLocallyConstant d := (IsLocallyConstant.iff_exists_open _).2 fun q => by
    have := hj q
    refine ⟨_, (j q).left.isOpenEmbedding.isOpen_range, hq q, fun r hr => ?_⟩
    let s : Over.mk (S.left.fromSpecResidueField r ≫ S.hom) ⟶ S :=
      Over.homMk (S.left.fromSpecResidueField r)
    have hs : Set.range s.left ⊆ {r} := (S.left.range_fromSpecResidueField r).le
    exact Scheme.Modules.HasLineDegree.eq (hL.pullback _)
      (key r r (hq r) (S.left.residueField r) _ s hs) (key q r hr (S.left.residueField r) _ s hs)
  obtain ⟨q⟩ := ‹ConnectedSpace S.left›.toNonempty
  have hq' : HasFibreDegree L (d q) := fun K _ b s => by
    have : Unique (Over.mk b).left := inferInstanceAs (Unique (PrimeSpectrum K))
    rw [hloc.apply_eq_of_preconnectedSpace q (s.left default)]
    exact key _ _ (hq _) K b s Set.range_unique.le
  exact ⟨d q, hq', fun d' h => h.eq hL q hq'⟩

/-- **The degree of a family of torsors** on a curve: if the base is connected, then the degrees of
the line bundles on the fibres are one linear form on the characters. -/
theorem existsUnique_familyDegree [ConnectedSpace S.left] {H : Type u} [CommRing H]
    [HopfAlgebra k H]
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)) :
    ∃! d : Additive (GroupLike k H) →+ ℤ, ∀ χ, HasFibreDegree (line P χ) (d (.ofMul χ)) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨q⟩ := ‹ConnectedSpace S.left›.toNonempty
  choose d hd using fun χ => (existsUnique_hasFibreDegree (isInvertible_line P χ)).exists
  refine ⟨AddMonoidHom.mk' (fun χ => d χ.toMul) fun χ χ' => ?_, hd, fun d' hd' =>
    AddMonoidHom.ext fun χ => (hd' χ.toMul).eq (isInvertible_line P χ.toMul) q (hd χ.toMul)⟩
  obtain ⟨i⟩ := nonempty_line_mul P χ.toMul χ'.toMul
  exact (hd _).eq (isInvertible_line P _) q (((hd χ.toMul).tensorObj C (hd χ'.toMul)
    (isInvertible_line P _) (isInvertible_line P _)).of_iso i)

end ComplementaryLemmas.TorsorDegree
