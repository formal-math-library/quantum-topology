/-
Embedded and abstract dotted cobordisms are the same, over any ring.
-/
import Canon.Lemmas.BarNatan.DisksBasis
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.EmbeddedDotted.Functor
import Canon.Lemmas.BarNatan.EmbeddedDotted.TwoDots
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.BijectiveMap
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalValue
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve

/-!
# Embedded and abstract dotted cobordisms

Bar-Natan's category of dotted cobordisms that are embedded in the cylinder over the disc, modulo
the local relations, is equivalent to the category `Cob3Dotl R k` of abstract ones, for every finite
set of boundary points and every commutative ring `R`: forgetting the embedding is an equivalence.

## Main results

* `BarNatan.EmbeddedCob3Dotl.ForgetsEmbedding.bijective_map`: full and faithful.
* `BarNatan.EmbeddedCob3Dotl.exists_forgetsEmbedding_isEquivalence`: the equivalence.
-/

open CategoryTheory Set Function ComparisonTheorems.WehrliEmbedded FurtherNotions

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {k : ℕ}

namespace EmbeddedCob3Dotl

/-- The classes of surfaces respect isotopies and the relations. -/
theorem isLocalValue_homMk {P : Set ℂ} (O O' : EmbeddedCob3Dotl R P) :
    IsLocalValue (homMk (R := R) (O := O) (O' := O')) where
  eq_of_isotopic := homMk_eq_of_isotopic
  eq_zero := homMk_eq_zero
  eq_of_sphere := homMk_eq_of_sphere
  eq_add := homMk_eq_add

variable {p : Fin k → ℂ} {F : EmbeddedCob3Dotl R (range p) ⥤ Cob3Dotl R k}

/-- **A functor that forgets the embedding is full and faithful.** -/
theorem ForgetsEmbedding.bijective_map (hF : ForgetsEmbedding p F) [F.Additive] [F.Linear R]
    (hp : Injective p) (O O' : EmbeddedCob3Dotl R (range p)) :
    Bijective (F.map : (O ⟶ O') → (F.obj O ⟶ F.obj O')) := by
  obtain ⟨γ, hγ, hF⟩ := hF
  have hv := isLocalValue_homMk O O'
  obtain ⟨C, hC, hC'⟩ := exists_isCobordism O.curve.2 O'.curve.2
  obtain ⟨τ, hτ, hτ'⟩ := hv.theory.exists_oddFamily isConnected_interior_solidCylinder
  obtain ⟨ι, A, D, x, E, hD, hDA, hA, hx, hE, hEx, hspan⟩ :=
    hv.exists_lidded ⟨C, ∅, hC, hC', finite_empty, empty_subset _⟩ hτ'
  obtain ⟨σ, hσ⟩ := exists_equiv_isDisks_of_lids hp (hγ O) (hγ O') (hE ∅ ▸ (E ∅).isCobordism) hD hDA
    hA hx
  -- the functor on the surfaces with lids
  have hFE : ∀ s, F.map (homMk (E s)) = Cob3Dotl.homMk R (σ s).1 := fun s => by
    obtain ⟨C, hC, h⟩ := hF O O' (E s)
    rw [hE, hEx] at hC
    rw [h, hC.unique (hγ O) (hγ O') (hσ s)]
  let b := (Cob3Dotl.disksBasis R (Cob3Dotl.smoothing R (F.obj O))
    (Cob3Dotl.smoothing R (F.obj O'))).reindex σ.symm
  have hb : ∀ s, b s = Cob3Dotl.homMk R (σ s).1 := fun s =>
    (Module.Basis.reindex_apply _ _ _).trans (Cob3Dotl.disksBasis_apply _ _ _ _)
  refine bijective_of_basis (F.mapLinearMap R) b (v := fun s => homMk (E s)) (fun f _ => ?_)
    fun s => (hFE s).trans (hb s).symm
  -- these surfaces span the morphisms
  refine Submodule.span_le.2 (range_subset_iff.2 fun X => ?_) (mem_span_homMk f)
  refine (AddSubgroup.closure_le (Submodule.span R _).toAddSubgroup).2 ?_ (hspan X)
  rintro _ ⟨s, n, rfl⟩
  obtain ⟨e, he⟩ := hτ (E s) n
  rcases n with - | n
  · have h0 : homMk (R := R) (τ (E s) 0) = homMk (E s) := he.cls_eq
    exact h0 ▸ Submodule.subset_span (mem_range_self s)
  · have h0 : homMk (R := R) (τ (E s) (n + 1)) = 0 :=
      he.cls_eq_zero_of_two_le (fun he hpq h => homMk_eq_zero_of_two_dots
        ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ hpq ⟨h.1, h.2⟩) (by omega)
    exact h0 ▸ zero_mem _

/-- **A functor that forgets the embedding is essentially surjective.** -/
theorem ForgetsEmbedding.essSurj (hF : ForgetsEmbedding p F) (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Injective p) (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) : F.EssSurj where
  mem_essImage Y := by
    obtain ⟨T, hT, hTX⟩ := exists_isSmoothing_nonempty_iso hp hinj h (Cob3Dotl.smoothing R Y)
    obtain ⟨γ, hγ, -⟩ := hF
    let O : EmbeddedCob3Dotl R (range p) := ⟨Free.of R ⟨T, hT⟩⟩
    obtain ⟨a⟩ := hTX _ _ (hγ O)
    exact ⟨O, ⟨(ShiftedDotted.forget R k).mapIso (ShiftedDotted.isoOfIso R a (rfl : (0 : ℤ) = 0))⟩⟩

/-- **Embedded and abstract dotted cobordisms are the same.**  Let the points `exp (i θ j)`, for
`j` in `Fin k`, be distinct points of the unit circle, numbered counterclockwise.  Forgetting the
embedding is an equivalence from the category of dotted cobordisms that are embedded in the cylinder
over the disc with these boundary points, modulo the local relations, to the category `Cob3Dotl R k`
of abstract dotted cobordisms, linear over the commutative ring `R`. -/
theorem exists_forgetsEmbedding_isEquivalence (R : Type) [CommRing R] {θ : Fin k → ℝ}
    (hθ : StrictMono θ) (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ F : EmbeddedCob3Dotl R (range fun j => Complex.exp (θ j * Complex.I)) ⥤ Cob3Dotl R k,
      ForgetsEmbedding (fun j => Complex.exp (θ j * Complex.I)) F ∧ F.Additive ∧ F.Linear R ∧
        F.IsEquivalence := by
  obtain ⟨hp, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, hA, hL⟩ := exists_forgetsEmbedding R hinj hside
  have hfull : F.Full := ⟨(hF.bijective_map hinj _ _).2⟩
  have hfaithful : F.Faithful := ⟨fun h => (hF.bijective_map hinj _ _).1 h⟩
  have := hF.essSurj hp hinj hside
  exact ⟨F, hF, hA, hL, { }⟩

end EmbeddedCob3Dotl

end BarNatan
