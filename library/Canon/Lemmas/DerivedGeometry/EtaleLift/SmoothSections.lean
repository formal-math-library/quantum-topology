import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothLifts
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.RingTheory.SmoothEtaleSection

/-!
# Smooth maps of animated algebras have sections étale locally

A map out of the source of a smooth map `A → C` of animated algebras extends to `C` when its
effect on `π₀` does.  A prime of `π₀ A` in the image of `C` has a basic open neighbourhood over
which the smooth `π₀ C` has a point in an étale covering, so the localisation of `A` there has an
étale covering to which `C` maps under `A`.

## Main results

* `Algebra.Smooth.exists_away_etale_faithfullyFlat_algHom`: the case of rings.
* `DerivedGeometry.animatedAlgebras.exists_compStruct_of_isSmooth`: maps out of a smooth map.
* `DerivedGeometry.animatedAlgebras.exists_etale_covering_section`: the local sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace Algebra.Smooth

variable (k : Type*) [Field k] [Infinite k] {R A : Type u} [CommRing R] [Algebra k R]
  [CommRing A] [Algebra R A] [Algebra.Smooth R A]

include k in
/-- Near the image of a prime of a smooth algebra, the algebra has a point in an étale covering of
a basic open. -/
theorem exists_away_etale_faithfullyFlat_algHom (q : PrimeSpectrum A) :
    ∃ r : R, r ∉ (PrimeSpectrum.comap (algebraMap R A) q).asIdeal ∧
      ∃ (S : Type u) (_ : CommRing S) (φ : Localization.Away r →+* S) (θ : A →+* S),
        φ.Etale ∧ φ.FaithfullyFlat ∧
          θ.comp (algebraMap R A) = φ.comp (algebraMap R (Localization.Away r)) := by
  obtain ⟨S₀, _, _, _, hp, ⟨ψ⟩⟩ := exists_etale_algHom_over_prime k (R := R) q
  obtain ⟨_, ⟨r, rfl⟩, hr, hrU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open hp
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := R)
        (S := S₀)).isOpen_range
  refine ⟨r, hr, Localization.Away (algebraMap R S₀ r), inferInstance, ?_⟩
  have hu : IsUnit (((algebraMap S₀ (Localization.Away (algebraMap R S₀ r))).comp
      (algebraMap R S₀)) r) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap R S₀ r)
  let φ : Localization.Away r →+* Localization.Away (algebraMap R S₀ r) :=
    IsLocalization.Away.lift r hu
  let _ : Algebra (Localization.Away r) (Localization.Away (algebraMap R S₀ r)) := φ.toAlgebra
  have hφ : ∀ x, φ (algebraMap R _ x) =
      algebraMap S₀ (Localization.Away (algebraMap R S₀ r)) (algebraMap R S₀ x) :=
    IsLocalization.Away.lift_eq r hu
  have : IsScalarTower R (Localization.Away r) (Localization.Away (algebraMap R S₀ r)) :=
    .of_algebraMap_eq fun x => ((hφ x).trans (IsScalarTower.algebraMap_apply R S₀ _ x).symm).symm
  have : Algebra.Etale R (Localization.Away r) := .of_isLocalizationAway r
  have : Algebra.Etale S₀ (Localization.Away (algebraMap R S₀ r)) :=
    .of_isLocalizationAway (algebraMap R S₀ r)
  have : Algebra.Etale R (Localization.Away (algebraMap R S₀ r)) := .comp R S₀ _
  have hEt : Algebra.Etale (Localization.Away r) (Localization.Away (algebraMap R S₀ r)) :=
    .of_restrictScalars R _ _
  refine ⟨φ, (algebraMap S₀ (Localization.Away (algebraMap R S₀ r))).comp ψ.toRingHom,
    hEt, ?_, RingHom.ext fun x => ?_⟩
  · refine Module.FaithfullyFlat.of_comap_surjective fun P => ?_
    have hPr : r ∉ (PrimeSpectrum.comap (algebraMap R (Localization.Away r)) P).asIdeal := by
      have h := Set.mem_range_self (f := PrimeSpectrum.comap (algebraMap R (Localization.Away r))) P
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r] at h
      exact h
    obtain ⟨s, hs⟩ := hrU hPr
    obtain ⟨t, ht⟩ : s ∈ Set.range
        (PrimeSpectrum.comap (algebraMap S₀ (Localization.Away (algebraMap R S₀ r)))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ (algebraMap R S₀ r)]
      exact fun h => hPr (hs ▸ h)
    refine ⟨t, PrimeSpectrum.localization_comap_injective (Localization.Away r)
      (Submonoid.powers r) ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, ← hs, ← ht, ← PrimeSpectrum.comap_comp_apply]
    exact congrArg (fun f : R →+* _ => PrimeSpectrum.comap f t) (RingHom.ext hφ)
  · exact (congrArg (algebraMap S₀ _) (ψ.commutes x)).trans (hφ x).symm

end Algebra.Smooth

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [Field k] [CharZero k]

open SSet.Truncated.HomotopyCategory (homMk)

/-- **Maps out of a smooth map** of animated algebras are given by their effect on `π₀`. -/
theorem exists_compStruct_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A C B : (animatedAlgebras k) _⦋0⦌} (e : Edge A C) (he : IsSmooth e.edge) (g : Edge A B)
    (φ : nerveEquiv ((piZero k).app _ C) ⟶ nerveEquiv ((piZero k).app _ B))
    (h : nerve.homEquiv (e.map (piZero k)) ≫ φ = nerve.homEquiv (g.map (piZero k))) :
    ∃ c : Edge C B, Nonempty (Edge.CompStruct e c g) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨α, hα⟩ := exists_ihomEdge_eq e.edge
  obtain ⟨β, hβ⟩ := exists_ihomEdge_eq g.edge
  let comp := fun γ : (animatedAlgebraMaps k) _⦋0⦌ =>
    MapEdge.component (evalHomotopy (animatedAlgebras k) (𝟙 _))
      (ι₀_evalHomotopy (C := animatedAlgebras k) (𝟙 (Δ[1] : SSet.{u + 1})))
      (ι₁_evalHomotopy (C := animatedAlgebras k) (𝟙 (Δ[1] : SSet.{u + 1}))) γ
  have hc : ∀ γ, (comp γ).edge = ihomEdge γ := component_evalHomotopy
  obtain rfl : (arrowEnd (animatedAlgebras k) 0).app _ α = A :=
    (comp α).src_eq.symm.trans ((congrArg _ ((hc α).trans hα)).trans e.src_eq)
  obtain rfl : (arrowEnd (animatedAlgebras k) 1).app _ α = C :=
    (comp α).tgt_eq.symm.trans ((congrArg _ ((hc α).trans hα)).trans e.tgt_eq)
  have hA : (arrowEnd (animatedAlgebras k) 0).app _ β =
      (arrowEnd (animatedAlgebras k) 0).app _ α :=
    (comp β).src_eq.symm.trans ((congrArg _ ((hc β).trans hβ)).trans g.src_eq)
  obtain rfl : (arrowEnd (animatedAlgebras k) 1).app _ β = B :=
    (comp β).tgt_eq.symm.trans ((congrArg _ ((hc β).trans hβ)).trans g.tgt_eq)
  have hcong : ∀ {a a' b : (animatedAlgebras k) _⦋0⦌} (u : Edge a b) (v : Edge a' b)
      (hab : a = a'), u.edge = v.edge →
      homMk (V := (truncation 2).obj (animatedAlgebras k)) u.toTruncated =
        eqToHom (congrArg hoObj hab) ≫ homMk v.toTruncated := by
    rintro a _ b u v rfl huv
    obtain rfl := Edge.ext huv
    exact (Category.id_comp _).symm
  obtain rfl : e = comp α := Edge.ext ((hc α).trans hα).symm
  let b := (nerve.homEquiv (C := CommAlgCat.{u} k)).symm φ
  obtain ⟨g₀, ⟨s⟩⟩ := InfinityCat.exists_compStruct ((comp α).map (piZero k)) b
  obtain rfl : g₀ = g.map (piZero k) := nerve.homEquiv.injective
    ((nerve.homEquiv_comp s).symm.trans
      ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ φ)).trans h))
  have hf : IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex α)) := by
    rw [← ihomEdge_eq_yonedaEquiv_homOfVertex, hα]
    exact he
  obtain ⟨m, hm, -⟩ := (liftsArrowMaps_of_isSmooth hT α hf).1 (hoObj β)
    (eqToHom (congrArg hoObj hA.symm)) (homMk b.toTruncated) (by
      refine ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).trans ?_
      rw [← Functor.map_comp]
      exact congrArg (hoFunctor.map (piZero k)).toFunctor.map
        (hcong g (comp β) hA.symm ((hc β).trans hβ).symm))
  obtain ⟨c, hc'⟩ := TwoCells.exists_homMk_eq
    ((hoFunctor.map (arrowEnd (animatedAlgebras k) 1)).toFunctor.map m)
  refine ⟨c, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  refine (congrArg (_ ≫ ·) hc').trans (((arrowHom (animatedAlgebras k)).naturality m).symm.trans ?_)
  rw [hm]
  exact (hcong g (comp β) hA.symm ((hc β).trans hβ).symm).symm

/-- **Smooth maps of animated algebras have sections étale locally**: a prime in the image of a
smooth map has a function off it such that the localisation at the function has an étale covering
to which the smooth map has a map under the source. -/
theorem exists_etale_covering_section (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A C : (animatedAlgebras k) _⦋0⦌} (e : Edge A C) (he : IsSmooth e.edge)
    (p : PrimeSpectrum (pointRing (piZero k) (𝟙 _) A))
    (hp : p ∈ Set.range (PrimeSpectrum.comap (edgeMap (piZero k) e).hom.toRingHom)) :
    ∃ r : pointRing (piZero k) (𝟙 _) A, r ∉ p.asIdeal ∧
      ∀ {A' : (animatedAlgebras k) _⦋0⦌} (l : Edge A A'), IsLocalisationAt (piZero k) l r →
        ∃ (B : (animatedAlgebras k) _⦋0⦌) (d : Edge A' B) (c : Edge C B) (g : Edge A B),
          d.edge ∈ etaleCoverings k ∧ Nonempty (Edge.CompStruct e c g) ∧
            Nonempty (Edge.CompStruct l d g) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨q, rfl⟩ := hp
  let R₀ : CommAlgCat.{u} k := pointRing (piZero k) (𝟙 _) A
  let C₀ : CommAlgCat.{u} k := pointRing (piZero k) (𝟙 _) C
  let e₀ : R₀ ⟶ C₀ := edgeMap (piZero k) e
  have hsm : e₀.hom.toRingHom.Smooth :=
    (homEquiv_map_piZero_iff RingHom.Smooth.respectsIso e).2 he.2
  algebraize [e₀.hom.toRingHom]
  obtain ⟨r, hr, S, _, φ, θ, hφ, hφ', hθ⟩ :=
    Algebra.Smooth.exists_away_etale_faithfullyFlat_algHom k (R := R₀) (A := C₀) q
  refine ⟨r, hr, fun {A'} l hl => ?_⟩
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away r)
  let j : R₀ ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R₀ (Localization.Away r))
  have hj : InvertsUniversally j r := by
    refine existsUnique_of_isLocalization_away (IsScalarTower.toAlgHom k R₀ (Localization.Away r))
      ?_ (𝟙 R₀) (𝟙 L) j ((Category.id_comp _).trans (Category.comp_id _).symm)
    exact (show (IsScalarTower.toAlgHom k R₀ (Localization.Away r)).toRingHom.toAlgebra =
      (inferInstance : Algebra R₀ (Localization.Away r)) from
        Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸
      (inferInstance : IsLocalization.Away r (Localization.Away r))
  obtain ⟨a, b, ha, hab, hba⟩ :=
    InvertsUniversally.exists_isIso (φ := j) (ψ := edgeMap (piZero k) l)
      ⟨hl.isUnit, hl.existsUnique⟩ hj
  let _ : Algebra k S := (φ.comp (algebraMap k (Localization.Away r))).toAlgebra
  let B₀ : CommAlgCat.{u} k := CommAlgCat.of k S
  let φ₀ : L ⟶ B₀ := CommAlgCat.ofHom { φ with commutes' := fun _ => rfl }
  let θ₀ : C₀ ⟶ B₀ := CommAlgCat.ofHom
    { θ with
      commutes' := fun c => by
        refine (congrArg θ (e₀.hom.commutes c).symm).trans
          ((RingHom.congr_fun hθ (algebraMap k R₀ c)).trans ?_)
        exact congrArg φ (IsScalarTower.algebraMap_apply k R₀ (Localization.Away r) c).symm }
  have : IsIso a := ⟨b, hab, hba⟩
  have hψ : (a ≫ φ₀).hom.toRingHom.Etale :=
    RingHom.Etale.respectsIso.2 _ (CommAlgCat.algEquivOfIso (asIso a)).toRingEquiv hφ
  obtain ⟨B, d, i, hd, -, hi⟩ := exists_etale_edge hT A' (a ≫ φ₀) hψ
  have hd₀ : edgeMap (piZero k) d = a ≫ φ₀ ≫ i.inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv i).2 hi
  obtain ⟨g, ⟨t⟩⟩ := InfinityCat.exists_compStruct l d
  obtain ⟨c, hc⟩ := exists_compStruct_of_isSmooth hT e he g (θ₀ ≫ i.inv) (by
    refine Eq.trans ?_ (nerve.homEquiv_comp (t.map (piZero k)))
    change e₀ ≫ θ₀ ≫ i.inv = edgeMap (piZero k) l ≫ edgeMap (piZero k) d
    have hkey : e₀ ≫ θ₀ = edgeMap (piZero k) l ≫ a ≫ φ₀ := by
      refine Eq.trans ?_ ((congrArg (· ≫ φ₀) ha.symm).trans (Category.assoc _ _ _))
      exact CommAlgCat.hom_ext (AlgHom.ext fun x => RingHom.congr_fun hθ x)
    rw [hd₀]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i.inv) hkey)).trans (by
      simp only [Category.assoc]; rfl))
  have hiso : ∀ {X Y Z : CommAlgCat.{u} k} (f : X ⟶ Y) (j : Y ≅ Z),
      f.hom.toRingHom.FaithfullyFlat → (f ≫ j.hom).hom.toRingHom.FaithfullyFlat := fun f j hf =>
    RingHom.FaithfullyFlat.respectsIso.1 _ (CommAlgCat.algEquivOfIso j).toRingEquiv hf
  have hψ' : (a ≫ φ₀).hom.toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.respectsIso.2 _ (CommAlgCat.algEquivOfIso (asIso a)).toRingEquiv hφ'
  have hd₁ : edgeMap (piZero k) d = (a ≫ φ₀) ≫ i.symm.hom := (Iso.eq_comp_inv i).2 hi
  have hff : (edgeMap (piZero k) d).hom.toRingHom.FaithfullyFlat := by
    rw [hd₁]
    exact hiso (a ≫ φ₀) i.symm hψ'
  exact ⟨B, d, c, g, ⟨hd, hd.1,
    (homEquiv_map_piZero_iff RingHom.FaithfullyFlat.respectsIso d).1 hff⟩, hc, ⟨t⟩⟩

end DerivedGeometry.animatedAlgebras

end
