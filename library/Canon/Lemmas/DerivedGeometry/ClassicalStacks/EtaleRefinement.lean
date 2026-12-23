import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# Étale maps onto Zariski opens

Let the spectrum of an animated algebra `S` map into a Zariski open of that of `A`.  Then there is
an étale map out of `A` onto basic opens inside this one that pulls back to an étale covering of
`S`.  The open is given by the ideal of `π₀` that extends to the unit ideal over it.

## Main results

* `Ideal.range_comap_subset_compl_zeroLocus_iff`: opens and ideals.
* `DerivedGeometry.exists_etale_refinement`: the étale map.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

/-- A map of spectra avoids the zeros of an ideal exactly when it extends the ideal to the unit
ideal. -/
theorem Ideal.range_comap_subset_compl_zeroLocus_iff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) :
    Set.range (PrimeSpectrum.comap φ) ⊆ (PrimeSpectrum.zeroLocus (I : Set R))ᶜ ↔ I.map φ = ⊤ := by
  rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, Ideal.map, PrimeSpectrum.zeroLocus_span,
    ← PrimeSpectrum.preimage_comap_zeroLocus, Set.range_subset_iff, Set.eq_empty_iff_forall_notMem]
  rfl

/-- If an ideal extends to the unit ideal, so do finitely many of its elements. -/
theorem Ideal.exists_fin_of_map_eq_top {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    {I : Ideal R} (h : I.map φ = ⊤) :
    ∃ (n : ℕ) (f : Fin n → R), (∀ i, f i ∈ I) ∧ Ideal.span (Set.range fun i => φ (f i)) = ⊤ := by
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite _).1 h
  choose f hf hfs using fun x : s => hs x.2
  refine ⟨s.card, fun i => f (s.equivFin.symm i), fun i => hf _, ?_⟩
  simp only [hfs]
  rw [← hspan]
  exact congrArg _ ((s.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe)

/-- An ideal extends to the unit ideal in the product of localisations at some of its elements. -/
theorem Ideal.map_pi_away_eq_top {R : Type*} [CommRing R] {I : Ideal R} {n : ℕ} {f : Fin n → R}
    (hf : ∀ i, f i ∈ I) : I.map (algebraMap R (∀ i, Localization.Away (f i))) = ⊤ := by
  classical
  rw [Ideal.eq_top_iff_one]
  have h : (1 : ∀ i, Localization.Away (f i)) =
      ∑ i, Pi.single i (IsLocalization.Away.invSelf (f i)) * algebraMap R _ (f i) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.mul_apply, Pi.single_eq_same, mul_comm]
      exact (IsLocalization.Away.mul_invSelf (f j)).symm
    · intro i _ hij
      rw [Pi.mul_apply, Pi.single_eq_of_ne' hij, zero_mul]
    · exact fun hj => (hj (Finset.mem_univ j)).elim
  exact h ▸ Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hf i))

namespace DerivedGeometry

open animatedAlgebras

/-- A map of algebras extends to the products of localisations at some elements and their images. -/
theorem exists_pi_away_map {k R T : Type u} [CommRing k] [CommRing R] [CommRing T]
    [Algebra k R] [Algebra k T] {n : ℕ} (f : Fin n → R) (γ : R →ₐ[k] T) :
    ∃ ψ : (∀ i, Localization.Away (f i)) →ₐ[k] ∀ i, Localization.Away (γ (f i)),
      ψ.comp (IsScalarTower.toAlgHom k R _) = (IsScalarTower.toAlgHom k T _).comp γ := by
  choose ψ hψ using fun j => exists_factor_pi_away f
    ((IsScalarTower.toAlgHom k T (Localization.Away (γ (f j)))).comp γ) (i := j)
    (IsLocalization.Away.algebraMap_isUnit (γ (f j)))
  exact ⟨AlgHom.pi ψ, AlgHom.ext fun r => funext fun j => congrArg (· r) (hψ j)⟩

/-- A square with two sides replaced along isomorphisms. -/
theorem comp_eq_comp_of_iso {C : Type*} [Category C] {R R' P T T' L : C} {a : R ⟶ R'} {i : R' ≅ P}
    {p : R ⟶ P} (ha : a ≫ i.hom = p) {f : T ⟶ T'} {j : T' ≅ L} {l : T ⟶ L} (hf : f ≫ j.hom = l)
    {γ : R ⟶ T} {ψ : P ⟶ L} (h : p ≫ ψ = γ ≫ l) : a ≫ i.hom ≫ ψ ≫ j.inv = γ ≫ f := by
  rw [reassoc_of% ha, reassoc_of% h, ← hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Étale maps onto Zariski opens.**  If an ideal of `π₀ A` extends to the unit ideal along a map
`A → S`, it does so along an étale map that pulls back to an étale covering of `S`. -/
theorem exists_etale_refinement (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A S : (animatedAlgebras k) _⦋0⦌} (γ : Edge A S)
    {I : Ideal (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k)}
    (hI : I.map (nerve.homEquiv (γ.map (piZero k))).hom.toRingHom = ⊤) :
    ∃ (A' S' : (animatedAlgebras k) _⦋0⦌) (a : Edge A A') (f : Edge S S') (b : Edge A' S')
      (c : Edge A S'), animatedAlgebras.IsEtale a.edge ∧
        I.map (nerve.homEquiv (a.map (piZero k))).hom.toRingHom = ⊤ ∧
        f.edge ∈ etaleCoverings k ∧ Nonempty (Edge.CompStruct a b c) ∧
          Nonempty (Edge.CompStruct γ f c) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨n, r, hr, hspan⟩ := Ideal.exists_fin_of_map_eq_top hI
  have h₁ := fun i => etale_away (r i)
  obtain ⟨A', a, i, ha, hac, hai⟩ := exists_etale_edge hT A (CommAlgCat.ofHom _)
    (etale_toAlgHom k (nerveEquiv ((piZero k).app _ A) : CommAlgCat.{u} k)
      (∀ i, Localization.Away (r i)))
  let γ₀ := (nerve.homEquiv (γ.map (piZero k))).hom
  have h₂ := fun i => etale_away (γ₀ (r i))
  obtain ⟨S', f, j, hf, -, hfj⟩ := exists_etale_edge hT S (CommAlgCat.ofHom _)
    (etale_toAlgHom k (nerveEquiv ((piZero k).app _ S) : CommAlgCat.{u} k)
      (∀ i, Localization.Away (γ₀ (r i))))
  obtain ⟨ψ, hψ⟩ := exists_pi_away_map (k := k) r γ₀
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct γ f
  have hc : nerve.homEquiv (γ.map (piZero k)) ≫ nerve.homEquiv (f.map (piZero k)) =
      nerve.homEquiv (c.map (piZero k)) := nerve.homEquiv_comp (s.map (piZero k))
  obtain ⟨b, -, t⟩ := hac.exists_comp_eq c (i.hom ≫ CommAlgCat.ofHom ψ ≫ j.inv)
    ((comp_eq_comp_of_iso hai hfj (CommAlgCat.hom_ext hψ)).trans hc)
  have := Module.FaithfullyFlat.pi_away _ hspan
  refine ⟨A', S', a, f, b, c, ha, ?_, ⟨hf, hf.1, ?_⟩, t, ⟨s⟩⟩
  · have ha₀ := (Iso.eq_comp_inv i).2 hai
    rw [ha₀]
    exact (Ideal.map_map _ _).symm.trans
      ((congrArg _ (Ideal.map_pi_away_eq_top hr)).trans (Ideal.map_top _))
  · refine piZeroMap_of_edgeMap (P := fun g => g.FaithfullyFlat) f ?_
    have hf₀ : edgeMap (piZero k) f = _ := (Iso.eq_comp_inv j).2 hfj
    rw [hf₀]
    exact RingHom.FaithfullyFlat.respectsIso.1 _ (CommAlgCat.algEquivOfIso j).symm.toRingEquiv
      (RingHom.faithfullyFlat_algebraMap_iff.2 this)

end DerivedGeometry

end
