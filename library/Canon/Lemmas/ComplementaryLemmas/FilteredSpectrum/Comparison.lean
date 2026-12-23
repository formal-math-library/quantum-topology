import Canon.AlgebraicTopology.SpectralSequence.FilteredSpectrum
import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.FiberSequence
import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.PageImage

/-!
# The pages and the differentials of the spectral sequence of a filtered spectrum

The pages `E_r^{s,t}` and the differentials `d_r` of a filtered spectrum, defined by hand with
cycles and boundaries, are the pages and the differentials of the spectral sequence of its spectral
object.
-/

universe w v u

open CategoryTheory SymmetricSpectrum Opposite OrderDual

namespace ComplementaryLemmas.Tower

section

variable (E : Abelian.SpectralObject AddCommGrpCat.{w} ℤᵒᵈ) (r p q n : ℤ) (hr : 1 ≤ r)
  (hn : n = p + q)

/-- The projection onto page `r`, with other names for the last index and for the degrees. -/
theorem objectProj_eq (m n₀ n₂ : ℤ) (hm : m = p - r) (h₀ : n₀ + 1 = n) (h₂ : n + 1 = n₂) :
    objectProj E r p q n hr hn =
      E.toCycles (gap (p + r - 1) p) (gap p (p - 1)) (gap (p + r - 1) (p - 1)) rfl n ≫
        E.πE (gap (p + r - 1) p) (gap p (p - 1)) (gap (p - 1) m) n₀ n n₂ ≫
        (E.spectralSequencePageXIso towerCore r hr (p, q) (toDual (p + r - 1)) (toDual p)
          (toDual (p - 1)) (toDual m) rfl rfl rfl (congrArg toDual hm) n₀ n n₂ hn).inv := by
  obtain rfl : n₀ = n - 1 := by omega
  subst hm h₂
  rfl

/-- The differential of page `r` is induced by the connecting homomorphism
`H^n(p + r - 1 ≥ p - 1) ⟶ H^{n+1}(p + 2r - 1 ≥ p + r - 1)`. -/
theorem objectProj_comp_d (q' n' : ℤ) (hq' : q' = q + (1 - r)) (hn' : n + 1 = n') :
    objectProj E r p q n hr hn ≫ ((E.spectralSequence towerCore).page r).d (p, q) (p + r, q') =
      E.δ (gap (p + r + r - 1) (p + r - 1)) (gap (p + r - 1) (p - 1)) n n' hn' ≫
        objectProj E r (p + r) q' n' hr (by omega) := by
  subst hn' hq'
  rw [objectProj_eq E r (p + r) (q + (1 - r)) (n + 1) hr (by omega) p n (n + 1 + 1) (by omega) rfl
      rfl,
    E.spectralSequence_page_d_eq towerCore r hr (p, q) (p + r, q + (1 - r)) rfl
      (gap (p + r + r - 1) (p + r)) (gap (p + r) (p + r - 1)) (gap (p + r - 1) p) (gap p (p - 1))
      (gap (p - 1) (p - r)) rfl rfl rfl rfl rfl rfl (n - 1) n (n + 1) (n + 1 + 1) hn,
    objectProj, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact E.toCycles_πE_d_assoc (gap (p + r + r - 1) (p + r)) (gap (p + r) (p + r - 1))
    (gap (p + r - 1) p) (gap p (p - 1)) (gap (p - 1) (p - r)) _ rfl _ rfl (n - 1) n (n + 1)
    (n + 1 + 1) (by omega) rfl rfl _

end

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C) (X : FilteredSpectrum C)

/-- The spectral object of a filtered spectrum, on true homotopy groups. -/
noncomputable abbrev filteredSpectralObject : Abelian.SpectralObject AddCommGrpCat.{w} ℤᵒᵈ :=
  towerSpectralObject (settingFibers S) X.tower

/-- The spectral sequence of a filtered spectrum, as a cohomological spectral sequence from page
`1` on, with `(p, q) = (s, -t)`. -/
noncomputable abbrev filteredSpectralSequence :
    CohomologicalSpectralSequence AddCommGrpCat.{w} 1 :=
  towerSpectralSequence (settingFibers S) X.tower

/-- The maps between the homotopy groups of the fibres of a tower compose. -/
theorem homotopyFiberMap_comp (k : ℤ) {n m n' m' n'' m'' : ℤ} (h : m ≤ n) (h' : m' ≤ n')
    (h'' : m'' ≤ n'') (hn : n' ≤ n) (hm : m' ≤ m) (hn' : n'' ≤ n') (hm' : m'' ≤ m') :
    X.homotopyFiberMap S k n m n' m' h h' hn hm ≫
        X.homotopyFiberMap S k n' m' n'' m'' h' h'' hn' hm' =
      X.homotopyFiberMap S k n m n'' m'' h h'' (hn'.trans hn) (hm'.trans hm) := by
  rw [FilteredSpectrum.homotopyFiberMap, FilteredSpectrum.homotopyFiberMap,
    FilteredSpectrum.homotopyFiberMap, ← Functor.map_comp, ← Functor.map_comp,
    FilteredSpectrum.idx_hom_ext (_ ≫ _)]

variable (r s t : ℤ) (hr : 1 ≤ r)

/-- An element of `π_{t-s} X(s+r-1, s-1)` is zero in `E_r^{s,t}` if and only if its image in
`π_{t-s} X(s, s-r)` is zero. -/
theorem toPage_eq_zero_iff (y : (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1))) :
    X.toPage S r s t hr y = 0 ↔
      (X.homotopyFiberMap S (t - s) (s + r - 1) (s - 1) s (s - r)) y = 0 := by
  rw [← homotopyFiberMap_comp S X (t - s) (by omega) (by omega : s - 1 ≤ s) (by omega) (by omega)
    le_rfl le_rfl (by omega)]
  exact QuotientAddGroup.eq_zero_iff _

/-- The surjection `π_{t-s} X(s+r-1, s-1) ⟶ E_r^{s,t}` onto the page of the spectral sequence. -/
noncomputable def pageProj :
    (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1)) ⟶
      ((filteredSpectralSequence S X).page r).X (s, -t) :=
  (degreeIso (settingFibers S) (by omega : t - s = -(s + -t)) _).hom ≫
    objectProj (filteredSpectralObject S X) r s (-t) (s + -t) hr rfl

/-- The projection onto a page is surjective. -/
theorem pageProj_surjective : Function.Surjective (pageProj S X r s t hr) := by
  have h₁ : Function.Surjective
      (objectProj (filteredSpectralObject S X) r s (-t) (s + -t) hr rfl) :=
    (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
  have h₂ : Function.Surjective (degreeIso (settingFibers S) (by omega : t - s = -(s + -t))
      (X.fiber S (s + r - 1) (s - 1))).hom :=
    (ConcreteCategory.bijective_of_isIso _).2
  exact h₁.comp h₂

/-- An element of `π_{t-s} X(s+r-1, s-1)` is zero in the page of the spectral sequence if and only
if its image in `π_{t-s} X(s, s-r)` is zero. -/
theorem pageProj_eq_zero_iff (y : (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1))) :
    pageProj S X r s t hr y = 0 ↔
      (X.homotopyFiberMap S (t - s) (s + r - 1) (s - 1) s (s - r)) y = 0 := by
  have h : t - s = -(s + -t) := by omega
  let φ : ComposableArrows.mk₁ (gap (s + r - 1) (s - 1)) ⟶ ComposableArrows.mk₁ (gap s (s - r)) :=
    ComposableArrows.homMk₁ (gap (s + r - 1) s) (gap (s - 1) (s - r)) (Subsingleton.elim _ _)
  have i : Function.Injective (objectIncl (filteredSpectralObject S X) r s (-t) (s + -t) hr rfl) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have j : Function.Injective (degreeIso (settingFibers S) h (X.fiber S s (s - r))).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have e := ConcreteCategory.congr_hom
    (objectProj_comp_objectIncl (filteredSpectralObject S X) r s (-t) (s + -t) hr rfl φ)
    ((degreeIso (settingFibers S) h _).hom y)
  have e' := ConcreteCategory.congr_hom (FilteredSpectrum.trueHomotopy_map_eqToHom S h
    ((X.fiberFunctor S).map (FilteredSpectrum.idxMap (by omega : s - 1 ≤ s + r - 1)
      (by omega : s - r ≤ s) (by omega) (by omega)))) y
  exact (map_eq_zero_iff _ i).symm.trans
    ((Eq.congr_left (e.trans e'.symm)).trans (map_eq_zero_iff _ j))

/-- The projection of the filtered spectrum onto its page `r` is surjective. -/
theorem toPage_surjective : Function.Surjective (X.toPage S r s t hr) :=
  (QuotientAddGroup.mk'_surjective _).comp (AddMonoidHom.rangeRestrict_surjective _)

/-- The two projections, onto the page of the filtered spectrum and onto the page of its spectral
sequence, have the same kernel. -/
theorem ker_toPage : (X.toPage S r s t hr).ker = (pageProj S X r s t hr).hom.ker :=
  AddSubgroup.ext fun y =>
    (toPage_eq_zero_iff S X r s t hr y).trans (pageProj_eq_zero_iff S X r s t hr y).symm

/-- The page `E_r^{s,t}` of a filtered spectrum is the page `r` of its spectral sequence at
`(s, -t)`. -/
noncomputable def pageEquiv :
    X.page S r s t hr ≃+ ((filteredSpectralSequence S X).page r).X (s, -t) :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective _ (toPage_surjective S X r s t hr)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (ker_toPage S X r s t hr))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (pageProj S X r s t hr).hom
      (pageProj_surjective S X r s t hr))

/-- The identification of the pages is compatible with the projections onto them. -/
theorem pageEquiv_toPage (y : (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1))) :
    pageEquiv S X r s t hr (X.toPage S r s t hr y) = pageProj S X r s t hr y := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _
      (toPage_surjective S X r s t hr)).symm (X.toPage S r s t hr y) = QuotientAddGroup.mk y :=
    (AddEquiv.symm_apply_eq _).2 rfl
  exact congrArg (fun z => QuotientAddGroup.quotientKerEquivOfSurjective (pageProj S X r s t hr).hom
    (pageProj_surjective S X r s t hr) (QuotientAddGroup.quotientAddEquivOfEq
      (ker_toPage S X r s t hr) z)) h

/-- The differential `d_r` of a filtered spectrum is induced by the connecting homomorphism
`π_{t-s} X(s+r-1, s-1) → π_{t-s-1} X(s+2r-1, s+r-1)`. -/
theorem differential_toPage (y : (S.trueHomotopy (t - s)).obj (X.fiber S (s + r - 1) (s - 1))) :
    X.differential S r s t hr (X.toPage S r s t hr y) =
      X.toPage S r (s + r) (t + r - 1) hr (X.boundaryLift S r s t hr y) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y

/-- The identification of the pages is compatible with the differentials. -/
theorem pageEquiv_differential (z : X.page S r s t hr) :
    pageEquiv S X r (s + r) (t + r - 1) hr (X.differential S r s t hr z) =
      ((filteredSpectralSequence S X).page r).d (s, -t) (s + r, -(t + r - 1))
        (pageEquiv S X r s t hr z) := by
  obtain ⟨y, rfl⟩ := toPage_surjective S X r s t hr z
  rw [differential_toPage, pageEquiv_toPage, pageEquiv_toPage]
  have h₁ : t - s = -(s + -t) := by omega
  have h₂ : t + r - 1 - (s + r) = -(s + r + -(t + r - 1)) := by omega
  have e₁ := ConcreteCategory.congr_hom (objectProj_comp_d (filteredSpectralObject S X) r s (-t)
    (s + -t) hr rfl (-(t + r - 1)) (s + r + -(t + r - 1)) (by omega) (by omega))
    ((degreeIso (settingFibers S) h₁ _).hom y)
  have e₂ := ConcreteCategory.congr_hom (pairBoundary_degree (settingFibers S)
    (X.tower.map (homOfLE (by omega : s + r - 1 ≤ s + r + r - 1)).op)
    (X.tower.map (homOfLE (by omega : s - 1 ≤ s + r - 1)).op) (by omega) (by omega) h₁ h₂) y
  exact (congrArg (objectProj (filteredSpectralObject S X) r (s + r) (-(t + r - 1))
    (s + r + -(t + r - 1)) hr rfl) e₂).trans e₁.symm

end ComplementaryLemmas.Tower
