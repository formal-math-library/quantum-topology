import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration

/-!
# Descent along open covers from descent along elementary covers

Let `W` be left fibred over an infinity-category `B` of algebras.  Suppose that maps into `W`
descend along the cover of every algebra by finitely many basic opens and that every prime of
every algebra is seen by a map to a field.  Then for every prestack maps into `W` descend along
every family of Zariski opens that contains all points with values in fields.

## Main definitions and results

* `DerivedGeometry.unitArrows`: the arrows inverting one of a family of elements.
* `DerivedGeometry.restricts_unitArrows_of_binary`: covers by two elements with sum one suffice.
* `DerivedGeometry.restricts_of_opens`: descent along an open cover of an affine.
* `DerivedGeometry.restricts_iUnion_of_isZariskiOpen`: descent along an open cover of a prestack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

section Preimage

variable {Z A A' : SSet.{u}}

/-- Preimages of full simplicial subsets agree when they agree on vertices. -/
theorem preimage_fullSubcomplex_eq (f : Z ⟶ A) (g : Z ⟶ A') {P : Set (A _⦋0⦌)}
    {Q : Set (A' _⦋0⦌)} (h : ∀ z, f.app _ z ∈ P ↔ g.app _ z ∈ Q) :
    (fullSubcomplex A P).preimage f = (fullSubcomplex A' Q).preimage g := by
  refine Subfunctor.ext (funext fun n ↦ Set.ext fun z ↦ ?_)
  change (∀ v, A.map _ (f.app n z) ∈ P) ↔ ∀ v, A'.map _ (g.app n z) ∈ Q
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact h _

end Preimage

/-- A simplicial subset inside another is its part over the larger one, over `B`. -/
def preimageIso {B T : SSet.{u}} (p : T ⟶ B) {R R₀ : T.Subcomplex} (h : R ≤ R₀) :
    Arrow.mk (subι (R₀.ι ≫ p) (R.preimage R₀.ι)) ≅ Arrow.mk (subInclusion p h) :=
  Arrow.isoMk
    (Over.isoMk
      { hom := SSet.Subcomplex.lift ((R.preimage R₀.ι).ι ≫ R₀.ι)
          (by rintro m _ ⟨z, rfl⟩; exact z.2)
        inv := SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE h)
          (by rintro m _ ⟨z, rfl⟩; exact z.2) }
      (by rfl))
    (Iso.refl _) (by ext1; rfl)

/-- The images of generators of the unit ideal generate it. -/
theorem span_range_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {f : Fin n → R}
    (φ : R →+* S) (hf : Ideal.span (Set.range f) = ⊤) :
    Ideal.span (Set.range fun j ↦ φ (f j)) = ⊤ := by
  have : Set.range (fun j ↦ φ (f j)) = φ '' Set.range f := Set.range_comp φ f
  rw [this, ← Ideal.map_span, hf, Ideal.map_top]

variable {k : Type u} [CommRing k] {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- The map of algebras of an edge of `B`. -/
abbrev edgeMap {s t : B _⦋0⦌} (e : SSet.Edge s t) : pointRing π (𝟙 B) s ⟶ pointRing π (𝟙 B) t :=
  pointMap π (𝟙 B) e

/-- The part of the spectrum seen along an edge. -/
abbrev seenPrimes {s t : B _⦋0⦌} (e : SSet.Edge s t) :
    Set (PrimeSpectrum (pointRing π (𝟙 B) s)) :=
  Set.range (PrimeSpectrum.comap (edgeMap π e).hom.toRingHom)

/-- The primes seen along an edge depend only on the edge as a simplex. -/
theorem seenPrimes_congr {s t t' : B _⦋0⦌} (e : SSet.Edge s t) (e' : SSet.Edge s t')
    (h : e.edge = e'.edge) : seenPrimes π e = seenPrimes π e' := by
  obtain rfl : t = t' := e.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- Whether an element becomes invertible along an edge depends only on the simplex. -/
theorem isUnit_edgeMap_congr {s t t' : B _⦋0⦌} (e : SSet.Edge s t) (e' : SSet.Edge s t')
    (h : e.edge = e'.edge) (r : pointRing π (𝟙 B) s) :
    IsUnit ((edgeMap π e).hom r) ↔ IsUnit ((edgeMap π e').hom r) := by
  obtain rfl : t = t' := e.tgt_eq.symm.trans ((congrArg (B.δ 0) h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- Along an edge of arrows out of `s` the map of algebras is composed with that of the edge. -/
theorem edgeMap_sliceEdge_comp {s : B _⦋0⦌} {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) :
    edgeMap π (sliceEdge a) ≫ edgeMap π (e.map (sliceEnd s)) = edgeMap π (sliceEdge b) :=
  homEquiv_sliceEdge_comp (𝟙 B ≫ π) e

/-- The arrows out of `s` after which one of the elements `f` is invertible. -/
def unitArrows {s : B _⦋0⦌} {n : ℕ} (f : Fin n → pointRing π (𝟙 B) s) : Set ((slice s) _⦋0⦌) :=
  {a | ∃ i, IsUnit ((edgeMap π (sliceEdge a)).hom (f i))}

/-- The arrows out of `s` that see only primes in one of the opens `U`. -/
def arrowsInto {s : B _⦋0⦌} {ι : Type*}
    (U : ι → TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) s))) :
    Set ((slice s) _⦋0⦌) :=
  {a | ∃ i, seenPrimes π (sliceEdge a) ⊆ (U i : Set _)}

/-- Arrows into an open stay in it after composition. -/
theorem mem_arrowsInto_of_edge {s : B _⦋0⦌} {ι : Type*}
    {U : ι → TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) s))}
    {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) (ha : a ∈ arrowsInto π U) :
    b ∈ arrowsInto π U := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨i, ?_⟩
  rintro _ ⟨q, rfl⟩
  refine hi ⟨PrimeSpectrum.comap (edgeMap π (e.map (sliceEnd s))).hom.toRingHom q, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  exact congrArg (fun φ : pointRing π (𝟙 B) s ⟶ _ ↦ PrimeSpectrum.comap φ.hom.toRingHom q)
    (edgeMap_sliceEdge_comp π e)

/-- An open cover of a spectrum is refined by finitely many basic opens generating the unit
ideal. -/
theorem exists_fin_span_eq_top {R : Type*} [CommRing R] {ι : Type*}
    (U : ι → TopologicalSpace.Opens (PrimeSpectrum R)) (hU : ∀ q, ∃ i, q ∈ U i) :
    ∃ (n : ℕ) (f : Fin n → R),
      Ideal.span (Set.range f) = ⊤ ∧ ∀ j, ∃ i, PrimeSpectrum.basicOpen (f j) ≤ U i := by
  let F : Set R := {f | ∃ i, PrimeSpectrum.basicOpen f ≤ U i}
  have hF : Ideal.span F = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hFm⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨i, hi⟩ := hU ⟨m, hm.isPrime⟩
    obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi (U i).isOpen
    exact hf (hFm (Ideal.subset_span ⟨i, hfU⟩))
  obtain ⟨T, hTF, hT⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 hF : (1 : R) ∈ Submodule.span R F)
  refine ⟨T.card, fun j ↦ (T.equivFin.symm j : R), (Ideal.eq_top_iff_one _).2 ?_,
    fun j ↦ hTF (T.equivFin.symm j).2⟩
  refine Submodule.span_mono ?_ hT
  intro x hx
  exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩

/-- Arrows inverting an element stay so after composition. -/
theorem mem_unitArrows_of_edge {s : B _⦋0⦌} {n : ℕ} {f : Fin n → pointRing π (𝟙 B) s}
    {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b) (ha : a ∈ unitArrows π f) : b ∈ unitArrows π f := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨i, ?_⟩
  rw [← edgeMap_sliceEdge_comp π e]
  exact hi.map (edgeMap π (e.map (sliceEnd s))).hom

variable {W : Over B}

/-- **Descent inside a sieve.** If at the end of every arrow in a sieve `Q` maps into a left
fibration descend along the images of elements `f`, they descend from `Q` to the arrows of `Q`
that invert one of the `f`. -/
theorem restricts_subInclusion_inter [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    {s : B _⦋0⦌} {Q : Set ((slice s) _⦋0⦌)}
    (hQ : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q) {n : ℕ}
    (f : Fin n → pointRing π (𝟙 B) s) {P : Set ((slice s) _⦋0⦌)}
    (hP : P = Q ∩ unitArrows π f)
    (h : ∀ z ∈ Q, Restricts (subι (sliceEnd ((sliceEnd s).app _ z)) (fullSubcomplex _
      (unitArrows π fun j ↦ (edgeMap π (sliceEdge z)).hom (f j)))) W) :
    Restricts (subInclusion (sliceEnd s) (show fullSubcomplex _ P ≤ fullSubcomplex _ Q from
      fun _ _ hz v ↦ (hP ▸ hz v : _ ∈ Q ∩ unitArrows π f).1)) W := by
  subst hP
  refine Restricts.of_arrowIso (preimageIso (sliceEnd s) _) ?_
  refine restricts_of_slices (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι _ hQ) (leftFibrations_sliceEnd s)) _ hW fun z ↦
      ⟨_, ?_, h _ ((vertex_mem_fullSubcomplex_iff _).1 z.2)⟩
  rw [← SSet.Subcomplex.preimage_comp]
  refine preimage_fullSubcomplex_eq _ _ fun c ↦ ?_
  refine Iff.trans ?_ (and_iff_right ((vertex_mem_fullSubcomplex_iff _).1
    ((sliceEnd z).app _ c).2)).symm
  refine exists_congr fun j ↦ (isUnit_edgeMap_congr π _ _
    (map_sliceEdge_edge ((fullSubcomplex _ Q).ι ≫ sliceEnd s) z c).symm _).trans
      (Iff.of_eq (congrArg IsUnit ?_))
  exact congrArg (fun φ : pointRing π (𝟙 B) s ⟶ _ ↦ φ.hom (f j))
    (edgeMap_sliceEdge_comp π ((sliceEdge c).map (fullSubcomplex _ Q).ι))

/-- A sieve containing the arrows that invert one of some elements `f` has descent as soon as
the images of the `f` have descent at every point and the `f` themselves do. -/
theorem restricts_of_unitArrows_subset [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    {s : B _⦋0⦌} {Q : Set ((slice s) _⦋0⦌)}
    (hQ : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ Q → b ∈ Q) {n : ℕ}
    (f : Fin n → pointRing π (𝟙 B) s) (hfQ : unitArrows π f ⊆ Q)
    (hf : Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W)
    (h : ∀ z ∈ Q, Restricts (subι (sliceEnd ((sliceEnd s).app _ z)) (fullSubcomplex _
      (unitArrows π fun j ↦ (edgeMap π (sliceEdge z)).hom (f j)))) W) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _ Q)) W := by
  exact Restricts.of_comp_fst hW
    (restricts_subInclusion_inter π hW hQ f (Set.inter_eq_right.2 hfQ).symm h) hf

/-- **Descent along an open cover of an affine.** If maps into a left fibration descend along all
finite covers by basic opens, they descend along every open cover of every spectrum. -/
theorem restricts_of_opens [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    (hbasic : ∀ (s : B _⦋0⦌) (n : ℕ) (f : Fin n → pointRing π (𝟙 B) s),
      Ideal.span (Set.range f) = ⊤ →
        Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W)
    (s : B _⦋0⦌) {ι : Type*}
    (U : ι → TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) s)))
    (hU : ∀ q, ∃ i, q ∈ U i) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _ (arrowsInto π U))) W := by
  obtain ⟨n, f, hf, hfU⟩ := exists_fin_span_eq_top U hU
  refine restricts_of_unitArrows_subset π hW (mem_arrowsInto_of_edge π) f ?_ (hbasic s n f hf)
    fun z _ ↦ hbasic _ _ _ (span_range_map _ hf)
  rintro z ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hfU j
  refine ⟨i, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact hi fun hq ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq hj)

/-- Restriction from a simplicial set to itself is a trivial fibration. -/
theorem restricts_subι_of_univ {T : SSet.{u + 1}} (p : T ⟶ B) {P : Set (T _⦋0⦌)}
    (h : ∀ z, z ∈ P) : Restricts (subι p (fullSubcomplex T P)) W := by
  have h₁ : Restricts (𝟙 (Over.mk p)) W := fun {P Q} a _ ↦ by
    have e : restr (𝟙 (Over.mk p)) W = 𝟙 _ := SSet.ArrowRetraction.precomp_id W.hom _ _ rfl
    rw [e]
    infer_instance
  have e : fullSubcomplex T P = ⊤ := top_unique fun m z _ v ↦ h _
  rw [e]
  exact Restricts.of_arrowIso (j := 𝟙 (Over.mk p)) (Arrow.isoMk
    (Over.isoMk (SSet.Subcomplex.topIso T).symm rfl) (Iso.refl _) (by ext1; rfl)) h₁

/-- **Binary covers suffice.** If maps into a left fibration descend along the covers of each
algebra by two elements with sum one and along the empty cover of each zero algebra, they descend
along all finite covers by basic opens. -/
theorem restricts_unitArrows_of_binary [SSet.Quasicategory B] (hW : SSet.leftFibrations W.hom)
    (hzero : ∀ s : B _⦋0⦌, Subsingleton (pointRing π (𝟙 B) s) →
      Restricts (subι (sliceEnd s) (fullSubcomplex (slice s) ∅)) W)
    (hbinary : ∀ (s : B _⦋0⦌) (g h : pointRing π (𝟙 B) s), g + h = 1 →
      Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π ![g, h]))) W)
    (s : B _⦋0⦌) (n : ℕ) (f : Fin n → pointRing π (𝟙 B) s) (hf : Ideal.span (Set.range f) = ⊤) :
    Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W := by
  induction n generalizing s with
  | zero =>
    have hs : Subsingleton (pointRing π (𝟙 B) s) := by
      rw [Set.range_eq_empty, Ideal.span_empty, Ideal.eq_top_iff_one, Ideal.mem_bot] at hf
      exact subsingleton_of_zero_eq_one hf.symm
    have : unitArrows π f = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ⟨i, _⟩ ↦ i.elim0
    rw [this]
    exact hzero s hs
  | succ n IH =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 hf)
    let g := ∑ i : Fin n, c i.castSucc * f i.castSucc
    let h := c (Fin.last n) * f (Fin.last n)
    have hgh : g + h = 1 := by rw [← hc, Fin.sum_univ_castSucc]
    have hstep : ∀ z ∈ unitArrows π ![g, h], Restricts (subι (sliceEnd ((sliceEnd s).app _ z))
        (fullSubcomplex _ (unitArrows π fun j ↦ (edgeMap π (sliceEdge z)).hom (f j)))) W := by
      rintro z ⟨i, hi⟩
      let φ := (edgeMap π (sliceEdge z)).hom
      fin_cases i
      · let f' : Fin n → pointRing π (𝟙 B) ((sliceEnd s).app _ z) := fun j ↦ φ (f j.castSucc)
        have hf' : Ideal.span (Set.range f') = ⊤ := by
          refine Ideal.eq_top_of_isUnit_mem _ ?_ hi
          change φ g ∈ _
          rw [map_sum]
          exact sum_mem fun j _ ↦ by
            rw [map_mul]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
        refine restricts_of_unitArrows_subset π hW (mem_unitArrows_of_edge π) f' ?_ (IH _ f' hf')
          fun a _ ↦ IH _ _ (span_range_map _ hf')
        rintro a ⟨j, hj⟩
        exact ⟨j.castSucc, hj⟩
      · refine restricts_subι_of_univ _ fun a ↦ ⟨Fin.last n, IsUnit.map _ ?_⟩
        have hh : IsUnit (φ (c (Fin.last n)) * φ (f (Fin.last n))) := map_mul φ _ _ ▸ hi
        exact isUnit_of_mul_isUnit_right hh
    have h₁ := (restricts_subInclusion_inter π hW
      (mem_unitArrows_of_edge π (f := ![g, h])) f (Set.inter_comm _ _) hstep).comp
        (hbinary s g h hgh)
    have h₂ := restricts_subInclusion_inter π hW
      (mem_unitArrows_of_edge π (f := f)) ![g, h] rfl fun z _ ↦ by
        let φ := (edgeMap π (sliceEdge z)).hom
        have e : (fun j ↦ φ (![g, h] j)) = ![φ g, φ h] := by
          funext j
          fin_cases j <;> rfl
        rw [e]
        exact hbinary _ _ _ ((map_add φ g h).symm.trans ((congrArg φ hgh).trans (map_one φ)))
    exact Restricts.of_comp_fst hW h₂ h₁

/-- **Descent along an open cover.** Suppose maps into a left fibration `W` descend along finite
covers by basic opens and every prime is seen by an edge to a field.  Then they descend along
every family of Zariski opens of a prestack that contains the points with values in fields. -/
theorem restricts_iUnion_of_isZariskiOpen [SSet.Quasicategory B]
    (hW : SSet.leftFibrations W.hom)
    (hbasic : ∀ (s : B _⦋0⦌) (n : ℕ) (f : Fin n → pointRing π (𝟙 B) s),
      Ideal.span (Set.range f) = ⊤ →
        Restricts (subι (sliceEnd s) (fullSubcomplex _ (unitArrows π f))) W)
    (hfield : ∀ (s : B _⦋0⦌) (q : PrimeSpectrum (pointRing π (𝟙 B) s)), ∃ (t : B _⦋0⦌)
      (e : SSet.Edge s t), IsField (pointRing π (𝟙 B) t) ∧ seenPrimes π e ⊆ {q})
    {X : SSet.{u + 1}} {p : X ⟶ B} (hp : SSet.leftFibrations p) {ι : Type*}
    (P : ι → Set (X _⦋0⦌)) (hP : ∀ i, IsZariskiOpen π p (P i))
    (hcov : ∀ x, IsField (pointRing π p x) → ∃ i, x ∈ P i) :
    Restricts (subι p (fullSubcomplex X (⋃ i, P i))) W := by
  refine restricts_of_slices hp _ hW fun x ↦ ?_
  choose U hU using fun i ↦ hP i x
  let U' : ι → TopologicalSpace.Opens (PrimeSpectrum (pointRing π (𝟙 B) (p.app _ x))) := U
  have hmem : ∀ c : (slice x) _⦋0⦌, ∀ i, (sliceEnd x).app _ c ∈ P i ↔
      seenPrimes π (sliceEdge ((sliceMap p x).app _ c)) ⊆ (U' i : Set _) := fun c i ↦ by
    rw [seenPrimes_congr π _ ((sliceEdge c).map p) (map_sliceEdge_edge p x c).symm]
    exact hU i _ (sliceEdge c)
  refine ⟨fullSubcomplex _ (arrowsInto π U'), preimage_fullSubcomplex_eq _ _ fun c ↦ ?_,
    restricts_of_opens π hW hbasic _ U' fun q ↦ ?_⟩
  · exact (exists_congr fun i ↦ (hmem c i).symm).trans Set.mem_iUnion.symm
  · obtain ⟨t, e, ht, he⟩ := hfield _ q
    obtain ⟨b, hbt, hbe⟩ := exists_sliceEdge_eq e
    obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono (rlp_sliceMap hp x)
      ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι)
      (default : ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}) ⟶ slice x)
      (SSet.yonedaEquiv.symm b) (Subsingleton.elim _ _)
    let c := SSet.yonedaEquiv l
    have hc : (sliceMap p x).app _ c = b := by
      rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    have hend : p.app _ ((sliceEnd x).app _ c) = t :=
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (sliceMap_sliceEnd p x) (op ⦋0⦌)) c).symm.trans
        (congrArg ((sliceEnd (p.app _ x)).app _) hc)).trans hbt
    have hfc : IsField (pointRing π p ((sliceEnd x).app _ c)) := by
      change IsField (pointRing π (𝟙 B) (p.app _ ((sliceEnd x).app _ c)))
      exact hend ▸ ht
    obtain ⟨i, hi⟩ := hcov _ hfc
    have hsub := (hmem c i).1 hi
    rw [hc, seenPrimes_congr π _ e hbe] at hsub
    have : Nontrivial (pointRing π (𝟙 B) t) := ht.nontrivial
    obtain ⟨q'⟩ := (inferInstance : Nonempty (PrimeSpectrum (pointRing π (𝟙 B) t)))
    exact ⟨i, he ⟨q', rfl⟩ ▸ hsub ⟨q', rfl⟩⟩

end DerivedGeometry
