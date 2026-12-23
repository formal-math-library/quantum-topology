/-
The facts about orbits that convolution of Schubert varieties uses.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Schubert
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Cartan
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Datum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwasawa

/-!
# The order of orbits and semi-infinite orbits

For a connected reductive group the Iwasawa and Cartan decompositions cover the affine
Grassmannian by semi-infinite and by dominant orbits, the latter disjoint, and the longest Weyl
element gives the lowest translation of each dominant orbit.  With the closure relations of the
orbits this gives the facts that convolution of Schubert varieties uses.

## Main results

* `HopfAlgebra.BorelTorus.exists_mem_semiInfiniteOrbit`: semi-infinite orbits cover.
* `HopfAlgebra.BorelTorus.existsUnique_mem_arcOrbit`: dominant orbits cover disjointly.
* `HopfAlgebra.BorelTorus.exists_longest`: the lowest translations.
* `HopfAlgebra.BorelTorus.finite_setOf_grassmannianPoint_mem_closure`: finitely many translations
  lie in a Schubert variety.
* `HopfAlgebra.BorelTorus.exists_orbitOrder`: the facts about orbits from the closure relations.
-/

noncomputable section

open RootPairing
open Multiplicative (ofAdd)

universe u v

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- The longest Weyl element reverses the cone of coroots and negates the sum of the positive
roots. -/
theorem exists_longest :
    ∃ w ∈ b.coweightWeyl, (∀ v, w v ∈ b.corootCone ↔ -v ∈ b.corootCone) ∧
      ∀ y, ∑ᶠ i ∈ {i | b.IsPos i}, P.root' i (w y) =
        -∑ᶠ i ∈ {i | b.IsPos i}, P.root' i y := by
  classical
  have := Fintype.ofFinite ι
  let := P.indexNeg
  obtain ⟨w, hw, hneg⟩ := b.exists_neg_coroot_apply_mem_corootCone
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
  have hopp : ∀ i, P.coroot (-i) = -P.coroot i := fun i => by
    rw [indexNeg_neg, coroot_reflectionPerm, coreflection_apply_self]
  have hσneg : ∀ i, σ (-i) = -σ i := fun i => P.coroot.injective (by
    rw [(hσ _).1, hopp, hopp, map_neg, (hσ i).1])
  have hflip : ∀ i, b.IsPos i → ¬ b.IsPos (σ i) := fun i hi hp => by
    have h : -P.coroot (σ i) ∈ b.corootCone := by
      rw [(hσ i).1]; exact hneg _ (b.coroot_mem_corootCone_of_isPos hi)
    exact P.flip.ne_zero (σ i)
      (b.eq_zero_of_mem_corootCone (b.coroot_mem_corootCone_of_isPos hp) h)
  have hiff : ∀ i, b.IsPos (-σ i) ↔ b.IsPos i := fun i => by
    refine ⟨fun h => by_contra fun hi => ?_, fun hi => (IsPos.neg_iff_not b _).2 (hflip i hi)⟩
    rw [← hσneg] at h
    exact hflip _ ((IsPos.neg_iff_not b i).2 hi) h
  refine ⟨w, hw, fun v => ⟨fun h => ?_, fun h => ?_⟩, fun y => ?_⟩
  · have hinv : ∀ u ∈ b.corootCone, -w⁻¹ u ∈ b.corootCone := fun u hu => by
      induction hu using AddSubmonoid.closure_induction with
      | mem u hu =>
        obtain ⟨j, hj, rfl⟩ := hu
        have hp : b.IsPos (-σ.symm j) := (IsPos.neg_iff_not b _).2 fun h =>
          hflip _ h (by rw [Equiv.apply_symm_apply]; exact b.isPos_of_mem_support hj)
        have he : P.coroot (-σ.symm j) = -w⁻¹ (P.coroot j) := by
          rw [hopp, ← w.symm_apply_apply (P.coroot (σ.symm j)), ← (hσ _).1,
            Equiv.apply_symm_apply]
          rfl
        exact he ▸ b.coroot_mem_corootCone_of_isPos hp
      | zero => simp
      | add u u' _ _ hu hu' => rw [map_add, neg_add]; exact add_mem hu hu'
    have h' := hinv _ h
    rwa [show w⁻¹ (w v) = v from w.symm_apply_apply v] at h'
  · simpa using hneg _ h
  · have hfin : {i | b.IsPos i} = ↑(Finset.univ.filter fun i => b.IsPos i) := by ext; simp
    rw [hfin, finsum_mem_coe_finset, finsum_mem_coe_finset, ← Finset.sum_neg_distrib]
    refine (Finset.sum_equiv (σ.trans (Equiv.neg ι)) (fun i => ?_) fun i _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hiff i).symm
    show -P.root' i y = P.root' (-σ i) (w y)
    rw [indexNeg_neg, ← (hσ i).2 y]
    simp [RootPairing.root', RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

end RootPairing.Base

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type v}

section Datum

variable {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
include hev htor

/-- A Weyl conjugate of a translation is in its orbit. -/
theorem grassmannianPoint_apply_mem_arcOrbit {f : (X →+ ℤ) ≃ₗ[ℤ] (X →+ ℤ)}
    (hf : f ∈ b.coweightWeyl) (l : X →+ ℤ) : P.grassmannianPoint (f l) ∈ P.arcOrbit l := by
  have key : ∀ l, ∃ a ∈ (ArcGroup.toLoopGroup k H k).range,
      D.tpow (ofAdd (f l)) = a * D.tpow (ofAdd l) * a⁻¹ := by
    induction hf using Subgroup.closure_induction with
    | mem f h =>
      obtain ⟨i, -, rfl⟩ := h
      exact fun l => ⟨_, D.w_mem_range i, by rw [D.w_tpow, mul_inv_cancel_right]⟩
    | one => exact fun l => ⟨1, one_mem _, by simp⟩
    | mul f g _ _ hf hg =>
      intro l
      obtain ⟨a, ha, e⟩ := hf (g l)
      obtain ⟨c, hc, e'⟩ := hg l
      exact ⟨a * c, mul_mem ha hc,
        by rw [show (f * g) l = f (g l) from rfl, e, e']; group⟩
    | inv f _ hf =>
      intro l
      obtain ⟨a, ha, e⟩ := hf (f⁻¹ l)
      rw [show f (f⁻¹ l) = l from f.apply_symm_apply l] at e
      exact ⟨a⁻¹, inv_mem ha, by rw [e]; group⟩
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := key l
  refine ⟨a, (loopQuotientPoint_ground_eq_iff).2 ?_⟩
  rw [loopPoint_eq_tpow hev htor, loopPoint_eq_tpow hev htor, e]
  exact ⟨a⁻¹, by rw [map_inv]; group⟩

variable [CharZero k] [Algebra.FiniteType k H] [Finite ι] [D.P.IsReduced]

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The orbits of two dominant cocharacters are disjoint. -/
theorem eq_of_mem_arcOrbit (hsurj : Function.Surjective D.torus) {l m : X →+ ℤ}
    (hl : b.IsDominantCoweight l) (hm : b.IsDominantCoweight m)
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)}
    (hyl : y ∈ P.arcOrbit l) (hym : y ∈ P.arcOrbit m) : l = m := by
  obtain ⟨g, rfl⟩ := hyl
  obtain ⟨g', hg'⟩ := hym
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hg'
  rw [loopPoint_eq_tpow hev htor, loopPoint_eq_tpow hev htor] at hc
  exact D.cartan_unique b hsurj hm hl (g := g⁻¹ * g') (g' := c) (by
    rw [map_mul, map_inv, hc]; group)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- Every point lies in the orbit of a dominant cocharacter. -/
theorem exists_dominant_mem_arcOrbit (y : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃ l, b.IsDominantCoweight l ∧ y ∈ P.arcOrbit l := by
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective y
  obtain ⟨x, hx, h, h', rfl⟩ := D.exists_cartan b g
  refine ⟨x, hx, h, loopQuotientPoint_ground_eq_iff.2 ?_⟩
  rw [loopPoint_eq_tpow hev htor]
  exact ⟨h', by group⟩

omit [CharZero k] [Algebra.FiniteType k H] in
/-- A translation in the orbit of a dominant cocharacter is a Weyl conjugate of it. -/
theorem exists_apply_eq_of_mem_arcOrbit (hsurj : Function.Surjective D.torus) {l η : X →+ ℤ}
    (hl : b.IsDominantCoweight l) (hη : P.grassmannianPoint η ∈ P.arcOrbit l) :
    ∃ f ∈ b.coweightWeyl, f l = η := by
  obtain ⟨f, hf, hfη⟩ := b.exists_isDominantCoweight_apply η
  have he : f⁻¹ (f η) = η := f.symm_apply_apply η
  have h := grassmannianPoint_apply_mem_arcOrbit hev htor (inv_mem hf) (f η)
  rw [he] at h
  exact ⟨f⁻¹, inv_mem hf, by rw [eq_of_mem_arcOrbit hev htor hsurj hl hfη hη h, he]⟩

/-- The semi-infinite orbits cover. -/
theorem exists_mem_semiInfiniteOrbit_of_datum {F : RootDecomposition P.torus D.P}
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hrad : P.radical = F.radicalIdeal b)
    (y : (loopQuotient k H).obj (CommAlgCat.of k k)) : ∃ ν, y ∈ P.semiInfiniteOrbit ν := by
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective y
  obtain ⟨n, hn, x, h, rfl⟩ := D.exists_loopUnipotent_mul b g
  refine ⟨x, ?_⟩
  rw [semiInfiniteOrbit_eq_image hev htor hlpos hrad]
  exact ⟨n, hn, loopQuotientPoint_ground_eq_iff.2 ⟨h, by group⟩⟩

end Datum

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (P : BorelTorus k H X)
  (hH : IsReductive k H)
include hH

/-- Semi-infinite orbits cover the affine Grassmannian. -/
theorem exists_mem_semiInfiniteOrbit (y : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃ ν, y ∈ P.semiInfiniteOrbit ν := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, hlpos, -, hrad, -⟩ := P.exists_cellDatum hH
  exact exists_mem_semiInfiniteOrbit_of_datum hev htor hlpos hrad y

/-- Every point lies in the orbit of exactly one dominant cocharacter. -/
theorem existsUnique_mem_arcOrbit (y : (loopQuotient k H).obj (CommAlgCat.of k k)) :
    ∃! m, P.IsDominant m ∧ y ∈ P.arcOrbit m := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨m, hm, hy⟩ := exists_dominant_mem_arcOrbit hev htor y (b := b)
  exact ⟨m, ⟨(isDominant_iff hev hpos).2 hm, hy⟩, fun n hn =>
    eq_of_mem_arcOrbit hev htor hsurj ((isDominant_iff hev hpos).1 hn.1) hm hn.2 hy⟩

/-- A sum of positive coroots is non-negative on the sum of the positive roots, and is zero if its
negative is one too. -/
theorem twoRho_nonneg_and_eq_zero {c : X →+ ℤ}
    (hc : c ∈ AddSubmonoid.closure P.positiveCoroots) :
    0 ≤ c P.twoRho ∧ (-c ∈ AddSubmonoid.closure P.positiveCoroots → c = 0) := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  have hC : ∀ v : X →+ ℤ, v ∈ AddSubmonoid.closure P.positiveCoroots ↔ v ∈ b.corootCone :=
    fun v => by simpa [DominanceLE] using dominanceLE_iff hev hbrd hpos (l := 0) (m := v)
  rw [hC] at hc
  refine ⟨?_, fun h => b.eq_zero_of_mem_corootCone hc ((hC _).1 h)⟩
  induction hc using AddSubmonoid.closure_induction with
  | mem v h =>
    obtain ⟨j, hj, rfl⟩ := h
    rw [coroot_twoRho hev hpos hj]
    norm_num
  | zero => simp
  | add u v _ _ hu hv => exact add_nonneg hu hv

/-- The longest Weyl element as a map `w` of cocharacters: it reverses the order, negates the
value at `2ρ`, and sends a dominant cocharacter to the lowest translation of its orbit. -/
theorem exists_longest :
    ∃ w : (X →+ ℤ) →+ (X →+ ℤ), Function.Injective w ∧
      (∀ l m, w l - w m ∈ AddSubmonoid.closure P.positiveCoroots ↔
        m - l ∈ AddSubmonoid.closure P.positiveCoroots) ∧
      (∀ l, w l P.twoRho = -l P.twoRho) ∧
      (∀ l, P.grassmannianPoint (w l) ∈ P.arcOrbit l) ∧
      ∀ l, P.IsDominant l → ∀ η, P.grassmannianPoint η ∈ P.arcOrbit l →
        η - w l ∈ AddSubmonoid.closure P.positiveCoroots := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  have hC : ∀ v : X →+ ℤ, v ∈ AddSubmonoid.closure P.positiveCoroots ↔ v ∈ b.corootCone :=
    fun v => by simpa [DominanceLE] using dominanceLE_iff hev hbrd hpos (l := 0) (m := v)
  obtain ⟨w, hw, hcone, hsum⟩ := b.exists_longest
  refine ⟨w.toAddEquiv.toAddMonoidHom, w.injective, fun l m => ?_, fun l => ?_,
    fun l => grassmannianPoint_apply_mem_arcOrbit hev htor hw l, fun l hl η hη => ?_⟩
  · change w l - w m ∈ _ ↔ _
    rw [hC, hC, ← map_sub, hcone, neg_sub]
  · change w l P.twoRho = _
    have h : ∀ y : X →+ ℤ, y P.twoRho = ∑ᶠ i ∈ {i | b.IsPos i}, D.P.root' i y := fun y => by
      rw [twoRho_eq hpos, y.map_finsum_mem _ (Set.toFinite _)]
      exact finsum_mem_congr rfl fun i _ => (hev _ y).symm
    rw [h, h, hsum]
  · change η - w l ∈ _
    have hl' := (isDominant_iff hev hpos).1 hl
    obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj hl' hη
    rw [hC, show f l - w l = w (w⁻¹ (f l) - l) by
      rw [map_sub, show w (w⁻¹ (f l)) = f l from w.apply_symm_apply _], hcone, neg_sub]
    exact b.sub_apply_mem_corootCone hl' (mul_mem (inv_mem hw) hf)

/-- A Schubert variety contains only finitely many translations, by the closure relations of the
orbits. -/
theorem finite_setOf_grassmannianPoint_mem_closure
    (hclosure : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ m, P.IsDominant m → closure (P.arcOrbit m) =
        ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n)
    {l : X →+ ℤ} (hl : P.IsDominant l) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    {ν | P.grassmannianPoint ν ∈ closure (P.arcOrbit l)}.Finite := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  refine (b.finite_saturation l).subset fun ν hν => ?_
  rw [Set.mem_ofPred_eq, hclosure l hl] at hν
  obtain ⟨n, ⟨hn, hle⟩, hν⟩ := Set.mem_iUnion₂.1 hν
  have hn' := (isDominant_iff hev hpos).1 hn
  obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj hn' hν
  exact b.apply_mem_saturation
    (b.mem_saturation_of_isDominant hn' ((dominanceLE_iff hev hbrd hpos).1 hle)) hf

/-- The facts about orbits that convolution uses, from the closure relations of the orbits and
the finiteness of their lowest parts. -/
theorem exists_orbitOrder
    (hclosure : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ m, P.IsDominant m → closure (P.arcOrbit m) =
        ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n)
    (hmeet : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ l m, P.IsDominant m → (P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty →
        P.grassmannianPoint l ∈ closure (P.arcOrbit m))
    (hsub : ∀ l σ, P.IsDominant l → P.grassmannianPoint σ ∈ P.arcOrbit l →
      (∀ η, P.grassmannianPoint η ∈ P.arcOrbit l →
        η - σ ∈ AddSubmonoid.closure P.positiveCoroots) →
      (P.arcOrbit l ∩ P.semiInfiniteOrbit σ).Subsingleton) :
    ∃ w, P.OrbitOrder w (AddSubmonoid.closure P.positiveCoroots) {l | P.IsDominant l} ∧
      ∀ l, w l P.twoRho = -l P.twoRho := by
  obtain ⟨w, hinj, hrev, hrho, hpt, hlow⟩ := P.exists_longest hH
  refine ⟨w, {
    eq_zero := fun c hc => (P.twoRho_nonneg_and_eq_zero hH hc).2
    add_mem := fun l hl m hm α hα => add_nonneg (hl α hα) (hm α hα)
    injective := hinj
    sub_mem_iff := fun l _ m _ => hrev l m
    exists_semiInfinite := P.exists_mem_semiInfiniteOrbit hH
    exists_arcOrbit := fun y => (P.existsUnique_mem_arcOrbit hH y).exists
    point_mem := fun l _ => hpt l
    lowest := fun l hl η hne => ?_
    subsingleton := fun l hl => hsub l (w l) hl (hpt l) (hlow l hl)
    closure_eq := hclosure }, hrho⟩
  let := zariskiTopologyPoints (loopQuotient k H)
  obtain ⟨y, hy, hy'⟩ := hne
  have h := hmeet η l hl ⟨y, hy', subset_closure hy⟩
  rw [hclosure l hl] at h
  obtain ⟨n, ⟨hn, hle⟩, hη⟩ := Set.mem_iUnion₂.1 h
  have := add_mem (hlow n hn η hη) ((hrev n l).2 hle)
  rwa [sub_add_sub_cancel] at this

end HopfAlgebra.BorelTorus
