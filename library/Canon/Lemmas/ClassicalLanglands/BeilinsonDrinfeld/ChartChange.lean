import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Band
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.StableTwist
import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Ideal.Operations

/-!
# Change of graph charts

A graph chart passes to every flat ring epimorphism that still has the sections, for instance to
the common refinement of two charts, and the divisor of a chart has the same functions to every
order afterwards. Along such a map the lattices in a band correspond, so bounded modifications
along the graphs do not depend on the chart.

## Main results

* `BeilinsonDrinfeldGrassmannian.IsGraphChart.span_eq_prod_ker`: the divisor is the product of
  the graphs.
* `BeilinsonDrinfeldGrassmannian.IsGraphChart.map`: charts pass to flat epimorphisms.
* `BeilinsonDrinfeldGrassmannian.IsGraphChart.exists_add_pow_mul`,
  `BeilinsonDrinfeldGrassmannian.IsGraphChart.pow_dvd_of_dvd_map`: the functions on the multiples
  of the divisor do not change.
* `BeilinsonDrinfeldGrassmannian.IsChartChange.inBand_mapLattice_iff`,
  `BeilinsonDrinfeldGrassmannian.IsChartChange.mapLattice_injective`,
  `BeilinsonDrinfeldGrassmannian.IsChartChange.exists_mapLattice_eq`: lattices in a band
  correspond.
* `BeilinsonDrinfeldGrassmannian.IsChartChange.isFrameLattice_of_mapLattice`: and so do frame
  lattices.
* `BeilinsonDrinfeldGrassmannian.comap_twist_congr`: changes of the twist functions that do not
  move the preimage of a submodule.
-/

noncomputable section

namespace BeilinsonDrinfeldGrassmannian

open Polynomial HopfAlgebra
open scoped TensorProduct

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra S S']

/-- Algebra maps out of a ring epimorphism are equal. -/
theorem algHom_eq_of_isEpi [Algebra.IsEpi S S'] {B : Type*} [CommRing B] [Algebra S B]
    (u v : S' →ₐ[S] B) : u = v := by
  refine AlgHom.ext fun a => ?_
  have h := congrArg (Algebra.TensorProduct.productMap u v) (Algebra.tmul_comm S a (1 : S'))
  simpa using h

section Chart

variable {x : S} {l : List (S →ₐ[R] R)}

/-- The graph of a section is cut out by the coordinate. -/
theorem IsGraphChart.ker_eq (h : IsGraphChart x l) {s : S →ₐ[R] R} (hs : s ∈ l) :
    RingHom.ker s = Ideal.span {x - algebraMap R S (s x)} :=
  le_antisymm (h.ker_le s hs) ((Ideal.span_singleton_le_iff_mem _).2 (by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]))

/-- **The divisor of a graph chart is the product of the graphs.** -/
theorem IsGraphChart.span_eq_prod_ker (h : IsGraphChart x l) :
    Ideal.span {aeval x (graphPoly x l)} = (l.map fun s => RingHom.ker s).prod := by
  have key : ∀ l' : List (S →ₐ[R] R), l' ⊆ l →
      Ideal.span {aeval x (graphPoly x l')} = (l'.map fun s => RingHom.ker s).prod := by
    intro l'
    induction l' with
    | nil => simp [graphPoly]
    | cons s l' ih =>
      intro hsub
      rw [List.cons_subset] at hsub
      rw [List.map_cons, List.prod_cons, ← ih hsub.2, h.ker_eq hsub.1,
        Ideal.span_singleton_mul_span_singleton]
      simp [graphPoly]
  exact key l (List.Subset.refl l)

variable [Algebra R S'] [IsScalarTower R S S']

/-- The extensions of the sections to a larger algebra. -/
def ExtendsSections (l : List (S →ₐ[R] R)) (l' : List (S' →ₐ[R] R)) : Prop :=
  List.Forall₂ (fun s s' => ∀ a, s' (algebraMap S S' a) = s a) l l'

omit [IsScalarTower R S S'] in
/-- Extended sections have the same graph polynomial. -/
theorem graphPoly_extend {l' : List (S' →ₐ[R] R)} (hl : ExtendsSections l l') :
    graphPoly (algebraMap S S' x) l' = graphPoly x l := by
  induction hl with
  | nil => simp [graphPoly]
  | cons hs _ ih =>
    simp only [graphPoly, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, hs]

/-- The divisor of a chart goes to the divisor of its image. -/
theorem aeval_graphPoly_extend {l' : List (S' →ₐ[R] R)} (hl : ExtendsSections l l') :
    aeval (algebraMap S S' x) (graphPoly (algebraMap S S' x) l') =
      algebraMap S S' (aeval x (graphPoly x l)) := by
  rw [graphPoly_extend hl]
  exact aeval_algebraMap_apply S' x _

/-- **A graph chart passes to a flat epimorphism with extended sections.** -/
theorem IsGraphChart.map [Module.Flat S S'] [Algebra.IsEpi S S'] (h : IsGraphChart x l)
    {l' : List (S' →ₐ[R] R)} (hl : ExtendsSections l l') :
    IsGraphChart (algebraMap S S' x) l' := by
  refine ⟨?_, fun s' hs' b hb => ?_⟩
  · have : (Polynomial.aeval (algebraMap S S' x) : R[X] →ₐ[R] S') =
        (IsScalarTower.toAlgHom R S S').comp (Polynomial.aeval x) :=
      Polynomial.algHom_ext (by simp)
    rw [this]
    exact RingHom.Flat.comp h.flat (RingHom.flat_algebraMap_iff.2 inferInstance)
  · obtain ⟨s, hs, hss⟩ : ∃ s ∈ l, ∀ a, s' (algebraMap S S' a) = s a := by
      induction hl with
      | nil => simp at hs'
      | @cons a b as bs hab _ ih =>
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact ⟨a, List.mem_cons_self, hab⟩
        · obtain ⟨s, hs, hss⟩ := ih
            ⟨h.flat, fun t ht => h.ker_le t (List.mem_cons_of_mem _ ht)⟩ hs'
          exact ⟨s, List.mem_cons_of_mem _ hs, hss⟩
    rw [hss]
    set T := Ideal.span {algebraMap S S' x - algebraMap R S' (s x)}
    have hbase : ∀ a : S, Ideal.Quotient.mk T (algebraMap S S' a) =
        Ideal.Quotient.mk T (algebraMap R S' (s' (algebraMap S S' a))) := fun a => by
      rw [hss, Ideal.Quotient.eq]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
        (h.ker_le s hs (show a - algebraMap R S (s a) ∈ RingHom.ker s by simp))
      refine Ideal.mem_span_singleton'.2 ⟨algebraMap S S' c, ?_⟩
      rw [IsScalarTower.algebraMap_apply R S S', IsScalarTower.algebraMap_apply R S S',
        ← map_sub, ← map_sub, ← map_mul, hc]
    let u : S' →ₐ[S] S' ⧸ T :=
      { (Ideal.Quotient.mk T).comp ((algebraMap R S').comp s'.toRingHom) with
        commutes' := fun a => (hbase a).symm }
    have hu := AlgHom.congr_fun (algHom_eq_of_isEpi (Ideal.Quotient.mkₐ S T) u) b
    refine Ideal.Quotient.eq_zero_iff_mem.1 (hu.trans ?_)
    show Ideal.Quotient.mk T (algebraMap R S' (s' b)) = 0
    rw [RingHom.mem_ker.1 hb, map_zero, map_zero]

variable {l' : List (S' →ₐ[R] R)}

/-- Modulo every multiple of the divisor, each function after a change of chart comes from one
before. -/
theorem IsGraphChart.exists_add_pow_mul (h' : IsGraphChart (algebraMap S S' x) l')
    (hl : ExtendsSections l l') (e : ℕ) (b : S') : ∃ (a : S) (c : S'),
      b = algebraMap S S' a + algebraMap S S' (aeval x (graphPoly x l)) ^ e * c := by
  obtain ⟨⟨p, _⟩, hp⟩ := (h'.quotient_pow_bijective e).2 (Ideal.Quotient.mk _ b)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hp.symm)
  refine ⟨aeval x p, c, ?_⟩
  rw [← aeval_graphPoly_extend hl, mul_comm, hc, ← aeval_algebraMap_apply S' x p]
  exact (add_sub_cancel _ _).symm

/-- A function that vanishes on a multiple of the divisor after a change of chart vanishes there
before. -/
theorem IsGraphChart.pow_dvd_of_dvd_map (h : IsGraphChart x l)
    (h' : IsGraphChart (algebraMap S S' x) l') (hl : ExtendsSections l l') (e : ℕ) (a : S)
    (ha : algebraMap S S' (aeval x (graphPoly x l)) ^ e ∣ algebraMap S S' a) :
    aeval x (graphPoly x l) ^ e ∣ a := by
  obtain ⟨⟨p, hpdeg⟩, hp⟩ := (h.quotient_pow_bijective e).2 (Ideal.Quotient.mk _ a)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hp.symm)
  have hlen : l.length = l'.length := hl.length_eq
  have hdeg : p ∈ Polynomial.degreeLT R (List.replicate e l').flatten.length := by
    simpa [List.length_flatten, hlen] using hpdeg
  have hp0 : (⟨p, hdeg⟩ : Polynomial.degreeLT R _) = 0 := (h'.quotient_pow_bijective e).1 (by
    rw [map_zero]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
    rw [aeval_graphPoly_extend hl]
    show _ ∣ aeval (algebraMap S S' x) p
    rw [aeval_algebraMap_apply]
    have e1 : aeval x p = a - c * aeval x (graphPoly x l) ^ e := by
      rw [hc]; exact (sub_sub_cancel _ _).symm
    rw [e1, map_sub, map_mul, map_pow]
    exact dvd_sub ha (dvd_mul_left _ _))
  refine ⟨c, ?_⟩
  have hp0' : p = 0 := congrArg Subtype.val hp0
  subst hp0'
  rw [mul_comm, hc]
  exact (sub_zero a).symm.trans (congrArg (a - ·) (map_zero (aeval x)).symm)

end Chart

section Change

variable (S') in
/-- A map of pairs `(S, f) → (S', f)` that keeps the functions on every multiple of `f`. -/
structure IsChartChange (f : S) : Prop where
  /-- The functions on a multiple come from `S`. -/
  exists_add_pow_mul : ∀ (e : ℕ) (b : S'), ∃ (a : S) (c : S'),
    b = algebraMap S S' a + algebraMap S S' f ^ e * c
  /-- No new function vanishes on a multiple. -/
  pow_dvd : ∀ (e : ℕ) (a : S), algebraMap S S' f ^ e ∣ algebraMap S S' a → f ^ e ∣ a

/-- A flat epimorphism with extended sections keeps the functions on the multiples. -/
theorem IsGraphChart.isChartChange [Algebra R S'] [IsScalarTower R S S'] [Module.Flat S S']
    [Algebra.IsEpi S S'] {x : S} {l : List (S →ₐ[R] R)} (h : IsGraphChart x l)
    {l' : List (S' →ₐ[R] R)} (hl : ExtendsSections l l') :
    IsChartChange S' (aeval x (graphPoly x l)) :=
  ⟨fun e b => (h.map hl).exists_add_pow_mul hl e b,
    fun e a => h.pow_dvd_of_dvd_map (h.map hl) hl e a⟩

variable {f : S} {n : ℕ} {k K K' : Type*} [Field k] [CommRing K] [CommRing K'] [Algebra k K]
  [Algebra k K'] [Algebra S K] [Algebra S' K'] [IsLocalization.Away f K]
  {ψ : K →ₐ[k] K'} (hψ : ∀ s, ψ (algebraMap S K s) = algebraMap S' K' (algebraMap S S' s))

omit [IsLocalization.Away f K] in
include hψ in
/-- A band maps into a band. -/
theorem inBand_mapLattice {N : ℕ} {Λ : Submodule S (Fin n → K)} (h : InBand f N Λ) :
    InBand (algebraMap S S' f) N (mapLattice S' ψ Λ) := by
  classical
  refine ⟨fun s => ?_, ?_⟩
  · have hs : (fun i => algebraMap S' K' (algebraMap S S' f ^ N * s i)) =
        ∑ j, s j • (ψ ∘ fun i => algebraMap S K (f ^ N * (Pi.single j 1 : Fin n → S) i)) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
        simp [Pi.single_eq_of_ne' hj]) (by simp)]
      simp [hψ, Algebra.smul_def, mul_comm]
    rw [hs]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (comp_mem_mapLattice ψ (h.lower _))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩ i
    obtain ⟨r, hr⟩ := h.upper hw i
    refine ⟨algebraMap S S' r, ?_⟩
    rw [← hψ, hr, map_mul, hψ, map_pow]
    rfl

omit [IsLocalization.Away f K] in
include hψ in
/-- Modulo what lies in the band, an element of the image comes from the lattice. -/
theorem exists_of_mem_mapLattice (hc : IsChartChange S' f) {N : ℕ}
    {Λ : Submodule S (Fin n → K)} (h : InBand f N Λ) {x : Fin n → K'}
    (hx : x ∈ mapLattice S' ψ Λ) : ∃ w ∈ Λ, ∃ u : Fin n → S',
      x = ψ ∘ w + fun i => algebraMap S' K' (algebraMap S S' f ^ N * u i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨w, hw, 0, by simp [Pi.zero_def]⟩
  | zero => exact ⟨0, zero_mem _, 0, by simp [Pi.zero_def, funext_iff]⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, u, rfl⟩ := hx
    obtain ⟨w', hw', u', rfl⟩ := hy
    refine ⟨w + w', add_mem hw hw', u + u', funext fun i => ?_⟩
    simp [map_add, mul_add]
    abel
  | smul b x _ hx =>
    obtain ⟨w, hw, u, rfl⟩ := hx
    obtain ⟨a, c, rfl⟩ := hc.exists_add_pow_mul (2 * N) b
    choose r hr using h.upper hw
    refine ⟨a • w, Λ.smul_mem _ hw, fun i => c * algebraMap S S' (r i) +
      (algebraMap S S' a + algebraMap S S' f ^ (2 * N) * c) * u i, funext fun i => ?_⟩
    have hr' : algebraMap S' K' (algebraMap S S' (r i)) =
        algebraMap S' K' (algebraMap S S' f ^ N) * ψ (w i) := by
      rw [← hψ, hr i, map_mul, hψ, map_pow]
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply]
    simp only [Algebra.smul_def, map_mul, map_add, hψ, hr', map_pow]
    ring

variable [FaithfulSMul S' K'] [IsLocalization.Away (algebraMap S S' f) K']

omit [IsLocalization.Away (algebraMap S S' f) K'] in
include hψ in
/-- **A vector is in the lattice when its image is in the image lattice.** -/
theorem IsChartChange.mem_of_comp_mem (hc : IsChartChange S' f) {N : ℕ}
    {Λ : Submodule S (Fin n → K)} (h : InBand f N Λ) {w : Fin n → K}
    (hw : ψ ∘ w ∈ mapLattice S' ψ Λ) : w ∈ Λ := by
  obtain ⟨v, hv, u, he⟩ := exists_of_mem_mapLattice hψ hc h hw
  obtain ⟨J, hJ⟩ := exists_pow_mul_mem_range f (w - v)
  choose s hs using hJ
  have hdvd : ∀ i, f ^ (J + N) ∣ s i := fun i => by
    refine hc.pow_dvd _ _ ⟨u i, FaithfulSMul.algebraMap_injective S' K' ?_⟩
    have hi := congrFun he i
    simp only [Pi.add_apply, Function.comp_apply] at hi
    rw [← hψ, hs i, map_mul, hψ, Pi.sub_apply, map_sub, hi, add_sub_cancel_left, map_pow,
      ← map_mul, pow_add, mul_assoc]
  choose t ht using hdvd
  have hwv : w - v = fun i => algebraMap S K (f ^ N * t i) := funext fun i =>
    (isUnit_algebraMap_pow f J).mul_left_cancel (by
      rw [← hs i, ← map_mul, ht i, pow_add, mul_assoc])
  have := add_mem hv (h.lower t)
  rwa [← hwv, add_sub_cancel] at this

omit [IsLocalization.Away (algebraMap S S' f) K'] in
include hψ in
/-- **The image determines the lattice**, among submodules in bands. -/
theorem IsChartChange.mapLattice_injective (hc : IsChartChange S' f) {N N' : ℕ}
    {Λ Λ' : Submodule S (Fin n → K)} (h : InBand f N Λ) (h' : InBand f N' Λ')
    (he : mapLattice S' ψ Λ = mapLattice S' ψ Λ') : Λ = Λ' :=
  le_antisymm (fun _ hw => hc.mem_of_comp_mem hψ h' (he ▸ comp_mem_mapLattice ψ hw))
    fun _ hw => hc.mem_of_comp_mem hψ h (he ▸ comp_mem_mapLattice ψ hw)

omit [IsLocalization.Away (algebraMap S S' f) K'] in
include hψ in
/-- A vector whose image lies in the upper bound of a band lies in it. -/
theorem IsChartChange.mem_upperBound (hc : IsChartChange S' f) {N : ℕ} {w : Fin n → K}
    (hw : ψ ∘ w ∈ upperBound K' (algebraMap S S' f) n N) : w ∈ upperBound K f n N := by
  obtain ⟨J, hJ⟩ := exists_pow_mul_mem_range f w
  choose s hs using hJ
  intro i
  obtain ⟨r, hr⟩ := hw i
  obtain ⟨t, ht⟩ := hc.pow_dvd J (f ^ N * s i) ⟨r, FaithfulSMul.algebraMap_injective S' K' (by
    rw [map_mul, map_mul, map_mul, ← hψ (s i), hs i, map_mul, hψ, hr, Function.comp_apply]
    simp only [map_pow]
    ring)⟩
  refine ⟨t, (isUnit_algebraMap_pow f J).mul_left_cancel ?_⟩
  rw [← map_mul, ← ht, map_mul, hs i]
  ring

omit [IsLocalization.Away (algebraMap S S' f) K'] in
include hψ in
/-- **A submodule in a band lies in a smaller band when its image does.** -/
theorem IsChartChange.inBand_mapLattice_iff (hc : IsChartChange S' f) {M N : ℕ}
    {Λ : Submodule S (Fin n → K)} (h : InBand f M Λ) :
    InBand (algebraMap S S' f) N (mapLattice S' ψ Λ) ↔ InBand f N Λ := by
  refine ⟨fun h' => ⟨fun s => hc.mem_of_comp_mem hψ h ?_,
    fun w hw => hc.mem_upperBound hψ (h'.upper (comp_mem_mapLattice ψ hw))⟩,
    fun h' => inBand_mapLattice hψ h'⟩
  convert h'.lower fun i => algebraMap S S' (s i) using 1
  funext i
  simp [hψ]

include hψ in
/-- **Every submodule in a band upstairs is the image of one in the same band.** -/
theorem IsChartChange.exists_mapLattice_eq (hc : IsChartChange S' f) {N : ℕ}
    {Λ' : Submodule S' (Fin n → K')} (h' : InBand (algebraMap S S' f) N Λ') :
    ∃ Λ : Submodule S (Fin n → K), InBand f N Λ ∧ mapLattice S' ψ Λ = Λ' := by
  let Λ : Submodule S (Fin n → K) :=
    { carrier := {w | ψ ∘ w ∈ Λ'}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, show ψ ∘ (0 : Fin n → K) = 0 from funext fun _ => map_zero ψ]
        exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, show ψ ∘ (a + b) = ψ ∘ a + ψ ∘ b from funext fun _ => map_add ψ _ _]
        exact add_mem ha hb
      smul_mem' := fun s w hw => by
        have e : ψ ∘ (s • w) = algebraMap S S' s • (ψ ∘ w) := funext fun i => by
          simp [Algebra.smul_def, hψ]
        rw [Set.mem_ofPred_eq, e]
        exact Λ'.smul_mem _ hw }
  have hΛ : InBand f N Λ := ⟨fun s => by
    show ψ ∘ _ ∈ Λ'
    convert h'.lower fun i => algebraMap S S' (s i) using 1
    funext i
    simp [hψ], fun w hw => hc.mem_upperBound hψ (h'.upper hw)⟩
  refine ⟨Λ, hΛ, le_antisymm (Submodule.span_le.2 (by rintro _ ⟨w, hw, rfl⟩; exact hw))
    fun x hx => ?_⟩
  choose r hr using h'.upper hx
  choose a c hac using fun i => hc.exists_add_pow_mul (2 * N) (r i)
  have hx' : x = ψ ∘ divPow K f n N a +
      fun i => algebraMap S' K' (algebraMap S S' f ^ N * c i) := funext fun i => by
    refine (isUnit_algebraMap_pow (algebraMap S S' f) N).mul_left_cancel ?_
    have hd := congrArg ψ (pow_mul_divPow (K := K) f N a i)
    simp only [map_mul, hψ, map_pow] at hd
    rw [← hr i, hac i, Pi.add_apply, Function.comp_apply, mul_add, map_pow, hd]
    simp only [map_add, map_mul, map_pow]
    ring
  have hlow : (fun i => algebraMap S' K' (algebraMap S S' f ^ N * c i)) ∈ mapLattice S' ψ Λ :=
    (inBand_mapLattice hψ hΛ).lower c
  rw [hx']
  refine add_mem (comp_mem_mapLattice ψ ?_) hlow
  show ψ ∘ _ ∈ Λ'
  rw [eq_sub_of_add_eq hx'.symm]
  exact sub_mem hx (h'.lower c)

omit [FaithfulSMul S' K'] in
include hψ in
/-- Division by powers commutes with the change of chart. -/
theorem comp_divPow (N : ℕ) (v : Fin n → S) :
    ψ ∘ divPow K f n N v = divPow K' (algebraMap S S' f) n N (fun i => algebraMap S S' (v i)) :=
  funext fun i => (isUnit_algebraMap_pow (algebraMap S S' f) N).mul_left_cancel (by
    rw [pow_mul_divPow, Function.comp_apply, ← map_pow, ← hψ, ← map_mul, pow_mul_divPow, hψ])

omit [Algebra R S] in
include hψ in
/-- **A submodule in a band is a lattice when its image is.** -/
theorem IsChartChange.isFrameLattice_of_mapLattice [Algebra R S] [Algebra R S']
    [IsScalarTower R S S'] [FaithfulSMul S K] (hc : IsChartChange S' f) (hf : IsBandDivisor R f)
    (hf' : IsBandDivisor R (algebraMap S S' f)) {N : ℕ} {Λ : Submodule S (Fin n → K)}
    (h : InBand f N Λ) (hΛ' : IsFrameLattice (mapLattice S' ψ Λ)) : IsFrameLattice Λ := by
  obtain ⟨L, hL, rfl⟩ := inBand_iff.1 h
  obtain ⟨L', hL', he⟩ := inBand_iff.1 (inBand_mapLattice hψ h)
  rw [he] at hΛ'
  obtain ⟨_, _⟩ := (hf'.isFrameLattice_iff hL').1 hΛ'
  let T : (Fin n → S) →ₗ[R] Fin n → S' := (IsScalarTower.toAlgHom R S S').toLinearMap.compLeft _
  have hT : ∀ v, T v ∈ L' ↔ v ∈ L := fun v => by
    have hcomm : divPow K' (algebraMap S S' f) n N (T v) = ψ ∘ divPow K f n N v :=
      (comp_divPow hψ N v).symm
    constructor
    · intro hv
      have hw : divPow K f n N v ∈ L.map (divPow K f n N) :=
        hc.mem_of_comp_mem hψ h (by rw [he, ← hcomm]; exact Submodule.mem_map_of_mem hv)
      obtain ⟨u, hu, hu'⟩ := hw
      exact divPow_injective N hu' ▸ hu
    · intro hv
      have hw : ψ ∘ divPow K f n N v ∈ L'.map (divPow K' (algebraMap S S' f) n N) :=
        he ▸ comp_mem_mapLattice ψ (Submodule.mem_map_of_mem hv)
      obtain ⟨u, hu, hu'⟩ := hw
      exact divPow_injective N (hu'.trans hcomm.symm) ▸ hu
  let θ : ((Fin n → S) ⧸ L.restrictScalars R) →ₗ[R] (Fin n → S') ⧸ L'.restrictScalars R :=
    Submodule.mapQ _ _ T fun v hv => (hT v).2 hv
  have hθ : Function.Bijective θ := by
    refine ⟨(injective_iff_map_eq_zero θ).2 fun y hy => ?_, fun y => ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).2 ((hT v).1 ((Submodule.Quotient.mk_eq_zero _).1 hy))
    · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      choose a c hac using fun i => hc.exists_add_pow_mul (2 * N) (v i)
      refine ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2 ?_⟩
      have e : T a - v = -(algebraMap S S' f ^ (2 * N) • c) :=
        funext fun i => by simp [T, hac i]
      rw [e]
      exact L'.neg_mem (hL' c)
  let e : ((Fin n → S) ⧸ L) ≃ₗ[R] (Fin n → S') ⧸ L' :=
    (Submodule.Quotient.restrictScalarsEquiv R L).symm ≪≫ₗ LinearEquiv.ofBijective θ hθ ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv R L'
  exact (hf.isFrameLattice_iff hL).2 ⟨.of_equiv e.symm, .equiv e.symm⟩

end Change

section Twist

variable {n : ℕ} {ι : Type*} [Fintype ι] (L : Submodule S (Fin n → S))

/-- Multiplying the twist functions by a unit, and changing them modulo what the submodule
contains, does not move the twist coordinates. -/
theorem comap_twist_congr {f : S} {N : ℕ} (hL : ∀ v : Fin n → S, f ^ N • v ∈ L) (u : Sˣ)
    {e e' : ι → S} (he : ∀ c, f ^ N ∣ e' c - u * e c) :
    twistSubmodule R e' L = twistSubmodule R e L := by
  choose d hd using he
  ext v
  rw [mem_twistSubmodule, mem_twistSubmodule]
  have key : twistMap R n e' v =
      (u : S) • twistMap R n e v + f ^ N • twistMap R n d v := by
    funext i
    simp only [twistMap_apply, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, ← smul_add, ← hd c,
      add_sub_cancel]
  rw [key, L.add_mem_iff_left (hL _)]
  exact ⟨fun h => by simpa [smul_smul] using L.smul_mem (↑u⁻¹ : S) h, fun h => L.smul_mem _ h⟩

end Twist

end BeilinsonDrinfeldGrassmannian
