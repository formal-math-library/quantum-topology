/-
The ratios of stack charts on systems of modules over their intersections.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.RatioFinite
import Canon.Lemmas.ClassicalLanglands.Coherent.GradedCech.ChartSystem

/-!
# The relative Čech finiteness for stack charts

For a family of rings `R S` of intersections of charts the minors give the ratios of the projective
chart data: `R S` is the localisation of `R {j}` at the product of the ratios of `S`, and for stack
charts `R {j}` is finite over the algebra of its ratios.  A system of modules over these rings
that is the localisation of its finitely generated values at the charts therefore has finitely
generated Čech cohomology over any Noetherian ring of scalars.

## Main results

* `CautisKamnitzer.overlapRatio`, with `overlapRatio_self`, `overlapRatio_mul`,
  `map_overlapRatio` and `isLocalizationAway_overlapRatio`.
* `CautisKamnitzer.exists_generators_overlapRatio`: finiteness over the ratios.
* `CautisKamnitzer.finite_cechHomology`: finiteness of the relative Čech cohomology.
-/

noncomputable section

open CategoryTheory

namespace CautisKamnitzer

open Chain

variable {N n : ℕ} {ι : Type} [DecidableEq (Frame N n)] {fr : ι → Frame N n}
  {R : Finset ι → Type} [∀ S, CommRing (R S)] [∀ S, Algebra ℂ (R S)]
  {U : ∀ S, Chain (R S) N n}

/-- The rings `R S` and chains `U S` are those of the intersections of the charts `fr j`. -/
def IsOverlapFamily (fr : ι → Frame N n) (U : ∀ S, Chain (R S) N n) : Prop :=
  Function.Injective fr ∧ ∀ S : Finset ι, S.Nonempty → (U S).IsUniversalFor (S.image fr)

/-- The map from the ring of the chart `j` to that of an intersection inside it. -/
def overlapHom (hU : IsOverlapFamily fr U) {S : Finset ι} {j : ι} (hj : j ∈ S) :
    ChartRing (fr j) →ₐ[ℂ] R S :=
  (exists_map_universalChain_eq
    ((hU.2 S ⟨j, hj⟩).1 _ (Finset.mem_image_of_mem fr hj))).choose

theorem map_overlapHom (hU : IsOverlapFamily fr U) {S : Finset ι} {j : ι} (hj : j ∈ S) :
    (universalChain (fr j)).map (overlapHom hU hj).toRingHom = U S :=
  (exists_map_universalChain_eq
    ((hU.2 S ⟨j, hj⟩).1 _ (Finset.mem_image_of_mem fr hj))).choose_spec

/-- The ratio of the coordinate of the chart `k` to that of `j`, over an intersection in the chart
`j`; one outside. -/
def overlapRatio (hU : IsOverlapFamily fr U) (S : Finset ι) (j k : ι) : R S :=
  open scoped Classical in
  if hj : j ∈ S then overlapHom hU hj (frameMinor (fr j) (fr k)) else 1

theorem overlapRatio_of_mem (hU : IsOverlapFamily fr U) {S : Finset ι} {j : ι} (hj : j ∈ S)
    (k : ι) : overlapRatio hU S j k = overlapHom hU hj (frameMinor (fr j) (fr k)) :=
  dif_pos hj

theorem overlapRatio_self (hU : IsOverlapFamily fr U) {S : Finset ι} {j : ι} (hj : j ∈ S) :
    overlapRatio hU S j j = 1 := by
  rw [overlapRatio_of_mem hU hj, frameMinor_self, map_one]

theorem overlapRatio_mul (hU : IsOverlapFamily fr U) {S : Finset ι} {j l : ι} (k : ι)
    (hj : j ∈ S) (hl : l ∈ S) :
    overlapRatio hU S j l * overlapRatio hU S l k = overlapRatio hU S j k := by
  rw [overlapRatio_of_mem hU hj, overlapRatio_of_mem hU hl, overlapRatio_of_mem hU hj]
  exact (map_frameMinor_eq_mul ((map_overlapHom hU hj).trans (map_overlapHom hU hl).symm) _).symm

/-- Restriction respects the ratios. -/
theorem map_overlapRatio (hU : IsOverlapFamily fr U) {S T : Finset ι} (h : S ⊆ T) {j : ι}
    (hj : j ∈ S) (k : ι) {φ : R S →ₐ[ℂ] R T} (hφ : (U S).map φ.toRingHom = U T) :
    φ (overlapRatio hU S j k) = overlapRatio hU T j k := by
  rw [overlapRatio_of_mem hU hj, overlapRatio_of_mem hU (h hj)]
  refine DFunLike.congr_fun (algHom_ext_of_map_universalChain (φ := φ.comp (overlapHom hU hj)) ?_) _
  show (universalChain (fr j)).map (φ.toRingHom.comp (overlapHom hU hj).toRingHom) = _
  rw [← map_map, map_overlapHom, hφ, map_overlapHom]

/-- Restriction maps exist. -/
theorem exists_restriction (hU : IsOverlapFamily fr U) {S T : Finset ι} (hS : S.Nonempty)
    (h : S ⊆ T) : ∃ φ : R S →ₐ[ℂ] R T, (U S).map φ.toRingHom = U T := by
  obtain ⟨φ, hφ, -⟩ := (hU.2 S hS).2 _ (U T) fun t ht =>
    (hU.2 T (hS.mono h)).1 t (Finset.image_subset_image h ht)
  exact ⟨φ, hφ⟩

/-- The ring of `S` is that of a chart of `S` with the ratios of `S` inverted. -/
theorem isLocalizationAway_overlapRatio (hU : IsOverlapFamily fr U) {S : Finset ι} {j : ι}
    (hj : j ∈ S) {φ : R {j} →ₐ[ℂ] R S} (hφ : (U {j}).map φ.toRingHom = U S) :
    letI := φ.toRingHom.toAlgebra
    IsLocalization.Away (∏ l ∈ S, overlapRatio hU {j} j l) (R S) := by
  have h := (hU.2 {j} ⟨j, Finset.mem_singleton_self j⟩).isLocalizationAway (hU.2 S ⟨j, hj⟩)
    (Finset.image_subset_image (Finset.singleton_subset_iff.2 hj)) hφ
    (map_overlapHom hU (Finset.mem_singleton_self j))
  rwa [Finset.prod_image hU.1.injOn, map_prod,
    ← Finset.prod_congr rfl fun l _ => overlapRatio_of_mem hU (Finset.mem_singleton_self j) l] at h

/-- The chart ring maps onto the ring of the chart. -/
theorem overlapHom_surjective (hU : IsOverlapFamily fr U) (j : ι) :
    Function.Surjective (overlapHom hU (Finset.mem_singleton_self j)) := by
  obtain ⟨ψ, hψ, -⟩ := (hU.2 {j} ⟨j, Finset.mem_singleton_self j⟩).2 _ (universalChain (fr j))
    fun t ht => by
      rw [Finset.image_singleton, Finset.mem_singleton] at ht
      subst ht
      exact isFramedBy_universalChain (fr j)
  have h : (overlapHom hU (Finset.mem_singleton_self j)).comp ψ = AlgHom.id ℂ _ := by
    refine (hU.2 {j} ⟨j, Finset.mem_singleton_self j⟩).algHom_ext (Eq.trans ?_ (map_id _).symm)
    refine (Chain.map_map ψ.toRingHom _ (U {j})).symm.trans ?_
    rw [hψ, map_overlapHom]
  exact fun x => ⟨ψ x, by rw [← AlgHom.comp_apply, h, AlgHom.id_apply]⟩

variable (hn : n ≤ N)

/-- A stack chart is finite over its ratios to the family, once all stack charts occur in it. -/
theorem exists_generators_overlapRatio (hU : IsOverlapFamily fr U) {j : ι}
    (hj : ∃ w, fr j = stackFrame w hn) (hall : ∀ w, ∃ k, fr k = stackFrame w hn) :
    ∃ (s : ℕ) (c : Fin s → R {j}), ∀ p : Submodule ℂ (R {j}), (∀ i, c i ∈ p) →
      (∀ k, ∀ z ∈ p, overlapRatio hU {j} j k * z ∈ p) → p = ⊤ := by
  have hfin : Module.Finite (Algebra.adjoin ℂ
      (Set.range fun w' => frameMinor (fr j) (stackFrame (N := N) w' hn))) (ChartRing (fr j)) := by
    obtain ⟨w, hw⟩ := hj
    rw [hw]
    exact finite_adjoin_stackMinors hn w
  obtain ⟨⟨G, hG⟩⟩ := hfin
  let e := overlapHom hU (Finset.mem_singleton_self j)
  refine ⟨G.card, fun i => e (G.equivFin.symm i).1, fun p hp hstab => eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨x, rfl⟩ := overlapHom_surjective hU j x
  let q : Submodule ℂ (ChartRing (fr j)) := p.comap e.toLinearMap
  have hmul (a : ChartRing (fr j))
      (ha : a ∈ Algebra.adjoin ℂ (Set.range fun w' =>
        frameMinor (fr j) (stackFrame (N := N) w' hn))) : ∀ z ∈ q, a * z ∈ q := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨w', rfl⟩ := ha
      obtain ⟨k, hk⟩ := hall w'
      intro z hz
      show e (frameMinor (fr j) (stackFrame w' hn) * z) ∈ p
      rw [map_mul, ← hk, show e (frameMinor (fr j) (fr k)) = overlapRatio hU {j} j k from
        (overlapRatio_of_mem hU (Finset.mem_singleton_self j) k).symm]
      exact hstab k _ hz
    | algebraMap r =>
      intro z hz
      rw [← Algebra.smul_def]
      exact q.smul_mem r hz
    | add a b _ _ ha hb =>
      intro z hz
      rw [add_mul]
      exact add_mem (ha z hz) (hb z hz)
    | mul a b _ _ ha hb =>
      intro z hz
      rw [mul_assoc]
      exact ha _ (hb z hz)
  have hspan : ∀ z ∈ Submodule.span (Algebra.adjoin ℂ (Set.range fun w' =>
      frameMinor (fr j) (stackFrame (N := N) w' hn))) (G : Set (ChartRing (fr j))), z ∈ q := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => simpa [q] using hp (G.equivFin ⟨z, hz⟩)
    | zero => exact q.zero_mem
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul a z _ hz => exact hmul a.1 a.2 z hz
  exact hspan x (hG ▸ Submodule.mem_top)

section System

variable {B : Type} [CommRing B] [Algebra ℂ B] [Fintype ι] [DecidableEq ι]
  {G : Finset ι ⥤ ModuleCat.{0} B} [∀ S, Module (R S) (G.obj S)]
  [∀ S, SMulCommClass (R S) B (G.obj S)]

/-- A system of modules over the rings of the intersections of the stack charts, linear over a ring
of scalars, that restricts semilinearly, is the localisation of its values at the charts and has
these finitely generated, carries the chart ratios. -/
def chartRatios (hU : IsOverlapFamily fr U) (hfr : ∀ j, ∃ w, fr j = stackFrame w hn)
    (hall : ∀ w, ∃ k, fr k = stackFrame w hn)
    (hC : ∀ (j : ι) (a : ℂ) (x : G.obj {j}), algebraMap ℂ (R {j}) a • x = algebraMap ℂ B a • x)
    (hlin : ∀ {S T : Finset ι} (h : S ⊆ T), S.Nonempty → ∀ φ : R S →ₐ[ℂ] R T,
      (U S).map φ.toRingHom = U T → ∀ (r : R S) (x : G.obj S),
        GradedCech.res G h (r • x) = φ r • GradedCech.res G h x)
    (hsurj : ∀ {S : Finset ι} {j : ι} (hj : j ∈ S) (x : G.obj S), ∃ (r : ℕ) (y : G.obj {j}),
      GradedCech.res G (Finset.singleton_subset_iff.2 hj) y =
        (∏ l ∈ S, overlapRatio hU S j l) ^ r • x)
    (hker : ∀ {S : Finset ι} {j : ι} (hj : j ∈ S) (y : G.obj {j}),
      GradedCech.res G (Finset.singleton_subset_iff.2 hj) y = 0 →
        ∃ r : ℕ, (∏ l ∈ S, overlapRatio hU {j} j l) ^ r • y = 0)
    (hfin : ∀ j, ∃ (s : ℕ) (y : Fin s → G.obj {j}), ∀ p : Submodule B (G.obj {j}),
      (∀ i, y i ∈ p) → (∀ (a : R {j}), ∀ z ∈ p, a • z ∈ p) → p = ⊤) :
    GradedCech.ChartRatios G where
  ring := R
  ratio := overlapRatio hU
  ratio_self := overlapRatio_self hU
  ratio_mul k hj hl := overlapRatio_mul hU k hj hl
  res_smul {S T} h {j} hj k x := by
    obtain ⟨φ, hφ⟩ := exists_restriction hU ⟨j, hj⟩ h
    rw [hlin h ⟨j, hj⟩ φ hφ, map_overlapRatio hU h hj k hφ]
  exists_res_eq := hsurj
  exists_smul_eq_zero := hker
  exists_generators j := by
    obtain ⟨s, y, hy⟩ := hfin j
    obtain ⟨t, c, hc⟩ := exists_generators_overlapRatio hn hU (hfr j) hall
    refine ⟨t * s, fun i => c (finProdFinEquiv.symm i).1 • y (finProdFinEquiv.symm i).2,
      fun p hp hstab => ?_⟩
    have horbit (i : Fin s) (a : R {j}) : a • y i ∈ p := by
      let A : Submodule ℂ (R {j}) :=
        { carrier := {a | a • y i ∈ p}
          add_mem' := fun ha hb => by
            simp only [Set.mem_ofPred_eq, add_smul] at ha hb ⊢
            exact add_mem ha hb
          zero_mem' := by simp
          smul_mem' := fun r a ha => by
            simp only [Set.mem_ofPred_eq] at ha ⊢
            rw [Algebra.smul_def, mul_smul, hC]
            exact p.smul_mem _ ha }
      have hA : A = ⊤ := hc A
        (fun m => by
          show c m • y i ∈ p
          simpa using hp (finProdFinEquiv (m, i)))
        fun k z hz => by
          show (overlapRatio hU {j} j k * z) • y i ∈ p
          rw [mul_smul]
          exact hstab k _ hz
      exact (hA ▸ Submodule.mem_top : a ∈ A)
    let q : Submodule B (G.obj {j}) :=
      Submodule.span B (Set.range fun v : R {j} × Fin s => v.1 • y v.2)
    have hq : q = ⊤ := by
      refine hy q (fun i => Submodule.subset_span ⟨(1, i), one_smul _ _⟩) fun a z hz => ?_
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨b, i⟩, rfl⟩ := hz
        exact Submodule.subset_span ⟨(a * b, i), mul_smul _ _ _⟩
      | zero => rw [smul_zero]; exact q.zero_mem
      | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
      | smul b z _ hz => rw [smul_comm]; exact q.smul_mem b hz
    exact top_unique (hq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun v => horbit v.2 v.1))

/-- **Relative finiteness.** Over a Noetherian ring of scalars the Čech cohomology in the stack
charts of a system that is cartesian, its value on an intersection being the localisation of that
on any chart containing it, and finitely generated on the charts is finitely generated. -/
theorem finite_cechHomology [LinearOrder ι] [IsNoetherianRing B]
    (hU : IsOverlapFamily fr U) (hfr : ∀ j, ∃ w, fr j = stackFrame w hn)
    (hall : ∀ w, ∃ k, fr k = stackFrame w hn)
    (hC : ∀ (j : ι) (a : ℂ) (x : G.obj {j}), algebraMap ℂ (R {j}) a • x = algebraMap ℂ B a • x)
    (hlin : ∀ {S T : Finset ι} (h : S ⊆ T), S.Nonempty → ∀ φ : R S →ₐ[ℂ] R T,
      (U S).map φ.toRingHom = U T → ∀ (r : R S) (x : G.obj S),
        GradedCech.res G h (r • x) = φ r • GradedCech.res G h x)
    (hloc : ∀ {S : Finset ι} {j : ι} (hj : j ∈ S) (φ : R {j} →ₐ[ℂ] R S),
      (U {j}).map φ.toRingHom = U S →
        letI := Module.compHom (G.obj S) φ.toRingHom
        ∃ f : G.obj {j} →ₗ[R {j}] G.obj S,
          (∀ y, f y = GradedCech.res G (Finset.singleton_subset_iff.2 hj) y) ∧
            IsLocalizedModule (Submonoid.powers (∏ l ∈ S, overlapRatio hU {j} j l)) f)
    (hfin : ∀ j, ∃ (s : ℕ) (y : Fin s → G.obj {j}), ∀ p : Submodule B (G.obj {j}),
      (∀ i, y i ∈ p) → (∀ (a : R {j}), ∀ z ∈ p, a • z ∈ p) → p = ⊤) (q : ℕ) :
    Module.Finite B ((FinsetComplex.complex G).homology q) := by
  refine GradedCech.ChartRatios.finite_homology
    (chartRatios hn hU hfr hall hC hlin (fun {S j} hj x => ?_) (fun {S j} hj y hy => ?_) hfin) q
  · obtain ⟨φ, hφ⟩ := exists_restriction hU (Finset.singleton_nonempty j)
      (Finset.singleton_subset_iff.2 hj)
    let := Module.compHom (G.obj S) φ.toRingHom
    obtain ⟨f, hf, hf'⟩ := hloc hj φ hφ
    obtain ⟨⟨y, ⟨_, r, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj
      (Submonoid.powers (∏ l ∈ S, overlapRatio hU {j} j l)) f x
    refine ⟨r, y, (hf y).symm.trans (hy.symm.trans ?_)⟩
    show φ ((∏ l ∈ S, overlapRatio hU {j} j l) ^ r) • x = _
    rw [map_pow, map_prod, Finset.prod_congr rfl fun l _ =>
      map_overlapRatio hU (Finset.singleton_subset_iff.2 hj) (Finset.mem_singleton_self j) l hφ]
  · obtain ⟨φ, hφ⟩ := exists_restriction hU (Finset.singleton_nonempty j)
      (Finset.singleton_subset_iff.2 hj)
    let := Module.compHom (G.obj S) φ.toRingHom
    obtain ⟨f, hf, hf'⟩ := hloc hj φ hφ
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (∏ l ∈ S, overlapRatio hU {j} j l)) (f := f)
      (show f y = f 0 by rw [map_zero, hf, hy])
    exact ⟨r, hr.trans (smul_zero _)⟩

end System

end CautisKamnitzer
