import Canon.Lemmas.AlgebraicGeometry.SmoothLifting.Coordinates
import Canon.Lemmas.RingTheory.SquareZeroLifts
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Infinitesimal lifting along smooth separated morphisms

A smooth morphism lifts points of an affine scheme along nilpotent thickenings locally, and for a
separated one the local lifts can be corrected to agree on overlaps: their differences form a
cocycle with values in a quasi-coherent sheaf on an affine scheme, which a partition of unity
writes as a coboundary.

## Main results

* `AlgebraicGeometry.Smooth.exists_lift_of_isNilpotent`,
  `AlgebraicGeometry.Smooth.exists_lift_of_surjective`: the lifting property.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.SmoothLifting

variable {A : Type u} [CommRing A] {X : Scheme.{u}} {p : X ⟶ Spec (.of A)} {I : Ideal A}
  {s : Spec (.of (A ⧸ I)) ⟶ X}

/-- A point over the algebra inverting `a`, restricted to that inverting a multiple. -/
def restrictAway {a c : A} (h : a ∣ c) (m : Spec (.of (Localization.Away a)) ⟶ X) :
    Spec (.of (Localization.Away c)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (awayMap h).toRingHom) ≫ m

theorem map_comp_restrictAway {a c : A} (h : a ∣ c) (m : Spec (.of (Localization.Away a)) ⟶ X)
    {T : Type u} [CommRing T] [Algebra A T] (ρ : Localization.Away c →ₐ[A] T)
    (σ : Localization.Away a →ₐ[A] T) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ restrictAway h m =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ m := by
  rw [away_algHom_ext σ (ρ.comp (awayMap h)), restrictAway, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem restrictAway_restrictAway {a b c : A} (h : a ∣ b) (h' : b ∣ c)
    (m : Spec (.of (Localization.Away a)) ⟶ X) :
    restrictAway h' (restrictAway h m) = restrictAway (h.trans h') m :=
  map_comp_restrictAway h m (awayMap h') (awayMap (h.trans h'))

/-- **Clearing denominators for lifts.** Over a chart, a lift over `a * b` differs from the
restriction of one over `a` by the restriction of a difference, up to a power of `b`. -/
theorem exists_extension (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {a b : A} {U : X.Opens}
    (hU : IsAffineOpen U) (h : MapsInto I s a U) [Algebra.FinitePresentation A (Functions p U)]
    {l : Spec (.of (Localization.Away a)) ⟶ X} (hl : IsLiftAt p I s l)
    {m : Spec (.of (Localization.Away b)) ⟶ X} (hm : IsLiftAt p I s m) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ e : Spec (.of (Localization.Away a)) ⟶ X, IsLiftAt p I s e ∧
      ∃ α β γ : Functions p U →ₐ[A] Localization.Away (a * b),
        IsCoordinates p hU (restrictAway (dvd_mul_right a b) l) α ∧
        IsCoordinates p hU (restrictAway (dvd_mul_left b a) m) β ∧
        IsCoordinates p hU (restrictAway (dvd_mul_right a b) e) γ ∧
        ∀ x, γ x = α x + b ^ n • (β x - α x) := by
  have hl' := hl.comp (awayMap (dvd_mul_right a b))
  have hm' := hm.comp (awayMap (dvd_mul_left b a))
  obtain ⟨f, hf⟩ := hl.exists_isCoordinates hI (IsLocalization.Away.algebraMap_isUnit a) hU h
  obtain ⟨g, hg⟩ := hm'.exists_isCoordinates hI (isUnit_algebraMap_away (dvd_mul_right a b)) hU h
  obtain ⟨N, hN⟩ := AlgHom.exists_extension_pow_smul (mul_eq_zero_of_mem_map hI)
    (mul_eq_zero_of_mem_map hI) (awayMap (dvd_mul_right a b))
    (fun _ hz => exists_awayMap_eq_pow_smul hz) (fun _ hz => exists_pow_smul_eq_zero hz) f g
    (hl'.sub_mem hm' (hf.comp _) hg)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e, heJ, heρ⟩ := hN n hn
  exact ⟨point p hU e, hl.of_sub_mem hf heJ, _, g, _, hf.comp _, hg,
    (map_comp_point hU e _).symm, heρ⟩

/-- The relation defining an extension passes to smaller opens and algebras. -/
theorem eq_add_pow_smul (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {b : A} {n : ℕ} {U W : X.Opens}
    {hU : IsAffineOpen U} {hW : IsAffineOpen W} (hWU : W ≤ U) {R R' : Type u} [CommRing R]
    [Algebra A R] [CommRing R'] [Algebra A R'] (ρ : R →ₐ[A] R')
    {l m e : Spec (.of R) ⟶ X} (hl : IsLiftAt p I s l) (hm : IsLiftAt p I s m)
    {α β γ : Functions p U →ₐ[A] R} (hα : IsCoordinates p hU l α) (hβ : IsCoordinates p hU m β)
    (hγ : IsCoordinates p hU e γ) (h : ∀ x, γ x = α x + b ^ n • (β x - α x))
    {α' β' γ' : Functions p W →ₐ[A] R'}
    (hα' : IsCoordinates p hW (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ l) α')
    (hβ' : IsCoordinates p hW (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ m) β')
    (hγ' : IsCoordinates p hW (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ e) γ')
    (x : Functions p W) : γ' x = α' x + b ^ n • (β' x - α' x) := by
  obtain ⟨u, hu, -⟩ := AlgHom.exists_apply_eq_add_smul (mul_eq_zero_of_mem_map hI) α' β'
    ((hl.comp ρ).sub_mem (hm.comp ρ) hα' hβ') (b ^ n)
  have hcoord : IsCoordinates p hW (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ e) u := by
    refine (isCoordinates_comp_res_iff hWU (hW := hU)).1 ?_
    have hA := ((isCoordinates_comp_res_iff hWU (hW := hU)).2 hα').unique (hα.comp ρ)
    have hB := ((isCoordinates_comp_res_iff hWU (hW := hU)).2 hβ').unique (hβ.comp ρ)
    rw [show u.comp (res p hWU) = ρ.comp γ from AlgHom.ext fun y => by
      show u (res p hWU y) = ρ (γ y)
      rw [hu, h, map_add, map_smul, map_sub, show α' (res p hWU y) = ρ (α y) from
        AlgHom.congr_fun hA y, show β' (res p hWU y) = ρ (β y) from AlgHom.congr_fun hB y]]
    exact hγ.comp ρ
  rw [hγ'.unique hcoord, hu]

/-- Compatible points over the algebras inverting generators of the unit ideal glue. -/
theorem exists_glue {ι : Type u} (a : ι → A) (ha : Ideal.span (Set.range a) = ⊤)
    (L : ∀ i, Spec (.of (Localization.Away (a i))) ⟶ X)
    (hL : ∀ i j, restrictAway (dvd_mul_right (a i) (a j)) (L i) =
      restrictAway (dvd_mul_left (a j) (a i)) (L j)) :
    ∃ l : Spec (.of A) ⟶ X, ∀ i,
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (a i)))) ≫ l = L i := by
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) a ha).openCover
  refine ⟨𝒰.glueMorphisms L fun (i j : ι) => ?_, fun i => 𝒰.ι_glueMorphisms _ _ i⟩
  let T := TensorProduct A (Localization.Away (a i)) (Localization.Away (a j))
  let fi : Localization.Away (a i) →ₐ[A] T := Algebra.TensorProduct.includeLeft
  let fj : Localization.Away (a j) →ₐ[A] T := Algebra.TensorProduct.includeRight
  let q : Localization.Away (a i * a j) →ₐ[A] T :=
    IsLocalization.Away.liftAlgHom (a i * a j) (f := Algebra.ofId A T) (by
      rw [map_mul]
      exact .mul (by simpa using (IsLocalization.Away.algebraMap_isUnit (a i)).map fi)
        (by simpa using (IsLocalization.Away.algebraMap_isUnit (a j)).map fj))
  have key : Spec.map (CommRingCat.ofHom fi.toRingHom) ≫ L i =
      Spec.map (CommRingCat.ofHom fj.toRingHom) ≫ L j := by
    rw [← map_comp_restrictAway (dvd_mul_right (a i) (a j)) (L i) q fi,
      ← map_comp_restrictAway (dvd_mul_left (a j) (a i)) (L j) q fj, hL]
  refine (cancel_epi (pullbackSpecIso A (Localization.Away (a i))
    (Localization.Away (a j))).inv).1 ?_
  exact ((pullbackSpecIso_inv_fst_assoc A (Localization.Away (a i)) (Localization.Away (a j))
    (L i)).trans key).trans
      (pullbackSpecIso_inv_snd_assoc A (Localization.Away (a i)) (Localization.Away (a j))
        (L j)).symm

variable [Smooth p] [IsSeparated p]

/-- In a scheme separated over `A` affine opens meet in affine opens. -/
theorem isAffineOpen_inf (p : X ⟶ Spec (.of A)) [IsSeparated p] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from p]
    infer_instance
  exact hU.inf hV

/-- **Correction of local lifts.** Points of charts of a smooth separated scheme lift
compatibly. -/
theorem exists_compatible_lifts (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (hs : s ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) {ι : Type u} [Fintype ι]
    (a : ι → A) (ha : Ideal.span (Set.range a) = ⊤) (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (h : ∀ i, MapsInto I s (a i) (U i)) :
    ∃ L : ∀ i, Spec (.of (Localization.Away (a i))) ⟶ X, (∀ i, IsLiftAt p I s (L i)) ∧
      ∀ i j, restrictAway (dvd_mul_right (a i) (a j)) (L i) =
        restrictAway (dvd_mul_left (a j) (a i)) (L j) := by
  have hsm : ∀ i, Algebra.Smooth A (Functions p (U i)) := fun i => smooth_functions (hU i)
  have hsqz : ∀ (R : Type u) [CommRing R] [Algebra A R], ∀ x ∈ I.map (algebraMap A R),
      ∀ y ∈ I.map (algebraMap A R), x * y = 0 := fun R _ _ => mul_eq_zero_of_mem_map hI
  choose l hl using fun i => exists_isLiftAt (p := p) (R := Localization.Away (a i)) hI hs
    (IsLocalization.Away.algebraMap_isUnit (a i)) (hU i) (h i)
  choose N₀ hN₀ using fun q : ι × ι => exists_extension hI (hU q.1) (h q.1) (hl q.1) (hl q.2)
  let N := Finset.univ.sup N₀
  choose e he α₀ β₀ γ₀ hα₀ hβ₀ hγ₀ he₀ using fun i k =>
    hN₀ (i, k) N (Finset.le_sup (Finset.mem_univ _))
  let W : ι → ι → X.Opens := fun i j => U i ⊓ U j
  have hW : ∀ i j, IsAffineOpen (W i j) := fun i j => isAffineOpen_inf p (hU i) (hU j)
  have hWin : ∀ i j, MapsInto I s (a i * a j) (W i j) := fun i j => (h i).inf (h j)
  have coords : ∀ (i j : ι) {m : Spec (.of (Localization.Away (a i * a j))) ⟶ X},
      IsLiftAt p I s m → ∃ χ : Functions p (W i j) →ₐ[A] Localization.Away (a i * a j),
        IsCoordinates p (hW i j) m χ := fun i j {m} hm =>
    hm.exists_isCoordinates hI (IsLocalization.Away.algebraMap_isUnit _) (hW i j) (hWin i j)
  choose A₁ hA₁ using fun i j => coords i j ((hl i).comp (awayMap (dvd_mul_right (a i) (a j))))
  choose A₂ hA₂ using fun i j => coords i j ((hl j).comp (awayMap (dvd_mul_left (a j) (a i))))
  choose G₁ hG₁ using fun i j k =>
    coords i j ((he i k).comp (awayMap (dvd_mul_right (a i) (a j))))
  choose G₂ hG₂ using fun i j k =>
    coords i j ((he j k).comp (awayMap (dvd_mul_left (a j) (a i))))
  -- the discrepancy of the extensions dies over triple overlaps
  have hM : ∀ i j k, ∃ M : ℕ, ∀ n, M ≤ n → ∀ x, a k ^ n • ((G₁ i j k x - A₁ i j x) -
      (G₂ i j k x - A₂ i j x) + a k ^ N • (A₁ i j x - A₂ i j x)) = 0 := fun i j k => by
    have : Algebra.Smooth A (Functions p (W i j)) := smooth_functions (hW i j)
    let c := a i * a j * a k
    let hc : a i * a j ∣ c := dvd_mul_right _ _
    let ρ := awayMap hc
    have hik : a i * a k ∣ c := ⟨a j, by ring⟩
    have hjk : a j * a k ∣ c := ⟨a i, by ring⟩
    obtain ⟨ε, hε⟩ :=
      ((hl k).comp (awayMap ((dvd_mul_left (a k) _) : a k ∣ c))).exists_isCoordinates
      hI (isUnit_algebraMap_away hc) (hW i j) (hWin i j)
    have hJ₁ := fun k => ((hl i).comp (awayMap (dvd_mul_right (a i) (a j)))).sub_mem
      ((he i k).comp (awayMap (dvd_mul_right (a i) (a j)))) (hA₁ i j) (hG₁ i j k)
    have hJ₂ := ((hl i).comp (awayMap (dvd_mul_right (a i) (a j)))).sub_mem
      ((he j k).comp (awayMap (dvd_mul_left (a j) (a i)))) (hA₁ i j) (hG₂ i j k)
    have hJ₃ := ((hl i).comp (awayMap (dvd_mul_right (a i) (a j)))).sub_mem
      ((hl j).comp (awayMap (dvd_mul_left (a j) (a i)))) (hA₁ i j) (hA₂ i j)
    obtain ⟨Q, hQ, hQJ⟩ := AlgHom.exists_apply_eq_add_sum (hsqz _) (A₁ i j)
      ![G₁ i j k, G₂ i j k, A₂ i j] (fun t => by
        fin_cases t
        exacts [hJ₁ k, hJ₂, hJ₃])
      ![1, -1, 1 - algebraMap A _ (a k ^ N)]
    have e₁ : ∀ x, ρ (G₁ i j k x) = ρ (A₁ i j x) + a k ^ N • (ε x - ρ (A₁ i j x)) := by
      refine eq_add_pow_smul hI (inf_le_left : W i j ≤ U i) (awayMap hik)
        ((hl i).comp (awayMap (dvd_mul_right (a i) (a k))))
        ((hl k).comp (awayMap (dvd_mul_left (a k) (a i)))) (hα₀ i k) (hβ₀ i k) (hγ₀ i k)
        (he₀ i k) (α' := ρ.comp (A₁ i j)) (β' := ε) (γ' := ρ.comp (G₁ i j k))
        (hW := hW i j) ?_ ?_ ?_
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp ((hA₁ i j).comp ρ)
        exact (restrictAway_restrictAway _ hc _).trans (restrictAway_restrictAway _ hik _).symm
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp hε
        exact (restrictAway_restrictAway _ hik _).symm
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp ((hG₁ i j k).comp ρ)
        exact (restrictAway_restrictAway _ hc _).trans (restrictAway_restrictAway _ hik _).symm
    have e₂ : ∀ x, ρ (G₂ i j k x) = ρ (A₂ i j x) + a k ^ N • (ε x - ρ (A₂ i j x)) := by
      refine eq_add_pow_smul hI (inf_le_right : W i j ≤ U j) (awayMap hjk)
        ((hl j).comp (awayMap (dvd_mul_right (a j) (a k))))
        ((hl k).comp (awayMap (dvd_mul_left (a k) (a j)))) (hα₀ j k) (hβ₀ j k) (hγ₀ j k)
        (he₀ j k) (α' := ρ.comp (A₂ i j)) (β' := ε) (γ' := ρ.comp (G₂ i j k))
        (hW := hW i j) ?_ ?_ ?_
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp ((hA₂ i j).comp ρ)
        exact (restrictAway_restrictAway _ hc _).trans (restrictAway_restrictAway _ hjk _).symm
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp hε
        exact (restrictAway_restrictAway _ hjk _).symm
      · refine (congrArg (fun m => IsCoordinates p (hW i j) m _) ?_).mp ((hG₂ i j k).comp ρ)
        exact (restrictAway_restrictAway _ hc _).trans (restrictAway_restrictAway _ hjk _).symm
    have hdiff : ∀ x, Q x - A₁ i j x = (G₁ i j k x - A₁ i j x) - (G₂ i j k x - A₂ i j x) +
        a k ^ N • (A₁ i j x - A₂ i j x) := fun x => by
      simp [hQ, Fin.sum_univ_three, Algebra.smul_def]
      ring
    obtain ⟨M, hM⟩ := AlgHom.exists_pow_smul_sub_eq_zero (hsqz _) ρ
      (fun _ hz => exists_pow_smul_eq_zero hz) (A₁ i j) Q hQJ fun x => by
        rw [← sub_eq_zero, ← map_sub, hdiff, map_add, map_sub, map_sub, map_sub, map_smul,
          map_sub, e₁, e₂]
        simp only [Algebra.smul_def]
        ring
    exact ⟨M, fun n hn x => by rw [← hdiff]; exact hM n hn x⟩
  choose M₀ hM₀ using fun q : ι × ι × ι => hM q.1 q.2.1 q.2.2
  let M := Finset.univ.sup M₀
  -- the partition of unity
  obtain ⟨c, hc⟩ : ∃ c : ι → A, ∑ k, c k * a k ^ (M + N) = 1 := by
    refine Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 ?_)
    rw [show Set.range (fun k => a k ^ (M + N)) = (fun x => x ^ (M + N)) '' Set.range a by
      rw [← Set.range_comp]; rfl]
    exact Ideal.span_pow_eq_top _ ha _
  choose B hB using fun i =>
    (hl i).exists_isCoordinates hI (IsLocalization.Away.algebraMap_isUnit (a i)) (hU i) (h i)
  choose E hE using fun i k =>
    (he i k).exists_isCoordinates hI (IsLocalization.Away.algebraMap_isUnit (a i)) (hU i) (h i)
  choose H hH hHJ using fun i => AlgHom.exists_apply_eq_add_sum (hsqz _) (B i) (E i)
    (fun k => (hl i).sub_mem (he i k) (hB i) (hE i k))
    fun k => algebraMap A _ (c k * a k ^ M)
  refine ⟨fun i => point p (hU i) (H i), fun i => (hl i).of_sub_mem (hB i) (hHJ i),
    fun i j => ?_⟩
  -- coordinates of the corrected lifts on the overlap
  have key : ∀ (i' : ι) {w : a i' ∣ a i * a j} (hle : W i j ≤ U i')
      (A' : Functions p (W i j) →ₐ[A] Localization.Away (a i * a j))
      (G' : ι → Functions p (W i j) →ₐ[A] Localization.Away (a i * a j))
      (_ : IsCoordinates p (hW i j) (restrictAway w (l i')) A')
      (_ : ∀ k, IsCoordinates p (hW i j) (restrictAway w (e i' k)) (G' k))
      (K : Functions p (W i j) →ₐ[A] Localization.Away (a i * a j))
      (_ : ∀ x, K x = A' x + ∑ k, algebraMap A _ (c k * a k ^ M) * (G' k x - A' x)),
      IsCoordinates p (hW i j) (restrictAway w (point p (hU i') (H i'))) K := by
    intro i' w hle A' G' hA' hG' K hK
    refine (isCoordinates_comp_res_iff hle (hW := hU i')).1 ?_
    have h₁ := ((isCoordinates_comp_res_iff hle (hW := hU i')).2 hA').unique
      ((hB i').comp (awayMap w))
    have h₂ := fun k => ((isCoordinates_comp_res_iff hle (hW := hU i')).2 (hG' k)).unique
      ((hE i' k).comp (awayMap w))
    rw [show K.comp (res p hle) = (awayMap w).comp (H i') from AlgHom.ext fun y => by
      show K (res p hle y) = awayMap w (H i' y)
      rw [hK, hH, map_add, map_sum]
      refine congrArg₂ (· + ·) (AlgHom.congr_fun h₁ y) (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_mul (awayMap w), AlgHom.commutes, map_sub]
      exact congrArg₂ (fun u v => algebraMap A _ (c k * a k ^ M) * (u - v))
        (AlgHom.congr_fun (h₂ k) y) (AlgHom.congr_fun h₁ y)]
    exact (map_comp_point (hU i') (H i') (awayMap w)).symm
  have hJ : ∀ k x, G₁ i j k x - A₁ i j x ∈ _ := fun k =>
    ((hl i).comp (awayMap (dvd_mul_right (a i) (a j)))).sub_mem
      ((he i k).comp (awayMap (dvd_mul_right (a i) (a j)))) (hA₁ i j) (hG₁ i j k)
  obtain ⟨K, hK, -⟩ := AlgHom.exists_apply_eq_add_sum (hsqz _) (A₁ i j) (G₁ i j) hJ
    fun k => algebraMap A _ (c k * a k ^ M)
  have hK' : ∀ x, K x = A₂ i j x + ∑ k, algebraMap A _ (c k * a k ^ M) *
      (G₂ i j k x - A₂ i j x) := fun x => by
    have h₀ := fun k => hM₀ (i, j, k) M (Finset.le_sup (Finset.mem_univ _)) x
    have h₁ : ∑ k, algebraMap A (Localization.Away (a i * a j)) (c k) * (a k ^ M •
        ((G₁ i j k x - A₁ i j x) - (G₂ i j k x - A₂ i j x) +
          a k ^ N • (A₁ i j x - A₂ i j x))) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [h₀, mul_zero]
    have h₂ := congrArg (algebraMap A (Localization.Away (a i * a j))) hc
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_one, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, pow_add, ← mul_assoc,
      ← Finset.sum_mul] at h₁ h₂ ⊢
    simp only [hK, map_mul, map_pow, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linear_combination h₁ - (A₁ i j x - A₂ i j x) * h₂
  rw [← show point p (hW i j) K = restrictAway _ (point p (hU i) (H i)) from
      key i inf_le_left _ _ (hA₁ i j) (hG₁ i j) K hK,
    ← show point p (hW i j) K = restrictAway _ (point p (hU j) (H j)) from
      key j inf_le_right _ _ (hA₂ i j) (hG₂ i j) K hK']

/-- Lifting along a square-zero thickening of an affine base. -/
theorem exists_section (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (hs : s ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃ l : Spec (.of A) ⟶ X, l ≫ p = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = s := by
  let i₀ : PrimeSpectrum (A ⧸ I) → PrimeSpectrum A := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hind : Topology.IsEmbedding i₀ :=
    PrimeSpectrum.isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  let S : Set A := {a | ∃ U : X.Opens, IsAffineOpen U ∧ MapsInto I s a U}
  have hS : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨z, hz⟩ : (⟨P, hP.isPrime⟩ : PrimeSpectrum A) ∈ Set.range i₀ := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker, (PrimeSpectrum.zeroLocus_eq_univ_iff _).2 fun x hx =>
          ⟨2, by rw [pow_two]; exact hI x hx x hx⟩]
      trivial
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (s z)) isOpen_univ
    obtain ⟨O, hO, hOU⟩ := hind.isInducing.isOpen_iff.1 (s ⁻¹ᵁ U).isOpen
    have hzO : i₀ z ∈ O := (Set.ext_iff.1 hOU z).2 hzU
    obtain ⟨_, ⟨a, rfl⟩, haz, haO⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hzO hO
    refine (hz ▸ haz) (hle (Ideal.subset_span ⟨U, hU, fun w hw => ?_⟩))
    exact (Set.ext_iff.1 hOU w).1 (haO hw)
  obtain ⟨S', hS', hspan⟩ := (Ideal.span_eq_top_iff_finite S).1 hS
  choose U hU hin using fun a : S' => hS' a.2
  have ha : Ideal.span (Set.range (Subtype.val : S' → A)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hspan
  obtain ⟨L, hL, hcompat⟩ := exists_compatible_lifts hI hs (Subtype.val : S' → A) ha U hU hin
  obtain ⟨l, hl⟩ := exists_glue (Subtype.val : S' → A) ha L hcompat
  refine ⟨l, Scheme.Cover.hom_ext
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A) (Subtype.val : S' → A) ha).openCover
    _ _ fun (i : S') => ?_, ?_⟩
  · show Spec.map _ ≫ l ≫ p = Spec.map _ ≫ 𝟙 _
    rw [← Category.assoc, hl, (hL i).over, Category.comp_id]
  · refine Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of (A ⧸ I))
      (fun a : S' => Ideal.Quotient.mk I a.1) ?_).openCover _ _ fun (i : S') => ?_
    · rw [show (fun a : S' => Ideal.Quotient.mk I a.1) = Ideal.Quotient.mk I ∘ Subtype.val from rfl,
        Set.range_comp, ← Ideal.map_span, ha, Ideal.map_top]
    let T := Localization.Away (Ideal.Quotient.mk I i.1)
    let ψ : Localization.Away i.1 →ₐ[A] T :=
      IsLocalization.Away.liftAlgHom i.1 (f := Algebra.ofId A T)
        (show IsUnit (algebraMap A T i.1) by
          rw [IsScalarTower.algebraMap_apply A (A ⧸ I) T]
          exact IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I i.1))
    have hker : I.map (algebraMap A (Localization.Away i.1)) ≤ RingHom.ker ψ.toRingHom := by
      refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      show ψ (algebraMap A _ x) = 0
      rw [ψ.commutes, IsScalarTower.algebraMap_apply A (A ⧸ I) T,
        show algebraMap A (A ⧸ I) x = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    let ψ' := Ideal.Quotient.lift _ ψ.toRingHom fun _ hx => hker hx
    show Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) T)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) T)) ≫ s
    have e₁ : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) T)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away i.1))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
        ((IsScalarTower.algebraMap_apply A (A ⧸ I) T x).symm.trans (ψ.commutes x).symm)))
    have e₂ : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) T)) =
        Spec.map (CommRingCat.ofHom ψ') ≫ Spec.map (CommRingCat.ofHom (Ideal.quotientMap
          (I.map (algebraMap A (Localization.Away i.1))) (algebraMap A (Localization.Away i.1))
          Ideal.le_comap_map)) := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext
        fun x => ((IsScalarTower.algebraMap_apply A (A ⧸ I) T x).symm.trans
          (ψ.commutes x).symm))))
    rw [← Category.assoc, e₁, Category.assoc, Category.assoc, hl, (hL i).restrict,
      ← Category.assoc, ← e₂]

end AlgebraicGeometry.SmoothLifting

namespace AlgebraicGeometry

open SmoothLifting

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] [IsSeparated f]

/-- **Smooth separated morphisms lift points along nilpotent thickenings of affine schemes.** -/
theorem Smooth.exists_lift_of_isNilpotent {A : Type u} [CommRing A] (I : Ideal A)
    (hI : IsNilpotent I) (g : Spec (.of (A ⧸ I)) ⟶ X) (h : Spec (.of A) ⟶ Y)
    (hgh : g ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ h) :
    ∃ l : Spec (.of A) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ l = g ∧
      l ≫ f = h := by
  revert g h hgh
  refine Ideal.IsNilpotent.induction_on (S := A) I hI
    (P := fun ⦃S⦄ _ J => ∀ (g : Spec (.of (S ⧸ J)) ⟶ X) (h : Spec (.of S) ⟶ Y),
      g ≫ f = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ h →
      ∃ l : Spec (.of S) ⟶ X, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ l = g ∧
        l ≫ f = h) ?_ ?_
  · intro S _ J hJ g h hgh
    have hJ' : ∀ x ∈ J, ∀ y ∈ J, x * y = 0 := fun x hx y hy => by
      have := Ideal.mul_mem_mul hx hy
      rwa [← pow_two, hJ] at this
    obtain ⟨l, hl, hls⟩ := exists_section (p := pullback.snd f h)
      (s := pullback.lift g _ hgh) hJ' (pullback.lift_snd _ _ _)
    refine ⟨l ≫ pullback.fst f h, ?_, ?_⟩
    · rw [← Category.assoc, hls, pullback.lift_fst]
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hl, Category.id_comp]
  · intro S _ I J hIJ h₁ h₂ g h hgh
    let e : (S ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* S ⧸ J :=
      (DoubleQuot.quotQuotEquivQuotSup I J).trans (Ideal.quotEquivOfEq (sup_eq_right.2 hIJ))
    have he : e.toRingHom.comp ((Ideal.Quotient.mk (J.map (Ideal.Quotient.mk I))).comp
        (Ideal.Quotient.mk I)) = Ideal.Quotient.mk J := RingHom.ext fun _ => rfl
    have he' : (Ideal.Quotient.mk (J.map (Ideal.Quotient.mk I))).comp (Ideal.Quotient.mk I) =
        e.symm.toRingHom.comp (Ideal.Quotient.mk J) := RingHom.ext fun x =>
      e.injective ((RingHom.congr_fun he x).trans (e.apply_symm_apply _).symm)
    obtain ⟨l₁, hl₁, hl₁f⟩ := h₂ (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ g)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ h) (by
        rw [Category.assoc, hgh, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
          ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, he'])
    obtain ⟨l, hl, hlf⟩ := h₁ l₁ h hl₁f
    refine ⟨l, ?_, hlf⟩
    rw [← he, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
      Category.assoc, Category.assoc, hl, hl₁, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
    exact (congrArg (· ≫ g) (Spec.map_id _)).trans (Category.id_comp g)

/-- The lifting property for a surjective map of rings with nilpotent kernel. -/
theorem Smooth.exists_lift_of_surjective {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) (hker : IsNilpotent (RingHom.ker φ.hom)) (g : Spec B ⟶ X)
    (h : Spec A ⟶ Y) (hgh : g ≫ f = Spec.map φ ≫ h) :
    ∃ l : Spec A ⟶ X, Spec.map φ ≫ l = g ∧ l ≫ f = h := by
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have he : φ = CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom)) ≫
      CommRingCat.ofHom e.toRingHom := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  obtain ⟨l, hl, hlf⟩ := Smooth.exists_lift_of_isNilpotent f (A := A) (RingHom.ker φ.hom) hker
    (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ g) h (by
      rw [Category.assoc, hgh]
      refine (congrArg (fun q : A ⟶ B => Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Spec.map q ≫ h) he).trans ?_
      rw [Spec.map_comp, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp,
        RingEquiv.symm_toRingHom_comp_toRingHom]
      exact congrArg (· ≫ h) ((congrArg (· ≫ _) (Spec.map_id _)).trans (Category.id_comp _)))
  refine ⟨l, ?_, hlf⟩
  rw [he, Spec.map_comp, Category.assoc, hl, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom]
  exact (congrArg (· ≫ g) (Spec.map_id B)).trans (Category.id_comp g)

end AlgebraicGeometry

end
