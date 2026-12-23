import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.UniversalProduct

/-!
# The cocycle of a map to the linear combinations of points of a sphere

A map from a space `X` to the linear combinations of points of the `n`-sphere with coefficients in
`R` pulls the universal cocycle back to a singular cocycle of `X`. Products of maps give cup
products, relative to a subset where the first map is zero.

## Main definitions and results

* `ComplementaryLemmas.LinearSphere.mapCocycle`: the cocycle of a map.
* `ComplementaryLemmas.LinearSphere.mapCocycle_mem`: it is a relative cocycle.
* `ComplementaryLemmas.LinearSphere.mapCocycle_product_sub_mem`: it is multiplicative.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.LinearSphere

open MultiCocycle

section Group

variable {A : Type} [AddCommGroup A] {X Y : TopCat.{0}} {n N : ℕ}

/-- The pullback of the universal cocycle along a map. -/
def mapCocycle (f : C(X, LinearSphere A n)) : (TopCat.toSSet.obj X) _⦋n⦌ → A :=
  SSet.pullCochain (TopCat.toSSet.map (TopCat.ofHom f)) (universal A n)

/-- The value of the cocycle of a map at a singular simplex. -/
theorem mapCocycle_apply (f : C(X, LinearSphere A n)) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    mapCocycle f s = universal A n ((TopCat.toSSetObjEquiv (TopCat.of (LinearSphere A n)) _).symm
      (f.comp (TopCat.toSSetObjEquiv X _ s))) :=
  rfl

/-- The cocycle of a map is a cocycle. -/
theorem coboundary_mapCocycle (f : C(X, LinearSphere A n)) :
    SSet.coboundary (mapCocycle f) = 0 := by
  rw [mapCocycle, SSet.coboundary_pullCochain, coboundary_universal, SSet.pullCochain_zero]

/-- The cocycle of a map vanishes on the simplices that go to zero. -/
theorem mapCocycle_eq_zero {f : C(X, LinearSphere A n)} {s : (TopCat.toSSet.obj X) _⦋n⦌}
    (h : ∀ t, f (TopCat.toSSetObjEquiv X _ s t) =
      (OrthogonalSpectrum.reducedLinearization A).base n) : mapCocycle f s = 0 := by
  have e : f.comp (TopCat.toSSetObjEquiv X _ s) = pointMap (0 : (space A n) _⦋n⦌) :=
    ContinuousMap.ext fun t => (h t).trans (by
      ext x
      exact (coeff_point (0 : MultiCocycle A (Fin (n + 1)) n) t x).symm)
  rw [mapCocycle_apply, e]
  exact universal_pointMap 0

end Group

section Ring

variable {R : Type} [CommRing R] {X Y : TopCat.{0}} {n m k : ℕ} {S : Set X}

/-- The signed coboundary in terms of the alternating sum over the faces. -/
theorem singularCochainCoboundary_apply (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n c = (-1 : ℤ) ^ n • SSet.coboundary c := by
  funext s
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, LinearMap.funLeft_apply]
  rfl

/-- A relative cocycle is a cocycle. -/
theorem coboundary_eq_zero_of_mem {c : (TopCat.toSSet.obj X) _⦋n⦌ → R}
    (h : c ∈ relativeSingularCocycles R R X {S} n) : SSet.coboundary c = 0 := by
  have h' := (singularCochainCoboundary_apply c).symm.trans (LinearMap.mem_ker.1 h.2)
  rcases neg_one_pow_eq_or ℤ n with e | e <;> simpa [e] using h'

/-- The relative cochains vanish on the simplices in `S`. -/
theorem mem_relativeSingularCochains_iff {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} :
    c ∈ relativeSingularCochains R R X {S} n ↔
      ∀ s, (∀ t, TopCat.toSSetObjEquiv X _ s t ∈ S) → c s = 0 := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply,
    Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff]

/-- The cocycle of a map that is zero on `S` is a cocycle relative to `S`. -/
theorem mapCocycle_mem {f : C(X, LinearSphere R n)}
    (h : ∀ x ∈ S, f x = (OrthogonalSpectrum.reducedLinearization R).base n) :
    mapCocycle f ∈ relativeSingularCocycles R R X {S} n := by
  refine ⟨mem_relativeSingularCochains_iff.2 fun s hs => mapCocycle_eq_zero fun t => h _ (hs t),
    LinearMap.mem_ker.2 ?_⟩
  rw [singularCochainCoboundary_apply, coboundary_mapCocycle, smul_zero]

/-- The relative coboundaries are the coboundaries of cochains that vanish on the simplices in
`S`. -/
theorem mem_relativeSingularCoboundaries_succ_iff {c : (TopCat.toSSet.obj X) _⦋n + 1⦌ → R} :
    c ∈ relativeSingularCoboundaries R R X {S} (n + 1) ↔ ∃ w : (TopCat.toSSet.obj X) _⦋n⦌ → R,
      (∀ s, (∀ t, TopCat.toSSetObjEquiv X _ s t ∈ S) → w s = 0) ∧ SSet.coboundary w = c := by
  have e (w : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
      singularCochainCoboundary R R X n ((-1 : ℤ) ^ n • w) = SSet.coboundary w := by
    rw [map_zsmul, singularCochainCoboundary_apply, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(-1 : ℤ) ^ n • w, mem_relativeSingularCochains_iff.1 (zsmul_mem hw _), ?_⟩
    rw [← e, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, zsmul_mem (mem_relativeSingularCochains_iff.2 hw) _, e w⟩

/-- The coboundaries relative to the empty set. -/
theorem mem_relativeSingularCoboundaries_empty_iff {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} :
    c ∈ relativeSingularCoboundaries R R X {∅} n ↔ StableMappingClass.IsCoboundary c := by
  cases n with
  | zero => exact Submodule.mem_bot R
  | succ n =>
    rw [mem_relativeSingularCoboundaries_succ_iff]
    exact exists_congr fun w => and_iff_right fun s hs => (hs (stdSimplex.vertex 0)).elim

/-- A coboundary on a simplicial set pulls back to a relative coboundary along a map that agrees on
`S` with a map on which it vanishes. -/
theorem pullCochain_mem_relativeSingularCoboundaries {B : SSet} {f g : TopCat.toSSet.obj X ⟶ B}
    {c : B _⦋k⦌ → R} (hc : StableMappingClass.IsCoboundary c) (hg : SSet.pullCochain g c = 0)
    (h : ∀ (l : ℕ) (s : (TopCat.toSSet.obj X) _⦋l⦌),
      (∀ t, TopCat.toSSetObjEquiv X _ s t ∈ S) → f.app _ s = g.app _ s) :
    SSet.pullCochain f c ∈ relativeSingularCoboundaries R R X {S} k := by
  cases k with
  | zero => exact (Submodule.mem_bot R).2 (congrArg (SSet.pullCochain f) hc)
  | succ l =>
    obtain ⟨w, rfl⟩ := hc
    refine mem_relativeSingularCoboundaries_succ_iff.2
      ⟨SSet.pullCochain f w - SSet.pullCochain g w,
        fun s hs => sub_eq_zero.2 (congrArg w (h l s hs)), ?_⟩
    refine (_root_.map_sub (SSet.coboundaryHom (A := R) _ l) _ _).trans ?_
    rw [SSet.coboundaryHom_apply, SSet.coboundaryHom_apply, SSet.coboundary_pullCochain,
      SSet.coboundary_pullCochain, hg, sub_zero]

/-- The cocycle of a product of maps is the cup product of their cocycles, up to a coboundary
relative to a subset where the first map is zero. -/
theorem mapCocycle_product_sub_mem (h : n + m = k) {f : C(X, LinearSphere R n)}
    {g : C(X, LinearSphere R m)} {p : C(X, LinearSphere R k)}
    (hp : ∀ x, p x = LinearSphereRing.product h (f x) (g x))
    (hf : ∀ x ∈ S, f x = (OrthogonalSpectrum.reducedLinearization R).base n) :
    mapCocycle p - cochainCupAux (LinearMap.mul R R) n m k (mapCocycle f) (mapCocycle g) ∈
      relativeSingularCoboundaries R R X {S} k := by
  let b (l : ℕ) : C(X, LinearSphere R l) :=
    .const _ ((OrthogonalSpectrum.reducedLinearization R).base l)
  have hb (l : ℕ) : mapCocycle (b l) = 0 := funext fun s => mapCocycle_eq_zero fun _ => rfl
  let F (f : C(X, LinearSphere R n)) := lift (TopCat.toSSet.map (TopCat.ofHom f))
    (TopCat.toSSet.map (TopCat.ofHom g))
  have hF (f : C(X, LinearSphere R n)) (p : C(X, LinearSphere R k))
      (hp : ∀ x, p x = LinearSphereRing.product h (f x) (g x)) : SSet.pullCochain (F f)
      (SSet.pullCochain (productMap h) (universal R k) - cochainCupAux (LinearMap.mul R R) n m k
        (SSet.pullCochain (fst _ _) (universal R n)) (SSet.pullCochain (snd _ _) (universal R m))) =
      mapCocycle p - cochainCupAux (LinearMap.mul R R) n m k (mapCocycle f) (mapCocycle g) := by
    funext s
    refine congrArg₂ (· - ·) (congrArg (universal R k) (congrArg (TopCat.toSSetObjEquiv
      (TopCat.of (LinearSphere R k)) _).symm (?_ : _ = p.comp (TopCat.toSSetObjEquiv X _ s)))) rfl
    exact ContinuousMap.ext fun t => (hp _).symm
  rw [← hF f p hp]
  refine pullCochain_mem_relativeSingularCoboundaries (g := F (b n))
    (isCoboundary_universal_product h) ?_ fun l s hs => ?_
  · rw [hF (b n) (b k) fun x => LinearSphereRing.ext_value fun z => (zero_mul _).symm, hb, hb,
      map_zero, LinearMap.zero_apply, sub_zero]
  · refine Prod.ext (congrArg (TopCat.toSSetObjEquiv (TopCat.of (LinearSphere R n)) _).symm
      (?_ : f.comp (TopCat.toSSetObjEquiv X _ s) = (b n).comp (TopCat.toSSetObjEquiv X _ s))) rfl
    exact ContinuousMap.ext fun t => hf _ (hs t)

/-- The cocycle of the constant map at the unit is the constant function `1`. -/
theorem mapCocycle_eq_one {f : C(X, LinearSphere R 0)} (hf : ∀ x, f x = LinearSphereRing.one R) :
    mapCocycle f = fun _ => 1 := by
  funext s
  let c : (space R 0) _⦋0⦌ := (⟨fun _ => 1, fun i => i.elim0⟩ : MultiCocycle R (Fin 1) 0)
  have e : f.comp (TopCat.toSSetObjEquiv X _ s) = pointMap c :=
    ContinuousMap.ext fun t => (hf _).trans (LinearSphereRing.ext_value fun z =>
      (LinearSphereRing.value_one z).trans (coeff_point (k := 0) c t z).symm)
  rw [mapCocycle_apply, e]
  exact universal_pointMap c

end Ring

end ComplementaryLemmas.LinearSphere
