import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility

/-!
# Values on generators of degree one are locally values from degree zero

Values of classes on the generators of degree one of `A` that kill the linear differential come
from degree zero exactly when finitely many linear equations over `H₀(B)` can be solved, one for
each of finitely many pairs that generate the classes of pairs.  So they come from degree zero as
soon as they do so near every prime of `H₀(B)`.

* `DerivedGeometry.exists_finite_equations`: the equations;
* `DerivedGeometry.exists_evalValues_eq_of_local`: locality;
* `DerivedGeometry.isRelatedClass_of_local`: classes related near every prime are related.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open Amplitude FreeGenerators DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) {n : ℕ} {x : Fin n → A.zeroCycles}

omit [Algebra ℚ k] in
/-- Values that kill the linear differential of the generators of degree two kill it on all
chains of degree two. -/
theorem evalValues_linearD_eq_zero {B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    {e : GA.Index → B.zeroHomology}
    (he : ∀ i, GA.degree i = 2 → evalValues GA f e (GA.linearPart (A.obj.d (GA.gen i))) = 0)
    {η : GA.LinearModule} (hη : η ∈ GA.linearPiece 2) :
    evalValues GA f e (GA.linearD η) = 0 := by
  rw [← η.sum_single, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_eq_zero fun i hi => ?_
  show evalValues GA f e (GA.linearD (Finsupp.single i (η i))) = 0
  rw [GA.linearD_single, LinearMap.map_smulₛₗ,
    he i (by_contra fun h => Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hη i h)),
    smul_zero]

/-- **The equations.** Finitely many pairs decide whether values on the generators of degree one
that kill the linear differential come from degree zero. -/
theorem exists_finite_equations [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hfin : IsFiniteDegreeOne GA) :
    ∃ (m : ℕ) (z : Fin m → GA.LinearModule) (v : Fin m → Fin n → A.zeroHomology),
      (∀ j, IsPair GA x (z j) (v j)) ∧
        ∀ {B : CommDGAlgCat.{u} k} (f : A ⟶ B) (e : GA.Index → B.zeroHomology),
          (∀ i, GA.degree i = 2 → evalValues GA f e (GA.linearPart (A.obj.d (GA.gen i))) = 0) →
          ∀ (h : B.zeroHomology) (μ : Fin n → B.zeroHomology),
            (∀ j, h * evalValues GA f e (z j) = ∑ l, mapZeroHomology f (v j l) * μ l) →
            ∃ ψ : GA.Index → B.zeroHomology, ∀ i, GA.degree i = 1 →
              h * e i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  classical
  have := finite_pairClasses GA x hfin
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' A.zeroHomology (PairClasses GA x)
  choose q hq using fun j =>
    Submodule.Quotient.mk_surjective (LinearMap.range (pairBoundary GA x)) (π (Pi.single j 1))
  refine ⟨m, fun j => (q j).1.1.1, fun j => (q j).1.2,
    fun j => (mem_ker_pairDiff GA x).1 (q j).2, fun {B} f e he h μ hμ => ?_⟩
  let ζ := mapZeroHomology f
  -- the defect of the equations is a form on pairs
  let E : GA.linearPiece 1 × (Fin n → A.zeroHomology) → B.zeroHomology := fun p =>
    h * evalValues GA f e p.1.1 - ∑ l, ζ (p.2 l) * μ l
  have hEadd : ∀ p p', E (p + p') = E p + E p' := fun p p' => by
    simp only [E, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
    abel
  have hEsmul : ∀ (c : A.zeroHomology) p, E (c • p) = ζ c * E p := fun c p => by
    simp only [E, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, LinearMap.map_smulₛₗ,
      Pi.smul_apply, smul_eq_mul, map_mul, mul_sub, Finset.mul_sum]
    refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun l _ => mul_assoc _ _ _)
    show h * (ζ c * _) = ζ c * (h * _)
    ring
  have hker : ∀ p : LinearMap.ker (pairDiff GA x), E p.1 = 0 := fun p => by
    obtain ⟨c, hc⟩ := hπ (Submodule.Quotient.mk p)
    have hmk : Submodule.Quotient.mk p =
        (Submodule.Quotient.mk (∑ j, c j • q j) : PairClasses GA x) := by
      rw [← hc, show c = ∑ j, c j • (Pi.single j (1 : A.zeroHomology) : Fin m → A.zeroHomology) from
        funext fun i => by simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, ← Submodule.mkQ_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.mkQ_apply, hq]
      simp [Finset.sum_apply, Pi.single_apply]
    obtain ⟨η, hη⟩ := (Submodule.Quotient.eq _).1 hmk
    have hp : p = pairBoundary GA x η + ∑ j, c j • q j := by rw [hη, sub_add_cancel]
    have hsum : E (∑ j, c j • q j : LinearMap.ker (pairDiff GA x)).1 = 0 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      let Ehom := AddMonoidHom.mk' E hEadd
      show Ehom _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      show E (c j • (q j).1) = 0
      rw [hEsmul, show E (q j).1 = 0 from sub_eq_zero.2 (hμ j), mul_zero]
    rw [hp, Submodule.coe_add, hEadd, hsum, add_zero]
    show h * evalValues GA f e (GA.linearD η.1) - ∑ l, ζ ((0 : Fin n → A.zeroHomology) l) * μ l = 0
    rw [evalValues_linearD_eq_zero GA he η.2, mul_zero, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun l _ => by rw [Pi.zero_apply, map_zero, zero_mul]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (pairDiff GA x) LinearMap.id
    (surjective_pairDiff GA x hx)
  let res : GA.LinearModule →ₗ[A.zeroHomology] GA.linearPiece 0 :=
    Finsupp.restrictDom A.zeroHomology A.zeroHomology {i | GA.degree i = 0}
  let Θ : GA.LinearModule → B.zeroHomology := fun w => E (σ (res w))
  refine ⟨fun i => Θ (Finsupp.single i 1), fun i hi => ?_⟩
  have hΘ : ∀ w, evalValues GA f (fun i => Θ (Finsupp.single i 1)) w = Θ w := fun w => by
    induction w using Finsupp.induction_linear with
    | zero =>
      simp only [Θ, map_zero]
      exact ((AddMonoidHom.mk' E hEadd).map_zero).symm
    | add a b ha hb =>
      simp only [Θ, map_add] at ha hb ⊢
      rw [ha, hb, hEadd]
    | single j c =>
      rw [evalValues_single]
      show _ = E (σ (res (Finsupp.single j c)))
      rw [← Finsupp.smul_single_one j c, map_smul, map_smul, hEsmul]
  let z : GA.linearPiece 1 := ⟨Finsupp.single i 1, Finsupp.single_mem_supported _ _ hi⟩
  have hdz : GA.linearDiff 0 z = pairDiff GA x (z, 0) := by
    refine Subtype.ext ?_
    rw [coe_pairDiff]
    simp [FreeGenerators.coe_linearDiff]
  have hmem : (z, (0 : Fin n → A.zeroHomology)) - σ (GA.linearDiff 0 z) ∈
      LinearMap.ker (pairDiff GA x) := by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, hdz, sub_self]
  have h0 := hker ⟨_, hmem⟩
  have hEz : E (z, 0) = h * e i := by
    show h * evalValues GA f e (Finsupp.single i 1) - ∑ l, ζ ((0 : Fin n → A.zeroHomology) l) * μ l
      = h * e i
    rw [evalValues_single, map_one, one_mul, sub_eq_self]
    exact Finset.sum_eq_zero fun l _ => by rw [Pi.zero_apply, map_zero, zero_mul]
  have hres : res (GA.linearPart (A.obj.d (GA.gen i))) = GA.linearDiff 0 z := by
    rw [show GA.linearPart (A.obj.d (GA.gen i)) = (GA.linearDiff 0 z).1 by
      simp [z, FreeGenerators.coe_linearDiff, GA.linearD_single]]
    have hr : ∀ w : GA.linearPiece 0, res w.1 = w :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype {i | GA.degree i = 0})
    exact hr _
  have h1 : E ((z, (0 : Fin n → A.zeroHomology)) - σ (GA.linearDiff 0 z)) =
      E (z, 0) - E (σ (GA.linearDiff 0 z)) := (AddMonoidHom.mk' E hEadd).map_sub _ _
  rw [h1, hEz, sub_eq_zero] at h0
  rw [hΘ]
  show h * e i = E (σ (res _))
  rw [hres, h0]

/-- **Locality.** Values on the generators of degree one that kill the linear differential and
come from degree zero near every prime of `H₀(B)` come from degree zero. -/
theorem exists_evalValues_eq_of_local [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hfin : IsFiniteDegreeOne GA)
    {B : CommDGAlgCat.{u} k} (f : A ⟶ B) (e : GA.Index → B.zeroHomology)
    (he : ∀ i, GA.degree i = 2 → evalValues GA f e (GA.linearPart (A.obj.d (GA.gen i))) = 0)
    (hloc : ∀ p : Ideal B.zeroHomology, p.IsPrime → ∃ (C : CommDGAlgCat.{u} k) (g : B ⟶ C),
      ∃ b ∉ p, (∀ w : C.zeroHomology, ∃ (N : ℕ) (u : B.zeroHomology),
          mapZeroHomology g b ^ N * w = mapZeroHomology g u) ∧
        (∀ u, mapZeroHomology g u = 0 → ∃ N : ℕ, b ^ N * u = 0) ∧
        ∃ ψ : GA.Index → C.zeroHomology, ∀ i, GA.degree i = 1 →
          mapZeroHomology g (e i) =
            evalValues GA (f ≫ g) ψ (GA.linearPart (A.obj.d (GA.gen i)))) :
    ∃ ψ : GA.Index → B.zeroHomology, ∀ i, GA.degree i = 1 →
      e i = evalValues GA f ψ (GA.linearPart (A.obj.d (GA.gen i))) := by
  classical
  obtain ⟨m, z, v, hpair, key⟩ := exists_finite_equations GA hx hfin
  let ζ := mapZeroHomology f
  let M : Submodule B.zeroHomology (Fin m → B.zeroHomology) :=
    Submodule.span B.zeroHomology (Set.range fun l j => ζ (v j l))
  let w : Fin m → B.zeroHomology := fun j => evalValues GA f e (z j)
  let J : Ideal B.zeroHomology := M.comap (LinearMap.toSpanSingleton B.zeroHomology _ w)
  suffices hJ : J = ⊤ by
    have h1 : (1 : B.zeroHomology) • w ∈ M :=
      show (1 : B.zeroHomology) ∈ J from hJ ▸ Submodule.mem_top
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
    obtain ⟨ψ, hψ⟩ := key f e he 1 μ fun j => by
      refine (congrFun hμ j).symm.trans ?_
      simp [Finset.sum_apply, ζ, mul_comm]
    exact ⟨ψ, fun i hi => by rw [← hψ i hi, one_mul]⟩
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨C, g, b, hb, hsurj, htor, ψ, hψ⟩ := hloc p hp.isPrime
  let γ := mapZeroHomology g
  have hcomp : ∀ a, mapZeroHomology (f ≫ g) a = γ (ζ a) := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  have hev : ∀ y, γ (evalValues GA f e y) = evalValues GA (f ≫ g) (fun i => γ (e i)) y :=
    fun y => by
    induction y using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
    | add a b ha hb => rw [LinearMap.map_add, LinearMap.map_add, map_add, ha, hb]
    | single i c => rw [evalValues_single, evalValues_single, map_mul, hcomp]
  -- the equations over `H₀(C)`
  let μ' : Fin n → C.zeroHomology := fun l => evalValues GA (f ≫ g) ψ (GA.linearPart (x l).1)
  have heq : ∀ j, γ (w j) = ∑ l, γ (ζ (v j l)) * μ' l := fun j => by
    obtain ⟨hz, hdz⟩ := hpair j
    have hd : evalValues GA (f ≫ g) ψ (GA.linearD (z j)) =
        evalValues GA (f ≫ g) (fun i => γ (e i)) (z j) := by
      rw [← (z j).sum_single, map_finsuppSum, map_finsuppSum, map_finsuppSum]
      refine Finset.sum_congr rfl fun i hi => ?_
      show evalValues GA (f ≫ g) ψ (GA.linearD (Finsupp.single i (z j i))) =
        evalValues GA (f ≫ g) (fun i => γ (e i)) (Finsupp.single i (z j i))
      rw [GA.linearD_single, LinearMap.map_smulₛₗ, evalValues_single,
        hψ i (by_contra fun h => Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hz i h))]
      rfl
    rw [hev, ← hd, hdz, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [LinearMap.map_smulₛₗ]
    show mapZeroHomology (f ≫ g) (v j l) * _ = _
    rw [hcomp]
  choose N u hu using fun l => hsurj (μ' l)
  let N₀ := ∑ l, N l
  let U : Fin n → B.zeroHomology := fun l => b ^ (N₀ - N l) * u l
  have hU : ∀ l, γ (U l) = γ b ^ N₀ * μ' l := fun l => by
    rw [map_mul, ← hu, map_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l))]
  choose K hK using fun j => htor (b ^ N₀ * w j - ∑ l, ζ (v j l) * U l) (by
    rw [map_sub, map_mul, map_pow, map_sum, heq, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hU]; ring)
  let K₀ := ∑ j, K j
  have hmem : b ^ (K₀ + N₀) ∈ J := by
    show b ^ (K₀ + N₀) • w ∈ M
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun l => b ^ K₀ * U l, funext fun j => ?_⟩
    have hj := hK j
    obtain ⟨d, hd⟩ : ∃ d, K₀ = d + K j := ⟨K₀ - K j, (Nat.sub_add_cancel
      (Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))).symm⟩
    have h' : b ^ K₀ * (b ^ N₀ * w j - ∑ l, ζ (v j l) * U l) = 0 := by
      rw [hd, pow_add, mul_assoc, hj, mul_zero]
    rw [mul_sub, sub_eq_zero, Finset.mul_sum, ← mul_assoc, ← pow_add] at h'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h']
    exact Finset.sum_congr rfl fun l _ => by ring
  exact hb (hp.isPrime.mem_of_pow_mem _ (hle hmem))

/-- **Relation is local.** Classes that are related after `g : B → C`, for maps `g` that invert
and localise at elements outside every prime of `H₀(B)`, are related. -/
theorem isRelatedClass_of_local [Fact (IsSemifree A)] [IsNoetherianRing A.zeroHomology]
    (hx : Function.Surjective (Presentation.classMap x)) (hexact : IsExactAfterTensor GA)
    (hfin : IsFiniteDegreeOne GA) {B : CommDGAlgCat.{u} k} [Fact (IsSemifree B)]
    (GB : FreeGenerators B) (hexactB : IsExactAfterTensor GB)
    (hcontractB : ∀ d, ∃ h : GB.linearPiece (d + 1) →ₗ[B.zeroHomology] GB.linearPiece (d + 2),
      ∀ z, GB.linearDiff (d + 1) (h (GB.linearDiff (d + 1) z)) = GB.linearDiff (d + 1) z)
    (f : A ⟶ B) (c : DegreeTwoClass A) (c' : DegreeTwoClass B)
    (hloc : ∀ p : Ideal B.zeroHomology, p.IsPrime → ∃ (C : CommDGAlgCat.{u} k)
      (_ : Fact (IsSemifree C)) (_ : FreeGenerators C) (g : B ⟶ C) (d : DegreeTwoClass C),
      ∃ b ∉ p, (∀ w : C.zeroHomology, ∃ (N : ℕ) (u : B.zeroHomology),
          mapZeroHomology g b ^ N * w = mapZeroHomology g u) ∧
        (∀ u, mapZeroHomology g u = 0 → ∃ N : ℕ, b ^ N * u = 0) ∧
        IsRelatedClass g c' d ∧ IsRelatedClass (f ≫ g) c d) :
    IsRelatedClass f c c' := by
  classical
  have hcontract := exists_contraction GA x hx hexact hfin
  obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨g₁, rfl⟩ := QuotientAddGroup.mk_surjective c'
  refine (isRelatedClass_iff_values GA GB hexact hcontract f g₀ g₁).2 ?_
  let φ := classValue GA GA g₀.1
  let φ' := classValue GB GB g₁.1
  let τ : GA.Index → B.zeroHomology := fun i =>
    Finsupp.linearCombination B.zeroHomology φ' (GB.linearPart (f.hom.toAlgHom (GA.gen i)))
  let e : GA.Index → B.zeroHomology := fun i => mapZeroHomology f (φ i) - τ i
  have hτ : ∀ z, evalValues GA f τ z =
      Finsupp.linearCombination B.zeroHomology φ' (linearComplexMap GB GA f z) := fun z => by
    have h := evalValues_linearComplexMap GA GB f (𝟙 B) φ' z
    rw [Category.comp_id f] at h
    simp only [evalValues_id] at h
    exact h.symm
  have hφ : ∀ z, evalValues GA f (fun i => mapZeroHomology f (φ i)) z =
      mapZeroHomology f (Finsupp.linearCombination A.zeroHomology φ z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => rw [LinearMap.map_zero, map_zero, map_zero]
    | add p q hp hq => rw [LinearMap.map_add, map_add, map_add, hp, hq]
    | single i a =>
      rw [evalValues_single, Finsupp.linearCombination_single, smul_eq_mul, map_mul]
  refine exists_evalValues_eq_of_local GA hx hfin f e (fun i _ => ?_) fun p hp => ?_
  · have he : e = (fun i => mapZeroHomology f (φ i)) + -τ := funext fun i => sub_eq_add_neg _ _
    rw [he, evalValues_add, evalValues_neg, hτ, hφ, show GA.linearPart (A.obj.d (GA.gen i)) =
      GA.linearD (Finsupp.single i 1) by rw [GA.linearD_single, one_smul],
      linearCombination_classValue_linearD, map_zero, linearComplexMap_linearD,
      linearCombination_classValue_linearD, neg_zero, add_zero]
  · obtain ⟨C, _, GC, g, d, b, hb, hsurj, htor, h₁, h₂⟩ := hloc p hp
    obtain ⟨g₂, rfl⟩ := QuotientAddGroup.mk_surjective d
    obtain ⟨ψ₁, hψ₁⟩ := (isRelatedClass_iff_values GB GC hexactB hcontractB g g₁ g₂).1 h₁
    obtain ⟨ψ₂, hψ₂⟩ := (isRelatedClass_iff_values GA GC hexact hcontract (f ≫ g) g₀ g₂).1 h₂
    let χ : GA.Index → C.zeroHomology := fun i =>
      evalValues GB g ψ₁ (GB.linearPart (f.hom.toAlgHom (GA.gen i)))
    refine ⟨C, g, b, hb, hsurj, htor, ψ₂ + -χ, fun i hi => ?_⟩
    -- the values along `g` on the image of the generator
    have key : ∀ z ∈ GB.linearPiece 1,
        mapZeroHomology g (Finsupp.linearCombination B.zeroHomology φ' z) -
          Finsupp.linearCombination C.zeroHomology (classValue GC GC g₂.1)
            (linearComplexMap GC GB g z) = evalValues GB g ψ₁ (GB.linearD z) := by
      intro z hz
      rw [← z.sum_single]
      simp only [Finsupp.sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : GB.degree j = 1 := by_contra fun hne =>
        Finsupp.mem_support_iff.1 hj ((GB.mem_linearPiece).1 hz j hne)
      rw [Finsupp.linearCombination_single, smul_eq_mul, linearComplexMap_single, map_smul,
        map_mul, smul_eq_mul, ← mul_sub, hψ₁ j hj, GB.linearD_single, LinearMap.map_smulₛₗ]
      rfl
    have hk := key (GB.linearPart (f.hom.toAlgHom (GA.gen i)))
      ((GB.mem_linearPiece).2 fun j hj => by_contra fun hne =>
      hj ((degree_eq_of_linearPart_map_ne_zero GA GB hne).trans hi))
    rw [linearD_linearPart_map GA GB f, evalValues_linearComplexMap] at hk
    have h2 := hψ₂ i hi
    rw [mapZeroHomology_comp_apply, show GC.linearPart ((f ≫ g).hom.toAlgHom (GA.gen i)) =
      linearComplexMap GC GB g (GB.linearPart (f.hom.toAlgHom (GA.gen i))) from
        linearPart_map GC GB g _] at h2
    rw [evalValues_add, evalValues_neg, ← h2, ← hk, map_sub]
    abel

end DerivedGeometry
