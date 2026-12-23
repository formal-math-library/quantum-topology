import Canon.Lemmas.ComplementaryLemmas.Toric.Cover
import Canon.Lemmas.ComplementaryLemmas.Toric.Glue
import Canon.Lemmas.ComplementaryLemmas.Toric.ProjectiveLine
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The toric variety of the cross-polytope is a product of projective lines

## Main results

* `nonempty_isLimit_affineSpace`: affine space is a product of affine lines.
* `exists_isLimit_projectiveLines`: the projective spectrum of the cone over the cube of dimension
  `d`, that is the toric variety of the cross-polytope, is a product of `d` projective lines.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite AddMonoidAlgebra HomogeneousLocalization

namespace ComplementaryLemmas.Toric

/-- Two homomorphisms of semigroups that differ by multiples of the degree. -/
theorem mapDomain_mul_single_pow {k S M : Type*} [CommRing k] [AddCommMonoid S] [AddCommMonoid M]
    (deg : S →+ ℕ) {α β : S →+ M} {e : M} (h : ∀ s, α s + deg s • e = β s) {n : ℕ}
    {a : AddMonoidAlgebra k S} (ha : a ∈ gradeBy k deg n) :
    mapDomainRingHom k α a * single e 1 ^ n = mapDomainRingHom k β a := by
  conv_lhs => rw [← a.sum_coeff_single]
  conv_rhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [single_pow, one_pow]
  refine (congrArg (· * _) mapDomain_single).trans (Eq.trans ?_ mapDomain_single.symm)
  rw [single_mul_single, mul_one, ← ha s hs, h]

/-- **Affine space is a product of affine lines.** -/
theorem nonempty_isLimit_affineSpace (k : CommRingCat.{u}) (ι : Type) :
    Nonempty (IsLimit (Fan.mk ((algSpec k).obj (op (.of k (MvPolynomial ι k))))
      fun i : ι => (algSpec k).map (Quiver.Hom.op (CommAlgCat.ofHom
        (Polynomial.aeval (R := k) (MvPolynomial.X i : MvPolynomial ι k)))))) := by
  refine ⟨isLimitFanMkObjOfIsLimit (algSpec k) _ _ (Fan.IsLimit.mk _ (fun s =>
    (CommAlgCat.ofHom (MvPolynomial.aeval fun i => (s.proj i).unop.hom Polynomial.X)).op)
    (fun s i => ?_) fun s m hm => ?_)⟩
  · refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Polynomial.algHom_ext ?_))
    simp
  · refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_))
    simp [← hm]

section Vertices

variable {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}

/-- A monomial on the chart of a vertex of the cube, as a character of the torus. -/
def character (v : Fin d → Fin 2) : (Fin d →₀ ℕ) →+ (Fin d → ℤ) where
  toFun m i := if v i = 0 then -(m i : ℤ) else m i
  map_zero' := by ext; simp
  map_add' m m' := by
    ext
    simp only [Finsupp.add_apply, Pi.add_apply]
    split_ifs <;> push_cast <;> ring

theorem injective_character (v : Fin d → Fin 2) : Function.Injective (character v) := fun m m' h =>
  Finsupp.ext fun i => by
    have h1 : (if v i = 0 then -(m i : ℤ) else m i) = if v i = 0 then -(m' i : ℤ) else m' i :=
      congrFun h i
    split_ifs at h1 <;> omega

/-- The charts of the vertices of the cube, and the open torus in them. -/
theorem exists_charts_cube (k : Type u) [CommRing k] (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) :
    ∃ a : (Fin d → Fin 2) → ((algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin d) k))) ⟶
        projOver (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype))),
      (∀ v, IsOpenImmersion (a v).left) ∧ (∀ x, ∃ v y, (a v).left y = x) ∧
      ∀ v v', Spec.map (CommRingCat.ofHom (mapDomainRingHom k (character v))) ≫ (a v).left =
        Spec.map (CommRingCat.ofHom (mapDomainRingHom k (character v'))) ≫ (a v').left := by
  set deg := (AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype
  let ε (v : Fin d → Fin 2) (i : Fin d) : ℤ := if v i = 0 then 1 else -1
  have hε (v i) : ε v i * ε v i = 1 := by dsimp only [ε]; split_ifs <;> rfl
  have he (v) : (ε v, 1) ∈ S := (hS _).2 fun i => by dsimp only [ε]; split_ifs <;> simp
  let e (v) : S := ⟨(ε v, 1), he v⟩
  have hmem (v) : single (e v) (1 : k) ∈ gradeBy k deg 1 := single_mem_gradeBy deg (e v) 1
  choose σ hσ using fun v => exists_exponent hS (hε v)
  choose φ hφ using fun v => exists_away_ringEquiv_cube (k := k) hS (hε v) (hσ v) (e := e v) rfl
    (hmem v)
  choose a ha ho hcov using fun v => exists_chart (k := k) (gradeBy k deg) (hmem v) one_pos (φ v)
    fun r hr => (hφ v 0 _ hr).trans (mapDomain_single.trans (by rw [map_zero]; rfl))
  refine ⟨a, ho, fun x => ?_, fun v v' => ?_⟩
  · obtain ⟨ε', he', hε', hx⟩ := exists_mem_basicOpen S hS x
    obtain ⟨v, rfl⟩ : ∃ v, ε v = ε' := ⟨fun i => if ε' i = 1 then 0 else 1, funext fun i => by
      rcases mul_self_eq_one_iff.1 (hε' i) with h | h <;> simp [ε, h]⟩
    exact ⟨v, hcov v x hx⟩
  · let β : S →+ (Fin d → ℤ) := (AddMonoidHom.fst _ _).comp S.subtype
    have hu (v) : IsUnit (mapDomainRingHom k β (single (e v) 1)) := by
      refine .of_mul_eq_one (single (-ε v) 1) ((congrArg (· * _) mapDomain_single).trans ?_)
      rw [single_mul_single, mul_one, AddMonoidAlgebra.one_def]
      exact congrArg (single · 1) (add_neg_cancel (ε v))
    have hν (v s) : character v (σ v s) + deg s • ε v = β s := funext fun i => by
      change (if v i = 0 then -(σ v s i : ℤ) else σ v s i) + s.1.2 • ε v i = s.1.1 i
      rw [hσ, nsmul_eq_mul]
      dsimp only [ε]
      split_ifs <;> ring
    have key (v) (n) (x) (hx : x ∈ gradeBy k deg (n • 1)) :
        ((mapDomainRingHom k (character v)).comp (φ v).toRingHom) (Away.mk _ (hmem v) n x hx) *
          mapDomainRingHom k β (single (e v) 1) ^ n = mapDomainRingHom k β x := by
      have h1 : mapDomainRingHom k (character v) (mapDomainRingHom k (σ v) x) =
          mapDomainRingHom k ((character v).comp (σ v)) x :=
        (DFunLike.congr_fun (mapDomainRingHom_comp (character v) (σ v)) x).symm
      have h2 : mapDomainRingHom k β (single (e v) 1) = single (ε v) 1 := mapDomain_single
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hφ, h1, h2]
      exact mapDomain_mul_single_pow deg (hν v) (by rwa [smul_eq_mul, mul_one] at hx)
    exact (ha v _).trans ((specMap_awayι_eq _ (hmem v) one_pos (hmem v') one_pos (hu v) (hu v')
      (key v) (key v')).trans (ha v' _).symm)

/-- **The toric variety of the cross-polytope is a product of projective lines**: the projective
spectrum of the cone over the cube of dimension `d` is a product of `d` projective lines. -/
theorem exists_isLimit_projectiveLines (k : Type u) [Field k]
    (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) :
    ∃ π : Fin d → (projOver (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype)) ⟶
      projectiveLine k), Nonempty (IsLimit (Fan.mk _ π)) := by
  obtain ⟨a, hao, hac, hat⟩ := exists_charts_cube k hS
  obtain ⟨c, hco, hcc, hct⟩ := exists_charts_projectiveLine k
  let W := (algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin d) k)))
  let x (i : Fin d) : W ⟶ (algSpec (.of k)).obj (op (.of k (Polynomial k))) :=
    (algSpec (.of k)).map (Quiver.Hom.op (CommAlgCat.ofHom
      (Polynomial.aeval (R := k) (MvPolynomial.X i : MvPolynomial (Fin d) k))))
  let t (v) : Spec (.of (AddMonoidAlgebra k (Fin d → ℤ))) ⟶ W.left :=
    Spec.map (CommRingCat.ofHom (mapDomainRingHom k (character v)))
  have hW : IsReduced W.left :=
    inferInstanceAs (IsReduced (Spec (.of (MvPolynomial (Fin d) k))))
  have ht (v) : IsDominant (t v) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 ?_⟩
    exact ((RingHom.injective_iff_ker_eq_bot _).1
      (mapDomain_injective (injective_character v))).trans_le bot_le
  let w (i : Fin d) (j : Fin 2) : AddMonoidAlgebra k (Fin d → ℤ) :=
    single (Pi.single i (if j = 0 then -1 else 1)) 1
  have hw (i v) : t v ≫ (x i ≫ c (v i)).left =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (w i (v i))).toRingHom) ≫
        (c (v i)).left := by
    have h : (mapDomainRingHom k (character v)).comp (Polynomial.aeval (R := k)
        (MvPolynomial.X i : MvPolynomial (Fin d) k)).toRingHom =
          (Polynomial.aeval (R := k) (w i (v i))).toRingHom := by
      refine Polynomial.ringHom_ext (fun r => ?_) ?_
      · refine (congrArg (mapDomainRingHom k (character v)) (Polynomial.aeval_C _ r)).trans
          (Eq.trans ?_ (Polynomial.aeval_C _ r).symm)
        exact mapDomain_single.trans (by rw [map_zero]; rfl)
      · refine (congrArg (mapDomainRingHom k (character v)) (Polynomial.aeval_X _)).trans
          (Eq.trans ?_ (Polynomial.aeval_X _).symm)
        refine mapDomain_single.trans (congrArg (single · 1) (funext fun j => ?_))
        change (if v j = 0 then -((Finsupp.single i 1 j : ℕ) : ℤ) else
          (Finsupp.single i 1 j : ℕ)) = _
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same, Finsupp.single_eq_same, Nat.cast_one]
        · rw [Pi.single_eq_of_ne hj, Finsupp.single_eq_of_ne hj, Nat.cast_zero, neg_zero, ite_self]
    have h' : t v ≫ (x i).left =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (w i (v i))).toRingHom) := by
      rw [← h, CommRingCat.ofHom_comp, Spec.map_comp]
      rfl
    rw [Over.comp_left, ← Category.assoc, h']
    rfl
  have htx (i v v') : t v ≫ (x i ≫ c (v i)).left = t v' ≫ (x i ≫ c (v' i)).left := by
    have h := hct _ (w i 0) (w i 1) (by
      rw [single_mul_single, mul_one, ← Pi.single_add, AddMonoidAlgebra.one_def]
      exact congrArg (single · 1) (Pi.single_zero i))
    rw [hw, hw]
    generalize v i = j, v' i = j'
    fin_cases j <;> fin_cases j'
    exacts [rfl, h, h.symm, rfl]
  choose f hf using fun i => exists_glue a hac (fun v => x i ≫ c (v i)) t hat (htx i)
  have := Over.ConstructProducts.over_finiteProducts_of_finiteWidePullbacks
    (B := Spec (CommRingCat.of k))
  let P : Fan fun _ : Fin d => projectiveLine k := limit.cone _
  have hP : IsLimit P := limit.isLimit _
  obtain ⟨hx⟩ := nonempty_isLimit_affineSpace (.of k) (Fin d)
  let b (v : Fin d → Fin 2) : W ⟶ P.pt := Fan.IsLimit.lift hP fun i => x i ≫ c (v i)
  have hb (v) := isOpenImmersion_of_isLimit hP hx (fun i => c (v i)) (b v)
    fun i => Fan.IsLimit.fac hP _ i
  have := fun v => (hb v).1
  have hbc (y : P.pt.left) : ∃ v z, (b v).left z = y := by
    choose v hv using fun i => hcc ((P.proj i).left y)
    exact ⟨v, (hb v).2 y hv⟩
  let F : projOver (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype)) ⟶ P.pt :=
    Fan.IsLimit.lift hP f
  have hF (v) : a v ≫ F = b v := Fan.IsLimit.hom_ext hP _ _ fun i => by
    rw [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac, hf]
  obtain ⟨G, hG⟩ := exists_glue b hbc a t (fun v v' => by
    rw [← hF, ← hF, Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ F.left) (hat v v')) hat
  have h1 : F ≫ G = 𝟙 _ := hom_ext_of_charts a hac fun v => by
    rw [← Category.assoc, hF, hG, Category.comp_id]
  have h2 : G ≫ F = 𝟙 _ := hom_ext_of_charts b hbc fun v => by
    rw [← Category.assoc, hG, hF, Category.comp_id]
  exact ⟨f, ⟨hP.ofIsoLimit (Fan.ext ⟨G, F, h2, h1⟩ fun i => by
    have h3 : F ≫ P.proj i = f i := Fan.IsLimit.fac hP f i
    change _ = G ≫ f i
    rw [← h3, ← Category.assoc, h2, Category.id_comp])⟩⟩

end Vertices

end ComplementaryLemmas.Toric
