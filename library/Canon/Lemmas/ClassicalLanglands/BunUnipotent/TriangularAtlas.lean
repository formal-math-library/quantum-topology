import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented

/-!
# Triangular maps to the unipotent radical are atlases

On two charts, a natural map from an affine space to the radical is an atlas of the double cosets,
if the coordinate of every generator is linear in its own parameters, up to those of smaller degree,
with coefficients that span the cokernel of its line: level by level, the new parameters are the
coefficients of vectors that span the cokernel of the layer.

## Main results

* `HopfAlgebra.BorelTorus.exists_isAtlas_of_triangular`
-/

noncomputable section

universe u v w

open CategoryTheory TensorProduct PositiveGradedBialgebra

namespace PositiveGradedBialgebra.Generators

open HopfAlgebra BunUnipotent BunUnipotent.Cospan

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]
  {I : Type v} [Finite I] (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)

/-- Points that differ on a layer only, in a truncation. -/
private theorem toTruncation_eq_mul_inclCoord (m : ℕ) {A : CommAlgCat.{u} k} {g g' : Points k H A}
    {y : Fin (layerCard deg G m) → A}
    (h : ∀ i, deg (G.degree i) ≤ m → G.coord g i = G.coord g' i)
    (h' : ∀ i (hi : deg (G.degree i) = (m : ℤ) + 1),
      G.coord g i = G.coord g' i + y (layerIndex deg G m ⟨i, hi⟩)) :
    G.toTruncation hA (m + 1) A g =
      G.toTruncation hA (m + 1) A g' * (G.truncationExtension hA m).inclCoord y := by
  rw [G.inclCoord_truncationExtension, ← map_mul, G.toTruncation_eq_iff]
  intro i hi
  push_cast at hi
  rw [G.coord_mul_right hA _ (G.layerPoint_mem_level hA _) (by omega)]
  by_cases h₁ : deg (G.degree i) = (m : ℤ) + 1
  · rw [G.coord_layerPoint hA _ h₁, h' i h₁]
  · rw [G.coord_layerPoint_of_ne hA _ h₁, add_zero, h i (by omega)]

variable [Fintype I]

omit [CharZero k] [DecidableEq X] [GradedAlgebra 𝒜] in
/-- Sums over the generators of a truncation, by the last layer. -/
private theorem sum_layer (f : I → ℕ) (m : ℕ) : ∑ i with deg (G.degree i) ≤ (m + 1 : ℕ), f i =
    ∑ i with deg (G.degree i) ≤ m, f i + ∑ j, f ((layerIndex deg G m).symm j).1 := by
  classical
  rw [(layerIndex deg G m).symm.sum_comp fun x ↦ f x.1,
    ← Finset.sum_subtype {i | deg (G.degree i) = (m : ℤ) + 1} (by simp) f,
    ← Finset.sum_union (Finset.disjoint_filter.2 fun i _ h h' ↦ by omega), ← Finset.filter_or]
  exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ by push_cast; omega) fun _ _ ↦ rfl

variable [DecidableEq I] {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R)
  (t : Multiplicative X →* R)
  [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁
    (t (Multiplicative.ofAdd (G.degree i)))))]
  {r : ℕ} (g : Fin r → I) (e : Fin r → R)
  (hspan : ∀ i, Submodule.span k (Set.range fun j : {j // g j = i} ↦
    (LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) = ⊤)
  {s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → Points k H ((chartFunctor R).obj A)}
  (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
    pointsMap k H ((chartFunctor R).map f).hom (s A v) = s B fun t ↦ f (v t))
  (htri : ∀ (A : CommAlgCat.{u} k) (v v' : Fin r → A) (i : I),
    (∀ j, deg (G.degree (g j)) < deg (G.degree i) → v j = v' j) →
      G.coord (R := R ⊗[k] A) (s A v) i - G.coord (R := R ⊗[k] A) (s A v') i =
        ∑ j with g j = i, e j ⊗ₜ (v j - v' j))

include hspan hs htri in
/-- Triangular maps are atlases of the truncations. -/
private theorem exists_isAtlas (m : ℕ) : ∃ N,
    N + ∑ i with deg (G.degree i) ≤ m, Module.finrank k (R ⧸ LinearMap.range
      (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))) =
        Nat.card {j // deg (G.degree (g j)) ≤ m} + ∑ i with deg (G.degree i) ≤ m, Module.finrank k
          (LinearMap.ker (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))) ∧
    (chartCospan (G.truncation hA m) a₀ a₁ (G.twist hA t m)).IsAtlas
      (fun A (v : {j // deg (G.degree (g j)) ≤ m} → A) ↦ G.toTruncation hA m _
        (s A fun j ↦ if h : deg (G.degree (g j)) ≤ m then v ⟨j, h⟩ else 0)) N := by
  induction m with
  | zero =>
    have h (R) (A) : Subsingleton ((G.truncation hA 0).obj ((chartFunctor R).obj A)) :=
      G.subsingleton_truncation_zero hA _
    have : IsEmpty {j // deg (G.degree (g j)) ≤ (0 : ℕ)} :=
      ⟨fun ⟨j, hj⟩ ↦ absurd hj (by simpa using G.deg_degree_pos hA (g j))⟩
    refine ⟨0, ?_, fun _ _ ↦ (h R _).elim _ _, fun A g' ↦ ⟨A, 𝟙 A, Fin.elim0, 0, (1, 1),
      isFreeExtension_id A, (h R A).elim _ _, fun C i w q _ ↦ ⟨i, ⟨Category.id_comp i,
        isEmptyElim, Prod.ext ((h R₀ C).elim _ _) ((h R₁ C).elim _ _)⟩,
        fun h hh ↦ by simpa using hh.1⟩⟩⟩
    rw [Finset.filter_false_of_mem fun i _ ↦ by simpa using G.deg_degree_pos hA i,
      Finset.sum_empty, Finset.sum_empty, Nat.card_of_isEmpty]
  | succ m ih =>
    obtain ⟨N, hNr, hN⟩ := ih
    let τ (i : Fin (layerCard deg G m)) :=
      t (Multiplicative.ofAdd (G.degree ((layerIndex deg G m).symm i).1))
    let E := chartExtension (G.truncationExtension hA m) a₀ a₁ (G.twist hA t (m + 1))
      (G.twist hA t m) (G.proj_twist hA t m) τ (G.twist_inclCoord hA t m)
    have hcoker (i : I) : FiniteDimensional k (R ⧸ LinearMap.range (lineDifference a₀ a₁
        (t (Multiplicative.ofAdd (G.degree i))))) :=
      ⟨(hspan i).symm ▸ Submodule.fg_span (Set.finite_range _)⟩
    obtain ⟨_, -, hk, hq⟩ : ∃ (_ : FiniteDimensional k (LinearMap.ker E.difference))
      (_ : FiniteDimensional k (_ ⧸ LinearMap.range E.difference)),
        Module.finrank k (LinearMap.ker E.difference) = _ ∧
          Module.finrank k (_ ⧸ LinearMap.range E.difference) = _ := finrank_layer a₀ a₁ τ
    have hE (x : (Fin _ → R₀) × (Fin _ → R₁)) (i) :
        E.difference x i = lineDifference a₀ a₁ (τ i) (x.1 i, x.2 i) := by
      simp [E, chartExtension, Extension.difference, lineDifference]
    let φ := (Finite.equivFin {j // deg (G.degree (g j)) = (m : ℤ) + 1}).symm
    let idx a := layerIndex deg G m ⟨g (φ a).1, (φ a).2⟩
    have hidx {a i} : idx a = i ↔ g (φ a).1 = ((layerIndex deg G m).symm i).1 := by
      rw [← Subtype.val_inj.trans (layerIndex deg G m).eq_symm_apply]
    let w a : Fin (layerCard deg G m) → R := Pi.single (idx a) (e (φ a).1)
    have hw : LinearMap.range E.difference ⊔ Submodule.span k (Set.range w) = ⊤ := by
      have h (i) : (LinearMap.range E.difference ⊔ Submodule.span k (Set.range w)).comap
          (LinearMap.single k _ i) = ⊤ := by
        have h1 := congrArg (Submodule.comap (Submodule.mkQ _))
          (hspan ((layerIndex deg G m).symm i).1)
        rw [Set.range_comp' (Submodule.mkQ _), ← Submodule.map_span, Submodule.comap_map_mkQ,
          Submodule.comap_top] at h1
        rw [eq_top_iff, ← h1]
        refine sup_le ?_ (Submodule.span_le.2 ?_)
        · rintro _ ⟨x, rfl⟩
          refine Submodule.mem_sup_left ⟨(Pi.single i x.1, Pi.single i x.2), funext fun j ↦ ?_⟩
          rw [hE, LinearMap.single_apply]
          obtain rfl | hj := eq_or_ne j i
          · simp only [Pi.single_eq_same]
            rfl
          · simp only [Pi.single_eq_of_ne hj]
            exact map_zero _
        · rintro _ ⟨⟨j, hj⟩, rfl⟩
          obtain ⟨a, ha⟩ := φ.surjective ⟨j, by rw [hj]; exact ((layerIndex deg G m).symm i).2⟩
          refine Submodule.mem_sup_right (Submodule.subset_span ⟨a, ?_⟩)
          simp only [w, hidx.mpr (show g (φ a).1 = ((layerIndex deg G m).symm i).1 by rw [ha, hj]),
            ha, LinearMap.single_apply]
      refine eq_top_iff.2 fun v _ ↦ ?_
      rw [← Finset.univ_sum_single v]
      exact sum_mem fun i _ ↦ (h i).ge trivial
    obtain ⟨_, hn, ⟨S⟩⟩ := exists_linearSolver_coprod w hw
    let ε : {j // deg (G.degree (g j)) ≤ m} ⊕ Fin _ ≃ {j // deg (G.degree (g j)) ≤ (m + 1 : ℕ)} :=
      ((Equiv.refl _).sumCongr φ).trans ((subtypeOrEquiv _ _ (Pi.disjoint_iff.mpr fun j ↦
        Prop.disjoint_iff.mpr (by omega))).symm.trans (Equiv.subtypeEquivRight fun j ↦ by
          push_cast; omega))
    refine ⟨_, ?_, (E.isAtlas S ε (σ := fun A v ↦ G.toTruncation hA (m + 1) _
      (s A fun j ↦ if h : deg (G.degree (g j)) ≤ m then v ⟨j, h⟩ else 0)) (fun f v ↦ ?_) hN).congr
        fun A v ↦ ?_⟩
    · have hε := Nat.card_congr ε
      rw [Nat.card_sum, Nat.card_fin] at hε
      rw [hk, hq] at hn
      rw [G.sum_layer, G.sum_layer]
      simp only [τ] at hn
      omega
    · refine (G.map_toTruncation hA (m + 1) _ _).trans (congrArg _ ((hs f _).trans
        (congrArg _ (funext fun j ↦ ?_))))
      split_ifs
      exacts [rfl, map_zero _]
    · have h₀ (j) (hj : deg (G.degree (g j)) ≤ m) :
          (if h : deg (G.degree (g j)) ≤ (m + 1 : ℕ) then v ⟨j, h⟩ else 0) =
            if h : deg (G.degree (g j)) ≤ m then v (ε (.inl ⟨j, h⟩)) else 0 := by
        rw [dif_pos hj, dif_pos (hj.trans (by simp))]
        rfl
      have h (i : I) (hi : deg (G.degree i) ≤ (m : ℤ) + 1) := htri A _ _ i fun j hj ↦
        h₀ j (Int.lt_add_one_iff.mp (hj.trans_le hi))
      refine (G.toTruncation_eq_mul_inclCoord hA m (fun i hi ↦ ?_) fun i hi ↦ ?_).symm
      · rw [← sub_eq_zero, h i (hi.trans (by omega))]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [h₀ j (by rwa [(Finset.mem_filter.mp hj).2]), sub_self, tmul_zero]
      · rw [← sub_eq_iff_eq_add', h i hi.le, Finset.sum_filter, combine, map_sum, Finset.sum_apply]
        refine (Fintype.sum_of_injective (fun a ↦ (φ a).1)
          (Subtype.val_injective.comp φ.injective) _ _ (fun j hj ↦ if_neg fun h ↦ hj
            ⟨φ.symm ⟨j, by rw [h, hi]⟩, by simp⟩) fun a ↦ ?_).symm
        rw [chartCoord_tmul]
        change (Pi.single (idx a) (e (φ a).1) : Fin (layerCard deg G m) → R) _ ⊗ₜ[k] _ = _
        have h' : layerIndex deg G m ⟨i, hi⟩ = idx a ↔ g (φ a).1 = i :=
          eq_comm.trans (hidx.trans (by rw [Equiv.symm_apply_apply]))
        rw [Pi.single_apply, dif_pos (by simp [(φ a).2]), dif_neg (by simp [(φ a).2]), sub_zero]
        simp only [h', ite_tmul]
        rfl

end PositiveGradedBialgebra.Generators

namespace HopfAlgebra.BorelTorus

open BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
  (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]

/-- **A triangular map to the unipotent radical is an atlas.** The coordinate of a generator is
linear in the parameters of this generator, with coefficients that span the cokernel of its line, up
to a function of the parameters of generators of smaller degree. The dimension of the fibres is the
number of parameters plus the sum of the `h⁰ - h¹` of the lines. -/
theorem exists_isAtlas_of_triangular {deg : X →+ ℤ} {I : Type u} [Fintype I] [DecidableEq I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {R₀ R₁ R : CommAlgCat.{u} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : Multiplicative X →* R)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference a₀ a₁
      (t (Multiplicative.ofAdd (G.degree i)))))]
    {r : ℕ} (g : Fin r → I) (e : Fin r → R)
    (hspan : ∀ i, Submodule.span k (Set.range fun j : {j // g j = i} ↦ (LinearMap.range
      (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) = ⊤)
    (s : ∀ A : CommAlgCat.{u} k, (Fin r → A) → (P.radicalCospan a₀ a₁ t).M.obj A)
    (hs : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (v : Fin r → A),
      (P.radicalCospan a₀ a₁ t).M.map f (s A v) = s B fun t ↦ f (v t))
    (htri : ∀ (A : CommAlgCat.{u} k) (v v' : Fin r → A) (i : I),
      (∀ j, deg (G.degree (g j)) < deg (G.degree i) → v j = v' j) →
        G.coord (R := R ⊗[k] A) (s A v) i - G.coord (R := R ⊗[k] A) (s A v') i =
          ∑ j with g j = i, e j ⊗ₜ (v j - v' j)) :
    ∃ N, N + ∑ i, Module.finrank k (R ⧸ LinearMap.range (lineDifference a₀ a₁
        (t (Multiplicative.ofAdd (G.degree i))))) = r + ∑ i, Module.finrank k (LinearMap.ker
          (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (G.degree i))))) ∧
      (P.radicalCospan a₀ a₁ t).IsAtlas s N := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i, deg (G.degree i) ≤ (m : ℤ) :=
    ⟨Finset.univ.sup fun i ↦ (deg (G.degree i)).toNat, fun i ↦
      (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
        (Finset.le_sup (f := fun i ↦ (deg (G.degree i)).toNat) (Finset.mem_univ i)))⟩
  let E := chartExtension (G.topExtension hA m hm) a₀ a₁ (P.radicalTwist t) (G.twist hA t m)
    (P.proj_radicalTwist G hA t m hm) 0 fun _ _ ↦ map_one _
  obtain ⟨N, hNr, hN⟩ := G.exists_isAtlas hA a₀ a₁ t g e hspan hs htri m
  obtain ⟨n, hn, ⟨S⟩⟩ := exists_linearSolver_coprod (D := E.difference) (h := 0) 0
    (Subsingleton.elim _ _)
  obtain rfl : n = 0 := by simpa [Module.finrank_zero_of_subsingleton] using hn
  let ε := Equiv.subtypeUnivEquiv fun j ↦ hm (g j)
  refine ⟨N, ?_, (E.isAtlas S ((Equiv.sumEmpty _ _).trans ε) (σ := fun A v ↦
      s A fun j ↦ v ⟨j, hm (g j)⟩) (fun f v ↦ hs f _) (hN.congr fun A v ↦ ?_)).congr
        fun A v ↦ mul_one _⟩
  · rwa [Finset.filter_true_of_mem fun i _ ↦ hm i, Nat.card_congr ε, Nat.card_fin] at hNr
  · simp only [hm, dite_true]
    rfl

end HopfAlgebra.BorelTorus
