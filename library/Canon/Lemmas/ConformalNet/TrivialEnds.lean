/-
Defects between trivial nets are constant.
-/
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.ExchangeNet
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.ConformalNet.OrientedTensor
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Defects between trivial nets

The algebras of white and of black intervals add nothing when both nets are trivial, so by strong
additivity the algebra of a bicoloured interval is that of each smaller one.

## Main results

* `ConformalNet.IsOrientedHom.surjective_of_isGeneratedBy`: a homomorphism whose image generates is
  onto.
* `ConformalNet.BicolouredNet.isDefect_iff_surjective`: a functor between trivial nets is a defect
  exactly when it is constant.
-/

open VonNeumannAlgebra Set

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The image of an oriented homomorphism is a von Neumann algebra. -/
theorem IsOrientedHom.exists_eq_range {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) :
    ∃ R : VonNeumannAlgebra N.space,
      (R : Set (N.space →L[ℂ] N.space)) = range fun x => (φ x).1 := by
  by_cases hp : p
  · let ψ := hφ.toNormalStarAlgHom hp
    exact ⟨IsNormalMap.range ψ.rep ψ.isNormalMap_rep, rfl⟩
  obtain ⟨j, hj⟩ := exists_conjugation M.space
  obtain ⟨ψ, hψ⟩ := exists_normalStarAlgHom_of_antihom hj φ hφ.map_one hφ.map_star
    (hφ.map_mul_rev hp) hφ.normal
  refine ⟨IsNormalMap.range ψ.rep ψ.isNormalMap_rep, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, congrArg Subtype.val (hψ x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨transpose j x.1, subset_generated _ ⟨x.1, x.2, rfl⟩⟩, ?_⟩
    refine (congrArg Subtype.val (hψ _)).trans (congrArg (fun w : M.Elements => (φ w).1) ?_)
    exact Subtype.ext (transpose_transpose hj x.1)

/-- An oriented homomorphism is onto when its image generates. -/
theorem IsOrientedHom.surjective_of_isGeneratedBy {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) {S : Set (N.space →L[ℂ] N.space)}
    (hS : N.alg.IsGeneratedBy S) (h : S ⊆ range fun x => (φ x).1) : Function.Surjective φ := by
  intro y
  obtain ⟨R, hR⟩ := hφ.exists_eq_range
  obtain ⟨x, hx⟩ : (y : N.space →L[ℂ] N.space) ∈ range fun x => (φ x).1 :=
    hR ▸ hS.2 (show S ⊆ R from hR ▸ h) y.2
  exact ⟨x, Subtype.ext hx⟩

/-- A homomorphism from the scalars gives the multiples of the unit. -/
theorem IsOrientedHom.eq_smul_one {N : VonNeumannAlgCat.{0}} {q : Prop}
    {w : scalarAlgebra.Elements →ₗ[ℂ] N.Elements} (hw : IsOrientedHom q w)
    (x : scalarAlgebra.Elements) : w x = Exchange.value x • 1 := by
  have hx : x = Exchange.value x • (1 : scalarAlgebra.Elements) :=
    Subtype.ext (ContinuousLinearMap.ext_ring (mul_one (Exchange.value x)).symm)
  exact (congrArg w hx).trans ((map_smul w _ _).trans (congrArg _ hw.map_one))

/-- The vacuum sector axiom holds for the trivial net and an algebra with a standard form. -/
theorem IsOrientedHom.extendsToDouble {M : VonNeumannAlgCat.{0}} {q : Prop}
    {w : scalarAlgebra.Elements →ₗ[ℂ] M.Elements} (hw : IsOrientedHom q w) (S : StandardForm M.alg)
    {I J : Interval} (σ τ : Interval.Emb I J) : Net.trivial.ExtendsToDouble M w σ τ := by
  refine ⟨S, ScalarBimodule.act S.space, ScalarBimodule.isNormalMap_act _, fun x => ?_, fun x => ?_⟩
  · refine Eq.trans ?_ (congrArg S.rep (hw.eq_smul_one x)).symm
    rw [map_smul, _root_.map_one]
    rfl
  · refine Eq.trans ?_ (congrArg (fun y => (S.right y).unop) (hw.eq_smul_one x)).symm
    show _ = (S.right _).unop
    rw [map_smul, _root_.map_one]
    rfl

/-- The vacuum sector axiom holds for the trivial net. -/
theorem extendsToDouble_trivial {M : VonNeumannAlgCat.{0}} [TopologicalSpace.SeparableSpace M.space]
    {q : Prop} {w : scalarAlgebra.Elements →ₗ[ℂ] M.Elements} (hw : IsOrientedHom q w)
    {I J : Interval} (σ τ : Interval.Emb I J) : Net.trivial.ExtendsToDouble M w σ τ :=
  hw.extendsToDouble (nonempty_standardForm M.alg).some σ τ

/-- The image of an oriented homomorphism has that of every map from the scalars. -/
theorem IsOrientedHom.range_subset_range {M N : VonNeumannAlgCat.{0}} {p q : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ)
    {w : scalarAlgebra.Elements →ₗ[ℂ] N.Elements} (hw : IsOrientedHom q w) :
    (range fun x => (w x).1) ⊆ range fun y => (φ y).1 := by
  rintro _ ⟨x, rfl⟩
  refine ⟨Exchange.value x • 1, congrArg Subtype.val ?_⟩
  rw [map_smul, hφ.map_one, hw.eq_smul_one]

namespace BicolouredNet.IsDefect

variable {D : BicolouredNet Net.trivial Net.trivial}

/-- An interval has the algebra of each smaller one with the same right end. -/
theorem surjective_map_incl_lo (hD : D.IsDefect) {I J : BiInterval} (h₁ : J.lo ≤ I.lo)
    (h₂ : I.hi = J.hi) : Function.Surjective (D.map (BiInterval.Emb.incl (I := I) h₁ h₂.le)) := by
  have hm : J.lo < I.lo / 2 := by linarith [I.lo_neg]
  have hm' : I.lo / 2 < 0 := by linarith [I.lo_neg]
  have hI : I.lo ≤ I.lo / 2 := by linarith [I.lo_neg]
  refine (D.map_oriented _).surjective_of_isGeneratedBy
    (hD.additivity_white (BiInterval.Emb.incl h₁ h₂.le) (J.initialWhite hm hm')
      (Subset.antisymm ?_ fun t ht => ?_))
    (union_subset subset_rfl ((D.map_oriented _).range_subset_range (D.white_oriented _)))
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact Subtype.prop _
  · rcases le_total I.lo t with h | h
    · exact Or.inl ⟨⟨t, h, h₂ ▸ ht.2⟩, rfl⟩
    · exact Or.inr ⟨⟨t, ht.1, h.trans hI⟩, rfl⟩

/-- An interval has the algebra of each smaller one with the same left end. -/
theorem surjective_map_incl_hi (hD : D.IsDefect) {I J : BiInterval} (h₁ : J.lo = I.lo)
    (h₂ : I.hi ≤ J.hi) : Function.Surjective (D.map (BiInterval.Emb.incl (I := I) h₁.le h₂)) := by
  have hm : I.hi / 2 < J.hi := by linarith [I.hi_pos]
  have hm' : 0 < I.hi / 2 := by linarith [I.hi_pos]
  have hI : I.hi / 2 ≤ I.hi := by linarith [I.hi_pos]
  refine (D.map_oriented _).surjective_of_isGeneratedBy
    (hD.additivity_black (BiInterval.Emb.incl h₁.le h₂) (J.finalBlack hm' hm)
      (Subset.antisymm ?_ fun t ht => ?_))
    (union_subset subset_rfl ((D.map_oriented _).range_subset_range (D.black_oriented _)))
  · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact Subtype.prop _
  · rcases le_total t I.hi with h | h
    · exact Or.inl ⟨⟨t, h₁ ▸ ht.1, h⟩, rfl⟩
    · exact Or.inr ⟨⟨t, hI.trans h, ht.2⟩, rfl⟩

/-- **A defect between trivial nets is constant**: by strong additivity an interval has the algebra
of each smaller one. -/
theorem surjective_map_of_trivial (hD : D.IsDefect) {I J : BiInterval} (f : BiInterval.Emb I J) :
    Function.Surjective (D.map f) := by
  obtain ⟨ε, hε, hf⟩ := f.eq_self_near
  obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hε (lt_min
    (lt_min (neg_pos.2 I.lo_neg) I.hi_pos) (lt_min (neg_pos.2 J.lo_neg) J.hi_pos)))
  simp only [lt_min_iff] at h
  obtain ⟨hδε, ⟨h₁, h₂⟩, h₃, h₄⟩ := h
  let K : BiInterval := ⟨⟨-δ, δ, by linarith⟩, neg_lt_zero.2 hδ, hδ, J.positive⟩
  let P : BiInterval := ⟨⟨-δ, J.hi, by linarith⟩, neg_lt_zero.2 hδ, J.hi_pos, J.positive⟩
  intro y
  obtain ⟨z, rfl⟩ := hD.surjective_map_incl_lo (I := P) (le_neg_of_le_neg h₃.le) rfl y
  obtain ⟨x, rfl⟩ := hD.surjective_map_incl_hi (I := K) (J := P) rfl h₄.le z
  refine ⟨D.map (BiInterval.Emb.incl (I := K) (le_neg_of_le_neg h₁.le) h₂.le) x, ?_⟩
  rw [← D.map_comp, ← D.map_comp]
  refine congrArg (fun g => D.map g x) (BiInterval.Emb.ext (funext fun t => Subtype.ext ?_))
  exact hf _ ((abs_le.2 t.2).trans_lt hδε)

end BicolouredNet.IsDefect

/-- A constant functor between trivial nets is a defect when its algebras have standard forms. -/
theorem BicolouredNet.isDefect_of_surjective {D : BicolouredNet Net.trivial Net.trivial}
    (S : ∀ I : BiInterval, I.positive → StandardForm (D.alg I).alg)
    (h : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Surjective (D.map f)) :
    D.IsDefect := by
  have hc : ∀ {I : BiInterval} {q : Prop} {w : scalarAlgebra.Elements →ₗ[ℂ] (D.alg I).Elements},
      IsOrientedHom q w → ∀ x (y : (D.alg I).Elements), y * w x = w x * y := fun hw x y => by
    rw [hw.eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hg : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) {N : VonNeumannAlgCat.{0}}
      (w : N.Elements → (D.alg J).Elements), (D.alg J).alg.IsGeneratedBy
        (range (fun x => (D.map f x).1) ∪ range fun y => (w y).1) := fun f N w =>
    ⟨union_subset (range_subset_iff.2 fun x => (D.map f x).2) (range_subset_iff.2 fun y => (w y).2),
      fun R hR z hz => hR (Or.inl ((h f ⟨z, hz⟩).imp fun x => congrArg Subtype.val))⟩
  exact ⟨fun _ g _ x y => hc (D.white_oriented g) y _, fun _ g _ x y => hc (D.black_oriented g) y _,
    fun _ g _ x y => hc (D.white_oriented g) y _, fun _ g _ x y => hc (D.black_oriented g) y _,
    fun _ g x y => hc (D.black_oriented g) y _, fun f g _ => hg f _, fun f g _ => hg f _,
    fun f g _ => hg f _,
    fun I _ _ _ hI => (D.white_oriented _).extendsToDouble (S I hI) _ _,
    fun I _ _ _ hI => (D.black_oriented _).extendsToDouble (S I hI) _ _⟩

/-- **A functor between trivial nets is a defect exactly when it is constant.** -/
theorem BicolouredNet.isDefect_iff_surjective {D : BicolouredNet Net.trivial Net.trivial}
    (hs : ∀ I, TopologicalSpace.SeparableSpace (D.alg I).space) :
    D.IsDefect ↔ ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Surjective (D.map f) :=
  ⟨fun hD _ _ f => hD.surjective_map_of_trivial f,
    fun h => isDefect_of_surjective (fun _ _ => (nonempty_standardForm _).some) h⟩

end ConformalNet
