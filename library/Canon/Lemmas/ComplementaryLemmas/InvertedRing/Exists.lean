import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Level
import Canon.Topology.Category.CompactlyGenerated.Diagonal

/-!
# A central map can be inverted

Every central map `x : Sᵈ → A_b` to a level of an orthogonal ring spectrum `A` with weak Hausdorff
levels can be inverted.

## Main results

* `ComplementaryLemmas.invertedRingSpectrum`: the ring spectrum `A[1/x]` exists.
-/

open Topology KTop Equiv.Perm OnePoint
open scoped unitInterval

namespace ComplementaryLemmas

namespace InvertedLevel

variable {A : OrthogonalRingSpectrum.{0}} {d b p q k : ℕ}

/-- The product of maps is continuous. -/
theorem continuous_mul (e : Fin p ⊕ Fin q ≃ Fin k) :
    Continuous fun z : InvertedLevel A d b p × InvertedLevel A d b q => mul e z.1 z.2 := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine (continuous_permute _).comp ((A.continuous_μ _ _ _ rfl).comp (Continuous.prodMk ?_ ?_))
  · exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_blocksComp d _).comp continuous_snd))
  · exact ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_blocksComp d _).comp continuous_snd))

/-- The action of a bijection of the blocks is continuous. -/
theorem continuous_act (e : Fin p ≃ Fin k) :
    Continuous (act e : InvertedLevel A d b p → InvertedLevel A d b k) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact (continuous_permute _).comp (ContinuousEval.continuous_eval.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_blocksComp d _).comp continuous_snd)))

/-- The map `x` on the single block of coordinates of level one. -/
theorem continuous_oneBlock (x : GenLoop (Fin d) (A.X b) (A.base b)) :
    Continuous fun s : Fin (d * 1) → I => x fun i => s (Fin.cast (Nat.mul_one d).symm i) :=
  x.1.continuous.comp (continuous_pi fun i => continuous_apply (Fin.cast (Nat.mul_one d).symm i))

/-- The product of `x` and the unit map of the circle, as a map of level one. -/
def unitOne (x : GenLoop (Fin d) (A.X b) (A.base b)) (t : OnePoint (Fin 1 → ℝ)) :
    InvertedLevel A d b 1 :=
  ⟨⟨fun s => A.μ b 1 (b * 1 + 1) (by ring) (x fun i => s (Fin.cast (Nat.mul_one d).symm i))
      (A.σ 0 1 1 rfl A.ι t), (A.continuous_μ b 1 (b * 1 + 1) (by ring)).comp
        ((continuous_oneBlock x).prodMk continuous_const)⟩, fun s ⟨i, hi⟩ => by
    have h : (x fun i => s (Fin.cast (Nat.mul_one d).symm i)) = A.base b :=
      x.2 _ ⟨Fin.cast (Nat.mul_one d) i, hi⟩
    exact (congrArg (fun z => A.μ b 1 (b * 1 + 1) _ z _) h).trans (A.μ_base _ _ _ _ (A.base b) _).1⟩

/-- The unit map of level one is continuous. -/
theorem continuous_unitOne (x : GenLoop (Fin d) (A.X b) (A.base b)) : Continuous (unitOne x) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine (A.continuous_μ _ _ _ _).comp (((continuous_oneBlock x).comp continuous_snd).prodMk ?_)
  exact (A.continuous_σ 0 1 1 rfl).comp (continuous_const.prodMk continuous_fst)

/-- The unit map of level one is based. -/
theorem unitOne_infty (x : GenLoop (Fin d) (A.X b) (A.base b)) : unitOne x ∞ = GenLoop.const := by
  refine GenLoop.ext _ _ fun s => ?_
  change A.μ b 1 (b * 1 + 1) _ _ (A.σ 0 1 1 rfl A.ι ∞) = _
  rw [A.σ_infty]
  exact (A.μ_base b 1 _ _ _ (A.base 1)).2

/-- The unit map of level one has central values. -/
theorem isCentralPoint_unitOne {x : GenLoop (Fin d) (A.X b) (A.base b)} (hx : IsCentralLoop A x)
    (t : OnePoint (Fin 1 → ℝ)) (s : Fin (d * 1) → I) : IsCentralPoint (unitOne x t s) := by
  refine Eq.subst (motive := IsCentralPoint) (μ_eq_permute _ _ _).symm ?_
  exact ((hx.isCentralPoint _).mulPoint (isCentralPoint_unit t)).permute _

/-- The constant map at the base point is fixed by the permutations. -/
theorem act_const (e : Fin p ≃ Fin k) :
    act e (GenLoop.const : InvertedLevel A d b p) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => permute_base _

/-- The product with the constant map at the base point, on the left. -/
theorem const_mul (e : Fin p ⊕ Fin q ≃ Fin k) (f : InvertedLevel A d b q) :
    mul e (GenLoop.const : InvertedLevel A d b p) f = GenLoop.const :=
  GenLoop.ext _ _ fun _ => (congrArg (permute A _) (mulPoint_base (A.base _) _).1).trans
    (permute_base _)

/-- The product with the constant map at the base point, on the right. -/
theorem mul_const (e : Fin p ⊕ Fin q ≃ Fin k) (f : InvertedLevel A d b p) :
    mul e f (GenLoop.const : InvertedLevel A d b q) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => (congrArg (permute A _) (mulPoint_base _ (A.base _)).2).trans
    (permute_base _)

/-- The maps of a level with the topology of compactly generated spaces. -/
abbrev Space (A : OrthogonalRingSpectrum.{0}) (d b p : ℕ) : Type :=
  WithGeneratedByTopology KTest.{0} (InvertedLevel A d b p)

/-- The map with the topology of compactly generated spaces. -/
abbrev toSpace (f : InvertedLevel A d b p) : Space A d b p := toK (T := InvertedLevel A d b p) f

/-- The map without its topology. -/
abbrev ofSpace (f : Space A d b p) : InvertedLevel A d b p := fromK (T := InvertedLevel A d b p) f

/-- The topology of compactly generated spaces is finer than the compact-open topology. -/
theorem continuous_ofSpace : Continuous (ofSpace : Space A d b p → InvertedLevel A d b p) :=
  WithGeneratedByTopology.continuous_equiv (Y := InvertedLevel A d b p)

/-- A continuous map is continuous for the topologies of compactly generated spaces. -/
theorem continuous_toK_comp_fromK {B C : Type} [TopologicalSpace B] [TopologicalSpace C] {f : B → C}
    (hf : Continuous f) : Continuous fun z : WithGeneratedByTopology KTest.{0} B =>
      toK (f (fromK z)) :=
  continuous_toK_comp (A := kify B) _ (hf.comp WithGeneratedByTopology.continuous_equiv)

/-- The levels are weak Hausdorff if those of `A` are. -/
theorem isClosed_range_space (hA : ∀ n, WeakHausdorffSpace.{0} (A.X n)) (K : CompHaus.{0})
    (f : C(K, Space A d b p)) : IsClosed (Set.range f) := by
  have := hA (b * p + p)
  have h : WeakHausdorffSpace.{0} (kify (InvertedLevel A d b p) : KTop.{0}) := by
    refine wh_of_isClosed_diag _ ((WithGeneratedByTopology.isClosed_iff (X := KTest.{0})
      (Y := Space A d b p × Space A d b p)).2 fun L g => ?_)
    have e : (⇑g ⁻¹' {z | z.1 = z.2}) = ⋂ s : Fin (d * p) → I,
        {l | ofSpace (g l).1 s = ofSpace (g l).2 s} := by
      ext l
      simp only [Set.mem_iInter]
      exact ⟨fun h s => congrArg (fun z => (fromK z : InvertedLevel A d b p) s) h,
        fun h => (WithGeneratedByTopology.equiv (X := KTest.{0})).injective (GenLoop.ext _ _ h)⟩
    change IsClosed (⇑g ⁻¹' {z | z.1 = z.2})
    rw [e]
    refine isClosed_iInter fun s => ?_
    have hs : Continuous fun z : Space A d b p => (fromK z : InvertedLevel A d b p) s :=
      ((continuous_eval_const s).comp (continuous_subtype_val (p := fun f =>
        f ∈ GenLoop (Fin (d * p)) (A.X (b * p + p)) (A.base (b * p + p))))).comp
        WithGeneratedByTopology.continuous_equiv
    exact isClosed_eq_of_wh L ⟨_, hs.comp (continuous_fst.comp g.continuous)⟩
      ⟨_, hs.comp (continuous_snd.comp g.continuous)⟩
  exact h.isClosed_range K f

/-- The action of a bijection of the blocks on the spaces of maps. -/
def actHomeomorph (e : Fin p ≃ Fin k) : Space A d b p ≃ₜ Space A d b k where
  toFun f := toSpace (act e (ofSpace f))
  invFun f := toSpace (act e.symm (ofSpace f))
  left_inv f := congrArg toSpace ((act_act e e.symm (ofSpace f)).trans
    ((congrArg (fun γ => act γ (ofSpace f)) e.self_trans_symm).trans (act_refl _)))
  right_inv f := congrArg toSpace ((act_act e.symm e (ofSpace f)).trans
    ((congrArg (fun γ => act γ (ofSpace f)) e.symm_trans_self).trans (act_refl _)))
  continuous_toFun := continuous_toK_comp_fromK (continuous_act e)
  continuous_invFun := continuous_toK_comp_fromK (continuous_act e.symm)

end InvertedLevel

open InvertedLevel

variable {A : OrthogonalRingSpectrum.{0}} {d b : ℕ} {x : GenLoop (Fin d) (A.X b) (A.base b)}

/-- A map from a compact Hausdorff space to the space of maps is continuous once it is continuous
for the compact-open topology. -/
theorem continuous_toSpace {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {p : ℕ}
    {f : K → InvertedLevel A d b p} (hf : Continuous f) : Continuous fun z => toSpace (f z) :=
  continuous_toK_comp (A := ⟨TopCat.of K,
    inferInstanceAs (IsGeneratedBy KTest.{0} (KTest (CompHaus.of K)))⟩) f hf

/-- The product of maps is continuous for the products of compactly generated spaces. -/
theorem kcont_mul {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    KContinuous.{0} fun z : Space A d b p × Space A d b q =>
      toSpace (mul e (ofSpace z.1) (ofSpace z.2)) := fun K g => by
  have h₁ : Continuous fun z => (g z).1 := continuous_fst.comp g.continuous
  have h₂ : Continuous fun z => (g z).2 := continuous_snd.comp g.continuous
  have h₃ : Continuous fun z => ofSpace (g z).1 :=
    (continuous_ofSpace (A := A) (d := d) (b := b) (p := p)).comp h₁
  have h₄ : Continuous fun z => ofSpace (g z).2 :=
    (continuous_ofSpace (A := A) (d := d) (b := b) (p := q)).comp h₂
  have h₅ := h₃.prodMk h₄
  have h₆ : Continuous fun z => mul e (ofSpace (g z).1) (ofSpace (g z).2) :=
    (continuous_mul (A := A) (d := d) (b := b) e).comp h₅
  exact continuous_toSpace h₆

/-- Adding no letters changes nothing. -/
theorem sumEmpty_trans_joinEquiv (p : ℕ) :
    (Equiv.sumEmpty (Fin p) (Fin 0)).symm.trans (joinEquiv (Nat.add_zero p)) = Equiv.refl _ := by
  ext i
  rfl

/-- The symmetric ring spectrum `A[1/x]`. -/
def invertedRing (hx : IsCentralLoop A x) (hA : ∀ n, WeakHausdorffSpace.{0} (A.X n)) :
    SymmetricRingSpectrum.{0} where
  R := Space A d b
  cg p := (KTop.isGeneratedBy_iff _).1 inferInstance
  wh p := isClosed_range_space hA
  base p := toSpace GenLoop.const
  act p :=
    { toFun := actHomeomorph
      map_one' := Homeomorph.ext fun f => congrArg toSpace (act_refl (ofSpace f))
      map_mul' γ δ := Homeomorph.ext fun f => congrArg toSpace (act_act δ γ (ofSpace f)).symm }
  act_base p γ := congrArg toSpace (act_const γ)
  μ p q k h f g := toSpace (mul (joinEquiv h) (ofSpace f) (ofSpace g))
  kcont_μ p q k h := kcont_mul (joinEquiv h)
  μ_base_left p q k h f := congrArg toSpace (const_mul _ _)
  μ_base_right p q k h f := congrArg toSpace (mul_const _ _)
  μ_equivariant p q k h γ τ f g := congrArg toSpace ((mul_act _ _ _ _ _).trans
    ((congrArg (fun e => mul e (ofSpace f) (ofSpace g)) (by
      subst h
      ext i
      simp [joinEquiv, blockSum])).trans (act_mul _ _ _ _).symm))
  ι₀ := ⟨fun v => v.elim (toSpace GenLoop.const) fun _ => toSpace (one A d b), by
    have : Finite (sphere 0) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
    exact continuous_of_discreteTopology⟩
  ι₁ := ⟨fun t => toSpace (unitOne x t), continuous_toSpace (continuous_unitOne x)⟩
  ι₀_infty := rfl
  ι₁_infty := congrArg toSpace (unitOne_infty x)
  μ_assoc p q r f g h := congrArg toSpace (mul_assoc _ _ _ _ (by
    refine Equiv.ext ?_
    rintro ((i | i) | i)
    · exact Fin.ext (by simp [joinEquiv])
    · exact Fin.ext (by simp [joinEquiv])
    · exact Fin.ext (by simp [joinEquiv, Nat.add_assoc])) _ _ _)
  μ_unit_left p f := congrArg toSpace ((one_mul _ _).trans ((congrArg (fun e => act e (ofSpace f))
    (Equiv.ext fun i => Fin.ext (by simp [joinEquiv]))).trans (act_refl _)))
  μ_unit_right p f := congrArg toSpace (show mul _ (ofSpace f) (one A d b) = ofSpace f from
    (mul_one _ _).trans ((congrArg (fun e => act e (ofSpace f))
      (sumEmpty_trans_joinEquiv p)).trans (act_refl (ofSpace f))))
  μ_central p f t := congrArg toSpace ((act_mul _ _ _ _).trans (Eq.trans
    (congrArg (fun e => mul e (ofSpace f) (unitOne x t)) (by
      refine Equiv.ext ?_
      rintro (i | i)
      · exact Fin.ext (by simp [joinEquiv, blockShuffle])
      · exact Fin.ext (by simp [joinEquiv, blockShuffle])))
    (mul_comm_of_central (isCentralPoint_unitOne hx t) _ _).symm))

/-- The number of a letter in its block. -/
theorem blockEquiv_val (b p : ℕ) (i : Fin p × Fin b) : (blockEquiv b p i : ℕ) = i.2 + b * i.1 := rfl

/-- The exchange of the two middle blocks, on numbers. -/
theorem middleExchange_val (a p c q : ℕ) {k : ℕ} (h : a + (p + c + q) = k) (i : Fin k) :
    (middleExchange a p c q h i : ℕ) = if (i : ℕ) < a then (i : ℕ) else
      if (i : ℕ) < a + p then i + c else if (i : ℕ) < a + p + c then i - p else i := by
  subst h
  induction i using Fin.addCases with
  | left i => simp [middleExchange, blockSum]
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        simp only [middleExchange, blockSum, blockShuffle]
        simp
        omega
      | right i =>
        simp [middleExchange, blockSum, blockShuffle]
        split_ifs <;> omega
    | right i =>
      simp [middleExchange, blockSum, blockShuffle]
      split_ifs <;> omega

/-- The coordinates of a product are the two families of coordinates with the middle blocks
exchanged. -/
theorem mulEquiv_joinEquiv (b p q : ℕ) : mulEquiv b (joinEquiv (rfl : p + q = p + q)) =
    (finCongr (show b * p + p + (b * q + q) = b * (p + q) + (p + q) by ring)).trans
      (middleExchange (b * p) p (b * q) q (by ring)) := by
  refine equiv_ext_coord₂ (fun t => Fin.ext ?_) fun t => Fin.ext ?_
  · rw [mulEquiv_left, Equiv.trans_apply, middleExchange_val]
    rcases t with ⟨i, j⟩ | i
    · have h : (j + b * i : ℕ) < b * p := (blockEquiv b p (i, j)).2
      simp [blocksMap, coordEquiv, joinEquiv, blockEquiv_val, h]
    · simp [blocksMap, coordEquiv, joinEquiv]
      ring
  · rw [mulEquiv_right, Equiv.trans_apply, middleExchange_val]
    rcases t with ⟨i, j⟩ | i
    · have h : (j + b * i : ℕ) < b * q := (blockEquiv b q (i, j)).2
      have h' : b * (p + (i : ℕ)) = b * p + b * i := Nat.mul_add _ _ _
      simp [blocksMap, coordEquiv, joinEquiv, blockEquiv_val, h]
      split_ifs <;> omega
    · simp [blocksMap, coordEquiv, joinEquiv]
      ring

/-- The first factor of a product sees the first blocks of coordinates. -/
theorem blocksComp_inl (d p q : ℕ) (s : Fin (d * (p + q)) → I) :
    blocksComp d (joinEquiv (rfl : p + q = p + q) ∘ Sum.inl) s =
      fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.castAdd _ i)) := by
  funext i
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv d p).surjective i
  exact congrArg s (Fin.ext (by simp [joinEquiv, blockEquiv_val]))

/-- The second factor of a product sees the last blocks of coordinates. -/
theorem blocksComp_inr (d p q : ℕ) (s : Fin (d * (p + q)) → I) :
    blocksComp d (joinEquiv (rfl : p + q = p + q) ∘ Sum.inr) s =
      fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.natAdd _ i)) := by
  funext i
  obtain ⟨⟨i, j⟩, rfl⟩ := (blockEquiv d q).surjective i
  exact congrArg s (Fin.ext (by simp [joinEquiv, blockEquiv_val]; ring))

/-- The coordinates of a permutation of the blocks. -/
theorem actEquiv_eq (b : ℕ) {p : ℕ} (γ : Equiv.Perm (Fin p)) :
    actEquiv b γ = blockSum (b * p) p (blockPerm b γ, γ) := by
  refine equiv_ext_coord fun t => ?_
  rw [actEquiv_apply]
  rcases t with ⟨i, j⟩ | i
  · simp [blocksMap, coordEquiv, blockSum, blockPerm, blockEquiv]
  · simp [blocksMap, coordEquiv, blockSum]

/-- The values of a permuted map. -/
theorem act_apply {p : ℕ} (γ : Equiv.Perm (Fin p)) (f : InvertedLevel A d b p)
    (s : Fin (d * p) → I) : act γ f s =
      A.act _ (permOrthogonal (blockSum (b * p) p (blockPerm b γ, γ)))
        (f fun i => s (blockPerm d γ i)) := by
  rw [← permute_perm, ← actEquiv_eq]
  rfl

/-- The values of a product of maps. -/
theorem mul_apply {p q : ℕ} (f : InvertedLevel A d b p) (g : InvertedLevel A d b q)
    (s : Fin (d * (p + q)) → I) : mul (joinEquiv rfl) f g s =
      A.act _ (permOrthogonal (middleExchange (b * p) p (b * q) q (by ring)))
        (A.μ (b * p + p) (b * q + q) _ (by ring)
          (f fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.castAdd _ i)))
          (g fun i => s (Fin.cast (Nat.mul_add d p q).symm (Fin.natAdd _ i)))) := by
  rw [μ_eq_permute, ← permute_perm, permute_permute, ← mulEquiv_joinEquiv, ← blocksComp_inl,
    ← blocksComp_inr]
  rfl

/-- A central map to a level of an orthogonal ring spectrum with weak Hausdorff levels can be
inverted. -/
def invertedRingSpectrum (hx : IsCentralLoop A x) (hA : ∀ n, WeakHausdorffSpace.{0} (A.X n)) :
    InvertedRingSpectrum A x where
  toSymmetricRingSpectrum := invertedRing hx hA
  central := hx
  level p := WithGeneratedByTopology.equiv (X := KTest.{0}) (Y := InvertedLevel A d b p)
  isHomeomorph_level p := (Homeomorph.refl (Space A d b p)).isHomeomorph
  level_act _ γ f s := act_apply γ (ofSpace f) s
  level_μ _ _ f g s := mul_apply (ofSpace f) (ofSpace g) s
  level_ι₁ _ _ := rfl

end ComplementaryLemmas
