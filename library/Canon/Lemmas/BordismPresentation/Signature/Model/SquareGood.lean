/-
Squares between products are good.
-/
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.BordismPresentation.Signature.Laws.Structural
import Canon.Lemmas.BordismPresentation.Signature.Model.UnitorGood

/-!
# Squares between products are good

Let `η : F ≫ P ≅ Q ≫ G` lie over a diffeomorphism which carries the lines of `F ≫ P` to those of
`Q ≫ G` and is `k` away from the collars, where `P` and `Q` are products and `k` is fillable over
their maps.  The products collapse onto the ends of the bounding 3-manifolds, so that `k` gives
maps in both directions which differ from the diffeomorphism and its inverse along lines only;
so `η` and its inverse are good.

## Main results

* `isGoodCell_square`: such a 2-cell is good, and so is its inverse.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff
open Set Function Topology Manifold BordismB BordismB.CSig Bordism

noncomputable section

namespace BordismPresentation.Signature

open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

/-- A compact set in the two collars of a bordism lies below a height. -/
theorem exists_collar_height {M N : ClosedOrientedManifold 1} {S : BordismB M N}
    {K : Set S.carrier} (hK : IsCompact K) (h : K ⊆ range S.inCollar ∪ range S.outCollar) :
    ∃ T : ℝ, 0 < T ∧ (∀ t x, S.inCollar (t, x) ∈ K → halfLineCoord t ≤ T) ∧
      ∀ t y, S.outCollar (t, y) ∈ K → halfLineCoord t ≤ T := by
  let U : ℕ → Set S.carrier := fun n => S.inCollar '' {q | halfLineCoord q.1 < (n : ℝ) + 1} ∪
    S.outCollar '' {q | halfLineCoord q.1 < (n : ℝ) + 1}
  have hcov : K ⊆ ⋃ n, U n := fun w hw => by
    rcases h hw with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;>
      obtain ⟨n, hn⟩ := exists_nat_gt (halfLineCoord q.1)
    · exact mem_iUnion.2 ⟨n, Or.inl ⟨q, lt_add_of_lt_of_nonneg hn zero_le_one, rfl⟩⟩
    · exact mem_iUnion.2 ⟨n, Or.inr ⟨q, lt_add_of_lt_of_nonneg hn zero_le_one, rfl⟩⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover U (fun n =>
    (S.isOpenEmbedding_inCollar.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
    (S.isOpenEmbedding_outCollar.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))) hcov
    (Monotone.directed_le fun i j hij => union_subset_union
      (image_mono fun q (hq : halfLineCoord q.1 < (i : ℝ) + 1) =>
        hq.trans_le (add_le_add (Nat.cast_le.2 hij) le_rfl))
      (image_mono fun q (hq : halfLineCoord q.1 < (i : ℝ) + 1) =>
        hq.trans_le (add_le_add (Nat.cast_le.2 hij) le_rfl)))
  refine ⟨(n : ℝ) + 1, by positivity, fun t x ht => ?_, fun t y ht => ?_⟩
  · rcases hn ht with ⟨q, hq, e⟩ | ⟨q, -, e⟩
    · obtain rfl := S.injective_inCollar e
      exact le_of_lt (α := ℝ) hq
    · exact (disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨q, e⟩).elim
  · rcases hn ht with ⟨q, -, e⟩ | ⟨q, hq, e⟩
    · exact (disjoint_left.1 S.disjoint_range ⟨q, e⟩ ⟨_, rfl⟩).elim
    · obtain rfl := S.injective_outCollar e
      exact le_of_lt (α := ℝ) hq

/-- The lines of a product followed by a bordism, below a height: a segment continued into the
incoming collar, and the outgoing collar lines. -/
theorem exists_squareLines {M M' N : ClosedOrientedManifold 1} {Q : BordismB M M'}
    {G : BordismB M' N} {X : BordismB M N} {i₁ : Q.carrier → X.carrier}
    {i₂ : G.carrier → X.carrier} (hX : BordismB.IsGluing Q G X i₁ i₂) {φ : M.carrier → M'.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ Q.carrier}
    (hc : IsProduct Q φ c) (hφ : Continuous φ) (hφi : Injective φ) {T : ℝ} (hT : 0 < T) :
    ∃ κ : Icc (0 : ℝ) 1 × (M.carrier ⊕ N.carrier) → X.carrier, IsEmbedding κ ∧
      (∀ u x, ∃ d, κ (d, Sum.inl x) = i₁ (c (u, x))) ∧
      (∀ t x, halfLineCoord t ≤ T → ∃ d, κ (d, Sum.inl x) = i₂ (G.inCollar (t, φ x))) ∧
      ∀ t z, halfLineCoord t ≤ T → ∃ d, κ (d, Sum.inr z) = i₂ (G.outCollar (t, z)) := by
  let a : Icc (0 : ℝ) 1 × M.carrier → X.carrier := fun p => if (p.1 : ℝ) ≤ 1 / 2 then
    i₁ (c (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2))
    else i₂ (G.inCollar (halfLineMk (T * (2 * (p.1 : ℝ) - 1)), φ p.2))
  have hmeet : ∀ x, i₁ (c (1, x)) = i₂ (G.inCollar (halfLineMk 0, φ x)) := fun x =>
    (congrArg i₁ (hc.2.2 (halfLineMk 0) x 1 (by
      show (1 : ℝ) = 1 - halfLineCoord _ / (1 + 2 * halfLineCoord _)
      simp)).symm).trans ((hX.2.2.1.2 _ _).2 ⟨φ x, rfl, rfl⟩)
  have ha : Continuous a := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
      (Continuous.continuousOn (hX.1.1.comp (c.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd))))
      (Continuous.continuousOn (hX.1.2.comp (G.isOpenEmbedding_inCollar.continuous.comp
        ((continuous_halfLineMk.comp (by fun_prop)).prodMk (hφ.comp continuous_snd)))))
      fun p hp => ?_
    rw [show (p.1 : ℝ) = 1 / 2 from hp, projIcc_of_right_le _ (by norm_num)]
    refine (hmeet p.2).trans ?_
    norm_num
  let κ : Icc (0 : ℝ) 1 × (M.carrier ⊕ N.carrier) → X.carrier := fun p =>
    Sum.elim (fun x => a (p.1, x))
      (fun z => i₂ (G.outCollar (halfLineMk (T * (p.1 : ℝ)), z))) p.2
  have hκ : Continuous κ := ((ha.sumElim (hX.1.2.comp (G.isOpenEmbedding_outCollar.continuous.comp
    ((continuous_halfLineMk.comp (f := fun p : Icc (0 : ℝ) 1 × N.carrier => T * (p.1 : ℝ))
      (by fun_prop)).prodMk continuous_snd)))).comp
      Homeomorph.prodSumDistrib.continuous).congr fun p => by rcases p with ⟨s, x | y⟩ <;> rfl
  have hmk : ∀ {s s' : ℝ}, 0 ≤ s → 0 ≤ s' → halfLineMk s = halfLineMk s' → s = s' :=
    fun h h' e => by simpa [h, h'] using congrArg halfLineCoord e
  have hmix : ∀ (q : Q.carrier) t x, 0 < halfLineCoord t → i₁ q ≠ i₂ (G.inCollar (t, x)) :=
    fun q t x ht e => by
      obtain ⟨y, -, hy⟩ := (hX.2.2.1.2 _ _).1 e
      obtain rfl := congrArg Prod.fst (G.injective_inCollar hy)
      simp at ht
  have hout : ∀ u x t z, a (u, x) ≠ i₂ (G.outCollar (t, z)) := fun u x t z e => by
    simp only [a] at e
    split_ifs at e
    · obtain ⟨y, -, hy⟩ := (hX.2.2.1.2 _ _).1 e
      exact disjoint_left.1 G.disjoint_range ⟨_, rfl⟩ ⟨_, hy⟩
    · exact disjoint_left.1 G.disjoint_range ⟨_, hX.2.1.2 e⟩ ⟨_, rfl⟩
  have hai : Injective a := by
    rintro ⟨u, x⟩ ⟨u', x'⟩ e
    simp only [a] at e
    split_ifs at e with h h' h'
    · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (c.injective (hX.2.1.1 e))
      have : 2 * (u : ℝ) = 2 * u' := by
        have := congrArg Subtype.val e₁
        rwa [projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith⟩,
          projIcc_of_mem _ ⟨by linarith [u'.2.1], by linarith⟩] at this
      exact Prod.ext (Subtype.ext (by linarith)) rfl
    · refine absurd e (hmix _ _ _ ?_)
      have := mul_pos hT (show 0 < 2 * (u' : ℝ) - 1 by linarith [not_le.1 h'])
      rwa [halfLineCoord_mk_of_nonneg this.le]
    · refine absurd e.symm (hmix _ _ _ ?_)
      have := mul_pos hT (show 0 < 2 * (u : ℝ) - 1 by linarith [not_le.1 h])
      rwa [halfLineCoord_mk_of_nonneg this.le]
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (G.injective_inCollar (hX.2.1.2 e))
      obtain rfl := hφi e₂
      have := mul_left_cancel₀ hT.ne' (hmk
        (mul_nonneg hT.le (by linarith [not_le.1 h]))
        (mul_nonneg hT.le (by linarith [not_le.1 h'])) e₁)
      exact Prod.ext (Subtype.ext (by linarith)) rfl
  refine ⟨κ, (hκ.isClosedEmbedding ?_).isEmbedding, fun u x => ?_, fun t x ht => ?_,
    fun t z ht => ?_⟩
  · rintro ⟨u, x | z⟩ ⟨u', x' | z'⟩ e
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hai (e : a (u, x) = a (u', x')))
      rfl
    · exact (hout u x _ _ e).elim
    · exact (hout u' x' _ _ e.symm).elim
    · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 (G.injective_outCollar (hX.2.1.2 e))
      have := mul_left_cancel₀ hT.ne'
        (hmk (mul_nonneg hT.le u.2.1) (mul_nonneg hT.le u'.2.1) e₁)
      exact Prod.ext (Subtype.ext this) rfl
  · refine ⟨⟨(u : ℝ) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩, ?_⟩
    show a (_, x) = _
    simp only [a]
    rw [if_pos (by linarith [u.2.2])]
    exact congrArg (fun v => i₁ (c (v, x))) (Subtype.ext (by
      simp [projIcc, mul_div_cancel₀, u.2.1, u.2.2]))
  · rcases (halfLineCoord_nonneg t).eq_or_lt with h0 | h0
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
      show a (_, x) = _
      simp only [a]
      rw [if_pos le_rfl, projIcc_of_right_le _ (by norm_num),
        ← halfLineMk_coord t, ← h0]
      exact hmeet x
    · have hle : halfLineCoord t / T ≤ 1 := (div_le_one hT).2 ht
      have hpos : 0 < halfLineCoord t / T := div_pos h0 hT
      refine ⟨⟨(halfLineCoord t / T + 1) / 2, by linarith, by linarith⟩, ?_⟩
      show a (_, x) = _
      simp only [a]
      rw [if_neg (by linarith), show T * (2 * ((halfLineCoord t / T + 1) / 2) - 1) =
        halfLineCoord t by field_simp; ring, halfLineMk_coord]
  · refine ⟨⟨halfLineCoord t / T, div_nonneg (halfLineCoord_nonneg t) hT.le,
      (div_le_one hT).2 ht⟩, ?_⟩
    show i₂ (G.outCollar (halfLineMk (T * (halfLineCoord t / T)), z)) = _
    rw [mul_div_cancel₀ _ hT.ne', halfLineMk_coord]

/-- The map of a product is continuous, is read on the boundary through the map of the surface
and, when it is injective, so is that map. -/
theorem product_ends {A A' : Obj} {h : CSig.Hom A A'} {Φ : A.bounding.carrier → A'.bounding.carrier}
    {φ : A.manifold.carrier → A'.manifold.carrier}
    {c : (Icc (0 : ℝ) 1 × A.manifold.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯
      h.bordism.carrier}
    {e : Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ h.bounding.carrier} (hc : IsProduct h.bordism φ c)
    (e1 : ∀ p, e (1, p) = h.boundaryIncl (h.inclOut (Φ p)))
    (eS : ∀ u y, e (u, A.bounding.outEnd y) = h.boundaryIncl (h.inclBordism (c (u, y)))) :
    Continuous Φ ∧ (∀ y, Φ (A.bounding.outEnd y) = A'.bounding.outEnd (φ y)) ∧ Continuous φ ∧
      (Injective Φ → Injective φ) := by
  have hO := isClosedEmbedding_boundaryIncl_inclOut h
  have hc1 : ∀ y, c (1, y) = h.bordism.outEnd (φ y) := fun y =>
    (hc.2.2 (halfLineMk 0) y 1 (by
      show (1 : ℝ) = 1 - halfLineCoord _ / (1 + 2 * halfLineCoord _)
      simp)).symm
  have hend : ∀ y, Φ (A.bounding.outEnd y) = A'.bounding.outEnd (φ y) := fun y =>
    hO.injective (((e1 _).symm.trans (eS 1 y)).trans
      ((congrArg (h.boundaryIncl ∘ h.inclBordism) (hc1 y)).trans
        (congrArg h.boundaryIncl (h.inclOut_outEnd (φ y)).symm)))
  refine ⟨hO.isEmbedding.continuous_iff.2
      ((e.continuous.comp (continuous_const.prodMk continuous_id)).congr e1), hend,
    (h.bordism.outEnd.continuous.isClosedEmbedding fun x y hxy =>
      congrArg Prod.snd (h.bordism.injective_outCollar hxy)).isEmbedding.continuous_iff.2
      ((c.continuous.comp (continuous_const.prodMk continuous_id)).congr hc1),
    fun hΦ x y hxy => ?_⟩
  exact congrArg Prod.snd (A.bounding.injective_outCollar
    (hΦ ((hend x).trans ((congrArg _ hxy).trans (hend y).symm))))

variable {B : ComponentwiseSignatureBordismBicategory}

/-- **A square between products is good**, and so is its inverse. -/
theorem isGoodCell_square {a a' b b' : B.toSymMonBicat.carrier} {F : a ⟶ b} {P : b ⟶ b'}
    {Q : a ⟶ a'} {G : a' ⟶ b'} (η : F ≫ P ≅ Q ≫ G)
    {Φ : (B.obj b).bounding.carrier → (B.obj b').bounding.carrier}
    (hP : (B.hom P).IsProductOver Φ) (hΦ : Surjective Φ)
    {Ψ : (B.obj a).bounding.carrier → (B.obj a').bounding.carrier}
    (hQ : (B.hom Q).IsProductOver Ψ) (hΨ : Surjective Ψ)
    {k : (B.hom F).bordism.carrier → (B.hom G).bordism.carrier}
    (hk : IsFillable (B.hom F) (B.hom G) Ψ Φ k) (hks : Surjective k)
    (hkin : ∀ t x x', Ψ ((B.obj a).bounding.outEnd x) = (B.obj a').bounding.outEnd x' →
      k ((B.hom F).bordism.inCollar (t, x)) = (B.hom G).bordism.inCollar (t, x'))
    (hkout : ∀ t y y', Φ ((B.obj b).bounding.outEnd y) = (B.obj b').bounding.outEnd y' →
      k ((B.hom F).bordism.outCollar (t, y)) = (B.hom G).bordism.outCollar (t, y'))
    (Θ : B.cells.toBicategoryCells.SquareMap η.hom) {ε : ℝ} (hε : 0 < ε)
    (hmatch : ∀ p, p ∉ (B.hom F).bordism.inCollar '' {q | halfLineCoord q.1 < ε} →
      p ∉ (B.hom F).bordism.outCollar '' {q | halfLineCoord q.1 < ε} →
      Θ.1 (B.cells.inl F P p) = B.cells.inr Q G (k p)) :
    IsGoodCell η.hom ∧ IsGoodCell η.inv := by
  obtain ⟨E, hE, -⟩ := Θ.2.1.exists_eq_ofDiffeo
  refine isGoodCell_of_extends η Θ.2.1 ?_
  set K := B.bicategoryCells
  obtain ⟨φP, cP, eP, hcP, -, eP0, eP1, ePS⟩ := hP
  obtain ⟨φQ, cQ, eQ, hcQ, -, eQ0, eQ1, eQS⟩ := hQ
  obtain ⟨hΦc, hΦend, -, hφPi⟩ := product_ends hcP eP1 ePS
  obtain ⟨hΨc, hΨend, hφQc, hφQi⟩ := product_ends hcQ eQ1 eQS
  obtain ⟨⟨r, hr, rI, rS, rO⟩, ⟨r', hr', rI', rS', rO'⟩⟩ := hk
  have hFO := isClosedEmbedding_boundaryIncl_inclOut (B.hom F)
  have hFS := isClosedEmbedding_boundaryIncl_inclBordism (B.hom F)
  have hGS := isClosedEmbedding_boundaryIncl_inclBordism (B.hom G)
  have hΦi : Injective Φ := fun p q h =>
    hFO.injective ((rO' p).symm.trans ((by rw [h] : _ = _).trans (rO' q)))
  have hΨi : Injective Ψ := fun p q h => by
    obtain ⟨⟨-, hI, -⟩, hb⟩ := (B.hom F).continuous_incl
    obtain ⟨G₀, a₁, a₂, cl, hG', hC, eI, -⟩ := (B.hom F).isClosedUp
    exact hG'.2.1.1 (hC.2.1.1 ((congrFun eI p).symm.trans ((congrArg Prod.snd
      ((B.hom F).bounding.injective_targetCollar
        ((rI' p).symm.trans ((by rw [h] : _ = _).trans (rI' q))))).trans (congrFun eI q))))
  have hφQ := hφQi hΨi
  have hkc : Continuous k := hGS.isEmbedding.continuous_iff.2 ((hr.comp hFS.continuous).congr rS)
  have hki : Injective k := fun p q h =>
    hFS.injective ((rS' p).symm.trans ((by rw [h] : _ = _).trans (rS' q)))
  have kin : ∀ t x, k ((B.hom F).bordism.inCollar (t, x)) =
      (B.hom G).bordism.inCollar (t, φQ x) := fun t x => hkin t x _ (hΨend x)
  have kout : ∀ t y, k ((B.hom F).bordism.outCollar (t, y)) =
      (B.hom G).bordism.outCollar (t, φP y) := fun t y => hkout t y _ (hΦend y)
  have hX := K.isGluing F P
  have hY := K.isGluing Q G
  obtain ⟨hXG, ⟨⟨x₁c, x₂c⟩, -, ⟨-, xmeet⟩, -⟩, xI, xS, xS', xO⟩ := K.isGluing F P
  obtain ⟨hYG, ⟨⟨y₁c, y₂c⟩, -, ⟨-, ymeet⟩, -⟩, yI, yS, yS', yO⟩ := K.isGluing Q G
  set inl := B.cells.inl F P
  set inr := B.cells.inr F P
  set inl' := B.cells.inl Q G
  set inr' := B.cells.inr Q G
  -- where the diffeomorphism sends the lines
  let Line : (B.obj a).manifold.carrier ⊕ (B.obj b').manifold.carrier →
      (B.hom (Q ≫ G)).bordism.carrier → Prop := fun z w => z.elim
    (fun x => (∃ u, w = inl' (cQ (u, x))) ∨
      ∃ t, w = inr' ((B.hom G).bordism.inCollar (t, φQ x)))
    fun z => ∃ t, w = inr' ((B.hom G).bordism.outCollar (t, z))
  have hLine : ∀ p e, B.cells.toBicategoryCells.compLines collarLines productLines p e →
      Line e (E p) := fun p e h => by
    rw [hE]
    rcases e with x | z
    · rcases Θ.2.2 p _ h with ⟨q, hq, hl⟩ | ⟨q, y, hq, ⟨t, rfl⟩, q', h₁, h₂⟩
      · obtain ⟨⟨u, x'⟩, rfl⟩ := cQ.surjective q
        obtain rfl := (hcQ.productLines_inl_iff u x' x).1 hl
        exact Or.inl ⟨u, hq⟩
      · obtain ⟨⟨u, x'⟩, rfl⟩ := cQ.surjective q'
        obtain rfl := (hcQ.productLines_inl_iff u x' x).1 h₁
        obtain rfl := (hcQ.productLines_inr_iff u x y).1 h₂
        exact Or.inr ⟨t, hq⟩
    · rcases Θ.2.2 p _ h with ⟨q, hq, t, rfl⟩ | ⟨-, y, -, -, q, ⟨t, e₁⟩, t', e₂⟩
      · exact ⟨t, hq⟩
      · exact (disjoint_left.1 (B.hom G).bordism.disjoint_range ⟨_, e₁.symm⟩ ⟨_, e₂.symm⟩).elim
  have lineIn : ∀ t x, Line (Sum.inl x) (E (inl ((B.hom F).bordism.inCollar (t, x)))) :=
    fun t x => hLine _ _ (Or.inl ⟨_, rfl, t, rfl⟩)
  have lineOut : ∀ t y, Line (Sum.inr (φP y)) (E (inl ((B.hom F).bordism.outCollar (t, y)))) :=
    fun t y => hLine _ _ (Or.inr ⟨_, y, rfl, ⟨t, rfl⟩, cP (0, y),
      (hcP.productLines_inl_iff 0 y y).2 rfl, (hcP.productLines_inr_iff 0 y _).2 rfl⟩)
  have lineP : ∀ u y, Line (Sum.inr (φP y)) (E (inr (cP (u, y)))) := fun u y =>
    hLine _ _ (Or.inl ⟨_, rfl, (hcP.productLines_inr_iff u y _).2 rfl⟩)
  -- the sets outside which nothing moves
  obtain ⟨hFi, -⟩ := isClosed_collar_le (B.hom F).bordism.isOpenEmbedding_inCollar ε
  obtain ⟨hFo, -⟩ := isClosed_collar_le (B.hom F).bordism.isOpenEmbedding_outCollar ε
  obtain ⟨hGi, -⟩ := isClosed_collar_le (B.hom G).bordism.isOpenEmbedding_inCollar ε
  obtain ⟨hGo, -⟩ := isClosed_collar_le (B.hom G).bordism.isOpenEmbedding_outCollar ε
  let C : Set (B.hom (F ≫ P)).bordism.carrier :=
    inl '' ((B.hom F).bordism.inCollar '' {q | halfLineCoord q.1 ≤ ε} ∪
      (B.hom F).bordism.outCollar '' {q | halfLineCoord q.1 ≤ ε}) ∪ range inr
  let C' : Set (B.hom (Q ≫ G)).bordism.carrier :=
    range inl' ∪ inr' '' ((B.hom G).bordism.inCollar '' {q | halfLineCoord q.1 ≤ ε} ∪
      (B.hom G).bordism.outCollar '' {q | halfLineCoord q.1 ≤ ε})
  have hC : IsClosed C :=
    (((hFi.union hFo).isCompact.image hXG.1.1).isClosed).union (isCompact_range hXG.1.2).isClosed
  have hC' : IsClosed C' :=
    (isCompact_range hYG.1.1).isClosed.union (((hGi.union hGo).isCompact.image hYG.1.2).isClosed)
  have hCline : ∀ q ∈ C, ∃ z, Line z (E q) := by
    rintro q (⟨-, ⟨⟨t, x⟩, -, rfl⟩ | ⟨⟨t, y⟩, -, rfl⟩, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨_, lineIn t x⟩
    · exact ⟨_, lineOut t y⟩
    · obtain ⟨⟨u, y⟩, rfl⟩ := cP.surjective w
      exact ⟨_, lineP u y⟩
  have hC'line : ∀ q ∈ C', ∃ z, Line z q := by
    rintro q (⟨w, rfl⟩ | ⟨-, ⟨⟨t, x'⟩, -, rfl⟩ | ⟨⟨t, z⟩, -, rfl⟩, rfl⟩)
    · obtain ⟨⟨u, x⟩, rfl⟩ := cQ.surjective w
      exact ⟨Sum.inl x, Or.inl ⟨u, rfl⟩⟩
    · obtain ⟨x, rfl⟩ := hcQ.surjective_map x'
      exact ⟨Sum.inl x, Or.inr ⟨t, rfl⟩⟩
    · exact ⟨Sum.inr z, t, rfl⟩
  let W : Set (B.hom (Q ≫ G)).bordism.carrier := E '' C ∪ C'
  have hW : IsClosed W :=
    ((hC.isCompact.image E.toDiffeomorph.continuous).isClosed).union hC'
  obtain ⟨T, hT, hTi, hTo⟩ := exists_collar_height (hW.preimage hYG.1.2).isCompact (by
    intro g hg
    obtain ⟨z, hz⟩ : ∃ z, Line z (inr' g) := by
      rcases hg with ⟨q, hq, e⟩ | hg
      · exact e ▸ hCline q hq
      · exact hC'line _ hg
    rcases z with x | z
    · rcases hz with ⟨u, hu⟩ | ⟨t, ht⟩
      · obtain ⟨y, -, rfl⟩ := (hYG.2.2.1.2 _ _).1 hu.symm
        exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, (hYG.2.1.2 ht).symm⟩
    · obtain ⟨t, ht⟩ := hz
      exact Or.inr ⟨_, (hYG.2.1.2 ht).symm⟩)
  obtain ⟨κ, hκ, κQ, κin, κout⟩ := exists_squareLines hYG hcQ hφQc hφQ hT
  have onκ : ∀ z w, Line z w → w ∈ W → ∃ d, w = κ (d, z) := fun z w hz hw => by
    rcases z with x | z
    · rcases hz with ⟨u, rfl⟩ | ⟨t, rfl⟩
      · obtain ⟨d, hd⟩ := κQ u x
        exact ⟨d, hd.symm⟩
      · obtain ⟨d, hd⟩ := κin t x (hTi _ _ hw)
        exact ⟨d, hd.symm⟩
    · obtain ⟨t, rfl⟩ := hz
      obtain ⟨d, hd⟩ := κout t z (hTo _ _ hw)
      exact ⟨d, hd.symm⟩
  have h0 : halfLineCoord (halfLineMk 0) ≤ ε := by simpa using hε.le
  have hτ := continuous_subtype_val (p := fun s : ℝ => s ∈ Icc (0 : ℝ) 1)
  have hrτ : ∀ d : Icc (0 : ℝ) 1, projIcc 0 1 zero_le_one (d : ℝ) = d := projIcc_val zero_le_one
  have hbG := (B.hom G).continuous_incl
  have hbF := (B.hom F).continuous_incl
  constructor
  · -- the products collapse, `r` on the rest
    obtain ⟨π, hπ, π₁, π₂⟩ := exists_boundingMap_of_isGluing hX
      (u := K.boundInr Q G ∘ r)
      (v := fun w => K.boundInr Q G
        ((B.hom G).boundaryIncl ((B.hom G).inclOut (Φ (eP.symm w).2))))
      (y₂c.comp hr) (y₂c.comp (hbG.2.comp (hbG.1.2.2.comp
        (hΦc.comp (continuous_snd.comp eP.symm.continuous)))))
      fun p => congrArg (K.boundInr Q G) ((rO p).trans
        (congrArg (fun w : Icc (0 : ℝ) 1 × (B.obj b).bounding.carrier =>
            (B.hom G).boundaryIncl ((B.hom G).inclOut (Φ w.2)))
          ((eP.symm_apply_apply (0, p)).symm.trans (congrArg eP.symm (eP0 p)))))
    have πl : ∀ p, π ((B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism (inl p))) =
        (B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism (inr' (k p))) := fun p => by
      rw [xS, π₁, Function.comp_apply, rS, yS']
    have πr : ∀ u y, π ((B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism
        (inr (cP (u, y))))) = (B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism
          (inr' ((B.hom G).bordism.outEnd (φP y)))) := fun u y => by
      rw [xS', π₂, ← ePS, eP.symm_apply_apply, yS', hΦend]
      exact congrArg (fun w => K.boundInr Q G ((B.hom G).boundaryIncl w))
        ((B.hom G).inclOut_outEnd (φP y))
    have hval : ∀ q, ∃ q', π ((B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism q)) =
        (B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism q') := fun q => by
      rcases hXG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨_, πl w⟩
      · obtain ⟨⟨u, y⟩, rfl⟩ := cP.surjective w
        exact ⟨_, πr u y⟩
    choose σ hσ using hval
    have hinj := (isClosedEmbedding_boundaryIncl_inclBordism (B.hom (Q ≫ G))).injective
    have σl : ∀ p, σ (inl p) = inr' (k p) := fun p => hinj ((hσ _).symm.trans (πl p))
    have σr : ∀ u y, σ (inr (cP (u, y))) = inr' ((B.hom G).bordism.outEnd (φP y)) :=
      fun u y => hinj ((hσ _).symm.trans (πr u y))
    have hon : ∀ q ∈ C, ∃ z d d', σ q = κ (d, z) ∧ E q = κ (d', z) := fun q hq => by
      have hEq : E q ∈ W := Or.inl ⟨q, hq, rfl⟩
      rcases hq with ⟨-, ⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨d, hd⟩ := onκ (Sum.inl x) _ (Or.inr ⟨t, rfl⟩)
          (Or.inr (Or.inr ⟨_, Or.inl ⟨(t, φQ x), ht, rfl⟩, rfl⟩))
        obtain ⟨d', hd'⟩ := onκ _ _ (lineIn t x) hEq
        exact ⟨_, d, d', by rw [σl, kin, hd], hd'⟩
      · obtain ⟨d, hd⟩ := onκ (Sum.inr (φP y)) _ ⟨t, rfl⟩
          (Or.inr (Or.inr ⟨_, Or.inr ⟨(t, φP y), ht, rfl⟩, rfl⟩))
        obtain ⟨d', hd'⟩ := onκ _ _ (lineOut t y) hEq
        exact ⟨_, d, d', by rw [σl, kout, hd], hd'⟩
      · obtain ⟨⟨u, y⟩, rfl⟩ := cP.surjective w
        obtain ⟨d, hd⟩ := onκ (Sum.inr (φP y)) _ ⟨halfLineMk 0, rfl⟩
          (Or.inr (Or.inr ⟨_, Or.inr ⟨(halfLineMk 0, φP y), h0, rfl⟩, rfl⟩))
        obtain ⟨d', hd'⟩ := onκ _ _ (lineP u y) hEq
        exact ⟨_, d, d', (σr u y).trans hd, hd'⟩
    -- the incoming end is inside `C`
    have hinEnd : ∀ x, (B.hom (F ≫ P)).bordism.inEnd x ∉ closure Cᶜ := fun x hx => by
      have e : (B.hom (F ≫ P)).bordism.inEnd x = inl ((B.hom F).bordism.inEnd x) :=
        B.cells.inCollar_comp F P _
      let U : Set (B.hom (F ≫ P)).bordism.carrier := (range inr ∪
        inl '' ((B.hom F).bordism.inCollar '' {q | halfLineCoord q.1 < ε})ᶜ)ᶜ
      have hU : IsOpen U := ((isCompact_range hXG.1.2).isClosed.union
        (((((B.hom F).bordism.isOpenEmbedding_inCollar.isOpenMap _ (isOpen_lt
          (continuous_halfLineCoord.comp continuous_fst) continuous_const)).isClosed_compl
            ).isCompact.image hXG.1.1).isClosed)).isOpen_compl
      obtain ⟨q, hqU, hqC⟩ := mem_closure_iff.1 hx U hU (by
        rw [e]
        rintro (⟨w, hw⟩ | ⟨w, hw, hw'⟩)
        · obtain ⟨y, hy, -⟩ := (hXG.2.2.1.2 _ _).1 hw.symm
          exact disjoint_left.1 (B.hom F).bordism.disjoint_range ⟨_, rfl⟩ ⟨_, hy.symm⟩
        · exact hw ⟨_, halfLineMk_zero_lt hε x, (hXG.2.1.1 hw').symm⟩)
      rcases hXG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · by_cases hw : w ∈ (B.hom F).bordism.inCollar '' {q | halfLineCoord q.1 < ε}
        · obtain ⟨p, hp, rfl⟩ := hw
          exact hqC (Or.inl ⟨_, Or.inl ⟨p, le_of_lt (α := ℝ) hp, rfl⟩, rfl⟩)
        · exact hqU (Or.inr ⟨w, hw, rfl⟩)
      · exact hqU (Or.inl ⟨w, rfl⟩)
    obtain ⟨Φ', hΦ', Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom (F ≫ P))
      (g := B.hom (Q ≫ G)) hπ hσ (ψ := E) E.toDiffeomorph.continuous (apply_inEnd E)
      (apply_outEnd E) hτ (continuous_projIcc (h := zero_le_one)) hrτ hκ hC
      (fun q hq => by
        rcases hXG.range_union.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · rw [σl, hE]
          refine (hmatch p (fun h => hq ?_) (fun h => hq ?_)).symm <;>
            obtain ⟨p', hp', rfl⟩ := h
          · exact Or.inl ⟨_, Or.inl ⟨p', le_of_lt (α := ℝ) hp', rfl⟩, rfl⟩
          · exact Or.inl ⟨_, Or.inr ⟨p', le_of_lt (α := ℝ) hp', rfl⟩, rfl⟩
        · exact absurd (Or.inr ⟨p, rfl⟩) hq)
      hon
      ⟨fun q => K.boundInl Q G (eQ (unitInterval.symm q.1, q.2)),
        fun q => inl' (cQ (unitInterval.symm q.1, q.2)),
        y₁c.comp (eQ.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)),
        fun p => by
          show K.boundInl Q G (eQ (unitInterval.symm 0, p)) = _
          rw [unitInterval.symm_zero, eQ1, xI, π₁, Function.comp_apply, rI]
          exact (ymeet _ _).2 ⟨Ψ p, rfl, rfl⟩,
        fun p => by
          show K.boundInl Q G (eQ (unitInterval.symm 1, p)) = _
          rw [unitInterval.symm_one, eQ0, yI],
        fun s x => by
          show K.boundInl Q G (eQ (unitInterval.symm s, _)) = _
          rw [eQS, yS],
        fun s x hx => absurd hx (hinEnd x),
        fun s x _ => by
          obtain ⟨d, hd⟩ := onκ (Sum.inl x) _ (Or.inr ⟨halfLineMk 0, rfl⟩)
            (Or.inr (Or.inr ⟨_, Or.inl ⟨(halfLineMk 0, φQ x), h0, rfl⟩, rfl⟩))
          obtain ⟨d', hd'⟩ := onκ (Sum.inl x) (inl' (cQ (unitInterval.symm s, x)))
            (Or.inl ⟨_, rfl⟩) (Or.inr (Or.inl ⟨_, rfl⟩))
          refine ⟨_, d, d', ?_, hd'⟩
          rw [show (B.hom (F ≫ P)).bordism.inEnd x = inl ((B.hom F).bordism.inEnd x) from
            B.cells.inCollar_comp F P _, σl]
          exact (congrArg inr' (kin _ x)).trans hd⟩
      (HasEndMove.of_fixed hσ hon (B.hom (Q ≫ G)).continuous_incl.1.2.2
        (fun p' => by
          obtain ⟨p, rfl⟩ := hΦ p'
          exact ((congrArg π (xO _)).trans (π₂ _)).trans
            ((congrArg (fun w : Icc (0 : ℝ) 1 × (B.obj b).bounding.carrier =>
              K.boundInr Q G ((B.hom G).boundaryIncl ((B.hom G).inclOut (Φ w.2))))
              ((congrArg eP.symm (eP1 p)).symm.trans (eP.symm_apply_apply (1, p)))).trans
                (yO _).symm))
        (Hom.inclOut_outEnd _))
    exact ⟨Φ', hΦ', Φ₁, fun p => by rw [← hE]; exact Φ₂ p, Φ₃⟩
  · -- the products collapse, `r'` on the rest
    obtain ⟨π, hπ, π₁, π₂⟩ := exists_boundingMap_of_isGluing hY
      (u := fun w => K.boundInl F P ((B.hom F).boundaryIncl ((B.hom F).inclIn (eQ.symm w).2)))
      (v := K.boundInl F P ∘ r')
      (x₁c.comp (hbF.2.comp (hbF.1.2.1.comp (continuous_snd.comp eQ.symm.continuous))))
      (x₁c.comp hr') fun p' => by
        obtain ⟨p, rfl⟩ := hΨ p'
        exact (congrArg (fun w : Icc (0 : ℝ) 1 × (B.obj a).bounding.carrier =>
            K.boundInl F P ((B.hom F).boundaryIncl ((B.hom F).inclIn w.2)))
          ((congrArg eQ.symm (eQ1 p)).symm.trans (eQ.symm_apply_apply (1, p)))).trans
            (congrArg (K.boundInl F P) (rI' p)).symm
    have πl : ∀ u x, π ((B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism
        (inl' (cQ (u, x))))) = (B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism
          (inl ((B.hom F).bordism.inEnd x))) := fun u x => by
      rw [yS, π₁, ← eQS, eQ.symm_apply_apply, xS]
      exact congrArg (fun w => K.boundInl F P ((B.hom F).boundaryIncl w))
        ((B.hom F).inclIn_outEnd x)
    have πr : ∀ p, π ((B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism (inr' (k p)))) =
        (B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism (inl p)) := fun p => by
      rw [yS', π₂, Function.comp_apply, rS', xS]
    have hval : ∀ q, ∃ q', π ((B.hom (Q ≫ G)).boundaryIncl ((B.hom (Q ≫ G)).inclBordism q)) =
        (B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism q') := fun q => by
      rcases hYG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨⟨u, x⟩, rfl⟩ := cQ.surjective w
        exact ⟨_, πl u x⟩
      · obtain ⟨p, rfl⟩ := hks w
        exact ⟨_, πr p⟩
    choose σ hσ using hval
    have hinj := (isClosedEmbedding_boundaryIncl_inclBordism (B.hom (F ≫ P))).injective
    have σl : ∀ u x, σ (inl' (cQ (u, x))) = inl ((B.hom F).bordism.inEnd x) :=
      fun u x => hinj ((hσ _).symm.trans (πl u x))
    have σr : ∀ p, σ (inr' (k p)) = inl p := fun p => hinj ((hσ _).symm.trans (πr p))
    have back : ∀ q w, E q = w → q = E.toDiffeomorph.symm w := fun q w h =>
      (E.toDiffeomorph.symm_apply_apply q).symm.trans (congrArg E.toDiffeomorph.symm h)
    let κ' := E.toDiffeomorph.symm ∘ κ
    have hκ' : IsEmbedding κ' := E.toDiffeomorph.symm.toHomeomorph.isEmbedding.comp hκ
    have two : ∀ z q w, Line z (E q) → q ∈ C → Line z w → w ∈ C' →
        ∃ d d', q = κ' (d, z) ∧ E.symm w = κ' (d', z) := fun z q w hq hqC hw hwC => by
      obtain ⟨d, hd⟩ := onκ z _ hq (Or.inl ⟨q, hqC, rfl⟩)
      obtain ⟨d', hd'⟩ := onκ z w hw (Or.inr hwC)
      exact ⟨d, d', back _ _ hd, congrArg E.toDiffeomorph.symm hd'⟩
    have hon : ∀ q ∈ C', ∃ z d d', σ q = κ' (d, z) ∧ E.symm q = κ' (d', z) := fun q hq => by
      have hq' := hq
      rcases hq with ⟨w, rfl⟩ | ⟨-, ⟨⟨t, x'⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩, rfl⟩
      · obtain ⟨⟨u, x⟩, rfl⟩ := cQ.surjective w
        obtain ⟨d, d', h₁, h₂⟩ := two (Sum.inl x) _ _ (lineIn (halfLineMk 0) x)
          (Or.inl ⟨_, Or.inl ⟨(halfLineMk 0, x), h0, rfl⟩, rfl⟩) (Or.inl ⟨u, rfl⟩) hq'
        exact ⟨_, d, d', (σl u x).trans h₁, h₂⟩
      · obtain ⟨x, rfl⟩ := hcQ.surjective_map x'
        rw [show σ _ = _ from (congrArg (σ ∘ inr') (kin t x).symm).trans (σr _)]
        exact ⟨Sum.inl x, two _ _ _ (lineIn t x) (Or.inl ⟨_, Or.inl ⟨(t, x), ht, rfl⟩, rfl⟩)
          (Or.inr ⟨t, rfl⟩) hq'⟩
      · obtain ⟨y, rfl⟩ := hcP.surjective_map z
        rw [show σ _ = _ from (congrArg (σ ∘ inr') (kout t y).symm).trans (σr _)]
        exact ⟨Sum.inr (φP y), two _ _ _ (lineOut t y)
          (Or.inl ⟨_, Or.inr ⟨(t, y), ht, rfl⟩, rfl⟩) ⟨t, rfl⟩ hq'⟩
    -- the outgoing end is inside `C'`
    have houtEnd : ∀ z, (B.hom (Q ≫ G)).bordism.outEnd z ∉ closure C'ᶜ := fun z hz => by
      have e : (B.hom (Q ≫ G)).bordism.outEnd z = inr' ((B.hom G).bordism.outEnd z) :=
        B.cells.outCollar_comp Q G _
      let U : Set (B.hom (Q ≫ G)).bordism.carrier := (range inl' ∪
        inr' '' ((B.hom G).bordism.outCollar '' {q | halfLineCoord q.1 < ε})ᶜ)ᶜ
      have hU : IsOpen U := ((isCompact_range hYG.1.1).isClosed.union
        (((((B.hom G).bordism.isOpenEmbedding_outCollar.isOpenMap _ (isOpen_lt
          (continuous_halfLineCoord.comp continuous_fst) continuous_const)).isClosed_compl
            ).isCompact.image hYG.1.2).isClosed)).isOpen_compl
      obtain ⟨q, hqU, hqC⟩ := mem_closure_iff.1 hz U hU (by
        rw [e]
        rintro (⟨w, hw⟩ | ⟨w, hw, hw'⟩)
        · obtain ⟨y, -, hy⟩ := (hYG.2.2.1.2 _ _).1 hw
          exact disjoint_left.1 (B.hom G).bordism.disjoint_range ⟨_, hy.symm⟩ ⟨_, rfl⟩
        · exact hw ⟨_, halfLineMk_zero_lt hε z, (hYG.2.1.2 hw').symm⟩)
      rcases hYG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact hqU (Or.inl ⟨w, rfl⟩)
      · by_cases hw : w ∈ (B.hom G).bordism.outCollar '' {q | halfLineCoord q.1 < ε}
        · obtain ⟨p, hp, rfl⟩ := hw
          exact hqC (Or.inr ⟨_, Or.inr ⟨p, le_of_lt (α := ℝ) hp, rfl⟩, rfl⟩)
        · exact hqU (Or.inr ⟨w, hw, rfl⟩)
    let Φh := hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦi, hΦ⟩)
    obtain ⟨Φ', hΦ', Φ₁, Φ₂, Φ₃⟩ := exists_boundingMap_of_lines (f := B.hom (Q ≫ G))
      (g := B.hom (F ≫ P)) hπ hσ (ψ := E.symm) E.symm.toDiffeomorph.continuous
      (apply_inEnd E.symm) (apply_outEnd E.symm) hτ (continuous_projIcc (h := zero_le_one)) hrτ
      hκ' hC'
      (fun q hq => by
        rcases hYG.range_union.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · exact absurd (Or.inl ⟨w, rfl⟩) hq
        · obtain ⟨p, rfl⟩ := hks w
          rw [σr]
          refine back _ _ ((hE _).trans (hmatch p (fun h => hq ?_) (fun h => hq ?_))) <;>
            obtain ⟨⟨t, x⟩, hp', rfl⟩ := h
          · exact Or.inr ⟨_, Or.inl ⟨(t, φQ x), le_of_lt (α := ℝ) hp', (kin t x).symm⟩, rfl⟩
          · exact Or.inr ⟨_, Or.inr ⟨(t, φP x), le_of_lt (α := ℝ) hp', (kout t x).symm⟩, rfl⟩)
      hon
      (HasEndMove.of_fixed hσ hon (B.hom (F ≫ P)).continuous_incl.1.2.1
        (fun p => by
          rw [yI, π₁, ← eQ0, eQ.symm_apply_apply, xI])
        (Hom.inclIn_outEnd _))
      ⟨fun q => K.boundInr F P (eP (q.1, Φh.symm q.2)),
        fun q => inr (cP (q.1, Function.surjInv hcP.surjective_map q.2)),
        x₂c.comp (eP.continuous.comp
          (continuous_fst.prodMk (Φh.symm.continuous.comp continuous_snd))),
        fun p' => by
          obtain ⟨p, rfl⟩ := hΦ p'
          exact (congrArg (fun w => K.boundInr F P (eP ((0 : Icc (0 : ℝ) 1), w)))
            (Φh.symm_apply_apply p)).trans ((congrArg (K.boundInr F P) (eP0 p)).trans
              (((xmeet _ _).2 ⟨p, rfl, rfl⟩).symm.trans
                (((congrArg π (yO _)).trans (π₂ _)).trans
                  (congrArg (K.boundInl F P) (rO' p))).symm)),
        fun p' => by
          obtain ⟨p, rfl⟩ := hΦ p'
          exact (congrArg (fun w => K.boundInr F P (eP ((1 : Icc (0 : ℝ) 1), w)))
            (Φh.symm_apply_apply p)).trans ((congrArg (K.boundInr F P) (eP1 p)).trans (xO _).symm),
        fun s z => by
          show K.boundInr F P (eP (s, Φh.symm ((B.obj b').bounding.outEnd z))) = _
          have e : Φh.symm ((B.obj b').bounding.outEnd z) =
              (B.obj b).bounding.outEnd (Function.surjInv hcP.surjective_map z) :=
            Φh.symm_apply_eq.2 ((hΦend _).trans
              (congrArg _ (Function.surjInv_eq hcP.surjective_map z))).symm
          rw [e, ePS, xS'],
        fun s z hz => absurd hz (houtEnd z),
        fun s z hz => by
          let y := Function.surjInv hcP.surjective_map z
          have hy : φP y = z := Function.surjInv_eq hcP.surjective_map z
          have e : (B.hom (Q ≫ G)).bordism.outEnd z = inr' ((B.hom G).bordism.outEnd z) :=
            B.cells.outCollar_comp Q G _
          have hσz : σ ((B.hom (Q ≫ G)).bordism.outEnd z) =
              inl ((B.hom F).bordism.outCollar (halfLineMk 0, y)) := by
            rw [e, ← σr]
            exact congrArg (σ ∘ inr') ((kout _ y).trans (by rw [hy]; rfl)).symm
          obtain ⟨d, -, hd, -⟩ := two (Sum.inr z) _ ((B.hom (Q ≫ G)).bordism.outEnd z)
            (hy ▸ lineOut (halfLineMk 0) y)
            (Or.inl ⟨_, Or.inr ⟨(halfLineMk 0, y), h0, rfl⟩, rfl⟩) ⟨halfLineMk 0, e⟩ hz
          obtain ⟨d', -, hd', -⟩ := two (Sum.inr z) (inr (cP (s, y)))
            ((B.hom (Q ≫ G)).bordism.outEnd z) (hy ▸ lineP s y) (Or.inr ⟨_, rfl⟩)
            ⟨halfLineMk 0, e⟩ hz
          exact ⟨_, d, d', hσz.trans hd, hd'⟩⟩
    refine ⟨Φ', hΦ', Φ₁, fun p => (Φ₂ _).trans ?_, Φ₃⟩
    rw [← hE]
    exact congrArg (fun q => (B.hom (F ≫ P)).boundaryIncl ((B.hom (F ≫ P)).inclBordism q))
      (E.toDiffeomorph.symm_apply_apply p)

end BordismPresentation.Signature

end
