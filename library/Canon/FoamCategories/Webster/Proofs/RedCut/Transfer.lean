/-
The cut quotient of a number of strands and the block of the triples.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.OrderLevel
import Canon.FoamCategories.Webster.Proofs.RedStrip.Block

/-!
# The block of the triples in the cut quotient

With the colours `I ⊕ Fin l` the diagrams modulo the cut ideal have a central idempotent for the
content of the triples, and it cuts out the KLR algebra of the extended datum modulo red dots and
black first colours. The idempotent of an order of the red colours goes to that of the lists with
the red colours in this order.

## Main definitions

* `FloerLinks.Webster.RedCut.cutValue`: the map into the cut quotient.
* `FloerLinks.Webster.RedCut.cutProj`: the map back onto the block.
* `FloerLinks.Webster.RedCut.orderCornerEquiv`: the corner of an order is `T^lam`.

## Main statements

* `FloerLinks.Webster.RedCut.cutValue_eq_zero_iff`: the kernel.
* `FloerLinks.Webster.RedCut.cutValue_orderUnit`: the idempotents of the orders.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedCut

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit extParams redContent
  finColour finContent finP finRelabel mapDomain_finContent orderedLists)
open Canon.KLR.SizeAlgebra
open Canon.KLR (SizeAlgebra SizeWeight seqEquiv)
open RedKLR RedStrip
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {l : ℕ} [Fintype I] {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) (lam : Fin l → I → ℕ) {μ : I →₀ ℕ} {n : ℕ}
  (h : Canon.KLR.size μ + l = n)

/-- The algebra of the content of the triples among those on `n` strands, modulo the cut ideal,
as an additive map. -/
def weightValue : RedAlgebra P lam μ →ₗ[k] CutAlgebra (finP P lam) (redColours I l) n :=
  (Ideal.Quotient.mkₐ k (cutIdeal (finP P lam) (redColours I l) n)).toLinearMap ∘ₗ
    LinearMap.single k (fun ν : SizeWeight (I ⊕ Fin l) n =>
      Canon.KLR.KLRAlgebra (finP P lam) ν.1) (finContent μ h) ∘ₗ
      (finRelabel P lam μ h).symm.toLinearMap

variable {P lam}

omit [Fintype I] in
/-- The relabelling of a red dot. -/
theorem finRelabel_redDots (m : Fin l) :
    finRelabel P lam μ h (redDots (finP P lam) n (Sum.inr m) (finContent μ h)) =
      Canon.Stendhal.redDot P lam μ m := by
  rw [← redDots_apply_finContent (P := P) h lam m, Canon.Stendhal.finRelabel_redDots h m]

variable (P lam)

/-- Everything on the weight of the triples, read in the block. -/
def weightProj : SizeAlgebra (finP P lam) n →ₐ[k] CutBlock P lam μ :=
  (blockMap P lam μ).comp <| (redQuotientMap P lam μ).comp <|
    (finRelabel P lam μ h).toAlgHom.comp
      (Pi.evalAlgHom k (fun ν : SizeWeight (I ⊕ Fin l) n =>
        Canon.KLR.KLRAlgebra (finP P lam) ν.1) (finContent μ h))

variable {P lam}

/-- The cut ideal is killed. -/
theorem weightProj_eq_zero {r : SizeAlgebra (finP P lam) n}
    (hr : r ∈ cutIdeal (finP P lam) (redColours I l) n) : weightProj P lam h r = 0 := by
  refine cutIdeal_induction (motive := fun r => weightProj P lam h r = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) (fun u g hg s => ?_) hr
  suffices hg' : weightProj P lam h g = 0 by rw [map_mul, map_mul, hg', mul_zero, zero_mul]
  rcases hg with rfl | ⟨_, ⟨m, rfl⟩, rfl⟩
  swap
  · show blockMap P lam μ (redQuotientMap P lam μ (finRelabel P lam μ h
      (redDots (finP P lam) n (Sum.inr m) (finContent μ h)))) = 0
    rw [finRelabel_redDots h,
      show redQuotientMap P lam μ (Canon.Stendhal.redDot P lam μ m) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨m, rfl⟩), map_zero]
  show blockMap P lam μ (redQuotientMap P lam μ (finRelabel P lam μ h
    (bottom (finP P lam) (cutPoly k (redColours I l)) (finContent μ h)))) = 0
  simp only [bottom, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [colour, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [apply_ite (finRelabel P lam μ h), map_zero, finRelabel, Canon.KLR.relabel_e]
  split_ifs with hs
  swap
  · simp
  obtain ⟨L, hL⟩ : ∃ L, s.1 = c :: L := by
    rcases hsl : s.1 with _ | ⟨d, L⟩ <;> simp [hsl] at hs
    exact ⟨L, by rw [hs]⟩
  have hf : (seqEquiv (finColour I l) (mapDomain_finContent μ h) s).1 =
      finColour I l c :: L.map (finColour I l) := by
    rw [Canon.KLR.seqEquiv_val, hL, List.map_cons]
  rw [← map_mul, ← map_mul]
  rcases c with j | m
  · refine blockMap_eq_zero.2 ⟨_, ?_, rfl⟩
    exact Submodule.subset_span ⟨_, 1, _, j, _, hf, (mul_one _).symm⟩
  · have he : Polynomial.aeval (X (finP P lam) 0) (cutPoly k (redColours I l) (Sum.inr m))
        (finContent μ h) = Canon.KLR.x (finP P lam) (finContent (ℓ := l) μ h).1 0 := by
      simp [cutPoly]
      rfl
    rw [he, Canon.KLR.relabel_x, show redQuotientMap P lam μ _ = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Canon.Stendhal.x_zero_mul_e_mem_redIdeal hf), map_zero]

variable (P lam)

/-- **The cut quotient onto the block of the triples.** -/
def cutProj : CutAlgebra (finP P lam) (redColours I l) n →ₐ[k] CutBlock P lam μ :=
  Ideal.Quotient.liftₐ (cutIdeal (finP P lam) (redColours I l) n) (weightProj P lam h)
    fun _ => weightProj_eq_zero h

/-- Red dots go to the cut ideal. -/
theorem redIdeal_le_ker_weightValue :
    (redIdeal P lam μ).restrictScalars k ≤ LinearMap.ker (weightValue P lam h) := by
  intro y hy
  change y ∈ Ideal.span (Set.range fun m : Fin l => Canon.Stendhal.redDot P lam μ m) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    refine LinearMap.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    show (Pi.single (finContent μ h) ((finRelabel P lam μ h).symm
      (Canon.Stendhal.redDot P lam μ m)) : SizeAlgebra (finP P lam) n) ∈ _
    rw [← finRelabel_redDots h, AlgEquiv.symm_apply_apply,
      show (Pi.single (finContent μ h) (redDots (finP P lam) n (Sum.inr m) (finContent μ h)) :
          SizeAlgebra (finP P lam) n) =
        redDots (finP P lam) n (Sum.inr m) * Pi.single (finContent μ h) 1 by
          funext ν; rcases eq_or_ne ν (finContent μ h) with rfl | hne <;> simp [*]]
    exact Ideal.mul_mem_right _ _
      (mem_cutIdeal_of_generator (Set.mem_insert_of_mem _ ⟨_, ⟨m, rfl⟩, rfl⟩))
  | zero => exact zero_mem _
  | add a b ha hb iha ihb => exact add_mem iha ihb
  | smul c a ha iha =>
    refine LinearMap.mem_ker.2 ?_
    show Ideal.Quotient.mk _ (Pi.single (finContent μ h) ((finRelabel P lam μ h).symm (c * a)) :
      SizeAlgebra (finP P lam) n) = 0
    rw [map_mul, Pi.single_mul, map_mul,
      show Ideal.Quotient.mk _ (Pi.single (finContent μ h) ((finRelabel P lam μ h).symm a) :
        SizeAlgebra (finP P lam) n) = 0 from
        LinearMap.mem_ker.1 iha, mul_zero]

/-- **The block of the triples into the cut quotient**, modulo red dots. -/
def cutValue : (RedAlgebra P lam μ ⧸ redIdeal P lam μ) →ₗ[k]
    CutAlgebra (finP P lam) (redColours I l) n :=
  ((redIdeal P lam μ).restrictScalars k).liftQ (weightValue P lam h)
    (redIdeal_le_ker_weightValue P lam h)

variable {P lam}

/-- The value on a class. -/
theorem cutValue_mk (r : RedAlgebra P lam μ) :
    cutValue P lam h (redQuotientMap P lam μ r) = cutMap (finP P lam) (redColours I l) n
      (Pi.single (finContent μ h) ((finRelabel P lam μ h).symm r)) :=
  rfl

/-- The map is multiplicative. -/
theorem cutValue_mul (y z : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    cutValue P lam h (y * z) = cutValue P lam h y * cutValue P lam h z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) z
  show cutValue P lam h (redQuotientMap P lam μ y * redQuotientMap P lam μ z) = _
  rw [← map_mul, cutValue_mk, map_mul, Pi.single_mul, map_mul]
  rfl

/-- Back in the block it is the class. -/
theorem cutProj_cutValue (y : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    cutProj P lam h (cutValue P lam h y) = blockMap P lam μ y := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (redIdeal P lam μ) y
  show weightProj P lam h (Pi.single (finContent μ h) ((finRelabel P lam μ h).symm r)) = _
  show blockMap P lam μ (redQuotientMap P lam μ (finRelabel P lam μ h
    ((Pi.single (finContent μ h) ((finRelabel P lam μ h).symm r) : SizeAlgebra (finP P lam) n)
      (finContent μ h)))) = _
  rw [Pi.single_eq_same, AlgEquiv.apply_symm_apply]

/-- The image of `1` is central. -/
theorem commute_cutValue_one (z : CutAlgebra (finP P lam) (redColours I l) n) :
    Commute (cutValue P lam h 1) z := by
  obtain ⟨r, rfl⟩ := cutMap_surjective z
  rw [← map_one (redQuotientMap P lam μ), cutValue_mk, map_one, commute_iff_eq, ← map_mul,
    ← map_mul]
  congr 1
  funext ν
  rcases eq_or_ne ν (finContent μ h) with rfl | hne <;> simp [*]

/-- The image is the part cut out by that of `1`. -/
theorem cutValue_cutProj (z : CutAlgebra (finP P lam) (redColours I l) n) :
    ∀ y, blockMap P lam μ y = cutProj P lam h z →
      cutValue P lam h y = cutValue P lam h 1 * z := by
  have key : ∀ y, y ∈ blackFirstImage P lam μ → cutValue P lam h y = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, f, j, L, hf, rfl⟩ := hy
      obtain ⟨t, rfl⟩ := (seqEquiv (finColour I l) (mapDomain_finContent μ h)).surjective f
      rw [map_mul (redQuotientMap P lam μ), map_mul (redQuotientMap P lam μ), cutValue_mul,
        cutValue_mul]
      suffices he : cutValue P lam h (redQuotientMap P lam μ (Canon.KLR.e (extParams P lam)
          (seqEquiv (finColour I l) (mapDomain_finContent μ h) t))) = 0 by
        rw [he, mul_zero, zero_mul]
      rw [cutValue_mk, show (finRelabel P lam μ h).symm _ = Canon.KLR.e (finP P lam) t from
        (AlgEquiv.symm_apply_eq _).2 (Canon.KLR.relabel_e _ _ _ t).symm, cutMap_eq_zero]
      obtain ⟨c, L', hL', hc, -⟩ :=
        List.map_eq_cons_iff.1 ((Canon.KLR.seqEquiv_val _ _ t).symm.trans hf)
      obtain rfl : c = Sum.inl j :=
        (finColour I l).injective (hc.trans (show Sum.inl j = finColour I l (Sum.inl j) from rfl))
      rw [show (Pi.single (finContent μ h) (Canon.KLR.e (finP P lam) t) :
          SizeAlgebra (finP P lam) n) = bottom (finP P lam) (cutPoly k (redColours I l)) *
            Pi.single (finContent μ h) (Canon.KLR.e (finP P lam) t) by
        funext ν
        rcases eq_or_ne ν (finContent μ h) with rfl | hne
        · simp only [Pi.mul_apply, Pi.single_eq_same, bottom, Finset.sum_apply, Finset.sum_mul]
          rw [Finset.sum_eq_single (Sum.inl j)]
          · rw [mul_assoc, colour_mul_e, if_pos (by rw [hL']; rfl)]
            simp [cutPoly]
          · intro c _ hc
            rw [mul_assoc, colour_mul_e, if_neg, mul_zero]
            rw [hL']
            simpa using Ne.symm hc
          · simp
        · simp [hne]]
      exact Ideal.mul_mem_right _ _ (mem_cutIdeal_of_generator (Set.mem_insert _ _))
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | smul c p _ hp => rw [map_smul, map_smul, hp, smul_zero]
  intro y hy
  obtain ⟨r, rfl⟩ := cutMap_surjective z
  let r₀ := finRelabel P lam μ h (r (finContent μ h))
  have h0 : cutValue P lam h (redQuotientMap P lam μ r₀) =
      cutValue P lam h 1 * cutMap (finP P lam) (redColours I l) n r := by
    rw [← map_one (redQuotientMap P lam μ), cutValue_mk, cutValue_mk, map_one,
      AlgEquiv.symm_apply_apply, ← map_mul]
    congr 1
    funext ν
    rcases eq_or_ne ν (finContent μ h) with rfl | hne <;> simp [*]
  rw [← h0, ← sub_eq_zero, ← map_sub]
  refine key _ (blockMap_eq_zero.1 ?_)
  rw [map_sub, hy]
  exact sub_self _

/-- **The kernel**: what begins with a black colour. -/
theorem cutValue_eq_zero_iff {y : RedAlgebra P lam μ ⧸ redIdeal P lam μ} :
    cutValue P lam h y = 0 ↔ y ∈ blackFirstImage P lam μ := by
  refine ⟨fun h0 => blockMap_eq_zero.1 ?_, fun hy => ?_⟩
  · rw [← cutProj_cutValue h, h0, map_zero]
  · rw [cutValue_cutProj h 0 y (by rw [map_zero]; exact blockMap_eq_zero.2 hy), mul_zero]

/-- **The image**: the part cut out by that of `1`. -/
theorem exists_cutValue_eq (z : CutAlgebra (finP P lam) (redColours I l) n) :
    ∃ y, cutValue P lam h y = cutValue P lam h 1 * z := by
  obtain ⟨y, hy⟩ := blockMap_surjective (cutProj P lam h z)
  exact ⟨y, cutValue_cutProj h z y hy⟩

variable (w : Equiv.Perm (Fin l))

omit [Fintype I] in
/-- A list has the red colours in the order of `w` when it comes from a triple read in it. -/
theorem exists_orderSeq_eq_iff (s : Canon.KLR.Seq (finContent μ h).1) :
    (∃ z : Triple μ l,
        orderSeq μ w z = seqEquiv (finColour I l) (mapDomain_finContent μ h) s) ↔
      s.1 ∈ orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding) := by
  obtain ⟨f, hf⟩ := (Canon.KLR.seqMap_bijective (orderColour I w)
    (mapDomain_redContent μ w)).2 (seqEquiv (finColour I l) (mapDomain_finContent μ h) s)
  obtain ⟨t, rfl⟩ := (seqEquiv (finColour I l) (mapDomain_finContent μ h)).surjective f
  have hst : s.1 = t.1.map (Sum.map id ⇑w⁻¹) := by
    refine List.map_injective_iff.2 (finColour I l).injective ?_
    rw [← Canon.KLR.seqEquiv_val _ (mapDomain_finContent μ h), ← hf]
    show (t.1.map (finColour I l)).map _ = _
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    rcases c with c | c
    · rfl
    · exact congrArg Sum.inr (labelPerm_val w c)
  rw [← hf]
  have hz : (∃ z : Triple μ l, orderSeq μ w z = Canon.KLR.seqMap (orderColour I w)
      (mapDomain_redContent μ w) (seqEquiv (finColour I l) (mapDomain_finContent μ h) t)) ↔
      ∃ z : Triple μ l, z.toSeq = seqEquiv (finColour I l) (mapDomain_finContent μ h) t :=
    exists_congr fun z => (Canon.KLR.seqMap_bijective _ _).1.eq_iff
  rw [hz, Canon.Stendhal.exists_toSeq_eq_iff h t, hst, show (Sum.map id ⇑w⁻¹ :
    I ⊕ Fin l → I ⊕ Fin l) = ⇑(orderColours I (w⁻¹).toEmbedding) from rfl]
  exact (map_mem_orderLists_iff t.1).symm

omit [Fintype I] in
/-- The idempotent of the lists in the order of `w` is that of the triples read in it. -/
theorem finRelabel_orderIdem :
    finRelabel P lam μ h (cornerIdem (finP P lam) n
      (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding)) (finContent μ h)) =
      ∑ z : Triple μ l, Canon.KLR.e (extParams P lam) (orderSeq μ w z) := by
  rw [cornerIdem, map_sum]
  refine (Finset.sum_bij_ne_zero (fun z _ _ =>
    (seqEquiv (finColour I l) (mapDomain_finContent μ h)).symm (orderSeq μ w z))
    (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ e => orderSeq_injective μ w ((Equiv.symm _).injective e))
    (fun s _ hs => ?_) fun z _ _ => ?_).symm
  · split_ifs at hs with hO
    · obtain ⟨z, hz⟩ := (exists_orderSeq_eq_iff h w s).2 hO
      exact ⟨z, Finset.mem_univ _, by simpa [finRelabel, hz] using hs, by simp [hz]⟩
    · simp at hs
  · rw [if_pos ((exists_orderSeq_eq_iff h w _).1 ⟨z, (Equiv.apply_symm_apply _ _).symm⟩),
      finRelabel, Canon.KLR.relabel_e, Equiv.apply_symm_apply]

/-- **The idempotent of an order.** -/
theorem cutValue_orderUnit :
    cutValue P lam h (orderUnit P lam μ w) =
      cutMap (finP P lam) (redColours I l) n
        (cornerIdem (finP P lam) n
          (orderLists (redColours I l) (orderList (I := I) (w⁻¹).toEmbedding))) *
        cutValue P lam h 1 := by
  rw [← map_one (redQuotientMap P lam μ), orderUnit, cutValue_mk, cutValue_mk, map_one,
    ← finRelabel_orderIdem h w, AlgEquiv.symm_apply_apply, ← map_mul]
  congr 1
  funext ν
  rcases eq_or_ne ν (finContent μ h) with rfl | hne <;> simp [*]

/-! ### The corner of an order -/

variable (P lam) in
/-- The block of the triples into the cut quotient. -/
def blockValue : CutBlock P lam μ →ₗ[k] CutAlgebra (finP P lam) (redColours I l) n :=
  ((blackFirstIdeal P lam μ).restrictScalars k).liftQ (cutValue P lam h) fun _ hy =>
    LinearMap.mem_ker.2 ((cutValue_eq_zero_iff h).2 (mem_blackFirstIdeal.1 hy))

/-- The value on a class. -/
theorem blockValue_blockMap (y : RedAlgebra P lam μ ⧸ redIdeal P lam μ) :
    blockValue P lam h (blockMap P lam μ y) = cutValue P lam h y := rfl

/-- The map is multiplicative. -/
theorem blockValue_mul (a b : CutBlock P lam μ) :
    blockValue P lam h (a * b) = blockValue P lam h a * blockValue P lam h b := by
  obtain ⟨a, rfl⟩ := blockMap_surjective a
  obtain ⟨b, rfl⟩ := blockMap_surjective b
  rw [← map_mul]
  exact cutValue_mul h a b

/-- It is a section of the projection. -/
theorem cutProj_blockValue (a : CutBlock P lam μ) :
    cutProj P lam h (blockValue P lam h a) = a := by
  obtain ⟨a, rfl⟩ := blockMap_surjective a
  exact cutProj_cutValue h a

/-- After the projection it cuts out the weight of the triples. -/
theorem blockValue_cutProj (z : CutAlgebra (finP P lam) (redColours I l) n) :
    blockValue P lam h (cutProj P lam h z) = cutValue P lam h 1 * z := by
  obtain ⟨y, hy⟩ := blockMap_surjective (cutProj P lam h z)
  rw [← hy, blockValue_blockMap]
  exact cutValue_cutProj h z y hy

variable (P lam) in
/-- The idempotent of an order in the cut quotient. -/
theorem isIdempotentElem_cutValue_orderUnit :
    IsIdempotentElem (cutValue P lam h (orderUnit P lam μ w)) := by
  rw [IsIdempotentElem, ← cutValue_mul, orderUnit_mul_orderUnit]

variable (P lam) in
/-- The corner of an order in the block is that in the cut quotient. -/
def blockToCut : (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w).Corner ≃+*
    (isIdempotentElem_cutValue_orderUnit P lam h w).Corner where
  toFun c := IsIdempotentElem.Corner.mk' _ (blockValue P lam h c.val)
  invFun c := IsIdempotentElem.Corner.mk' _ (cutProj P lam h c.val)
  left_inv c := IsIdempotentElem.Corner.val_injective <| by
    simp only [IsIdempotentElem.Corner.val_mk', map_mul, cutProj_blockValue, cutProj_cutValue]
    show blockUnit P lam μ w * (blockUnit P lam μ w * c.val * blockUnit P lam μ w) *
      blockUnit P lam μ w = c.val
    rw [IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self,
      IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]
  right_inv c := IsIdempotentElem.Corner.val_injective <| by
    simp only [IsIdempotentElem.Corner.val_mk']
    rw [show blockUnit P lam μ w = cutProj P lam h (cutValue P lam h (orderUnit P lam μ w)) from
        (cutProj_cutValue h _).symm, ← map_mul, ← map_mul, IsIdempotentElem.Corner.mul_val,
      IsIdempotentElem.Corner.val_mul_self, blockValue_cutProj, ← mul_assoc, ← cutValue_mul,
      mul_one, IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]
  map_mul' c d := IsIdempotentElem.Corner.val_injective <| by
    show blockValue P lam h (blockUnit P lam μ w) * blockValue P lam h (c.val * d.val) *
        blockValue P lam h (blockUnit P lam μ w) =
      blockValue P lam h (blockUnit P lam μ w) * blockValue P lam h c.val *
        blockValue P lam h (blockUnit P lam μ w) *
        (blockValue P lam h (blockUnit P lam μ w) * blockValue P lam h d.val *
          blockValue P lam h (blockUnit P lam μ w))
    simp only [← blockValue_mul]
    rw [IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self,
      IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self, ← mul_assoc,
      IsIdempotentElem.Corner.mul_val, mul_assoc, IsIdempotentElem.Corner.val_mul_self]
  map_add' c d := IsIdempotentElem.Corner.val_injective <| by
    simp [mul_add, add_mul]

/-- The value of the corner isomorphism. -/
theorem val_blockToCut
    (c : (isIdempotentElem_blockUnit (P := P) (lam := lam) (μ := μ) w).Corner) :
    (blockToCut P lam h w c).val = blockValue P lam h c.val := by
  show cutValue P lam h _ * blockValue P lam h c.val * cutValue P lam h _ = _
  rw [← blockValue_blockMap, ← blockValue_mul, ← blockValue_mul, ← blockUnit,
    IsIdempotentElem.Corner.mul_val, IsIdempotentElem.Corner.val_mul_self]

section Algebra

variable {C : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ : KLR.IsParameterPolynomials C Q) {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν)

variable (lam) in
/-- **`T^lam` of the labels in an order is the corner of the order.** -/
def orderCornerEquiv : KLR.TensorProductAlgebra Q (lam ∘ ⇑w⁻¹) ν ≃+*
    (isIdempotentElem_cutValue_orderUnit hQ.toOther lam h w).Corner :=
  (KLR.TensorProductAlgebra.otherEquiv hQ (lam ∘ ⇑w⁻¹) hν).toRingEquiv.trans
    ((blockCornerEquiv hQ.toOther lam μ w).toRingEquiv.trans (blockToCut hQ.toOther lam h w))

/-- The value on the class of a diagram. -/
theorem val_orderCornerEquiv_mk (a : KLR.StendhalAlgebra Q (lam ∘ ⇑w⁻¹) ν) :
    (orderCornerEquiv lam h w hQ hν (KLR.TensorProductAlgebra.mk Q _ a)).val =
      cutValue hQ.toOther lam h (orderEmbedding hQ.toOther lam μ w
        (KLR.StendhalAlgebra.toOther hQ (lam ∘ ⇑w⁻¹) hν a)) := by
  show (blockToCut hQ.toOther lam h w (blockCornerEquiv hQ.toOther lam μ w
    (KLR.TensorProductAlgebra.otherEquiv hQ (lam ∘ ⇑w⁻¹) hν
      (KLR.TensorProductAlgebra.mk Q _ a)))).val = _
  rw [val_blockToCut, show KLR.TensorProductAlgebra.otherEquiv hQ (lam ∘ ⇑w⁻¹) hν
      (KLR.TensorProductAlgebra.mk Q _ a) = _ from KLR.TensorProductAlgebra.toOther_mk hQ hν a,
    val_blockCornerEquiv, blockValue_blockMap]

end Algebra

end FloerLinks.Webster.RedCut

end
