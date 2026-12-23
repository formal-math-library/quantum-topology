import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxRows
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.GeneratorLift

/-!
# A cap below an exchange, on the colours beside the second pair

The cap at the first place of a row without the second of two pairs is given by the diagrams of
coloured strands of the longer row beside that pair: one ending in the colours of an arrangement
gives an element of the part at that arrangement, and all of it. The strands beside both boxes act
above by juxtaposition, and what is killed in the box gives zero.

## Main definitions

* `FloerLinks.Webster.CupFirst.tailColours`: the strands beside both boxes.
* `FloerLinks.Webster.CupFirst.leftColours`: the strands beside the second pair.
* `FloerLinks.Webster.CupFirst.columnClass`: the element of the cap of a diagram.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_columnClass_eq`: the part at an arrangement.
* `FloerLinks.Webster.CupFirst.columnClass_juxtapose_eq_zero`: what is killed in the box.
* `FloerLinks.Webster.CupFirst.op_smul_columnClass`: the strands beside both boxes.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redUnit_mul_toSeq redContent Triple extParams redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

/-- An identification of the renamed weight after renaming is renaming. -/
theorem weightCast_colourIso {J K : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum J}
    {E : Canon.CartanDatum K} {P : Canon.KLRParameters D k} {P' : Canon.KLRParameters E k}
    {f : K ↪ J} (hQ : ∀ a b, P'.Q a b = P.Q (f a) (f b)) {ν : K →₀ ℕ} {ν' ν'' : J →₀ ℕ}
    (e : ν' = ν'') (h : ν.mapDomain f = ν') (h' : ν.mapDomain f = ν'')
    (z : Canon.KLR.KLRAlgebra P' ν) :
    Canon.KLR.weightCast P e (colourIso hQ h z) = colourIso hQ h' z := by
  subst e
  exact Canon.KLR.weightCast_rfl _ _

section Colours

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ}
  {L : Fin (m + 2) → I → ℕ} {μr g : I →₀ ℕ}
  (hL : ∀ c, redValue L c = redValue lam (restColour (pairPlace m) c))

/-- The colours of the strands beside both boxes, in the longer row. -/
abbrev tailColour (m : ℕ) : ℕ ↪ ℕ :=
  (restColour (0 : Fin (m + 1))).trans (restColour (0 : Fin (m + 2 + 1)))

/-- The content of these strands. -/
theorem embedContent_tailColour (μr : I →₀ ℕ) :
    embedContent (tailColour m) μr m = pairsRest m μr := by
  rw [pairsRest, embedContent, embedContent, ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · _) (funext fun c => by rcases c with i | c <;> rfl)

include hL in
/-- Their labels, from a row without the second pair. -/
theorem redValue_tailColour (c : ℕ) :
    redValue (L ∘ gapSkip (0 : Fin (m + 1))) c = redValue lam (tailColour m c) := by
  rw [redValue_restColour (0 : Fin (m + 1)) L, hL,
    (restColour_pairPlace c).2]
  rfl

include hL in
/-- The labels of the box of such a row. -/
theorem redValue_boxColour_zero (c : ℕ) :
    redValue (boxLabels L (0 : Fin (m + 1))) c =
      redValue lam (boxColour (0 : Fin (m + 2 + 1)) c) := by
  rw [redValue_boxColour, hL, (restColour_pairPlace c).1]

variable (lam μr) in
/-- The diagrams of the strands beside both boxes, in the colours of the longer row. -/
def tailColours (T : Fin m → I → ℕ) (hT : ∀ c, redValue T c = redValue lam (tailColour m c)) :
    RedAlgebra P T μr ≃ₐ[k] Canon.KLR.KLRAlgebra (extParams P lam) (pairsRest m μr) :=
  (embedIso P μr hT).trans (Canon.KLR.weightCast _ (embedContent_tailColour μr))

variable (μr g) in
/-- The diagrams of a row without the second pair, in the colours of the longer row. -/
def leftColours : RedAlgebra P L (μr + g) ≃ₐ[k] Canon.KLR.KLRAlgebra (extParams P lam)
    (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr) :=
  (embedIso P (μr + g) hL).trans (Canon.KLR.weightCast _ (pairsRest_left μr g).symm)

/-- A box beside the others is carried part by part. -/
theorem leftColours_boxJoin (a : RedAlgebra P (boxLabels L (0 : Fin (m + 1))) g)
    (b : RedAlgebra P (L ∘ gapSkip (0 : Fin (m + 1))) μr) :
    leftColours P μr g hL (boxJoin 0 L P μr g (a ⊗ₜ b)) =
      Canon.KLR.juxtapose (extParams P lam) _ _
        (embedIso P g (redValue_boxColour_zero hL) a ⊗ₜ
          tailColours P lam μr _ (redValue_tailColour hL) b) := by
  have hb : ∀ c : I ⊕ ℕ, strandColour I (restColour (pairPlace m))
      (strandColour I (boxColour (0 : Fin (m + 1))) c) =
        strandColour I (boxColour (0 : Fin (m + 2 + 1))) c
    | .inl _ => rfl
    | .inr c => congrArg Sum.inr (restColour_pairPlace c).1
  have ht : ∀ c : I ⊕ ℕ, strandColour I (restColour (pairPlace m))
      (strandColour I (restColour (0 : Fin (m + 1))) c) = strandColour I (tailColour m) c
    | .inl _ => rfl
    | .inr c => congrArg Sum.inr (restColour_pairPlace c).2
  have hbox : (embedContent (boxColour (0 : Fin (m + 1))) g 2).mapDomain
      (strandColour I (restColour (pairPlace m))) =
        embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 := by
    rw [embedContent, embedContent, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _) (funext hb)
  have hrest : (embedContent (restColour (0 : Fin (m + 1))) μr m).mapDomain
      (strandColour I (restColour (pairPlace m))) = embedContent (tailColour m) μr m := by
    rw [embedContent, embedContent, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _) (funext ht)
  have hrest' := hrest.trans (embedContent_tailColour μr)
  have hsum := (Finsupp.mapDomain_add (f := strandColour I (restColour (pairPlace m)))).trans
    (congrArg₂ (· + ·) hbox hrest')
  have hQ := extParams_Q_rename P (restColour (pairPlace m)) hL
  rw [boxJoin_tmul]
  show Canon.KLR.weightCast (extParams P lam) (pairsRest_left μr g).symm
    (colourIso hQ rfl _) = _
  rw [colourIso_weightCast hQ (embedContent_add (0 : Fin (m + 1)) μr g) (pairsRest_left μr g) hsum,
    colourIso_juxtapose hQ hbox hrest' hsum, weightCast_trans]
  refine Eq.trans (Canon.KLR.weightCast_rfl (extParams P lam) _) (congrArg₂
    (fun x y => Canon.KLR.juxtapose (extParams P lam) _ _ (x ⊗ₜ y))
    (colourIso_embedIso_of_comp P hQ (redValue_boxColour (0 : Fin (m + 1)) L)
      (redValue_boxColour_zero hL) hb hbox a) ?_)
  refine Eq.trans ?_ (congrArg (Canon.KLR.weightCast (extParams P lam) (embedContent_tailColour μr))
    (colourIso_embedIso_of_comp P hQ (redValue_restColour (0 : Fin (m + 1)) L)
      (redValue_tailColour hL) ht hrest b))
  exact (weightCast_colourIso hQ (embedContent_tailColour μr) hrest hrest' _).symm

/-- An arrangement of the strands beside both boxes. -/
theorem tailColours_e (T : Fin m → I → ℕ) (hT : ∀ c, redValue T c = redValue lam (tailColour m c))
    (z : Triple μr m) (s : Canon.KLR.Seq (pairsRest m μr))
    (hs : s.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr z).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1))))) :
    tailColours P lam μr T hT (Canon.KLR.e _ z.toSeq) = Canon.KLR.e _ s := by
  refine ((congrArg (Canon.KLR.weightCast (extParams P lam) (embedContent_tailColour μr))
    (embedIso_e P μr hT z.toSeq)).trans (Canon.KLR.weightCast_e _ _ _)).trans ?_
  refine congrArg (Canon.KLR.e _) (Canon.KLR.Seq.ext (Eq.trans ?_ hs.symm))
  show z.toSeq.1.map _ = (z.toSeq.1.map _).map _
  rw [List.map_map]
  exact List.map_congr_left fun c _ => by rcases c with i | c <;> rfl

/-- An arrangement gives its column. -/
theorem leftColours_e (tr : Triple (μr + g) (m + 2)) :
    leftColours P μr g hL (Canon.KLR.e _ tr.toSeq) = Canon.KLR.e _ (pairColumnSeq tr) := by
  show Canon.KLR.weightCast (extParams P lam) _ (embedIso P _ hL _) = _
  rw [embedIso_e, Canon.KLR.weightCast_e]
  exact congrArg _ (Canon.KLR.Seq.ext rfl)

end Colours

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {L : Fin (m + 2) → I → ℕ}
  {μ : Multiset I} {μr g : I →₀ ℕ} (hμ : Finsupp.toMultiset μr = μ)
  (hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (m + 1)))
  (hQ : IsParameterPolynomials C Q)
  (hL : ∀ c, redValue L c = redValue lam (restColour (pairPlace m) c))

variable (D) in
/-- The element of the cap of a diagram of the strands beside the second pair. -/
def columnClass : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr) →+
      (capBimodule C Q D w L (0 : Fin (m + 1)) μ).carrier :=
  (capFrontClass C Q D w L μ).comp ((belowValue C Q w L hμ hg hQ).toAddMonoidHom.comp
    (leftColours hQ.toOther μr g hL).symm.toAlgHom.toLinearMap.toAddMonoidHom)

omit [Fintype I] in
/-- Its value. -/
theorem val_columnClass (r : RedAlgebra hQ.toOther L (μr + g)) :
    (columnClass D hμ hg hQ hL (leftColours hQ.toOther μr g hL r)).1 =
      frontClass C Q D w L μ (belowValue C Q w L hμ hg hQ r) := by
  show frontClass C Q D w L μ (belowValue C Q w L hμ hg hQ
    ((leftColours hQ.toOther μr g hL).symm _)) = _
  rw [AlgEquiv.symm_apply_apply]

omit [Fintype I] in
/-- The units of the two parts above keep it. -/
theorem columnClass_units_mul (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
    (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr)) :
    columnClass D hμ hg hQ hL (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        (embedIso hQ.toOther g (redValue_boxColour_zero hL) (redUnit hQ.toOther _ g) ⊗ₜ
          tailColours hQ.toOther lam μr _ (redValue_tailColour hL) (redUnit hQ.toOther _ μr)) *
            q) = columnClass D hμ hg hQ hL q := by
  obtain ⟨r, rfl⟩ := (leftColours hQ.toOther μr g hL).surjective q
  rw [← leftColours_boxJoin hQ.toOther hL, ← map_mul]
  refine Subtype.ext ?_
  rw [val_columnClass hμ hg hQ hL, val_columnClass hμ hg hQ hL]
  exact frontClass_boxJoin_redUnit_mul hμ hg hQ r

omit [Fintype I] in
/-- The unit of an arrangement below selects its column. -/
theorem idem_smul_columnClass (tr : Triple (μr + g) (m + 2))
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr)) :
    toBelow C Q w L 0 hμ hg hQ (Canon.StendhalAlgebra.e _ _ tr) •
        columnClass D hμ hg hQ hL q =
      columnClass D hμ hg hQ hL (q * Canon.KLR.e _ (pairColumnSeq tr)) := by
  obtain ⟨r, rfl⟩ := (leftColours hQ.toOther μr g hL).surjective q
  rw [← leftColours_e hQ.toOther hL, ← map_mul]
  refine (congrArg (_ • ·) (show columnClass D hμ hg hQ hL (leftColours hQ.toOther μr g hL r) =
    capFrontClass C Q D w L μ (belowValue C Q w L hμ hg hQ r) from
      Subtype.ext (val_columnClass hμ hg hQ hL r))).trans ?_
  refine (smul_capFrontClass _ _).trans (Subtype.ext ?_)
  rw [val_columnClass hμ hg hQ hL]
  refine congrArg (frontClass C Q D w L μ) ?_
  rw [belowValue_mul_e, toBelow_apply, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem,
    TensorProductAlgebra.flip_idem]

omit [Fintype I] in
/-- **The part at an arrangement.** -/
theorem exists_columnClass_eq (hmod : HasCapModules C Q D w L 0 μ)
    (tr : Triple (μr + g) (m + 2)) (x : (capBimodule C Q D w L (0 : Fin (m + 1)) μ).carrier)
    (hx : toBelow C Q w L 0 hμ hg hQ (Canon.StendhalAlgebra.e _ _ tr) • x = x) :
    ∃ r, columnClass D hμ hg hQ hL
      (Canon.KLR.concatUnit _ _ _ * r * Canon.KLR.e _ (pairColumnSeq tr)) = x := by
  obtain ⟨z, hz⟩ := frontClass_surjective (C := C) (D := D) (w := w) (lamPlus := L) hμ hg hQ hmod
    x.1
  obtain ⟨y, rfl⟩ := toBelow_surjective hμ hg hQ z
  obtain ⟨r, rfl⟩ := cornerValue_surjective y
  have hr : columnClass D hμ hg hQ hL (leftColours hQ.toOther μr g hL r) = x :=
    Subtype.ext ((val_columnClass hμ hg hQ hL r).trans hz)
  set U := Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
    (embedIso hQ.toOther g (redValue_boxColour_zero hL) (redUnit hQ.toOther _ g) ⊗ₜ
      tailColours hQ.toOther lam μr _ (redValue_tailColour hL) (redUnit hQ.toOther _ μr))
  refine ⟨U * leftColours hQ.toOther μr g hL r, ?_⟩
  rw [← mul_assoc (Canon.KLR.concatUnit _ _ _) U, Canon.KLR.concatUnit_mul_juxtapose, mul_assoc,
    columnClass_units_mul, ← idem_smul_columnClass, hr, hx]

omit [Fintype I] in
/-- **The strands beside both boxes act above.** -/
theorem op_smul_columnClass (b : RedAlgebra hQ.toOther (L ∘ gapSkip (0 : Fin (m + 1))) μr)
    (q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr)) :
    op (TensorProductAlgebra.flip Q _ (topValue Q L hμ hQ b)) • columnClass D hμ hg hQ hL q =
      columnClass D hμ hg hQ hL (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
        (1 ⊗ₜ tailColours hQ.toOther lam μr _ (redValue_tailColour hL)
          (redUnit hQ.toOther _ μr * b * redUnit hQ.toOther _ μr)) * q) := by
  obtain ⟨r, rfl⟩ := (leftColours hQ.toOther μr g hL).surjective q
  have h1 : ((1 : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))) =
      embedIso hQ.toOther g (redValue_boxColour_zero hL) 1 := (map_one _).symm
  rw [h1, ← leftColours_boxJoin hQ.toOther hL, ← map_mul]
  refine Subtype.ext ?_
  rw [val_columnClass hμ hg hQ hL]
  refine Eq.trans ?_ (frontClass_restTop_mul hμ hg hQ b r).symm
  show TensorProductAlgebra.flip Q _ (TensorProductAlgebra.flip Q _ (topValue Q L hμ hQ b)) •
    (show (cupBimodule C Q D w L (0 : Fin (m + 1)) μ).carrier from
      (columnClass D hμ hg hQ hL (leftColours hQ.toOther μr g hL r)).1) = _
  rw [TensorProductAlgebra.flip_flip, val_columnClass hμ hg hQ hL]
  rfl

variable (hgb : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))

omit [Fintype I] in
/-- **What is killed in the box gives zero**, below an arrangement. -/
theorem columnClass_juxtapose_eq_zero (hmod : HasCapModules C Q D w L 0 μ)
    {a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)}
    (ha : a ∈ cupBoxKilled C Q D w hgb hQ)
    (z : Triple μr m) (s : Canon.KLR.Seq (pairsRest m μr))
    (hs : s.1 = ((embedSeq (restColour (0 : Fin (m + 1))) μr z).1).map
      (strandColour I (restColour (0 : Fin (m + 2 + 1)))))
    (r : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr)) :
    columnClass D hμ hg hQ hL (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
      (a ⊗ₜ Canon.KLR.e _ s) * r) = 0 := by
  obtain ⟨x, hx, rfl⟩ := ha
  have hlab : ∀ c, redValue (boxLabels L (0 : Fin (m + 1))) c =
      redValue (boxLabels lam (0 : Fin (m + 2 + 1))) c := fun c => by
    rw [redValue_boxColour_zero hL, redValue_boxColour]
  have h₀ : lam (0 : Fin (m + 2 + 1)).castSucc = L (0 : Fin (m + 1)).castSucc :=
    (hlab 0).symm
  have h₁ : lam (0 : Fin (m + 2 + 1)).succ = L (0 : Fin (m + 1)).succ := (hlab 1).symm
  obtain ⟨x', hx', e⟩ := exists_mem_boxKilledColours_of_rows (D := D) hQ h₀ h₁ hgb hg
    (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)).toAlgHom
    (embedIso hQ.toOther g (redValue_boxColour_zero hL)).toAlgHom
    (fun s => by
      exact (embedIso_e hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) s).trans
        (embedIso_e hQ.toOther g (redValue_boxColour_zero hL) s).symm)
    (fun p => by
      exact (embedIso_x hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) p).trans
        (embedIso_x hQ.toOther g (redValue_boxColour_zero hL) p).symm)
    (fun p => by
      exact (embedIso_tau hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) p).trans
        (embedIso_tau hQ.toOther g (redValue_boxColour_zero hL) p).symm) hx
  have hse : Canon.KLR.e (extParams hQ.toOther lam) s =
      tailColours hQ.toOther lam μr _ (redValue_tailColour hL)
        (Canon.KLR.e (extParams hQ.toOther (L ∘ gapSkip (0 : Fin (m + 1)))) z.toSeq) := by
    rw [tailColours_e hQ.toOther _ (redValue_tailColour hL) z s hs]
  obtain ⟨r, rfl⟩ := (leftColours hQ.toOther μr g hL).surjective r
  rw [hse, show (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)).toLinearMap x
    = embedIso hQ.toOther g (redValue_boxColour_zero hL) x' from e,
    ← leftColours_boxJoin hQ.toOther hL, ← map_mul]
  refine Subtype.ext ?_
  rw [val_columnClass hμ hg hQ hL, ← sum_belowValue_mul_e, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  let φ := Canon.KLR.weightCast (extParams hQ.toOther L) (embedContent_add (0 : Fin (m + 1)) μr g)
  let s' : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (m + 1))) g 2 +
      embedContent (restColour (0 : Fin (m + 1))) μr m) :=
    ⟨S.toSeq.1, S.toSeq.2.trans (congrArg _ (embedContent_add (0 : Fin (m + 1)) μr g).symm)⟩
  let J := Canon.KLR.juxtapose (extParams hQ.toOther L) _ _
    (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 1)) L) x' ⊗ₜ
      embedIso hQ.toOther μr (redValue_restColour (0 : Fin (m + 1)) L)
        (Canon.KLR.e _ z.toSeq))
  have hJ : restTop L μr g hQ * J = J := by
    rw [restTop, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul,
      redUnit_mul_toSeq]
  have hφ : boxJoin 0 L hQ.toOther μr g (x' ⊗ₜ Canon.KLR.e _ z.toSeq) * r *
      Canon.KLR.e _ S.toSeq = φ (restTop L μr g hQ * (J * φ.symm r) * Canon.KLR.e _ s') := by
    rw [← mul_assoc, hJ, map_mul, map_mul, AlgEquiv.apply_symm_apply, boxJoin_tmul,
      show φ (Canon.KLR.e _ s') = Canon.KLR.e _ S.toSeq from Canon.KLR.weightCast_e _ _ _]
  rw [hφ]
  refine (frontClass_eq_zero_iff hμ hg hQ hmod (S := S) rfl (J * φ.symm r)).2 ?_
  rw [← mul_assoc, hJ]
  exact mul_mem_juxtaposeKilled _ _ (mul_mem_juxtaposeKilled _ _
    (juxtapose_mem_killed (Or.inl hx')) _) _

end FloerLinks.Webster.CupFirst

end
