import Canon.CobordismSingularities.Structured.Proofs.Collar.FrameWalls
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily
import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords

/-!
# The doubles of the strata of links over compact sets of classes

The double of a stratum of a link is the manifold of the double of any frame of the class.  Over
a compact set of classes, within one width a radial coordinate of a point may be moved, and a
point on a corner is a wall point over its projection to the deeper stratum.

## Main results

* `exists_linkDoubleSet_eq`: the double is the manifold of any frame.
* `HasBandedLinks.exists_bound`: the coordinates of the doubles.
* `exists_linkWidth`: the bands and the corners.
-/

open Set Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsWalls IsLinkData
  IsLinkDouble IsLinkFamily IsOver boxComb boxFrame withRadial)
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- A point of a link lies in the double. -/
theorem mem_linkDoubleSet_of_mem {j : Fin (k + 1)} {f : X.Frame (Fin.last k).succ} {e : ℕ → ℝ}
    (hX : IsLinkData X) {r} (h : (e, r) ∈ X.link (Fin.last k) f j) :
    e ∈ linkDoubleSet X j (Quotient.mk _ f) := by
  refine mem_linkDoubleSet_mk.2 ⟨r, ?_⟩
  convert h using 2
  funext p
  simp only [fold]
  split_ifs with hp
  exacts [abs_of_nonneg (hX.nonneg h hp), rfl]

/-- The double of a stratum of a link is the compact manifold of its double. -/
theorem exists_linkDoubleSet_eq (hX : IsLinkData X) (f : X.Frame (Fin.last k).succ)
    (j : Fin (k + 1)) :
    ∃ (R : ℕ) (M : Set (Fin R → ℝ)), IsLinkDouble X (Fin.last k) f j M ∧
      linkDoubleSet X j (Quotient.mk _ f) = extendZero R '' M := by
  obtain ⟨R, M, hM⟩ := hX.exists_double (Fin.last k) f j
  refine ⟨R, M, hM, Set.ext fun e ↦ ⟨fun he ↦ ?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ := mem_linkDoubleSet_mk.1 he
    obtain ⟨x, hx, -, he'⟩ := (hM.exists_link_iff _).1 ⟨r, hr⟩
    have hpt : ∀ p : ℕ, fold (k - j) e p = extendZero R x p := fun p ↦ (congrFun he' p).symm
    have hext : extendZero R (fun p ↦ e p) = e := funext fun p ↦ by
      by_cases hp : p < R
      · simp [extendZero, hp]
      · have := hpt p
        simp only [fold, extendZero, dif_neg hp] at this ⊢
        split_ifs at this
        exacts [(abs_eq_zero.1 this).symm, this.symm]
    refine ⟨fun p ↦ e p, induction_sign (P := (· ∈ M))
      (fun z hz p hp ↦ hM.symmetric z hz p hp) hx ?_, hext⟩
    rw [hext, he']
    funext p
    simp only [fold, Fin.val_last]
    split_ifs <;> simp
  · rintro ⟨x, hx, rfl⟩
    refine mem_linkDoubleSet_mk.2 ((hM.exists_link_iff _).2
      ⟨fun p ↦ fold (k - j) (extendZero R x) p,
        induction_sign (P := (· ∈ M)) (fun z hz p hp ↦ hM.symmetric z hz p hp) hx ?_,
        fun p hp ↦ ?_, funext fun p ↦ ?_⟩)
    · funext p
      by_cases hp : p < R <;> simp +contextual [fold, extendZero, hp]
    · simp [fold, extendZero, show (p : ℕ) < k - j from hp]
    · by_cases hp : p < R <;> simp [fold, extendZero, hp]

/-- Over a compact set of classes the doubles lie in the coordinates of their strata and in
finitely many. -/
theorem HasBandedLinks.exists_bound (hB : HasBandedLinks X) {L : Set (FrameClass X)}
    (hL : IsCompact L) :
    ∃ M, k ≤ M ∧ ∀ b ∈ L, ∀ j, ∀ e ∈ linkDoubleSet X j b,
      (∀ q, M ≤ q → e q = 0) ∧ ∀ q, q ∉ stratumCoords k (j : ℕ) → e q = 0 := by
  obtain ⟨M, hk, hM, -⟩ := hB.banded L hL
  exact ⟨M, hk, fun b hb j e he ↦ ⟨hM b hb j e he, fun q hq ↦ hB.apply_eq_zero he hq⟩⟩

/-- The walls over one point of a link of a combination of the vectors of a point over it. -/
theorem exists_wall_of_mem_span {P Q : Type} {i c : ℕ} {β : Structured.Excision.Rep P n i}
    {e : ℕ → ℝ} {r r' : Structured.Excision.Rep Q n c} {p : ℕ → ℝ}
    (hadd : ∀ U U' V V', ((e, U), (p, V)) ∈ β.walls c → ((e, U'), (p, V')) ∈ β.walls c →
      ((e, U + U'), (p, V + V')) ∈ β.walls c)
    (hsmul : ∀ U V (b : ℝ), ((e, U), (p, V)) ∈ β.walls c →
      ((e, b • U), (p, b • V)) ∈ β.walls c)
    (hover : IsOver β e r p r') {U : Ambient n} (hU : U ∈ Submodule.span ℝ (range r'.vec)) :
    ∃ U' V, ((e, U'), (p, V)) ∈ β.walls c ∧ U = (V, 0) + boxComb i β.vec U'.2 := by
  have hbox : ∀ (x y : Fin n → ℝ),
      boxComb i β.vec (x + y) = boxComb i β.vec x + boxComb i β.vec y := fun x y ↦ by
    simp [boxComb, add_smul, Finset.sum_add_distrib]
  induction hU using Submodule.span_induction with
  | mem U hU =>
    obtain ⟨d, rfl⟩ := hU
    obtain ⟨V, hV, he⟩ := hover.vec d
    exact ⟨_, V, hV, he⟩
  | zero => exact ⟨0, 0, hover.offset, Prod.ext (by simp [boxComb]) (by simp [boxComb])⟩
  | add U W _ _ hU hW =>
    obtain ⟨U₁, V₁, h₁, rfl⟩ := hU
    obtain ⟨U₂, V₂, h₂, rfl⟩ := hW
    refine ⟨U₁ + U₂, V₁ + V₂, hadd _ _ _ _ h₁ h₂, ?_⟩
    rw [show (U₁ + U₂).2 = U₁.2 + U₂.2 from rfl, hbox, add_add_add_comm]
    congr 1
    simp
  | smul b U _ hU =>
    obtain ⟨U₁, V₁, h₁, rfl⟩ := hU
    refine ⟨b • U₁, b • V₁, hsmul _ _ b h₁, ?_⟩
    rw [smul_add]
    congr 1
    · simp
    · simp [boxComb, Finset.smul_sum, smul_smul]

/-- A point of a stratum of the link with a small radial coordinate, in the collar.

* (`slide`) the coordinate may be moved;
* (`corner`) the projection to the deeper stratum is one of its points, and on the corner the
  point and a combination of the directions of the box are those of a wall point over it. -/
structure InCollar (f : X.Frame (Fin.last k).succ) (i : Fin k) (j : Fin (k + 1)) (c : ℝ)
    (e : ℕ → ℝ) : Prop where
  slide : ∀ a, 0 ≤ a → a < c →
    ∃ r, (Function.update e (radialCoord k i) a, r) ∈ X.link (Fin.last k) f j
  corner : ∃ r₀ : StratumRep X (i.succ.castLE (Nat.le_succ _)),
    ((stratumCoords k ((i : ℕ) + 1)).indicator e, r₀) ∈ X.link (Fin.last k) f i.succ ∧
      (e (radialCoord k i) = 0 → ∀ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) →
        ∃ w ∈ r₀.walls j, e = (stratumCoords k ((i : ℕ) + 1)).indicator e + w.2.1 ∧
          w.2.2 = 0 ∧ boxComb ((i : ℕ) + 1) r₀.vec w.1.2.2 = (0, b))

/-- **The width of the collars of the links** over a compact set of classes. -/
theorem exists_linkWidth (hX : IsLinkData X) (hF : IsLinkFamily X) (hB : HasBandedLinks X)
    {L : Set (FrameClass X)} (hL : IsCompact L) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : X.Frame (Fin.last k).succ, Quotient.mk _ f ∈ L →
      ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e r,
        (e, r) ∈ X.link (Fin.last k) f j → e (radialCoord k i) < c → InCollar f i j c e := by
  classical
  obtain ⟨M, -, hM⟩ := hB.exists_bound hL
  choose O hO hmem c₁ hc₁ hcol using fun f ↦ hF.collar (Fin.last k) f
  have hq : ∀ f : X.Frame (Fin.last k).succ, IsOpen (Quotient.mk _ '' O f : Set (FrameClass X)) :=
    fun f ↦ isOpenMap_quotient_mk'_mul _ (hO f)
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun f ↦ Quotient.mk _ '' O f) hq fun b _ ↦ by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep b
    exact mem_iUnion.2 ⟨f, f, hmem f, rfl⟩
  let o : Option t → ℝ := fun x ↦ x.elim 1 fun f ↦ c₁ f
  refine ⟨Finset.univ.inf' Finset.univ_nonempty o, (Finset.lt_inf'_iff _).2
    fun x _ ↦ x.rec one_pos fun f ↦ hc₁ f, fun f hf i j hij e r her hlt ↦ ?_⟩
  obtain ⟨f₀, hf₀, f', hf', hmk⟩ : ∃ f₀ ∈ t, ∃ f' ∈ O f₀,
      (Quotient.mk _ f' : FrameClass X) = Quotient.mk _ f := by
    simpa using ht hf
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hmk.symm)
  have hg' : g • f' = f := hg
  have hle : Finset.univ.inf' Finset.univ_nonempty o ≤ c₁ f₀ :=
    (Finset.inf'_le o (Finset.mem_univ (some (⟨f₀, hf₀⟩ : t))) :)
  -- a representative over the frame of the collar
  obtain ⟨r', her'⟩ : ∃ r', (e, r') ∈ X.link (Fin.last k) f' j :=
    by
    have hh : g⁻¹ • f = f' := by rw [← hg', inv_smul_smul]
    exact hh ▸ ⟨_, X.mem_link_smul _ f j g⁻¹ e r her⟩
  have hback : ∀ {j' : Fin (k + 1)} {e' : ℕ → ℝ}, (∃ r, (e', r) ∈ X.link (Fin.last k) f' j') →
      ∃ r, (e', r) ∈ X.link (Fin.last k) f j' := fun ⟨r, hr⟩ ↦
    hg' ▸ ⟨_, X.mem_link_smul _ f' _ g _ r hr⟩
  have hji : (j : ℕ) < (i : ℕ) + 1 := by
    rw [Fin.le_def, Fin.val_castSucc] at hij
    omega
  obtain ⟨e₀, r₀, hr₀, e', r'', hlink, a, p, ha, hover, he⟩ :=
    (hcol f₀ f' hf' i ⟨j, hji⟩ e r' (hlt.trans_le hle)).1 her'
  have hW : IsWalls (i : Fin _) r₀ := hF.walls (Fin.last k) f' i e₀ r₀ hr₀
  have hb : (Quotient.mk _ f' : FrameClass X) ∈ L := hmk ▸ hf
  -- the coordinates of the summands
  have he₀ : ∀ q, q ∉ stratumCoords k ((i : ℕ) + 1) → e₀ q = 0 :=
    (hM _ hb _ e₀ (mem_linkDoubleSet_of_mem hX (j := i.succ) hr₀)).2
  have hpr : ∀ q, (q ∈ stratumCoords k ((i : ℕ) + 1) ∨ q = radialCoord k i) → p q = 0 :=
    fun q hq ↦ (hW.support _ _ hover.offset q fun h' ↦
      hq.elim ((Extend.mem_range_linkCoord i.isLt).1 h').1
        ((Extend.mem_range_linkCoord i.isLt).1 h').2).1
  have hrad : radialCoord k (i : ℕ) ∉ stratumCoords k ((i : ℕ) + 1) :=
    Extend.radialCoord_notMem_stratumCoords i.isLt
  have hind : (stratumCoords k ((i : ℕ) + 1)).indicator e = e₀ := by
    funext q
    by_cases hq : q ∈ stratumCoords k ((i : ℕ) + 1)
    · have hne : q ≠ radialCoord k i := fun h' ↦ hrad (h' ▸ hq)
      rw [indicator_of_mem hq, he]
      simp [hpr q (.inl hq), hne]
    · rw [indicator_of_notMem hq, he₀ q hq]
  have hea : e (radialCoord k i) = a := by
    rw [he]
    simp [hpr _ (.inr rfl), he₀ _ hrad]
  refine ⟨fun a' ha' ha'c ↦ hback ⟨r', ?_⟩, ?_⟩
  · have he' : Function.update e (radialCoord k i) a' =
        p + Pi.single (radialCoord k i) a' + e₀ := by
      funext q
      by_cases hq : q = radialCoord k i
      · subst hq
        simp [hpr _ (.inr rfl), he₀ _ hrad]
      · simp [hq, he]
    rw [he']
    refine (hcol f₀ f' hf' i ⟨j, hji⟩ _ r' ?_).2
      ⟨e₀, r₀, hr₀, e', r'', hlink, a', p, ha', hover, rfl⟩
    have := congrFun he' (radialCoord k i)
    rw [Function.update_self] at this
    exact this ▸ ha'c.trans_le hle
  · -- the representative of the deeper point over the given frame
    let r₁ : StratumRep X (i.succ.castLE (Nat.le_succ _)) :=
      ⟨r₀.frame, fun d ↦ ((r₀.vec d).1, Structured.Excision.rotBox g (r₀.vec d).2), r₀.walls⟩
    have hr₁ : (e₀, r₁) ∈ X.link (Fin.last k) f i.succ :=
      hg' ▸ X.mem_link_smul _ f' i.succ g e₀ r₀ hr₀
    refine ⟨r₁, hind.symm ▸ hr₁, fun he0 b hb' ↦ ?_⟩
    obtain rfl : a = 0 := hea ▸ he0
    -- over the frame of the collar
    have hb'' : ∀ d : Fin n, (d : ℕ) < k → Structured.Excision.rotBox g⁻¹ b d = 0 := fun d hd ↦ by
      rw [Structured.Excision.rotBox, dif_neg (by simp only [Fin.val_succ, Fin.val_last]; omega)]
      exact hb' d hd
    set b' := Structured.Excision.rotBox g⁻¹ b with hbdef
    obtain ⟨U', V, hwall, hU⟩ := exists_wall_of_mem_span (β := r₀.addRadial k)
      (fun _ _ _ _ ↦ hW.add_mem _ _ _ _ _ _ _) (fun _ _ _ ↦ hW.smul_mem _ _ _ _ _ _) hover
      (hX.exists_mem_span her' b' hb'')
    have hspan : ∀ d, ∀ q, q ∉ stratumCoords k ((i : ℕ) + 1) → (r₀.vec d).1 q = 0 := fun d q hq ↦ by
      obtain ⟨R, D, hD, hDeq⟩ := exists_linkDoubleSet_eq hX f' i.succ
      obtain ⟨y, hy, hye⟩ : e₀ ∈ extendZero R '' D :=
        hDeq ▸ mem_linkDoubleSet_of_mem hX (j := i.succ) hr₀
      obtain ⟨⟨w, hw, hw₁⟩, -⟩ :=
        (hD.mem_span_iff e₀ r₀ hr₀ y hy hye (r₀.vec d)).1 (Submodule.subset_span ⟨d, rfl⟩)
      rw [hw₁]
      unfold extendZero
      split_ifs with hqR
      · have hz : EqOn (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℝ) ⟨q, hqR⟩)
            (0 : (Fin R → ℝ) →L[ℝ] ℝ) D := fun y' hy' ↦ by
          simpa [extendZero, hqR] using (hM _ hb _ _ (hDeq.symm.subset ⟨y', hy', rfl⟩)).2 q hq
        simpa using fderiv_eq_of_eventuallyEq (ContinuousLinearMap.differentiableAt _)
          (ContinuousLinearMap.differentiableAt _) (hz hy) (eventuallyEq_nhdsWithin_of_eqOn hz) hw
      · rfl
    have hlast : ∀ d : Fin n, n - ((i : ℕ) + 1) ≤ (d : ℕ) → r₀.vec d = 0 := fun d hd ↦
      hX.vec_eq_zero (Fin.last k) f' i.succ e₀ r₀ hr₀ d hd
    -- the radial component of the combination
    have hsplit : boxComb ((i : ℕ) + 1) (r₀.addRadial k).vec U'.2 =
        boxComb ((i : ℕ) + 1) r₀.vec U'.2 + ∑ d : Fin n, (if (d : ℕ) = i then U'.2 d else 0) •
          ((Pi.single (radialCoord k i) 1, 0) : Ambient n) := by
      simp only [boxComb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [boxFrame, Structured.Excision.Rep.addRadial, withRadial, Fin.val_succ,
        Nat.add_sub_cancel]
      have := d.isLt
      split_ifs with h₁ h₂ <;> (try omega) <;>
        simp_all [hlast ⟨n - ((i : ℕ) + 1), by omega⟩ le_rfl]
    have hbase : ∀ q, q ∉ stratumCoords k ((i : ℕ) + 1) →
        (boxComb ((i : ℕ) + 1) r₀.vec U'.2).1 q = 0 := fun q hq ↦ by
      simp only [boxComb, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp only [boxFrame]
      split_ifs <;> simp [hspan _ q hq]
    have hV : ∀ q, (q ∈ stratumCoords k ((i : ℕ) + 1) ∨ q = radialCoord k i) → V q = 0 :=
      fun q hq ↦ (hW.support _ _ hwall q fun h' ↦
        hq.elim ((Extend.mem_range_linkCoord i.isLt).1 h').1
          ((Extend.mem_range_linkCoord i.isLt).1 h').2).2
    change ((0, b') : Ambient n) = (V, 0) + boxComb ((i : ℕ) + 1) (r₀.addRadial k).vec U'.2 at hU
    rw [hsplit, ← Finset.sum_smul] at hU
    obtain ⟨A, hA⟩ : ∃ A, (∑ d : Fin n, if (d : ℕ) = i then U'.2 d else 0) = A := ⟨_, rfl⟩
    rw [hA] at hU
    have hA0 : A = 0 := by
      have := congrFun (congrArg Prod.fst hU) (radialCoord k i)
      simpa [hV _ (.inr rfl), hbase _ hrad, eq_comm] using this
    rw [hA0, zero_smul, add_zero] at hU
    have hV0 : V = 0 := by
      funext q
      by_cases hq : q ∈ stratumCoords k ((i : ℕ) + 1)
      · exact hV q (.inl hq)
      · have := congrFun (congrArg Prod.fst hU) q
        simpa [hbase q hq, eq_comm] using this
    subst hV0
    refine ⟨((e', U'), (p, 0)), hwall, ?_, rfl, ?_⟩
    · show e = _ + p
      rw [hind, he]
      simp [add_comm]
    · have hU' : boxComb ((i : ℕ) + 1) r₀.vec U'.2 = (0, b') := by
        rw [hU]; exact Prod.ext (by simp) (by simp)
      have hrot : boxComb ((i : ℕ) + 1) r₁.vec U'.2 =
          ((boxComb ((i : ℕ) + 1) r₀.vec U'.2).1,
            Structured.Excision.rotBox g (boxComb ((i : ℕ) + 1) r₀.vec U'.2).2) := by
        rw [← rotAmbient_apply]
        simp only [boxComb, map_sum, map_smul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        congr 1
        simp only [boxFrame]
        split_ifs <;> first | rfl | simp
      show boxComb ((i : ℕ) + 1) r₁.vec U'.2 = _
      rw [hrot, hU', hbdef]
      show ((0 : ℕ → ℝ), Structured.Excision.rotBox g (Structured.Excision.rotBox g⁻¹ b)) = _
      rw [← Structured.Excision.rotBox_mul, mul_inv_cancel, Structured.Excision.rotBox_one]

end CobordismSingularities.Collar
