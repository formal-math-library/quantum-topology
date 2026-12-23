/-
Rows of petals in the lollipop combs: no longer loops, and shorter sticks behind a return.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ClassicalGenerators
import Canon.Bridge.Proofs.GilmerMasbaum.CombConcat
import Canon.Bridge.Proofs.GilmerMasbaum.LoopLadder
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord

/-!
# Rows of petals in the combs

The idempotents of a row differ from straight strands by turns inside bundles, which slide over
the holes to rows with fewer strands, so the vector of a row is a combination of combs with loops
no more than its bundles.  An arc with both ends at one petal makes a turn inside a bundle or an
innermost strand, which is the loop round that hole on a shorter row, so behind such an arc a stick
is shorter than twice its bundle.

## Main results

* `Canon.BHMVPlanar.rowVector_mem_span_le`;
* `Canon.BHMVPlanar.stateMul_loopVector_mem_span`;
* `Canon.BHMVPlanar.mkQ_petalVector_diagram_mem_of_return`.
-/

noncomputable section

open Finset Function CategoryTheory
open Canon.PlanarMatching (petalSize petalPlace petalMatching petalLabel rowMap cupAt)
open Canon.StrandShift (rowOffset)
open scoped Manifold

namespace Canon

namespace PlanarMatching

variable {n g : ℕ}

/-- A matching of a row with an arc between neighbours is a cup stacked on a shorter one. -/
theorem exists_eq_comp_cupAt (D : PlanarMatching 0 (n + 2)) (i : Fin (n + 1))
    (h : rowMap D i.castSucc = i.succ) :
    ∃ D' : PlanarMatching 0 n, D'.comp (cupAt i) = D ∧ D'.loopCount (cupAt i) = 0 := by
  obtain ⟨E, hE⟩ := exists_eq_insertCap D.reflect i (by
    rw [reflect_partner, Sum.swap_inl, partner_inr_eq, h, Sum.swap_inr])
  have hr : ∀ {a b : ℕ} (F : PlanarMatching a b), F.reflect.reflect = F := fun F =>
    PlanarMatching.ext (funext fun x => by simp)
  refine ⟨E.reflect, ?_, ?_⟩
  · rw [cupAt, ← reflect_comp, (capAt_comp i E).1, ← hE, hr]
  · rw [cupAt, loopCount_reflect]
    exact (capAt_comp i E).2

/-- An arc with both ends at one petal spans an arc between neighbours at that petal. -/
theorem exists_adjacent_arc (a : Fin g → ℕ) (D : PlanarMatching 0 (petalSize a))
    (r : Fin (petalSize a)) (hr : petalLabel a r = petalLabel a (rowMap D r)) :
    ∃ x : Fin (petalSize a), (rowMap D x : ℕ) = x + 1 ∧
      petalLabel a x = petalLabel a r ∧ petalLabel a (rowMap D x) = petalLabel a r := by
  have hmono : Monotone (petalLabel a) := by
    intro u v h
    obtain ⟨j, s, i, rfl⟩ := exists_petalPlace a u
    obtain ⟨j', s', i', rfl⟩ := exists_petalPlace a v
    rw [petalLabel_petalPlace, petalLabel_petalPlace]
    by_contra hj
    exact absurd (petalPlace_lt a (.inl (not_le.1 hj))) (not_lt.2 h)
  suffices H : ∀ (d : ℕ) (x : Fin (petalSize a)), x < rowMap D x →
      (rowMap D x : ℕ) - x ≤ d → petalLabel a x = petalLabel a r →
      petalLabel a (rowMap D x) = petalLabel a r →
      ∃ x : Fin (petalSize a), (rowMap D x : ℕ) = x + 1 ∧
        petalLabel a x = petalLabel a r ∧ petalLabel a (rowMap D x) = petalLabel a r by
    rcases lt_rowMap_or_rowMap_lt D r with h | h
    · exact H _ r h le_rfl rfl hr.symm
    · exact H _ (rowMap D r) (by rwa [rowMap_rowMap]) le_rfl hr.symm (by rw [rowMap_rowMap])
  intro d
  induction d with
  | zero => exact fun x h hd => by rw [Fin.lt_def] at h; omega
  | succ d ih =>
    intro x h hd hx hy
    rw [Fin.lt_def] at h
    by_cases hadj : (rowMap D x : ℕ) = x + 1
    · exact ⟨x, hadj, hx, hy⟩
    set z : Fin (petalSize a) := ⟨x + 1, by have := (rowMap D x).isLt; omega⟩ with hz
    have hxz : x < z := by rw [Fin.lt_def, hz]; simp
    have hzy : z < rowMap D x := by rw [Fin.lt_def, hz]; simp only; omega
    obtain ⟨h₁, h₂⟩ := rowMap_mem_of_mem D hxz hzy
    have hlab : ∀ w, x ≤ w → w ≤ rowMap D x → petalLabel a w = petalLabel a r := fun w hw hw' =>
      le_antisymm ((hmono hw').trans hy.le) (hx.ge.trans (hmono hw))
    have hne : rowMap D z ≠ z := rowMap_ne D z
    have hlt : z < rowMap D z := by
      rw [Fin.lt_def] at h₁ ⊢
      rw [Ne, Fin.ext_iff] at hne
      simp only [hz] at h₁ hne ⊢
      omega
    refine ih z hlt ?_ (hlab z hxz.le hzy.le) (hlab _ h₁.le h₂.le)
    rw [Fin.lt_def] at h₂
    simp only [hz] at h₂ ⊢
    omega

end PlanarMatching

theorem TL.diagram_cast_comp_eqToHom {K : Type*} [CommRing K] {δ : K} {N n : ℕ} (h : N = n)
    (D : PlanarMatching 0 N) :
    TL.diagram δ (D.cast rfl h) ≫ eqToHom (TL.of_congr h.symm) = TL.diagram δ D := by
  subst h
  simp [PlanarMatching.cast]

namespace BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {δ : ℂ} (hm : 1 ≤ m)
  (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)

omit hm hord hδ in
/-- A cup at a place of a row is the shifted cup stacked on the tangle. -/
theorem mkQ_petalVector_comp_cupAt {a : Fin g → ℕ} {n : ℕ} (hn : petalSize a = n + 2)
    (i : Fin (n + 1)) (f : TLCat.of δ 0 ⟶ TLCat.of δ n) :
    (Submodule.mkQ _ (petalVector A δ a
        (f ≫ TL.diagram δ (cupAt i) ≫ eqToHom (TL.of_congr hn.symm))) : bhmvStateSpace ℂ A [g]) =
      rowVector A hδ0 a ((TL.stableStrands δ).sh i (TL.stableStrands δ).cup * TL.stableOf f) := by
  rw [rowVector, LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg _ (congrArg _ ?_)
  obtain ⟨i, hi⟩ := i
  generalize petalSize a = N at hn
  subst hn
  rw [eqToHom_refl, Category.comp_id, TL.stableClose_sh_cup_mul hδ0 hi, TL.stableClose_stableOf]

include hm hord hδ

/-- **No longer loops.**  The vector of a row is a combination of combs with loops no more than
its bundles. -/
theorem rowVector_mem_span_le (a : Fin g → ℕ) (ha : ∀ j, a j < m) (x : TL.StableTangle δ) :
    rowVector A hδ0 a x ∈ Submodule.span ℂ (lollipopVector A hδ0 ''
      {y : LollipopPath (2 * m - 1) m g | ∀ j, (y.1.1 j : ℕ) ≤ a j}) := by
  classical
  obtain ⟨hδq, hq, hu, hG⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨b, φ, u, hb, -, -, -, -, hkill⟩ := exists_lollipopBasis_span_eq (g := g)
    (R := (⊤ : Subring ℂ)) hm hord (Subring.mem_top _) (Subring.mem_top _)
    (fun _ _ => Subring.mem_top _) hδ hδ0
  induction hN : ∑ j, a j using Nat.strong_induction_on generalizing a x with
  | _ N ih =>
    set f := TL.stableClose hδ0 (petalSize a) x with hf
    have hx : rowVector A hδ0 a x = Submodule.mkQ _ (petalVector A δ a f) := rfl
    set e := TL.petalIdem δ a
    have hsplit : f = f ≫ e - f ≫ (e - 𝟙 (TLCat.of δ (petalSize a))) := by
      rw [Preadditive.comp_sub, Category.comp_id, sub_sub_cancel]
    rw [hx, hsplit, map_sub, map_sub]
    refine Submodule.sub_mem _ ?_ ?_
    · rw [← funext hb, b.mem_span_image]
      intro y hy
      show ∀ j, (y.1.1 j : ℕ) ≤ a j
      by_contra hle
      push Not at hle
      obtain ⟨j, hj⟩ := hle
      refine Finsupp.mem_support_iff.1 hy (hkill y a ha ⟨j, hj.ne⟩ _ ?_)
      rw [Category.assoc, TL.petalIdem_comp_self hu fun j => by have := ha j; omega]
    · have hturn : e - 𝟙 (TLCat.of δ (petalSize a)) ∈ TL.petalTurnSpan δ a := by
        rw [show e = TL.petalTensor fun j => TL.jonesWenzl δ (a j) from
          (TL.petalTensor_jonesWenzl a).symm]
        exact TL.petalTensor_sub_id_mem fun j => (TL.isJonesWenzl_jonesWenzl_of_le hu
          (show a j ≤ 2 * m - 1 + 1 by have := ha j; omega)).isInternalClasp.idCoeff_eq_one
      refine (Submodule.span_le.2 ?_ : TL.petalTurnSpan δ a ≤
        (Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
          ∀ j, (y.1.1 j : ℕ) ≤ a j})).comap
          ((Submodule.mkQ _).comp ((petalVector A δ a).comp (Linear.leftComp ℂ _ f)))) hturn
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨j, s, k, n, hn, i, D, hk, hi, hD⟩ := TL.exists_petalMatching_eq_comp_cupAt (δ := δ) hX
      obtain ⟨c, hc⟩ : ∃ c, a j = c + 2 := ⟨a j - 2, by omega⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
        Linear.leftComp_apply]
      rw [hD, ← Category.assoc f, mkQ_petalVector_comp_cupAt hδ0 hn,
        show (i : ℕ) = rowOffset a j + (if s then c + 2 else 0) + k by
          rw [hi, StrandShift.val_petalPlace_eq]; split_ifs <;> omega,
        rowVector_slide A (by rw [hδ]; ring) hδ0 hc (by omega) s]
      have hle : ∀ l, update a j c l ≤ a l := fun l => by
        rcases eq_or_ne l j with rfl | h
        · rw [update_self]; omega
        · rw [update_of_ne h]
      refine Submodule.span_mono (Set.image_mono fun y hy l => (hy l).trans (hle l))
        (ih _ ?_ (update a j c) (fun l => (hle l).trans_lt (ha l)) _ rfl)
      rw [← hN]
      exact Finset.sum_lt_sum (fun l _ => hle l) ⟨j, mem_univ j, by rw [update_self]; omega⟩

/-- **A loop keeps the stick of its petal.**  Stacking the loop round a hole on a comb gives combs
with the same sticks and path, and that loop at most one more. -/
theorem stateMul_loopVector_mem_span (j : Fin g) (y : LollipopPath (2 * m - 1) m g)
    (hj : (y.1.1 j : ℕ) + 1 < m) :
    stateMul g ℂ A (loopVector A hδ0 j) (lollipopVector A hδ0 y) ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {z : LollipopPath (2 * m - 1) m g |
        z.1.2 = y.1.2 ∧ ∀ t, (z.1.1 t : ℕ) ≤ y.1.1 t + if t = j then 1 else 0}) := by
  obtain ⟨y', hy', hya⟩ : ∃ y' : LollipopPath (2 * m - 1) m g, y'.1.2 = y.1.2 ∧
      ∀ t : Fin g, (y'.1.1 t : ℕ) = y.1.1 t + if t = j then 1 else 0 := by
    refine ⟨⟨(fun t => ⟨(y.1.1 t : ℕ) + if t = j then 1 else 0, ?_⟩, y.1.2), fun t => ?_,
      y.2.2⟩, rfl, fun _ => rfl⟩
    · have := (y.1.1 t).isLt
      split_ifs with h
      · subst h; omega
      · omega
    · have := (y.stick_spec t).1
      have := (y.stick_spec t).2
      have := (y.1.1 t).isLt
      simp only [TL.truncatedCG]
      rw [if_pos]
      split_ifs with h
      · subst h; omega
      · omega
  rw [← sub_add_cancel (stateMul g ℂ A (loopVector A hδ0 j) (lollipopVector A hδ0 y))
      (lollipopVector A hδ0 y')]
  exact Submodule.add_mem _
    (Submodule.span_mono (Set.image_mono fun z hz =>
      (⟨hz.1.trans hy', fun t => hya t ▸ hz.2.1 t⟩ : z.1.2 = y.1.2 ∧
        ∀ t, (z.1.1 t : ℕ) ≤ y.1.1 t + if t = j then 1 else 0))
      (stateMul_loopVector_sub_mem_span hm hord hδ hδ0 j y y' hy' hya))
    (Submodule.subset_span ⟨y', ⟨hy', fun t => (hya t).le⟩, rfl⟩)

/-- **Behind a return.**  A matching with an arc from a petal to itself is a combination of combs
with loops no more than the bundles and a stick shorter than twice its bundle. -/
theorem mkQ_petalVector_diagram_mem_of_return (a : Fin g → ℕ) (ha : ∀ j, a j < m)
    (D : PlanarMatching 0 (petalSize a)) (r : Fin (petalSize a))
    (hr : petalLabel a r = petalLabel a (rowMap D r)) :
    (Submodule.mkQ _ (petalVector A δ a (TL.diagram δ D)) : bhmvStateSpace ℂ A [g]) ∈
      Submodule.span ℂ (lollipopVector A hδ0 '' {y : LollipopPath (2 * m - 1) m g |
        (∀ j, (y.1.1 j : ℕ) ≤ a j) ∧ ∃ j, (y.1.2.1 j : ℕ) / 2 < a j}) := by
  have hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by rw [hδ]; ring
  obtain ⟨x, hadj, hx, hy⟩ := PlanarMatching.exists_adjacent_arc a D r hr
  obtain ⟨j, s, k, rfl⟩ := PlanarMatching.exists_petalPlace a x
  rw [PlanarMatching.petalLabel_petalPlace] at hx
  obtain ⟨j', s', k', hy'⟩ := PlanarMatching.exists_petalPlace a (rowMap D (petalPlace a j s k))
  rw [← hy', PlanarMatching.petalLabel_petalPlace, ← hx] at hy
  obtain rfl := hy
  rw [← hy'] at hadj
  have hlt := (petalPlace a j' s' k').isLt
  obtain ⟨n, hn⟩ : ∃ n, petalSize a = n + 2 := ⟨petalSize a - 2, by omega⟩
  set i : Fin (n + 1) := ⟨petalPlace a j' s k, by omega⟩
  obtain ⟨D', hD', hloop⟩ := PlanarMatching.exists_eq_comp_cupAt (D.cast rfl hn) i (by
    rw [show i.castSucc = Fin.cast hn (petalPlace a j' s k) from Fin.ext rfl,
      PlanarMatching.rowMap_cast, ← hy']
    exact Fin.ext (by simp [hadj, i]))
  have hdiag : TL.diagram δ D = TL.diagram δ D' ≫ TL.diagram δ (cupAt i) ≫
      eqToHom (TL.of_congr hn.symm) := by
    rw [← Category.assoc, TL.diagram_comp_of_eq hD' hloop, TL.diagram_cast_comp_eqToHom hn]
  rw [hdiag, mkQ_petalVector_comp_cupAt hδ0 hn]
  rw [StrandShift.val_petalPlace_eq, StrandShift.val_petalPlace_eq] at hadj
  have hk := k.isLt
  have hk' := k'.isLt
  rcases Nat.lt_or_ge ((k : ℕ) + 1) (a j') with hkk | hkk
  · -- both ends in one bundle
    obtain ⟨c, hc⟩ : ∃ c, a j' = c + 2 := ⟨a j' - 2, by omega⟩
    have hle : ∀ l, update a j' c l ≤ a l := fun l => by
      rcases eq_or_ne l j' with rfl | h
      · rw [update_self]; omega
      · rw [update_of_ne h]
    rw [show (i : ℕ) = rowOffset a j' + (if s then c + 2 else 0) + k by
        simp only [i, StrandShift.val_petalPlace_eq]; split_ifs <;> omega,
      rowVector_slide A hδA hδ0 hc (by omega) s]
    refine Submodule.span_mono (Set.image_mono ?_)
      (rowVector_mem_span_le hm hord hδ hδ0 _ (fun l => (hle l).trans_lt (ha l)) _)
    intro y hy
    refine ⟨fun l => (hy l).trans (hle l), j', ?_⟩
    have := hy j'
    rw [update_self] at this
    have := (y.stick_spec j').2
    omega
  · -- the innermost strand
    have hs : s = false := by
      rcases s with _ | _
      · rfl
      · rcases s' with _ | _ <;> simp at hadj <;> omega
    subst hs
    obtain ⟨c, hc⟩ : ∃ c, a j' = c + 1 := ⟨a j' - 1, by omega⟩
    set b := update a j' c with hb
    have hab : update b j' (b j' + 1) = a := by
      rw [hb, update_idem, update_self, ← hc, update_eq_self]
    have hi : (i : ℕ) = rowOffset b j' + b j' := by
      simp only [i, StrandShift.val_petalPlace_eq, Bool.false_eq_true, if_false, hb, update_self,
        StrandShift.rowOffset_update_of_le a j' c le_rfl]
      omega
    have hcup := stateMul_loopVector_rowVector (A := A) hδA hδ0 j' b (TL.stableOf (TL.diagram δ D'))
    rw [hab, ← hi] at hcup
    rw [← hcup]
    have hle : ∀ l, b l ≤ a l := fun l => by
      rcases eq_or_ne l j' with rfl | h
      · rw [hb, update_self]; omega
      · rw [hb, update_of_ne h]
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap
      (stateMul g ℂ A (loopVector A hδ0 j')) _)
      (rowVector_mem_span_le hm hord hδ hδ0 b (fun l => (hle l).trans_lt (ha l)) _))
    rintro _ ⟨y, hy, rfl⟩
    have hyj : (y.1.1 j' : ℕ) ≤ c := by simpa [hb] using hy j'
    have := ha j'
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.span_mono (Set.image_mono fun z hz => ?_)
      (stateMul_loopVector_mem_span hm hord hδ hδ0 j' y (by omega))
    refine ⟨fun l => (hz.2 l).trans ?_, j', ?_⟩
    · rcases eq_or_ne l j' with rfl | h
      · rw [if_pos rfl]; omega
      · rw [if_neg h, add_zero]; exact (hy l).trans (hle l)
    · rw [hz.1]
      have := (y.stick_spec j').2
      omega

end BHMVPlanar

end Canon

end
