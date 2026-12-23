import Canon.Lemmas.ComplementaryLemmas.OmegaCat.FreeCells

/-!
# Suspensions and disks are free on cells

The suspension of a strict ω-category that is free on cells is free on the two poles and the
suspended cells. So the `n`-disk is free on its top cell and two cells of every lower dimension.

## Main definitions

* `ComplementaryLemmas.OmegaCat.SuspGen`, `ComplementaryLemmas.OmegaCat.DiskGen`: the generating cells of a
  suspension and of a disk.

## Main results

* `ComplementaryLemmas.OmegaCat.isFreeOn_susp`, `ComplementaryLemmas.OmegaCat.isFreeOn_disk`
-/

universe u

open CategoryTheory

namespace ComplementaryLemmas.OmegaCat

/-- The generating cells of a suspension: the poles and the suspended cells. -/
def SuspGen (E : ℕ → Type u) : ℕ → Type u
  | 0 => ULift Bool
  | n + 1 => E n

variable {A Y : OmegaCat.{u}} {E : ℕ → Type u}

/-- The generating cells of a suspension, as cells. -/
def suspGenCell (c : ∀ n, E n → A.carrier) : ∀ n, SuspGen E n → (susp A).carrier
  | 0, i => .pole i.down
  | n + 1, e => .cell (c n e)

/-- The suspension of a strict ω-functor on the poles. -/
theorem suspMap_pole {B : OmegaCat.{u}} (F : A ⟶ B) (i : Bool) :
    (suspMap F).toFun (.pole i) = .pole i := by
  cases i <;> rfl

/-- The suspension of a skeleton is a skeleton of the suspension. -/
noncomputable def suspSkel (A : OmegaCat.{u}) (k : ℕ) : susp (skel A k) ⟶ skel (susp A) (k + 1) :=
  subLift _ (suspMap (skelVal A k)) (by
    rintro (i | ⟨a, i, hi, ha⟩)
    · exact ⟨0, k.succ_pos, by rw [suspMap_pole]; rfl⟩
    · exact ⟨i + 1, Nat.succ_lt_succ hi, congrArg SuspCell.cell ha⟩)

/-- The poles of the suspension of a skeleton. -/
theorem suspSkel_pole (A : OmegaCat.{u}) (k : ℕ) (i : Bool) :
    (skelVal (susp A) (k + 1)).toFun ((suspSkel A k).toFun (.pole i)) = .pole i :=
  suspMap_pole (skelVal A k) i

/-- The suspension of a skeleton is all of the skeleton of the suspension. -/
theorem bijective_suspSkel (A : OmegaCat.{u}) (k : ℕ) :
    Function.Bijective (suspSkel A k).toFun := by
  refine ⟨fun a b h => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have h' := congrArg (skelVal (susp A) (k + 1)).toFun h
    obtain i | a := a <;> obtain i' | b := b
    · rw [suspSkel_pole, suspSkel_pole] at h'
      exact congrArg SuspCell.pole (Sum.inl.inj h')
    · rw [suspSkel_pole] at h'
      exact nomatch h'
    · rw [suspSkel_pole] at h'
      exact nomatch h'
    · exact congrArg SuspCell.cell (skelVal_injective A k (Sum.inr.inj h'))
  · obtain i | a := a
    · exact ⟨.pole i, skelVal_injective _ _ (suspSkel_pole A k i)⟩
    · obtain ⟨_ | i, hi, ha⟩ := ha
      · exact nomatch ha
      · exact ⟨.cell ⟨a, i, Nat.lt_of_succ_lt_succ hi, Sum.inr.inj ha⟩, rfl⟩

/-- The poles lie in all skeleta of the suspension. -/
theorem skelMap_suspSkel_pole (A : OmegaCat.{u}) (k : ℕ) (i : Bool) :
    (skelMap (susp A) (k + 1).le_succ).toFun ((suspSkel A k).toFun (.pole i)) =
      (suspSkel A (k + 1)).toFun (.pole i) :=
  skelVal_injective _ _ ((suspSkel_pole A k i).trans (suspSkel_pole A (k + 1) i).symm)

/-- Strict ω-functors on the suspension of a skeleton extend to the skeleton of the suspension. -/
theorem exists_skel_susp_hom {k : ℕ} (G : susp (skel A k) ⟶ Y) :
    ∃ G' : skel (susp A) (k + 1) ⟶ Y, ∀ a, G'.toFun ((suspSkel A k).toFun a) = G.toFun a := by
  have := isIso_of_bijective _ (bijective_suspSkel A k)
  exact ⟨inv (suspSkel A k) ≫ G, fun a =>
    congrArg (fun F : susp (skel A k) ⟶ Y => F.toFun a) (IsIso.hom_inv_id_assoc (suspSkel A k) G)⟩

/-- The `0`-source and the `0`-target of the `k`-source and the `k`-target of a cell. -/
theorem src_zero_src (k : ℕ) (a : Y.carrier) :
    Y.str.src 0 (Y.str.src k a) = Y.str.src 0 a ∧ Y.str.tgt 0 (Y.str.tgt k a) = Y.str.tgt 0 a := by
  obtain _ | k := k
  · exact ⟨Y.str.src_src_of_le le_rfl a, Y.str.tgt_tgt_of_le le_rfl a⟩
  · exact ⟨Y.str.src_src_of_lt k.succ_pos a, Y.str.tgt_tgt_of_lt k.succ_pos a⟩

/-- **The suspension of a strict ω-category that is free on cells is free** on the poles and the
suspended cells. -/
theorem isFreeOn_susp {c : ∀ n, E n → A.carrier} (h : IsFreeOn A c) :
    IsFreeOn (susp A) (suspGenCell c) where
  src_cell n e := by
    obtain _ | n := n
    · rfl
    · exact congrArg SuspCell.cell (h.src_cell n e)
  exists_extension n Y F y hy hb := by
    obtain _ | n := n
    · let x (i : Bool) : Y.Obj := ⟨y ⟨i⟩, hy ⟨i⟩⟩
      obtain ⟨G, hG⟩ := exists_skel_susp_hom (suspDesc
        ((isInitialOfIsEmpty (skel A 0)).to (mor (x false) (x true))))
      refine ⟨G, hom_ext isEmptyElim, ?_⟩
      rintro ⟨i⟩ a ha
      rw [skelVal_injective _ _ (ha.trans (suspSkel_pole A 0 i).symm)]
      refine (hG (.pole i)).trans ?_
      cases i <;> rfl
    · let F' := suspSkel A n ≫ F
      have hx (e : E n) : Y.str.src 0 (y e) = (mapObj F' (pole _ false)).1 ∧
          Y.str.tgt 0 (y e) = (mapObj F' (pole _ true)).1 := by
        let s : (skel (susp A) (n + 1)).carrier := ⟨(susp A).str.src n (.cell (c n e)), n,
          n.lt_succ_self, (susp A).str.src_src_of_le le_rfl _⟩
        let t : (skel (susp A) (n + 1)).carrier := ⟨(susp A).str.tgt n (.cell (c n e)), n,
          n.lt_succ_self, (susp A).str.src_tgt_of_le le_rfl _⟩
        rw [← (src_zero_src n (y e)).1, ← (src_zero_src n (y e)).2, ← (hb n e s rfl).1 rfl,
          ← (hb n e t rfl).2 rfl, ← F.map_src, ← F.map_tgt]
        obtain ⟨h₀, h₁⟩ := src_zero_src (Y := susp A) n (.cell (c n e))
        exact ⟨congrArg F.toFun (skelVal_injective _ _ (h₀.trans (suspSkel_pole A n false).symm)),
          congrArg F.toFun (skelVal_injective _ _ (h₁.trans (suspSkel_pole A n true).symm))⟩
      let y' (e : E n) : (mor (mapObj F' (pole _ false)) (mapObj F' (pole _ true))).carrier :=
        ⟨y e, hx e⟩
      obtain ⟨G', hG', hy'⟩ := h.exists_extension n _ (suspLift F' rfl rfl) y'
        (fun e => Subtype.ext (hy e)) fun m e a hm => by
          have := hb (m + 1) e ((suspSkel A n).toFun (.cell a)) (congrArg Nat.succ hm)
          exact ⟨fun ha => Subtype.ext (this.1 (congrArg SuspCell.cell ha)),
            fun ha => Subtype.ext (this.2 (congrArg SuspCell.cell ha))⟩
      obtain ⟨G, hG⟩ := exists_skel_susp_hom (suspDesc G')
      refine ⟨G, hom_ext fun a => ?_, fun e a ha => ?_⟩
      · obtain ⟨i | a, rfl⟩ := (bijective_suspSkel A n).2 a
        · refine (congrArg G.toFun (skelMap_suspSkel_pole A n i)).trans ((hG (.pole i)).trans ?_)
          cases i <;> rfl
        · refine (hG (.cell ((skelMap A n.le_succ).toFun a))).trans ?_
          exact congrArg (fun F => (F.toFun a).1) hG'
      · let b : (skel A (n + 1)).carrier := ⟨c n e, n, n.lt_succ_self, h.src_cell n e⟩
        obtain rfl : a = (suspSkel A (n + 1)).toFun (.cell b) := skelVal_injective _ _ ha
        exact (hG (.cell b)).trans (congrArg Subtype.val (hy' e b rfl))
  eq_of_eq n Y G G' hG hG' := by
    have key (i : Bool) : G.toFun ((suspSkel A n).toFun (.pole i)) =
        G'.toFun ((suspSkel A n).toFun (.pole i)) := by
      obtain _ | n := n
      · exact hG' ⟨i⟩ _ (suspSkel_pole A 0 i)
      · rw [← skelMap_suspSkel_pole]
        exact congrArg (fun F : skel (susp A) (n + 1) ⟶ Y =>
          F.toFun ((suspSkel A n).toFun (.pole i))) hG
    have e : suspSkel A n ≫ G = suspSkel A n ≫ G' := by
      refine susp_hom_ext key fun u v hu hv => ?_
      obtain _ | n := n
      · exact hom_ext isEmptyElim
      · refine h.eq_of_eq n _ u v (hom_ext fun a => Subtype.ext ?_) fun e a ha => Subtype.ext ?_
        · rw [comp_toFun, comp_toFun, hu, hv]
          exact congrArg (fun F : skel (susp A) (n + 1) ⟶ Y =>
            F.toFun ((suspSkel A n).toFun (.cell a))) hG
        · rw [hu, hv]
          exact hG' e _ (congrArg SuspCell.cell ha)
    refine hom_ext fun a => ?_
    obtain ⟨a, rfl⟩ := (bijective_suspSkel A n).2 a
    exact congrArg (fun F : susp (skel A n) ⟶ Y => F.toFun a) e

/-- The generating cells of the `n`-disk: one of dimension `n` and two of every lower dimension. -/
def DiskGen : ℕ → ℕ → Type u
  | 0, 0 => PUnit
  | 0, _ + 1 => PEmpty
  | n + 1, k => SuspGen (DiskGen n) k

/-- The generating cells of the `n`-disk, as cells. -/
def diskGenCell : ∀ n k, DiskGen.{u} n k → (disk.{u} n).carrier
  | 0, _, _ => PUnit.unit
  | n + 1, k, e => suspGenCell (diskGenCell n) k e

/-- The point is free on one cell of dimension `0`. -/
theorem isFreeOn_pt : IsFreeOn pt.{u} (diskGenCell 0) where
  src_cell _ _ := rfl
  exists_extension n Y F y hy hb := by
    obtain _ | n := n
    · exact ⟨toPt _ ≫ ptTo ⟨y PUnit.unit, hy PUnit.unit⟩, hom_ext isEmptyElim, fun _ _ _ => rfl⟩
    · exact ⟨subLift (isClosedUnder_below pt (n + 1)) (skelVal pt (n + 2))
        (fun _ => ⟨0, n.succ_pos, rfl⟩) ≫ F, hom_ext fun _ => rfl, nofun⟩
  eq_of_eq n Y G G' h h' := by
    refine hom_ext fun a => ?_
    obtain _ | n := n
    · exact h' PUnit.unit a rfl
    · let b : (skel pt (n + 1)).carrier := ⟨PUnit.unit, 0, n.succ_pos, rfl⟩
      exact congrArg (fun F : skel pt (n + 1) ⟶ Y => F.toFun b) h

/-- **The disks are free on cells**: the `n`-disk has one generating cell of dimension `n` and two
of every lower dimension. -/
theorem isFreeOn_disk : ∀ n : ℕ, IsFreeOn (disk.{u} n) (diskGenCell n)
  | 0 => isFreeOn_pt
  | n + 1 => isFreeOn_susp (isFreeOn_disk n)

end ComplementaryLemmas.OmegaCat
