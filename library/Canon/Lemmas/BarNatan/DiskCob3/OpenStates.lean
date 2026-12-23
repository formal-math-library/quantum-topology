/-
Smoothings of a picture of crossings without closed curves.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Arcs
import Canon.Lemmas.BarNatan.ArcPicture.Placing.Union
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.BarNatan.DiskCob3.FillWalk
import Canon.Lemmas.BarNatan.DiskCob3.PictureIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.PicturePlacing
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.BarNatan.RegionRadial

/-!
# Smoothings of a picture of crossings without closed curves

## Main results

* `BarNatan.ArcPicture.isCircleFree_state`: a smoothing of a picture of crossings has no circles
  when all its curves end on the outer circle.
* `BarNatan.ArcPicture.exists_carries_state`: two such smoothings that join the same points are
  carried to each other by a homeomorphism of a smaller disc.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan

namespace ArcPicture

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {k : ℕ}
  {P : ArcPicture ι (fun _ => 4) k} {P' : ArcPicture ι' (fun _ => 4) k} (hP : P.IsCollared)
  (hP' : P'.IsCollared) {c : PlanarArcCode ι (fun _ => 4) k} {c' : PlanarArcCode ι' (fun _ => 4) k}

/-- A smoothing of a picture of crossings is a picture without holes.  Its record is found by
following the curves from hole to hole. -/
theorem exists_picture_state (h : P.IsRecord c) (hl : c.toArcDiagram.loops = 0) (t : ι → Bool) :
    ∃ (F : ArcPicture (Fin 0) (fun _ => 4) k) (f : PlanarArcCode (Fin 0) (fun _ => 4) k),
      F.IsCollared ∧ F.IsRecord f ∧ (state hP t).curve = ⋃₀ F.arcs ∧
        (∀ m, c.toArcDiagram.IsOpenState t m → f.toArcDiagram.loops = 0) ∧
        (∀ y n, (c.toArcDiagram.fillStep (some ∘ t))^[n + 1] (Sum.inr y) = Sum.inr y →
          f.toArcDiagram.loops ≠ 0) ∧
        ∀ m (q q' : Fin k), (c.toArcDiagram.fillStep (some ∘ t))^[m]
          (c.toArcDiagram.pair (Sum.inl q)) = Sum.inl q' →
            f.toArcDiagram.pair (Sum.inl q) = Sum.inl q' := by
  have hE := fun i => DiskCob3.isCollared_crossingPicture (t i)
  have : IsEmpty (Σ _ : ι, Fin 0) := ⟨fun x => x.2.elim0⟩
  obtain ⟨F, hF⟩ := exists_isPlacing_of_angle_eq (D := P) (κ := fun _ => Fin 0)
    (ls := fun _ _ => 4) (E := fun i => DiskCob3.crossingPicture (t i)) (ι' := Fin 0)
    (Equiv.equivOfIsEmpty _ _) fun i p => (hP.angle_eq (some i) p).symm
  obtain ⟨f, hf⟩ := F.exists_isRecord
  choose e he using fun i => (DiskCob3.crossingPicture (t i)).exists_isRecord
  have hK : ArcDiagram.IsFilling (some ∘ t) fun i => (e i).toArcDiagram :=
    { subsingleton := fun _ => inferInstance
      isEmpty := fun _ => inferInstance
      pair_some := fun {i b} hb p => by
        obtain rfl := Option.some_injective _ hb
        exact DiskCob3.pair_crossingPicture (he i) p
      pair_none := fun hi => absurd hi (Option.some_ne_none _) }
  have hfc := hF.toArcDiagram_eq h he hf
  refine ⟨F, f, hF.isCollared hP hE, hf, ?_, fun m ho => ?_, fun y n hn => ?_, fun m q q' hq => ?_⟩
  · rw [hF.sUnion_arcs_eq hE]
    exact congrArg (⋃₀ P.arcs ∪ ·) (iUnion_congr fun i => by
      rw [DiskCob3.sUnion_crossingPicture])
  · rw [hfc]
    refine (hK.subst_loops (fun i => DiskCob3.loops_crossingPicture (he i)) (m := m)
      fun x => ?_).trans hl
    obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (ho x)
    rw [hq]
    rfl
  · rw [hfc]
    exact hK.subst_loops_ne_zero rfl hn
  · have h1 := (hK.fillEnd_subst_pair (W := c.toArcDiagram) (x := Sum.inl q) (m := m)
      (hq.symm ▸ rfl)).trans hq
    have h2 : (c.toArcDiagram.subst fun i => (e i).toArcDiagram).pair (Sum.inl q) = Sum.inl q' := by
      generalize (c.toArcDiagram.subst fun i => (e i).toArcDiagram).pair (Sum.inl q) = y at h1 ⊢
      rcases y with y | ⟨y, -⟩
      · exact congrArg Sum.inl (Sum.inl_injective h1)
      · exact y.2.elim0
    rw [hfc]
    exact congrArg (ArcDiagram.reindexEnd _) h2

/-- A smoothing of a picture of crossings has no circles when all curves end on the circle. -/
theorem isCircleFree_state (h : P.IsRecord c) (hl : c.toArcDiagram.loops = 0) {t : ι → Bool}
    {m : ℕ} (ho : c.toArcDiagram.IsOpenState t m) : (state hP t).IsCircleFree := by
  obtain ⟨F, f, -, hf, hF, hl', -⟩ := exists_picture_state hP h hl t
  exact DiskCob3.isCircleFree_of_isRecord hf (hl' m ho) hF

/-- A function that is constant on the cycles of a permutation has at most as many values as there
are cycles. -/
theorem card_image_le_numCycles {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (v : α → β) (hv : ∀ x, v (σ x) = v x) :
    (Finset.univ.image v).card ≤ Diagram.numCycles σ := by
  have hpow : ∀ (n : ℕ) (x : α), v ((σ ^ n) x) = v x := by
    intro n
    induction n with
    | zero => exact fun x => congrArg (fun τ : Equiv.Perm α => v (τ x)) (pow_zero σ)
    | succ n ih => exact fun x => by rw [pow_succ, Equiv.Perm.mul_apply, ih, hv]
  have hsc : ∀ x y, σ.SameCycle x y → v x = v y := by
    rintro x _ ⟨i, rfl⟩
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [zpow_natCast, hpow]
    · rw [zpow_neg, zpow_natCast]
      exact (congrArg v (Equiv.apply_symm_apply (σ ^ n : Equiv.Perm α) x)).symm.trans (hpow n _)
  have hcard : ∀ _ : Fintype (_root_.Quotient (Equiv.Perm.SameCycle.setoid σ)),
      (Finset.univ.image v).card ≤
        Fintype.card (_root_.Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
    intro _
    refine (Finset.card_le_card (t := Finset.univ.image
      (_root_.Quotient.lift (s := Equiv.Perm.SameCycle.setoid σ) v hsc))
      fun b hb => ?_).trans Finset.card_image_le
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb
    exact Finset.mem_image.2 ⟨_root_.Quotient.mk _ x, Finset.mem_univ _, rfl⟩
  unfold Diagram.numCycles
  exact hcard _

/-- Pictures without holes and without closed arcs that join the same points of the outer circle are
carried to each other by a homeomorphism of a smaller disc. -/
theorem exists_carries_of_pair_eq {F F' : ArcPicture (Fin 0) (fun _ => 4) k}
    {f f' : PlanarArcCode (Fin 0) (fun _ => 4) k} (hF : F.IsCollared) (hF' : F'.IsCollared)
    (hf : F.IsRecord f) (hf' : F'.IsRecord f') (hl : f.toArcDiagram.loops = 0)
    (hl' : f'.toArcDiagram.loops = 0)
    (h : ∀ q, f.toArcDiagram.pair (Sum.inl q) = f'.toArcDiagram.pair (Sum.inl q)) :
    ∃ g, Carries F F' g := by
  have hW : f.toArcDiagram = f'.toArcDiagram := by
    refine ArcDiagram.ext (fun x => ?_) (hl.trans hl'.symm)
    rcases x with q | ⟨i, -⟩
    exacts [h q, i.elim0]
  -- Every region is that of an end or of the base point.
  have hsurj : ∀ e : PlanarArcCode (Fin 0) (fun _ => 4) k, e.toArcDiagram.loops = 0 →
      ∀ r : Fin e.regions, ∃ a : Option (ArcEnd (Fin 0) (fun _ => 4) k),
        a.elim (e.base none) e.region = r := by
    intro e he r
    have hd := e.2.2.2
    unfold ArcDiagram.IsRegions at hd
    obtain ⟨-, -, -, hconn, -⟩ := hd
    classical
    obtain ⟨u, hu⟩ : ∃ u : Fin e.regions → Bool, ∀ s, u s = true ↔
        ∃ a : Option (ArcEnd (Fin 0) (fun _ => 4) k), a.elim (e.base none) e.region = s :=
      ⟨fun s => decide (∃ a : Option (ArcEnd (Fin 0) (fun _ => 4) k),
        a.elim (e.base none) e.region = s), fun s => decide_eq_true_iff⟩
    have hu' : ∀ x, u (e.region x) = true := fun x => (hu (e.region x)).2 ⟨some x, rfl⟩
    have hu0 : u (e.base none) = true := (hu (e.base none)).2 ⟨none, rfl⟩
    exact (hu r).1 ((hconn u (fun x => (hu' (e.toArcDiagram.pair x)).trans (hu' x).symm)
      (fun l => (Fin.cast he l).elim0) r (e.base none)).trans hu0)
  -- If there are ends, then the base point lies in the region of the last one.
  have hlast : ∀ _ : ArcEnd (Fin 0) (fun _ => 4) k, ∃ z : ArcEnd (Fin 0) (fun _ => 4) k,
      ∀ e : PlanarArcCode (Fin 0) (fun _ => 4) k, e.region z = e.base none := by
    rintro (q | ⟨i, -⟩)
    · have hk : 0 < k := Nat.zero_lt_of_lt q.2
      have hk' : k - 1 < k := Nat.sub_lt hk Nat.one_pos
      refine ⟨Sum.inl (⟨k - 1, hk'⟩ : Fin k), fun e => ?_⟩
      have hd := e.2.2.2
      unfold ArcDiagram.IsRegions at hd
      obtain ⟨-, -, ⟨hb, -⟩, -⟩ := hd
      exact hb ⟨k - 1, hk'⟩ (Nat.sub_add_cancel hk)
    · exact i.elim0
  -- Ends in the same region lie on the same face, as there are as many faces as regions.
  have hface : ∀ e : PlanarArcCode (Fin 0) (fun _ => 4) k, e.toArcDiagram.loops = 0 →
      ∀ (n : ℕ) (u : ArcEnd (Fin 0) (fun _ => 4) k → Fin n),
        (∀ x, u (ArcDiagram.rotPerm (Fin 0) (fun _ => 4) k (e.toArcDiagram.pair x)) = u x) →
          ∀ x y, e.region x = e.region y → u x = u y := by
    intro e he n u hu x y hxy
    have hd := e.2.2.2
    unfold ArcDiagram.IsRegions at hd
    obtain ⟨-, hrot, -, -, heuler⟩ := hd
    unfold ArcDiagram.numFaces at heuler
    unfold ArcDiagram.numPieces at heuler
    have hN : ∀ N l c r : ℕ, N + l + 1 = c + r → l = 0 → c ≤ 1 → N ≤ r := by
      intro N l c r h1 h2 h3
      omega
    have hr := hN _ _ _ _ heuler he (by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
      rcases a with a | ⟨i, _⟩
      · rcases b with b | ⟨i, _⟩
        · rfl
        · exact i.elim0
      · exact i.elim0)
    have hs : ∀ r : Fin e.regions, ∃ z, e.region z = r := by
      intro r
      obtain ⟨_ | z, hz⟩ := hsurj e he r
      · obtain ⟨z, hz'⟩ := hlast x
        exact ⟨z, (hz' e).trans hz⟩
      · exact ⟨z, hz⟩
    have hv := card_image_le_numCycles
      (ArcDiagram.rotPerm (Fin 0) (fun _ => 4) k * e.1.pairPerm)
      (fun z => ((e.region z, u z) : Fin e.regions × Fin n))
      fun z => Prod.ext (hrot z) (hu z)
    obtain ⟨S, hS, hm⟩ : ∃ S : Finset (Fin e.regions × Fin n),
        S.card ≤ e.regions ∧ ∀ z, (e.region z, u z) ∈ S :=
      ⟨_, hv.trans hr, fun z => Finset.mem_image.2 ⟨z, Finset.mem_univ z, rfl⟩⟩
    have himg : S.image Prod.fst = Finset.univ := by
      refine Finset.eq_univ_iff_forall.2 fun r => ?_
      obtain ⟨z, hz⟩ := hs r
      exact Finset.mem_image.2 ⟨(e.region z, u z), hm z, hz⟩
    have hcard : (S.image Prod.fst).card = S.card := by
      refine le_antisymm Finset.card_image_le ?_
      rw [himg, Finset.card_univ, Fintype.card_fin]
      exact hS
    exact congrArg Prod.snd (Finset.card_image_iff.1 hcard (Finset.mem_coe.2 (hm x))
      (Finset.mem_coe.2 (hm y)) hxy)
  have hmap : ∀ e e' : PlanarArcCode (Fin 0) (fun _ => 4) k, e.toArcDiagram = e'.toArcDiagram →
      e.toArcDiagram.loops = 0 → ∀ a b : Option (ArcEnd (Fin 0) (fun _ => 4) k),
        a.elim (e.base none) e.region = b.elim (e.base none) e.region →
          a.elim (e'.base none) e'.region = b.elim (e'.base none) e'.region := by
    intro e e' hee he a b hab
    have hr : ∀ x y, e.region x = e.region y → e'.region x = e'.region y := by
      have hd := e'.2.2.2
      unfold ArcDiagram.IsRegions at hd
      obtain ⟨-, hrot, -⟩ := hd
      refine hface e he _ e'.region fun x => ?_
      rw [hee]
      exact hrot x
    rcases a with _ | x <;> rcases b with _ | y
    · rfl
    · obtain ⟨z, hz⟩ := hlast y
      exact (hz e').symm.trans (hr z y ((hz e).trans hab))
    · obtain ⟨z, hz⟩ := hlast x
      exact (hr x z (hab.trans (hz e).symm)).trans (hz e')
    · exact hr x y hab
  have hR : ∃ eR : Fin f.regions ≃ Fin f'.regions,
      (∀ x, f'.region x = eR (f.region x)) ∧ ∀ i, f'.base i = eR (f.base i) := by
    have h1 := hmap f f' hW hl
    have h2 := hmap f' f hW.symm hl'
    choose s hs using hsurj f hl
    choose s' hs' using hsurj f' hl'
    refine ⟨⟨fun r => (s r).elim (f'.base none) f'.region,
      fun r => (s' r).elim (f.base none) f.region, fun r => ?_, fun r => ?_⟩,
      fun x => ?_, fun i => ?_⟩
    · exact (h2 _ (s r) (hs' _)).trans (hs r)
    · exact (h1 _ (s' r) (hs _)).trans (hs' r)
    · exact h1 (some x) (s (f.region x)) (hs (f.region x)).symm
    · rcases i with _ | i
      · exact h1 none (s (f.base none)) (hs (f.base none)).symm
      · exact i.elim0
  have hiso : f.Iso f' := by
    obtain ⟨eR, hr, hb⟩ := hR
    exact ⟨finCongr (hl.trans hl'.symm), eR, fun x => by rw [hW], hr, hb,
      fun l => (Fin.cast hl l).elim0⟩
  exact hF.exists_carries hF' (hf.of_iso hiso) hf'

/-- **Smoothings without circles that join the same points of the outer circle** are carried to each
other by a homeomorphism of a smaller disc. -/
theorem exists_carries_state (h : P.IsRecord c) (h' : P'.IsRecord c')
    (hl : c.toArcDiagram.loops = 0) (hl' : c'.toArcDiagram.loops = 0) {t : ι → Bool}
    {t' : ι' → Bool} {m : ℕ}
    (ho : c.toArcDiagram.IsOpenState t m) (ho' : c'.toArcDiagram.IsOpenState t' m)
    (he : ∀ q q' : Fin k,
      (c.toArcDiagram.fillStep (some ∘ t))^[m] (c.toArcDiagram.pair (Sum.inl q)) = Sum.inl q' →
      (c'.toArcDiagram.fillStep (some ∘ t'))^[m] (c'.toArcDiagram.pair (Sum.inl q)) = Sum.inl q') :
    ∃ g, DiskCob3.Carries g (state hP t) (state hP' t') := by
  obtain ⟨F, f, hFc, hf, hF, hl1, -, hp⟩ := exists_picture_state hP h hl t
  obtain ⟨F', f', hFc', hf', hF', hl1', -, hp'⟩ := exists_picture_state hP' h' hl' t'
  obtain ⟨g, hg⟩ := exists_carries_of_pair_eq hFc hFc' hf hf' (hl1 m ho) (hl1' m ho') fun q => by
    obtain ⟨q', hq'⟩ := Sum.isLeft_iff.1 (ho (c.toArcDiagram.pair (Sum.inl q)))
    rw [hp m q q' hq', hp' m q q' (he q q' hq')]
  exact ⟨g, hg.isInner, by rw [hF, hF', hg.arcs]⟩

end ArcPicture

end BarNatan
