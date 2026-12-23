/-
The twins at the end of a layered window are rigid in the degree that the window passes.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Chains
import Canon.FoamCategories.Ball.Proofs.HeldLayered.ChainsCases
import Canon.FoamCategories.Ball.Proofs.HeldLayered.LayeredArcs
import Canon.FoamCategories.Ball.Proofs.RigidCrossingless
import Canon.FoamCategories.Ball.Proofs.RigidPassing

/-!
# Twins without crossings about a critical point

Twins whose links have plain arcs over the disc, through the same ends on the rim, have no crossing
inside and their chains are the arcs.  Where the ends pair as about a saddle two arcs trade their
ends; where they pair alike beside one circle there is one loop.  The insides are rigid in the
degree of a saddle and of an extremum.

## Main results

* `FloerLinks.HeldLayered.IsSaddlePairing.exists_swap`: about a saddle two arcs trade ends.
* `FloerLinks.LocalMaps.IsTwin.isRigidAt_saddle`: **twins about a saddle.**
* `FloerLinks.LocalMaps.IsTwin.isRigidAt_extremum`, `isRigidAt_extremum'`: **twins about an
  extremum**, the circle at the second and at the first.
-/

noncomputable section

open Set

namespace FloerLinks.HeldLayered

variable {m m' n : ℕ} {σ : Fin n ≃ Fin m × Bool} {σ' : Fin n ≃ Fin m' × Bool} {key : Fin n → ℕ}
  {k : ℕ} {side : Fin n → Bool}

/-- Numbering the ends anew keeps the pairing of a saddle. -/
theorem IsSaddlePairing.comp_perm (h : IsSaddlePairing σ σ' key k side) (p : Equiv.Perm (Fin n)) :
    IsSaddlePairing (p.trans σ) (p.trans σ') (key ∘ p) k (side ∘ p) where
  card_level := by
    rw [← h.card_level]
    exact Finset.card_equiv p fun i => by simp
  alike i l := h.alike (p i) (p l)
  key_eq i l := h.key_eq (p i) (p l)
  key_eq' i l := h.key_eq' (p i) (p l)
  side_iff i l := h.side_iff (p i) (p l)
  side_ne i l hi hl hne := h.side_ne (p i) (p l) hi hl (p.injective.ne hne)

/-- **About a saddle two arcs trade their ends**: numbered by their first ends, each arc of the
second family ends where that of the first with two of them exchanged does. -/
theorem IsSaddlePairing.exists_swap (h : IsSaddlePairing σ σ' key k side)
    (hflag : ∀ i, (σ i).2 = (σ' i).2) :
    ∃ (π : Fin m ≃ Fin m') (i j : Fin m), i ≠ j ∧
      ∀ a, σ' (σ.symm (a, false)) = (π a, false) ∧
        σ' (σ.symm (Equiv.swap i j a, true)) = (π a, true) := by
  classical
  have hf : ∀ a b, σ' (σ.symm (a, b)) = ((σ' (σ.symm (a, b))).1, b) := fun a b =>
    Prod.ext rfl (by rw [← hflag, σ.apply_symm_apply])
  have hf' : ∀ a b, σ (σ'.symm (a, b)) = ((σ (σ'.symm (a, b))).1, b) := fun a b =>
    Prod.ext rfl (by rw [hflag, σ'.apply_symm_apply])
  let π : Fin m ≃ Fin m' :=
    ⟨fun a => (σ' (σ.symm (a, false))).1, fun a => (σ (σ'.symm (a, false))).1,
      fun a => by simp only [← hf, Equiv.symm_apply_apply, Equiv.apply_symm_apply],
      fun a => by simp only [← hf', Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩
  have hπ : ∀ a, σ' (σ.symm (a, false)) = (π a, false) := fun a => hf a false
  let τ : Fin m → Fin m := fun a => (σ (σ'.symm (π a, true))).1
  have hτ : ∀ a, σ' (σ.symm (τ a, true)) = (π a, true) := fun a => by
    rw [← hf', σ.symm_apply_apply, σ'.apply_symm_apply]
  have hfst : ∀ a, (σ' (σ.symm (τ a, true))).1 = (σ' (σ.symm (a, false))).1 := fun a => by
    rw [hτ, hπ]
  have hfix : ∀ a, key (σ.symm (a, false)) ≠ k → τ a = a := fun a ha => by
    have := (h.alike _ (σ.symm (a, true)) ha (h.key_eq _ _ (by simp))).2
    rw [hπ, hf a true] at this
    have hT := (hf a true).trans ((congrArg (·, true) this).trans (hτ a).symm)
    exact (congrArg Prod.fst (σ.symm.injective (σ'.injective hT))).symm
  have hmove : ∀ a, key (σ.symm (a, false)) = k →
      τ a ≠ a ∧ key (σ.symm (τ a, false)) = k := fun a ha => by
    have hl : key (σ.symm (τ a, true)) = k := (h.key_eq' _ _ (hfst a)).trans ha
    refine ⟨fun e => ?_, (h.key_eq _ _ (by simp)).trans hl⟩
    refine h.side_ne _ _ ha (hfst a) (by simp) ((h.side_iff _ _ hl ha).2 ?_)
    simp [e]
  have hS : (Finset.univ.filter fun a => key (σ.symm (a, false)) = k).card = 2 := by
    have he : (Finset.univ.filter fun i => key i = k).card =
        ((Finset.univ.filter fun a => key (σ.symm (a, false)) = k) ×ˢ
          (Finset.univ : Finset Bool)).card :=
      Finset.card_equiv σ fun i => by
        have := h.key_eq (σ.symm ((σ i).1, false)) i (by simp)
        simp [this]
    rw [h.card_level, Finset.card_product, Finset.card_univ, Fintype.card_bool] at he
    omega
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.1 hS
  have hmem : ∀ a, key (σ.symm (a, false)) = k ↔ a = i ∨ a = j := fun a => by
    simpa using congrArg (a ∈ ·) hS
  refine ⟨π, i, j, hij, fun a => ⟨hπ a, ?_⟩⟩
  suffices e : τ a = Equiv.swap i j a by rw [← e, hτ]
  by_cases ha : key (σ.symm (a, false)) = k
  · obtain ⟨hne, hk⟩ := hmove a ha
    rcases (hmem a).1 ha with rfl | rfl <;> rcases (hmem _).1 hk with e | e <;>
      first | exact absurd e hne | simp [e]
  · obtain ⟨hi, hj⟩ := not_or.1 ((hmem a).not.1 ha)
    rw [hfix a ha, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The same where the second family has the two arcs of the saddle apart. -/
theorem IsSaddlePairing.exists_swap_symm (h : IsSaddlePairing σ' σ key k side)
    (hflag : ∀ i, (σ i).2 = (σ' i).2) :
    ∃ (π : Fin m ≃ Fin m') (i j : Fin m), i ≠ j ∧
      ∀ a, σ' (σ.symm (a, false)) = (π a, false) ∧
        σ' (σ.symm (Equiv.swap i j a, true)) = (π a, true) := by
  obtain ⟨π, i, j, hij, hπ⟩ := h.exists_swap fun i => (hflag i).symm
  refine ⟨π.symm, π i, π j, π.injective.ne hij, fun a => ?_⟩
  obtain ⟨b, rfl⟩ := π.surjective a
  rw [π.symm_apply_apply, π.injective.swap_apply]
  refine ⟨?_, ?_⟩
  · rw [← (hπ b).1, σ.symm_apply_apply, σ'.apply_symm_apply]
  · rw [← (hπ (Equiv.swap i j b)).2, Equiv.swap_apply_self, σ.symm_apply_apply,
      σ'.apply_symm_apply]

end FloerLinks.HeldLayered

namespace FloerLinks.LocalMaps

open FoamCat TangleMaps HeldLayered

variable {N k k' l m n : ℕ} {c o : ℝ × ℝ} {r ρ : ℝ} {L L' M : Canon.Link} {E : Drawn L}
  {B : Drawn L'} {e : Fin n → Canon.PictureEnd}

/-- The arcs of chains, numbered anew. -/
def InnerChains.reindex {U : Set (ℝ × ℝ)} {D : GlFoam.DrawnDiagram} (C : InnerChains U D k' l)
    (π : Fin k ≃ Fin k') : InnerChains U D k l where
  name e := Sum.map π.symm id (C.name e)
  source := C.source ∘ π
  target := C.target ∘ π
  surjective := (Function.Surjective.sumMap π.symm.surjective Function.surjective_id).comp
    C.surjective
  name_next e e' h := congrArg _ (C.name_next e e' h)
  chained e e' h := C.chained e e' <|
    (π.symm.injective.sumMap Function.injective_id) h
  tail_rim e he := by
    obtain ⟨j, hj, h⟩ := C.tail_rim e he
    exact ⟨π.symm j, by simp [hj], by simp [h]⟩
  head_rim e he := by
    obtain ⟨j, hj, h⟩ := C.head_rim e he
    exact ⟨π.symm j, by simp [hj], by simp [h]⟩
  source_rim j := by
    obtain ⟨hout, e, he, h⟩ := C.source_rim (π j)
    exact ⟨hout, e, by simp [he], h⟩
  target_rim j := by
    obtain ⟨hout, e, he, h⟩ := C.target_rim (π j)
    exact ⟨hout, e, by simp [he], h⟩

/-- The first of two twins is adapted to the disc. -/
theorem IsTwin.isSelfAdapted_fst (h : IsTwin c r E B o ρ m) : IsSelfAdapted c r E o ρ m :=
  ⟨h.radius_pos, h.agree.trans h.agree.symm, h.rim, h.rim, h.chart_disc, h.chart_disc,
    fun i => i.elim, fun i => i.elim⟩

/-- The second of two twins is adapted to the disc. -/
theorem IsTwin.isSelfAdapted_snd (h : IsTwin c r E B o ρ m) : IsSelfAdapted c r B o ρ m :=
  ⟨h.radius_pos, h.agree.symm.trans h.agree, h.rim', h.rim', h.chart_disc', h.chart_disc',
    fun i => i.elim, fun i => i.elim⟩

/-- Twins have one point outside the open disc at one place of the rim. -/
theorem IsTwin.eq_of_chart_eq (h : IsTwin c r E B o ρ m) {x y : ℝ × ℝ}
    (hx : x ∉ interior (Canon.roundDisc o ρ)) (he : B.chart y = E.chart x) : y = x :=
  B.chart.injective (he.trans (h.eqOn fun hm => hx (lt_mem_interior hm)))

/-- **Twins about a saddle**: plain arcs through the same ends, paired as on the two sides of a
saddle in either order, are rigid in the degree `N - 1`. -/
theorem IsTwin.isRigidAt_saddle (htw : IsTwin c r E B o ρ m) (hN : 0 < N)
    (A : L.DescendingArcs c r k)
    (hA : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → j = j' ∧ s = u)
    (A' : L'.DescendingArcs c r k')
    (hA' : ∀ j j', ∀ s ∈ Icc (A'.lo j) (A'.hi j), ∀ u ∈ Icc (A'.lo j') (A'.hi j'),
      L'.shadow (A'.comp j) s = L'.shadow (A'.comp j') u → j = j' ∧ s = u)
    (he : M.IsRimList c r e) {σ : Fin n ≃ Fin k × Bool} {σ' : Fin n ≃ Fin k' × Bool}
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e i = (L'.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ))
    {key : Fin n → ℕ} {lev : ℕ} {side : Fin n → Bool}
    (hpair : IsSaddlePairing σ σ' key lev side ∨ IsSaddlePairing σ' σ key lev side) :
    IsRigidAt N E.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * -1) := by
  have hflag : ∀ i, (σ i).2 = (σ' i).2 := fun i =>
    (congrArg Prod.snd (hσ i)).symm.trans (congrArg Prod.snd (hσ' i))
  obtain ⟨π, i, j, hij, hπ⟩ := hpair.elim (fun h => h.exists_swap hflag)
    fun h => h.exists_swap_symm hflag
  have hEE := htw.isSelfAdapted_fst
  have hBB := htw.isSelfAdapted_snd
  obtain ⟨C, hC⟩ := exists_innerChains A hEE
  obtain ⟨C', hC'⟩ := exists_innerChains A' hBB
  have hnest : C.IsNested o ρ := by
    refine C.isNested_of_chart E.draws.1 htw.radius_pos A.radius_pos htw.chart_disc he σ
      (fun x => ?_) hlink
    rw [hσ x]
    cases hb : (σ x).2 <;> simp [Canon.Link.DescendingArcs.endParam, hb, hC] <;> rfl
  have hplace : ∀ a b x, σ' (σ.symm x) = (a, b) →
      L'.shadow (A'.comp a) (A'.endParam (a, b)) = L.shadow (A.comp x.1) (A.endParam x) :=
    fun a b x hx => by
    have h := congrArg (fun p : Canon.PictureEnd => planeProj p.1)
      ((hσ' (σ.symm x)).symm.trans (hσ (σ.symm x)))
    rw [hx, σ.apply_symm_apply] at h
    exact h
  refine (isRigid_of_innerChains_swap htw.radius_pos hN htw.agree
    (crossingless_of_plain A hA hEE).1 (crossingless_of_plain A' hA' hBB).1 htw.rim htw.rim'
    hnest (C' := C'.reindex π) hij (fun a => ?_) (fun a => ?_) rfl rfl).isRigidAt
    (TangleMaps.sameInside_refl _ _ _) (TangleMaps.sameInside_refl _ _ _)
  · refine htw.eq_of_chart_eq (C.source_rim a).1 ?_
    show B.chart (C'.source (π a)) = _
    rw [(hC' _).1, (hC _).1]
    exact hplace _ _ _ (hπ a).1
  · refine htw.eq_of_chart_eq (C.target_rim _).1 ?_
    show B.chart (C'.target (π a)) = _
    rw [(hC' _).2, (hC _).2]
    exact hplace _ _ _ (hπ a).2

/-- **Twins about an extremum**: plain arcs, and plain arcs through the same ends paired alike
beside a circle apart from them, are rigid in the degree `1 - N`. -/
theorem IsTwin.isRigidAt_extremum (htw : IsTwin c r E B o ρ m) (hN : 0 < N)
    (A : L.DescendingArcs c r k)
    (hA : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      L.shadow (A.comp j) s = L.shadow (A.comp j') u → j = j' ∧ s = u)
    (A' : L'.CircledArcs c r k)
    (hA' : ∀ j j', ∀ s ∈ Icc (A'.arcs.lo j) (A'.arcs.hi j),
      ∀ u ∈ Icc (A'.arcs.lo j') (A'.arcs.hi j'),
      (L'.without A'.circle).shadow (A'.arcs.comp j) s =
        (L'.without A'.circle).shadow (A'.arcs.comp j') u → j = j' ∧ s = u)
    (hsimple : ∀ s u, L'.shadow A'.circle s = L'.shadow A'.circle u → ∃ z : ℤ, u = s + z)
    (hapart : ∀ j, ∀ s ∈ Icc (A'.arcs.lo j) (A'.arcs.hi j), ∀ u,
      (L'.without A'.circle).shadow (A'.arcs.comp j) s ≠ L'.shadow A'.circle u)
    (he : M.IsRimList c r e) {σ : Fin n ≃ Fin k × Bool}
    (hσ : ∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e i = ((L'.without A'.circle).curve (A'.arcs.comp (σ i).1)
      (A'.arcs.endParam (σ i)), (σ i).2))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ)) :
    IsRigidAt N E.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 1) := by
  obtain ⟨C, hC⟩ := exists_innerChains A htw.isSelfAdapted_fst
  obtain ⟨hm', C', hC'⟩ :=
    exists_innerChains_circled A' hA' hsimple hapart htw.isSelfAdapted_snd
  have hnest : C.IsNested o ρ := by
    refine C.isNested_of_chart E.draws.1 htw.radius_pos A.radius_pos htw.chart_disc he σ
      (fun x => ?_) hlink
    rw [hσ x]
    cases hb : (σ x).2 <;> simp [Canon.Link.DescendingArcs.endParam, hb, hC] <;> rfl
  have hplace : ∀ x, (L'.without A'.circle).shadow (A'.arcs.comp x.1) (A'.arcs.endParam x) =
      L.shadow (A.comp x.1) (A.endParam x) := fun x => by
    have h := congrArg (fun p : Canon.PictureEnd => planeProj p.1)
      ((hσ' (σ.symm x)).symm.trans (hσ (σ.symm x)))
    rw [σ.apply_symm_apply] at h
    exact h
  refine (isRigid_of_innerChains_loop htw.radius_pos hN htw.agree
    (crossingless_of_plain A hA htw.isSelfAdapted_fst).1 hm' htw.rim htw.rim' hnest (C' := C')
    (fun a => ?_) (fun a => ?_) rfl).isRigidAt (TangleMaps.sameInside_refl _ _ _)
    (TangleMaps.sameInside_refl _ _ _)
  · refine htw.eq_of_chart_eq (C.source_rim a).1 ?_
    rw [(hC' _).1, (hC _).1]
    exact hplace (a, false)
  · refine htw.eq_of_chart_eq (C.target_rim a).1 ?_
    rw [(hC' _).2, (hC _).2]
    exact hplace (a, true)

/-- The same where the circle is at the first of the twins. -/
theorem IsTwin.isRigidAt_extremum' (htw : IsTwin c r E B o ρ m) (hN : 0 < N)
    (A : L.CircledArcs c r k)
    (hA : ∀ j j', ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j),
      ∀ u ∈ Icc (A.arcs.lo j') (A.arcs.hi j'),
      (L.without A.circle).shadow (A.arcs.comp j) s =
        (L.without A.circle).shadow (A.arcs.comp j') u → j = j' ∧ s = u)
    (hsimple : ∀ s u, L.shadow A.circle s = L.shadow A.circle u → ∃ z : ℤ, u = s + z)
    (hapart : ∀ j, ∀ s ∈ Icc (A.arcs.lo j) (A.arcs.hi j), ∀ u,
      (L.without A.circle).shadow (A.arcs.comp j) s ≠ L.shadow A.circle u)
    (A' : L'.DescendingArcs c r k)
    (hA' : ∀ j j', ∀ s ∈ Icc (A'.lo j) (A'.hi j), ∀ u ∈ Icc (A'.lo j') (A'.hi j'),
      L'.shadow (A'.comp j) s = L'.shadow (A'.comp j') u → j = j' ∧ s = u)
    (he : M.IsRimList c r e) {σ : Fin n ≃ Fin k × Bool}
    (hσ : ∀ i, e i = ((L.without A.circle).curve (A.arcs.comp (σ i).1)
      (A.arcs.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e i = (L'.curve (A'.comp (σ i).1) (A'.endParam (σ i)), (σ i).2))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ)) :
    IsRigidAt N E.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 1) := by
  obtain ⟨hm, C, hC⟩ := exists_innerChains_circled A hA hsimple hapart htw.isSelfAdapted_fst
  obtain ⟨C', hC'⟩ := exists_innerChains A' htw.isSelfAdapted_snd
  have hnest : C.IsNested o ρ := by
    refine C.isNested_of_chart E.draws.1 htw.radius_pos A.radius_pos htw.chart_disc he σ
      (fun x => ?_) hlink
    rw [hσ x]
    cases hb : (σ x).2 <;> simp [Canon.Link.DescendingArcs.endParam, hb, hC] <;> rfl
  have hplace : ∀ x, L'.shadow (A'.comp x.1) (A'.endParam x) =
      (L.without A.circle).shadow (A.arcs.comp x.1) (A.arcs.endParam x) := fun x => by
    have h := congrArg (fun p : Canon.PictureEnd => planeProj p.1)
      ((hσ' (σ.symm x)).symm.trans (hσ (σ.symm x)))
    rw [σ.apply_symm_apply] at h
    exact h
  refine (isRigid_of_innerChains_loop htw.radius_pos hN htw.agree hm
    (crossingless_of_plain A' hA' htw.isSelfAdapted_snd).1 htw.rim htw.rim' hnest (C' := C')
    (fun a => ?_) (fun a => ?_) rfl).isRigidAt (TangleMaps.sameInside_refl _ _ _)
    (TangleMaps.sameInside_refl _ _ _)
  · refine htw.eq_of_chart_eq (C.source_rim a).1 ?_
    rw [(hC' _).1, (hC _).1]
    exact hplace (a, false)
  · refine htw.eq_of_chart_eq (C.target_rim a).1 ?_
    rw [(hC' _).2, (hC _).2]
    exact hplace (a, true)

end FloerLinks.LocalMaps

end
