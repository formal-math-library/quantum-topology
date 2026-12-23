/-
The 3D index along sequences of moves through 1-efficient triangulations.
-/
import Canon.Lemmas.ThreeDIndex.PeripheralBasis
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.Relabelling
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.TwoThree
import Canon.ThreeDIndex.Invariance.Proofs.MoveTransport.ZeroTwo
import Mathlib.RingTheory.OrzechProperty

/-!
# The moves preserve the 3D index

Triangulations connected by 2–3, 3–2, 0–2 and 2–0 moves through 1-efficient triangulations have
isomorphic peripheral homology, and an isomorphism carries the index of one to that of the other.
This holds for every sequence of such moves, whether or not the triangulations are subordinate to a
hyperbolic structure.

## Main results

* `Checks.TetrahedraMoves.exists_addEquiv_of_isMoveConnected`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.MoveTransport

namespace Checks.TetrahedraMoves

/-- An additive relation with exactly one partner on either side is an isomorphism. -/
theorem exists_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (R : AddSubgroup (A × B))
    (h₁ : ∀ a, ∃ b, (a, b) ∈ R) (h₂ : ∀ b, ∃ a, (a, b) ∈ R) (h₃ : ∀ a, (a, 0) ∈ R → a = 0)
    (h₄ : ∀ b, (0, b) ∈ R → b = 0) : ∃ e : A ≃+ B, ∀ a, (a, e a) ∈ R := by
  choose f hf using h₁
  have huniq : ∀ {a b}, (a, b) ∈ R → b = f a := fun {a b} h => by
    have := R.sub_mem h (hf a)
    rw [Prod.mk_sub_mk, sub_self] at this
    exact sub_eq_zero.1 (h₄ _ this)
  let F : A →+ B := AddMonoidHom.mk' f fun a a' => (huniq (R.add_mem (hf a) (hf a'))).symm
  refine ⟨AddEquiv.ofBijective F ⟨(injective_iff_map_eq_zero F).2 fun a ha => h₃ a ?_, fun b => ?_⟩,
    hf⟩
  · have := hf a
    rwa [show f a = 0 from ha] at this
  · obtain ⟨a, ha⟩ := h₂ b
    exact ⟨a, (huniq ha).symm⟩

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'}

/-- Two triangulations have isomorphic peripheral homology and equal indices at corresponding
classes. -/
def HasSameIndex (T : GluedTetrahedra M) (T' : GluedTetrahedra M') : Prop :=
  ∃ e : T.PeripheralHomology ≃+ T'.PeripheralHomology, ∀ x,
    ∃ I, T.IsPeripheralIndex x I ∧ T'.IsPeripheralIndex (e x) I

/-- Read backwards. -/
theorem HasSameIndex.symm (h : HasSameIndex T T') : HasSameIndex T' T := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  obtain ⟨I, h₁, h₂⟩ := he (e.symm x)
  rw [e.apply_symm_apply] at h₂
  exact ⟨I, h₂, h₁⟩

/-- One after the other. -/
theorem HasSameIndex.trans {M'' : Type*} [TopologicalSpace M''] {T'' : GluedTetrahedra M''}
    (h : HasSameIndex T T') (h' : HasSameIndex T' T'') : HasSameIndex T T'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun x => ?_⟩
  obtain ⟨I, h₁, h₂⟩ := he x
  obtain ⟨I', h₃, h₄⟩ := he' (e x)
  obtain ⟨γ, hγ, hx⟩ := h₂.1
  obtain rfl := (h₂.2 γ hγ hx).unique (h₃.2 γ hγ hx)
  exact ⟨I, h₁, h₄⟩

/-- An additive condition on pairs of cycles that has a solution in every class on either side,
identifies boundaries with boundaries and keeps the index gives an isomorphism that keeps it. -/
theorem hasSameIndex_of_pairs (C : AddSubgroup (T.peripheralCycles × T'.peripheralCycles))
    (h₁ : ∀ x : T.PeripheralHomology, ∃ p ∈ C, (p.1 : T.PeripheralHomology) = x)
    (h₂ : ∀ x : T'.PeripheralHomology, ∃ p ∈ C, (p.2 : T'.PeripheralHomology) = x)
    (h₃ : ∀ p ∈ C, (p.1 : T.PeripheralHomology) = 0 ↔ (p.2 : T'.PeripheralHomology) = 0)
    (hI : ∀ p ∈ C, ∃ I, T.IsPeripheralIndex p.1 I ∧ T'.IsPeripheralIndex p.2 I) :
    HasSameIndex T T' := by
  let R : AddSubgroup (T.PeripheralHomology × T'.PeripheralHomology) :=
    C.map ((QuotientAddGroup.mk' _).prodMap (QuotientAddGroup.mk' _))
  obtain ⟨e, he⟩ := exists_addEquiv R
    (fun a => by
      obtain ⟨p, hp, rfl⟩ := h₁ a
      exact ⟨_, p, hp, rfl⟩)
    (fun b => by
      obtain ⟨p, hp, rfl⟩ := h₂ b
      exact ⟨_, p, hp, rfl⟩)
    (fun a ⟨p, hp, ha⟩ =>
      (congrArg Prod.fst ha).symm.trans ((h₃ p hp).2 (congrArg Prod.snd ha)))
    (fun b ⟨p, hp, hb⟩ =>
      (congrArg Prod.snd hb).symm.trans ((h₃ p hp).1 (congrArg Prod.fst hb)))
  refine ⟨e, fun x => ?_⟩
  obtain ⟨p, hp, hx⟩ := he x
  obtain ⟨I, h, h'⟩ := hI p hp
  have h₁ : (p.1 : T.PeripheralHomology) = x := congrArg Prod.fst hx
  have h₂ : (p.2 : T'.PeripheralHomology) = e x := congrArg Prod.snd hx
  exact ⟨I, h₁ ▸ h, h₂ ▸ h'⟩

/-- A renumbering keeps the index. -/
theorem hasSameIndex_of_isRelabelling {T₁ : GluedTetrahedra M} (hT : T.IsTorusCusped)
    (hT' : T₁.IsTorusCusped) (hE : T.IsOneEfficient) (hE' : T₁.IsOneEfficient)
    (h : T.IsRelabelling T₁) : HasSameIndex T T₁ := by
  obtain ⟨e, σ, hσ, hg⟩ := h
  let R : Renumbering T T₁ := ⟨e, σ, hσ, fun t a => (hg t a).1, fun t a => (hg t a).2⟩
  let C : AddSubgroup (T.peripheralCycles × T₁.peripheralCycles) :=
    { carrier := {p | ∀ t a b, p.2.1 (R.tet t) (R.num t a) (R.num t b) = p.1.1 t a b}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun hp hq t a b => congrArg₂ (· + ·) (hp t a b) (hq t a b)
      neg_mem' := fun hp t a b => congrArg Neg.neg (hp t a b) }
  refine hasSameIndex_of_pairs C (fun x => ?_) (fun x => ?_) (fun p hp => ?_) fun p hp =>
    exists_isPeripheralIndex_of_renumbering R hT hT' hE hE' hp
  · obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨(φ, ⟨_, R.symm.pullFlux_mem hT'.1.1 φ.2⟩), fun t a b => by
      simp [Renumbering.pullFlux, Renumbering.symm], rfl⟩
  · obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨(⟨_, R.pullFlux_mem hT.1.1 φ.2⟩, φ), fun _ _ _ => rfl, rfl⟩
  · rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_addSubgroupOf]
    have e₁ : R.pullFlux p.2.1 = p.1.1 := funext fun t => funext fun a => funext fun b => hp t a b
    have e₂ : R.symm.pullFlux p.1.1 = p.2.1 := by
      rw [← e₁]
      funext t a b
      simp [Renumbering.pullFlux, Renumbering.symm]
    exact ⟨fun h => e₂ ▸ R.symm.mem_peripheralBoundaries h,
      fun h => e₁ ▸ R.mem_peripheralBoundaries h⟩

/-- A 0–2 move keeps the index. -/
theorem hasSameIndex_of_zeroTwoMove (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped)
    (hE : T.IsOneEfficient) (hE' : T'.IsOneEfficient) (m : ZeroTwoMove T T') :
    HasSameIndex T T' := by
  let C : AddSubgroup (T.peripheralCycles × T'.peripheralCycles) :=
    { carrier := {p | ∀ t a b, p.2.1 (m.keep t).1 a b = p.1.1 t a b}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun hp hq t a b => congrArg₂ (· + ·) (hp t a b) (hq t a b)
      neg_mem' := fun hp t a b => congrArg Neg.neg (hp t a b) }
  have hid : ∀ p ∈ C, m.Identifies p.1 p.2 := fun p hp => ⟨p.1, p.2, rfl, rfl, hp⟩
  have h0 : m.Identifies 0 0 := hid 0 (zero_mem C)
  refine hasSameIndex_of_pairs C (fun x => ?_) (fun x => ?_)
    (fun p hp => ⟨fun h => ?_, fun h => ?_⟩)
    fun p hp => exists_isPeripheralIndex_of_identifies hT hT' hE hE' (hid p hp)
  · obtain ⟨x', ⟨φ, φ', hφ, -, h⟩, -⟩ := (m.existsUnique_identifies hT.1 hT'.1).1 x
    exact ⟨(φ, φ'), h, hφ⟩
  · obtain ⟨x', ⟨φ, φ', -, hφ, h⟩, -⟩ := (m.existsUnique_identifies hT.1 hT'.1).2 x
    exact ⟨(φ, φ'), h, hφ⟩
  · exact ((m.existsUnique_identifies hT.1 hT'.1).1 0).unique (h ▸ hid p hp) h0
  · exact ((m.existsUnique_identifies hT.1 hT'.1).2 0).unique (h ▸ hid p hp) h0

/-! ### The 2–3 move -/

/-- The peripheral homology has two coordinates for every cusp. -/
theorem exists_coordinates (hT : T.IsTorusCusped) :
    Nonempty ((T.Cusp → ℤ × ℤ) ≃+ T.PeripheralHomology) := by
  obtain ⟨μ, lam, -, hb⟩ := hT.exists_isPeripheralBasis
  let F : (T.Cusp → ℤ × ℤ) →+ T.PeripheralHomology :=
    { toFun := fun c => ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass)
      map_zero' := by simp
      map_add' := fun c c' => by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zsmul]
        abel }
  exact ⟨AddEquiv.ofBijective F hb⟩

/-- A surjective homomorphism between groups with coordinates is injective if the source has at
most as many. -/
theorem injective_of_surjective {A B ι κ : Type*} [AddCommGroup A] [AddCommGroup B] [Finite ι]
    (eA : (ι → ℤ × ℤ) ≃+ A) (eB : (κ → ℤ × ℤ) ≃+ B) {s : ι → κ} (hs : Function.Surjective s)
    {f : B →+ A} (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨r, hr⟩ := hs.hasRightInverse
  have : Module.Finite ℤ A := Module.Finite.equiv eA.toIntLinearEquiv
  let g : A →+ B := eB.toAddMonoidHom.comp
    ((AddMonoidHom.mk' (fun c : ι → ℤ × ℤ => c ∘ r) fun _ _ => rfl).comp eA.symm.toAddMonoidHom)
  have hc : Function.Surjective fun c : ι → ℤ × ℤ => c ∘ r := hr.injective.surjective_comp_right
  have hg : Function.Surjective g := eB.surjective.comp (hc.comp eA.symm.surjective)
  have hfg : Function.Injective (f.comp g).toIntLinearMap :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hf.comp hg)
  intro b b' hbb
  obtain ⟨a, rfl⟩ := hg b
  obtain ⟨a', rfl⟩ := hg b'
  exact congrArg g (hfg hbb)

/-- A 2–3 move makes no new cusp. -/
theorem exists_surjective_cusp (m : TwoThreeMove T T') :
    ∃ s : T.Cusp → T'.Cusp, Function.Surjective s := by
  refine ⟨Quot.lift m.cuspImage ?_, fun c => ?_⟩
  · rintro ⟨t, a⟩ y ⟨f, ht, ha, rfl⟩
    simp only at ht ha
    subst ht
    have e := (m.image_neighbourSide (T.side (f, false))).2 a ha
    rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at e
    exact e.symm
  · obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep c
    by_cases ht : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := ht
      obtain ⟨j, hj⟩ := (by decide : ∀ v : Fin 5, ∃ j, v ≠ missedOld j) (m.newLabel k a)
      refine ⟨T.cuspAt (m.oldTet j) (m.oldVertex j (m.newLabel k a)), ?_⟩
      refine (m.cuspImage_oldTet _ _).trans ?_
      rw [m.oldLabel_oldVertex hj, ← m.newCusp_eq (m.newLabel_ne k a), m.newVertex_newLabel]
      rfl
    · obtain ⟨u, hu⟩ := m.keep.surjective ⟨t, ht⟩
      obtain rfl : (m.keep u).1 = t := congrArg Subtype.val hu
      exact ⟨T.cuspAt u.1 a, m.cuspImage_keep u a⟩

/-- The pairs of cycles with equal fluxes on corresponding sides of a 2–3 move. -/
def sidePairs (m : TwoThreeMove T T') :
    AddSubgroup (T.peripheralCycles × T'.peripheralCycles) where
  carrier := {p | ∀ x x' σ, m.SideCorr x x' σ → ∀ a, a ≠ x.2 →
    p.2.1 x'.1 (σ a) x'.2 = p.1.1 x.1 a x.2}
  zero_mem' := fun _ _ _ _ _ _ => rfl
  add_mem' := fun hp hq x x' σ h a ha =>
    congrArg₂ (· + ·) (hp x x' σ h a ha) (hq x x' σ h a ha)
  neg_mem' := fun hp x x' σ h a ha => congrArg Neg.neg (hp x x' σ h a ha)

/-- In such a pair the first cycle is a boundary exactly when the second is. -/
theorem mk_eq_zero_iff_of_mem_sidePairs (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped)
    (m : TwoThreeMove T T') {p : T.peripheralCycles × T'.peripheralCycles} (hp : p ∈ sidePairs m) :
    (p.1 : T.PeripheralHomology) = 0 ↔ (p.2 : T'.PeripheralHomology) = 0 := by
  have hback : ∀ p ∈ sidePairs m, (p.2 : T'.PeripheralHomology) = 0 →
      (p.1 : T.PeripheralHomology) = 0 := fun p hp h => by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h ⊢
    exact mem_peripheralBoundaries_of_sideCorr hT.1 p.1.2 h hp
  refine ⟨fun h => ?_, hback p hp⟩
  -- the classes after the move map onto those before it
  have hex : ∀ x : T'.PeripheralHomology, ∃ q ∈ sidePairs m, (q.2 : T'.PeripheralHomology) = x :=
    fun x => by
      obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨φ, hφ⟩ := exists_cycle_sideCorr (m := m) hT.1.1 φ'
      exact ⟨(φ, φ'), hφ, rfl⟩
  choose q hq hqx using hex
  have huniq : ∀ r ∈ sidePairs m, ((q r.2).1 : T.PeripheralHomology) = r.1 := fun r hr => by
    have h0 := hback _ ((sidePairs m).sub_mem (hq r.2) hr) (by
      rw [Prod.snd_sub, QuotientAddGroup.mk_sub, hqx, sub_self])
    rwa [Prod.fst_sub, QuotientAddGroup.mk_sub, sub_eq_zero] at h0
  let f : T'.PeripheralHomology →+ T.PeripheralHomology :=
    AddMonoidHom.mk' (fun x => ((q x).1 : T.PeripheralHomology)) fun x y => by
      have := huniq _ ((sidePairs m).add_mem (hq x) (hq y))
      rw [Prod.snd_add, QuotientAddGroup.mk_add, hqx, hqx] at this
      exact this
  have hf : Function.Surjective f := fun x => by
    obtain ⟨γ, -, rfl⟩ := exists_essential_homologyClass hT.1 x
    exact ⟨(m.induced γ hT'.1.2).homologyClass, huniq (⟨_, γ.sideFlux_mem_peripheralCycles⟩,
      ⟨_, (m.induced γ hT'.1.2).sideFlux_mem_peripheralCycles⟩)
        fun x x' σ hc a ha => sideFlux_induced γ hT'.1.2 hc ha⟩
  obtain ⟨s, hs⟩ := exists_surjective_cusp m
  have hinj := injective_of_surjective (exists_coordinates hT).some (exists_coordinates hT').some
    hs hf
  exact (injective_iff_map_eq_zero f).1 hinj _ ((huniq p hp).trans h)

/-- A 2–3 move keeps the index. -/
theorem hasSameIndex_of_twoThreeMove (hT : T.IsTorusCusped) (hT' : T'.IsTorusCusped)
    (hE : T.IsOneEfficient) (hE' : T'.IsOneEfficient) (m : TwoThreeMove T T') :
    HasSameIndex T T' := by
  -- an essential multicurve and the one that it induces
  have hex : ∀ x : T.PeripheralHomology, ∃ p ∈ sidePairs m, (p.1 : T.PeripheralHomology) = x ∧
      ∃ I, T.IsPeripheralIndex p.1 I ∧ T'.IsPeripheralIndex p.2 I := fun x => by
    obtain ⟨γ, hγ, rfl⟩ := exists_essential_homologyClass hT.1 x
    have hγ' : (m.induced γ hT'.1.2).IsEssential := isEssential_induced hT.1 hT'.1 hγ
    obtain ⟨I, hI, hI'⟩ := m.exists_isIndexSum hT hT' hE hE' (m.isInduced_induced γ hT'.1.2)
    exact ⟨(⟨_, γ.sideFlux_mem_peripheralCycles⟩,
      ⟨_, (m.induced γ hT'.1.2).sideFlux_mem_peripheralCycles⟩),
      fun x x' σ hc a ha => sideFlux_induced γ hT'.1.2 hc ha, rfl, I,
      ⟨⟨γ, hγ, rfl⟩, fun δ hδ hx => hT.isIndexSum_of_homologyClass_eq hγ hδ hx.symm hI⟩,
      ⟨_, hγ', rfl⟩, fun δ hδ hx => hT'.isIndexSum_of_homologyClass_eq hγ' hδ hx.symm hI'⟩
  refine hasSameIndex_of_pairs (sidePairs m) (fun x => ?_) (fun x => ?_)
    (fun p hp => mk_eq_zero_iff_of_mem_sidePairs hT hT' m hp) fun p hp => ?_
  · obtain ⟨p, hp, hx, -⟩ := hex x
    exact ⟨p, hp, hx⟩
  · obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨φ, hφ⟩ := exists_cycle_sideCorr (m := m) hT.1.1 φ'
    exact ⟨(φ, φ'), hφ, rfl⟩
  · obtain ⟨r, hr, hx, I, h, h'⟩ := hex p.1
    have h0 := (mk_eq_zero_iff_of_mem_sidePairs hT hT' m ((sidePairs m).sub_mem hr hp)).1 (by
      rw [Prod.fst_sub, QuotientAddGroup.mk_sub, hx, sub_self])
    rw [Prod.snd_sub, QuotientAddGroup.mk_sub, sub_eq_zero] at h0
    exact ⟨I, hx ▸ h, h0 ▸ h'⟩

/-- **The moves preserve the 3D index.** If two triangulations are connected by 2–3, 3–2, 0–2 and
2–0 moves through 1-efficient triangulations, an isomorphism of their peripheral homology carries
the index of one to that of the other, which exists at every class. -/
theorem exists_addEquiv_of_isMoveConnected {T₁ : GluedTetrahedra M} (h : T.IsMoveConnected T₁) :
    ∃ e : T.PeripheralHomology ≃+ T₁.PeripheralHomology, ∀ x,
      ∃ I, T.IsPeripheralIndex x I ∧ T₁.IsPeripheralIndex (e x) I := by
  obtain ⟨⟨hT, hE⟩, h⟩ := h
  change HasSameIndex T T₁
  induction h with
  | refl =>
    exact hasSameIndex_of_isRelabelling hT hT hE hE ⟨Equiv.refl _, fun _ => 1, fun _ => by simp,
      fun _ _ => by simp⟩
  | tail _ hstep ih =>
    obtain ⟨⟨h₁, e₁⟩, ⟨h₂, e₂⟩, hm⟩ := hstep
    refine ih.trans ?_
    rcases hm with hm | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩ | ⟨⟨m⟩⟩
    · exact hasSameIndex_of_isRelabelling h₁ h₂ e₁ e₂ hm
    · exact hasSameIndex_of_twoThreeMove h₁ h₂ e₁ e₂ m
    · exact (hasSameIndex_of_twoThreeMove h₂ h₁ e₂ e₁ m).symm
    · exact hasSameIndex_of_zeroTwoMove h₁ h₂ e₁ e₂ m
    · exact (hasSameIndex_of_zeroTwoMove h₂ h₁ e₂ e₁ m).symm

end Checks.TetrahedraMoves

end
