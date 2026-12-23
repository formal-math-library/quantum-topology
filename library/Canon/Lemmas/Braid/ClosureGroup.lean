/-
The group of a framed braid closure, read on its word: meridians at the strands, parallels at
the loops of the components.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraidEmptyWord
import Canon.Lemmas.Braid.ClosedBraidParallel
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.LinkingMatrixSelf
import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.QuantumInvariant.ClosureSurgery

/-!
# The group of a framed closure

For the framed closure of a braid word and a tube whose parallels have the framings as linking
numbers, the group of the link has a presentation by the Artin relators in which the inverses of
the generators are meridians and a homomorphism kills a parallel exactly when it kills the loop
word of a strand of the component.  The closed braid of a non-empty word has this property; an
isotopy keeps it; the empty word is reduced to a cancelling pair of letters, and on one strand to
the fact that the group of the unknot is cyclic.

## Main results

* `Braid.IsFramedClosure.exists_mulEquiv_peripheral`.
-/

open scoped Manifold ContDiff
open Metric unitInterval FundamentalGroup

noncomputable section

namespace Knot.Link

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {m N : ℕ}

/-- At every base point the group of `L` is presented by `rels` so that, whenever `P i k`, the
inverse of the generator `k` is a meridian of the component `i` and a homomorphism kills the
parallel of `T` at `i` exactly when it kills the word `b k`. -/
def HasPeripheralPresentation (L : Link (𝓡 3) S3 m) (T : Tube L)
    (rels : Set (FreeGroup (Fin N))) (P : Fin m → Fin N → Prop)
    (b : Fin N → FreeGroup (Fin N)) : Prop :=
  ∀ x : L.complement, ∃ E : PresentedGroup rels ≃* FundamentalGroup L.complement x,
    (∀ i k, P i k → L.IsMeridian i (E (PresentedGroup.of k))⁻¹) ∧
    ∀ (i : Fin m) (γ : C(Circle, L.complement)),
      (∀ t : ℝ, (γ (Circle.exp t) : S3) = T i (t, 1)) → ∀ k, P i k →
      ∀ (G : Type) [Group G] (Ψ : FundamentalGroup L.complement x →* G),
        KillsLoop Ψ γ ↔ Ψ (E (PresentedGroup.mk rels (b k))) = 1

variable {L : Link (𝓡 3) S3 m}

/-- **Peripheral presentations pass through isotopies**, for the tubes whose parallels have given
linking numbers. -/
theorem IsotopicB.hasPeripheralPresentation {L' : Link (𝓡 3) S3 m} (h : L.IsotopicB L')
    {rels : Set (FreeGroup (Fin N))} {P : Fin m → Fin N → Prop}
    {b : Fin N → FreeGroup (Fin N)} {a : Fin m → ℤ}
    (H : ∀ T' : Tube L', (∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = a i) →
      L'.HasPeripheralPresentation T' rels P b)
    (T : Tube L) (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = a i) :
    L.HasPeripheralPresentation T rels P b := by
  intro x
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := h.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (φ 1) = L' := Link.ext hφ1
  have hΦ := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family φ hφ hφ0 1
  have hlk : ∀ i, ((T.mapDiffeo (φ 1)).corePair i).sphereLinkingNumber 0 1 = a i := fun i => by
    rw [show (T.mapDiffeo (φ 1)).corePair i = (T.corePair i).mapDiffeo (φ 1) from
      Link.ext fun j t => rfl, sphereLinkingNumber_mapDiffeo _ _ hΦ, hT]
  obtain ⟨x', rfl⟩ := (L.mapDiffeoComplementHomeomorph (φ 1)).surjective x
  obtain ⟨E', hmer, hpar⟩ := H _ hlk x'
  set c : C((L.mapDiffeo (φ 1)).complement, L.complement) :=
    ⟨L.mapDiffeoComplementHomeomorph (φ 1), Homeomorph.continuous _⟩ with hc
  let e := MulEquiv.ofBijective (FundamentalGroup.map c x')
    (map_homeomorph_bijective (L.mapDiffeoComplementHomeomorph (φ 1)) x')
  refine ⟨E'.trans e, fun i k hik => ?_, fun i γ hγ k hik G _ Ψ => ?_⟩
  · have h1 := IsMeridian.map_mapDiffeoComplementHomeomorph hΦ (hmer i k hik)
    rwa [map_inv] at h1
  · let γ' : C(Circle, (L.mapDiffeo (φ 1)).complement) :=
      ⟨(L.mapDiffeoComplementHomeomorph (φ 1)).symm ∘ γ,
        (L.mapDiffeoComplementHomeomorph (φ 1)).symm.continuous.comp γ.continuous⟩
    have hcγ : c.comp γ' = γ :=
      ContinuousMap.ext fun z => (L.mapDiffeoComplementHomeomorph (φ 1)).apply_symm_apply (γ z)
    have hγ' : ∀ t : ℝ, (γ' (Circle.exp t) : S3) = T.mapDiffeo (φ 1) i (t, 1) := fun t =>
      congrArg (φ 1) (hγ t)
    rw [MulEquiv.trans_apply]
    refine Iff.trans ⟨fun hk => ?_, fun hk => ?_⟩
      (hpar i γ' hγ' k hik G (Ψ.comp (FundamentalGroup.map c x')))
    · exact KillsLoop.comp_map c (hcγ.symm ▸ hk)
    · have := (L.mapDiffeo (φ 1)).pathConnectedSpace_complement_sphere
      exact hcγ ▸ hk.of_comp_map c

end Knot.Link

namespace Braid

open ClosedBraid Knot ReshetikhinTuraev

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} {f : Fin m → Fin n}

/-- A letter followed by its inverse has loop words that are trivial. -/
theorem loopWord_cancel (i : Fin (n - 1)) (k : Fin n) :
    Dichromatic.loopWord [(i, true), (i, false)] k = 1 := by
  refine List.prod_eq_one fun g hg => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
  generalize (strandPerm [(i, true), (i, false)])^[j] k = l
  let p : Fin n := ⟨i.val, by omega⟩
  let q : Fin n := ⟨i.val + 1, by omega⟩
  rw [strandConjugator_cons, strandConjugator_cons, strandConjugator_nil, artinWordEquiv_nil,
    mul_one]
  by_cases hl : l.val = i.val
  · obtain rfl : l = p := Fin.ext hl
    have hq : (BraidGroup.adjSwap n i p).val = i.val + 1 :=
      congrArg Fin.val (Equiv.swap_apply_left p q)
    rw [artinWordEquiv_cons, artinWordEquiv_nil]
    simp [letterConjugator, p, artinLetterEquiv_false, BraidGroup.adjSwap]
  · have hq : (BraidGroup.adjSwap n i l).val ≠ i.val + 1 := fun h => hl (by
      have h' : BraidGroup.adjSwap n i l = q := Fin.ext h
      rw [show BraidGroup.adjSwap n i = Equiv.swap p q from rfl, Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_right] at h'
      exact congrArg Fin.val h')
    simp [letterConjugator, hl, hq]

/-- The diagonal of the linking matrix of the closure of a cancelling pair vanishes. -/
theorem linkingMatrix_self_cancel (hf : ∀ k : Fin n, ∃! c : Fin m,
    (strandPerm ([] : List (Fin (n - 1) × Bool))).SameCycle (f c) k) (i : Fin (n - 1)) (c : Fin m) :
    linkingMatrix [(i, true), (i, false)] (Component.mk _ (f c)) (Component.mk _ (f c)) = 0 := by
  rw [← strandPerm_cancel i true, Bool.not_true] at hf
  choose lab hlab huniq using hf
  have hσ : ∀ k, lab (strandPerm [(i, true), (i, false)] k) = lab k := fun k =>
    (huniq _ (lab k) ((Equiv.Perm.sameCycle_apply_right).2 (hlab k))).symm
  rw [linkingMatrix_self_eq_weightedExponent (fun k => ⟨lab k, hlab k, huniq k⟩) hσ
    (fun c => (huniq (f c) c (Equiv.Perm.SameCycle.refl _ _)).symm) c]
  simp only [weightedExponent_cons, weightedExponent_nil, add_zero, Function.comp_apply,
    if_true, Bool.false_eq_true, if_false]
  simp only [BraidGroup.adjSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- The loop word of the empty word is trivial. -/
theorem loopWord_nil (k : Fin n) :
    Dichromatic.loopWord ([] : List (Fin (n - 1) × Bool)) k = 1 := by
  simp [Dichromatic.loopWord]

/-- The closed braid of the empty word on no strands. -/
theorem IsClosedBraidFrom.hasPeripheralPresentation_zero
    {w : List (Fin (0 - 1) × Bool)} {f : Fin m → Fin 0}
    (hL : IsClosedBraidFrom w f L) (T : Knot.Tube L.toSphere) :
    L.toSphere.HasPeripheralPresentation T (Set.range (artinRelator w))
      (fun c k => (strandPerm w).SameCycle (f c) k) (Dichromatic.loopWord w) := by
  intro x
  have : Subsingleton (PresentedGroup (Set.range (artinRelator w))) :=
    PresentedGroup.mk_surjective _ |>.subsingleton
  have : Subsingleton (FundamentalGroup L.toSphere.complement x) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      have huniv : (L.toSphere.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          Set.univ :=
        Set.eq_univ_of_forall fun y => (L.toSphere.mem_complement y).2 fun i => i.elim0
      let h := (Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _)
      exact (map_homeomorph_bijective h x).1.subsingleton
    · exact (f ⟨0, hm⟩).elim0
  exact ⟨MulEquiv.ofBijective (1 : _ →* _) ⟨fun a b _ => Subsingleton.elim a b,
    fun a => ⟨1, Subsingleton.elim _ _⟩⟩, fun i => (f i).elim0, fun i => (f i).elim0⟩

/-- The closed braid of a non-empty word. -/
theorem IsClosedBraidFrom.hasPeripheralPresentation_of_ne_nil (hw : w ≠ [])
    (hL : IsClosedBraidFrom w f L) (T : Knot.Tube L.toSphere)
    (hT : ∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
      linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c))) :
    L.toSphere.HasPeripheralPresentation T (Set.range (artinRelator w))
      (fun c k => (strandPerm w).SameCycle (f c) k) (Dichromatic.loopWord w) := fun x => by
  obtain ⟨E, h1, h2⟩ := hL.exists_mulEquiv_peripheral hw T hT x
  exact ⟨E, h1, fun i γ hγ k hk G _ Ψ => h2 i γ hγ k hk Ψ⟩

/-- The empty word on at least two strands, through a cancelling pair of letters. -/
theorem IsClosedBraidFrom.hasPeripheralPresentation_nil (i : Fin (n - 1))
    (hL : IsClosedBraidFrom ([] : List (Fin (n - 1) × Bool)) f L) (T : Knot.Tube L.toSphere)
    (hT : ∀ c, (T.corePair c).sphereLinkingNumber 0 1 = 0) :
    L.toSphere.HasPeripheralPresentation T
      (Set.range (artinRelator ([] : List (Fin (n - 1) × Bool))))
      (fun c k => (strandPerm ([] : List (Fin (n - 1) × Bool))).SameCycle (f c) k)
      (Dichromatic.loopWord []) := by
  obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_append_cancel i true
  rw [List.nil_append, Bool.not_true] at hL'
  refine hiso.toSphere.hasPeripheralPresentation (a := fun _ => 0) (fun T' hT' => ?_) T hT
  have h := hL'.hasPeripheralPresentation_of_ne_nil (List.cons_ne_nil _ _) T' fun c =>
    (hT' c).trans (linkingMatrix_self_cancel hL.1 i c).symm
  have hσ : strandPerm [(i, true), (i, false)] = strandPerm ([] : List (Fin (n - 1) × Bool)) :=
    strandPerm_cancel i true
  have hr : artinRelator [(i, true), (i, false)] =
      artinRelator ([] : List (Fin (n - 1) × Bool)) :=
    artinRelator_cancel i true
  have hb : Dichromatic.loopWord [(i, true), (i, false)] =
      Dichromatic.loopWord ([] : List (Fin (n - 1) × Bool)) :=
    funext fun k => (loopWord_cancel i k).trans (loopWord_nil k).symm
  rwa [hσ, hr, hb] at h

/-- The closed braid on one strand: the group of the unknot is cyclic, and the parallel with
linking number `0` is trivial. -/
theorem IsClosedBraidFrom.hasPeripheralPresentation_one {f : Fin m → Fin 1}
    (hL : IsClosedBraidFrom ([] : List (Fin (1 - 1) × Bool)) f L) (T : Knot.Tube L.toSphere)
    (hT : ∀ c, (T.corePair c).sphereLinkingNumber 0 1 = 0) :
    L.toSphere.HasPeripheralPresentation T
      (Set.range (artinRelator ([] : List (Fin (1 - 1) × Bool))))
      (fun c k => (strandPerm ([] : List (Fin (1 - 1) × Bool))).SameCycle (f c) k)
      (Dichromatic.loopWord []) := by
  intro x
  obtain ⟨c₀, hc₀, huniq⟩ := hL.1 0
  have hm : ∀ c, c = c₀ := fun c => huniq c (by
    show Equiv.Perm.SameCycle _ (f c) 0
    rw [Subsingleton.elim (f c) 0])
  obtain ⟨L', hL', hiso⟩ := hL.exists_isotopic_stabilised ⟨0, by omega⟩ rfl true
  rw [List.map_nil, List.nil_append] at hL'
  -- the group is generated by the inverse of a meridian
  let w' : List (Fin (1 + 1 - 1) × Bool) := [(⟨0, by omega⟩, true)]
  have key : ∀ x' : L'.toSphere.complement,
      ∃ E' : PresentedGroup (Set.range (artinRelator w')) ≃*
          FundamentalGroup L'.toSphere.complement x',
        ∀ (c : Fin m) (g : PresentedGroup (Set.range (artinRelator w'))),
          g = (PresentedGroup.of 0)⁻¹ → L'.toSphere.IsMeridian c (E' g) := by
    intro x'
    obtain ⟨E', hE'⟩ :=
      hL'.exists_mulEquiv_presentedGroup_isMeridian (List.cons_ne_nil _ _) x'
    refine ⟨E', fun c g hg => ?_⟩
    subst hg
    rw [map_inv]
    refine hE' c 0 ?_
    rw [show Fin.castSucc (f c) = (0 : Fin (1 + 1)) by
      rw [Subsingleton.elim (f c) 0]; rfl]
  obtain ⟨E, hE⟩ := hiso.toSphere.exists_mulEquiv_isMeridian _ key x
  set g : FundamentalGroup L.toSphere.complement x := E (PresentedGroup.of 0) with hg
  have hmer : L.toSphere.IsMeridian c₀ g⁻¹ := by
    simpa [hg] using hE c₀ _ rfl
  have hgen : ∀ y, y ∈ Subgroup.zpowers g := by
    have hof : ∀ k, (PresentedGroup.of k : PresentedGroup (Set.range (artinRelator w'))) =
        PresentedGroup.of 0 := by
      intro k
      fin_cases k
      · rfl
      · have h1 : artinWordEquiv w' (FreeGroup.of 1) = FreeGroup.of (0 : Fin (1 + 1)) := by
          rw [artinWordEquiv_cons, artinLetterEquiv_true, artinWordEquiv_nil]
          exact FreeGroup.artinHom_of_right (by simp)
        have h2 : PresentedGroup.mk (Set.range (artinRelator w')) (artinRelator w' 1) = 1 :=
          PresentedGroup.one_of_mem ⟨1, rfl⟩
        rw [artinRelator, h1, map_mul, map_inv] at h2
        exact inv_mul_eq_one.1 h2
    intro y
    obtain ⟨z, rfl⟩ := E.surjective y
    have : z ∈ Subgroup.zpowers (PresentedGroup.of 0 :
        PresentedGroup (Set.range (artinRelator w'))) :=
      PresentedGroup.generated_by _ _ (fun k => hof k ▸ Subgroup.mem_zpowers _) z
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
    exact ⟨j, (map_zpow E _ j).symm⟩
  -- an oriented tube with the same parallels
  obtain ⟨cb, ho⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T₁ := T.conjOn cb
  have := L.toSphere.pathConnectedSpace_complement_sphere
  let q : Path (T₁.basePoint c₀) x := PathConnectedSpace.somePath _ _
  obtain ⟨χ, hχm, hχp⟩ := T₁.exists_monoidHom_meridian_parallel ho c₀ q
  have hχg : ∀ j : ℤ, χ (g ^ j) = Multiplicative.ofAdd (-j) := fun j => by
    have h := hχm c₀ _ hmer
    rw [if_pos rfl, map_inv, inv_eq_iff_eq_inv] at h
    rw [map_zpow, h, ← ofAdd_neg, ← ofAdd_zsmul]
    simp
  let ι : PresentedGroup (Set.range (artinRelator ([] : List (Fin (1 - 1) × Bool)))) →*
      FundamentalGroup L.toSphere.complement x :=
    PresentedGroup.toGroup (f := fun _ => g) (by
      rintro r ⟨k, rfl⟩
      rw [artinRelator, artinWordEquiv_nil, inv_mul_cancel, map_one])
  have hι : ∀ k, ι (PresentedGroup.of k) = g := fun k => PresentedGroup.toGroup.of _
  have hbij : Function.Bijective ι := by
    refine ⟨(injective_iff_map_eq_one ι).2 fun z hz => ?_, fun y => ?_⟩
    · have : z ∈ Subgroup.zpowers (PresentedGroup.of 0 :
          PresentedGroup (Set.range (artinRelator ([] : List (Fin (1 - 1) × Bool))))) :=
        PresentedGroup.generated_by _ _
          (fun k => Subsingleton.elim k (0 : Fin 1) ▸ Subgroup.mem_zpowers _) z
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
      rw [map_zpow, hι] at hz
      have h0 : Multiplicative.ofAdd (-j) = Multiplicative.ofAdd 0 := by
        rw [← hχg, hz, map_one, ofAdd_zero]
      have : j = 0 := by simpa using h0
      rw [this, zpow_zero]
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen y)
      exact ⟨PresentedGroup.of 0 ^ j, by rw [map_zpow, hι]⟩
  refine ⟨MulEquiv.ofBijective ι hbij, fun c k _ => ?_, fun c γ hγ k _ G _ Ψ => ?_⟩
  · rw [hm c]
    exact (hι k).symm ▸ hmer
  · refine iff_of_true ?_ (by rw [loopWord_nil, map_one, map_one, map_one])
    obtain rfl := hm c
    -- the parallel is trivial, having winding number `0`
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
      (hgen (fundamentalGroupMulEquivOfPath q (T₁.parallelClass c)))
    rw [← hj, hχg, T.corePair_conjOn cb c, hT] at hχp
    have h0 : j = 0 := by simpa using hχp
    have hγ1 : γ 1 = T₁.basePoint c := by
      apply Subtype.ext
      have h := hγ 0
      rw [Circle.exp_zero] at h
      rw [h]
      exact (T.conjOn_apply_one cb c 0).symm
    refine KillsLoop.of_representsLoop
      (g₀ := fundamentalGroupMulEquivOfPath q (T₁.parallelClass c))
      ⟨q.symm.trans ((Path.refl (γ 1)).cast hγ1.symm rfl), ?_⟩ (by
        rw [← hj, h0, zpow_zero, map_one])
    rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_symm_apply]
    refine fundamentalGroupMulEquivOfPath_cast_refl hγ1.symm _ _ fun s => Subtype.ext ?_
    rw [T₁.coe_torusLoop_zero_one, T.conjOn_apply_one]
    exact (hγ _).symm

/-- **The group of a framed closure, read on the word.**  At every base point the group of the
link is presented by the Artin relators, the inverses of the generators are meridians, and for a
tube with the framings as linking numbers a homomorphism kills a parallel exactly when it kills
the loop word of a strand of the component. -/
theorem IsFramedClosure.exists_mulEquiv_peripheral {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (he : IsFramedClosure w L e) (T : Knot.Tube L.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    L.toLink.HasPeripheralPresentation T (Set.range (artinRelator w))
      (fun i k => e i = Component.mk w k) (Dichromatic.loopWord w) := by
  obtain ⟨f, L₀, hL₀, hiso, he', hfr⟩ := he
  have hP : (fun (i : Fin m) (k : Fin n) => e i = Component.mk w k) =
      fun i k => (strandPerm w).SameCycle (f i) k :=
    funext fun i => funext fun k => propext (by rw [he']; exact Quotient.eq)
  rw [hP]
  refine hiso.hasPeripheralPresentation
    (a := fun i => linkingMatrix w (Component.mk w (f i)) (Component.mk w (f i)))
    (fun T' hT' => ?_) T fun i => (hT i).trans ((hfr i).trans (by rw [he']))
  rcases eq_or_ne w [] with rfl | hw
  · have h0 : ∀ c, (T'.corePair c).sphereLinkingNumber 0 1 = 0 := fun c =>
      (hT' c).trans (linkingMatrix_self_nil hL₀.1 c)
    obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · exact hL₀.hasPeripheralPresentation_zero T'
    · exact hL₀.hasPeripheralPresentation_one T' h0
    · exact hL₀.hasPeripheralPresentation_nil ⟨0, by omega⟩ T' h0
  · exact hL₀.hasPeripheralPresentation_of_ne_nil hw T' hT'

end Braid

end
