import Canon.Lemmas.DefectTQFT.AGS.HandleTwists
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.GenericPoint
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.UniversalTuple

/-!
# The loops of the standard graph in the doubled disc with holes

A tuple of loops round and across the holes gives a homomorphism from the free group on the loops
of the standard graph: with the standard generators `a i`, `b i` of the tuple it sends the first
loop of the handle `i` to the inverse of `b i` and the second to `b i * (a i)⁻¹ * (b i)⁻¹`.  Then
the word around the cilium goes to the product of the commutators, and the rules of the twists
round a hole, across a hole and over a gap become the handle twists.

## Main definitions

* `DefectTQFT.AGS.tupleMarking P`: the homomorphism.

## Main results

* `DefectTQFT.AGS.tupleMarking_boundaryWord`
* `DefectTQFT.AGS.surjective_tupleMarking`, `DefectTQFT.AGS.ker_tupleMarking`
* `DefectTQFT.AGS.map_tupleMarking_twistA`, `DefectTQFT.AGS.map_tupleMarking_twistB`,
  `DefectTQFT.AGS.map_tupleMarking_twistGap`
-/

open Function
open Canon.CharacterVariety.HandlebodyDensity Canon.SurfaceWord
open scoped commutatorElement

noncomputable section

namespace DefectTQFT.AGS

variable {G : Type*} [Group G] {g : ℕ}

/-- The images of the loops of the standard graph. -/
def tupleMarking (P : Tuple G) : FreeGroup (Fin (2 * g)) →* G :=
  FreeGroup.lift fun m =>
    if (m : ℕ) % 2 = 0 then (P.standard g (⟨(m : ℕ) / 2, by omega⟩, 1))⁻¹
    else P.standard g (⟨(m : ℕ) / 2, by omega⟩, 1) *
      (P.standard g (⟨(m : ℕ) / 2, by omega⟩, 0))⁻¹ *
      (P.standard g (⟨(m : ℕ) / 2, by omega⟩, 1))⁻¹

/-- The values on the two loops of a handle in the standard generators. -/
theorem tupleMarking_standard (P : Tuple G) (i : Fin g) :
    tupleMarking P (handleA i) = (P.standard g (i, 1))⁻¹ ∧
      tupleMarking P (handleB i) =
        P.standard g (i, 1) * (P.standard g (i, 0))⁻¹ * (P.standard g (i, 1))⁻¹ := by
  constructor
  · simp [tupleMarking]
  · simp [tupleMarking, Nat.add_mod, show (2 * (i : ℕ) + 1) / 2 = i by omega]

/-- The values on the two loops of a handle in the loops of the tuple. -/
theorem tupleMarking_handle (P : Tuple G) (i : Fin g) :
    tupleMarking P (handleA i) = prefixProd P.x i * (P.x i)⁻¹ * (prefixProd P.x i)⁻¹ ∧
      tupleMarking P (handleB i) =
        prefixProd P.x i * (P.x i * (P.s i)⁻¹ * (P.x i)⁻¹) * (prefixProd P.x i)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := tupleMarking_standard P i
  rw [h₁, h₂]
  simp only [Tuple.standard, if_true, show ¬(1 : Fin 2) = 0 by decide, if_false]
  constructor <;> group

/-- The word around the cilium goes to the product of the commutators of the generators. -/
theorem tupleMarking_boundaryWord (P : Tuple G) :
    tupleMarking P (boundaryWord g) = FreeGroup.lift (P.standard g) (orientableWord g) := by
  rw [boundaryWord_eq_prod, orientableWord, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  congr 2
  funext i
  obtain ⟨h₁, h₂⟩ := tupleMarking_standard P i
  simp only [comp_apply, map_mul, map_inv, h₁, h₂, FreeGroup.lift_apply_of,
    commutatorElement_def]
  group

/-- Two homomorphisms that agree on the loops of all handles agree. -/
theorem hom_ext_handle {f f' : FreeGroup (Fin (2 * g)) →* G}
    (h : ∀ i, f (handleA i) = f' (handleA i) ∧ f (handleB i) = f' (handleB i)) : f = f' :=
  FreeGroup.ext_hom _ _ fun m => by
    rcases exists_indexA_or_indexB m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [(h i).1, (h i).2]

variable {P : Tuple G}

/-- The twist round a hole is the twist about the first loop of its handle. -/
theorem map_tupleMarking_twistA (k : Fin g) (a : G →* G)
    (hx : ∀ l < g, a (P.x l) = P.x l)
    (hs : ∀ l < g, a (P.s l) = if l = k then P.s l * P.x l else P.s l) :
    a.comp (tupleMarking P) = (tupleMarking P).comp (twistA k).toMonoidHom := by
  refine hom_ext_handle fun j => ?_
  obtain ⟨hA, hB⟩ := tupleMarking_handle P j
  obtain ⟨tA, tB⟩ := twistA_apply k j
  have hV : a (prefixProd P.x j) = prefixProd P.x j := by
    rw [map_prefixProd]
    exact prefixProd_congr fun l hl => hx l (by omega)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, tA, tB]
  refine ⟨by rw [hA, map_mul, map_mul, map_inv, map_inv, hV, hx _ j.2], ?_⟩
  rw [hB]
  by_cases h : j = k
  · subst h
    simp only [map_mul, map_inv, hV, hx _ j.2, hs _ j.2, if_true, hA, hB]
    group
  · simp only [if_neg h, map_mul, map_inv, hV, hx _ j.2, hs _ j.2, hB,
      if_neg (fun e => h (Fin.ext e) : ¬(j : ℕ) = k)]

/-- The twist across a hole is the twist about the second loop of its handle. -/
theorem map_tupleMarking_twistB (k : Fin g) (a : G →* G)
    (hx : ∀ l < g, a (P.x l) =
      (if (k : ℕ) < l then P.s k else 1) * P.x l * (if (k : ℕ) ≤ l then (P.s k)⁻¹ else 1))
    (hs : ∀ l < g, a (P.s l) =
      (if (k : ℕ) < l then P.s k else 1) * P.s l * (if (k : ℕ) < l then (P.s k)⁻¹ else 1)) :
    a.comp (tupleMarking P) = (tupleMarking P).comp (twistB k).toMonoidHom := by
  have hV : ∀ l ≤ g, a (prefixProd P.x l) =
      prefixProd P.x l * (if (k : ℕ) < l then (P.s k)⁻¹ else 1) := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), hx l (by omega)]
      rcases lt_trichotomy l k with h | h | h
      · simp [show ¬(k : ℕ) < l by omega, show ¬(k : ℕ) ≤ l by omega,
          show ¬(k : ℕ) < l + 1 by omega]
      · simp [h, mul_assoc]
      · simp [h, h.le, show (k : ℕ) < l + 1 by omega]
        group
  refine hom_ext_handle fun j => ?_
  obtain ⟨hA, hB⟩ := tupleMarking_handle P j
  obtain ⟨tA, tB⟩ := twistB_apply k j
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, tA, tB]
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · simp only [if_neg (fun e => absurd (congrArg Fin.val e) h.ne : ¬j = k), hA, hB, map_mul,
      map_inv, hV _ j.2.le, hx _ j.2, hs _ j.2, if_neg (show ¬(k : ℕ) < j by omega),
      if_neg (show ¬(k : ℕ) ≤ j by omega)]
    constructor <;> group
  · obtain rfl : j = k := Fin.ext h
    simp only [if_true, hA, hB, map_mul, map_inv, hV _ j.2.le, hx _ j.2, hs _ j.2, lt_irrefl,
      if_false, le_refl]
    constructor <;> group
  · simp only [if_neg (fun e => absurd (congrArg Fin.val e) h.ne' : ¬j = k), hA, hB, map_mul,
      map_inv, hV _ j.2.le, hx _ j.2, hs _ j.2, if_pos h, if_pos h.le]
    constructor <;> group

/-- The automorphism that carries the twist about the loop joining two neighbouring handles to
the twist over the gap between them. -/
def gapConjugator (k : Fin g) : MulAut (FreeGroup (Fin (2 * g))) :=
  twistA k * twistB k * twistA k

/-- Its values. -/
theorem gapConjugator_apply (k j : Fin g) :
    gapConjugator k (handleA j) =
        (if j = k then handleA j * (handleB j)⁻¹ * (handleA j)⁻¹ else handleA j) ∧
      gapConjugator k (handleB j) = (if j = k then handleA j else handleB j) := by
  obtain ⟨a1, a2⟩ := twistA_apply k j
  obtain ⟨b1, b2⟩ := twistB_apply k j
  rw [gapConjugator, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, a1,
    a2]
  by_cases h : j = k
  · subst h
    simp only [if_true] at a2 b1 ⊢
    simp only [b1, b2, map_mul, map_inv, a1, a2]
    constructor <;> group
  · simp only [if_neg h] at a2 b1 ⊢
    simp only [b1, b2, a1, a2]
    exact ⟨trivial, trivial⟩

/-- The twist over a gap is the conjugated twist about the loop joining the two handles. -/
theorem map_tupleMarking_twistGap {n : ℕ} {P : Tuple G} (k : Fin n) (hk : k.castSucc ≠ k.succ)
    (a : G →* G)
    (hx : ∀ l < n + 1, a (P.x l) =
      if l = k then P.x l * ((P.s k)⁻¹ * P.s (k + 1))
      else if l = k + 1 then ((P.s k)⁻¹ * P.s (k + 1))⁻¹ * P.x l else P.x l)
    (hs : ∀ l < n + 1, a (P.s l) = P.s l) :
    a.comp (tupleMarking P) = (tupleMarking P).comp
      (gapConjugator k.succ * twistChain hk * (gapConjugator k.succ)⁻¹).toMonoidHom := by
  set σ := gapConjugator k.succ with hσ
  suffices key : (a.comp (tupleMarking P)).comp σ.toMonoidHom =
      (tupleMarking P).comp (σ * twistChain hk).toMonoidHom by
    refine MonoidHom.ext fun z => ?_
    have h := DFunLike.congr_fun key (σ⁻¹ z)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
      MulAut.apply_inv_self] at h ⊢
    exact h
  have hV : ∀ l ≤ n + 1, a (prefixProd P.x l) =
      if l = k + 1 then prefixProd P.x l * ((P.s k)⁻¹ * P.s (k + 1)) else prefixProd P.x l := by
    intro l hl
    induction l with
    | zero => simp
    | succ l ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), hx l (by omega)]
      rcases (by omega : l = k ∨ l = k + 1 ∨ (l ≠ k ∧ l ≠ k + 1)) with h | h | ⟨h, h'⟩
      · simp [h, mul_assoc]
      · simp [h]
        group
      · simp [h, h']
  refine hom_ext_handle fun j => ?_
  obtain ⟨hA, hB⟩ := tupleMarking_handle P j
  obtain ⟨hA₀, hB₀⟩ := tupleMarking_handle P k.castSucc
  obtain ⟨hA₁, hB₁⟩ := tupleMarking_handle P k.succ
  obtain ⟨c1, c2, c3, c4, c5⟩ := twistChain_apply hk
  have s0 := gapConjugator_apply k.succ k.castSucc
  have s1 := gapConjugator_apply k.succ k.succ
  simp only [if_neg hk, if_true] at s0 s1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  simp only [Fin.val_castSucc] at hA₀ hB₀
  simp only [Fin.val_succ] at hA₁ hB₁
  rw [prefixProd_succ] at hA₁ hB₁
  by_cases h0 : j = k.castSucc
  · subst h0
    simp only [c1, c2, handleChain, hσ, map_mul, map_inv, s0, s1, hA₀, hB₀, hA₁, hB₁,
      hV _ (show (k : ℕ) ≤ n + 1 by omega), hx _ (show (k : ℕ) < n + 1 by omega),
      hs _ (show (k : ℕ) < n + 1 by omega), if_true,
      if_neg (show ¬(k : ℕ) = k + 1 by omega)]
    constructor <;> group
  by_cases h1 : j = k.succ
  · subst h1
    have hV1 := hV _ (show (k : ℕ) + 1 ≤ n + 1 by omega)
    rw [if_pos rfl, prefixProd_succ, map_mul] at hV1
    simp only [c3, c4, handleChain, hσ, map_mul, map_inv, s0, s1, hB₀, hA₁, hB₁,
      hV _ (show (k : ℕ) ≤ n + 1 by omega), hx _ (show (k : ℕ) < n + 1 by omega),
      hx _ (show (k : ℕ) + 1 < n + 1 by omega), hs _ (show (k : ℕ) + 1 < n + 1 by omega),
      if_true, if_neg (show ¬(k : ℕ) = k + 1 by omega),
      if_neg (show ¬(k : ℕ) + 1 = k by omega)]
    constructor <;> group
  · obtain ⟨d1, d2⟩ := c5 j h0 h1
    obtain ⟨e1, e2⟩ := gapConjugator_apply k.succ j
    rw [← hσ] at e1 e2
    simp only [if_neg h1] at e1 e2
    have h0' : ¬(j : ℕ) = k := fun e => h0 (Fin.ext (by simpa using e))
    have h1' : ¬(j : ℕ) = k + 1 := fun e => h1 (Fin.ext (by simpa using e))
    simp only [d1, d2, e1, e2, hA, hB, map_mul, map_inv, hV _ j.2.le, hx _ j.2, hs _ j.2,
      if_neg h0', if_neg h1']
    exact ⟨trivial, trivial⟩

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

/-- In the surface group the loops of the standard graph generate. -/
theorem surjective_tupleMarking :
    Surjective (tupleMarking (g := g) (universalTuple g)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨⟨i, b⟩, rfl⟩
  obtain ⟨h₁, h₂⟩ := tupleMarking_standard (universalTuple g) i
  rw [universalTuple, standard_ofStandard] at h₁ h₂
  have hb : ∃ u, tupleMarking (universalTuple g) u =
      (PresentedGroup.of (i, (1 : Fin 2)) : SurfaceGroup g) :=
    ⟨(handleA i)⁻¹, by rw [map_inv, universalTuple, h₁, inv_inv]⟩
  have ha : ∃ u, tupleMarking (universalTuple g) u =
      (PresentedGroup.of (i, (0 : Fin 2)) : SurfaceGroup g) :=
    ⟨handleA i * (handleB i)⁻¹ * (handleA i)⁻¹, by
      rw [map_mul, map_mul, map_inv, map_inv, universalTuple, h₁, h₂]; group⟩
  fin_cases b
  exacts [ha, hb]

/-- In the surface group the word around the cilium gives all relations. -/
theorem ker_tupleMarking :
    (tupleMarking (g := g) (universalTuple g)).ker = Subgroup.normalClosure {boundaryWord g} := by
  set N := Subgroup.normalClosure ({boundaryWord g} : Set (FreeGroup (Fin (2 * g))))
  refine le_antisymm (fun x hx => ?_) (Subgroup.normalClosure_le_normal
    (Set.singleton_subset_iff.2 ?_))
  · let u : Fin g × Fin 2 → FreeGroup (Fin (2 * g)) ⧸ N := fun ib =>
      if ib.2 = 0 then QuotientGroup.mk' N (handleA ib.1 * (handleB ib.1)⁻¹ * (handleA ib.1)⁻¹)
      else QuotientGroup.mk' N (handleA ib.1)⁻¹
    have hu : FreeGroup.lift u (orientableWord g) = 1 := by
      have h : QuotientGroup.mk' N (boundaryWord g) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
      refine Eq.trans ?_ ((congrArg (QuotientGroup.mk' N) (boundaryWord_eq_prod g)).symm.trans h)
      rw [orientableWord, map_list_prod, map_list_prod, List.map_ofFn,
        List.map_ofFn]
      congr 2
      funext i
      simp only [comp_apply, FreeGroup.lift_apply_of, u, if_true,
        show ¬(1 : Fin 2) = 0 by decide, if_false, map_mul, map_inv, commutatorElement_def]
      group
    let ι : SurfaceGroup g →* FreeGroup (Fin (2 * g)) ⧸ N :=
      PresentedGroup.toGroup (f := u) fun r hr => by rw [Set.mem_singleton_iff.1 hr]; exact hu
    have hι : ι.comp (tupleMarking (universalTuple g)) = QuotientGroup.mk' N := by
      refine hom_ext_handle fun i => ?_
      obtain ⟨h₁, h₂⟩ := tupleMarking_standard (universalTuple g) i
      rw [universalTuple, standard_ofStandard] at h₁ h₂
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, universalTuple, h₁, h₂]
      simp only [map_mul, map_inv, ι, PresentedGroup.toGroup.of, u, if_true,
        show ¬(1 : Fin 2) = 0 by decide, if_false]
      constructor <;> group
    have h := DFunLike.congr_fun hι x
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one] at h
    exact (QuotientGroup.eq_one_iff x).1 h.symm
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, tupleMarking_boundaryWord,
      Tuple.lift_standard_orientableWord, relation_universalTuple, mul_inv_cancel]

end DefectTQFT.AGS
