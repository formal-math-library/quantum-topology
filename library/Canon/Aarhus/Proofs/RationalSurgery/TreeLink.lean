/-
Trees of meridians that present a rational surgery on a key chain.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.RationalSurgery.Insertion
import Canon.Aarhus.Proofs.RationalSurgery.TreeClosure

/-!
# Trees of meridians as links

A tree of meridians is a link whose integrals and linking matrices, for all framings, are those
of a tree. Adding a meridian to one gives another, and by slam dunks a rational surgery on the
star, an unknot with `n` meridians, is an integral surgery on a tree in which every meridian
begins a chain with the entries of the continued fraction of its coefficient as framings.

## Main definitions and results

* `Aarhus.IsTreeLink`: trees of meridians.
* `Aarhus.IsTreeLink.exists_succ`: adding a meridian.
* `Aarhus.HasStarPresentation`: a partly expanded presentation of a surgery on a star.
* `Aarhus.hasStarPresentation_of_le`: the expansion.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open ChordDiagram Kontsevich

/-- A link has the integrals and the linking matrices of a tree of meridians of an unknot. -/
def IsTreeLink (H : Space.Completed ℂ 2) {N : ℕ} (par : (j : Fin N) → Fin (j.val + 1))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1)) : Prop :=
  ∀ a : Fin (N + 1) → ℤ,
    framedLinkIntegral ⟨L, a⟩ = treeSeries H par a (finalFramedIntegral hump 0) ∧
      L.toSphere.linkingMatrix a = treeMatrix par a

/-- The framings join exponentials to the integral with framings zero. -/
theorem framedLinkIntegral_eq_foldr {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (a : Fin k → ℤ) :
    framedLinkIntegral ⟨L, a⟩ = (List.finRange k).foldr
      (fun i y => Space.Completed.connectedSum i (framedIntegral.expTheta ((a i : ℂ) / 2)) y)
      (framedLinkIntegral ⟨L, fun _ => 0⟩) := by
  obtain ⟨D, hD, hDm⟩ := L.exists_isotopic_isMorse
  rw [framedLinkIntegral_eq_finalFramedIntegral ⟨L, a⟩ hD hDm,
    framedLinkIntegral_eq_finalFramedIntegral ⟨L, fun _ => 0⟩ hD hDm,
    finalFramedIntegral_eq_foldr_toFramed, finalFramedIntegral_eq_foldr_toFramed,
    ← Space.Completed.foldr_connectedSum_mul]
  simp [framedIntegral.expTheta_zero]

/-- Series joined to the old circles of a graft go to the grafted series. -/
theorem foldr_connectedSum_graft_apply {k : ℕ} (v : Fin (k + 1) → Space.Completed ℂ 1)
    (i : Fin k) (T : Space.Completed ℂ 2) (X : Space.Completed ℂ k) (l : List (Fin k)) :
    (l.map Fin.castSucc).foldr (fun j x => Space.Completed.connectedSum j (v j) x)
        (Space.Completed.graft i T X) =
      Space.Completed.graft i T
        (l.foldr (fun j x => Space.Completed.connectedSum j (v j.castSucc) x) X) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons,
      Space.Completed.connectedSum_castSucc_graft]

/-- The framings of a tree join exponentials to its series with framings zero. -/
theorem treeSeries_eq_foldr (H : Space.Completed ℂ 2) (x : Space.Completed ℂ 1) :
    ∀ {N : ℕ} (par : (j : Fin N) → Fin (j.val + 1)) (a : Fin (N + 1) → ℤ),
      treeSeries H par a x = (List.finRange (N + 1)).foldr
        (fun i y => Space.Completed.connectedSum i (framedIntegral.expTheta ((a i : ℂ) / 2)) y)
        (treeSeries H par (fun _ => 0) x)
  | 0, par, a => by
    simp [treeSeries, List.finRange_succ, framedIntegral.expTheta_zero,
      Space.Completed.connectedSum_one]
  | N + 1, par, a => by
    rw [Space.Completed.foldr_connectedSum_perm _
      (List.Perm.of_eq (List.finRange_succ_last (n := N + 1))), List.foldr_append,
      List.foldr_cons, List.foldr_nil, treeSeries, treeSeries, Int.cast_zero, zero_div,
      framedIntegral.expTheta_zero, Space.Completed.connectedSum_one,
      Space.Completed.foldr_connectedSum_comm, foldr_connectedSum_graft_apply,
      treeSeries_eq_foldr H x (initTree par) (Fin.init a)]
    rfl

/-- Isotopic links have the same linking matrices. -/
theorem linkingMatrix_toSphere_eq {k : ℕ} {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : L.IsotopicB L') (a : Fin k → ℤ) :
    L'.toSphere.linkingMatrix a = L.toSphere.linkingMatrix a :=
  linkingMatrix_eq_of_isotopicB (L := ⟨L, a⟩) h

/-- The unknot is the tree with one vertex. -/
theorem isTreeLink_hump (H : Space.Completed ℂ 2) (par : (j : Fin 0) → Fin (j.val + 1)) :
    IsTreeLink H par hump := fun a => by
  refine ⟨?_, ?_⟩
  · rw [framedLinkIntegral_fin_one, treeSeries,
      framedLinkIntegral_eq_finalFramedIntegral ⟨hump, fun _ => 0⟩ (Knot.Link.IsotopicB.refl _)
        Invariance.isMorse_hump]
    rfl
  · ext i j
    fin_cases i
    fin_cases j
    simp [treeMatrix]

section hopf

variable (H : Space.Completed ℂ 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            Space.Completed.connectedSum (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
              (Space.Completed.graft i H (framedLinkIntegral L)))

include hI in
/-- **Adding a meridian to a tree.** -/
theorem IsTreeLink.exists_succ {N : ℕ} (par : (j : Fin (N + 1)) → Fin (j.val + 1))
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1)}
    (hL : IsTreeLink H (initTree par) L) :
    ∃ L' L₂, L.IsotopicB L' ∧ L'.HasMeridian (lastParent par) L₂ ∧ IsTreeLink H par L₂ := by
  obtain ⟨L', hiso, L₂, hmer, hZ⟩ := hI ⟨L, fun _ => 0⟩ (lastParent par) 0
  refine ⟨L', L₂, hiso, hmer, fun a => ⟨?_, ?_⟩⟩
  · have hsnoc : (Fin.snoc (fun _ => (0 : ℤ)) 0 : Fin (N + 2) → ℤ) = fun _ => 0 :=
      funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
    rw [hsnoc, (hL fun _ => 0).1] at hZ
    rw [framedLinkIntegral_eq_foldr, hZ, treeSeries_eq_foldr H _ par a]
    rfl
  · have hold : ∀ i j : Fin (N + 1),
        L₂.linkingNumber i.castSucc j.castSucc = L.linkingNumber i j := fun i j => by
      have hsub : L₂.sublink Fin.castSuccEmb = L' := Knot.Link.ext hmer.1
      rw [hiso.linkingNumber_eq i j, ← hsub, Knot.Link.linkingNumber_sublink]
      rfl
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Knot.Link.linkingMatrix_apply_self, treeMatrix_apply_self]
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Knot.Link.sphereLinkingNumber_toSphere]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        rw [Knot.Link.linkingNumber_symm, hmer.linkingNumber_last, treeMatrix_last_castSucc]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hmer.linkingNumber_last, (treeMatrix_isSymm par a).apply (Fin.last _) i.castSucc,
          treeMatrix_last_castSucc]
      | cast j =>
        have hne : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
        rw [hold, treeMatrix_castSucc_castSucc, ← (hL (Fin.init a)).2,
          Knot.Link.linkingMatrix_apply_of_ne _ _ hne,
          Knot.Link.sphereLinkingNumber_toSphere]

end hopf

/-! ### Expanding the coefficients of a star -/

/-- The numerator and the denominator of a continued fraction, from its list of entries. -/
def contFrac : List ℤ → ℤ × ℤ
  | [] => (1, 0)
  | e :: r => (e * (contFrac r).1 - (contFrac r).2, (contFrac r).1)

/-- They are the first column of the product of two by two matrices. -/
theorem contFrac_ofFn : ∀ {l : ℕ} (a : Fin l → ℤ),
    contFrac (List.ofFn a) = (Matrix.chainState a 0 0, Matrix.chainState a 1 0)
  | 0, a => by simp [contFrac, Matrix.chainState]
  | l + 1, a => by
    rw [List.ofFn_succ, contFrac, Matrix.chainState_zero_apply, Matrix.chainState_one_apply,
      show (fun i : Fin l => a i.succ) = Fin.tail a from rfl, contFrac_ofFn (Fin.tail a)]

variable {n : ℕ}

/-- The neighbour towards the root of a vertex of a star of chains. -/
def starPred : Fin n × ℕ → Option (Fin n × ℕ)
  | (_, 0) => none
  | (i, k + 1) => some (i, k)

/-- The coefficient at a vertex when the chain `i` has been expanded up to the depth `len i`:
the remaining fraction at that depth and the entry above it. -/
def starCoeff (b : ℤ) (es : Fin n → List ℤ) (len : Fin n → ℕ) :
    Option (Fin n × ℕ) → ℤ × ℤ
  | none => (b, 1)
  | some (i, k) => if k < len i then ((es i).getD k 0, 1) else contFrac ((es i).drop k)

/-- The manifold `M` is a surgery on a tree of meridians whose vertices are those of a star of
chains with the depths `len`, with the coefficients of the partly expanded fractions. -/
def HasStarPresentation (H : Space.Completed ℂ 2) (M : BordismB.ClosedOrientedManifold 3) (b : ℤ)
    (es : Fin n → List ℤ) (len : Fin n → ℕ) : Prop :=
  ∃ (N : ℕ) (par : (j : Fin N) → Fin (j.val + 1)) (lbl : Fin (N + 1) → Option (Fin n × ℕ))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (N + 1)) (T : Knot.Tube L.toSphere),
    IsTreeLink H par L ∧ Function.Injective lbl ∧ lbl 0 = none ∧
      (∀ i k, (∃ v, lbl v = some (i, k)) ↔ k ≤ len i) ∧
      (∀ j, ∃ x, lbl j.succ = some x ∧ lbl (parentOf par j) = starPred x) ∧
      T.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun v => (starCoeff b es len (lbl v)).1) (fun v => (starCoeff b es len (lbl v)).2)
        M.orientation

/-- A rational surgery on a star is one with all depths zero. -/
theorem hasStarPresentation_zero (H : Space.Completed ℂ 2)
    {M : BordismB.ClosedOrientedManifold 3} (b : ℤ) (es : Fin n → List ℤ) (p q : Fin n → ℤ)
    (hpq : ∀ i, (contFrac (es i)).1 = p i ∧ (contFrac (es i)).2 = q i ∨
      (contFrac (es i)).1 = -p i ∧ (contFrac (es i)).2 = -q i)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hL : IsTreeLink H (fun _ : Fin n => 0) L) (T : Knot.Tube L.toSphere) (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (Fin.cases b p)
      (Fin.cases 1 q) M.orientation) :
    HasStarPresentation H M b es 0 := by
  refine ⟨n, fun _ => 0, Fin.cases none fun i => some (i, 0), L, T, hL, ?_, rfl, fun i k => ?_,
    fun j => ⟨(j, 0), rfl, ?_⟩, hT, ?_⟩
  · intro u v h
    induction u using Fin.cases <;> induction v using Fin.cases <;> simp_all
  · refine ⟨fun ⟨v, hv⟩ => ?_, fun hk => ⟨i.succ, ?_⟩⟩
    · induction v using Fin.cases <;> simp_all
    · simp [Nat.le_zero.1 hk]
  · rw [show parentOf (fun _ : Fin n => 0) j = 0 from Fin.ext rfl]
    rfl
  · refine hM.neg_coefficients fun v => ?_
    induction v using Fin.cases with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ i => simpa [starCoeff] using hpq i

variable {H : Space.Completed ℂ 2}
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            Space.Completed.connectedSum (Fin.last n) (framedIntegral.expTheta ((b : ℂ) / 2))
              (Space.Completed.graft i H (framedLinkIntegral L)))
  {M : BordismB.ClosedOrientedManifold 3} {b : ℤ} {es : Fin n → List ℤ}

include hI in
/-- One slam dunk at the end of the chain `i`. -/
theorem HasStarPresentation.step {len : Fin n → ℕ} (h : HasStarPresentation H M b es len)
    (i : Fin n) (hi : len i + 1 < (es i).length) :
    HasStarPresentation H M b es (Function.update len i (len i + 1)) := by
  obtain ⟨N, par, lbl, L, T, hL, hinj, h0, hran, hpar, hT, hM⟩ := h
  obtain ⟨v, hv⟩ := (hran i (len i)).2 le_rfl
  let par' : (j : Fin (N + 1)) → Fin (j.val + 1) :=
    Fin.lastCases (motive := fun j => Fin (j.val + 1)) v fun j => par j
  have hinit : initTree par' = par := funext fun j => Fin.lastCases_castSucc j
  have hlast : lastParent par' = v := Fin.lastCases_last
  obtain ⟨L', L₂, hiso, hmer, hL₂⟩ := IsTreeLink.exists_succ H hI par' (hinit.symm ▸ hL)
  rw [hlast] at hmer
  have hdrop : (es i).drop (len i) =
      (es i).getD (len i) 0 :: (es i).drop (len i + 1) := by
    rw [List.getD_eq_getElem _ 0 (by omega), List.drop_eq_getElem_cons]
  obtain ⟨T₂, hT₂, hM₂⟩ := hM.exists_of_hasMeridian hT (j := v) (a := (es i).getD (len i) 0)
    (c := (contFrac ((es i).drop (len i + 1))).1) (d := (contFrac ((es i).drop (len i + 1))).2)
    (by simp [hv, starCoeff, hdrop, contFrac]) (by simp [hv, starCoeff, hdrop, contFrac])
    hiso hmer
  set lbl' : Fin (N + 2) → Option (Fin n × ℕ) := Fin.snoc lbl (some (i, len i + 1))
  have hnew : ∀ u, lbl u ≠ some (i, len i + 1) := fun u hu => by
    have := (hran i (len i + 1)).1 ⟨u, hu⟩
    omega
  refine ⟨N + 1, par', lbl', L₂, T₂, hL₂, ?_, ?_, fun i' k => ?_, fun j => ?_, hT₂, ?_⟩
  · intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast y => exact absurd (by simpa [lbl'] using hxy.symm) (hnew y)
    | cast x =>
      induction y using Fin.lastCases with
      | last => exact absurd (by simpa [lbl'] using hxy) (hnew x)
      | cast y => exact congrArg Fin.castSucc (hinj (by simpa [lbl'] using hxy))
  · rw [show (0 : Fin (N + 2)) = Fin.castSucc 0 from rfl]
    simp only [lbl', Fin.snoc_castSucc, h0]
  · constructor
    · rintro ⟨u, hu⟩
      induction u using Fin.lastCases with
      | last =>
        obtain ⟨rfl, rfl⟩ : i = i' ∧ len i + 1 = k := by simpa [lbl'] using hu
        simp
      | cast u =>
        have h1 := (hran i' k).1 ⟨u, by simpa [lbl'] using hu⟩
        rcases eq_or_ne i' i with rfl | hne
        · rw [Function.update_self]
          omega
        · rwa [Function.update_of_ne hne]
    · intro hk
      by_cases h' : i' = i ∧ k = len i + 1
      · exact ⟨Fin.last _, by simp [lbl', h'.1, h'.2]⟩
      · have hk' : k ≤ len i' := by
          rcases eq_or_ne i' i with rfl | hne
          · rw [Function.update_self] at hk
            have : k ≠ len i' + 1 := fun e => h' ⟨rfl, e⟩
            omega
          · rwa [Function.update_of_ne hne] at hk
        obtain ⟨u, hu⟩ := (hran i' k).2 hk'
        exact ⟨u.castSucc, by simp [lbl', hu]⟩
  · induction j using Fin.lastCases with
    | last =>
      refine ⟨(i, len i + 1), by simp [lbl', Fin.succ_last], ?_⟩
      rw [parentOf_last, hlast]
      simp [lbl', hv, starPred]
    | cast j =>
      obtain ⟨x, hx, hx'⟩ := hpar j
      refine ⟨x, by simp only [lbl', Fin.succ_castSucc, Fin.snoc_castSucc, hx], ?_⟩
      rw [parentOf_castSucc, hinit]
      simp only [lbl', Fin.snoc_castSucc, hx']
  · refine hM₂.neg_coefficients fun u => Or.inl ?_
    induction u using Fin.lastCases with
    | last => simp [lbl', starCoeff]
    | cast u =>
      simp only [lbl', Fin.snoc_castSucc]
      rcases eq_or_ne u v with rfl | hne
      · simp [hv, starCoeff]
      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
        rcases hu : lbl u with - | ⟨i', k⟩
        · simp [starCoeff]
        · rcases eq_or_ne i' i with rfl | hi'
          · have h1 := (hran i' k).1 ⟨u, hu⟩
            have h2 : k ≠ len i' := fun e => hne (hinj (by rw [hu, hv, e]))
            simp [starCoeff, show k < len i' by omega, show k < len i' + 1 by omega]
          · simp [starCoeff, Function.update_of_ne hi']

include hI in
/-- **The expansion**: every depth below the length of a chain is reached. -/
theorem hasStarPresentation_of_le (h : HasStarPresentation H M b es 0) :
    ∀ len : Fin n → ℕ, (∀ i, len i < (es i).length ∨ len i = 0) →
      HasStarPresentation H M b es len := by
  intro len
  induction hs : ∑ i, len i using Nat.strong_induction_on generalizing len with
  | _ s ih =>
    intro hle
    by_cases hz : len = 0
    · rwa [hz]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    set len' := Function.update len i (len i - 1) with hlen'
    have hle' : ∀ j, len' j < (es j).length ∨ len' j = 0 := fun j => by
      rcases eq_or_ne j i with rfl | hne
      · simp only [hlen', Function.update_self]
        rcases hle j with h | h <;> omega
      · simpa [hlen', Function.update_of_ne hne] using hle j
    have hlt : ∑ j, len' j < s := by
      rw [← hs]
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rcases eq_or_ne j i with rfl | hne <;> simp [len', *]
      · simp [hlen', Function.update_self]
        exact Nat.pos_of_ne_zero hi
    have hmain := (ih _ hlt len' rfl hle').step hI i (by
      have : len i ≠ 0 := hi
      simp only [hlen', Function.update_self]
      rcases hle i with h | h <;> omega)
    convert hmain using 1
    funext j
    rcases eq_or_ne j i with rfl | hne
    · simp only [hlen', Function.update_self]
      have : len j ≠ 0 := hi
      omega
    · simp [hlen', Function.update_of_ne hne]

end Aarhus

end
