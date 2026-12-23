import Canon.AlgebraicTopology.InstantonFloer.ChainComplex

open InstantonFloer

namespace InstantonFloerOrientationGroupWidening

/-- The member of `ℤΛ` for `Λ = {±1} × {±1}` that reads off the first factor: `(a, b) ↦ a`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
def fstMember : oddFunctions (ℤˣ × ℤˣ) :=
  ⟨fun o => (o.1 : ℤ), fun o => by simp⟩

/-- The member of `ℤΛ` for `Λ = {±1} × {±1}` that reads off the second factor: `(a, b) ↦ b`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
def sndMember : oddFunctions (ℤˣ × ℤˣ) :=
  ⟨fun o => (o.2 : ℤ), fun o => by simp⟩

/-- The source's hypothesis fails: `Λ = {±1} × {±1}` is not a two-element set.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
theorem natCard_ne_two : Nat.card (ℤˣ × ℤˣ) ≠ 2 := by
  simp

/-- `fstMember` and `sndMember` are independent over `ℤ`: `m • fst + n • snd = 0` only for
`m = n = 0` (evaluate at `(1, 1)` and at `(1, -1)`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
theorem fstMember_sndMember_independent (m n : ℤ) (h : m • fstMember + n • sndMember = 0) :
    m = 0 ∧ n = 0 := by
  have h1 := congrArg (fun f : oddFunctions (ℤˣ × ℤˣ) => (f : ℤˣ × ℤˣ → ℤ) (1, 1)) h
  have h2 := congrArg (fun f : oddFunctions (ℤˣ × ℤˣ) => (f : ℤˣ × ℤˣ → ℤ) (1, -1)) h
  simp [fstMember, sndMember] at h1 h2
  omega

/-- The conclusion of the source fails with its hypothesis: for `Λ = {±1} × {±1}` the group
`oddFunctions Λ` is not cyclic (it holds two independent members).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
theorem not_isAddCyclic : ¬ IsAddCyclic (oddFunctions (ℤˣ × ℤˣ)) := by
  intro hc
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := oddFunctions (ℤˣ × ℤˣ))
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg fstMember)
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg sndMember)
  have hz : b • fstMember + (-a) • sndMember = 0 := by
    rw [← ha, ← hb, smul_smul, smul_smul, mul_comm b a, neg_mul, neg_smul, add_neg_cancel]
  obtain ⟨-, ha0⟩ := fstMember_sndMember_independent b (-a) hz
  have hf : fstMember = 0 := by rw [← ha, neg_eq_zero.1 ha0, zero_smul]
  have h1 := congrArg (fun f : oddFunctions (ℤˣ × ℤˣ) => (f : ℤˣ × ℤˣ → ℤ) (1, 1)) hf
  simp [fstMember] at h1

/-- `oddFunctions.map` along the exchange of the two factors of `{±1} × {±1}` (which commutes
with negation) sends `fstMember` to `sndMember`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
theorem map_prodComm_fstMember :
    oddFunctions.map (Equiv.prodComm ℤˣ ℤˣ) (fun _ => rfl) fstMember = sndMember :=
  Subtype.ext (funext fun _ => rfl)

/-- That map is neither `1` nor `-1` on `fstMember`, as an isomorphism of infinite cyclic groups
`ℤΛ → ℤΛ` in the source must be.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.6, unnumbered (prose).
Catalogue: qt-def-infinite-cyclic-group-z-and-the-trajectory-isomorphism-a-che. -/
theorem map_prodComm_fstMember_ne :
    oddFunctions.map (Equiv.prodComm ℤˣ ℤˣ) (fun _ => rfl) fstMember ≠ fstMember ∧
      oddFunctions.map (Equiv.prodComm ℤˣ ℤˣ) (fun _ => rfl) fstMember ≠ -fstMember := by
  rw [map_prodComm_fstMember]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun f : oddFunctions (ℤˣ × ℤˣ) => (f : ℤˣ × ℤˣ → ℤ) (1, -1)) h
    simp [fstMember, sndMember] at h1
  · have h1 := congrArg (fun f : oddFunctions (ℤˣ × ℤˣ) => (f : ℤˣ × ℤˣ → ℤ) (1, 1)) h
    simp [fstMember, sndMember] at h1

end InstantonFloerOrientationGroupWidening
