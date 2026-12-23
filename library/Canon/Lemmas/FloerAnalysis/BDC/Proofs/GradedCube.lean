/-
The properties of a graded cube from one code that carries all resolutions.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeSquares
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeGrading
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeSign
import Canon.Lemmas.Knot.UnitUnlink

/-!
# The graded cube of a code

A face of the cube of a code that carries the resolutions of a diagram computes the double cover
of the link of a resolution.  When few crossings are left these links are trivial, so the
homologies of the states, edges and the squares used have the dimensions that make the cube of
the code a graded cube.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Propositions 6.1
and 6.2.

## Main results

* `FloerAnalysis.BDC.exists_isGradedCube`: the cube of the code is a graded cube.
-/

open Finset Function HeegaardFloer Module Diagram Diagram.PD
open scoped Manifold

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open Gadget (Gen cubePos cubeMatrix rowMap pt vertexDifferential periodicDomains
  IsGradedVertex)
open CubeComplex (part)
open Rigidity (circles Interlace IsGradedCube)

/-- The states that agree with a state off two crossings are the interval between the state with
both `0`-smoothings and the one with both `1`-smoothings. -/
theorem setOf_forall_sdiff_pair_eq_Icc {E : PD} {s : E.State} {a b : E.Crossing}
    (ha : s a = false) (hb : s b = false) (hab : a ≠ b) :
    {v : E.State | ∀ j ∈ univ \ {a, b}, v j = s j} = Set.Icc s (toggle (toggle s a) b) := by
  have hta : toggle (toggle s a) b a = true := by
    rw [toggle_of_ne _ hab, toggle_self, ha, Bool.not_false]
  have htb : toggle (toggle s a) b b = true := by
    rw [toggle_self, toggle_of_ne _ hab.symm, hb, Bool.not_false]
  ext v
  simp only [Set.mem_ofPred_eq, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
    not_or, Set.mem_Icc]
  constructor
  · refine fun h => ⟨fun j => ?_, fun j => ?_⟩
    · rcases eq_or_ne j a with rfl | ja
      · rw [ha]; exact Bool.false_le _
      rcases eq_or_ne j b with rfl | jb
      · rw [hb]; exact Bool.false_le _
      exact (h j ⟨ja, jb⟩).ge
    · rcases eq_or_ne j a with rfl | ja
      · rw [hta]; exact Bool.le_true _
      rcases eq_or_ne j b with rfl | jb
      · rw [htb]; exact Bool.le_true _
      rw [toggle_of_ne _ jb, toggle_of_ne _ ja]
      exact (h j ⟨ja, jb⟩).le
  · rintro ⟨h1, h2⟩ j ⟨ja, jb⟩
    refine le_antisymm ?_ (h1 j)
    have := h2 j
    rwa [toggle_of_ne _ jb, toggle_of_ne _ ja] at this

/-- The states that agree with a state off one crossing are it and its neighbour. -/
theorem setOf_forall_erase_eq_union {E : PD} (s : E.State) (c : E.Crossing) :
    {v : E.State | ∀ j ∈ univ.erase c, v j = s j} = {s} ∪ {toggle s c} := by
  ext v
  simp only [Set.mem_ofPred_eq, mem_erase, mem_univ, and_true, Set.mem_union,
    Set.mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hc : v c = s c
    · refine Or.inl (funext fun j => ?_)
      rcases eq_or_ne j c with rfl | hj
      exacts [hc, h j hj]
    · refine Or.inr (funext fun j => ?_)
      rcases eq_or_ne j c with rfl | hj
      · rw [toggle_self]
        exact Bool.eq_not.2 hc
      · rw [toggle_of_ne s hj]
        exact h j hj
  · rintro (rfl | rfl) j hj
    exacts [rfl, toggle_of_ne s hj]

/-- The states that agree with a state everywhere. -/
theorem setOf_forall_univ_eq_singleton {E : PD} (s : E.State) :
    {v : E.State | ∀ j ∈ (univ : Finset E.Crossing), v j = s j} = {s} := by
  ext v
  simp [funext_iff]

variable {E : PD} {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {hc : IsDartCode edge circ} {P : Finset (Fin m × ZMod 4)}
  {o : E.Crossing → Fin m × ZMod 4} {L k N : E.Crossing → ℕ}

/-- The cube of the code does not lower positions. -/
theorem cubePos_mono (H : CarriesResolutions E hc P o L k N) (x y : Gen circ)
    (hxy : rowMap (cubeMatrix H.strip H.dist) (Finsupp.single x 1) y ≠ 0) :
    cubePos H.strip x ≤ cubePos H.strip y :=
  Gadget.cubePos_le_of_ne_zero H.strip H.dist H.rigid.isBinary x y
    (by rwa [Gadget.rowMap_single_apply] at hxy)

/-- **The cube of the code is a graded cube**: given that faces of resolutions presenting trivial
links have homology of the dimension of their covers, that the resolutions used present trivial
links, and the degrees at every state. -/
theorem exists_isGradedCube (H : CarriesResolutions E hc P o L k N)
    (hd : rowMap (cubeMatrix H.strip H.dist) ∘ₗ rowMap (cubeMatrix H.strip H.dist) = 0)
    (hface : ∀ (S : Finset E.Crossing) (s : E.State) (R : PD),
      E.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
      ∀ (o' : R.Orientation) {r : ℕ}
        (Lk : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)),
        R.IsDiagramOfSphere o' Lk → Lk.IsotopicB (Knot.unlink (r + 1)).toSphere →
        finrank (ZMod 2) (differentialHomology (part (cubePos H.strip)
          (rowMap (cubeMatrix H.strip H.dist)) {v | ∀ j ∈ S, v j = s j})) = 2 ^ r)
    (hunlink : ∀ (S : Finset E.Crossing) (s : E.State) (R : PD) (r : ℕ),
      E.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
      (S = univ ∧ r + 1 = circles s ∨
        (∃ c, S = univ.erase c ∧ s c = false ∧
          r + 1 = min (circles s) (circles (toggle s c))) ∨
        (∃ a b, S = univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧ ¬ E.IsSelfMeet s a ∧
          ¬ E.IsSelfMeet s b ∧ ¬ E.IsSelfMeet (toggle s a) b ∧ r + 3 = circles s) ∨
        (∃ a b, S = univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧ E.IsSelfMeet s a ∧
          E.IsSelfMeet s b ∧ E.IsSelfMeet (toggle s a) b ∧ r + 1 = circles s) ∨
        ∃ a b, S = univ \ {a, b} ∧ s a = false ∧ s b = false ∧ circles s = 1 ∧
          Interlace s a b ∧ r = 1) →
      ∃ (o' : R.Orientation)
        (Lk : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)),
        R.IsDiagramOfSphere o' Lk ∧ Lk.IsotopicB (Knot.unlink (r + 1)).toSphere)
    (hgrade : ∀ s : E.State,
      finrank ℤ (Gadget.periodicDomains edge P (fun i => pt hc (o i) (k i))
          (fun i => pt hc (o i) 0) s) =
          circles s - 1 ∧
        ∃ T gr, IsGradedVertex H.strip H.dist (fun i => pt hc (o i) (k i))
            (fun i => pt hc (o i) 0) s T gr ∧
          DirectSum.IsInternal (degreePart (vertexDifferential H.strip H.dist s) T gr) ∧
          Module.Finite (ZMod 2)
            (differentialHomology (vertexDifferential H.strip H.dist s)) ∧
          ∀ j : ℤ, finrank (ZMod 2) (degreePart (vertexDifferential H.strip H.dist s) T gr j) =
            if 0 ≤ j then (circles s - 1).choose j.toNat else 0) :
    ∃ parts : ∀ s : E.State, ℤ → Submodule (ZMod 2)
        (differentialHomology (part (cubePos H.strip) (rowMap (cubeMatrix H.strip H.dist)) {s})),
      IsGradedCube parts (CubeSquares.cubeMap (cubePos_mono H) hd) := by
  classical
  obtain ⟨ε, hε, hε0⟩ := H.exists_cubeSign
  -- the dimensions from the links of the resolutions
  have dim : ∀ (S : Finset E.Crossing) (s : E.State) (r : ℕ),
      (S = univ ∧ r + 1 = circles s ∨
        (∃ c, S = univ.erase c ∧ s c = false ∧
          r + 1 = min (circles s) (circles (toggle s c))) ∨
        (∃ a b, S = univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧ ¬ E.IsSelfMeet s a ∧
          ¬ E.IsSelfMeet s b ∧ ¬ E.IsSelfMeet (toggle s a) b ∧ r + 3 = circles s) ∨
        (∃ a b, S = univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧ E.IsSelfMeet s a ∧
          E.IsSelfMeet s b ∧ E.IsSelfMeet (toggle s a) b ∧ r + 1 = circles s) ∨
        ∃ a b, S = univ \ {a, b} ∧ s a = false ∧ s b = false ∧ circles s = 1 ∧
          Interlace s a b ∧ r = 1) →
      finrank (ZMod 2) (differentialHomology (part (cubePos H.strip)
        (rowMap (cubeMatrix H.strip H.dist)) {v | ∀ j ∈ S, v j = s j})) = 2 ^ r :=
    fun S s r hcase => by
      obtain ⟨R, hR⟩ := exists_isResolution E fun c => if c ∈ S then some (s c) else none
      obtain ⟨o', Lk, h1, h2⟩ := hunlink S s R r hR hcase
      exact hface S s R hR o' Lk h1 h2
  have pow : ∀ u : E.State, finrank (ZMod 2) (differentialHomology (part (cubePos H.strip)
      (rowMap (cubeMatrix H.strip H.dist)) {u})) = 2 ^ (circles u - 1) := fun u => by
    obtain ⟨T, gr, -, hint, hfin, hdim⟩ := (hgrade u).2
    obtain hz | hpos := Nat.eq_zero_or_pos (circles u)
    · -- no crossing: the dimensions of the degrees
      rw [hz]
      refine Eq.trans ?_ (pow_zero 2).symm
      have h0 : ∀ j : ℤ, j ≠ 0 → degreePart (vertexDifferential H.strip H.dist u) T gr j = ⊥ :=
        fun j hj => by
          rw [← Submodule.finrank_eq_zero, hdim, hz]
          split_ifs with h
          · exact Nat.choose_eq_zero_of_lt (by omega)
          · rfl
      have htop : degreePart (vertexDifferential H.strip H.dist u) T gr 0 = ⊤ := by
        rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
        refine iSup_le fun j => ?_
        rcases eq_or_ne j 0 with rfl | hj
        exacts [le_rfl, (h0 j hj).le.trans bot_le]
      rw [← finrank_top (ZMod 2), ← htop, hdim, hz]
      simp
    · have h := dim univ u (circles u - 1) (Or.inl ⟨rfl, by omega⟩)
      rwa [setOf_forall_univ_eq_singleton] at h
  have pos : ∀ (s : E.State) (c : E.Crossing), 1 ≤ circles s := fun s c =>
    Fintype.card_pos_iff.2 ⟨E.dartCircle s (c, 0)⟩
  have edges : ∀ u c, u c = false → finrank (ZMod 2) (differentialHomology (part (cubePos H.strip)
      (rowMap (cubeMatrix H.strip H.dist)) ({u} ∪ {toggle u c}))) =
        2 ^ (min (circles u) (circles (toggle u c)) - 1) := fun u c hu => by
    have := pos u c
    have := pos (toggle u c) c
    rw [← setOf_forall_erase_eq_union]
    exact dim _ u _ (Or.inr (Or.inl ⟨c, rfl, hu, by omega⟩))
  obtain ⟨parts, hfin, hint, hdim, hhom, hshift⟩ := Gadget.exists_cube_grading
    (h := H.strip) (hdist := H.dist) H.rigid (fun i => ⟨rfl, rfl⟩) hgrade
    (CubeSquares.cubeMap (cubePos_mono H) hd) fun s c hsc =>
      ⟨_, CubeSquares.cubeMap_eq (cubePos_mono H) hd (CubeSquares.height_toggle hsc)⟩
  have surj := fun s c hsc (mc : ¬ E.IsSelfMeet s c) =>
    CubeSquares.cubeMap_surjective (cubePos_mono H) hd hsc mc pow (edges s c hsc)
  have inj := fun s c hsc (mc : E.IsSelfMeet s c) =>
    CubeSquares.cubeMap_injective (cubePos_mono H) hd hsc mc pow (edges s c hsc)
  refine ⟨parts, hfin, hint, hdim, hhom, surj, inj,
    CubeSquares.cubeMap_comm (cubePos_mono H) hd, fun s a b ha hb hab ma mb mab => ?_,
    fun s a b ha hb hab ma mb mab => ?_, fun s a b ha hb hs hab => ?_, hshift surj inj⟩
  · refine CubeSquares.finrank_ker_inf_cubeMap _ hd ha hb hab ma mb mab pow edges ?_
    have e1 := (card_circle_toggle s a).resolve_left fun h => ma h.1
    have e2 := (card_circle_toggle (toggle s a) b).resolve_left fun h => mab h.1
    have := pos (toggle (toggle s a) b) a
    rw [← setOf_forall_sdiff_pair_eq_Icc ha hb hab]
    exact dim _ s _ (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, hab, ha, hb, ma, mb, mab, by
      unfold circles at this ⊢
      omega⟩)))
  · refine CubeSquares.finrank_range_sup_cubeMap _ hd ha hb hab ma mb mab pow edges ?_
    have := pos s a
    rw [← setOf_forall_sdiff_pair_eq_Icc ha hb hab]
    exact dim _ s _
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, hab, ha, hb, ma, mb, mab, by omega⟩))))
  · have sa : E.IsSelfMeet s a := Fintype.card_le_one_iff.1 hs.le _ _
    have sb : E.IsSelfMeet s b := Fintype.card_le_one_iff.1 hs.le _ _
    have zero : ∀ (S : Finset E.Crossing) (u : E.State), (S = univ ∧ 1 + 1 = circles u ∨
        ∃ a b, S = univ \ {a, b} ∧ u a = false ∧ u b = false ∧ circles u = 1 ∧
          Interlace u a b ∧ 1 = 1) →
        ∑ᶠ x ∈ cubePos H.strip ⁻¹' {v | ∀ j ∈ S, v j = u j}, (ε x : ℤ) = 0 := fun S u hu => by
      obtain ⟨R, hR⟩ := exists_isResolution E fun c => if c ∈ S then some (u c) else none
      obtain ⟨o', Lk, h1, h2⟩ := hunlink S u R 1 hR
        (hu.imp_right fun h => Or.inr (Or.inr (Or.inr h)))
      exact hε0 S u R hR o' Lk h1 h2
    refine CubeSquares.cubeMap_comp_eq_zero _ hd ha hb hs hab pow ε
      (fun x y _ _ hxy => hε x y (by rwa [Gadget.rowMap_single_apply] at hxy)) ?_ ?_ ?_
    · rw [← setOf_forall_univ_eq_singleton]
      refine zero _ _ (Or.inl ⟨rfl, ?_⟩)
      have := (card_circle_toggle s a).resolve_right fun h => h.1 sa
      unfold circles at hs ⊢
      omega
    · rw [← setOf_forall_univ_eq_singleton]
      refine zero _ _ (Or.inl ⟨rfl, ?_⟩)
      have := (card_circle_toggle s b).resolve_right fun h => h.1 sb
      unfold circles at hs ⊢
      omega
    · rw [← setOf_forall_sdiff_pair_eq_Icc ha hb hab.1]
      exact zero _ _ (Or.inr ⟨a, b, rfl, ha, hb, hs, hab, rfl⟩)

end FloerAnalysis.BDC
