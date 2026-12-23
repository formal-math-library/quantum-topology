/-
A surface with corners whose boundary is split into two parts which change at every corner.
-/
import Canon.Lemmas.Checks.OpenClosed.JanichCollar

/-!
# Two faces of a surface with corners

The boundary of a surface with corners is the union of two closed subsets which meet in corners
only, and every corner is a limit of boundary points off either of them.  Then the two subsets are
the faces of an ⟨2⟩-manifold.

## Main definitions

* `Checks.IsTwoFaces.janichStructure`: the Jänich structure.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold ChartedSpace

namespace Checks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant 2) X]

/-- The boundary points are the points of positive depth. -/
theorem isBoundaryPoint_iff_cornerIndex_pos {x : X} :
    (𝓠 2).IsBoundaryPoint x ↔ 0 < cornerIndex (m := 2) x := by
  rw [isBoundaryPoint_quadrant_iff]
  change _ ↔ 0 < (Finset.univ.filter fun i : Fin 2 => _).card
  rw [Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨i, by simpa using hi⟩⟩

/-- The depth of a point is two when both coordinates vanish. -/
theorem cornerIndex_eq_two_iff_forall {x : X} :
    cornerIndex (m := 2) x = 2 ↔ ∀ i, (chartAt (EuclideanQuadrant 2) x x).1 i = 0 := by
  change (Finset.univ.filter fun i : Fin 2 => _).card = 2 ↔ _
  constructor
  · intro h i
    have hi := Finset.mem_univ i
    rw [← Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin 2).symm)] at hi
    exact (Finset.mem_filter.1 hi).2
  · intro h
    rw [Finset.filter_true_of_mem fun i _ => h i]
    rfl

/-- The corners of an ⟨2⟩-manifold of dimension two are the common points of its two faces. -/
theorem cornerIndex_eq_two_iff_mem [IsManifold (𝓠 2) ∞ X] (𝓙 : JanichStructure (m := 2) X 2)
    {x : X} : cornerIndex (m := 2) x = 2 ↔ ∀ i, x ∈ 𝓙.face i := by
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := 2) x
  have hself := mem_cornerBox_self hB.mem_source hB.pos
  rw [cornerIndex_eq_two_iff_forall]
  constructor
  · intro h
    have hx : x ∈ ⋃ i, 𝓙.face i := by
      rw [𝓙.iUnion_face]
      exact isBoundaryPoint_quadrant_iff.2 ⟨0, h 0⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp⟩ := exists_wall_of_janich 𝓙 i hB hi
    obtain ⟨r, hr⟩ := exists_ne p
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 ((hp x hself).2.2 ⟨r, hr, h r⟩)
    have hki : k ≠ i := hk
    intro l
    rcases (by omega : l = i ∨ l = k) with rfl | rfl
    exacts [hi, hxk]
  · intro h i
    obtain ⟨p, hp⟩ := exists_wall_of_janich 𝓙 0 hB (h 0)
    obtain ⟨r, hr, hr0⟩ := (hp x hself).2.1
      (mem_biUnion (show (1 : Fin 2) ≠ 0 by decide) (h 1))
    rcases (by omega : i = p ∨ i = r) with rfl | rfl
    exacts [(hp x hself).1.1 (h 0), hr0]

/-- The boundary of a surface with corners, split into two closed parts which change at every
corner. -/
structure IsTwoFaces (S : Fin 2 → Set X) : Prop where
  isClosed : ∀ i, IsClosed (S i)
  iUnion_eq : ⋃ i, S i = (𝓠 2).boundary X
  cornerIndex_eq : ∀ x, x ∈ S 0 → x ∈ S 1 → cornerIndex (m := 2) x = 2
  mem_closure : ∀ x, cornerIndex (m := 2) x = 2 → ∀ i, x ∈ closure ((𝓠 2).boundary X \ S i)

namespace IsTwoFaces

variable {S : Fin 2 → Set X}

/-- A connected face lies in one of the two parts. -/
theorem exists_subset (hS : IsTwoFaces S) {F : Set X} (hF : F ∈ connectedFaces (m := 2) X) :
    ∃ i, F ⊆ S i := by
  obtain ⟨x, hx, rfl⟩ := hF
  have hsub := connectedComponentIn_subset {y : X | cornerIndex (m := 2) y = 1} x
  have h := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (F := {y : X | cornerIndex (m := 2) y = 1}) (x := x))
    (S 0) (S 1) (hS.isClosed 0) (hS.isClosed 1) (fun y hy => by
      have h1 : (𝓠 2).IsBoundaryPoint y :=
        isBoundaryPoint_iff_cornerIndex_pos.2 (by rw [show cornerIndex y = 1 from hsub hy]; simp)
      have h2 : y ∈ (𝓠 2).boundary X := h1
      rw [← hS.iUnion_eq] at h2
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      fin_cases i
      exacts [Or.inl hi, Or.inr hi]) (by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      have h1 := hS.cornerIndex_eq y hy.2.1 hy.2.2
      rw [show cornerIndex y = 1 from hsub hy.1] at h1
      exact absurd h1 (by decide))
  rcases h with h | h
  exacts [⟨0, closure_minimal h (hS.isClosed 0)⟩, ⟨1, closure_minimal h (hS.isClosed 1)⟩]

/-- No connected face lies in both parts. -/
theorem not_subset (hS : IsTwoFaces S) {F : Set X} (hF : F ∈ connectedFaces (m := 2) X)
    {i k : Fin 2} (hik : i ≠ k) (hi : F ⊆ S i) : ¬F ⊆ S k := by
  intro hk
  obtain ⟨x, hx, rfl⟩ := hF
  have hxF := subset_closure (mem_connectedComponentIn
    (show x ∈ {y : X | cornerIndex (m := 2) y = 1} from hx))
  have h : cornerIndex (m := 2) x = 2 := by
    fin_cases i <;> fin_cases k
    exacts [absurd rfl hik, hS.cornerIndex_eq x (hi hxF) (hk hxF),
      hS.cornerIndex_eq x (hk hxF) (hi hxF), absurd rfl hik]
  rw [hx] at h
  exact absurd h (by decide)

variable [IsManifold (𝓠 2) ∞ X]

/-- The two walls at a corner lie in different parts. -/
theorem wall_eq_wall (hS : IsTwoFaces S) {e : OpenPartialHomeomorph X (EuclideanQuadrant 2)} {z : X}
    {ε : ℝ} (hB : IsCornerBox e z ε) {i p q : Fin 2} (hp : (e z).1 p = 0) (hq : (e z).1 q = 0)
    (hpS : closure (wallComponent e z ε p) ⊆ S i) (hqS : closure (wallComponent e z ε q) ⊆ S i) :
    p = q := by
  by_contra hpq
  have hall : ∀ r : Fin 2, r = p ∨ r = q := by omega
  have hz : cornerIndex (m := 2) z = 2 := by
    rw [hB.cornerIndex_eq_card hB.mem_source, Finset.filter_true_of_mem fun r _ => ?_]
    · rfl
    · rcases hall r with rfl | rfl <;> assumption
  obtain ⟨y, hyB, hyb, hyS⟩ := mem_closure_iff.1 (hS.mem_closure z hz i) _ isOpen_cornerBox
    (mem_cornerBox_self hB.mem_source hB.pos)
  have hstr : ∀ r, (e z).1 r = 0 → closure (wallComponent e z ε r) ⊆ S i →
      (e y).1 r = 0 → y ∈ S i := fun r hr hrS h0 => hrS
    (closure_mono (hB.wall_subset_wallComponent r) (mem_closure_cornerStratum hB.mem_target hyB
      fun s hs => by rwa [Finset.mem_singleton.1 hs]))
  have hpos := isBoundaryPoint_iff_cornerIndex_pos.1 hyb
  rw [hB.cornerIndex_eq_card hyB.1, Finset.card_pos] at hpos
  obtain ⟨r, hr⟩ := hpos
  have hr0 : (e y).1 r = 0 := by simpa using hr
  rcases hall r with rfl | rfl
  exacts [hyS (hstr _ hp hpS hr0), hyS (hstr _ hq hqS hr0)]

/-- Every point lies in as many connected faces as its depth. -/
theorem encard_connectedFaces (hS : IsTwoFaces S) (z : X) :
    {F ∈ connectedFaces (m := 2) X | z ∈ F}.encard = cornerIndex (m := 2) z := by
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := 2) z
  set e := chartAt (EuclideanQuadrant 2) z
  have himg : (fun p => closure (wallComponent e z ε p)) '' {p : Fin 2 | (e z).1 p = 0} =
      {F ∈ connectedFaces (m := 2) X | z ∈ F} := by
    ext F
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hB.closure_wallComponent_mem hp
    · rintro ⟨hF, hzF⟩
      obtain ⟨p, hp, rfl⟩ := hB.exists_eq_closure_wallComponent hF
        ⟨z, hzF, mem_cornerBox_self hB.mem_source hB.pos⟩
      exact ⟨p, hp, rfl⟩
  have hinj : InjOn (fun p => closure (wallComponent e z ε p)) {p : Fin 2 | (e z).1 p = 0} := by
    intro p hp q hq hpq
    obtain ⟨i, hi⟩ := hS.exists_subset (hB.closure_wallComponent_mem hp).1
    exact hS.wall_eq_wall hB hp hq hi ((show closure (wallComponent e z ε p) =
      closure (wallComponent e z ε q) from hpq) ▸ hi)
  rw [← himg, hinj.encard_image, hB.cornerIndex_eq_card hB.mem_source,
    ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext p
  simp

/-- Each part is a face. -/
theorem isFace (hS : IsTwoFaces S) (i : Fin 2) : IsFace (m := 2) X (S i) := by
  refine ⟨{F ∈ connectedFaces (m := 2) X | F ⊆ S i}, fun F hF => hF.1, ?_, ?_⟩
  · rintro F hF F' hF' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨ε, hB⟩ := exists_isCornerBox (m := 2) z
    have hzb := mem_cornerBox_self hB.mem_source hB.pos
    obtain ⟨p, hp, rfl⟩ := hB.exists_eq_closure_wallComponent hF.1 ⟨z, hz, hzb⟩
    obtain ⟨q, hq, rfl⟩ := hB.exists_eq_closure_wallComponent hF'.1 ⟨z, hz', hzb⟩
    rw [hS.wall_eq_wall hB hp hq hF.2 hF'.2]
  · refine subset_antisymm (fun x hx => ?_) (sUnion_subset fun F hF => hF.2)
    have hxb : x ∈ (𝓠 2).boundary X := hS.iUnion_eq ▸ mem_iUnion_of_mem i hx
    obtain ⟨ε, hB⟩ := exists_isCornerBox (m := 2) x
    obtain ⟨p, hp⟩ := isBoundaryPoint_quadrant_iff.1 hxb
    obtain ⟨hF, hxF⟩ := hB.closure_wallComponent_mem hp
    obtain ⟨k, hk⟩ := hS.exists_subset hF
    rcases eq_or_ne k i with rfl | hki
    · exact ⟨_, ⟨hF, hk⟩, hxF⟩
    -- a corner: the other wall
    have hx2 : cornerIndex (m := 2) x = 2 := by
      have hxk := hk hxF
      fin_cases i <;> fin_cases k
      exacts [absurd rfl hki, hS.cornerIndex_eq x hx hxk, hS.cornerIndex_eq x hxk hx,
        absurd rfl hki]
    have hall := cornerIndex_eq_two_iff_forall.1 hx2
    obtain ⟨q, hqp⟩ := exists_ne p
    obtain ⟨hF', hxF'⟩ := hB.closure_wallComponent_mem (hall q)
    obtain ⟨k', hk'⟩ := hS.exists_subset hF'
    have hk'k : k' ≠ k := by
      rintro rfl
      exact hqp (hS.wall_eq_wall hB (hall q) hp hk' hk)
    have hk'i : k' = i := by omega
    exact ⟨_, ⟨hF', hk'i ▸ hk'⟩, hxF'⟩

/-- **The ⟨2⟩-manifold of a split boundary.** -/
def janichStructure (hS : IsTwoFaces S) : JanichStructure (m := 2) X 2 :=
  JanichStructure.ofNotSubsetInter S hS.encard_connectedFaces hS.isFace hS.iUnion_eq
    fun _ _ hik _ hF hsub => hS.not_subset hF hik (hsub.trans inter_subset_left)
      (hsub.trans inter_subset_right)

end IsTwoFaces

end Checks
