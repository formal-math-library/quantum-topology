/-
Walks and maps homotopic to homeomorphisms.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkClasses
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Paths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The map by walks of a map homotopic to a homeomorphism

A map of the spaces of two lists that takes every member into a member sends a label to any label
of the support of its image.  The edges then give a map by walks, and the map carries a path along
a walk to the path along the image of the walk, up to paths inside members.  If the map is
homotopic to a homeomorphism, the map by walks is an equivalence of edge path groupoids.

## Main results

* `LowDimensionalTopology.Tower.exists_movesWithin_of_walkVal_eq`: the value decides moves.
* `LowDimensionalTopology.Tower.exists_walkMap_of_homotopic`: the equivalence.
-/

open Set Function unitInterval
open Manifold3 (tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open NormalSurfaces.Conjugacy (walkVal faceSet mem_faceSet faceSet_subset convex_faceSet
  labelPoint labelPoint_mem mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c d dY : ℕ × List (List ℕ)}

/-- A label of the list lies in a member. -/
theorem sameMember_of_mem_flatten {a : Fin (c.1 + 1)} (h : (a : ℕ) ∈ c.2.flatten) :
    SameMember c a a :=
  let ⟨m, hm, ham⟩ := List.mem_flatten.1 h
  ⟨Nat.lt_succ_iff.1 a.isLt, Nat.lt_succ_iff.1 a.isLt, m, hm, ham, ham⟩

/-- A walk is a chain of labels. -/
theorem exists_isChain_of_isWalk {b : Fin (c.1 + 1)} {a : ℕ} {l : List ℕ}
    (hl : isWalk c a b l) :
    ∀ a' : Fin (c.1 + 1), (a' : ℕ) = a → ∃ w : List (Fin (c.1 + 1)),
      (a' :: w).IsChain (fun x y => listFace c x x y) ∧ (a' :: w).getLast? = some b ∧
      (a' :: w).map Fin.val = l := by
  induction hl using walk_induction with
  | base hb => exact fun a' ha' => ⟨[], List.isChain_singleton _, by simp [Fin.ext ha'],
      by simp [ha']⟩
  | step a x r ha hax hr ih =>
    intro a' ha'
    lift x to Fin (c.1 + 1) using Nat.lt_succ_of_le hax.2.1
    obtain ⟨w, h1, h2, h3⟩ := ih x rfl
    refine ⟨x :: w, List.isChain_cons_cons.2 ⟨sameMember_iff_listFace.1 (ha' ▸ hax), h1⟩,
      by rw [List.getLast?_cons_cons, h2], by rw [List.map_cons, h3, ha']⟩

/-- **The value decides moves** of walks with common ends. -/
theorem exists_movesWithin_of_walkVal_eq {a b : Fin (c.1 + 1)} {u v : List (Fin (c.1 + 1))}
    (ha : SameMember c a a) (hu : (a :: u).IsChain fun x y => listFace c x x y)
    (hub : (a :: u).getLast? = some b) (hv : (a :: v).IsChain fun x y => listFace c x x y)
    (hvb : (a :: v).getLast? = some b)
    (hval : walkVal (stepVal c) ((a :: u).map Fin.val) =
      walkVal (stepVal c) ((a :: v).map Fin.val)) :
    ∃ n, MovesWithin (listFace c) n (a :: u) (a :: v) := by
  obtain ⟨z, hz⟩ := List.getLast?_eq_some_iff.1 hvb
  have hrev := isWalk_reverse (isWalk_of_isChain ha hv hvb)
  rw [hz] at hrev
  simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hrev
  obtain ⟨hN, hNval⟩ := isWalk_append (isWalk_of_isChain ha hu hub) hrev.1
  simp only [List.tail_cons] at hN hNval
  obtain ⟨w, hw, hwlast, hwl⟩ := exists_isChain_of_isWalk hN a rfl
  have hwl' : a :: w = a :: u ++ z.reverse := by
    apply Fin.val_injective.list_map
    rw [hwl]
    simp
  have hone : walkVal (stepVal c) ((a :: w).map Fin.val) = 1 := by
    rw [hwl, hNval, hrev.2, hval, hz]
    simp
  obtain ⟨a₀, ha₀, n, hn⟩ := isNullPath_of_walkVal_eq_one hw hwlast hone
  obtain rfl : a = a₀ := by simpa using ha₀
  obtain ⟨y, hy⟩ := List.getLast?_eq_some_iff.1 hub
  have hk := (isTrack_of_isChain rfl hvb hv).moves_reverse_append
  rw [hz] at hk
  have h1 : MovesWithin (listFace c) (2 * (z ++ [b]).length)
      (a :: u ++ z.reverse ++ (a :: v)) (a :: u) := by
    rw [hy, hz]
    simpa using hk.congr y []
  have h2 : MovesWithin (listFace c) n (a :: u ++ z.reverse ++ (a :: v)) (a :: a :: v) := by
    rw [← hwl']
    simpa using hn.congr [] (a :: v)
  exact ⟨_, (h1.symm.trans h2).trans
    (MovesWithin.of_move (by simpa using PathMove.repeated (F := listFace c) [] v a))⟩

/-- The image of a walk by the edges is the walk of the images, up to repetitions. -/
theorem exists_movesWithin_walkImage_map (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
    (hπ : π = fun a b => if a = b then [f a] else [f a, f b]) :
    ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      ∃ n, MovesWithin (listFace dY) n (walkImage f π (a :: w)) ((a :: w).map f)
  | a, [] => ⟨0, .refl _ _⟩
  | a, b :: w => by
    obtain ⟨n, hn⟩ := exists_movesWithin_walkImage_map f hπ b w
    obtain ⟨r, hr⟩ := exists_eq_cons (hn.head?_eq.trans (by rfl) :
      (walkImage f π (b :: w)).head? = some (f b))
    rw [hr] at hn
    subst hπ
    rw [walkImage, hr]
    by_cases hab : a = b
    · subst hab
      refine ⟨n + 1, (?_ : MovesWithin (listFace dY) n _ _).trans
        (MovesWithin.of_move (.repeated (F := listFace dY) [] (w.map f) (f a))).symm⟩
      simpa using hn
    · exact ⟨n, by simpa [hab] using hn.congr [f a] []⟩

/-- Two paths in the face of one member with common ends are homotopic. -/
theorem homotopic_of_mem_faceSet {m : List ℕ} (hm : m ∈ c.2) {p q : tetrahedraSpace c}
    (γ δ : Path p q) (hγ : ∀ t, (γ t).1 ∈ faceSet c.1 m) (hδ : ∀ t, (δ t).1 ∈ faceSet c.1 m) :
    γ.Homotopic δ :=
  ⟨{  toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (γ z.2).1 + (z.1 : ℝ) • (δ z.2).1,
        faceSet_subset hm (List.Subset.refl m) (convex_faceSet c.1 m (hγ z.2) (hδ z.2)
          (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => Subtype.ext (by
        rcases ht with rfl | rfl <;>
          simp [← add_smul]) }⟩

/-- A point is joined to a label of its support inside each of its members. -/
theorem exists_supportPath {p : tetrahedraSpace c} {j : Fin (c.1 + 1)} (hj : p.1 j ≠ 0) :
    ∃ (h : SameMember c j j) (P : Path (labelVertex h) p),
      ∀ m ∈ c.2, p.1 ∈ faceSet c.1 m → ∀ t, (P t).1 ∈ faceSet c.1 m := by
  have hmem : ∀ {m : List ℕ}, p.1 ∈ faceSet c.1 m → (j : ℕ) ∈ m := fun hp =>
    not_not.1 fun hjm => hj ((mem_faceSet.1 hp).2 j hjm)
  obtain ⟨m, hm, hp⟩ := mem_tetrahedraSpace.1 p.2
  have hle := Nat.lt_succ_iff.1 j.isLt
  have hjm := hmem (mem_faceSet.2 hp)
  have hseg : ∀ {m : List ℕ}, p.1 ∈ faceSet c.1 m → ∀ t : I,
      (1 - (t : ℝ)) • labelPoint c.1 j + (t : ℝ) • p.1 ∈ faceSet c.1 m := fun hp t =>
    convex_faceSet _ _ (labelPoint_mem hle (hmem hp)) hp (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _)
  exact ⟨⟨hle, hle, m, hm, hjm, hjm⟩,
    { toFun := fun t => ⟨(1 - (t : ℝ)) • labelPoint c.1 j + (t : ℝ) • p.1,
        faceSet_subset hm (List.Subset.refl m) (hseg (mem_faceSet.2 hp) t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [labelVertex])
      target' := Subtype.ext (by simp) },
    fun _ _ hp t => hseg hp t⟩

/-- A homotopy conjugates the values of the images of a path. -/
theorem labelTransport_map_mul_evalAt {X : Type*} [TopologicalSpace X]
    {φ ψ : C(X, tetrahedraSpace c)} (H : φ.Homotopy ψ) {x y : X} (γ : Path x y) :
    (labelTransport c).toFun (γ.map (map_continuous φ)) *
        (labelTransport c).toFun (H.evalAt y) =
      (labelTransport c).toFun (H.evalAt x) *
        (labelTransport c).toFun (γ.map (map_continuous ψ)) := by
  rw [← (labelTransport c).map_trans, ← (labelTransport c).map_trans]
  exact (labelTransport c).map_homotopic (Path.Homotopic.map_trans_evalAt H γ)

/-- A map that takes members into members carries walks to the walks of the labels. -/
theorem labelTransport_map_walk {φ : C(tetrahedraSpace d, tetrahedraSpace dY)}
    (hsup : ∀ l ∈ d.2, ∃ M ∈ dY.2, ∀ u : tetrahedraSpace d,
      u.1 ∈ faceSet d.1 l → (φ u).1 ∈ faceSet dY.1 M)
    {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    (hfY : ∀ a : Fin (d.1 + 1), SameMember d a a → SameMember dY (f a) (f a))
    (P : ∀ (a : Fin (d.1 + 1)) (ha : SameMember d a a),
      Path (labelVertex (hfY a ha)) (φ (labelVertex ha)))
    (hP : ∀ a ha, ∀ M ∈ dY.2, (φ (labelVertex ha)).1 ∈ faceSet dY.1 M →
      (f a : ℕ) ∈ M ∧ ∀ t, (P a ha t).1 ∈ faceSet dY.1 M) :
    ∀ (w : List (Fin (d.1 + 1))) (a b : Fin (d.1 + 1)),
      (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some b →
      ∀ (ha : SameMember d a a) (hb : SameMember d b b)
        (γ : Path (labelVertex ha) (labelVertex hb)),
        (labelTransport d).toFun γ = walkVal (stepVal d) ((a :: w).map Fin.val) →
        (labelTransport dY).toFun (P a ha) *
            (labelTransport dY).toFun (γ.map (map_continuous φ)) =
          walkVal (stepVal dY) (((a :: w).map f).map Fin.val) *
            (labelTransport dY).toFun (P b hb)
  | [], a, b, _, hlast, ha, hb, γ, hγ => by
    obtain rfl : a = b := by simpa using hlast
    have h := homotopic_iff_labelTransport.2
      (hγ.trans ((labelTransport d).map_refl (labelVertex ha)).symm)
    rw [(labelTransport dY).map_homotopic (h.map φ),
      show (Path.refl (labelVertex ha)).map (map_continuous φ) = Path.refl _ from rfl,
      PathTransport.map_refl]
    simp [walkVal]
  | x :: w, a, b, hc, hlast, ha, hb, γ, hγ => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hlast
    have hax := sameMember_iff_listFace.2 hc.1
    obtain ⟨δ, hδ⟩ := exists_path_of_walk (isWalk_of_isChain hax.right hc.2 hlast) hax.right hb
    have hγ' : γ.Homotopic ((stepPath hax).trans δ) := homotopic_iff_labelTransport.2 (by
      rw [hγ, (labelTransport d).map_trans, labelTransport_stepPath, hδ]
      rfl)
    have ih := labelTransport_map_walk hsup hfY P hP w x b hc.2 hlast hax.right hb δ hδ
    obtain ⟨hal, hxl, l, hl, hal', hxl'⟩ := id hax
    obtain ⟨M, hM, hφM⟩ := hsup l hl
    have hstep : ∀ t, (φ (stepPath hax t)).1 ∈ faceSet dY.1 M := fun t => hφM _
      (convex_faceSet _ _ (labelPoint_mem hal hal') (labelPoint_mem hxl hxl')
        (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))
    obtain ⟨haM, hPa⟩ := hP a ha M hM (by simpa using hstep 0)
    obtain ⟨hxM, hPx⟩ := hP x hax.right M hM (by simpa using hstep 1)
    have hY : SameMember dY (f a) (f x) :=
      ⟨Nat.lt_succ_iff.1 (f a).isLt, Nat.lt_succ_iff.1 (f x).isLt, M, hM, haM, hxM⟩
    have hsegY : ∀ t, (stepPath hY t).1 ∈ faceSet dY.1 M := fun t =>
      convex_faceSet _ _ (labelPoint_mem hY.1 haM) (labelPoint_mem hY.2.1 hxM)
        (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    have hsq : ((P a ha).trans ((stepPath hax).map (map_continuous φ))).Homotopic
        ((stepPath hY).trans (P x hax.right)) := by
      refine homotopic_of_mem_faceSet hM _ _ (fun t => ?_) (fun t => ?_) <;>
        rw [Path.trans_apply] <;> split_ifs
      exacts [hPa _, hstep _, hsegY _, hPx _]
    have hv := (labelTransport dY).map_homotopic hsq
    rw [(labelTransport dY).map_trans, (labelTransport dY).map_trans,
      labelTransport_stepPath] at hv
    rw [(labelTransport dY).map_homotopic (hγ'.map φ), Path.map_trans,
      (labelTransport dY).map_trans, ← mul_assoc, hv, mul_assoc, ih, ← mul_assoc]
    rfl

/-- **The map by walks of a map homotopic to a homeomorphism** that takes members into members is
an equivalence of edge path groupoids. -/
theorem exists_walkMap_of_homotopic (φ : C(tetrahedraSpace d, tetrahedraSpace dY))
    (Ψ : tetrahedraSpace d ≃ₜ tetrahedraSpace dY) (hΨ : φ.Homotopic Ψ)
    (hmap : ∀ l ∈ d.2, ∃ M ∈ dY.2, ∀ u : tetrahedraSpace d,
      (∀ i : Fin (d.1 + 1), (i : ℕ) ∉ l → u.1 i = 0) →
        ∀ j : Fin (dY.1 + 1), (j : ℕ) ∉ M → (φ u).1 j = 0)
    (f : Fin (d.1 + 1) → Fin (dY.1 + 1))
    (hf : ∀ (u : tetrahedraSpace d) (i : Fin (d.1 + 1)), u.1 i ≠ 0 → (φ u).1 (f i) ≠ 0) :
    let π := fun a b => if a = b then [f a] else [f a, f b]
    IsWalkMap (listFace d) (listFace dY) 1 2 f π ∧
    (∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
      IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w)) ∧
    (∀ (a b : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))),
      (a : ℕ) ∈ d.2.flatten → (b : ℕ) ∈ d.2.flatten →
      (f a :: v).IsChain (fun x y => listFace dY x x y) → (f a :: v).getLast? = some (f b) →
      ∃ w, (a :: w).IsChain (fun x y => listFace d x x y) ∧ (a :: w).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dY) n (walkImage f π (a :: w)) (f a :: v)) ∧
    ∀ y : Fin (dY.1 + 1), (y : ℕ) ∈ dY.2.flatten →
      ∃ (a : Fin (d.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d.2.flatten ∧
        (f a :: v).IsChain (fun x y => listFace dY x x y) ∧
        (f a :: v).getLast? = some y := by
  intro π
  obtain ⟨H⟩ := hΨ
  set T := labelTransport d
  set TY := labelTransport dY
  -- members
  have hsup : ∀ l ∈ d.2, ∃ M ∈ dY.2, ∀ u : tetrahedraSpace d,
      u.1 ∈ faceSet d.1 l → (φ u).1 ∈ faceSet dY.1 M := fun l hl =>
    (hmap l hl).imp fun M ⟨hM, h⟩ => ⟨hM, fun u hu => mem_faceSet.2
      ⟨(mem_tetrahedraSpace.1 (φ u).2).choose_spec.2.1, h u (mem_faceSet.1 hu).2⟩⟩
  have hfφ : ∀ (a : Fin (d.1 + 1)) (ha : SameMember d a a),
      (φ (labelVertex ha)).1 (f a) ≠ 0 := fun a ha => hf _ a (by simp [labelVertex, labelPoint])
  have hfY : ∀ a : Fin (d.1 + 1), SameMember d a a → SameMember dY (f a) (f a) := fun a ha =>
    (exists_supportPath (hfφ a ha)).1
  choose P hP using fun (a : Fin (d.1 + 1)) (ha : SameMember d a a) =>
    (exists_supportPath (hfφ a ha)).2
  have hP' : ∀ a ha, ∀ M ∈ dY.2, (φ (labelVertex ha)).1 ∈ faceSet dY.1 M →
      (f a : ℕ) ∈ M ∧ ∀ t, (P a ha t).1 ∈ faceSet dY.1 M := fun a ha M hM h =>
    ⟨not_not.1 fun hn => hfφ a ha ((mem_faceSet.1 h).2 _ hn), hP a ha M hM h⟩
  have hwalk := labelTransport_map_walk hsup hfY P hP'
  have hface : ∀ a b e, listFace d a b e → listFace dY (f a) (f b) (f e) := by
    rintro a b e ⟨l, hl, ha, hb, he⟩
    obtain ⟨M, hM, hφM⟩ := hsup l hl
    have key : ∀ z : Fin (d.1 + 1), (z : ℕ) ∈ l → (f z : ℕ) ∈ M := fun z hz =>
      have hle := Nat.lt_succ_iff.1 z.isLt
      (hP' z ⟨hle, hle, l, hl, hz, hz⟩ M hM (hφM _ (labelPoint_mem hle hz))).1
    exact ⟨M, hM, key a ha, key b hb, key e he⟩
  have hchain : ∀ {w : List (Fin (d.1 + 1))}, w.IsChain (fun x y => listFace d x x y) →
      (w.map f).IsChain fun x y => listFace dY x x y := fun h =>
    List.isChain_map _ |>.2 (h.imp fun x y hxy => hface x x y hxy)
  -- back along the homeomorphism
  let B := T.comap (Ψ.symm : C(tetrahedraSpace dY, tetrahedraSpace d))
  have hback : ∀ {p q : tetrahedraSpace d} (γ : Path p q),
      B.toFun (γ.map Ψ.continuous) = T.toFun γ := fun γ => by
    show T.toFun _ = _
    rw [show ((γ.map Ψ.continuous).map Ψ.symm.continuous) =
      γ.cast (Ψ.symm_apply_apply _) (Ψ.symm_apply_apply _) from Path.ext (funext fun t => by simp),
      T.map_cast]
  refine ⟨?_, fun a w hw hlast hnull => ?_, fun a b v ha hb hv hvlast => ?_, fun y hy => ?_⟩
  · -- the map by walks
    refine ⟨fun a => if_pos rfl, fun a b => ?_, fun a b hab => ?_, fun a b e habe => ?_⟩
    · by_cases h : a = b <;> simp [π, h]
    · by_cases h : a = b <;> simp [π, h, hface a a b hab]
    · have h := hface a b e habe
      obtain ⟨M, hM, hMa, hMb, hMe⟩ := h
      by_cases h₁ : a = b
      · subst h₁
        by_cases h₂ : a = e <;> simp only [π, h₂, if_true, if_false] <;> exact .refl _ _
      by_cases h₂ : b = e
      · subst h₂
        simp only [π, h₁, if_true, if_false]
        exact .refl _ _
      by_cases h₃ : a = e
      · subst h₃
        simp only [π, h₁, h₂, if_true, if_false]
        exact (MovesWithin.of_move (.face [] [] (f a) (f b) (f a) ⟨M, hM, hMa, hMb, hMa⟩)).trans
          (MovesWithin.of_move (.repeated [] [] (f a)))
      · simp only [π, h₁, h₂, h₃, if_false]
        exact (MovesWithin.of_move
          (.face [] [] (f a) (f b) (f e) ⟨M, hM, hMa, hMb, hMe⟩)).mono (by omega)
  · -- null paths
    cases w with
    | nil => exact ⟨a, rfl, 0, .refl _ _⟩
    | cons x w =>
      have ha := (sameMember_iff_listFace.2 (List.isChain_cons_cons.1 hw).1).left
      obtain ⟨z, -, n, hn⟩ := hnull
      obtain ⟨k, hk⟩ := exists_movesWithin_walkImage_map f rfl a (x :: w)
      have hval := edgeWalkVal_eq_of_movesWithin (hk.symm.trans hn)
      rw [walkVal_edgeVal (hchain hw)] at hval
      obtain ⟨γ, hγ⟩ := exists_path_of_walk (isWalk_of_isChain ha hw hlast) ha ha
      have h1 := hwalk _ a a hw hlast ha ha γ hγ
      simp only [hval, List.map_singleton, walkVal, one_mul, mul_eq_left] at h1
      have h2 := labelTransport_map_mul_evalAt H γ
      rw [h1, one_mul, left_eq_mul] at h2
      refine isNullPath_of_walkVal_eq_one hw hlast (hγ.symm.trans ((hback γ).symm.trans ?_))
      rw [B.map_homotopic (homotopic_iff_labelTransport.2
        (h2.trans (TY.map_refl _).symm)), B.map_refl]
  · -- preimages
    have ha' := sameMember_of_mem_flatten ha
    have hb' := sameMember_of_mem_flatten hb
    obtain ⟨δ, hδ⟩ := exists_path_of_walk (isWalk_of_isChain (hfY a ha') hv hvlast) (hfY a ha')
      (hfY b hb')
    let ε := (P a ha').symm.trans (δ.trans (P b hb'))
    let γ : Path (labelVertex ha') (labelVertex hb') :=
      (((H.evalAt _).symm.trans (ε.trans (H.evalAt _))).map Ψ.symm.continuous).cast
        (Ψ.symm_apply_apply _).symm (Ψ.symm_apply_apply _).symm
    obtain ⟨l, hl, hlv⟩ := exists_walk_of_path γ
    obtain ⟨w, hw, hwlast, rfl⟩ := exists_isChain_of_isWalk hl a rfl
    refine ⟨w, hw, hwlast, ?_⟩
    have h1 := hwalk w a b hw hwlast ha' hb' γ hlv
    have h2 := labelTransport_map_mul_evalAt H γ
    rw [show γ.map (map_continuous (Ψ : C(tetrahedraSpace d, tetrahedraSpace dY))) =
      (H.evalAt _).symm.trans (ε.trans (H.evalAt _)) from
        Path.ext (funext fun t => Ψ.apply_symm_apply _)] at h2
    simp only [ε, PathTransport.map_trans, PathTransport.toFun_symm, ← mul_assoc,
      mul_inv_cancel, one_mul, mul_left_inj] at h2
    rw [h2, ← mul_assoc, mul_inv_cancel_left, mul_left_inj, hδ] at h1
    obtain ⟨k, hk⟩ := exists_movesWithin_walkImage_map f rfl a w
    obtain ⟨n, hn⟩ := exists_movesWithin_of_walkVal_eq (hfY a ha') (hchain hw)
      (by rw [← List.map_cons, List.getLast?_map, hwlast]; rfl) hv hvlast h1.symm
    exact ⟨k + n, hk.trans hn⟩
  · -- components
    have hy' := sameMember_of_mem_flatten hy
    obtain ⟨l, hl, hp⟩ := mem_tetrahedraSpace.1 (Ψ.symm (labelVertex hy')).2
    obtain ⟨a, ha⟩ : ∃ a, (Ψ.symm (labelVertex hy')).1 a ≠ 0 := by
      by_contra! h
      simpa [h] using hp.1.2
    obtain ⟨ha', γ, -⟩ := exists_supportPath ha
    let ε : Path (labelVertex (hfY a ha')) (labelVertex hy') :=
      ((P a ha').trans ((γ.map (map_continuous φ)).trans (H.evalAt _))).cast rfl
        (Ψ.apply_symm_apply _).symm
    obtain ⟨l', hl', -⟩ := exists_walk_of_path ε
    obtain ⟨v, hv, hvlast, -⟩ := exists_isChain_of_isWalk hl' (f a) rfl
    exact ⟨a, v, List.mem_flatten.2 ⟨l, hl, not_not.1 fun h => ha (hp.2 a h)⟩, hv, hvlast⟩

end LowDimensionalTopology.Tower
