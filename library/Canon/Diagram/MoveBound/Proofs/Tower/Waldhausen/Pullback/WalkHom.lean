/-
The homomorphism of a map by walks on the groups of two lists.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.WalkEquivalence

/-!
# The homomorphism of a map by walks

The values of the images of the edges respect the faces, so they give a homomorphism of the groups
of the face words that takes the value of a walk to that of its image.  If only null walks have
null images, only null loops of the space have trivial images.

## Main results

* `LowDimensionalTopology.Tower.walkVal_edgeVal_join`, `LowDimensionalTopology.Tower.walkVal_edgeVal_reverse`.
* `LowDimensionalTopology.Tower.exists_walkHom`: the homomorphism.
* `LowDimensionalTopology.Tower.homotopic_refl_of_walkHom_eq_one`: it detects null loops.
-/

open Set Function unitInterval
open Manifold3 (tetrahedraSpace)
open LowDimensionalTopology.ListedGroup
open NormalSurfaces.Conjugacy (walkVal wordGroup relatorSet mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c d dY : ℕ × List (List ℕ)}

/-- The value of two walks with a common end, one after the other. -/
theorem walkVal_edgeVal_join {u v : List (Fin (c.1 + 1))} {x : Fin (c.1 + 1)}
    (hu : u.getLast? = some x) (hv : v.head? = some x) :
    walkVal (edgeVal c) ((u ++ v).map Fin.val) =
      walkVal (edgeVal c) (u.map Fin.val) * walkVal (edgeVal c) (v.map Fin.val) := by
  obtain ⟨u, rfl⟩ := exists_eq_concat hu
  obtain ⟨v, rfl⟩ := exists_eq_cons hv
  simp only [List.map_append, List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
  rw [walkVal_append _ (x : ℕ) (u.map Fin.val) ((x : ℕ) :: v.map Fin.val), walkVal, edgeVal_self,
    one_mul]

/-- The value of a pair read backwards. -/
theorem edgeVal_symm (a b : ℕ) : edgeVal c b a = (edgeVal c a b)⁻¹ := by
  unfold edgeVal
  by_cases h : SameMember c a b
  · rw [if_pos h, if_pos h.symm, stepVal_symm h]
  · rw [if_neg h, if_neg fun h' => h h'.symm, inv_one]

/-- The value of a walk read backwards. -/
theorem walkVal_edgeVal_reverse : ∀ l : List (Fin (c.1 + 1)),
    walkVal (edgeVal c) (l.reverse.map Fin.val) = (walkVal (edgeVal c) (l.map Fin.val))⁻¹
  | [] => inv_one.symm
  | [_] => inv_one.symm
  | a :: b :: l => by
    have ih := walkVal_edgeVal_reverse (b :: l)
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    rw [List.append_assoc, List.singleton_append, walkVal_append, ih]
    simp [walkVal, edgeVal_symm (a : ℕ) b]

variable {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))} {L A : ℕ}
  (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
include hπ

/-- **The homomorphism of a map by walks.** -/
theorem exists_walkHom : ∃ Θ : wordGroup (faceWords d) →* wordGroup (faceWords dY),
    (∀ a b, listFace d a a b →
      Θ (stepVal d a b) = walkVal (edgeVal dY) ((π a b).map Fin.val)) ∧
    ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) →
      Θ (walkVal (stepVal d) ((a :: w).map Fin.val)) =
        walkVal (edgeVal dY) ((walkImage f π (a :: w)).map Fin.val) := by
  let gen : ℕ → wordGroup (faceWords dY) := fun k =>
    walkVal (edgeVal dY) ((π (Fin.ofNat _ k.unpair.1) (Fin.ofNat _ k.unpair.2)).map Fin.val)
  have hgen : ∀ x y : Fin (d.1 + 1),
      gen (Nat.pair x y) = walkVal (edgeVal dY) ((π x y).map Fin.val) := fun x y => by
    simp only [gen, Nat.unpair_pair, Fin.ofNat_val_eq_self]
  have hrel : ∀ r ∈ relatorSet (faceWords d), FreeGroup.lift gen r = 1 := by
    rintro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, x, hx, y, hy, z, hz, ⟨hxc, hyc, hzc⟩, rfl⟩ := mem_faceWords.1 hv
    lift x to Fin (d.1 + 1) using Nat.lt_succ_of_le hxc
    lift y to Fin (d.1 + 1) using Nat.lt_succ_of_le hyc
    lift z to Fin (d.1 + 1) using Nat.lt_succ_of_le hzc
    rw [show FreeGroup.mk (faceWord (x : ℕ) y z) = FreeGroup.of (Nat.pair x y) *
      FreeGroup.of (Nat.pair y z) * (FreeGroup.of (Nat.pair x z))⁻¹ from rfl, map_mul, map_mul,
      map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hgen,
      hgen, hgen, mul_inv_eq_one,
      ← edgeWalkVal_eq_of_movesWithin (hπ.face x y z ⟨m, hm, hx, hy, hz⟩)]
    obtain ⟨q, hq⟩ := exists_eq_cons (hπ.ends y z).1
    obtain ⟨p, hp⟩ := exists_eq_concat (hπ.ends x y).2
    rw [hp, hq, List.tail_cons, List.append_assoc, List.singleton_append]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [walkVal_append _ (f y : ℕ) (p.map Fin.val) (q.map Fin.val)]
  let Θ : wordGroup (faceWords d) →* wordGroup (faceWords dY) := PresentedGroup.toGroup hrel
  have hstep : ∀ a b : Fin (d.1 + 1),
      Θ (stepVal d a b) = walkVal (edgeVal dY) ((π a b).map Fin.val) := fun a b =>
    (PresentedGroup.toGroup.of hrel).trans (hgen a b)
  refine ⟨Θ, fun a b _ => hstep a b, fun a w hw => ?_⟩
  induction w generalizing a with
  | nil => exact map_one Θ
  | cons b w ih =>
    obtain ⟨r, hr⟩ := exists_eq_cons (hπ.head?_walkImage b w)
    obtain ⟨p, hp⟩ := exists_eq_concat (hπ.ends a b).2
    have h := ih b (List.isChain_cons_cons.1 hw).2
    rw [hr] at h
    show Θ (stepVal d a b * walkVal (stepVal d) ((b :: w).map Fin.val)) = _
    rw [map_mul, hstep, h, walkImage, hr, List.tail_cons, hp]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    rw [walkVal_append _ (f b : ℕ) (p.map Fin.val) (r.map Fin.val)]

/-- **Only null loops have trivial images.** -/
theorem homotopic_refl_of_walkHom_eq_one
    (hnull : ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) → (a :: w).getLast? = some a →
      IsNullPath dY (walkImage f π (a :: w)) → IsNullPath d (a :: w))
    {Θ : wordGroup (faceWords d) →* wordGroup (faceWords dY)}
    (hΘ : ∀ (a : Fin (d.1 + 1)) (w : List (Fin (d.1 + 1))),
      (a :: w).IsChain (fun x y => listFace d x x y) →
      Θ (walkVal (stepVal d) ((a :: w).map Fin.val)) =
        walkVal (edgeVal dY) ((walkImage f π (a :: w)).map Fin.val))
    {x : tetrahedraSpace d} (γ : Path x x) (hγ : Θ ((labelTransport d).toFun γ) = 1) :
    γ.Homotopic (Path.refl x) := by
  set T := labelTransport d
  obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ 0 := by
    obtain ⟨m, -, h, -⟩ := mem_tetrahedraSpace.1 x.2
    by_contra! hc
    simpa [hc] using h.2
  obtain ⟨hjj, P, -⟩ := exists_supportPath hj
  obtain ⟨l, hl, hval⟩ := exists_walk_of_path ((P.trans γ).trans P.symm)
  obtain ⟨w, hw, hlast, rfl⟩ := exists_isChain_of_isWalk hl j rfl
  have hP : T.toFun P.symm = (T.toFun P)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← T.map_trans, T.map_homotopic ⟨(Path.Homotopy.reflTransSymm P).symm⟩, T.map_refl])
  rw [T.map_trans, T.map_trans, hP] at hval
  obtain ⟨r, hr⟩ := exists_eq_cons (hπ.head?_walkImage j w)
  obtain ⟨z, hz⟩ := List.getLast?_eq_some_iff.1 hlast
  have himg := hπ.isChain_walkImage _ hw
  have hend : (walkImage f π (j :: w)).getLast? = some (f j) := hz ▸ hπ.getLast?_walkImage z j
  have hone : walkVal (stepVal dY) ((walkImage f π (j :: w)).map Fin.val) = 1 := by
    rw [← walkVal_edgeVal himg, ← hΘ j w hw, ← hval, map_mul, map_mul, map_inv, hγ, mul_one,
      mul_inv_cancel]
  rw [hr] at himg hend hone
  obtain ⟨a, ha, n, hn⟩ := hnull j w hw hlast (hr ▸ isNullPath_of_walkVal_eq_one himg hend hone)
  have hzero : walkVal (stepVal d) ((j :: w).map Fin.val) = 1 := by
    rw [← walkVal_edgeVal hw, edgeWalkVal_eq_of_movesWithin hn]
    rfl
  rw [hzero, conj_eq_one_iff] at hval
  exact homotopic_iff_labelTransport.2 (hval.trans (T.map_refl x).symm)

end LowDimensionalTopology.Tower
