/-
The integral of q-tangle diagrams is an invariant of framed tangles.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.CurledWord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Descent
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Kinked
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Pinning

/-!
# The integral is an invariant of framed tangles

Two diagrams of one framed tangle with the same boundary words have equal integrals, the
components keeping their names. With curls on the components, as many on each as pin its name,
their words are one morphism of the ribbon category, so they agree up to names, and the names are
the given ones.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.Presents.completedChordsToJacobi_withNu_eq`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull)
open Relations (frame)
open Autonomous.WordCat (Slab)

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Series on single components multiply componentwise. -/
theorem singles_mul {R : Type*} [CommRing R] (a b : X → CompletedChordAlgebra R (Fin 1)) :
    singles (fun x => a x * b x) = singles a * singles b := by
  unfold singles
  induction Finset.univ.toList (α := X) with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, map_mul]
    exact (QTangleDecomposition.commute_completed_pull_single x (b x) _).mul_mul_mul_comm _ _

namespace QTangleDecomposition

variable {R : Type*} [Field R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Further powers of `ν` are series summed onto single components. -/
theorem withNu_add (D : QTangleDecomposition X) (m n : X → ℕ) :
    D.withNu Φ (fun x => m x + n x) = singles (fun x => nu Φ ^ n x) * D.withNu Φ m := by
  have h : ∀ k : X → ℕ, D.withNu Φ k = singles (fun x => nu Φ ^ k x) * D.compositeValue Φ :=
    fun k => rfl
  rw [h, h m, ← mul_assoc, ← singles_mul]
  simp only [← pow_add, add_comm]

/-- The first point of the walk of every component, with a number of curls for it. -/
def headCurls (D : QTangleDecomposition X) (N : X → ℕ) : List ((ℕ × ℕ) × ℕ) :=
  Finset.univ.toList.map fun x => ((D.walk x).headD (0, 0), N x)

omit [DecidableEq X] in
/-- Curls at the first points of the walks, in the two forms of a word with curls. -/
theorem kinkedWord_head (D : QTangleDecomposition X) (N : X → ℕ) :
    kinkedWord D (fun x => some ((D.walk x).headD (0, 0))) (fun x => (N x : ℤ)) =
      curledWord D (D.headCurls N) := by
  unfold kinkedWord curledWord headCurls cutWord cutCurls
  refine congrArg (fun f => List.flatten (List.reverse f)) (List.map_congr_left fun j _ => ?_)
  dsimp only
  congr 1
  induction Finset.univ.toList (α := X) with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.map_cons, List.filter_cons, ih]
    by_cases h : ((D.walk x).headD (0, 0)).1 = j
    · simp only [h, decide_true, ↓reduceIte, List.flatMap_cons]
    · simp only [h, decide_false, ↓reduceIte, List.nil_append, Bool.false_eq_true]

/-- Every component gets the curls at the first point of its walk and no others. -/
theorem curlsOn_headCurls (D : QTangleDecomposition X) (N : X → ℕ) :
    curlsOn (R := R) D (D.headCurls N) = fun x => frame true ^ N x := by
  funext x
  unfold curlsOn headCurls
  rw [List.map_map, List.map_congr_left (g := fun y => if y = x then frame true ^ N x else 1)
    fun y _ => ?_]
  · rw [prod_map_ite_unique (Finset.nodup_toList _) (frame true ^ N x)
      (fun y _ y' _ e e' => e.trans e'.symm), if_pos ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩]
  · by_cases h : y = x
    · subst h
      rw [Function.comp_apply, if_pos (D.walk_head_mem _), if_pos rfl]
    · have hn : (D.walk y).headD (0, 0) ∉ D.walk x := fun hm =>
        h ((D.covers _ ((D.walk_nodup x).2 _ hm)).unique (D.walk_head_mem y) hm)
      rw [Function.comp_apply, if_neg hn, if_neg h]

/-- A diagram with curls at the first points of the walks, and the value it has. -/
theorem exists_headCurls (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) (D : QTangleDecomposition X)
    (N : X → ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : QTangleDecomposition W),
      E.slabWord = curledWord D (D.headCurls N) ∧
        TwistValue Φ (fun x => frame true ^ N x) D E := by
  obtain ⟨W, _, _, E, hE, hv⟩ := exists_curled hΦ hG D (D.headCurls N) fun q hq => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
    exact (D.walk_nodup x).2 _ (D.walk_head_mem x)
  exact ⟨W, inferInstance, inferInstance, E, hE, curlsOn_headCurls (R := R) D N ▸ hv⟩

/-- Two twisted values of one diagram: the twisted integrals differ by the names. -/
theorem TwistValue.exists_join_twisted {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] {a : X → CompletedChordAlgebra R (Fin 1)}
    {b : Y → CompletedChordAlgebra R (Fin 1)} {D : QTangleDecomposition X} {D' : QTangleDecomposition Y}
    {E : QTangleDecomposition Z} (h : TwistValue Φ a D E) (h' : TwistValue Φ b D' E) :
    ∃ (π : Y ≃ X) (hπ : D.IsMatching D' π), ∀ d, (D'.twisted Φ b).1 d =
      TangleSpace.join R _ _ _ hπ.isJoining ((D.twisted Φ a).1 d) := by
  obtain ⟨ρ, hρ, e⟩ := h.exists_matching
  obtain ⟨σ, hσ, e'⟩ := h'.exists_matching
  refine ⟨σ.symm.trans ρ, hρ.trans hσ.symm, fun d => ?_⟩
  rw [← TangleSpace.join_join R hρ.isJoining hσ.symm.isJoining (hρ.trans hσ.symm).isJoining
    (fun y => by simp), ← e d, e' d, TangleSpace.join_join R hσ.isJoining hσ.symm.isJoining
    (IsMatching.refl D').isJoining fun y => by simp]
  exact (TangleSpace.join_refl R _ _).symm

variable (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ)
include hΦ hG

/-- **The Kontsevich integral of q-tangles is an invariant of framed tangles**: two diagrams of
one framed tangle with the same boundary words have equal integrals, also with further powers of
`ν` on the components. -/
theorem Presents.completedChordsToJacobi_withNu_eq {a c : ℕ} {e : X ≃ Fin a ⊕ Fin c}
    {S : FramedTangleB a c} {D D' : QTangleDecomposition X} (hD : D.Presents e S)
    (hD' : D'.Presents e S) (ht : D.top = D'.top) (hb : D.bottom = D'.bottom) (n : X → ℕ) :
    completedChordsToJacobi R D.closed (D.withNu Φ fun x => D.numMinima x + n x) =
      completedChordsToJacobi R D.closed (D'.withNu Φ fun x => D'.numMinima x + n x) := by
  have hcl : D.closed = D'.closed := by
    obtain ⟨T, T₁, -, hT, -⟩ := hD
    obtain ⟨T', T₁', -, hT', -⟩ := hD'
    exact funext fun x => (hT.1 x).trans (hT'.1 x).symm
  obtain ⟨N, hN⟩ := exists_curl_numbers hG D D'
  obtain ⟨W, _, _, E, hE, hEv⟩ := exists_headCurls hΦ hG D N
  obtain ⟨W', _, _, E', hE', hEv'⟩ := exists_headCurls hΦ hG D' N
  rw [← kinkedWord_head] at hE hE'
  have hp := hE ▸ E.isPath_slabWord
  have hp' := hE' ▸ E'.isPath_slabWord
  rw [← hEv.top, ← hEv.bottom] at hp
  rw [← hEv'.top, ← hEv'.bottom, ← ht, ← hb] at hp'
  have hsame : SameValue Φ E E' :=
    wordsAgree_of_ofWord_eq hΦ hG hp hp'
      (ofWord_kinkedWord_eq e S D D' hD hD' _ _
        (fun x s hs => Option.some.inj hs ▸ D.walk_head_mem x)
        (fun x s hs => Option.some.inj hs ▸ D'.walk_head_mem x) (fun _ => rfl) _ hp hp')
      W W' E E' hE hE' (by rw [← hEv.top, ← hEv'.top, ht]) (by rw [← hEv.bottom, ← hEv'.bottom, hb])
  obtain ⟨π, hπ, h⟩ := (hEv.trans_sameValue hsame).exists_join_twisted hEv'
  have hbase := (hN π hπ h).symm
  rw [withNu_add, withNu_add, hcl]
  exact completedChordsToJacobi_singles_congr _ id _ hbase

end QTangleDecomposition

end FiniteTypeFoundations

end
